//! A group source's epoch index: one fixed-length frame per cut epoch,
//! recording each binding's range and whether the member owned it. The
//! frame format, recovery, and the positions read from it are
//! `@vesper/flux-client`'s; this is the file.
use crate::port::channel_binding as channel;
use crate::{DIGEST_BYTES, Error};
use channel::vesper__flux_2client__IndexError as IndexError;
use channel::vesper__flux_2client__Position as Position;
use std::fs::{File, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::Path;

pub(crate) use channel::repr::vesper__flux_2client__GroupSpan as SpanWords;
pub(crate) use channel::vesper__flux_2client__GroupSpan as Span;

#[cfg(test)]
#[path = "kafka_epochs_reference.rs"]
mod reference;

/// A position: a Kafka offset and the next LSN.
pub(crate) type At = (i64, u64);

fn io(_: std::io::Error) -> Error {
    Error::Storage("io")
}

fn failed(e: IndexError) -> Error {
    match e {
        IndexError::IndexHeader => Error::Storage("kafka group index header"),
        IndexError::IndexCorrupt | IndexError::BindingIndex => {
            Error::Storage("corrupt kafka group index")
        }
        IndexError::EpochLimit => Error::Limit("kafka epochs"),
        IndexError::OffsetExpired => Error::Kafka("offset out of range"),
        IndexError::LostAssignment => Error::Kafka("assignment lost unpublished epochs"),
    }
}

fn position((offset, lsn): At) -> Position {
    Position { offset, lsn }
}

fn at(p: Position) -> At {
    (p.offset, p.lsn)
}

pub(crate) struct EpochLog {
    file: File,
    core: channel::vesper__flux_2client__GroupIndex,
    count: usize,
}

impl EpochLog {
    /// Open the index at `path`, creating it, or recovering it and dropping
    /// a torn final append.
    pub(crate) fn open(
        path: &Path,
        fingerprint: &[u8; DIGEST_BYTES],
        count: usize,
        max_epochs: u64,
    ) -> Result<Self, Error> {
        let width = count as u64;
        let header = channel::epochs_header(fingerprint, width).map_err(failed)?;
        let open = |bytes: &[u8]| {
            channel::epochs_open(bytes, fingerprint, width, max_epochs).map_err(failed)
        };
        if !path.exists() {
            let mut file = OpenOptions::new()
                .read(true)
                .write(true)
                .create_new(true)
                .open(path)
                .map_err(io)?;
            file.write_all(&header).map_err(io)?;
            file.sync_all().map_err(io)?;
            // The new directory entry must survive a power loss too.
            super::kafka::sync_dir(path)?;
            return Ok(Self {
                file,
                core: open(&header)?,
                count,
            });
        }
        let mut file = OpenOptions::new()
            .read(true)
            .write(true)
            .open(path)
            .map_err(io)?;
        let mut bytes = Vec::new();
        file.read_to_end(&mut bytes).map_err(io)?;
        let core = open(&bytes)?;
        let keep = channel::epochs_keep(&core);
        if bytes.len() as u64 > keep {
            file.set_len(keep).map_err(io)?;
            file.sync_all().map_err(io)?;
        }
        Ok(Self { file, core, count })
    }

    pub(crate) fn epochs(&self) -> u64 {
        channel::epochs_count(&self.core)
    }

    pub(crate) fn span(&self, epoch: u64, binding: usize) -> Result<Span, Error> {
        channel::epochs_span(&self.core, epoch, binding as u64)
            .map(|s| s.to_value())
            .map_err(failed)
    }

    /// Every binding's range in one epoch.
    pub(crate) fn spans(&self, epoch: u64) -> Result<Vec<Span>, Error> {
        if epoch >= self.epochs() {
            return Err(Error::InputCount);
        }
        (0..self.count).map(|k| self.span(epoch, k)).collect()
    }

    /// Append an epoch's frame and sync it.
    pub(crate) fn append(&mut self, generation: i32, spans: &[Span]) -> Result<u64, Error> {
        let epoch = self.epochs();
        let words: Vec<SpanWords> = spans.iter().map(SpanWords::from_value).collect();
        let bytes = channel::epochs_frame(&self.core, generation, &words).map_err(failed)?;
        self.file
            .seek(SeekFrom::Start(channel::epochs_keep(&self.core)))
            .map_err(io)?;
        self.file.write_all(&bytes).map_err(io)?;
        self.file.sync_all().map_err(io)?;
        channel::epochs_accept(&mut self.core, &bytes).map_err(failed)?;
        Ok(epoch)
    }

    /// Where to read a binding from after a join: the local end where it is
    /// beyond the group's committed offset, else the committed offset, else
    /// `first` (asked only when there is neither).
    pub(crate) fn resume(
        &self,
        binding: usize,
        committed: Option<At>,
        first: impl FnOnce() -> Result<At, Error>,
    ) -> Result<At, Error> {
        let binding = binding as u64;
        let local = channel::epochs_latest(&self.core, binding).map_err(failed)?;
        let first = match (committed, local) {
            (None, None) => first()?,
            _ => (0, 0),
        };
        channel::epochs_resume(
            &self.core,
            binding,
            committed.map(position),
            &channel::repr::vesper__flux_2client__Position::from_value(&position(first)),
        )
        .map(|p| at(p.to_value()))
        .map_err(failed)
    }

    /// The next epoch's range for a binding: from `position` to at most `cap`
    /// records further, or nothing when the binding is not owned.
    pub(crate) fn cut(
        &self,
        binding: usize,
        owned: Option<(At, (i64, i64))>,
        cap: i64,
    ) -> Result<Span, Error> {
        let (start, (earliest, latest)) = owned.map_or((None, (0, 0)), |(p, o)| (Some(p), o));
        channel::epochs_cut(
            &self.core,
            binding as u64,
            start.map(position),
            earliest,
            latest,
            cap,
        )
        .map(|s| s.to_value())
        .map_err(failed)
    }

    /// What publishing `epoch` commits for a binding: nothing when the epoch
    /// did not own it, and an error when the group's offset moved on or the
    /// member no longer holds it.
    pub(crate) fn publish(
        &self,
        epoch: u64,
        binding: usize,
        assigned: bool,
        committed: Option<i64>,
    ) -> Result<Option<At>, Error> {
        channel::epochs_publish(&self.core, epoch, binding as u64, assigned, committed)
            .map(|p| p.map(at))
            .map_err(failed)
    }
}
