//! Vesper Warp transport for the existing HTTP/3 client and server.
//!
//! Use [`binding`] for the TLS handshake over QUIC CRYPTO streams.
//! After the client emits Finished or the server verifies it, pass the
//! handshake and exact local parameters to [`VesperTransport::attach`].
//! Feed protected 1-RTT packets to [`VesperTransport::receive`], drain
//! [`VesperTransport::send`] and service the endpoint's monotonic timer.
//! Once ready, pass the transport to the normal client or Prism service.

use crate::error::Code;
use crate::transport::{ReadOutcome, Transport, TransportError};
use binding::vesper__prism_2h3__TransportError as Error;

#[allow(unsafe_code, missing_docs, dead_code, clippy::all)]
#[rustfmt::skip]
#[path = "../port/endpoint_binding.rs"]
pub mod binding;

pub use binding::{
    EndpointAttachError, EndpointReceiveError, EndpointSendError, QuicTls,
    repr::{EndpointConfig, vesper__warp__TimeoutOut as Timeout},
    vesper__warp_2crypto__Cipher as Cipher,
    vesper__warp_2tls__recovery__RecoveryError as RecoveryError,
};

fn map(error: Error) -> TransportError {
    match error {
        Error::NotReady => TransportError::NotReady,
        Error::Reset(code) => TransportError::Reset(code),
        Error::UnknownStream => TransportError::UnknownStream,
        Error::Closed => TransportError::Closed,
        Error::Unsupported => TransportError::Unsupported,
        Error::H3TooLarge => TransportError::TooLarge,
    }
}

/// Keeps the committed handshake and packet number space paired.
pub struct VesperTransport {
    tls: QuicTls,
    state: binding::Endpoint,
}

impl VesperTransport {
    pub fn attach(
        mut tls: QuicTls,
        local: &[u8],
        source_cid: &[u8],
        destination_cid: &[u8],
        config: &EndpointConfig,
        now_ns: u64,
    ) -> Result<Self, EndpointAttachError> {
        let state =
            binding::endpoint_attach(&mut tls, local, source_cid, destination_cid, config, now_ns)
                .inspect_err(|_| binding::quic_tls_close(&mut tls))?;
        Ok(Self { tls, state })
    }

    pub fn ready(&self) -> bool {
        binding::endpoint_ready(&self.state)
    }

    pub fn receive(&mut self, packet: &mut [u8], now_ns: u64) -> Result<(), EndpointReceiveError> {
        binding::endpoint_receive(&mut self.state, &mut self.tls, packet, now_ns)
    }

    pub fn send(&mut self, now_ns: u64, dst: &mut [u8]) -> Result<usize, EndpointSendError> {
        binding::endpoint_send(&mut self.state, now_ns, dst).map(|len| len as usize)
    }

    pub fn deadline(&self) -> u64 {
        binding::endpoint_deadline(&self.state)
    }

    pub fn timeout(&mut self, now_ns: u64) -> Result<Timeout, RecoveryError> {
        binding::endpoint_timeout(&mut self.state, now_ns)
    }
}

impl Drop for VesperTransport {
    fn drop(&mut self) {
        binding::endpoint_dispose(&mut self.state);
        binding::quic_tls_close(&mut self.tls);
    }
}

impl Transport for VesperTransport {
    fn open_uni(&mut self) -> Result<u64, TransportError> {
        binding::endpoint_open(&mut self.state, true).map_err(map)
    }

    fn open_bidi(&mut self) -> Result<u64, TransportError> {
        binding::endpoint_open(&mut self.state, false).map_err(map)
    }

    fn write(&mut self, id: u64, data: &[u8]) -> Result<usize, TransportError> {
        binding::endpoint_write(&mut self.state, id, data)
            .map(|len| len as usize)
            .map_err(map)
    }

    fn finish(&mut self, id: u64) -> Result<(), TransportError> {
        binding::endpoint_finish(&mut self.state, id).map_err(map)
    }

    fn read(&mut self, id: u64, out: &mut [u8]) -> Result<ReadOutcome, TransportError> {
        binding::endpoint_read(&mut self.state, id, out)
            .map(|r| ReadOutcome {
                len: r.len as usize,
                fin: r.fin.get(),
            })
            .map_err(map)
    }

    fn reset(&mut self, id: u64, code: Code) {
        binding::endpoint_reset(&mut self.state, id, code.0);
    }

    fn stop_sending(&mut self, id: u64, code: Code) {
        binding::endpoint_stop(&mut self.state, id, code.0);
    }

    fn accept(&mut self) -> Option<u64> {
        binding::endpoint_accept(&mut self.state).into()
    }

    fn close(&mut self, code: Code) {
        let _ = binding::endpoint_close(&mut self.state, code.0);
    }

    fn max_datagram_size(&mut self) -> Option<usize> {
        binding::endpoint_max_datagram(&self.state)
            .get()
            .map(|len| len as usize)
    }

    fn send_datagram(&mut self, data: &[u8]) -> Result<(), TransportError> {
        binding::endpoint_queue(&mut self.state, data).map_err(map)
    }

    fn recv_datagram(&mut self) -> Option<Vec<u8>> {
        let mut data = vec![];
        binding::endpoint_take(&mut self.state, &mut data).then_some(data)
    }

    fn set_priority(&mut self, id: u64, urgency: u8, incremental: bool) {
        binding::endpoint_priority(&mut self.state, id, urgency, incremental);
    }
}
