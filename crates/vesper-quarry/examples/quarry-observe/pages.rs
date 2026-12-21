//! Raw observations from the slotted-page interface. Each packet record is a
//! command byte, a little-endian u32 payload length and the payload. Responses
//! are concatenated in command order, including full unmodified page images.
use std::io::{self, Write};
use std::mem::size_of;
use vesper_quarry::page::{SlottedPage, crc32c, page_crc32c};

const CREATE: u8 = b'N';
const IMAGE: u8 = b'B';
const DECODE: u8 = b'D';
const RELOAD: u8 = b'L';
const META: u8 = b'M';
const INSERT: u8 = b'I';
const INSERT_BORROWED: u8 = b'A';
const UPDATE: u8 = b'U';
const RECORD: u8 = b'R';
const CRC: u8 = b'C';
const PAGE_CRC: u8 = b'P';
const CHECKSUM: u8 = b'H';
const ID_BYTES: usize = size_of::<u64>();
const SLOT_BYTES: usize = size_of::<u16>();
const LENGTH_BYTES: usize = size_of::<u32>();

pub fn observe(mut input: &[u8]) {
    let mut page = SlottedPage::new(0, 0);
    let mut out = io::stdout().lock();
    while let Some((&op, body)) = input.split_first() {
        let (length, rest) = body.split_at(LENGTH_BYTES);
        let len = u32::from_le_bytes(length.try_into().unwrap()) as usize;
        let (payload, next) = rest.split_at(len);
        input = next;
        match op {
            CREATE => {
                let (id, sibling) = payload.split_at(ID_BYTES);
                page = SlottedPage::new(
                    u64::from_le_bytes(id.try_into().unwrap()),
                    u32::from_le_bytes(sibling.try_into().unwrap()),
                );
            }
            IMAGE => out.write_all(page.as_bytes()).unwrap(),
            DECODE | RELOAD => {
                let raw = if op == RELOAD {
                    page.as_bytes().as_slice()
                } else {
                    payload
                };
                match SlottedPage::decode(raw) {
                    Ok(decoded) => {
                        page = decoded;
                        writeln!(out, "ok").unwrap();
                    }
                    Err(err) => writeln!(out, "{err:?}").unwrap(),
                }
            }
            META => writeln!(
                out,
                "{} {} {}",
                page.free_bytes(),
                page.slot_count(),
                page.header().right_sibling_page
            )
            .unwrap(),
            INSERT | INSERT_BORROWED => {
                writeln!(out, "{:?}", page.insert(payload)).unwrap();
                if op == INSERT_BORROWED {
                    out.write_all(payload).unwrap();
                }
            }
            UPDATE => {
                let (slot, record) = payload.split_at(SLOT_BYTES);
                writeln!(
                    out,
                    "{:?}",
                    page.update(u16::from_le_bytes(slot.try_into().unwrap()), record)
                )
                .unwrap();
            }
            RECORD => {
                let slot = u16::from_le_bytes(payload.try_into().unwrap());
                let data = page.read(slot).unwrap();
                out.write_all(&(data.len() as u32).to_le_bytes()).unwrap();
                out.write_all(data).unwrap();
            }
            CRC => out.write_all(&crc32c(payload).to_le_bytes()).unwrap(),
            PAGE_CRC => match page_crc32c(payload) {
                Ok(crc) => out.write_all(&crc.to_le_bytes()).unwrap(),
                Err(err) => writeln!(out, "{err:?}").unwrap(),
            },
            CHECKSUM => {
                out.write_all(&page_crc32c(page.as_bytes()).unwrap().to_le_bytes())
                    .unwrap();
                out.write_all(&page.header().checksum_crc32c.to_le_bytes())
                    .unwrap();
            }
            _ => panic!("unknown page operation {op}"),
        }
    }
}
