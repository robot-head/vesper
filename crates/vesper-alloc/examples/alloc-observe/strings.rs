use crate::{Request, backing::Counting, regions::config};
use vesper_alloc::{Region, StringError};

fn bytes(word: &str) -> Vec<u8> {
    const OCTET_HEX_DIGITS: usize = 2;
    const HEX: u32 = 16;
    word.as_bytes()
        .chunks(OCTET_HEX_DIGITS)
        .map(|pair| u8::from_str_radix(std::str::from_utf8(pair).unwrap(), HEX).unwrap())
        .collect()
}

fn utf8<T>(result: Result<T, StringError>) {
    match result {
        Err(StringError::Utf8(error)) => {
            println!("utf8 {} {:?}", error.valid_up_to(), error.error_len())
        }
        Err(error) => println!("{error:?}"),
        Ok(_) => println!("ok"),
    }
}

pub(super) fn observe(request: &mut Request<'_>) {
    let mut region = Region::with_backing(config(request), Counting::default()).unwrap();
    let before = region.stats();
    let mut s = None;
    let mut mark = None;
    let mut frozen = None;
    let mut blocker = None;
    while let Some(op) = request.0.next() {
        match op {
            "decode" => utf8(region.string_from_utf8(&bytes(request.word()))),
            "same" => println!("{}", region.stats() == before),
            "new" => s = Some(region.string_new().unwrap()),
            "from" => s = Some(region.string_from_str(request.word()).unwrap()),
            "utf8" => s = Some(region.string_from_utf8(request.word().as_bytes()).unwrap()),
            "bytes" => utf8(region.string_push_utf8(s.as_mut().unwrap(), &bytes(request.word()))),
            "push" => {
                let text = request.word().replace('_', " ");
                region.string_push_str(s.as_mut().unwrap(), &text).unwrap();
            }
            "repeat" => {
                let count = request.size();
                println!(
                    "{:?}",
                    region.string_push_str(s.as_mut().unwrap(), &request.word().repeat(count))
                );
            }
            "char" => region
                .string_push(s.as_mut().unwrap(), request.word().parse().unwrap())
                .unwrap(),
            "pop" => println!("{:?}", region.string_pop(s.as_mut().unwrap())),
            "view" => println!("{:?}", region.string_as_str(s.as_ref().unwrap())),
            "len" => println!(
                "{:?} {:?}",
                region.string_len(s.as_ref().unwrap()),
                region.string_as_bytes(s.as_ref().unwrap())
            ),
            "empty" => println!("{:?}", region.string_is_empty(s.as_ref().unwrap())),
            "cut" => println!(
                "{:?}",
                region.string_truncate(s.as_ref().unwrap(), request.size())
            ),
            "upper" => region
                .string_as_mut_str(s.as_ref().unwrap())
                .unwrap()
                .make_ascii_uppercase(),
            "clear" => region.string_clear(s.as_ref().unwrap()).unwrap(),
            "block" => blocker = Some(region.alloc_bytes(request.size(), 1).unwrap()),
            "peek" => println!("{:?}", region.bytes(blocker.as_ref().unwrap())),
            "exact" => {
                let string = s.as_mut().unwrap();
                let cap = region.string_capacity(string).unwrap();
                region.string_reserve_exact(string, request.size()).unwrap();
                println!("{}", region.string_capacity(string).unwrap() == cap);
            }
            "reserve" => region
                .string_reserve(s.as_mut().unwrap(), request.size())
                .unwrap(),
            "mark" => mark = Some(region.checkpoint().unwrap()),
            "rewind" => region.rewind(mark.take().unwrap()).unwrap(),
            "freeze" => frozen = Some(region.string_freeze(s.take().unwrap()).unwrap()),
            "read" => println!("{:?}", region.str_as_str(&frozen.unwrap())),
            "length" => println!("{:?}", region.str_len(&frozen.unwrap())),
            "free" => println!("{:?}", region.str_release(frozen.unwrap())),
            "release" => region.string_release(s.take().unwrap()).unwrap(),
            "used" => println!("{}", region.stats().used_bytes),
            _ => panic!("unknown string operation"),
        }
    }
}
