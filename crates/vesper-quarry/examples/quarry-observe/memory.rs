//! Observe live allocations between complete database requests. Report each
//! result after the request's local catalog, plan and data have been dropped.
use std::collections::BTreeMap;
use std::io::{self, Write};
use vesper_quarry::{DataSet, HermeticCatalog, Limits, Value, port_live_allocations};

fn execute(request: &str, out: &mut impl Write) {
    let mut lines = request.lines();
    let mut catalog = HermeticCatalog::default();
    catalog
        .apply_ddl(lines.next().unwrap(), Limits::default())
        .unwrap();
    let ddl = catalog.apply_ddl(lines.next().unwrap(), Limits::default());
    let mut data = DataSet::new(&catalog);
    let mut people = Vec::new();
    let mut orders = Vec::new();
    for line in lines.by_ref().take_while(|s| !s.is_empty()) {
        let mut fields = line.split_ascii_whitespace();
        let table = fields.next().unwrap();
        let id = Value::I64(fields.next().unwrap().parse().unwrap());
        let cell = fields.next().unwrap();
        match table {
            "p" => people.push(vec![id, Value::Text(cell.to_owned())]),
            "o" => orders.push(vec![id, Value::I64(cell.parse().unwrap())]),
            _ => panic!("unknown table {table}"),
        }
    }
    data.set_rows("p", &people, Limits::default()).unwrap();
    data.set_rows("o", &orders, Limits::default()).unwrap();
    let update = data.set_rows("p", &orders, Limits::default());
    let plan = catalog
        .prepare(lines.next().unwrap(), &[], Limits::default())
        .unwrap()
        .optimized();
    let rows = plan.execute(&catalog, &data, &BTreeMap::new()).unwrap();
    let indexes = BTreeMap::from([("p_id".to_string(), ("p".to_string(), "id".to_string()))]);
    let _ = plan.access_plan(&data, &indexes, &BTreeMap::new());
    let query = catalog.prepare(lines.next().unwrap(), &[], Limits::default());
    write!(
        out,
        "{} {} {} {} ",
        ddl.is_ok(),
        update.is_ok(),
        rows.rows.is_empty(),
        query.is_ok()
    )
    .unwrap();
}

pub fn observe(input: &str) {
    let (count, request) = input.split_once('\n').unwrap();
    let count: usize = count.parse().unwrap();
    let mut out = io::stdout().lock();
    for _ in 0..count {
        execute(request, &mut out);
        out.write_all(&port_live_allocations().to_le_bytes())
            .unwrap();
    }
}
