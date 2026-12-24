struct Reader { stop: i64, open: bool }

fn is_open(reader: const Reader&) -> bool { return reader.open; }

fn before(reader: const Reader&, at: i64) -> bool { return at < reader.stop; }

fn half(at: i64) -> i64 { return at / 2; }
