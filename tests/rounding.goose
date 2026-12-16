export fn signed_single(x: i64) -> f32 { return x as f32; }
export fn signed_double(x: i64) -> f64 { return x as f64; }
export fn unsigned_single(x: u64) -> f32 { return x as f32; }
export fn unsigned_double(x: u64) -> f64 { return x as f64; }
export fn narrow(x: f64) -> f32 { return x as f32; }
export fn demote(x: f64) -> f32 { return x as! f32; }
export fn promote(x: f32) -> f64 { return x as f64; }
