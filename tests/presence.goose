struct Box { x: i64 }
fn first(a: Box&?, b: Box&?) -> i64 {
    if a == null || b == null { return 0; }
    return a.x + b.x;
}
fn second(a: Box&?, flag: bool) -> bool {
    if flag && a != null { return a.x > 0; }
    return false;
}
fn third(a: Box&?) -> bool {
    return a != null && a.x == 0;
}
fn fourth(a: Box&?) -> i64 {
    if a != null { return a.x; } else { return 1; }
}
fn local(a: Box&?) -> i64 {
    let v = a;
    if v == null { return -1; }
    return v.x;
}
