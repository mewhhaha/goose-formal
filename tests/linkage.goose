// Private functions with equal signatures, told apart only by their callers.
import std;

extern fn first_host(n: i64) -> i64;
extern fn second_host(n: i64) -> i64;
// The name of an instruction with other parameters is an ordinary import.
extern fn trunc(n: i64);
enum Shape { Round { size: i64 }, Flat { size: i64 } }

// The optimizer keeps recursive functions as calls.
recursive fn up(n: i64) -> i64 { if n > 9 { return n; } return 1 + up(n + 1); }
recursive fn down(n: i64) -> i64 { if n < 1 { return n; } return 1 + down(n - 1); }
recursive fn area(s: Shape.Round, n: i64) -> i64 { if n > 9 { return s.size; } return up(n); }
recursive fn area(s: Shape.Flat, n: i64) -> i64 { if n < 1 { return s.size; } return down(n); }

export fn rise(n: i64) -> i64 { return first_host(up(n)); }
export fn fall(n: i64) -> i64 { return second_host(down(n)); }
export fn both(n: i64) -> i64 { return up(down(n)); }
export fn choose(n: i64) -> i64 {
    let shape: Shape = if n > 3 { Shape.Round { size: n } } else { Shape.Flat { size: n } };
    return area(shape, n);
}
export fn apply(n: i64) -> i64 {
    let values = [n, n + 1];
    return values.fold(0) { a, b => a + up(b) };
}
fn main() { }
fn other() { trunc(1); }
