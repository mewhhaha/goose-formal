// Loops that remove rows by copying the last used row over them.
struct Guard { sym: i64, field: i64, flag: bool = false }
struct Bounds { guards: Guard[>..]&, nums: i64[>..]&, glen: i64 = 0, nlen: i64 = 0 }

fn drop(b: Bounds&, x: i64) {
    var i = 0;
    while i < b.nlen {
        if b.nums[i] == x { b.nlen--; b.nums[i] = b.nums[b.nlen]; } else { i++; }
    }
}

fn kill(b: Bounds&) {
    var i = 0;
    while i < b.glen {
        if b.guards[i].flag { b.glen--; b.guards[i] = b.guards[b.glen]; } else { i++; }
    }
}

// The second loop works on the record that the first one left.
fn purge(b: Bounds&, x: i64) {
    if x < 0 { return; }
    var i = 0;
    while i < b.glen {
        if b.guards[i].sym == x { b.glen--; b.guards[i] = b.guards[b.glen]; } else { i++; }
    }
    var j = 0;
    while j < b.nlen {
        if b.nums[j] == x { b.nlen--; b.nums[j] = b.nums[b.nlen]; } else { j++; }
    }
}

// The loop of the called function starts with the record that this loop left.
fn tidy(b: Bounds&, x: i64) {
    var i = 0;
    while i < b.nlen {
        if b.nums[i] == x { b.nlen--; b.nums[i] = b.nums[b.nlen]; } else { i++; }
    }
    kill(b);
}
