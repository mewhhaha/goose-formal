fn accept(value: bool) -> bool { return value; }

fn relay(enabled: bool) -> bool { return accept(enabled); }

export fn gate(requested: bool, ready: bool) -> bool {
    return requested && ready && relay(ready);
}
