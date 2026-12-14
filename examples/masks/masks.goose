let Required: i64 = 4611686018427388161;

export fn ready(flags: i64) -> bool {
    return (flags & Required) == Required;
}

export fn exact(value: i64) -> bool {
    return value == 9223372036854775806;
}
