fn identity(value: bool) -> bool { return value; }

export fn guarded(flag: bool) -> bool {
    return flag && identity(flag);
}
