var fallback = true;
var override = false;

fn default_value() -> bool { return fallback; }

export fn choose(enabled: bool) -> bool {
    if override { return enabled; }
    return default_value();
}

export fn configure(base: bool, use_override: bool) {
    fallback = base;
    override = use_override;
}
