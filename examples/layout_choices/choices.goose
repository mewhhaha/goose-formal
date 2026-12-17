// The nonrecursive decisions in cc_frame_size and cc_region_width.
// A hit leaves before the classification. A branch-local cached
// shadows the parameter and must never leak to the hit path.
fn frame_width(hit: bool, cached: i64, image: bool, run: bool, plain: i64) -> i64 {
    if hit { return cached; }
    var size: i64 = 0;
    if image { size = 24; }
    else if run { size = 32; }
    else { let cached = plain; size = cached; }
    return size;
}

fn has_region(image: bool, array: bool, fixed: bool, variable: bool, limited: bool) -> bool {
    var width: i64 = 0;
    if image { width = 1; }
    else if array {
        if fixed || variable || limited { width = 0; }
        else { width = 1; }
    }
    return width != 0;
}
