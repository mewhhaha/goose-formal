fn fixed_rows(n: i64) -> i64 {
    var prev: i64[3] = [0; 3];
    var curr: i64[3] = [0; 3];
    if n == 5 { return prev[n]; }
    for j in 0..n { prev[j] = j; }
    for i in 0..n {
        for j in 0..n {
            var next = prev[j] + 1;
            if i < j { next = prev[i]; }
            curr[j] = next;
        }
        for j in 0..n { prev[j] = curr[j]; }
    }
    return prev[0] + prev[2];
}
