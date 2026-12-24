struct Node { kind: i32, first: i64, next: i64, other: i64 }
root struct Program { nodes: Node[>..] }

// Three nested calls below the root. The cutoff comes second in its test.
recursive fn reaches(p: Program&, node: i64, goal: i64, depth: i64 = 0) -> bool {
    if depth > 2 || node < 0 { return false; }
    let n: const Node& = p.nodes[node];
    if n.kind == goal { return true; }
    var child = n.first;
    while child >= 0 {
        if reaches(p, child, goal, depth + 1) { return true; }
        child = p.nodes[child].next;
    }
    return reaches(p, n.other, goal, depth + 1);
}

// One extra argument changes from call to call.
recursive fn weighs(p: Program&, node: i64, left: i64, right: i64, depth: i64) -> bool {
    if node < 0 || depth > 1 { return left == right; }
    let n: const Node& = p.nodes[node];
    var child = n.first;
    while child >= 0 {
        if p.nodes[child].kind == 9 { return true; }
        if weighs(p, child, left, right, depth + 1) && n.kind == 1 { return true; }
        child = p.nodes[child].next;
    }
    return weighs(p, n.other, left, n.kind, depth + 1) && weighs(p, n.next, left, right, depth + 1);
}

// Two arguments change places, but a call binds one after another.
recursive fn swaps(p: Program&, node: i64, left: i64, right: i64, depth: i64) -> bool {
    if node < 0 || depth > 1 { return left == right; }
    let n: const Node& = p.nodes[node];
    var child = n.first;
    while child >= 0 {
        if swaps(p, child, right, left, depth + 1) { return true; }
        child = p.nodes[child].next;
    }
    return swaps(p, n.other, left, n.kind, depth + 1);
}

recursive fn no_cutoff(p: Program&, node: i64, goal: i64, depth: i64) -> bool {
    if node < 0 { return false; }
    let n: const Node& = p.nodes[node];
    var child = n.first;
    while child >= 0 {
        if no_cutoff(p, child, goal, depth + 1) { return true; }
        child = p.nodes[child].next;
    }
    return no_cutoff(p, n.other, goal, depth + 1);
}

// The cutoff reads an argument that is not the last.
recursive fn other_cutoff(p: Program&, node: i64, depth: i64, goal: i64) -> bool {
    if node < 0 || depth > 2 { return false; }
    let n: const Node& = p.nodes[node];
    var child = n.first;
    while child >= 0 {
        if other_cutoff(p, child, depth + 1, goal) { return true; }
        child = p.nodes[child].next;
    }
    return other_cutoff(p, n.other, depth + 1, goal);
}

// Two calls run before the walk, the first only for a link that is not
// negative.
recursive fn call_first(p: Program&, node: i64, goal: i64, depth: i64) -> bool {
    if node < 0 || depth > 2 { return false; }
    let n: const Node& = p.nodes[node];
    if n.kind == goal { return true; }
    if n.other >= 0 && call_first(p, n.other, goal, depth + 1) { return true; }
    if call_first(p, n.next, goal + 1, depth + 1) { return true; }
    var child = n.first;
    while child >= 0 {
        if call_first(p, child, goal, depth + 1) { return true; }
        child = p.nodes[child].next;
    }
    return false;
}

recursive fn both_tests(p: Program&, node: i64, goal: i64, depth: i64) -> bool {
    if node < 0 && depth > 2 { return false; }
    let n: const Node& = p.nodes[node];
    var child = n.first;
    while child >= 0 {
        if both_tests(p, child, goal, depth + 1) { return true; }
        child = p.nodes[child].next;
    }
    return both_tests(p, n.other, goal, depth + 1);
}

// The two early returns give different answers.
recursive fn two_answers(p: Program&, node: i64, goal: i64, depth: i64) -> bool {
    if node < 0 || depth > 2 { return false; }
    let n: const Node& = p.nodes[node];
    var child = n.first;
    while child >= 0 {
        if p.nodes[child].kind == 9 { return false; }
        if two_answers(p, child, goal, depth + 1) { return true; }
        child = p.nodes[child].next;
    }
    return two_answers(p, n.other, goal, depth + 1);
}

// Both calls are in the walk.
recursive fn only_inside(p: Program&, node: i64, goal: i64, depth: i64) -> bool {
    if node < 0 || depth > 2 { return false; }
    let n: const Node& = p.nodes[node];
    var child = n.first;
    while child >= 0 {
        if only_inside(p, child, goal, depth + 1) || only_inside(p, child, goal + 1, depth + 1) { return true; }
        child = p.nodes[child].next;
    }
    return n.kind == goal;
}

// Both calls come before the walk.
recursive fn only_before(p: Program&, node: i64, goal: i64, depth: i64) -> bool {
    if node < 0 || depth > 2 { return false; }
    let n: const Node& = p.nodes[node];
    if only_before(p, n.other, goal, depth + 1) || only_before(p, n.next, goal, depth + 1) { return true; }
    var child = n.first;
    while child >= 0 {
        if p.nodes[child].kind == goal { return true; }
        child = p.nodes[child].next;
    }
    return false;
}

// Another call chooses where the walk starts.
recursive fn first_link(p: Program&, node: i64, goal: i64, depth: i64) -> bool {
    if node < 0 || depth > 2 { return false; }
    let n: const Node& = p.nodes[node];
    var child = if first_link(p, n.other, goal, depth + 1) { n.first } else { n.next };
    while child >= 0 {
        if first_link(p, child, goal, depth + 1) { return true; }
        child = p.nodes[child].next;
    }
    return n.kind == goal;
}
