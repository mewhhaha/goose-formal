struct Link { target: i64 }
struct Item { code: i64 }
root struct Tables { links: Link[>..], items: Item[>..] }

fn lookup(t: const Tables&, id: i64) -> bool {
    let n = t.links[id].target;
    if n < 0 { return false; }
    return t.items[n].code == 7;
}
