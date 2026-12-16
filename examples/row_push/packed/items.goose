struct Item { flags: i32 = 0, value: i64, key: i32, start: i32 = 0, end: i32 = 0 }
struct Table { flag: i64 = 0, items: Item[>..]& }

fn add_item(p: Table&) -> i64 {
    let i = p.items.len;
    p.items.push(Item { value: 0, key: 0 });
    return i;
}

fn revise_item(p: Table&, key: i64, value: i64) -> i64 {
    let i = add_item(p);
    p.items[i].key = key as i32;
    p.items[i].value = value;
    return i;
}

export fn example(k: i64, v: i64) -> i64 {
    var items: Item[>..] = [];
    var t = Table { items: items };
    return revise_item(t, k, v);
}
