const variable = 1, limited = 2, grow = 3, shrink = 4;
const pad = 1n << 19n, root = 1n << 43n, variant = 1n << 31n;

// The layout queries of codegen_c_storage.goose, with one memo entry per
// type and no Wasm involved. A memo entry holds the tag, the flags and the
// two cached numbers of its type.
export function model(types, nodes, memo) {
  const type = i => ({element: -1, count: 0, declaration: -1, first: -1, flags: 0n, size: 4, mode: 0, storage: 0, length: -1, pool: -1,
                      tail: -1, ...types[i]});
  const node = i => ({flags: 0n, next: -1, ...nodes[i]});
  const inside = i => i >= 0 && i < types.length;
  const entry = i => memo.get(i) ?? {tag: -1, flags: 0};
  const get = (i, shift) => entry(i).tag === i ? entry(i).flags >>> shift & 3 : 0;
  const set = (i, shift, code) => {
    const now = entry(i).tag === i ? entry(i) : {...entry(i), tag: i, flags: 0};
    memo.set(i, {...now, flags: (now.flags & ~(3 << shift) | code << shift) >>> 0});
  };
  const save = (i, shift, answer) => { set(i, shift, answer ? 2 : 1); return answer; };
  function* fields(t, padding = false) {
    let at = t.kind === 13 ? t.first : t.declaration >= 0 ? node(t.declaration).first : -1;
    for (; at >= 0; at = node(at).next) if (padding || !(node(at).flags & pad)) yield node(at).type;
  }
  const closed = t => t.mode === 0 || t.mode === limited && t.count >= 0;
  const isRoot = i => i >= 0 && type(i).kind === 8 && type(i).declaration >= 0 &&
    node(type(i).declaration).kind === 5 && (node(type(i).declaration).flags & root) !== 0n;

  function size(i) {
    if (i < 0) return 0;
    const t = type(i), hit = get(i, 0);
    if (hit) return hit - 1;
    let result = 0;
    if (t.kind === 3) result = t.storage ? 1 : 0;
    else if (t.kind === 7) result = t.length === 0 ? 1 : 0;
    else if (t.kind === 5) result = closed(t) ? 0 : t.mode === variable || t.mode === limited ? 1 : 2;
    else if (t.kind !== 9 || t.flags & variant) {
      if (t.kind === 9) result = 1;
      if (t.kind === 8 || t.kind === 9) for (const child of fields(t)) result = Math.max(result, size(child));
      if (result > 0 && isRoot(i)) result = 2;
    }
    set(i, 0, result + 1);
    return result;
  }
  function imageFields(i) {
    const t = type(i);
    if (t.kind === 9 && t.flags & variant) return true;
    if (t.kind === 3) return t.storage !== 0;
    if (t.kind === 7) return t.length === 0;
    if (t.kind === 5) return t.mode === variable || t.mode === limited && t.count < 0 || imageFields(t.element);
    if (t.kind === 8 || t.kind === 9) for (const child of fields(t)) if (imageFields(child)) return true;
    return false;
  }
  function image(i) {
    if (!inside(i)) return false;
    const t = type(i), hit = get(i, 2);
    if (hit) return hit === 2;
    if (t.kind === 5) return save(i, 2, t.mode === variable || t.mode === limited && t.count < 0);
    return save(i, 2, (t.kind === 8 || t.kind === 9) && size(i) === 1 && (t.kind === 9 || imageFields(i)));
  }
  function selfImage(i) {
    if (!inside(i)) return false;
    const t = type(i), hit = get(i, 4);
    if (hit) return hit === 2;
    let ok = false;
    if (t.kind === 8 && size(i) === 1) {
      let own = false, text = false;
      ok = true;
      for (let at = node(t.declaration).first; at >= 0; at = node(at).next) {
        if (node(at).flags & pad) continue;
        const f = type(node(at).type);
        if (f.kind === 7 && f.element === i && f.length > 0 && f.pool < 0) own = true;
        else if (f.kind === 5 && f.mode === variable && f.element === 6 && node(at).next < 0) text = true;
        else if (f.kind !== 3 && f.kind !== 2 || f.storage) { ok = false; break; }
      }
      ok &&= own && text;
    }
    return save(i, 4, ok);
  }
  const run = i => i >= 0 && type(i).kind === 5 && type(i).mode === grow && selfImage(type(i).element);
  function relative(i, own) {
    if (!inside(i)) return false;
    const t = type(i), shift = own ? 10 : 8, hit = get(i, shift);
    if (hit) return hit === 2;
    let result = false;
    if (t.kind === 7) result = t.length >= 0 && (!own || t.pool < 0);
    else if (t.kind === 5) result = closed(t) && relative(t.element, own);
    else if ([8, 9, 13].includes(t.kind)) for (const child of fields(t)) if (relative(child, own)) { result = true; break; }
    return save(i, shift, result);
  }
  function fixed(i) {
    if (!inside(i)) return true;
    const t = type(i), hit = get(i, 12);
    if (hit) return hit === 2;
    let result = true;
    if (t.kind === 3) result = t.storage === 0;
    else if (t.kind === 7) result = t.length !== 0;
    else if (t.kind === 5) result = closed(t) && fixed(t.element);
    else if (t.kind === 9 && t.flags & variant) result = false;
    else if ([8, 9, 13].includes(t.kind)) for (const child of fields(t)) if (!fixed(child)) { result = false; break; }
    return save(i, 12, result);
  }
  function width(i) {
    if (!inside(i)) return 0;
    const t = type(i), old = entry(i);
    if (old.tag === i && old.flags & 1 << 20) return old.width;
    let result = 0;
    if (image(i)) result = 1;
    else if (t.kind === 5) result = [0, variable, limited].includes(t.mode) ? 0 : 1;
    else if (t.kind === 8) for (const child of fields(t)) result += width(child);
    else if (t.kind === 13) for (const child of fields(t, true)) result += width(child);
    else if (t.kind === 9) for (const child of fields(t, true)) result = Math.max(result, width(child));
    set(i, 14, get(i, 14));
    memo.set(i, {...entry(i), flags: (entry(i).flags | 1 << 20) >>> 0, width: result});
    return result;
  }
  function tail(i) {
    if (!inside(i)) return false;
    const t = type(i), hit = get(i, 24);
    if (hit) return hit === 2;
    let result = false;
    if (t.kind === 8 && !isRoot(i) && t.declaration >= 0 && t.tail >= 0 && size(i) === 2) {
      const last = node(t.tail).type;
      const owns = last >= 0 && type(last).kind === 5 && [grow, shrink].includes(type(last).mode) && !run(last);
      const inner = !owns && tail(last);
      let prefix = owns || inner;
      if (prefix) for (let at = node(t.declaration).first; at >= 0 && at !== t.tail; at = node(at).next) {
        if (!(node(at).flags & pad) && (!fixed(node(at).type) || width(node(at).type) !== 0)) { prefix = false; break; }
      }
      if (prefix) {
        const links = inner || owns && relative(type(last).element, true);
        result = relative(i, true) || links;
      }
    }
    return save(i, 24, result);
  }
  // An encoded integer has no size of its own. A root keeps its widest form.
  const component = i => i >= 0 && type(i).kind === 3 && type(i).storage === 1 ? 10n : frame(i);
  function frame(i) {
    if (!inside(i)) return 0n;
    const t = type(i), old = entry(i), last = at => node(at).type;
    if (old.tag === i && old.flags & 1 << 21) return old.frame;
    let result = BigInt(t.size);
    if (image(i)) result = 24n;
    else if (run(i)) result = 32n;
    else if (isRoot(i)) { result = 0n; for (const child of fields(t)) result += component(child); }
    else if (tail(i)) result = 8n + frame(last(t.tail));
    else if (t.kind === 8 && t.declaration >= 0) {
      for (const child of fields(t)) result += frame(child) - BigInt(type(child).size);
    } else if (t.kind === 13) {
      result = 0n;
      for (const child of fields(t, true)) {
        result += type(child).kind === 7 || type(child).kind === 3 && type(child).storage ? 8n : frame(child);
      }
    } else if (t.kind === 9 && t.declaration >= 0) {
      let payload = 0n;
      for (const child of fields(t, true)) { const size = frame(child); if (size > payload) payload = size; }
      result = BigInt(t.length) + payload;
      if (width(i) > 0) result += 8n;
    }
    set(i, 14, get(i, 14));
    memo.set(i, {...entry(i), flags: (entry(i).flags | 1 << 21) >>> 0, frame: result});
    return result;
  }
  return {tail, frame, component};
}
