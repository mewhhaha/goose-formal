import assert from "node:assert/strict";

const PAD = 1n << 19n, CONST = 1n << 1n, ROOT = 1n << 43n, TYPE_CONST = 1n << 2n, MUTABLE = 1n << 3n;
const least = -(1n << 63n);

// Run the search and every write of the original function. The oracle
// follows the source and returns undefined for a rejected read. It
// predicts all bytes of the symbol table, including untouched rows.
export function resolveComponent(call, programTables, globals) {
  const text = Buffer.from("alphabetaalphabetb");
  const tokens = [
    [0, 5], [5, 9], [9, 14], [14, 18], [0, 0], // alpha, beta, alpha, betb, empty
    [1, 3, 7, 1], [3, 8, 7, 1], [0, 5, 8, 1], // interned spellings compare by key
    [4, 1], [0, text.length + 1], // invalid spans
  ].map(([start, end, key = 0, kind = 0]) => ({start, end, key, kind}));
  const keyed = t => t?.kind === 1 && t.key > 0;
  const valid = t => !t || (t.start >= 0 && t.start <= t.end && t.end <= text.length);
  const spelling = t => t ? text.subarray(t.start, t.end) : Buffer.alloc(0);
  const get = (rows, i) => i >= 0 ? rows[i] : undefined;

  function same(a, b) {
    if (BigInt(a) === BigInt(b)) return true;
    const x = get(tokens, a), y = get(tokens, b);
    if (keyed(x) && keyed(y)) return x.key === y.key;
    return valid(x) && valid(y) ? spelling(x).equals(spelling(y)) : undefined;
  }

  // The answer, and the changed columns of the selected symbol.
  function reference(nodes, types, symbols, id) {
    const s = get(symbols, id);
    if (!s) return undefined;
    if (s.parent < 0n || s.component >= 0n) return [1];
    const parent = get(symbols, s.parent);
    if (!parent) return undefined;
    if (parent.type < 0n) return [0];
    const type = get(types, parent.type);
    if (!type) return undefined;
    if (type.kind !== 8n || type.declaration < 0n) return [0];
    const root = get(nodes, type.declaration);
    if (!root) return undefined;
    if (root.kind !== 5 || !(root.flags & ROOT) || type.size < 0n) return [0];
    for (let i = root.first; i >= 0; i = nodes[i].next) {
      const field = nodes[i];
      if (!field) return undefined;
      if (field.flags & PAD) continue;
      const match = same(field.token, s.token);
      if (match === undefined) return undefined;
      if (!match) continue;
      if (field.type < 0) return [0];
      const constant = field.flags & CONST || type.flags & TYPE_CONST;
      return [1, {component: BigInt(i), type: BigInt(field.type),
                  flags: constant ? s.flags & ~MUTABLE : s.flags}];
    }
    return [0];
  }

  const seen = {bound: 0, locked: 0, done: 0, no: 0, fault: 0};
  function check(nodes, types, symbols, ids) {
    for (const id of ids) {
      const {p, bytes, rows} = programTables(nodes, types, symbols);
      rows(12, 1213, 32, tokens, [["start", 8, 32], ["end", 12, 32], ["key", 16, 32], ["kind", 30, 8]]);
      rows(0, 1173, 1, Array.from(text, value => ({value})), [["value", 0, 8]]);
      const expected = Buffer.from(bytes);
      const result = reference(nodes, types, symbols, id);
      if (result === undefined) {
        assert.throws(() => call(p, id), /unreachable|unexpected import call abort/);
        seen.fault++;
      } else {
        const [answer, change] = result;
        assert.equal(call(p, id), answer);
        if (change) {
          const row = bytes.readUInt32LE(1133) + 112 * Number(id);
          expected.writeBigInt64LE(change.type, row + 8);
          expected.writeBigInt64LE(change.flags, row + 40);
          expected.writeBigInt64LE(change.component, row + 104);
          seen[change.flags === symbols[id].flags ? "bound" : "locked"]++;
        } else {
          seen[answer ? "done" : "no"]++;
        }
      }
      assert(bytes.equals(expected));
      assert.equal(globals.a.value, 0);
    }
  }

  const symbol = (token, more = {}) =>
    ({token: BigInt(token), type: 77n, flags: -1n, parent: 0n, component: -1n, ...more});
  const owner = symbol(0, {type: 0n, parent: -1n});
  const type = {kind: 8n, declaration: 0n, flags: 0n, size: 0n};
  const root = {kind: 5, flags: ROOT, first: 1};
  const field = (token, next, more = {}) => ({kind: 9, flags: 0n, token, next, type: 3, ...more});
  const chain = [root, field(1, 2), field(0, 3, {flags: PAD, type: 4}), field(3, 4, {flags: CONST, type: 5}),
                 field(2, 5, {type: 2 ** 31 - 1}), field(0, -1, {type: 6})];

  // Every token selects its first field. Padding is skipped, even if its
  // name matches. Later duplicates and broken links are never reached.
  const names = [-1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1n << 32n, least];
  const symbols = [owner, ...names.map(token => symbol(token))];
  const ids = symbols.map((_, i) => BigInt(i));
  for (const flags of [0n, TYPE_CONST, ~TYPE_CONST, -1n]) {
    check(chain, [{...type, flags}], symbols, [...ids, -1n, least, BigInt(symbols.length), 1n << 32n]);
  }
  for (const next of [-1, -(2 ** 31), 6, 2 ** 31 - 1]) {
    check([...chain.slice(0, 5), field(4, next)], [type], symbols, ids);
    check([root, field(5, 2), field(8, 3), field(9, next, {type: -1})], [type], symbols, ids);
  }
  check([root, field(0, 2, {type: -1}), field(0, -1)], [type], [owner, symbol(0)], [1n]);
  for (const first of [-1, 0, 2, 2 ** 31 - 1]) {
    // Row 0 is a field here if the chain starts at the declaration.
    check([{...root, first, token: 1, next: -1, type: 9}], [type], [owner, symbol(1), symbol(1, {parent: 1n})], [0n, 1n, 2n]);
  }

  // The checks before the search, one column at a time.
  for (const parent of [least, -1n, 0n, 1n, 2n, 3n, 1n << 32n]) {
    for (const component of [least, -1n, 0n, 1n]) {
      check(chain, [type], [owner, symbol(1, {parent, component}), symbol(3, {type: -1n})], [1n]);
    }
  }
  for (const kind of [7n, 8n, 9n, (1n << 32n) + 8n]) {
    for (const declaration of [least, -1n, 0n, 1n, 6n, 1n << 32n]) {
      for (const size of [least, -1n, 0n, 8n]) {
        check(chain, [{...type, kind, declaration, size}], symbols, [1n, 3n, 5n]);
      }
    }
  }
  for (const id of [least, -1n, 1n, 1n << 32n]) check(chain, [type], [{...owner, type: id}, symbol(1)], [1n]);
  for (const flags of [0n, ROOT, ~ROOT, -1n]) {
    for (const kind of [4, 5, 6, -(2 ** 31)]) check([{...root, flags, kind}, ...chain.slice(1)], [type], symbols, [3n, 5n]);
  }
  // A symbol can name itself as the owner. Its old type is read first.
  check(chain, [type], [symbol(3, {type: 0n, flags: MUTABLE})], [0n]);
  for (const flags of [0n, MUTABLE, ~MUTABLE, 1n << 63n, (1n << 62n) + MUTABLE]) {
    check(chain, [type], [owner, symbol(3, {flags: BigInt.asIntN(64, flags)})], [1n]);
  }
  assert(Object.values(seen).every(n => n > 0));
  console.log("check_resolve_component bound", seen.bound + seen.locked, "fields,", seen.locked, "of them now constant, with",
              seen.done, "finished symbols,", seen.no, "refusals and", seen.fault, "faults");
}
