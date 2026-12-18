import assert from "node:assert/strict";

const narrow = [-(2 ** 31), -1, 0, 1, 2, 3, 2 ** 31 - 1];
const wide = [-(1n << 63n), ...narrow.map(BigInt), 1n << 32n, (1n << 63n) - 1n];

// Run the original function, including deliberately invalid reads.
// None of the native tests follows a cycle. The entry tests separately
// check that those inputs are refused before a terminating proof is used.
export function branchingWalk(name, call, programTables) {
  let yes = 0, no = 0, faults = 0;
  function expect(args, result, hit = Boolean(result)) {
    if (result === undefined) {
      assert.throws(() => call(...args), /unexpected import call abort/);
      faults++;
    } else {
      assert.equal(call(...args), result);
      if (hit) yes++;
      else no++;
    }
  }

  if (name === "life_storage_path") {
    for (const kind of [17, 18, 19, 21, 22, 23, -1]) {
      for (const integer of [-1n, 22n, 23n, 24n, (1n << 32n) + 23n]) {
        for (const left of narrow.filter(i => i < 0 || i > 2)) {
          const nodes = [{kind: 22, left: 1}, {kind: 21, left: 2}, {kind, integer, left}];
          const {p, readOnly} = programTables(nodes, [], []);
          readOnly(() => {
            for (const i of wide) {
              // Rows 0 and 1 are a fixed chain to the terminal case.
              const answer = i < 0n ? 0 : i > 2n ? undefined :
                kind === 17 || (kind === 18 && integer === 23n) ? 1 :
                (kind === 21 || kind === 22) && left >= 0 ? undefined : 0;
              expect([p, i], answer);
            }
          });
        }
      }
    }
  } else if (name === "life_frame_for") {
    const symbols = [
      {flags: 2n, owner: 9n}, {flags: 1n, owner: -1n}, {flags: 4n, owner: 42n},
      {flags: 0n, owner: 8n}, {flags: 0n, owner: 9n}, {flags: 0n, owner: 100n},
    ];
    for (const parent of [0n, -1n, 4n, 1n << 32n]) {
      const frames = [{fn: 100n}, {fn: 9n, parent}, {fn: 8n, parent: 1n}, {fn: 42n, parent: 2n}];
      for (const top of [-1n, 0n, 1n, 3n, 4n]) {
        for (const island of [-1n, 1n, 2n, 3n]) {
          const {p, c, bytes, rows, readOnly} = programTables([], [], symbols);
          rows(256, null, 704, frames, [["fn", 0], ["parent", 8]], c);
          bytes.writeBigInt64LE(top, c + 2592);
          bytes.writeBigInt64LE(island, c + 2720);
          function lookup(symbol) {
            if (!symbol) return;
            if ((symbol.flags & 2n) || symbol.owner < 0n) return 0n;
            for (let i = top; i > 0n; i = frames[i].parent) {
              if (!frames[i]) return;
              if (frames[i].fn === symbol.owner) return i;
              if (i === island) break;
            }
            return top;
          }
          readOnly(() => {
            for (const key of [-1n, 0n, 1n, 2n, 3n, 4n, 5n, 6n, 1n << 32n]) {
              const result = lookup(symbols[key]);
              expect([p, c, key], result, result !== top);
            }
          });
        }
      }
    }
  } else if (name === "cg_scalar_only_import") {
    const scalar = k => k === 2n || k === 3n || k === 4n;
    for (const element of wide) {
      const types = [
        {kind: 3n}, {kind: 2n}, {kind: 4n}, {kind: 5n},
        {kind: 7n, length: -1n, element}, {kind: 7n, length: 0n, element},
        {kind: 7n, length: 1n, element}, {kind: 7n, length: -(1n << 63n), element},
      ];
      for (const id of [-1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 2 ** 31 - 1]) {
        for (const next of [-(2 ** 31), -1, 5]) {
          const nodes = [{first: 2}, {first: -1}, {type: 0, next: 3}, {type: id, next}, {first: 10}];
          const {p, readOnly} = programTables(nodes, types, []);
          const type = types[id];
          const ok = scalar(type?.kind) ||
            (type?.kind === 7n && type.length < 0n && scalar(types[type.element]?.kind));
          readOnly(() => {
            expect([p, 0n], !ok ? 0 : next < 0 ? 1 : undefined);
            expect([p, 1n], 1);
            expect([p, 4n], undefined);
            expect([p, -1n], undefined);
          });
        }
      }
    }
  } else if (name === "validation_zero_layout") {
    const pad = 1n << 19n;
    for (const flags of [0n, pad, pad << 1n, -1n]) {
      for (const aux of narrow) {
        for (const next of [-(2 ** 31), -1, 4]) {
          const nodes = [{kind: 8}, {kind: 9}, {flags: pad, aux: 0, next: 3}, {flags, aux, next}];
          const variant = {kind: 8n, declaration: 0n, size: 0n, first: 2n};
          const types = [
            variant, {...variant, size: -1n}, {...variant, declaration: -1n},
            {...variant, declaration: 1n}, {...variant, declaration: 7n},
            {...variant, first: -(1n << 63n)}, {...variant, first: 1n << 32n},
            {kind: 5n, array: 0n, count: 0n}, {kind: 5n, array: 2n, count: 0n},
            {kind: 5n, array: 1n, count: 0n}, {kind: 5n, array: 0n, count: 1n},
          ];
          const {p, readOnly} = programTables(nodes, types, []);
          const empty = !(flags & pad) || aux > 0 ? 0 : next < 0 ? 1 : undefined;
          readOnly(() => {
            [empty, 0, 0, 0, undefined, 1, undefined, 1, 1, 0, 0].forEach((value, i) => {
              expect([p, BigInt(i)], value);
            });
            expect([p, -1n], 0);
            expect([p, 1n << 32n], undefined);
          });
        }
      }
    }
  } else if (name === "life_for_path") {
    const synthetic = 1n << 34n;
    const types = [{kind: 7n}, {kind: 6n}];
    for (const kind of [17, 18, 21, 22]) {
      for (const type of narrow) {
        for (const left of [-1, 2, 4]) {
          for (const flags of [0n, synthetic, synthetic >> 1n]) {
            const nodes = [
              {kind: 18, integer: 23n, flags, left: 1},
              {kind: 18, integer: 49n, left},
              {kind, integer: 0n, type, left: -1},
            ];
            const {p, readOnly} = programTables(nodes, types, []);
            const address = left < 0 ? 1n : !nodes[left] ? undefined :
              (kind !== 21 && kind !== 22) || type < 0 ? 1n :
              !types[type] ? undefined : type === 0 ? 1n : 2n;
            readOnly(() => {
              expect([p, 0n], flags === synthetic ? address : 0n);
              expect([p, 1n], address, address === 2n);
              expect([p, -1n], -1n, false);
              expect([p, 1n << 32n], undefined);
            });
          }
        }
      }
    }
  } else if (name === "life_reached") {
    const types = [{kind: 7n, element: 41n}, {kind: 6n, element: -9n}, {kind: 5n, element: 99n}];
    for (const kind of [17, 18, 21, 22]) {
      for (const type of narrow) {
        for (const base of narrow) {
          const nodes = [
            {kind, integer: 23n, left: 1, type},
            {kind: 22, integer: 0n, left: 2, type: base},
            {kind: 18, integer: 23n, left: -1, type: -3},
            {kind: 21, integer: 0n, left: 7, type: -1},
          ];
          const {p, readOnly} = programTables(nodes, types, []);
          readOnly(() => {
            for (const slot of [0, 1]) {
              const result = kind === 18 ? BigInt(type) :
                !slot && type >= types.length ? undefined :
                !slot && type === 0 ? 41n :
                kind === 17 ? -1n :
                base >= types.length ? undefined :
                base === 0 || base === 1 ? types[base].element : -3n;
              expect([p, 0n, slot], result, result !== -1n);
              expect([p, 3n, slot], undefined);
              expect([p, -1n, slot], -1n, false);
              expect([p, 1n << 32n, slot], undefined);
            }
          });
        }
      }
    }
  } else if (name === "opt_unwrap_wide_cast") {
    const widths = [-(1n << 63n), -1n, 0n, 8n, 32n, 64n, (1n << 63n) - 1n];
    for (const dst of [0n, 1n, 2n, -1n]) {
      for (const src of [0n, 1n]) {
        for (const db of widths) {
          for (const sb of widths) {
            const types = [
              {kind: 3n, flags: dst, count: db},
              {kind: 3n, flags: src, count: sb},
              {kind: 7n, flags: src, count: sb},
            ];
            const nodes = [
              {kind: 45, left: 1, type: 0},
              {kind: 45, left: 2, type: 1},
              {kind: 17, left: -1, type: 1},
              {kind: 45, left: 2, type: 2},
              {kind: 45, left: 2, type: -1},
              {kind: 45, left: 20, type: -1},
              {kind: 45, left: 2, type: 3},
              {kind: 45, left: -1, type: 3},
            ];
            const same = (dst & 1n) === src;
            const unwrap = same ? db >= sb : src === 1n && db > sb;
            const {p, readOnly} = programTables(nodes, types, []);
            readOnly(() => {
              expect([p, 0n], unwrap ? 2n : 0n, unwrap);
              expect([p, 1n], 2n);
              for (const i of [3n, 4n, 7n, -1n]) expect([p, i], i, false);
              for (const i of [5n, 6n, 1n << 32n]) expect([p, i], undefined);
            });
          }
        }
      }
    }
  } else if (name === "check_function_cutoff") {
    const fallback = (1n << 45n) + 77n;
    for (const symbol of narrow) {
      for (const last of [-(1n << 63n), -1n, 6n, 1n << 32n]) {
        const nodes = [
          {symbol: 0, token: 50},
          {symbol: 1, token: -(2 ** 31)},
          {symbol, token: -3},
        ];
        const symbols = [{owner: 1n}, {owner: 2n}, {owner: last}];
        // At node 2, rows 0 and 1 could lead back into the chain.
        // Match them immediately and exercise the cycles in Bend.
        for (const owner of [...wide, last]) {
          if (symbol === 0 && owner !== 1n || symbol === 1 && owner !== 2n) continue;
          for (const start of wide) {
            const {p, c, bytes, readOnly} = programTables(nodes, [], symbols);
            bytes.writeBigInt64LE(start, c + 1424);
            function cutoff(i) {
              if (i < 0n) return fallback;
              if (!nodes[i]) return;
              const {symbol, token} = nodes[i];
              if (symbol < 0) return fallback;
              if (!symbols[symbol]) return;
              const parent = symbols[symbol].owner;
              return parent === owner ? BigInt(token) : cutoff(parent);
            }
            const result = cutoff(start);
            readOnly(() => expect([p, c, owner, fallback], result, result !== fallback));
          }
        }
      }
    }
  } else {
    throw Error(name);
  }
  assert(yes && no && faults);
  console.log(name, {yes, no, faults});
}
