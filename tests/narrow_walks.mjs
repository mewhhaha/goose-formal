import assert from "node:assert/strict";

const min = -(2 ** 31), max = 2 ** 31 - 1;

export function lifetimeWalk(name, call, programTables) {
  let hits = 0, misses = 0, faults = 0;
  const byByte = name === "life_has_bytes";
  function check(alts, starts) {
    const {c, rows, readOnly} = programTables([], [], []);
    rows(160, null, 37, starts.map(first => ({first})), [["first", 0, 32]], c);
    rows(184, null, 27, alts, [["next", 16, 32], ["root", 0, 32], ["byteview", 26, 8]], c);
    function expect(k) {
      let i = starts[k];
      if (i === undefined) return;
      for (let n = 0; i >= 0; n++) {
        assert(n <= alts.length, "cyclic test input");
        const row = alts[i];
        if (!row) return;
        if (byByte ? row.byteview : row.root) return 1;
        i = row.next;
      }
      return 0;
    }
    readOnly(() => {
      for (const k of [-1, starts.length, 2 ** 32, ...starts.keys()]) {
        const wanted = expect(k);
        if (wanted === undefined) {
          assert.throws(() => call(c, BigInt(k)), /unexpected import call abort/);
          faults++;
        } else {
          assert.equal(call(c, BigInt(k)), wanted);
          if (wanted) hits++;
          else misses++;
        }
      }
    });
  }
  check([], []);
  const starts = [min, -128, -1, 0, 1, 2, 3, 4, max];
  check([], starts);
  for (const root of [min, -1, 0, 1, max]) for (const byteview of [0, 1]) {
    const hit = next => ({next, root, byteview});
    check([hit(max), hit(min), {root: 0, byteview: 0, next: 1}, hit(2)], starts);
    for (const size of [1, 7, 64, 512]) {
      const alts = Array.from({length: size}, (_, i) => ({next: i - 1, root: 0, byteview: 0}));
      alts[0] = hit(-1000);
      check(alts, [min, -1, 0, size - 1, size, max]);
    }
  }
  console.log(name, "passed", hits, "hits,", misses, "misses and", faults, "out-of-bounds cases");
}
