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
  } else {
    throw Error(name);
  }
  assert(yes && no && faults);
  console.log(name, {yes, no, faults});
}
