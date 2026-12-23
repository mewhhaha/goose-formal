// Look up a class in a frame of a record and then in a list of its own.
import assert from "node:assert/strict";

const top = (1n << 63n) - 1n;
const wrap = v => BigInt.asIntN(64, v);

function ordinal(frames, typed, frame, root) {
  if (frame < 0n || frame >= BigInt(frames.length)) return null; // the bounds check aborts
  const {classes, base} = frames[Number(frame)];
  const own = wrap(3n * base);
  if (root >= classes && root < wrap(classes + own)) return wrap(root - classes);
  const i = typed.indexOf(root);
  return i < 0 ? -1n : wrap(own + BigInt(i));
}

export function classOrdinal(name, call, programTables) {
  const frames = [
    {classes: 0n, base: 0n}, {classes: 5n, base: 2n}, {classes: 4n, base: 1n << 32n},
    // Arithmetic that the entry condition excludes still has to agree.
    {classes: top - 2n, base: 1n}, {classes: -9n, base: top}, {classes: -top, base: -1n},
  ];
  let answers = 0, aborts = 0;
  for (const size of [0, 1, 2, 9, 130]) {
    // The first of two equal roots counts.
    const typed = Array.from({length: size}, (_, i) => i % 7 === 3 ? 4n : BigInt(i) * 11n - 30n);
    if (size) typed[size - 1] = 1n << 33n;
    const {c, bytes, rows, readOnly} = programTables([], [], []);
    rows(256, null, 704, frames, [["classes", 342], ["base", 358]], c);
    const start = 9001; // no alignment is promised
    typed.forEach((root, i) => bytes.writeBigInt64LE(root, start + 8 * i));
    // A read past the end finds a root that no row has.
    bytes.writeBigInt64LE(77n, start + 8 * size);
    const slice = BigInt(size) << 32n | BigInt(start);
    const roots = [0n, 4n, 5n, 7n, 10n, 11n, 77n, -30n, -1n, 1n << 33n, top, top - 1n, -top - 1n];
    readOnly(() => {
      for (const frame of [-top - 1n, -1n, ...frames.keys(), frames.length, 1n << 32n].map(BigInt)) {
        for (const root of roots) {
          const answer = ordinal(frames, typed, frame, root);
          if (answer === null) {
            assert.throws(() => call(c, frame, root, slice), /unreachable|unexpected import call/);
            aborts++;
          } else {
            assert.equal(call(c, frame, root, slice), answer);
            answers++;
          }
        }
      }
    });
  }
  console.log(name, "passed", answers, "class numbers and", aborts, "bounds aborts");
}
