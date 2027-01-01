import assert from "node:assert/strict";

// The cursor supplies the current kind. Lookahead uses the program's
// tokens, even if the cursor has no slice of its own.
export function deprecated(call, memory) {
  const page = memory.grow(1) * 65536;
  const bytes = Buffer.from(memory.buffer, page, 65536);
  const p = 13, c = 601, text = 1673, tokens = 3069;
  const declarations = new Set([61, 62, 63, 64, 65, 68]);
  const words = ["inline", "checkfree", "trusted", "coro"];
  bytes.fill(0x5c);
  function slice(offset, header, base, n) {
    bytes.writeUInt32LE(page + header, p + offset);
    bytes.fill(0, header, header + 24);
    bytes.writeUInt32LE(page + base, header);
    bytes.writeUInt32LE(n, header + 4);
  }
  bytes.fill(0, c, c + 64);
  slice(12, 971, tokens, 128);
  const current = 3;
  let cases = 0;
  function run({keyword = "deprecated", word = "", kind = 61, left = 0, message = false,
                right = 0, tag = 1, half = 0, cut = 0, damaged = false}) {
    const source = "." + keyword + "/" + word;
    bytes.write(source, text);
    slice(0, 915, text, source.length);
    function token(i, k, start, end) {
      const row = tokens + 32 * i;
      bytes[row + 30] = k;
      bytes.writeInt32LE(start, row + 8);
      bytes.writeInt32LE(end, row + 12);
    }
    token(current, 0, 1, 1 + keyword.length);
    let at = current + 1;
    for (let i = 0; i < left; ++i) token(at++, 255, 0, 0);
    if (message) token(at++, 4, 0, 0);
    for (let i = 0; i < right; ++i) token(at++, 255, 0, 0);
    token(at, kind, 2 + keyword.length, source.length + Number(damaged));
    // A scan beyond the cursor end would see a valid declaration.
    token(at + 1, 61, 0, 0);
    bytes.writeBigInt64LE(BigInt(current), c + 8);
    bytes.writeBigInt64LE(BigInt(at + 1 - cut), c + 16);
    bytes[c + 32] = tag;
    bytes[c + 37] = half;
    const label = `parse_deprecated(${keyword}, ${word}, ${kind}, ${left}, ${message}, ${right}, ${tag}, ${half}, ${cut})`;
    const before = Buffer.from(bytes);
    if (damaged) {
      assert.throws(() => call(page + p, page + c), /unexpected import call abort/, label);
    } else {
      const expected = tag === 1 && !half && !cut && keyword === "deprecated" &&
        (declarations.has(kind) || kind === 1 && words.includes(word));
      assert.equal(call(page + p, page + c), Number(expected), label);
    }
    assert.deepEqual(bytes, before, label);
    ++cases;
  }
  for (const left of [0, 1, 7])
  for (const message of [false, true])
  for (const right of message ? [0, 1, 19] : [0]) {
    const params = {left, message, right};
    for (let kind = 0; kind < 256; ++kind) run({...params, kind});
    for (const word of words) {
      run({...params, kind: 1, word});
      run({...params, kind: 1, word: word + "!"});
      for (let i = 0; i < word.length; ++i) {
        run({...params, kind: 1, word: word.slice(0, i) + "!" + word.slice(i + 1)});
      }
    }
    for (let cut = 1; cut <= left + right + Number(message) + 2; ++cut) run({...params, cut});
    run({...params, tag: 4});
    run({...params, half: 1});
    run({...params, keyword: "deprecate!"});
    run({...params, keyword: "deprecate"});
  }
  run({kind: 1, word: "inline", damaged: true});
  console.log("parse_deprecated", cases, "lookahead and memory cases passed");
}
