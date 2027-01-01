// Compare the saved Token, both appends and the later edit to the new Node.
import assert from "node:assert/strict";

export function nameLiteral(call, api) {
  const start = api.memory.grow(1) * 65536;
  const page = Buffer.from(api.memory.buffer, start, 65536);
  const frame = 60000;
  const tokens = 1024, nodes = 16384;
  const counts = {completed: 0, missing: 0, tokenFull: 0, nodeFull: 0};
  function table(offset, header, data, n, stride, room) {
    const cursor = data + n * stride, pool = cursor + room;
    page.writeUInt32LE(start + header, offset);
    page.writeUInt32LE(start + data, header);
    page.writeUInt32LE(n, header + 4);
    page.writeUInt32LE(start + pool, header + 8);
    page.writeUInt32LE(start + cursor, pool);
    page.writeUInt32LE(start + data, pool + 8);
    return {cursor, pool, header, n, stride};
  }
  function publish(expected, {cursor, pool, header, n, stride}, data) {
    expected.copy(expected, cursor, data, data + stride);
    expected.writeUInt32LE(n + 1, header + 4);
    expected.writeUInt32LE(start + cursor + stride, pool);
  }
  const samples = [[0, 0, 0], [1, 17, 1], [21, 7, 32768],
    [-2147483648, -1, 65535], [2147483647, -1, 60000]];
  for (const n of [0, 1, 2, 31, 257]) {
    const length = BigInt(n);
    const indices = new Set([-1n, 0n, length / 2n, length - 1n, length, 1n << 32n, (1n << 63n) - 1n]);
    for (const i of indices) for (const [left, right, source] of samples) {
      for (const [tokenRoom, nodeRoom] of [[31, 64], [32, 63], [32, 64], [96, 128]]) {
        const m = (n + source) % 97;
        page.fill(0x5c);
        api.s.value = start + frame;
        api.l.value = start + 65536;
        const t = table(12, 512, tokens, n, 32, tokenRoom);
        const u = table(16, 768, nodes, m, 64, nodeRoom);
        const valid = 0n <= i && i < length;
        const at = valid ? tokens + 32 * Number(i) : 0;
        if (valid) {
          for (let j = 0; j < 32; ++j) page[at + j] = (j * 73 + source + n) & 255;
          page.writeInt32LE(left, at + 8);
          page.writeInt32LE(right, at + 12);
          page.writeUInt16LE(source, at + 28);
        }
        const expected = Buffer.from(page);
        if (valid) {
          page.copy(expected, frame, at, at + 32);
          expected.writeInt32LE(left, frame + 16);
          expected.writeInt32LE(right - left, frame + 20);
          expected[frame + 30] = 4; // T_STRLIT
          if (tokenRoom >= 32) {
            publish(expected, t, frame);
            // new_node builds its default row before the caller sets type_id.
            expected.fill(0, frame + 32, frame + 48);
            expected.writeInt32LE(14, frame + 48); // N_STRING
            expected.writeInt32LE(n, frame + 52);
            expected.fill(255, frame + 56, frame + 96);
            if (nodeRoom >= 64) {
              publish(expected, u, frame + 32);
              expected.writeInt32LE(12, u.cursor + 48); // TYPE_STRING
            }
          }
        }
        if (valid && tokenRoom >= 32 && nodeRoom >= 64) {
          assert.equal(call(start, i), BigInt(m));
          assert.equal(api.s.value, start + frame);
          counts.completed++;
        } else {
          assert.throws(() => call(start, i), {message: "unexpected import call abort"});
          if (!valid) counts.missing++;
          else if (tokenRoom < 32) counts.tokenFull++;
          else counts.nodeFull++;
        }
        assert(page.equals(expected), `check_name_literal(p, ${i}) memory after token ${i} of ${n}, source ${source}, room ${tokenRoom}/${nodeRoom}`);
      }
    }
  }
  assert(Object.values(counts).every(n => n > 0));
  console.log("Compared literal creation and complete memory pages", counts);
}
