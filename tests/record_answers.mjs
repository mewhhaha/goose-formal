import assert from "node:assert/strict";
import { checkRecordOutput } from "../tools/receiver.mjs";

const fault = /unreachable|unexpected import call/;

// Compare all of memory after each call. A fault must keep the stores
// that precede it, and a normal return must not touch any other field.
function compare(run, memory, expected, update) {
  let answer;
  try {
    answer = update(expected);
  } catch (e) {
    if (!(e instanceof RangeError)) throw e;
    assert.throws(run, fault);
  }
  if (answer !== undefined) assert.equal(run(), Number(answer));
  assert(Buffer.from(memory.buffer).equals(expected));
  return answer;
}

export function recordAnswers(name, call, memory, signature, wasm) {
  const limits = 4099, key = 4211;
  const bytes = Buffer.from(memory.buffer);
  const words = [-(1n << 63n), -1n, 0n, 1n, 7n, 1n << 32n, (1n << 63n) - 1n];
  let count = 0;
  for (const stop of words) for (const id of words) for (const field of words) for (const ref of [0, 1]) {
    for (const flag of name === "publish_key" ? [0, 1] : [1]) {
      bytes.fill(0x5b, limits - 1, key + 18);
      bytes.writeBigInt64LE(stop, limits);
      bytes.writeBigInt64LE(3n, key);
      bytes.writeUInt8(ref, key + 8);
      bytes.writeBigInt64LE(field, key + 9);
      const expected = Buffer.from(bytes);
      checkRecordOutput({signature, wasm}, memory, [limits, key], key);
      compare(() => name === "publish_key" ? call(limits, key, id, flag) : call(limits, key, id), memory, expected, out => {
        if (name === "relay_key") {
          out.writeBigInt64LE(0n, key + 9);
          if (id === 0n) return false;
        }
        out.writeBigInt64LE(id < 0n ? -1n : id, key);
        if (id < 0n || id >= stop) return false;
        if (flag) out.writeBigInt64LE(id, key + 9);
        out.writeUInt8(flag, key + 8);
        return out.readBigInt64LE(key + 9) === id;
      });
      count++;
    }
  }
  assert.throws(() => checkRecordOutput({signature, wasm}, memory, [limits, key], limits), /wrong destination/);
  console.log(name, count, "answers matched with the whole record");
}

// Follow the source with checked reads. Links only go to earlier rows
// or outside the table, so every generated input terminates or faults.
export function indexKey(call, memory, programTables, signature, wasm) {
  const o = 541, facts = 601, state = 1201;
  const read = (rows, i) => {
    if (i < 0 || i >= rows.length) throw new RangeError("missing row");
    return rows[i];
  };
  let seed = 205;
  const pick = xs => {
    seed = (Math.imul(seed, 1103515245) + 12345) >>> 0;
    return xs[(seed >>> 16) % xs.length];
  };
  const totals = {name: 0, member: 0, reference: 0, miss: 0, fault: 0};
  for (let round = 0; round < 1500; round++) {
    const types = Array.from({length: 3}, () => ({kind: pick([3n, 3n, 7n]), count: pick([32n, 64n]), flags: pick([0n, 1n])}));
    const symbols = Array.from({length: 4}, () => ({type: pick([-1n, 0n, 1n, 1n, 2n, 2n, 2n, 9n]), flags: pick([0n, 0n, 1n, 2n, 128n])}));
    const flags = Array.from({length: pick([2, 4, 4, 5])}, () => pick([0, 0, 1, 2, 4]));
    const nodes = Array.from({length: 7}, (_, i) => ({
      kind: i < 3 ? pick([17, 17, 17, 18]) : pick([17, 18, 21, 21, 21, 45]), integer: pick([23n, 23n, 22n]),
      left: pick([i - 1, i - 1, i - 1, i - 2, -1, 40]), type: pick([0, 1, 2, -1]), symbol: pick([0, 0, 1, 1, 2, 2, 3, 3, -1, 4]),
    }));
    const {p, bytes} = programTables(nodes, types, symbols);
    bytes.fill(0x5b, o, state + 273);
    // The table headers built above lie between these regions.
    programTables(nodes, types, symbols);
    bytes.writeUInt32LE(facts, o);
    bytes.writeUInt32LE(flags.length, o + 4);
    flags.forEach((flag, i) => bytes.writeUInt32LE(flag, facts + 16 * i));
    const safe = s => {
      if (s < 0 || s >= symbols.length || symbols[s].flags & 130n) return false;
      return s < flags.length && !(flags[s] & 4);
    };
    for (const node of [-1n, 0n, 3n, 4n, 5n, 6n, 7n, 1n << 32n]) {
      const expected = Buffer.from(bytes);
      checkRecordOutput({signature, wasm}, memory, [p, o, state], state);
      let kind = "miss";
      const answer = compare(() => call(p, o, state, node), memory, expected, out => {
        const symbol = state + 255, field = state + 263, ref = state + 271;
        const miss = () => { out.writeBigInt64LE(-1n, symbol); return false; };
        let i = Number(node);
        while (i >= 0 && read(nodes, i).kind === 45 && nodes[i].left >= 0) {
          const dst = nodes[i].type, src = read(nodes, nodes[i].left).type;
          if (dst < 0 || src < 0 || types[dst].kind !== 3n || types[src].kind !== 3n) break;
          const same = types[src].flags === types[dst].flags;
          const wider = types[dst].count - types[src].count;
          if (!(same ? wider >= 0n : types[src].flags && wider > 0n)) break;
          i = nodes[i].left;
        }
        if (i < 0) return miss();
        const n = nodes[i];
        if (n.kind === 17 && n.symbol >= 0 && safe(n.symbol)) {
          out.writeBigInt64LE(BigInt(n.symbol), symbol);
          out.writeBigInt64LE(-1n, field);
          out[ref] = 0;
          kind = "name";
          return true;
        }
        if (n.kind !== 21 || n.symbol < 0 || n.left < 0) return miss();
        let base = n.left;
        while (base >= 0 && read(nodes, base).kind === 18 && nodes[base].integer === 23n) base = nodes[base].left;
        if (base < 0 || nodes[base].kind !== 17 || nodes[base].symbol < 0) return miss();
        const s = nodes[base].symbol;
        if (!safe(s) || flags[s] & 2) return miss();
        out.writeBigInt64LE(BigInt(s), symbol);
        out.writeBigInt64LE(BigInt(n.symbol), field);
        const type = Number(symbols[s].type);
        out[ref] = Number(type >= 0 && read(types, type).kind === 7n);
        kind = out[ref] ? "reference" : "member";
        return true;
      });
      totals[answer === undefined ? "fault" : kind]++;
      assert(expected.copy(bytes) === bytes.length);
    }
  }
  assert(Object.values(totals).every(n => n > 50), JSON.stringify(totals));
  console.log("opt_index_key_into matched", JSON.stringify(totals));
}

// Follow opt_array_path_into with checked reads. It returns the kind of
// path that it published into the state record.
function publishPath(out, state, {nodes, types, symbols, flags}, node) {
  const read = (rows, i) => {
    if (i < 0 || i >= rows.length) throw new RangeError("missing row");
    return rows[i];
  };
  const unwrap = i => {
    while (i >= 0 && read(nodes, i).kind === 18 && nodes[i].integer === 23n) i = nodes[i].left;
    return i;
  };
  const symbol = state + 229, field = state + 237, constant = state + 245;
  const miss = () => { out.writeBigInt64LE(-1n, symbol); return "miss"; };
  const i = unwrap(Number(node));
  if (i < 0) return miss();
  const n = nodes[i];
  if (n.kind === 17 && n.symbol >= 0) {
    const s = n.symbol, {flags: bits, type} = read(symbols, s);
    out.writeBigInt64LE(BigInt(s), symbol);
    out.writeBigInt64LE(-1n, field);
    out[constant] = Number(!(bits & 10n) && type >= 0n && read(types, Number(type)).kind === 6n &&
      s < flags.length && !(flags[s] & 6));
    return out[constant] ? "constant" : "changing";
  }
  if (n.kind !== 21 || n.symbol < 0 || n.left < 0) return miss();
  const base = unwrap(n.left);
  if (base < 0 || nodes[base].kind !== 17 || nodes[base].symbol < 0) return miss();
  const s = nodes[base].symbol;
  if (s >= flags.length || flags[s] & 6 || read(symbols, s).flags & 2n || symbols[s].type < 0n) return miss();
  out.writeBigInt64LE(BigInt(s), symbol);
  out.writeBigInt64LE(BigInt(n.symbol), field);
  out[constant] = 0;
  return "member";
}

// A member can only name a stable base. A name is always a path, and its
// flag says whether the slice it holds can change.
export function arrayPath(call, memory, programTables, signature, wasm) {
  const o = 541, facts = 601, state = 1201;
  let seed = 206;
  const pick = xs => {
    seed = (Math.imul(seed, 1103515245) + 12345) >>> 0;
    return xs[(seed >>> 16) % xs.length];
  };
  const totals = {constant: 0, changing: 0, member: 0, miss: 0, fault: 0};
  for (let round = 0; round < 2000; round++) {
    const types = Array.from({length: 3}, () => ({kind: pick([6n, 6n, 7n, 6n + (1n << 32n)])}));
    const symbols = Array.from({length: 4}, () => ({type: pick([-1n, 0n, 1n, 1n, 2n, 2n, 9n]), flags: pick([0n, 0n, 1n, 2n, 8n])}));
    const flags = Array.from({length: pick([1, 3, 4, 5])}, () => pick([0, 0, 0, 1, 2, 4]));
    const nodes = Array.from({length: 7}, (_, i) => ({
      kind: i < 3 ? pick([17, 17, 17, 18]) : pick([17, 18, 18, 21, 21, 21]), integer: pick([23n, 23n, 23n, 22n]),
      left: pick([i - 1, i - 1, i - 1, i - 2, -1, 40]), symbol: pick([0, 0, 1, 1, 2, 2, 3, 3, -1, 4]),
    }));
    const {p, bytes} = programTables(nodes, types, symbols);
    bytes.fill(0x5b, o, state + 273);
    // The table headers built above lie between these regions.
    programTables(nodes, types, symbols);
    bytes.writeUInt32LE(facts, o);
    bytes.writeUInt32LE(flags.length, o + 4);
    flags.forEach((flag, i) => bytes.writeUInt32LE(flag, facts + 16 * i));
    for (const node of [-1n, 0n, 3n, 4n, 5n, 6n, 7n, 1n << 32n]) {
      const expected = Buffer.from(bytes);
      checkRecordOutput({signature, wasm}, memory, [p, o, state], state);
      let kind = "miss";
      const answer = compare(() => call(p, o, state, node), memory, expected, out => {
        kind = publishPath(out, state, {nodes, types, symbols, flags}, node);
        return kind !== "miss";
      });
      totals[answer === undefined ? "fault" : kind]++;
      assert(expected.copy(bytes) === bytes.length);
    }
  }
  assert(Object.values(totals).every(n => n > 50), JSON.stringify(totals));
  console.log("opt_array_path_into matched", JSON.stringify(totals));
}

// The length of an array is the call len(a) or the member a.len. Both
// name the path of a, and every other node is a miss.
export function lenTarget(call, memory, programTables, tableHeader, signature, wasm) {
  const o = 541, facts = 601, state = 1201, tokenRows = 1601, text = 1931;
  const read = (rows, i) => {
    if (i < 0 || i >= rows.length) throw new RangeError("missing row");
    return rows[i];
  };
  let seed = 1768;
  const pick = xs => {
    seed = (Math.imul(seed, 1103515245) + 12345) >>> 0;
    return xs[(seed >>> 16) % xs.length];
  };
  const letters = Buffer.from("xlenlens");
  // The last three rows are not slices of the text.
  const tokens = [[1, 4], [4, 7], [1, 3], [4, 8], [0, 3], [2, 2], [3, 1], [-1, 2], [4, 9]];
  const totals = {called: 0, member: 0, unnamed: 0, spelling: 0, miss: 0, fault: 0};
  for (let round = 0; round < 3000; round++) {
    const types = Array.from({length: 3}, () => ({kind: pick([6n, 6n, 7n])}));
    const symbols = Array.from({length: 5}, () => ({type: pick([0n, 1n, 1n, 2n, 2n, -1n, 9n]),
      flags: pick([0n, 64n, 64n, 66n, 72n]), index: pick([21n, 21n, 21n, 21n, 20n, 21n + (1n << 32n)])}));
    const flags = Array.from({length: pick([3, 5, 5, 6])}, () => pick([0, 0, 0, 1, 2, 4]));
    const nodes = Array.from({length: 8}, (_, i) => ({
      kind: i < 3 ? pick([17, 17, 17, 18]) : i < 5 ? pick([17, 18, 21, 21]) : pick([20, 20, 21, 21, 18]),
      integer: pick([23n, 23n, 23n, 22n]), token: pick([0, 0, 1, 1, 1, 2, 3, 4, 5, 6, 7, 8, -1, 9]),
      first: pick([i - 1, i - 2, 3, 4, 2, -1, 40]), next: pick([-1, -1, -1, -1, 0]),
      left: pick([i - 1, i - 1, i - 1, i - 2, -1, 40]), symbol: i < 5 ? pick([0, 1, 2, 3, 4, -1, 5]) : pick([0, 1, 2, 3, 4, -1, -1, -1, -1, -1, 5]),
    }));
    const {p, bytes} = programTables(nodes, types, symbols);
    bytes.fill(0x5b, o, 2001);
    programTables(nodes, types, symbols);
    bytes.writeUInt32LE(1501, p);
    bytes.writeUInt32LE(1541, p + 12);
    tableHeader(bytes, 1501, text, letters.length);
    tableHeader(bytes, 1541, tokenRows, tokens.length);
    letters.copy(bytes, text);
    tokens.forEach(([lo, hi], i) => {
      bytes.writeInt32LE(lo, tokenRows + 32 * i + 8);
      bytes.writeInt32LE(hi, tokenRows + 32 * i + 12);
    });
    bytes.writeUInt32LE(facts, o);
    bytes.writeUInt32LE(flags.length, o + 4);
    flags.forEach((flag, i) => bytes.writeUInt32LE(flag, facts + 16 * i));
    // A name outside the table is empty, so it is not len.
    const spelled = token => {
      if (token < 0 || token >= tokens.length) return false;
      const [lo, hi] = tokens[token];
      if (lo < 0 || hi < lo || hi > letters.length) throw new RangeError("invalid token");
      return letters.subarray(lo, hi).equals(Buffer.from("len"));
    };
    for (const node of [-1n, 1n, 3n, 5n, 6n, 7n, 8n, 1n << 32n]) {
      const expected = Buffer.from(bytes);
      checkRecordOutput({signature, wasm}, memory, [p, o, state], state);
      let kind = "miss";
      const answer = compare(() => call(p, o, state, node), memory, expected, out => {
        const found = (i, name) => {
          const path = publishPath(out, state, {nodes, types, symbols, flags}, i);
          kind = path === "miss" ? "unnamed" : name;
          return path !== "miss";
        };
        const miss = () => { out.writeBigInt64LE(-1n, state + 229); return false; };
        if (node < 0n) return miss();
        const n = read(nodes, Number(node));
        if (n.kind === 20 && n.symbol >= 0) {
          const {flags: bits, index} = read(symbols, n.symbol);
          if (bits & 64n && index === 21n && n.first >= 0 && read(nodes, n.first).next < 0) return found(n.first, "called");
        }
        if (n.kind === 21 && n.symbol < 0) {
          if (spelled(n.token)) return found(n.left, "member");
          kind = "spelling";
        }
        return miss();
      });
      totals[answer === undefined ? "fault" : kind]++;
      assert(expected.copy(bytes) === bytes.length);
    }
  }
  // The compared text belongs to the module. No argument can cover it.
  const [literal] = wasm.static_views;
  const {p} = programTables([], [], []);
  const overlap = literal.address - 229;
  assert.throws(() => checkRecordOutput({signature, wasm}, memory, [p, o, overlap], overlap), /static text/);
  assert(Object.values(totals).every(n => n > 50), JSON.stringify(totals));
  console.log("opt_len_target_into matched", JSON.stringify(totals));
}
