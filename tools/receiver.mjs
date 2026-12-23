// Check the storage ranges of an already replayed record receipt.
// Run immediately before the call with no intervening host writes.
// This validates the observed Wasm32 layout, not ownership or value contracts.
function check(ok, message) {
  if (!ok) throw new RangeError(message);
}

function storage(signature, wasm, memory, {stack, limit}) {
  const buffer = memory.buffer;
  check(buffer instanceof ArrayBuffer && buffer.byteLength < 2 ** 32, "expected unshared Wasm32 memory");
  const view = new DataView(buffer);
  const ranges = [];
  function region(label, start, bytes) {
    check(Number.isSafeInteger(start) && start >= 0 && Number.isSafeInteger(bytes) &&
          bytes >= 0 && start + bytes <= view.byteLength, `${label} outside memory`);
    if (bytes === 0) return;
    const end = start + bytes;
    for (const other of ranges) {
      check(end <= other.start || start >= other.end, `${label} overlaps ${other.label}`);
    }
    ranges.push({start, end, label});
  }

  const scratch = wasm.scratch_bytes ?? 0;
  if (scratch) {
    region("scratch", stack, scratch);
    const limits = wasm.frame_limits ?? 1;
    check([0, 1, 2, 3].includes(limits), "unsupported stack bound");
    if (limits & 1) check(Number.isSafeInteger(limit) && limit >= stack + scratch &&
                          limit < 2 ** 32, "scratch exceeds global 10");
    if (limits & 2) check(stack + scratch <= 8 * 1024 * 1024, "scratch exceeds library limit");
  }
  for (const {address, name} of signature.globals ?? []) {
    region(name, address, 1);
    check(view.getUint8(address) < 2, `invalid boolean at ${name}`);
  }
  return {view, region};
}

function checkTables(projected, receiver, revised, view, region, addresses, arena) {
  const tables = [];
  for (const {name, ordinal, offset, table} of projected.observed) {
    if (!table) continue;
    const writable = revised.includes(ordinal);
    check(!table.append && writable === (table.revise === true) &&
          (!writable || table.mode !== "slice"), `inconsistent write role for ${name}`);
    const width = {dynamic: 4, inline: 24, slice: 8, mutable: 8}[table.mode];
    check(Number.isInteger(width) && Number.isInteger(offset) && offset >= 0 &&
          offset + width <= projected.bytes, `invalid table field ${name}`);
    let header = receiver + offset;
    if (table.mode === "dynamic") {
      header = view.getUint32(header, true);
      region(`${name} header`, header, 24);
    }
    if (table.mode === "inline" || table.mode === "dynamic") {
      check(view.getUint32(header + 20, true) === 0, `nonempty pool for ${name}`);
    }
    const data = view.getUint32(header, true);
    const rows = view.getUint32(header + 4, true);
    if (addresses) {
      check(Object.hasOwn(addresses, name) && data === addresses[name], `wrong payload for ${name}`);
    }
    check(Number.isInteger(table.stride) && table.stride > 0, `invalid stride for ${name}`);
    // The proof of a push covers only an array that need not move.
    if (table.push && arena) {
      const control = view.getUint32(header + 8, true);
      region(`${name} control block`, control, 12);
      const cursor = view.getUint32(control, true);
      check(cursor === data + rows * table.stride, `wrong arena cursor for ${name}`);
      check(view.getUint32(control + 8, true) <= cursor && cursor + table.stride <= control, `no free row in ${name}`);
    } else if (table.push) {
      check(view.getUint32(header + 12, true) > rows, `no free row in ${name}`);
    }
    // Never wrap row counts or products to 32 bits during the checks.
    region(`${name} payload`, data, (rows + (table.push ? 1 : 0)) * table.stride);
    // The proofs read a Boolean column as zero or nonzero. The compiled
    // code may compare the whole byte.
    for (const column of table.columns.filter(c => c.type === 1)) {
      for (let at = data + column.offset, end = data + rows * table.stride; at < end; at += table.stride) {
        check(view.getUint8(at) < 2, `invalid boolean in ${name}.${column.name}`);
      }
    }
    tables.push({name, writable, header, data, rows, stride: table.stride});
  }
  return tables;
}

export function checkReceiver({signature, wasm}, memory, receiver, options = {}) {
  const {revision, keyed, projected} = signature;
  // A keyed receipt lists every array that changes. All are embedded.
  const revised = keyed ?? [revision];
  check(Array.isArray(revised) && revised.length > 0 && revised.every(k => Number.isInteger(k) && k >= 0) &&
        (keyed === undefined || revision === undefined) && projected && !projected.others &&
        (keyed !== undefined || !projected.frame_offsets), "expected a single existing-row receiver");
  const {view, region} = storage(signature, wasm, memory, options);
  region("receiver", receiver, projected.bytes);
  const tables = checkTables(projected, receiver, revised, view, region, options.addresses, wasm.push_arena);
  check(tables.filter(t => t.writable).length === revised.length, "expected every writable table");
  return tables;
}

// The receipt selects a single result even if the source signature
// permits multiple mutable parameters. Supply the actual ABI pointers
// in order and the destination address expected by the caller.
export function checkRecordOutput({signature, wasm}, memory, pointers, destination, options = {}) {
  const {receiver, projected} = signature;
  check(Number.isInteger(receiver) && projected?.others?.length > 0 && !signature.results.length,
    "expected a selected record output");
  const records = [projected, ...projected.others];
  check(Array.isArray(pointers) && pointers.length === records.length &&
    receiver >= 0 && receiver < records.length && pointers[receiver] === destination,
    "wrong destination record");
  const {view, region} = storage(signature, wasm, memory, options);
  const tables = [];
  for (const [i, layout] of records.entries()) {
    check(!layout.frame_offsets, "unsupported record frame");
    region(`record ${i}`, pointers[i], layout.bytes);
    const inputs = checkTables(layout, pointers[i], [], view, region, options.addresses?.[i]);
    check(!inputs.length || i !== receiver, "unsupported table in destination");
    tables.push(...inputs);
  }
  return tables;
}
