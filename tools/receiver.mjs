// Check the storage ranges of an already replayed revision receipt.
// Run immediately before the call with no intervening host writes.
// This validates the observed Wasm32 layout, not ownership or value contracts.
function check(ok, message) {
  if (!ok) throw new RangeError(message);
}

export function checkReceiver({signature, wasm}, memory, receiver, {addresses, stack, limit} = {}) {
  const {revision, projected} = signature;
  check(Number.isInteger(revision) && revision >= 0 && projected && !projected.others &&
        !projected.frame_offsets, "expected a single existing-row receiver");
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

  region("receiver", receiver, projected.bytes);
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
  const tables = [];
  for (const {name, ordinal, offset, table} of projected.observed) {
    if (!table) continue;
    const writable = ordinal === revision;
    check(!table.append && writable === (table.revise === true) &&
          (!writable || table.mode !== "slice"), `inconsistent write role for ${name}`);
    const width = {dynamic: 4, inline: 24, slice: 8}[table.mode];
    check(Number.isInteger(width) && Number.isInteger(offset) && offset >= 0 &&
          offset + width <= projected.bytes, `invalid table field ${name}`);
    let header = receiver + offset;
    if (table.mode === "dynamic") {
      header = view.getUint32(header, true);
      region(`${name} header`, header, 24);
    }
    if (table.mode !== "slice") {
      check(view.getUint32(header + 20, true) === 0, `nonempty pool for ${name}`);
    }
    const data = view.getUint32(header, true);
    const rows = view.getUint32(header + 4, true);
    if (addresses) {
      check(Object.hasOwn(addresses, name) && data === addresses[name], `wrong payload for ${name}`);
    }
    check(Number.isInteger(table.stride) && table.stride > 0, `invalid stride for ${name}`);
    // Never wrap row counts or products to 32 bits during the checks.
    region(`${name} payload`, data, rows * table.stride);
    tables.push({name, writable, header, data, rows, stride: table.stride});
  }
  check(tables.filter(t => t.writable).length === 1, "expected exactly one writable table");
  return tables;
}
