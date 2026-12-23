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

// `append` names the one growing table that a receipt allows beside the
// revised tables. Its row reservation must directly follow the live rows.
function checkTables(projected, receiver, revised, view, region, addresses, append) {
  const tables = [];
  for (const {name, ordinal, offset, table} of projected.observed) {
    if (!table) continue;
    const writable = revised.includes(ordinal);
    const grows = ordinal === append;
    check((table.append === true) === grows && writable === (table.revise === true) &&
          !(grows && (writable || table.mode !== "dynamic")) &&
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
    // Never wrap row counts or products to 32 bits during the checks.
    const bytes = rows * table.stride;
    region(`${name} payload`, data, bytes);
    const entry = {name, writable, header, data, rows, stride: table.stride};
    if (grows) {
      const pool = view.getUint32(header + 8, true);
      region(`${name} allocator`, pool, 12);
      check(view.getUint32(pool, true) === data + bytes && view.getUint32(pool + 8, true) <= data &&
            pool >= data + bytes, `noncontiguous reservation for ${name}`);
      entry.capacity = Math.floor((pool - data - bytes) / table.stride);
      region(`${name} spare rows`, data + bytes, pool - data - bytes);
    }
    tables.push(entry);
  }
  return tables;
}

// A rebuild clears, refills and extends its tables in place. Each one owns
// its pool, and the reservation holds every row that it has at any time. The
// caller states the largest lengths, since they depend on the program.
function checkRebuild({projected, rebuild}, receiver, view, region, {addresses, lengths}) {
  const tables = new Map();
  for (const {name, ordinal, offset, table} of projected.observed) {
    if (!table) continue;
    const writable = ordinal !== rebuild.extent;
    check(table.mode === "dynamic" && Number.isInteger(table.stride) && table.stride > 0 &&
          (table.revise === true) === writable && (table.clear === true) === (ordinal === rebuild.table) &&
          (table.append === true) === (ordinal === rebuild.rows), `inconsistent write role for ${name}`);
    const header = view.getUint32(receiver + offset, true);
    region(`${name} header`, header, 24);
    check(view.getUint32(header + 20, true) === 0, `alias tag for ${name}`);
    const data = view.getUint32(header, true);
    check(!addresses || data === addresses[name], `wrong payload for ${name}`);
    tables.set(ordinal, {name, writable, header, data, rows: view.getUint32(header + 4, true), stride: table.stride});
  }
  check(tables.size === 3, "expected the tables of a rebuild");
  for (const table of tables.values()) {
    const {name, writable, header, data, rows, stride} = table;
    region(`${name} payload`, data, rows * stride);
    if (!writable) continue;
    const pool = view.getUint32(header + 8, true);
    region(`${name} pool`, pool, 12);
    const end = data + rows * stride;
    check(view.getUint32(pool, true) === end && view.getUint32(pool + 8, true) <= data, `wrong cursor for ${name}`);
    const length = lengths?.[name];
    check(Number.isInteger(length) && length >= 0 && length <= 0xffffffff, `expected the largest length of ${name}`);
    const needed = data + Math.max(rows, length) * stride;
    check(needed <= pool, `short reservation for ${name}`);
    region(`${name} spare rows`, end, needed - end);
  }
  return [...tables.values()];
}

export function checkReceiver({signature, wasm}, memory, receiver, options = {}) {
  const {revision, rewrites, projected} = signature;
  const revised = signature.rebuild ? [signature.rebuild.table] : rewrites ?? [revision];
  check(revised.length > 0 && revised.every(k => Number.isInteger(k) && k >= 0) && projected && !projected.others &&
        !projected.frame_offsets, "expected a single existing-row receiver");
  const {view, region} = storage(signature, wasm, memory, options);
  region("receiver", receiver, projected.bytes);
  if (signature.rebuild) return checkRebuild(signature, receiver, view, region, options);
  const tables = checkTables(projected, receiver, revised, view, region, options.addresses, signature.edit_append);
  check(tables.filter(t => t.writable).length === revised.length, "expected exactly the written tables");
  return tables;
}

// The receipt selects a single result even if the source signature
// permits multiple mutable parameters. Supply the actual ABI pointers
// in order and the destination address expected by the caller. A
// Boolean query returns its answer beside that record.
export function checkRecordOutput({signature, wasm}, memory, pointers, destination, options = {}) {
  const {receiver, projected} = signature;
  check(Number.isInteger(receiver) && projected?.others?.length > 0 &&
    (!signature.results.length || signature.results.length === 1 && signature.results[0] === 1),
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
