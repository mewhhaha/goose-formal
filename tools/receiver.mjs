// Check the storage ranges of an already replayed record receipt.
// Run immediately before the call with no intervening host writes.
// This validates the observed Wasm32 layout, not ownership or value contracts.
function check(ok, message) {
  if (!ok) throw new RangeError(message);
}

// Types of value arguments, as listed in trusted/capture.py.
const SCALARS = new Set([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]);
const BYTES = 12;

function storage(signature, wasm, memory, {stack, limit}) {
  const buffer = memory.buffer;
  check(buffer instanceof ArrayBuffer && buffer.byteLength < 2 ** 32, "expected unshared Wasm32 memory");
  const view = new DataView(buffer);
  const ranges = [];
  function region(label, start, bytes, shared = false) {
    check(Number.isSafeInteger(start) && start >= 0 && Number.isSafeInteger(bytes) &&
          bytes >= 0 && start + bytes <= view.byteLength, `${label} outside memory`);
    if (bytes === 0) return;
    const end = start + bytes;
    for (const other of ranges) {
      check(end <= other.start || start >= other.end, `${label} overlaps ${other.label}`);
    }
    if (!shared) ranges.push({start, end, label});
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
function checkTables(projected, receiver, revised, view, region, addresses, arena, append, stored = false) {
  const tables = [];
  for (const {name, ordinal, offset, table} of projected.observed) {
    if (!table) continue;
    const writable = stored ? table.revise === true : revised.includes(ordinal);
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
    const bytes = rows * table.stride;
    region(`${name} payload`, data, bytes + (table.push ? table.stride : 0));
    // The proofs read a Boolean column as zero or nonzero. The compiled
    // code may compare the whole byte.
    for (const column of table.columns.filter(c => c.type === 1)) {
      for (let at = data + column.offset, end = data + rows * table.stride; at < end; at += table.stride) {
        check(view.getUint8(at) < 2, `invalid boolean in ${name}.${column.name}`);
      }
    }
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

// A rebuild clears, refills and extends its tables in place, and a function
// can keep the row numbers of a growing table in arrays that grow too. Each
// growing table owns its pool, and the reservation holds every row that it
// has at any time. The caller states the largest lengths, since they depend
// on the program.
function checkGrowing({projected, rebuild, placed}, receiver, view, region, {addresses, lengths}) {
  // Whether a table grows, and the flags that the capture gives it.
  const role = rebuild
    ? k => [k !== rebuild.extent, {revise: k !== rebuild.extent, clear: k === rebuild.table, append: k === rebuild.rows}]
    : k => [k === placed.rows || placed.arrays.includes(k), {grow: placed.arrays.includes(k), append: k === placed.rows}];
  const tables = new Map();
  for (const {name, ordinal, offset, table} of projected.observed) {
    if (!table) continue;
    const [writable, flags] = role(ordinal);
    check(table.mode === "dynamic" && Number.isInteger(table.stride) && table.stride > 0 &&
          ["revise", "clear", "append", "grow"].every(flag => (table[flag] === true) === (flags[flag] ?? false)),
          `inconsistent write role for ${name}`);
    const header = view.getUint32(receiver + offset, true);
    region(`${name} header`, header, 24);
    check(view.getUint32(header + 20, true) === 0, `alias tag for ${name}`);
    const data = view.getUint32(header, true);
    check(!addresses || data === addresses[name], `wrong payload for ${name}`);
    tables.set(ordinal, {name, writable, header, data, rows: view.getUint32(header + 4, true), stride: table.stride});
  }
  const named = rebuild ? [rebuild.table, rebuild.rows, rebuild.extent] : [placed.rows, ...placed.arrays];
  check(named.every(k => tables.has(k)) && (!rebuild || tables.size === 3), "expected the tables of the receipt");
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

// With several records, supply their addresses in order.
export function checkReceiver({signature, wasm}, memory, receiver, options = {}) {
  const {revision, rewrites, keyed, rebuild, placed, projected} = signature;
  // A keyed receipt lists every array that changes. All are embedded.
  const revised = rebuild ? [rebuild.table] : placed ? placed.arrays : rewrites ?? keyed ?? [revision];
  check(Array.isArray(revised) && revised.length > 0 && revised.every(k => Number.isInteger(k) && k >= 0) &&
        (keyed === undefined || revision === undefined) && projected && (keyed !== undefined || !projected.others) &&
        (keyed !== undefined || !projected.frame_offsets), "expected a single existing-row receiver");
  const {view, region} = storage(signature, wasm, memory, options);
  if (projected.others) {
    const records = [projected, ...projected.others];
    const written = signature.receiver ?? records.findIndex(r => !r.name.startsWith("const "));
    check(Array.isArray(receiver) && receiver.length === records.length && written in records,
          "expected the address of every record");
    records.forEach((layout, i) => region(`record ${i}`, receiver[i], layout.bytes));
    return records.flatMap((layout, i) =>
      checkTables(layout, receiver[i], i === written ? revised : [], view, region, options.addresses?.[i]));
  }
  region("receiver", receiver, projected.bytes);
  if (rebuild || placed) return checkGrowing(signature, receiver, view, region, options);
  const tables = checkTables(projected, receiver, revised, view, region, options.addresses, wasm.push_arena,
                             signature.edit_append);
  check(tables.filter(t => t.writable).length === revised.length, "expected every writable table");
  return tables;
}

// The receipt selects a single result even if the source signature
// permits multiple mutable parameters. Supply the actual ABI pointers
// in order and the destination address expected by the caller. A
// Boolean query returns its answer beside that record.
export function checkRecordOutput({signature, wasm}, memory, pointers, destination, options = {}) {
  const {receiver, projected} = signature;
  const answers = signature.results.length === 1 && signature.results[0] === 1;
  // A void update names its receiver only when it has a choice. A query always does.
  check(Number.isInteger(receiver) && projected &&
    (answers || !signature.results.length && projected.others?.length > 0),
    "expected a selected record output");
  const records = [projected, ...(projected.others ?? [])];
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
  // Text in the module's image may overlap other text, but no input.
  for (const {address, bytes} of wasm.static_views ?? []) region("static text", address, bytes.length, true);
  return tables;
}

// Several records may change in one call, or several slices of one record.
// Supply the actual ABI pointers in parameter order. Every record, header and payload needs its own region.
// Pass a {data, length} pair in slices for each byte slice argument. Slices
// may overlap each other, but none of the regions above.
export function checkStores({signature, wasm}, memory, pointers, options = {}) {
  const {stores, projected} = signature;
  const several = stores?.length > 1 && projected?.others?.length > 0;
  const single = stores?.length === 1 && stores[0] === 0 && projected && !projected.others;
  check(Array.isArray(stores) && (several || single) && !signature.results.length, "expected written records");
  const records = [projected, ...projected.others ?? []];
  check(Array.isArray(pointers) && pointers.length === records.length &&
    stores.every(i => Number.isInteger(i) && i >= 0 && i < records.length), "wrong record pointers");
  const {view, region} = storage(signature, wasm, memory, options);
  for (const [i, layout] of records.entries()) {
    check(!layout.frame_offsets, "unsupported record frame");
    region(`record ${i}`, pointers[i], layout.bytes);
  }
  const tables = records.flatMap((layout, i) =>
    checkTables(layout, pointers[i], [], view, region, options.addresses?.[i], undefined, undefined, stores.includes(i)));
  // The parameters list every observed field before the value arguments.
  const values = signature.parameters.slice(records.flatMap(layout => layout.observed).length);
  check(values.every(type => SCALARS.has(type) || type === BYTES), "unsupported argument type");
  const slices = options.slices ?? [];
  check(slices.length === values.filter(type => type === BYTES).length, "expected one range for each byte slice");
  for (const [i, {data, length}] of slices.entries()) region(`slice ${i}`, data, length, true);
  return tables;
}

// The two addresses come from separate exclusive borrows. Use the same
// packed word for this check and for the call, including an empty slice.
export function checkWritableSlice({signature, wasm}, memory, record, slice, options = {}) {
  const {projected, parameters, integer_slices: slices} = signature;
  check(signature.slice_write === 1 && projected && !projected.others && !projected.frame_offsets &&
        projected.observed.every(field => !field.table) && !signature.results.length &&
        slices?.length === 1 && slices[0][1] === 5 && parameters[projected.observed.length] === slices[0][0] &&
        parameters.slice(projected.observed.length + 1).every(type => type === 5),
        "expected a record and writable i64 slice");
  check(typeof slice === "bigint" && (slice === BigInt.asIntN(64, slice) || slice === BigInt.asUintN(64, slice)),
        "expected a packed i64 slice argument");
  const {region} = storage(signature, wasm, memory, options);
  const data = Number(BigInt.asUintN(32, slice));
  const length = Number(BigInt.asUintN(64, slice) >> 32n);
  region("record", record, projected.bytes);
  region("writable slice", data, 8 * length);
  return {data, length};
}

// A slice of byte slices borrows both the header table and the payloads.
// Validate even unused rows. Shared regions may coincide, including with
// the read-only record. Every observation comes from the same memory.
export function checkTextSlices({signature, wasm}, memory, slice, record, options = {}) {
  const {projected, parameters, text_slices: slices} = signature;
  check(projected?.name.startsWith("const ") && !projected.others && !projected.frame_offsets &&
        projected.observed.every(field => SCALARS.has(field.type) && !field.table) &&
        slices?.length === 1 && parameters.length === projected.observed.length + 1 &&
        parameters.at(-1) === slices[0][0] && signature.results.length === 1 && signature.results[0] === BYTES,
        "expected a byte-slice table and a read-only record");
  check(typeof slice === "bigint" && (slice === BigInt.asIntN(64, slice) || slice === BigInt.asUintN(64, slice)),
        "expected a packed i64 slice argument");
  const {region, view} = storage(signature, wasm, memory, options);
  region("record", record, projected.bytes, true);
  const data = Number(BigInt.asUintN(32, slice));
  const length = Number(BigInt.asUintN(64, slice) >> 32n);
  region("slice table", data, 8 * length, true);
  for (let i = 0; i < length; i++) {
    const at = data + 8 * i;
    region(`payload ${i}`, view.getUint32(at, true), view.getUint32(at + 4, true), true);
  }
  return {data, length};
}
