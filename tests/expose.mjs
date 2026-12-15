export function expose(module, index, kind = 0, name = "x") {
  let i = 8;
  function encode(n) {
    const bytes = [];
    do {
      const byte = n & 127;
      n >>>= 7;
      bytes.push(n ? byte | 128 : byte);
    } while (n);
    return bytes;
  }
  function uleb() {
    let n = 0, bit = 0, v;
    do {
      v = module[i++];
      n |= (v & 127) << bit;
      bit += 7;
    } while (v & 128);
    return n;
  }
  while (i < module.length) {
    const start = i;
    const id = module[i++];
    const size = uleb();
    if (id === 7) {
      const end = i + size;
      const count = uleb();
      const header = [...encode(count + 1), 1, name.charCodeAt(0), kind, ...encode(index)];
      return Buffer.concat([module.subarray(0, start),
        Buffer.from([7, ...encode(header.length + end - i), ...header]), module.subarray(i)]);
    }
    i += size;
  }
  throw Error("missing Wasm export table");
}
