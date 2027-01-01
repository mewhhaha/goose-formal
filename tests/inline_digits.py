"""Check the integer format sites in the pinned optimized selfhost.

The compiler suite checks each writer as a whole. Running this file also
checks the extracted sites in all seven functions independently.
"""
import gc
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools.generated_proofs import command
from trusted import modulecheck, reference, wasm
import proof_format

FUNCTIONS = {
    "cache_append_int_field": ("cache.goose", 1),
    "cache_append_field": ("cache.goose", 1),
    "cc_stage_caught": ("codegen_c.goose", 2),
    "cc_storage_type": ("codegen_c_storage.goose", 2),
    "ci_array_args": ("codegen_c_images.goose", 3),
    "cc_thread_emit_image": ("codegen_c_threads.goose", 5),
    "ci_emit_type_decls": ("codegen_c_images.goose", 5),
}


def check_writer(folder):
    """Run the actual writer, then re-encode edits to its digit loop."""
    from changes import reject_wasm

    record = json.loads((folder / "receipt.json").read_bytes())
    target = record["wasm"]
    name = record["function"]
    module = (folder / "Module.wasm").read_bytes()
    if name == "ci_array_args":
        bound = ["<", "type_id", ["len", ["field", "p", "types"]]]
        assert "calls" in record["checks"]
        assert record["contracts"]["calls"] == [
            {"index": 1, "function": "cc_array_kind", "requires": bound},
            {"index": 3, "function": "cc_prefix", "requires": bound},
        ]
        assert target["scratch_bytes"] == 280 and target["spare_bytes"] == 194
        assert target["static_views"] == [{"address": 90122, "bytes": [44]}]
        subprocess.run(["node", ROOT / "tests/array_args.mjs", str(target["function_index"])],
                       input=module, check=True)
        reject_wasm(folder, record, [
            ("row copy width", "41b401fc0a0000", "41b001fc0a0000"),
            ("slice kind", "2004420651450d", "2004420751450d"),
            ("slice override", "42052103200c240b", "42042103200c240b"),
        ], goal="BACKEND.select")
        reject_wasm(folder, record, repeated_edits(module, target, name), goal="BACKEND.linked")
        return
    assert name in FUNCTIONS
    subprocess.run(["node", ROOT / "tests/inline_digits.mjs", str(target["function_index"]), name],
                   input=module, check=True)
    if name == "cc_storage_type":
        storage_inputs(folder, record)
    if name == "ci_emit_type_decls":
        declaration_inputs(folder)
    if name in ("cc_thread_emit_image", "cc_stage_caught", "cc_storage_type", "ci_emit_type_decls"):
        changes = repeated_edits(module, target, name)
        reject_wasm(folder, record, changes, goal="BACKEND.linked")
        return
    assert target["scratch_bytes"] == 48
    # linked checks the digit loop. The other parts are cut from the
    # actual program, so each edit must fail the lemma running its part.
    changes = {"BACKEND.linked": [
        ("digit quotient", "420a80", "420a82"),
        ("digit remainder", "420a82", "420a80"),
        ("digit position", "41016b2207200a", "41016a2207200a"),
        ("minus sign", "412d3a", "412b3a"),
    ]}
    if name == "cache_append_field":
        assert "partial" not in record and {"total", "execution"} <= record["checks"].keys()
        assert target["spare_bytes"] == 67 and target["spare_lengths"] == [1, 2]
        cache_inputs(folder)
        changes["InlineLength.prefix"] = [
            ("print the tag length", "2002422088210a", "2001422088210a"),
            ("replace the equals sign", "413d", "413f"),
        ]
        changes["InlineLength.bulk"] = [("repeat the tag as the payload", "2002220a422088a7", "2001220a422088a7")]
        changes["InlineLength.separator"] = [("replace the colon", "413a", "413b")]
        changes["InlineLength.newline"] = [("replace the newline", "410a", "410b")]
    else:
        assert target["spare_bytes"] == 66 and target["spare_lengths"] == [1]
    reject_wasm(folder, record, changes)


def cache_inputs(folder):
    """Distinguish both packed views, every write receiver and all three separators."""
    from changes import checked_rows, reject_ir, tell_apart

    ir, root, capture = checked_rows(folder)
    used = [ir["nodes"][n["id"]] for n in capture.evidence["nodes"]]
    literals = [n for n in used if n["kind"] == 12]
    assert [n["integer"] for n in literals] == [61, 58, 10]
    views = [n for n in used if n["kind"] == 17 and n["type_id"] == 12]
    tag, count, data = views
    assert tag["symbol"] != count["symbol"] == data["symbol"]
    tell_apart(ir, root, capture, [(n, "integer", n["integer"] + 1) for n in literals] + [
        (tag, "symbol", data["symbol"]), (count, "symbol", tag["symbol"]), (data, "symbol", tag["symbol"]),
    ])
    out = [n for n in used if n["kind"] == 17 and n["type_id"] > 0 and n not in views]
    assert len(out) == 6
    reject_ir(ir, root, [(n, "symbol", data["symbol"]) for n in out])


def storage_inputs(folder, record):
    """Distinguish the kind check and the three reads of the stored length."""
    from changes import checked_rows, reject_ir

    assert set(record["claims"]) == {"emit"} and "partial" not in record
    assert {"satisfiable", "total", "execution"} <= record["checks"].keys()
    assert record["contracts"]["entry"]
    ir, root, capture = checked_rows(folder)
    by_text = {}
    for item in capture.evidence["nodes"]:
        word = ir["tokens"][item["token"]]["text"]
        by_text.setdefault(word, []).append(ir["nodes"][item["id"]])
    scale, = by_text["8"]
    kind, = by_text["7"]
    reference, relative, product = by_text["length_storage"][1:]
    assert scale["integer"] == 8 and kind["integer"] == 7
    reject_ir(ir, root, [
        (scale, "integer", 4), (kind, "integer", 6),
        (reference, "symbol", -1), (relative, "symbol", -1), (product, "symbol", -1),
        *((operator, "integer", 38) for operator in by_text["=="]),
        *((operator, "integer", 53) for operator in by_text["&&"]),
    ])


def declaration_inputs(folder):
    """Distinguish every declaration prefix, suffix and occurrence of the ID."""
    from changes import checked_rows, reject_ir, tell_apart

    ir, root, capture = checked_rows(folder)
    used = [ir["nodes"][r["id"]] for r in capture.evidence["nodes"]]
    literals = [n for n in used if n["kind"] == 14]
    values = [n for n in used if n["kind"] == 17 and n["type_id"] == 5]
    assert len(literals) == 10 and len(values) == 5
    reject_ir(ir, root, [(n, "symbol", -1) for n in values])
    tell_apart(ir, root, capture, [(n, "token", other["token"])
                                  for n, other in zip(literals, literals[1:] + literals[:1])])


def repeated_edits(module, target, name):
    """Use the distinct frame setups to change one copy of the loop at a time."""
    if name == "ci_array_args":
        edits = [
            (0, "kind quotient", "420a80", "420a82"),
            (1, "saved count offset", "41106a410810fd17", "41186a410810fd17"),
            (1, "count remainder", "420a82", "420a80"),
            (2, "second comma pointer", "200a2009200b4138", "200a200a200b4138"),
            (2, "prefix argument", "20002002108c16", "20002003108c16"),
            (2, "prefix sign", "412d3a", "412b3a"),
            (2, "reuse the count slot", "200841f4016a", "200841d4016a"),
        ]
        prefix, count = 36, 3
    elif name == "ci_emit_type_decls":
        assert target["scratch_bytes"] == 160 and target["spare_bytes"] == 582
        edits = [
            (0, "size quotient", "420a80", "420a82"),
            (1, "skip remainder", "420a82", "420a80"),
            (2, "write minus sign", "412d3a", "412b3a"),
            (3, "unpack position", "41016b22062007", "41016a22062007"),
            (4, "read reuses the previous slot", "20024180016a", "200241e0006a"),
        ]
        prefix, count = 16, 5
    elif name == "cc_thread_emit_image":
        assert target["scratch_bytes"] == 160 and target["spare_bytes"] == 405
        edits = [
            (0, "first quotient", "420a80", "420a82"),
            (1, "packet argument", "20032109", "20022109"),
            (2, "second type remainder", "420a82", "420a80"),
            (3, "first value minus", "412d3a", "412b3a"),
            (4, "second value position", "41016b22082009", "41016a22082009"),
        ]
        prefix, count = 16, 5
    elif name == "cc_storage_type":
        assert target["scratch_bytes"] == 64 and target["spare_bytes"] == 70
        edits = [
            (0, "width quotient", "420a80", "420a82"),
            (0, "width position", "41016b2207200b", "41016a2207200b"),
            (1, "type ID remainder", "420a82", "420a80"),
            (1, "type ID minus sign", "412d3a", "412b3a"),
        ]
        prefix, count = 0, 2
    else:
        assert target["scratch_bytes"] == 64 and target["spare_bytes"] == 542
        edits = [
            (0, "first count field", "41cc016a", "41d4016a"),
            (0, "first quotient", "420a80", "420a82"),
            (1, "second remainder", "420a82", "420a80"),
            (1, "second position", "41016b22062007", "41016a22062007"),
            (1, "reuse the first frame", "200241206a", "200241006a"),
        ]
        prefix, count = 32, 2
    assert len(target["static_views"]) == {"cc_storage_type": 4, "ci_array_args": 1,
                                            "ci_emit_type_decls": 10}.get(name, 6)
    body = module[target["instruction_offset"]:target["end_offset"]]
    append, = [c["function_index"] for c in target["callees"] if c.get("name") == "$append"]
    sites = proof_format.sites(body, append)
    assert len(sites) == count
    changes = []
    for index, label, old, new in edits:
        site = sites[index]
        raw = body[site.offset - prefix:site.offset] + site.wire
        before, after = bytes.fromhex(old), bytes.fromhex(new)
        assert raw.count(before) == 1, label
        changes.append((label, raw.hex(), raw.replace(before, after).hex()))
    return changes


def compiled_sites(folder):
    cli = command()
    base = Path(os.environ.get("SELFHOST", ROOT.parent / "goose-to-wasm/selfhost")).resolve()
    goosew, _ = cli.compiler()
    options, _, ir = cli.checked_ir(goosew, base / "main.goose", 2, hosted_pages=modulecheck.SELFHOST_PAGES)
    tables = json.loads(ir)
    del ir
    stats, path = folder / "stats.json", folder / "module.wasm"
    cli.run(goosew, *options, base / "main.goose", "--wasm-stats", stats, "-o", path)
    binary = cli.layout(path.read_bytes())
    bindings = cli.checked_indices(tables, binary, json.loads(stats.read_text()))
    sources = [Path(p).resolve() for p in tables["sources"]]
    lookup = cli.Selector(tables)
    found = []
    helper = None
    for name, (module, count) in FUNCTIONS.items():
        source = base / module
        capture = lookup.read(name, None, sources.index(source))
        target = cli.decode(tables, capture, source, bindings, binary)
        body = target.bodies[target.metadata["function_index"]]
        current = proof_format.Helper.from_target(target)
        if helper is None:
            helper = current
        assert helper == current, name
        sites = proof_format.sites(body.instructions, helper.append)
        assert len(sites) == body.code.count("W.Loop{") == count, name
        for site in sites:
            # The decoder can give surrounding calls an inert meaning for
            # this check. Every selected instruction must retain its quote.
            prefix = wasm.quote_sequence(site.ops, "")[:-len(site.ops)]
            assert prefix in body.code and len(site.wire) in (94, 95), (name, site.offset)
        print(name, "signed decimal offsets", [x.offset for x in sites], flush=True)
        found.extend(sites)
    return helper, found


def edits(site):
    # Re-decode the edited bytes at instruction boundaries. Change one
    # i64 operator or the first decrement (the digit, not the minus).
    for name, old, new in (("Quotient", "420a80", "420a82"), ("Remainder", "420a82", "420a80"),
                           ("Position", "41016b22", "41016a22")):
        wire = site.wire.replace(bytes.fromhex(old), bytes.fromhex(new), 1)
        assert wire != site.wire
        changed, = proof_format.sites(wire + b"\x0b", site.append)
        assert changed.wire == wire and changed.ops[10] != site.ops[10]
        yield name, changed


def check(folder, helper, sites):
    for path in (ROOT / "src").glob("*.bend"):
        shutil.copyfile(path, folder / path.name)
    source = proof_format.IMPORTS + helper.quote()
    source += "".join(site.quote(i) + site.proof(i) for i, site in enumerate(sites))
    mutations = dict(edits(sites[0]))
    source += "".join(site.quote(name) for name, site in mutations.items())
    (folder / "Sites.bend").write_text(source)
    subprocess.run(["bend", "Sites.bend", "-o", "Sites.bendtt"], cwd=folder, check=True)
    verify(folder, sites, mutations)


def verify(folder, sites, mutations):
    book = reference.declarations((folder / "Sites.bendtt").read_text())
    assert {"wire__forward", "wire__append", "helper"} <= book.keys()
    for i in range(len(sites)):
        for kind in ("site", "encode", "formatted"):
            assert f"{kind}{i}" in book

    def judge(terms):
        probe = folder / "Probe.bendtt"
        probe.write_text("\n\n".join(terms.values()) + "\n")
        return subprocess.run([os.environ.get("BENDTT", "bendtt"), probe], capture_output=True, text=True)

    original = judge(book)
    assert original.returncode == 0 and original.stdout.strip() == "ALL PROOFS CHECK", original
    print(len(sites), "signed decimal sites checked", flush=True)
    for name in mutations:
        # Keep the byte equality true so only the proof of execution can
        # reject an edit. Use an independent kernel run for each variant.
        changed = book.copy()
        for kind in ("code", "loop", "bytes"):
            old, new = f"{kind}0", f"{kind}{name}"
            changed[old] = book[new].replace(new, old)
            assert changed[old] != book[old], (name, kind)
        result = judge(changed)
        assert (result.returncode == 1 and result.stdout.startswith("SOME PROOFS FAIL\nIn site0:\nexpected: ")
                and "\nobserved: " in result.stdout), (name, result)
        print(name, "edit rejected at the loop proof", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        folder = Path(work)
        helper, sites = compiled_sites(folder)
        gc.collect()
        check(folder, helper, sites)
