"""Check literal reads, returned byte views and expanded parser defaults."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import capture, layout, syntax
from integer_slices import reject_code


LABELS = {"check_const_what": 2, "check_const_kind_name": 4, "cg_host_name": 18,
          "cc_physical_load_name": 2, "cc_parallel_range_name": 18}
CHAINS = {"expansion_query": 3, "source_shader_stage": 3, "source_blessed": 4, "parse_at_const_assert": 1, "parse_trusted": 5}
NAMES = ("parse_coro", "parse_from", "parse_linear_qual", "parse_checkfree", "parse_inline", *LABELS, *CHAINS)


def change_byte(module, address):
    sections = layout.Reader(module)
    pos = None
    sections.take(8)
    while sections.i < len(module):
        kind = sections.byte()
        reader = sections.part()
        if kind != 11:
            continue
        for _ in range(reader.u32()):
            mode = reader.u32()
            if mode == 1:
                reader.vector()
                continue
            assert mode == 0 or mode == 2 and reader.u32() == 0
            assert reader.byte() == 0x41
            base = reader.u32()
            assert reader.byte() == 11
            contents = reader.part()
            if base <= address < base + len(contents.data):
                # If two segments overlap, mutate the last initialization.
                pos = contents.base + address - base
    assert pos is not None, "no active segment for the literal"
    changed = bytearray(module)
    changed[pos] ^= 1
    return bytes(changed)


def packed_view(address, length):
    """Encode the positive i64.const for a literal slice."""
    value = (length << 32) | address
    data = bytearray([0x42])
    while value >= 64:
        data.append(128 | (value & 127))
        value >>= 7
    data.append(value)
    return data.hex()


def changed_inputs(directory, changed, *, call=False):
    with tempfile.TemporaryDirectory() as work:
        case = Path(shutil.copytree(directory, Path(work) / "stage"))
        path = case / "receipt.json"
        receipt = json.loads(path.read_bytes())

        def replay(files, error):
            for name in files:
                receipt["artifacts_sha256"][name] = hashlib.sha256((case / name).read_bytes()).hexdigest()
            path.write_text(json.dumps(receipt))
            result = subprocess.run([ROOT / "gooxedo", "replay", path, "--kernel-only"],
                                    text=True, capture_output=True)
            assert result.returncode and error in result.stderr, result.stderr[-350:]

        image = case / "Module.wasm"
        original = image.read_bytes()
        image.write_bytes(changed)
        if call:
            replay(["Module.wasm"], "Wasm instructions differ from the BendTT encoding theorem")
            return
        replay(["Module.wasm"], "saved byte view differs")
        image.write_bytes(original)
        # Swap the symbolic image pointers consistently in the theorem
        # and proof. This preserves the result but breaks ABI binding.
        source = case / "Target.bend"
        text = source.read_text()
        assert text.count(", image0, [") == text.count(", image1, [") == 1
        source.write_text(text.replace(", image0, [", ", temp, [").replace(", image1, [", ", image0, [")
                          .replace(", temp, [", ", image1, ["))
        backend = case / "BACKEND.bend"
        proof = backend.read_text()
        if receipt["function"] == "expansion_query":
            proof = proof.replace("q0,L.defaults()", "q1,L.defaults()").replace("q1,L.same()", "q0,L.same()")
            proof = proof.replace("q0,m,anchor},104n", "q1,m,anchor},104n").replace(
                "q1,m,anchor},115n", "q0,m,anchor},115n")
        else:
            proof = proof.replace("L.vert(),ptr,a}", "L.vert(),ptr,b}").replace(
                "L.frag(),ptr,b}", "L.frag(),ptr,a}")
        backend.write_text(proof)
        subprocess.run(["bend", "Verify.bend", "-o", "Proof.bendtt"], cwd=case, check=True,
                       stdout=subprocess.DEVNULL)
        replay(["Module.wasm", "Proof.bendtt", "Target.bend", "BACKEND.bend"],
               "unexpected Target.inputs argument binding")


def check(directory):
    receipt = json.loads((directory / "receipt.json").read_bytes())
    name = receipt["function"]
    capture.replay_rows(directory)
    subprocess.run(["node", ROOT / "tests/wasm.mjs", directory], check=True)
    evidence = json.loads((directory / "capture.json").read_bytes())
    rows = json.loads((directory / "CheckedRows.json").read_bytes())
    target = receipt["wasm"]
    module = (directory / "Module.wasm").read_bytes()
    layout.audit_layout(module, target, evidence["functions"])
    assert len(target["static_views"]) == (LABELS | CHAINS).get(name, 2 if name == "parse_inline" else 1)
    for view in target["static_views"]:
        changed = change_byte(module, view["address"] + len(view["bytes"]) - 1)
        try:
            layout.audit_layout(changed, target, evidence["functions"])
        except ValueError as exc:
            assert "saved byte view differs" in str(exc), exc
        else:
            raise AssertionError("accepted a different literal in the module")
    if name == "expansion_query":
        from changes import checked_rows, reject_ir, reject_wasm

        assert "classify" in receipt["claims"]
        changed_inputs(directory, changed)
        ir, root, captured = checked_rows(directory)
        nodes = ir["nodes"]
        calls = [n for n in nodes.values() if n["kind"] == 20
                 and n["symbol"] == nodes[captured.evidence["functions"][1]["root"]]["symbol"]]
        assert len(calls) == 3
        mutations = []
        for call in calls:
            field = nodes[nodes[call["first"]]["next"]]
            literal = nodes[field["next"]]
            assert field["type_id"] == 4 and literal["kind"] == 14
            mutations.extend([(field, "type_id", 5), (field, "type_id", 8),
                              (literal, "type_id", 5), (literal, "first", field["id"])])
        reject_ir(ir, root, mutations)
        images = {bytes(v["bytes"]): v["address"] for v in target["static_views"]}
        reject_wasm(directory, receipt, [
            ("different keyword", packed_view(images[b"has_default"], 11), packed_view(images[b"same"], 4)),
            ("node kind as token", "201441c00010fd1741146a410410fd17410410fd17280200ac210342c1",
             "201441c00010fd1741106a410410fd17410410fd17280200ac210342c1"),
            ("stale byte pointer", "200520065a0d0120152005a7", "200520065a0d0120142005a7"),
            ("last byte equality", "460d0041002111", "470d0041002111"),
            ("default tag", "420121020c01", "420221020c01"),
            ("same tag", "420221020c01", "420321020c01"),
            ("linear tag", "420321020c01", "420021020c01"),
        ], goal="body")
        reject_wasm(directory, receipt, [
            ("wrong name kind", "4211520d00", "4212520d00"),
            ("wrong auxiliary field", "201441c00010fd17413c6a", "201441c00010fd1741386a"),
        ], goal="start")
        print(f"{name} rejected {CHAINS[name]} changed literals")
        return
    if name == "parse_trusted":
        assert "matches" in receipt["claims"]
        images = {bytes(v["bytes"]): v["address"] for v in target["static_views"]}
        # Redirect the parse_word call to lex_peek. Both have the same Wasm
        # type, so validation alone cannot detect this change.
        binary = layout.layout(module)
        assert binary.body(341)[1] == binary.body(274)[1]
        at = module.index(bytes.fromhex("10d502"), target["instruction_offset"], target["end_offset"])
        changed_inputs(directory, module[:at] + bytes.fromhex("109202") + module[at+3:], call=True)
        reject_code(directory, receipt, [
            (packed_view(images[b"trusted"], 7) + "10d502", packed_view(images[b"inline"], 6) + "10d502"),
            ("2017423d51", "2017423c51"),  # FN
            ("2017423f520d01", "2017423f510d01"),  # last immediate branch
            ("2017420151047f", "2017420051047f"),  # identifier
            (packed_view(images[b"deprecated"], 10), packed_view(images[b"inline"], 6)),
            ("460d0041002111", "470d0041002111"),  # last byte comparison
        ], "body")
        print(f"{name} rejected a changed call target and {CHAINS[name]} changed literals")
        return
    if name == "parse_at_const_assert":
        assert "matches" in receipt["claims"]
        reject_code(directory, receipt, [
            ("42c50052", "42c60052"),  # CONST
            ("460d0041002105", "470d0041002105"),  # token byte
            ("42027c220c", "42017c220c"),  # second lookahead
            ("422452", "422552"),  # assignment
            ("420d52", "420e52"),  # colon
        ], "body")
        print(f"{name} rejected a changed assert literal")
        return
    if name == "source_blessed":
        assert "names" in receipt["claims"]
        images = {bytes(v["bytes"]): v["address"] for v in target["static_views"]}
        reject_code(directory, receipt, [
            (packed_view(images[b"gfx"], 3), packed_view(images[b"audio"], 5)),
            ("460d0041002105", "470d0041002105"),
            ("88510d004100210e", "88520d004100210e"),
            ("460d004100210e", "470d004100210e"),
        ], "body")
        print(f"{name} rejected {CHAINS[name]} changed literals")
        return
    if name == "source_shader_stage":
        assert "stages" in receipt["claims"]
        images = {bytes(v["bytes"]): v["address"] for v in target["static_views"]}
        reject_code(directory, receipt, [
            (packed_view(images[b"vert"], 4), packed_view(images[b"frag"], 4)),
            ("88510d0041002102", "88520d0041002102"),
            ("460d0041002102", "470d0041002102"),
        ], "checked")
        changed_inputs(directory, changed)
        return
    if name in LABELS:
        assert "exact_text" in receipt["claims"]
        print(f"{name} rejected {LABELS[name]} changed literals")
        if name == "cc_parallel_range_name":
            images = {bytes(v["bytes"]): v["address"] for v in target["static_views"]}

            def literal(key):
                return packed_view(images[key], len(key))

            reject_code(directory, receipt, [
                (literal(b"gp_parse_dispatch"), literal(b"gp_check_dispatch")),
                (literal(b"gp_wasm_range"), literal(b"gp_life_range")),
                ("460d0041002106", "470d0041002106"),
                ("200e450d00", "200e450d01"),
            ], "checked")
        elif name == "cc_physical_load_name":
            images = {bytes(v["bytes"]): v["address"] for v in target["static_views"]}
            reject_code(directory, receipt, [
                ("420751", "420551"),  # wrong storage kind
                ("420051", "420052"),  # nonzero length storage
                (packed_view(images[b"g_packed_load_"], 14), packed_view(images[b"g_load_"], 7)),
            ], "Target.execution")
        if name == "cg_host_name":
            # Redirect "write" to an existing, equally long literal.
            images = {bytes(v["bytes"]): v["address"] for v in target["static_views"]}
            wrong = (packed_view(images[b"write"], 5), packed_view(images[b"abort"], 5))
            reject_code(directory, receipt, [wrong], "execution")
        return
    sources = {int(i): text.encode() for i, text in json.loads((directory / "Sources.json").read_bytes()).items()}
    syntax.check_syntax(evidence, rows, sources, target)
    defaults = [n for n in evidence["nodes"] if n["kind"] == 4 and n["right"] >= 0]
    assert len(defaults) == 1
    default = next(n for n in evidence["nodes"] if n["id"] == defaults[0]["right"])
    actual = next(n for n in evidence["nodes"] if n["token"] == default["token"] and n["id"] != default["id"])
    actual["integer"] += 1
    try:
        syntax.check_syntax(evidence, rows, sources, target)
    except ValueError as exc:
        assert "wrong omitted argument" in str(exc), exc
    else:
        raise AssertionError("accepted the wrong lookahead default")
    print(f"{name} rejected a byte change in each literal and a wrong default")
    if name == "parse_coro":
        # Keep the address and the initialized four bytes, request five.
        view = target["static_views"][0]
        assert len(view["bytes"]) == 4
        address = view["address"]
        wrong = (packed_view(address, 4), packed_view(address, 5))
        reject_code(directory, receipt, [wrong], "Target.execution")


if __name__ == "__main__":
    module = Path(sys.argv[1])
    members = {r["function"]: r["root"] for r in json.loads(module.read_bytes())["functions"]}
    for name in NAMES:
        check(module.parent / f"function-{members[name]}")
