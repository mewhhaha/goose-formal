"""Opt-in #104 checks for the four calls in cg_wire_advance. No caller receipt."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from prefix_frames import HERE, ROOT, MODULE_SHA, manifest, sources
from tools import extractor
from tools.manifest import diagnose
from trusted import bend, capture, kernel, layout, reference, syntax, wasm
from trusted.specializations import checked_json

PAGE_SHA = "573cf093da0db2a57d485d87bf902c9bfafa98899faf4bb4de9a4e4386f767f7"
BODY_SHA = "674b882dac73351583625d23ee7a27b7efa4fad7f00ce70e03b0742e2d6d4147"
NAME, ROOT_ID, INDEX = "cg_wire_advance", 523667, 2159
CALLS = (
    ("cg_get", 466549, 1893, "WireGet"),
    ("wa_const", 466658, 1898, "WireConst"),
    ("wa_op", 466679, 1899, "WireOp"),
    ("cg_set", 466574, 1894, "WireSet"),
)


def arguments(ir):
    # Check the actual symbols under the two inserted dereferences.
    nodes = ir["nodes"]
    root = nodes[ROOT_ID]
    owner, cursor, amount = capture.chain(nodes, root["first"])
    block = nodes[root["right"]]
    assert block["kind"] == 11
    calls = list(capture.chain(nodes, block["first"]))
    assert len(calls) == 4
    for i, (call, (_, callee, _, _)) in enumerate(zip(calls, CALLS)):
        assert call["kind"] == 20 and ir["symbols"][call["symbol"]]["node"] == callee
        dst, arg = capture.chain(nodes, call["first"])
        if i in (0, 3):
            assert arg["kind"] == 17 and arg["symbol"] == cursor["symbol"]
        else:
            assert dst["kind"] == 21 and dst["symbol"] == 464963
            assert nodes[dst["symbol"]]["integer"] == 5
            ref = nodes[dst["left"]]
            assert ref["kind"] == 18 and ref["integer"] == 23
            dst = nodes[ref["left"]]
            if i == 1:
                assert arg["kind"] == 17 and arg["symbol"] == amount["symbol"]
            else:
                assert arg["kind"] == 12 and arg["integer"] == 106
        assert dst["kind"] == 17 and dst["symbol"] == owner["symbol"]


def project(ir, stats, src, files, raw):
    binary = layout.layout(raw)
    ids = layout.checked_indices(ir, binary, stats)
    select = capture.Selector(ir)
    module = ir["sources"].index(str(src))
    assert select.select(NAME, None, module)["id"] == ROOT_ID and ids[ROOT_ID] == INDEX
    reader, sig, meta = binary.body(INDEX)
    assert sig == (b"\x7f\x7e\x7e", b"") and not meta["local_groups"]
    assert kernel.digest(reader.data) == BODY_SHA
    linked = {INDEX, 3069}
    for name, root, index, _ in CALLS:
        cap = select.capture(name, None, module)
        assert cap.evidence["root"] == root and ids[root] == index
        target = wasm.decode(ir, cap, src, ids, binary)
        syntax.check_syntax(cap.evidence, cap.checked_rows, files, target.metadata)
        layout.audit_layout(raw, target.metadata, cap.evidence["functions"])
        if name.startswith("wa_"):
            assert [(g["name"], g["address"]) for g in cap.globals] == [("cg_wide", 23118)]
        linked.update(target.bodies)
    print("Wasm", INDEX, "body at", meta["body_offset"], BODY_SHA)
    return binary, {k: binary.body(k)[0].data for k in linked}


def quote(binary, code):
    def decode(data):
        reader = layout.Reader(data)
        text = wasm.sequence(reader, lambda j: len(binary.body(j)[1][0]), entry=False)
        reader.done()
        return text

    resolver = binary.body(3069)[0]
    raw = resolver.data[resolver.i:]
    # Keep the entire resolver. Abstract only the four calls whose
    # arguments we check, with explicit indices in the sites theorem.
    term = decode(code)
    for (_, _, index, _), var in zip(CALLS, "abcd"):
        symbol = f"callee{index}()"
        assert term.count(symbol) == 1
        term = term.replace(symbol, var)
    return f"""import Base
import ./Wasm.bend as W
import ./Encode.bend as E

def callee3069() -> W.Code:
  {decode(raw)}

def code(a: W.Code,b: W.Code,c: W.Code,d: W.Code) -> W.Code:
  {term}

def resolver() -> {{E.bytes(callee3069()) == {wasm.byte_list(raw)} : List<&2,Nat>}}:
  {{==}}

def encoded(+a: W.Code,+b: W.Code,+c: W.Code,+d: W.Code) ->
  {{E.bytes(code(a,b,c,d)) == {wasm.byte_list(code)} : List<&2,Nat>}}:
  {{==}}
"""


def prove(work, binary, archive):
    reader = binary.body(INDEX)[0]
    code = reader.data[reader.i:]
    target = work / "WireTarget.bend"
    target.write_text(quote(binary, code))
    for src in (ROOT / "src").glob("*.bend"):
        shutil.copyfile(src, work / src.name)
    shutil.copyfile(HERE / "WireAdvance.bend", work / "WireAdvance.bend")
    assert kernel.digest(Path(shutil.which("bend")).read_bytes()) == archive["bend"]["sha256"]
    assert kernel.digest(kernel.kernel_path().read_bytes()) == archive["bendtt"]["sha256"]
    env = dict(os.environ)
    cmd = [*bend.command("bend", work, env), "WireAdvance.bend"]
    subprocess.run([*cmd, "-o", "Proof.bendtt"], cwd=work, env=env, check=True)
    kernel.kernel_check(work)
    book = (work / "Proof.bendtt").read_bytes()
    terms = reference.declarations(book.decode())
    assert {"sites", "access", "borrowed", "witness", "WireTarget_3a_encoded",
            "WireTarget_3a_resolver"} <= terms.keys()
    print("BendTT checked model witness, encoding and argument cuts", kernel.digest(book))

    # Re-encode every edit. A stale byte theorem or a parse error is
    # not evidence that the corresponding argument or order law failed.
    for at, before, after, law in [
        (5, 1, 2, "access"), (18, 5, 9, "borrowed"), (47, 5, 9, "borrowed"),
        (71, 1, 2, "access"), (None, None, None, "sites"),
    ]:
        changed = bytearray(code)
        if at is None:
            changed[36], changed[66] = changed[66], changed[36]
        else:
            assert changed[at] == before
            changed[at] = after
        target.write_text(quote(binary, bytes(changed)))
        result = subprocess.run([*cmd, "--check-only"], cwd=work, env=env, text=True, capture_output=True)
        assert result.returncode == 1 and f"Location: {law}" in result.stdout + result.stderr, law
    print("Rejected changed get/set arguments, both changed code fields and reversed writer calls")


def check(args, archive, work):
    files = sources(archive, args.checkout)
    src = Path(archive["tree"]) / "codegen.goose"
    folder = args.module.parent
    ir = checked_json(folder / "Checked.json", archive["ir_sha256"])
    stats = checked_json(folder / "Stats.json", archive["stats_sha256"])
    assert ir["sources"] == list(archive["sources_sha256"]) and ir["pointer_bytes"] == 4
    assert kernel.digest(files[ir["sources"].index(str(src))]) == (
        "b7ce0b986dd41386ff7c3f6d1a2e24e905c44e6bdb859a5b287788c4d5afc4fb")
    arguments(ir)
    print("Caller projection", diagnose(ir, ROOT_ID, files))
    command = extractor.command((folder / "Checked.json").stat().st_size)
    assert kernel.digest(command[0].read_bytes()) == archive["extractor_sha256"]
    for name, root, _, model in [(NAME, ROOT_ID, INDEX, None), *CALLS]:
        with (folder / "Checked.json").open("rb") as source:
            result = subprocess.run([*command, name, str(root)], stdin=source, capture_output=True)
        if model is None and result.returncode == 1 and result.stderr.startswith(b"gooxedo: "):
            print(result.stderr.decode().strip())
            continue
        result.check_returncode()
        if model is not None:
            (work / (model + ".bend")).write_bytes(result.stdout)
    first = None
    for path, digest in [(folder / "Module.wasm", MODULE_SHA), (args.page_wasm, PAGE_SHA)]:
        raw = path.read_bytes()
        assert kernel.digest(raw) == digest
        binary, bodies = project(ir, stats, src, files, raw)
        if first is None:
            first = bodies
        else:
            assert bodies == first
        subprocess.run(["node", HERE / "wire_advance.mjs"], input=raw, check=True)
    prove(work, binary, archive)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", type=Path)
    parser.add_argument("--expect-manifest", required=True)
    parser.add_argument("--checkout", type=Path, required=True)
    parser.add_argument("--page-wasm", type=Path, required=True)
    args = parser.parse_args()
    archive, original = manifest(args.module, args.expect_manifest)
    with tempfile.TemporaryDirectory() as temp:
        check(args, archive, Path(temp))
    assert args.module.read_bytes() == original
