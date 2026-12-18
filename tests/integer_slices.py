"""Check M2 compiler receipts, then re-encode valid but incorrect Wasm."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import capture, wasm
from trusted.layout import Reader


CHANGES = {
    "wchk_type_is_unlaid": [
        ("4209520d01", "4208520d01"),                  # miss top-level enums
        ("4209510b047f", "4203510b047f"),              # interpret an int as a named element
        ("4200590d00410121020c01", "4200550d00410121020c01"),  # pending when size == 0
        ("420751047f", "420351047f"),                  # follow an integer
        ("422088530541000b450d00", "422088570541000b450d00"),  # element == length
        ("4100480541000b450d00", "41004c0541000b450d00"),  # treat third == 0 as absent
    ],
    "opt_print_arg_pure": [
        ("4207510541000b450d00", "4205510541000b450d00"),  # unwrap an array
        ("4202520d010b4101", "4209520d010b4101"),          # accept an enum
        ("4206510d00", "4206510d01"),                      # skip a slice element
        ("422088530541000b450d00", "422088570541000b450d00"),  # allow element == length
        ("20054202510b2102", "20054203510b2102"),           # drop nested booleans
    ],
    "check_index_value": [
        ("20014200530d00", "20014200530d01"),  # skip the fallback exit
        ("420351054100", "420451054100"),      # choose a float
        ("41f0006a", "41e8006a"),              # pool instead of index_type
        ("200221030c00", "200121030c00"),      # return node instead of fallback
    ],
    "opt_branch_cold": [
        ("420b520d00", "420a520d00"),          # wrong block kind
        ("4100480d00", "41004c0d00"),          # skip last child zero
        ("280200ac22072006", "280200ad22072006"),
        ("4223520d010b410121020c02", "4224520d010b410121020c02"),  # nested continue
    ],
    "opt_array_element": [
        ("420751", "420551"),                      # unwrap arrays as references
        ("420551", "420751"),                      # accept references instead of arrays
        ("41086a410810fd17410810fd172903002102",
         "41106a410810fd17410810fd172903002102"),  # return count instead of element
        ("427f2102", "427e2102"),                  # wrong fallback
    ],
    "life_fn_owned_by": [
        ("280200ac", "280200ad"),  # extend unsigned
        ("410274", "410374"),      # double the stride
        ("208853", "208857"),      # allow index == length
    ],
    "life_par_dec_root": [
        ("410374", "410274"),      # halve the stride
        ("427e20", "427f20"),      # change -2 to -1
        ("208859", "208855"),      # skip only index > length
    ],
}


def check(directory, changes, *, location="Target.execution", byte_result=False, empty_views=False):
    receipt = json.loads((directory / "receipt.json").read_bytes())
    assert {"translation", "preservation", "total", "execution", "certified"} <= receipt["checks"].keys()
    capture.replay_rows(directory)
    subprocess.run(["node", ROOT / "tests/wasm.mjs", directory], check=True)
    reject_code(directory, receipt, changes, location, byte_result, empty_views)


def reject_code(directory, receipt, changes, location, byte_result=False, empty_views=False):
    name = receipt["function"]
    target = receipt["wasm"]
    data = (directory / "Module.wasm").read_bytes()[target["instruction_offset"]:target["end_offset"]]
    arities = dict(target["calls"])

    def quote(body):
        images = wasm.Static(set(), set(), True) if empty_views else None
        if target.get("static_views"):
            images = wasm.Static(set(), set(), True, set())
        return wasm.Body.read(Reader(body), arities.get, [], images, byte_result).declaration(None)

    # Match the CLI's elaborator stack for deep instruction literals. A
    # stack error must never count as a rejection at the requested goal.
    env = os.environ.copy()
    env.setdefault("BUN_JSC_maxPerThreadStackUsage", str(7 * 1024 * 1024))
    original = quote(data)
    source = (directory / "Target.bend").read_text()
    assert source.count(original) == 1
    with tempfile.TemporaryDirectory() as work:
        for path in directory.glob("*.bend"):
            shutil.copyfile(path, Path(work) / path.name)
        for old, new in changes:
            assert data.count(bytes.fromhex(old)) == 1
            changed = data.replace(bytes.fromhex(old), bytes.fromhex(new))
            (Path(work) / "Target.bend").write_text(source.replace(original, quote(changed)))
            result = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=work, text=True,
                                    capture_output=True, env=env)
            out = result.stdout + result.stderr
            if not result.returncode or f"Location: {location}\n" not in out:
                raise AssertionError(f"unexpected verdict for {name} {old}: {out[-500:]}")
    print(f"{name} rejected {len(changes)} mutation(s) at {location}.")


if __name__ == "__main__":
    module = Path(sys.argv[1])
    members = {r["function"]: r["root"] for r in json.loads(module.read_bytes())["functions"]}
    for name, changes in CHANGES.items():
        check(module.parent / f"function-{members[name]}", changes)
