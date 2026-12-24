"""Check what a counting writer behind a cached query may read.

The query and the writers are the compiler's own functions. Each writer
below is added to a copy of its source. As in field_order.py, a read of
the output field between two appends has to be refused, here for a record
that is the second parameter.
"""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import field_order

START = "let address = cc_ref_start(f); "
SET = "let address = cc_ref_temp(f); cc_set(f, address); "
ACCEPTED = {
    "query_plain": SET + 'cc_text(f.out, "a"); cc_id(f.out, "b", value);',
    "query_condition": START + 'cc_text(f.out, "a"); if f.serial > 5 { cc_text(f.out, "b"); }',
}
REJECTED = {
    "query_length": SET + 'cc_text(f.out, "a"); cc_id(f.out, "b", f.out.len);',
    "query_first_length": SET + 'cc_id(f.out, "b", f.out.len);',
    "query_length_condition": START + 'cc_text(f.out, "a"); if f.out.len > 0 { cc_text(f.out, "b"); }',
}


def check(selfhost):
    selfhost = Path(selfhost).resolve()
    goosew = os.environ.get("GOOSEW", field_order.ROOT / ".tools/goose-to-wasm/build/bin/goosew")
    source = "".join(f"""
fn {name}(p: Program&, f: CcBody&, value: i64, type_id: i64) -> i64 {{
    if cc_image_type(p, type_id) {{ {body} return address; }}
    return cc_temporary_ref(f, value);
}}
""" for name, body in {**ACCEPTED, **REJECTED}.items())
    with tempfile.TemporaryDirectory() as folder:
        copy = Path(folder) / "selfhost"
        shutil.copytree(selfhost, copy)
        (Path(folder) / "native").symlink_to(selfhost.parent / "native")
        with (copy / "codegen_c.goose").open("a") as out:
            out.write(source)
        data = subprocess.check_output([goosew, "--library", "-O2", "--check", "--dump-ir", copy / "main.goose"],
                                       stderr=subprocess.DEVNULL)
    ir = json.loads(data)
    sys.setrecursionlimit(20000)
    nodes = {ir["tokens"][n["token"]]["text"]: n["id"] for n in ir["nodes"] if n["kind"] == 3}
    for name in (*ACCEPTED, *REJECTED):
        for label, (accepted, why) in [("capture", field_order.capture_accepts(ir, nodes[name])),
                                       ("lower", field_order.lower_accepts(data, name, nodes[name]))]:
            if accepted != (name in ACCEPTED):
                raise AssertionError(f"{label}: {name}: {why or 'accepted'}")
            if name in REJECTED and "read of the output field between appends" not in why:
                raise AssertionError(f"{label}: {name} was rejected for another reason: {why}")
    print("Rejected", len(REJECTED), "writers behind a query in both extractors and accepted", len(ACCEPTED))


if __name__ == "__main__":
    check(sys.argv[1])
