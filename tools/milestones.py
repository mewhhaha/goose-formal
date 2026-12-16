"""Measure compiler body coverage from tools/manifest.py --replay full reports."""

import argparse
from collections import defaultdict
import csv
import hashlib
import json
from pathlib import Path


BACKLOG = Path(__file__).resolve().parents[1] / "docs" / "backlog.csv"
# Pinned declaration identities, independent of the checkout directory.
INVENTORY = "420e18fe9269e5886bb95301c9f1b7e38b8e2dd7df386ae5c3efe82a23d24af4"
PILOTS = {
    "M1": "new_node parse_node life_new_set cg_local",
    "M2": "life_fn_owned_by life_par_dec_root",
    "M3": "parse_word parse_ahead parse_from parse_coro",
    "M4": "cg_record add_type check_list_push parse_link",
    "M5": "check_place_root append_child",
    "M6": "wc_load wc_store wa_op cg_ws_pack_hflags",
    "M7": "cc_size_class cc_frame_size",
}
WAVES = {"M9a": 25, "M9b": 50, "M9c": 75, "M9": 100}


def read_report(path):
    report = json.loads(path.read_bytes())
    if report["replay"] != "full":
        raise ValueError(f"{path} requires a full replay")
    rows = report["functions"]
    inventory = sorted((r["root"], Path(r["module"]).name, r["line"], r["function"]) for r in rows)
    if hashlib.sha256(json.dumps(inventory).encode()).hexdigest() != INVENTORY:
        raise ValueError(f"{path} does not match the pinned compiler inventory")
    verified = set()
    for r in rows:
        if r["replayed"]:
            if not (r["source_proof"] and r["wasm_proof"] and r["failure"] is None):
                raise ValueError(f"incomplete proof or projection for {r['function']}")
            verified.add(r["function"])
    if len(verified) != report["totals"]["replayed"]:
        raise ValueError("inconsistent replay total")
    return report["ir_sha256"], inventory, verified


def measure(args):
    ir, inventory, verified = read_report(args.report)
    # Names are unique in this pinned inventory. Retain the root IDs in its digest.
    names = {name for _, _, _, name in inventory}
    with BACKLOG.open(newline="") as stream:
        backlog = list(csv.DictReader(stream))
    identities = {(int(r["root_id"]), r["file"], int(r["line"]), r["function"]) for r in backlog}
    if (len(names) != 2803 or len(backlog) != 2588 or len(identities) != 2588
            or not identities <= set(inventory)):
        raise ValueError("baseline CSV and compiler inventory disagree")
    original = names - {r["function"] for r in backlog}
    required = set(original)
    if args.previous:
        previous_ir, _, previous = read_report(args.previous)
        if previous_ir != ir:
            raise ValueError("cannot compare different checked IR hashes")
        required.update(previous)
    print(f"Replayed {len(verified)}/2803, remaining {len(names - verified)}")
    categories = defaultdict(set)
    for r in backlog:
        categories[r["category"]].add(r["function"])
    print("New replays by original first failure")
    shortfalls = []
    for category, group in categories.items():
        print(f"  {len(group & verified):4}/{len(group):3}  {category}")
        minimum = (len(group) * WAVES.get(args.through, 0) + 99) // 100
        if len(group & verified) < minimum:
            shortfalls.append(f"{category} needs {minimum - len(group & verified)} more")
    stages = {"M0": original, **{k: set(v.split()) for k, v in PILOTS.items()},
              "M8": {r["function"] for r in backlog if r["unverified_direct_callees"] == "0"}}
    for stage, group in stages.items():
        required.update(group)
        print(f"{stage}  {len(group & verified)}/{len(group)}")
        if stage == args.through:
            break
    if args.through in WAVES:
        print(f"{args.through}  at least {WAVES[args.through]}% of each baseline category")
    missing = sorted(required - verified)
    if missing:
        sample = ", ".join(missing[:12])
        shortfalls.insert(0, f"{len(missing)} required bodies missing through {args.through}, including {sample}")
    if shortfalls:
        raise ValueError("\n".join(shortfalls))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    parser.add_argument("--previous", type=Path, help="also retain every replay from this earlier full report")
    parser.add_argument("--through", choices=["M0", *PILOTS, "M8", *WAVES], default="M0")
    try:
        measure(parser.parse_args())
    except (OSError, KeyError, ValueError, TypeError) as error:
        raise SystemExit(f"milestones: {error}")
