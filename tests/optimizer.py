"""Check the observed prefixes, then try changing order and losing a failure."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from trusted import guards, optimizer
from trusted.kernel import digest, kernel_check


def checked(source):
    local = Path(__file__).resolve().parents[2] / "goose-to-wasm/build/bin/goosew"
    compiler = os.environ.get("GOOSEW", local if local.is_file() else "goosew")
    return json.loads(subprocess.check_output([compiler, "--library", "-O2", "--check", "--dump-ir", source]))


def join_probes(source):
    ir = checked(source)
    slots = [n for n in ir["nodes"] if n["kind"] == 22]
    assert len(slots) == 17
    # Ask to omit each second check, the two checks after signed guards,
    # and both the conditional store guard and its successor.
    for n in slots[1:10:2] + slots[10:12] + slots[13:15] + slots[16:]:
        n["flags"] |= guards.PROVEN
    report = guards.collect(ir)
    assert report["repeats"] == [(slots[b]["id"], slots[a]["id"]) for a, b in [(0,1), (12,13), (15,16)]]
    assert [i for i, _ in report["ranges"]] == [slots[10]["id"]]
    assert not report["framed"]
    # A call and a store cannot shorten a slice the function owns.
    assert report["flow"] == [slots[a]["id"] for a in (9, 14)]
    assert report["remaining"] == {22: 4}


def guard_probes(source):
    ir = checked(source)
    accesses = [n for n in ir["nodes"] if n["kind"] == 22]
    slices = [n for n in ir["nodes"] if n["kind"] == 23]
    assert len(accesses) == 28 and len(slices) == 2
    # Request every second index and both slices, including unsafe
    # eliminations that the compiler itself has no reason to make.
    for n in accesses[1:12:2] + accesses[12:26] + accesses[27:] + slices:
        n["flags"] |= guards.PROVEN
    report = guards.collect(ir)
    assert report["repeats"] == [(accesses[1]["id"], accesses[0]["id"])]
    assert report["whole"] == [slices[1]["id"]]
    store = next(n["id"] for n in ir["nodes"] if n["kind"] == 36 and n["left"] == accesses[26]["id"])
    # The flow rule shows that a store keeps a check with a local index. A
    # field as the index still rests on an assumption.
    assert report["framed"] == [(accesses[27]["id"], (accesses[26]["id"], (store,)))]
    assert [i for i, _ in report["ranges"]] == [accesses[12]["id"]]
    assert [i for i, _ in report["paired"]] == [accesses[14]["id"]]
    assert report["fixed"] == [(accesses[16]["id"], ("literal", 3, 0)),
                               (accesses[17]["id"], ("u8", 255, 0))]
    # Only the inner access in b[a[i]] is checked against the length of a.
    assert [i for i, _ in report["conjunctions"]] == [n["id"] for n in accesses[19:21]]
    # A call that cannot change the slice or the index keeps the facts.
    assert report["flow"] == [accesses[a]["id"] for a in (5, 11, 25)]
    assert report["remaining"] == {22: 10, 23: 1}
    nodes = ir["nodes"]
    for _, test in report["conjunctions"]:
        nodes[test]["integer"] = 53  # short-circuit OR
    nodes[accesses[16]["right"]]["integer"] = 4
    accesses[17]["flags"] |= guards.RELATIVE
    # Redirect the range guard's exit into the arm itself, and compare
    # lengths of the same slice before indexing a different slice.
    arm = nodes[nodes[report["ranges"][0][1]]["right"]]
    nodes[arm["first"]].update(kind=34, symbol=arm["id"])
    cond = nodes[nodes[report["paired"][0][1][0]]["left"]]
    nodes[nodes[cond["right"]]["first"]]["symbol"] = nodes[nodes[cond["left"]]["first"]]["symbol"]
    changed = guards.collect(ir)
    assert not any(changed[kind] for kind in ("ranges", "paired", "fixed", "conjunctions"))
    divisions = [n for n in nodes if n["kind"] == 19 and n["integer"] in (24, 25)]
    assert len(divisions) == 6
    for n in divisions:
        n["flags"] |= guards.PROVEN
    facts = dict(guards.collect(ir)["arithmetic"])
    # The last pair has a reassignment and an unconstrained signed dividend.
    assert sorted(facts) == [n["id"] for n in divisions[:4]]
    assert [fact[:3] for fact in facts.values()] == [
        ("shift", 8, "length"), ("shift", 2, "length"),
        ("mod", 10, "guard"), ("div", 10, "guard")]
    nodes[divisions[0]["right"]]["integer"] = 0
    condition = facts[divisions[2]["id"]][3][1]
    nodes[condition]["integer"] = 39  # rest < 0
    assert not guards.collect(ir)["arithmetic"]
    accesses[0]["flags"] |= guards.PROVEN
    assert not guards.collect(ir)["repeats"]


def counted_probes(source):
    ir = checked(source)
    nodes, symbols = ir["nodes"], ir["symbols"]
    accesses = {}
    for f in nodes:
        if f["kind"] != 3 or f["right"] < 0:
            continue
        name = ir["tokens"][symbols[f["symbol"]]["name_token"]]["text"]
        pending = [f["right"]]
        while pending:
            n = nodes[pending.pop()]
            if n["kind"] == 22:
                n["flags"] |= guards.PROVEN
                accesses.setdefault(name, []).append(n["id"])
            for side in ("left", "right", "third", "first"):
                child = n[side]
                while child >= 0:
                    pending.append(child)
                    child = nodes[child]["next"]

    def names():
        found = dict(guards.collect(ir)["counted"])
        return {name for name, group in accesses.items() if found.keys() & group}, found

    accepted = {"plain", "later", "field", "beside"}
    rejected = {"shrinks", "rebinds", "another", "unknown", "after", "deferred", "borrowed", "captured"}
    assert set(accesses) == accepted | rejected
    reached, found = names()
    assert reached == accepted
    assert all(i in found for name in accepted for i in accesses[name])
    # Include the upper limit, start below zero, then read the length of
    # an array that the loop does not index.
    loop = nodes[found[accesses["plain"][0]]]
    limits = nodes[loop["left"]]
    low = nodes[limits["left"]]
    other = nodes[found[accesses["beside"][0]]]
    for n, field, value in ((limits, "flags", limits["flags"] | guards.INCLUSIVE), (low, "integer", -1),
                            (nodes[nodes[limits["right"]]["first"]], "symbol",
                             nodes[nodes[nodes[other["left"]]["right"]]["first"]]["symbol"])):
        old, n[field] = n[field], value
        assert names()[0] == accepted - {"plain"}, field
        n[field] = old
    assert names()[0] == accepted


counted_probes(Path(__file__).resolve().with_name("counted.goose"))
join_probes(Path(__file__).resolve().with_name("joins.goose"))
guard_probes(Path(__file__).resolve().with_name("guards.goose"))
path = Path(sys.argv[1])
report = json.loads(path.read_bytes())
proof = path.parent / "Proof.bendtt"
assert digest(proof.read_bytes()) == report["proof_sha256"]
arities = set()
for run in report["runs"]:
    inline = run["inline"]
    counts = {int(n): v for n, v in inline["arities"].items()}
    assert sum(counts.values()) == inline["calls"]
    assert sum(n * v for n, v in counts.items()) == inline["arguments"]
    assert sum(max(n-1, 0) * v for n, v in counts.items()) == inline["detached"]
    arities.update(counts)
    copies = run["copies"]
    assert copies.get("original", 0) == inline["calls"]
    if copies:
        assert copies["parameters"] + copies["locals"] == run["new_symbols"]
        assert copies["allocations"] == (copies["original"] + copies["nested"] + copies["parameters"]
                                          + copies["body_nodes"] + copies["detached_provenance"])
        assert 0 < copies["unchanged_spans"] <= copies["original"] + copies["nested"]
        assert copies["returns"] > 0 and copies["branches"] > 0
    group = run["guards"]
    kinds = ("repeats", "framed", "ranges", "paired", "fixed", "arithmetic", "conjunctions", "counted")
    matched = group["whole"] + group["flow"] + [i for kind in kinds for i, _ in group[kind]]
    assert len(set(matched)) == len(matched)
    assert len(matched) + sum(group["remaining"].values()) == group["total"]
    if run["level"] == 2:
        assert group["ranges"] and group["paired"] and group["arithmetic"] and group["conjunctions"]
        assert group["counted"] and group["flow"]
        assert group["whole"] and group["repeats"] and group["framed"]
    assert group["fixed"]
optimizer.audit(arities, proof, optimizer.store_counts(report["runs"]),
                optimizer.fixed_bounds(report["runs"]), optimizer.divisors(report["runs"]))
kernel_check(path.parent)

assert 2 in arities
with tempfile.TemporaryDirectory() as work:
    folder = Path(work)
    code = (path.parent / "Arguments.bend").read_text()
    order = optimizer.proofs([2])
    for name, old, new in [
        ("Verify", "[0n,1n],[0n,1n]", "[0n,1n],[1n,0n]"),
        ("Arguments", "case Aborted{state}: Stopped{state}\n    case Value{x,state}: more(",
         "case Aborted{state}: more(state,stack)\n    case Value{x,state}: more("),
    ]:
        for unit, text in [("Verify", order), ("Arguments", code)]:
            if name == unit:
                assert text.count(old) == 1
                text = text.replace(old, new)
            (folder / f"{unit}.bend").write_text(text)
        result = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=folder, capture_output=True, text=True)
        expected = "prefix2" if name == "Verify" else "step"
        if not result.returncode or f"Location: {expected}" not in result.stdout + result.stderr:
            raise AssertionError(result)
print("Rechecked inline argument proofs and rejected swapped arguments and a discarded failure.")
with tempfile.TemporaryDirectory() as work:
    folder = Path(work)
    code = (path.parent / "Guards.bend").read_text()
    for old, new, name in [
        ("then(guard(ok,s),t => through(~step,writes,t))", "through(~step,writes,s)", "reuse"),
        ("merged(Bool.and(a,b)", "merged(Bool.or(a,b)", "join"),
        ("Nat.add(maximum,1n+extra)", "Nat.add(maximum,extra)", "fixed"),
        ("Bool.or(negative,Cmp.is_ge(order))", "Bool.or(negative,Cmp.is_gt(order))", "range"),
        ("after(Cmp.is_ge(order),check,s)", "after(Cmp.is_gt(order),check,s)", "conjunct"),
        ("Nat.is_lt(i,b),s)", "Nat.is_lt(1n+i,b),s)", "paired"),
        ("turn(~reads,~step,count,skip,Nat.is_lt(i,n)", "turn(~reads,~step,count,skip,Nat.is_le(i,n)", "counted"),
        ("slice(0n,n,n,s)", "slice(0n,1n+n,n,s)", "whole"),
    ]:
        assert code.count(old) == 1
        (folder / "Guards.bend").write_text(code.replace(old, new))
        result = subprocess.run(["bend", "Guards.bend", "--verdict"], cwd=folder, capture_output=True, text=True)
        if not result.returncode or f"Location: {name}" not in result.stdout + result.stderr:
            raise AssertionError(result)
with tempfile.TemporaryDirectory() as work:
    folder = Path(work)
    (folder / "Guards.bend").write_text(code)
    laws = (path.parent / "FactFlow.bend").read_text()
    for old, new, name in [
        ("implies(facts(s),Bool.and(ok(s),kept(", "implies(facts(s),Bool.or(ok(s),kept(", "flow"),
        ("Bool.and(Nat.is_lt(x,y),Nat.is_le(y,z)),Nat.is_lt(x,z)",
         "Bool.and(Nat.is_le(x,y),Nat.is_le(y,z)),Nat.is_lt(x,z)", "chain"),
        ("Bool.and(Nat.is_le(x,y),Nat.is_lt(y,z)),Nat.is_lt(x,z)",
         "Bool.and(Nat.is_le(x,y),Nat.is_le(y,z)),Nat.is_lt(x,z)", "under"),
        ("== Nat.is_le(1n+x,n) :", "== Nat.is_le(x,n) :", "step"),
        ("Holds(Nat.is_lt(x,n),", "Holds(Nat.is_le(x,n),", "grow"),
    ]:
        assert laws.count(old) == 1
        (folder / "FactFlow.bend").write_text(laws.replace(old, new))
        result = subprocess.run(["bend", "FactFlow.bend", "--verdict"], cwd=folder, capture_output=True, text=True)
        if not result.returncode or f"Location: {name}" not in result.stdout + result.stderr:
            raise AssertionError(result)
print("Rejected guard removal after reassignments, calls, branch joins and index changes, and invalid slice bounds.")
with tempfile.TemporaryDirectory() as work:
    folder = Path(work)
    for unit in path.parent.glob("*.bend"):
        (folder / unit.name).write_bytes(unit.read_bytes())
    code = (folder / "Quotient.bend").read_text()
    for old, new, name in [
        ("D.Nonnegative{B.high(k,x)} ==\n   D.source", "D.Nonnegative{B.high(1n+k,x)} ==\n   D.source", "power"),
        ("D.machine(mod,True{},limit,False{},False{},x,1n+m)",
         "D.machine(mod,True{},limit,False{},False{},x,2n+m)", "direct"),
    ]:
        assert code.count(old) == 1
        (folder / "Quotient.bend").write_text(code.replace(old, new))
        result = subprocess.run(["bend", "Quotient.bend", "--verdict"], cwd=folder, capture_output=True, text=True)
        if not result.returncode or f"Location: {name}" not in result.stdout + result.stderr:
            raise AssertionError(result)
print("Rejected a stale sign guard, a zero divisor and incorrect quotient and shift laws.")
