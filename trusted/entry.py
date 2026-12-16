"""Bind selfhost startup, main, driver_main and the host exit observation."""
from pathlib import Path

from . import shift, startup
from .capture import row
from .frontend import require
from .kernel import nat, vector
from .layout import layout

FORMAT = "gooxedo-entry-1"
WASM = True
LIBRARIES = (*shift.LIBRARIES, "Entry.bend")


def source(a, main, driver):
    idx, start, end = a.bodies[main]
    path = Path(a.paths[idx])
    require(idx == 0 and path.name == "main.goose" and
            Path(a.paths[a.bodies[driver][0]]) == path.with_name("driver.goose"), "wrong driver module")
    words = [word for _, word in a.sources[idx].tokens]
    require(words == "import driver ; fn main ( ) { exit ( driver_main ( ) ) ; }".split() + [""],
            "unsupported main source")
    block = row(a.nodes, a.nodes[main]["right"])
    outer = row(a.nodes, block["first"])
    inner = row(a.nodes, outer["first"])
    require(block["kind"] == 11 and outer["kind"] == inner["kind"] == 20
            and outer["next"] == inner["next"] == inner["first"] == -1
            and outer["type_id"] == 0 and inner["type_id"] == 5, "invalid driver call shape")
    for call, name, target in [(outer, "exit", -1), (inner, "driver_main", driver)]:
        symbol = row(a.symbols, call["symbol"])
        ref = row(a.nodes, call["left"])
        token = row(a.tokens, ref["token"])
        require(ref["kind"] == 17 and ref["symbol"] == call["symbol"] and symbol["node"] == target
                and symbol["flags"] == (65 if target == -1 else 1)
                and start < a.position(ref, idx) < end and token["text"] == name,
                f"wrong driver binding for {name}")


def machine(binary, main, driver):
    exits = [i for i, binding in enumerate(binary.function_imports) if binding[:2] == (b"goose", b"exit")]
    require(len(exits) == 1, "expected unique goose.exit import")
    host = exits[0]
    require(binary.function_imports[host][2] == (b"\x7f", b""), "wrong goose.exit ABI")
    fn, signature, wrapper = binary.body(main)
    _, returned, implementation = binary.body(driver)
    require(signature == (b"", b"") and returned == (b"", b"\x7e") and not wrapper["local_groups"]
            and max(driver, host) < 128, "unexpected driver calling convention")
    code = list(fn.data[fn.i:])
    require(code == [2,64,16,driver,167,16,host,0,0,11,11], "wrong main wrapper")
    return dict(wrapper=wrapper, driver=implementation, startup=startup.simulate(binary, main),
                shapes=[(driver, host, code)])


def collect(a, wasm, report):
    functions = report["wasm"]["functions"]
    [main] = [r for r, f in a.functions.items() if f[0] == "main"]
    [driver] = [r for r, f in a.functions.items() if f[0] == "driver_main"]
    source(a, main, driver)
    binary = layout(wasm)
    result = machine(binary, functions[main]["index"], functions[driver]["index"])
    if binary.page_limits()["maximum"] != 256:
        result["max_pages"] = binary.page_limits()["maximum"]
    a.counts.update(startup_instructions=result["startup"]["instructions"],
                    startup_helpers=len(result["startup"]["helpers"]))
    return dict(**result, main_root=main, driver_root=driver, wasm_sha256=report["wasm_sha256"])


def proofs(shapes):
    [(driver, host, code)] = shapes
    data = ",".join(f"{n}n" for n in code)
    return f"""import Base
import ./Entry.bend as E

def wrapper() -> E.Agreement({driver}n,{host}n,[{data}]):
  ({{==}}, +width => +r => E.status(width,r))
"""


def audit(shapes, proof):
    [(driver, host, code)] = shapes
    stmt = f"wrapper : (Entry_3a_Agreement +{nat(driver)} +{nat(host)} +{vector(map(nat,code))}) ="
    require(stmt in proof.read_text().splitlines(), "wrong kernel entry point")
