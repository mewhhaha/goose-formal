# Linear probing in node_extra_slot

This proof is in progress. It is excluded from the compiler coverage plan.
The [verification roadmap](https://github.com/mewhhaha/gooxedo/issues/1)
tracks the remaining work.

The [entry condition](requires.json) checks for a power-of-two capacity
below the i64 sign bit, a vacant slot, and nonnegative signed i32 entries
that are either zero or one-based references into the node table.

- [Ring](../../../src/Ring.bend) proves a forward scan reaches a chosen
  vacancy in fewer advances than the capacity, including across wraparound.
- [ProbeTable](../../../src/ProbeTable.bend) extracts the size, vacancy
  and reference bounds from the condition. [ProbeStep](../../../src/ProbeStep.bend)
  proves the signed increment and mask implement the circular step.
- [Probing](../../../src/Probing.bend) proves the abstract search finds
  the first empty or matching slot from the hashed starting position.
- [ProbeSource](../../../src/ProbeSource.bend) relates the generated model
  to the captured Goose interpreter. [ProbeExact](../../../src/ProbeExact.bend)
  proves the loaded entry and signed index calculation give the specified
  stop test.

The connection from the abstract search to the whole extracted loop,
the safety obligations and the Wasm execution proof are still open.
Run the following from the repository root with the sibling compiler
checkout to check the components against freshly generated inputs.
This command does not produce a verification receipt.

```sh
python3 - <<'PY'
import runpy, shutil, subprocess, tempfile
from pathlib import Path
from trusted.contracts import read_contracts
api = runpy.run_path("gooxedo")
src = Path("../goose-to-wasm/selfhost").resolve()
model, capture, _, _ = api["extract"](src / "main.goose", "node_extra_slot", 2, module=src / "model.goose")
req = read_contracts(Path("examples/tables/probe/requires.json"), capture.evidence)
with tempfile.TemporaryDirectory(dir="build") as directory:
    work = Path(directory)
    for path in Path("src").glob("*.bend"):
        shutil.copy(path, work)
    (work / "Model.bend").write_bytes(model)
    (work / "Capture.bend").write_text(capture.modules()["Capture.bend"])
    (work / "Requires.bend").write_text(req.program())
    for name in ("Requires", "ProbeStep", "ProbeExact"):
        subprocess.run(["bend", name + ".bend", "--verdict"], cwd=work, check=True)
PY
```
