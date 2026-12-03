"""Rebuild the normalization and inverse proofs from source in a fresh Lean path."""
import os
import re
import subprocess
import tempfile
from graphlib import TopologicalSorter
from pathlib import Path

here = Path(__file__).resolve().parent
root = here.parent
fc = Path(os.environ.get("OMA_FC", "/home/ubuntu/math/formal-conjectures"))
toolbin = Path(os.environ.get("LEAN_BIN", "/home/ubuntu/math/lean-toolchain/lean-4.33.1-linux/bin"))
env = os.environ.copy()
env["PATH"] = str(toolbin) + os.pathsep + env["PATH"]
deps = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                               cwd=fc, env=env, text=True).strip()
deps = os.pathsep.join(str((fc / entry).resolve()) for entry in deps.split(os.pathsep) if entry)
local_modules = {p.stem: p for p in here.glob("*.lean")}
roots = [root, *(root / f"round{i}" for i in range(2, 20))]
graph = {}
paths = {}

def find_module(name):
    if name in local_modules:
        return local_modules[name]
    relative = Path(*name.split(".")).with_suffix(".lean")
    for directory in roots:
        candidate = directory / relative
        if candidate.is_file():
            return candidate
    raise FileNotFoundError(name)

def collect(name):
    if name in graph:
        return
    p = find_module(name)
    paths[name] = p
    imports = re.findall(r"^import\s+([\w.]+)", p.read_text(), re.MULTILINE)
    graph[name] = [i for i in imports if i.split(".")[0] not in {"Mathlib", "Lean", "Std", "Init", "Batteries"}]
    for i in graph[name]:
        collect(i)

for name in sorted(local_modules):
    collect(name)
with tempfile.TemporaryDirectory(prefix="a401163-clean-") as d:
    out = Path(d)
    env["LEAN_PATH"] = str(out) + os.pathsep + deps
    print(subprocess.check_output(["lean","--version"],env=env,text=True).strip(), flush=True)
    for name in TopologicalSorter(graph).static_order():
        target = out.joinpath(*name.split(".")).with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        print("BUILD", name, flush=True)
        subprocess.run(["lean", "-o", str(target), str(paths[name].relative_to(root))],
                       env=env, cwd=root, check=True)
    # Inspect independently imported declarations, including exact transitive axioms.
    audit = out / "AuditEntry.lean"
    extras = sorted(n for n in local_modules if n.startswith("H3"))
    audit.write_text("import CheckedNormalization\nimport FactorGroups\n" +
                     "".join(f"import {x}\n" for x in extras) +
                     """open A401163.Normalization
example : OMA.R_oeis_a401163_R2.H1 := checked_normalization
example : OMA.R_oeis_a401163_R2.H2 := fun _ _ hn hm => A401163.RoundThree.conductor hn hm
example : OMA.R_oeis_a401163_R2.H3 → type_of% @OMA.S_oeis_a401163.main := original_of_h3
#check @OMA.S_oeis_a401163.main
#check @checked_normalization
#check @original_of_h3
#print axioms checked_normalization
#print axioms original_of_h3
#print axioms step_iff_factor_groups
#print axioms step_pure_iff
#print axioms pure_predecessor_composite
#print axioms small_composition_dead
#print axioms prime_two_steps_to_pure
#print axioms pure_source_uncut_suffix
#print axioms one_step_endpoint_count
#print axioms three_step_endpoint_count
""")
    result = subprocess.check_output(["lean", str(audit)], cwd=out, env=env, text=True)
    print(result, end="")
    permitted = {"propext", "Classical.choice", "Quot.sound"}
    audits = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", result)
    assert len(audits) == 10 and all(set(x.strip() for x in row.split(",")) <= permitted for row in audits)
    print("PASS: clean build and independent import audit.", flush=True)

