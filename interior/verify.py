"""Build the new A401163 modules in an empty object directory and inspect their exported axioms."""
import argparse
import os
import re
import subprocess
import tempfile
from graphlib import TopologicalSorter
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("--prior-objects", type=Path, help="reuse compiled dependencies from the b8cc5b9 working tree")
args = parser.parse_args()
here = Path(__file__).resolve().parent
root = here.parent
fc = Path(os.environ.get("OMA_FC", "/home/ubuntu/math/formal-conjectures"))
env = dict(os.environ)
bin_dir = os.environ.get("LEAN_BIN", "/home/ubuntu/math/lean-toolchain/lean-4.33.1-linux/bin")
env["PATH"] = bin_dir + os.pathsep + env["PATH"]
pinned = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=fc, env=env, text=True).strip()
pinned_paths = [str((fc / p).resolve()) for p in pinned.split(os.pathsep) if p]
standard = {"Mathlib", "Lean", "Std", "Init", "Batteries"}
modules = ["SuffixAtoms", "SuffixLift", "AtomColumn", "TerminalRotation",
           "ReachableTails", "InteriorCells", "GuardedFamily"]
public = ["prime_has_suffix_atom", "last_prime_covers_atom", "no_path_to_atom", "prime_suffix_one",
          "prepare_cut", "exposed_iff_visible", "exposed_append", "raw_prefix_step", "visible_path",
          "no_pure_step_to_atom_column", "prime_rotation_step", "rotate_visible_prime",
          "extract_visible_atom", "emit_copies", "multiply_cell", "cut_guarded_last_one",
          "guarded_family", "guarded_family_from_visible", "actual_atom_101"]
locations = [here, root / "normalization", root, *(root / f"round{i}" for i in range(2, 20))]
files = {}
graph = {}

def visit(name):
    if name in graph:
        return
    rel = Path(*name.split(".")).with_suffix(".lean")
    src = next((d / rel for d in locations if (d / rel).is_file()), None)
    if src is None:
        raise FileNotFoundError(rel)
    files[name] = src
    deps = re.findall(r"^import\s+([\w.]+)", src.read_text(), re.MULTILINE)
    graph[name] = [d for d in deps if d.split(".")[0] not in standard
                   and (args.prior_objects is None or d in modules)]
    for dep in graph[name]:
        visit(dep)

for module in modules:
    visit(module)
with tempfile.TemporaryDirectory(prefix="a401163-interior-") as directory:
    out = Path(directory)
    paths = [str(out)]
    if args.prior_objects:
        base = args.prior_objects.resolve()
        paths += [str(base / "normalization"), str(base), *(str(base / f"round{i}") for i in range(2, 20))]
    env["LEAN_PATH"] = os.pathsep.join(paths + pinned_paths)
    print(subprocess.check_output(["lean", "--version"], env=env, text=True).strip(), flush=True)
    print("Prior objects:", args.prior_objects or "rebuilding from source", flush=True)
    for name in TopologicalSorter(graph).static_order():
        target = out.joinpath(*name.split(".")).with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        print("BUILD", name, flush=True)
        subprocess.run(["lean", "-o", str(target), str(files[name].relative_to(root))],
                       env=env, cwd=root, check=True)
    audit = out / "Audit.lean"
    audit.write_text("import GuardedFamily\nopen A401163.Interior\n" +
                     "\n".join("#print axioms " + n for n in public) + "\n")
    report = subprocess.check_output(["lean", str(audit)], cwd=out, env=env, text=True)
    print(report, end="")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    found = dict(re.findall(r"'A401163\.Interior\.(\w+)' depends on axioms:\s*\[([^\]]*)\]", report))
    if set(found) != set(public) or any(set(a.strip() for a in row.split(",")) - allowed for row in found.values()):
        raise RuntimeError("Incomplete or unexpected axiom audit")
    print(f"PASS: {len(public)} exported declarations, {len(modules)} new modules.")

