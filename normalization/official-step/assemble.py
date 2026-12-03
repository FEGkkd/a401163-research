"""Assemble the kernel-checked R2.H1 arguments into the desk's single-file format."""
from pathlib import Path
import re

stage = Path(__file__).resolve().parent
root = stage.parent.parent
def part(path):
    return (root / path).read_text(encoding="utf-8")

r1 = part("Reduction.lean")
def obligation(n):
    return r1.split(f"def H{n} : Prop :=",1)[1].split("\n\n",1)[0].strip()

paths = [
    "Growth.lean", "Alphabet.lean", "Tail.lean", "round2/Amplification.lean",
    "round3/Absorption.lean", "round3/Conductor.lean", "round3/Sweep.lean",
    "round3/TailDescent.lean", "round8/Crossing.lean",
]
paths += ["normalization/"+n+".lean" for n in (
    "FactorGroups", "DecimalUnits", "ActiveTokens", "ActiveEscape", "ActiveChunks",
    "ParseDigits", "ActiveLength", "ActiveClassify", "ActiveStart", "PrefixEight",
    "ParseMoves", "SmallExceptions", "ParseException", "ParseTail", "CheckedNormalization")]

out = ["import OMAReductions.R_oeis_a401163_R2\n\n-- Credit: @FEGkkd\n"]
for rel in paths:
    s=part(rel)
    module=Path(rel).stem
    if module=="Amplification":
        s=s.split("set_option",1)[0]+"end A401163.RoundTwo\n"
    if module=="Crossing":
        s=s[:s.index("def crossBlock")] + s[s.index("theorem conductor_with_tail"):s.index("theorem marked_drop")] + "end A401163.RoundEight\n"
    if module=="CheckedNormalization":
        s=s[:s.index("/-- The remaining")] + "end A401163.Normalization\n"
    if module=="Absorption":
        s=s[:s.index('macro "factorEdge')] + s[s.index("private lemma factorImage"):]
    s=re.sub(r"(?m)^(?:import |#print |#check ).*(?:\n|$)","",s)
    for i in (1,2):
        s=s.replace("OMA.R_oeis_a401163_R1.H"+str(i), "\n  "+obligation(i))
    s=re.sub(r"factorEdge (.+?) with (\[[^\]]+\]) witness ([\d]+)",
        lambda m: "exact A401163.RoundTwo.fragment (C := "+m[2]+") _ _ "+m[1]+
        " (by decide +kernel) ⟨"+m[3]+", by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)",s)
    assert "factorEdge " not in s, module
    # Global settings in an old standalone module become lexical settings per declaration.
    opts=re.findall(r"^set_option (\w+\.?\w*) (\d+)[ \t]*$",s,re.M)
    s=re.sub(r"^set_option (\w+\.?\w*) (\d+)[ \t]*\n","",s,flags=re.M)
    if opts:
        settings="".join("set_option "+nm+" "+v+" in\n" for nm,v in opts)
        s=s.replace("/--","/-")
        s=re.sub(r"(?m)^(?=(?:@\[[^\n]*\]\s+)?(?:private\s+)?(?:theorem|lemma|def|abbrev|structure)\b)",lambda _:settings,s)
    s=re.sub(r"\bprefix\b","leftDigits",s)
    out.append("\n/- "+rel+" -/\nsection "+module+"Part\n"+s.strip()+"\nend "+module+"Part\n")
out.append("\ntheorem OMA.solution : OMA.R_oeis_a401163_R2.H1 :=\n  A401163.Normalization.checked_normalization\n")
proof=stage/"proofs"/"oeis-a401163.R2.H1.lean"
proof.parent.mkdir(exist_ok=True)
proof.write_text("".join(out), encoding="utf-8")
print(proof.name,proof.stat().st_size,"bytes")
