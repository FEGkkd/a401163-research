"""Create the same research archive on the desktop and on Ubuntu."""
from hashlib import sha256
from pathlib import Path
from zipfile import ZIP_STORED, ZipFile, ZipInfo

root = Path(__file__).resolve().parent
names = sorted("""
README.md Cubic-moment.md Conditional-loss.md Arithmetic-spectrum.md
Flat-calibration.md Power-concentration.md Masked-sieve.md Interior-eighth.md
Interior-obstruction.md Edge-cells.md Verification.md PROOF_AUDIT.json
Platform.txt CubicBudget.lean reproduce.sh flat_certificate.py package.py
plan.txt note-cubic.txt note-flat.txt note-spectrum.txt note-projection.txt
note-obstruction.txt note-edge.txt note-masked.txt note-power.txt
""".split())
contents = {name: (root / name).read_bytes() for name in names}
manifest = "".join(f"{sha256(data).hexdigest()}  {name}\n" for name,data in contents.items()).encode("ascii")
(root / "SHA256SUMS").write_bytes(manifest)
contents["SHA256SUMS"] = manifest
path = root.parent / "A401163-round17-results.zip"
with ZipFile(path,"w",compression=ZIP_STORED) as output:
    for name,data in contents.items():
        info=ZipInfo("A401163-round17/"+name,date_time=(2026,12,3,0,0,0))
        info.create_system=3
        info.external_attr=0o100644 << 16
        output.writestr(info,data)
with ZipFile(path) as archive:
    assert archive.testzip() is None
    for name,data in contents.items():
        assert archive.read("A401163-round17/"+name) == data
print(sha256(path.read_bytes()).hexdigest(),path.name)
