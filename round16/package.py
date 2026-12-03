"""Build the research archive identically on Ubuntu and the desktop."""
from hashlib import sha256
from pathlib import Path
from zipfile import ZIP_STORED, ZipFile, ZipInfo

folder = Path(__file__).resolve().parent
files = sorted("""
CutoffBudget.lean Digital-spectrum.md Factor-windows.md Five-factor-budget.md
Length-average.md Positive-witness.md PROOF_AUDIT.json README.md Remaining-window.md
Rough-filtration.md Signed-rows.md Verification.md Platform.txt package.py
reproduce.sh plan.txt note-windows.txt note-shapes.txt note-sign.txt note-five.txt
note-digits.txt note-obstacle.txt
""".split())
contents = {name: (folder / name).read_bytes() for name in files}
manifest = "".join(f"{sha256(data).hexdigest()}  {name}\n" for name, data in contents.items())
contents["SHA256SUMS"] = manifest.encode("ascii")
(folder / "SHA256SUMS").write_bytes(contents["SHA256SUMS"])
archive = folder.parent / "A401163-round16-results.zip"
with ZipFile(archive, "w", compression=ZIP_STORED) as output:
    for name, data in contents.items():
        info = ZipInfo("A401163-round16/" + name, date_time=(2026, 12, 3, 0, 0, 0))
        info.create_system = 3
        info.external_attr = 0o100644 << 16
        output.writestr(info, data)
with ZipFile(archive) as checked:
    assert checked.testzip() is None
    for name, data in contents.items():
        assert checked.read("A401163-round16/" + name) == data
print(sha256(archive.read_bytes()).hexdigest(), archive.name)
