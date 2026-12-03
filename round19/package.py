"""Build and verify the same round-19 archive on Ubuntu and on the desktop."""
from hashlib import sha256
from pathlib import Path
from zipfile import ZIP_STORED, ZipFile, ZipInfo

root = Path(__file__).resolve().parent
names = sorted("""
README.md Verification.md Ending-twists.md Height-probes.md Log-height-twist-separation.md
Mixed-energy.md New-density.md Sixty-percent-fibers.md Top-average.md Signed-energy.md
PrimeProbe.lean height_dictionary.py mixed_energy.py new_density.py top_bounds.py
twist_separation_bounds.py note-cancellation.txt note-nineteen.txt reproduce.sh package.py
PROOF_AUDIT.json
""".split())
contents = {name: (root / name).read_bytes() for name in names}
manifest = "".join(f"{sha256(data).hexdigest()}  {name}\n" for name, data in contents.items())
(root / "SHA256SUMS").write_bytes(manifest.encode("ascii"))
contents["SHA256SUMS"] = manifest.encode("ascii")
path = root.parent / "A401163-round19-results.zip"
with ZipFile(path, "w", compression=ZIP_STORED) as archive:
    for name, data in contents.items():
        info = ZipInfo("A401163-round19/" + name, date_time=(2026, 12, 3, 0, 0, 0))
        info.create_system = 3
        info.external_attr = 0o100644 << 16
        archive.writestr(info, data)
with ZipFile(path) as archive:
    assert archive.testzip() is None
    for name, data in contents.items():
        assert archive.read("A401163-round19/" + name) == data
print(sha256(path.read_bytes()).hexdigest(), path.name)
