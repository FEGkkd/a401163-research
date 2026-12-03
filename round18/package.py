"""Build and verify a byte-identical round-18 research archive on both hosts."""
from hashlib import sha256
from pathlib import Path
from zipfile import ZIP_STORED, ZipFile, ZipInfo

root = Path(__file__).resolve().parent
names = sorted("""
README.md Verification.md Platform.txt Bottom-primes.md Matched-fibers.md
Full-prime-spectrum.md Five-power.md Projection-switch.md Genuine-divisors.md
Residue-branches.md Residue-variance.md MatchedFiber.lean digit_occupancy.py
five_energy.py spectrum_bounds.py reproduce.sh package.py plan.txt note-spectrum.txt
note-fibers.txt note-divisors.txt
""".split())
contents = {name: (root / name).read_bytes() for name in names}
manifest = "".join(f"{sha256(data).hexdigest()}  {name}\n" for name, data in contents.items())
(root / "SHA256SUMS").write_bytes(manifest.encode("ascii"))
contents["SHA256SUMS"] = manifest.encode("ascii")
path = root.parent / "A401163-round18-results.zip"
with ZipFile(path, "w", compression=ZIP_STORED) as archive:
    for name, data in contents.items():
        info = ZipInfo("A401163-round18/" + name, date_time=(2026, 12, 3, 0, 0, 0))
        info.create_system = 3
        info.external_attr = 0o100644 << 16
        archive.writestr(info, data)
with ZipFile(path) as archive:
    assert archive.testzip() is None
    for name, data in contents.items():
        assert archive.read("A401163-round18/" + name) == data
print(sha256(path.read_bytes()).hexdigest(), path.name)
