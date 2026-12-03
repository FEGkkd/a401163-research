from pathlib import Path
from zipfile import ZipFile, ZIP_DEFLATED
files = """round2/Review.md round2/Distribution.md round2/Regular-traps.md round2/Prescribed-factors.md round2/Amplification.lean round2/AmpAudit.lean round2/amp-axioms.log round2/expand.cpp round2/edges8.bin round2/verify.py round2/verify.log round2/eight.log round2/blocks.py round2/blocks.log round2/lean-audit.log round2/parent-check.log round2/reduction-check.log round2/checked-reduction.patch round2/receipts.log round2/dispatch-submit.log round2/main-push.log round2/beat-last.log round2/delivery-status.txt Alphabet.lean Branch.lean Growth.lean Tail.lean Reduction.lean search.py normalization.txt OMAStatements/S_oeis_a401163.lean""".split()
path=Path("A401163-round2-results.zip")
with ZipFile(path,"w",ZIP_DEFLATED,compresslevel=6) as archive:
    for file in files:
        archive.write(file)
with ZipFile(path) as archive:
    assert archive.testzip() is None
    print(path,len(archive.infolist()),path.stat().st_size)
