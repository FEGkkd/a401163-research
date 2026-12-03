#!/usr/bin/env bash
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
fc=${OMA_FC:-/home/ubuntu/math/formal-conjectures}
export PATH="/home/ubuntu/math/lean-toolchain/lean-4.33.1-linux/bin:$PATH"
compiled=$(mktemp -d)
mkdir -p "$compiled/OMAStatements"
deps=$(cd "$fc" && lake env printenv LEAN_PATH)
export LEAN_PATH="$compiled:$deps"
cd "$root"
lean -o "$compiled/OMAStatements/S_oeis_a401163.olean" OMAStatements/S_oeis_a401163.lean
for name in Reduction Alphabet; do
    lean -o "$compiled/$name.olean" "$name.lean"
done
lean -o "$compiled/Amplification.olean" round2/Amplification.lean
for name in Absorption Conductor Sweep R2 TailDescent; do
    lean -o "$compiled/$name.olean" "round3/$name.lean"
done
lean round3/Audit.lean
python3 round3/verify.py
python3 round3/suffixes.py 4
python3 round3/suffixes.py 5
echo "Compiled objects: $compiled"
