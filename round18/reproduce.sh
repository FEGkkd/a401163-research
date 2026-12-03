#!/usr/bin/env bash
set -euo pipefail
cd /home/ubuntu/math/a401163
export PATH="/home/ubuntu/math/bin:/home/ubuntu/math/lean-toolchain/lean-4.33.1-linux/bin:$PATH"
deps=$(cd /home/ubuntu/math/formal-conjectures && lake env printenv LEAN_PATH)
export LEAN_PATH="$PWD/round18:$(printf "$PWD/round%s:" {17..2})$PWD:$deps"
lean -o round18/MatchedFiber.olean round18/MatchedFiber.lean
if grep -nE '\b(sorry|admit|axiom|native_decide|unsafe)\b' round18/MatchedFiber.lean; then exit 1; fi
python3 round18/digit_occupancy.py round2/edges8.bin
python3 round18/spectrum_bounds.py
python3 round18/five_energy.py round2/edges8.bin
