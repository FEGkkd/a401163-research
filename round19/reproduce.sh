#!/usr/bin/env bash
set -euo pipefail
cd /home/ubuntu/math/a401163
export PATH="/home/ubuntu/math/bin:/home/ubuntu/math/lean-toolchain/lean-4.33.1-linux/bin:$PATH"
deps=$(cd /home/ubuntu/math/formal-conjectures && lake env printenv LEAN_PATH)
export LEAN_PATH="$PWD/round19:$(printf "$PWD/round%s:" {18..2})$PWD:$deps"
lean -o round19/PrimeProbe.olean round19/PrimeProbe.lean
if grep -nE '\b(sorry|admit|axiom|native_decide|unsafe)\b' round19/PrimeProbe.lean; then exit 1; fi
python3 -B round19/mixed_energy.py A401163-round2-results.zip
python3 -B round19/height_dictionary.py A401163-round2-results.zip
python3 -B round19/twist_separation_bounds.py
python3 -B round19/new_density.py
python3 -B round19/top_bounds.py
