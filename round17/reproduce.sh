#!/usr/bin/env bash
set -euo pipefail
cd /home/ubuntu/math/a401163
export PATH="/home/ubuntu/math/bin:/home/ubuntu/math/lean-toolchain/lean-4.33.1-linux/bin:$PATH"
deps=$(cd /home/ubuntu/math/formal-conjectures && lake env printenv LEAN_PATH)
export LEAN_PATH="$PWD/round17:$(printf "$PWD/round%s:" {16..2})$PWD:$deps"
lean -o round17/CubicBudget.olean round17/CubicBudget.lean
if grep -nE '\b(sorry|admit|axiom|native_decide|unsafe)\b' round17/CubicBudget.lean; then exit 1; fi
python3 round17/flat_certificate.py
