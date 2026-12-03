#!/usr/bin/env bash
set -euo pipefail
cd /home/ubuntu/math/a401163
export PATH="/home/ubuntu/math/bin:/home/ubuntu/math/lean-toolchain/lean-4.33.1-linux/bin:$PATH"
deps=$(cd /home/ubuntu/math/formal-conjectures && lake env printenv LEAN_PATH)
export LEAN_PATH="$PWD/round16:$(printf "$PWD/round%s:" {15..2})$PWD:$deps"
lean -o round16/CutoffBudget.olean round16/CutoffBudget.lean
if grep -nE '\b(sorry|admit|axiom|native_decide|unsafe)\b' round16/CutoffBudget.lean; then exit 1; fi
