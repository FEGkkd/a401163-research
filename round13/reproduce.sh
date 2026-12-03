#!/usr/bin/env bash
set -euo pipefail
cd /home/ubuntu/math/a401163
export PATH="/home/ubuntu/math/bin:/home/ubuntu/math/lean-toolchain/lean-4.33.1-linux/bin:$PATH"
fc=/home/ubuntu/math/formal-conjectures
deps=$(cd "$fc" && lake env printenv LEAN_PATH)
export LEAN_PATH="$PWD/round13:$PWD/round12:$PWD/round11:$PWD/round10:$PWD/round9:$PWD/round8:$PWD/round7:$PWD/round6:$PWD/round5:$PWD/round4:$PWD/round3:$PWD/round2:$PWD:$deps"
lean -o round13/LongPairs.olean round13/LongPairs.lean
lean -o round13/Homogeneous.olean round13/Homogeneous.lean
if grep -nE '\b(sorry|admit|axiom|native_decide|unsafe)\b' round13/{LongPairs,Homogeneous}.lean; then exit 1; fi
