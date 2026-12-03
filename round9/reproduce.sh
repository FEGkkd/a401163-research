#!/usr/bin/env bash
set -euo pipefail
cd /home/ubuntu/math/a401163
export PATH="/home/ubuntu/math/bin:/home/ubuntu/math/lean-toolchain/lean-4.33.1-linux/bin:$PATH"
fc=/home/ubuntu/math/formal-conjectures
deps=$(cd "$fc" && lake env printenv LEAN_PATH)
export LEAN_PATH="$PWD/round9:$PWD/round8:$PWD/round7:$PWD/round6:$PWD/round5:$PWD/round4:$PWD/round3:$PWD/round2:$PWD:$deps"
for module in Seed Aligned Reach Deficit; do
    lean -o "round9/$module.olean" "round9/$module.lean"
done
if grep -nE '\b(sorry|admit|axiom|native_decide|unsafe)\b' round9/{Seed,Aligned,Reach,Deficit}.lean; then
    exit 1
fi
