#!/usr/bin/env bash
set -euo pipefail
cd /home/ubuntu/math/a401163
export PATH="/home/ubuntu/math/bin:/home/ubuntu/math/lean-toolchain/lean-4.33.1-linux/bin:$PATH"
fc=/home/ubuntu/math/formal-conjectures
deps=$(cd "$fc" && lake env printenv LEAN_PATH)
export LEAN_PATH="$PWD/round8:$PWD/round7:$PWD/round6:$PWD/round5:$PWD/round4:$PWD/round3:$PWD/round2:$PWD:$deps"
python3 round8/certificates.py
for name in Crossing Optional Finish; do
    lean -o "round8/$name.olean" "round8/$name.lean"
done
