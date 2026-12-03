#!/usr/bin/env bash
set -euo pipefail
cd /home/ubuntu/math/a401163
export PATH="/home/ubuntu/math/bin:/home/ubuntu/math/lean-toolchain/lean-4.33.1-linux/bin:$PATH"
fc=/home/ubuntu/math/formal-conjectures
deps=$(cd "$fc" && lake env printenv LEAN_PATH)
export LEAN_PATH="$PWD/round7:$PWD/round6:$PWD/round3:$PWD/round2:$PWD:$deps"
python3 round7/dilation.py --index round2/edges8.bin
python3 round7/carry.py round2/edges8.bin
python3 round7/inverse-count.py round2/edges8.bin
for name in Dilation Prefix Refactor; do
  lean -o "round7/$name.olean" "round7/$name.lean"
done
