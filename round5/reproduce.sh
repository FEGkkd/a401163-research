#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/.." && pwd)
fc=${OMA_FC:-/home/ubuntu/math/formal-conjectures}
export PATH="/home/ubuntu/math/lean-toolchain/lean-4.33.1-linux/bin:$PATH"
build_dir=$(mktemp -d)
mathlib_path=$(cd "$fc" && lake env printenv LEAN_PATH)
export LEAN_PATH="$build_dir:$root/round4:$root/round3:$root/round2:$root:$mathlib_path"
cd "$root"
python3 "$here/cycle-cert.py"
lean -o "$build_dir/Padding.olean" "$root/round4/Padding.lean"
for name in TailCost WordPadding CycleArithmetic CycleMacros; do
  lean -o "$build_dir/$name.olean" "$here/$name.lean"
done
echo "All four round-five modules verified."
