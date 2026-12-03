#!/usr/bin/env bash
set -euo pipefail
round_dir=$(cd "$(dirname "$0")" && pwd)
root_dir=$(cd "$round_dir/.." && pwd)
fc=${OMA_FC:-/home/ubuntu/math/formal-conjectures}
export PATH="/home/ubuntu/math/lean-toolchain/lean-4.33.1-linux/bin:$PATH"
build_dir=$(mktemp -d)
mathlib_path=$(cd "$fc" && lake env printenv LEAN_PATH)
export LEAN_PATH="$build_dir:$root_dir/round3:$root_dir/round2:$root_dir:$mathlib_path"
cd "$root_dir"
for module in PrimeForms FrozenCursor Padding; do
  lean -o "$build_dir/$module.olean" "$round_dir/$module.lean"
done
echo "Checked modules in $build_dir"
