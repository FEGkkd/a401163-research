#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/.." && pwd)
fc=${OMA_FC:-/home/ubuntu/math/formal-conjectures}
export PATH="/home/ubuntu/math/lean-toolchain/lean-4.33.1-linux/bin:$PATH"
build_dir=$(mktemp -d)
mathlib_path=$(cd "$fc" && lake env printenv LEAN_PATH)
export LEAN_PATH="$build_dir:$root/round3:$root/round2:$root:$mathlib_path"
cd "$root"
python3 "$here/verify.py"
if [[ ${1:-} == --alphabet ]]; then
  python3 "$here/fourier-witness.py" "$root/round2/edges8.bin"
fi
for module in BaseFactors Twin TwinH3; do
  lean -o "$build_dir/$module.olean" "$here/$module.lean"
done
echo "Three sixth-round Lean modules verified."
