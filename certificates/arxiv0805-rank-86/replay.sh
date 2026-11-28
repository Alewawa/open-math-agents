#!/usr/bin/env bash
set -euo pipefail

certificate_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
checkout="$(cd "${1:?Provide the pinned formal-conjectures checkout with OMAReductions set up.}" && pwd)"
parent=OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H1_R1
output="$(mktemp -d)"
trap 'rm -rf "$output"' EXIT

cd "$checkout"
lake build "$parent"
export LEAN_PATH="$output${LEAN_PATH:+:$LEAN_PATH}"
export certificate_dir output
build_module() {
  local source="$1"
  local module="${source##*/}"
  lake env lean -j 1 --root="$certificate_dir" -o "$output/${module%.lean}.olean" "$source"
}
export -f build_module
build_module "$certificate_dir/Arxiv0805ArithmeticCore.lean"
build_module "$certificate_dir/Arxiv0805FastRows.lean"
printf '%s\0' "$certificate_dir"/Arxiv0805ArithmeticShard*.lean \
  "$certificate_dir"/Arxiv0805Extended[0RV]*.lean |
  xargs -0 -n1 -P "${OMA_CERT_JOBS:-2}" bash -c 'build_module "$1"' _
build_module "$certificate_dir/Arxiv0805ExtendedFoundation.lean"
build_module "$certificate_dir/Arxiv0805Arithmetic.lean"
{
  cat "$certificate_dir/Arxiv0805Solution.lean"
  printf '\n#print axioms OMA.solution\n'
} > "$output/SolutionAudit.lean"
lake env lean -j 1 --root="$output" "$output/SolutionAudit.lean"
