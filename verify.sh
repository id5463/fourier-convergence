#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")"

SOURCES="FourierConvergence.lean FourierConvergence/*.lean"
REQUIRED=(
  "FourierConvergence.dirichletKernel_eq_sin_div_sin"
  "FourierConvergence.fejerKernel_nonneg"
  "FourierConvergence.fejerKernel_le_inv_sin_sq"
  "FourierConvergence.tendsto_intervalIntegral_sin_mul"
  "FourierConvergence.dirichlet_tendsto_of_dini"
  "FourierConvergence.fejer_tendsto_of_continuousAt"
  "FourierConvergence.fejer_tendstoUniformly"
)

if grep -rnE '\b(sorry|admit|axiom)\b' $SOURCES; then
  echo "FAIL: found forbidden token (sorry/admit/axiom)"
  exit 1
fi

lake build FourierConvergence

chk=".verify_axioms_$$.lean"
trap 'rm -f "$chk"' EXIT
{
  echo "import FourierConvergence"
  for t in "${REQUIRED[@]}"; do
    echo "#print axioms $t"
  done
} > "$chk"

out=$(lake env lean "$chk" 2>&1)
printf '%s\n' "$out"

bad=$(printf '%s\n' "$out" \
  | grep "depends on axioms" \
  | sed 's/.*depends on axioms: *\[//; s/\].*//' \
  | tr ',' '\n' \
  | sed 's/^ *//; s/ *$//' \
  | grep -v '^$' \
  | sort -u \
  | grep -vE '^(propext|Classical\.choice|Quot\.sound)$' || true)

if [ -n "$bad" ]; then
  echo "FAIL: nonstandard axioms detected: $bad"
  exit 1
fi

echo "PASS (${#REQUIRED[@]} main theorems verified, standard axioms only)"
