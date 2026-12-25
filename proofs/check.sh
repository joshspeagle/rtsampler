#!/usr/bin/env bash
# Check every formal proof: Lean build, axiom audit, SymPy tests, and paper ledgers.
# Run from the repository root:  bash proofs/check.sh
# Lean build output stays in ~/.cache/rts-verify/lean (about 8 GB), outside the repo.
set -uo pipefail
export PATH="$HOME/.elan/bin:$PATH"
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
build="${RTS_LEAN_BUILD:-$HOME/.cache/rts-verify/lean}"
py="${RTS_PYTHON:-python3}"
command -v lake >/dev/null || { echo "Lean is missing: install elan (see proofs/README.md)"; exit 1; }

mkdir -p "$build/RTS"
# Mirror the Lean sources into the build cache so deleted modules cannot linger.
rsync -a --delete --prune-empty-dirs --include='*/' --include='*.lean' --exclude='*' \
  "$here/lean/RTS/" "$build/RTS/"
rsync -a "$here"/lean/{RTS.lean,Audit.lean,lakefile.toml,lean-toolchain,lake-manifest.json} "$build/"
log="$(mktemp -d)"

lean_check() {
  cd "$build" || return 1
  if [ ! -d .lake/packages/mathlib/.lake/build ]; then lake exe cache get || return 1; fi
  lake build RTS && lake env lean Audit.lean
}
lean_check > "$log/lean" 2>&1 & lean_pid=$!
pids=(); names=()
for t in "$here"/sympy/test_*.py; do
  n="$(basename "$t")"
  "$py" -B -m pytest -q -p no:cacheprovider "$t" > "$log/$n" 2>&1 & pids+=($!); names+=("$n")
done

fail=0
"$py" -B "$here/check_ledger.py" > "$log/ledger" 2>&1 && echo "ok    ledger: $(cat "$log/ledger")" \
  || { fail=1; echo "FAIL  ledger"; cat "$log/ledger"; }
for i in "${!pids[@]}"; do
  if wait "${pids[$i]}"; then echo "ok    ${names[$i]}: $(tail -1 "$log/${names[$i]}")"
  else fail=1; echo "FAIL  ${names[$i]}"; tail -30 "$log/${names[$i]}"; fi
done
if wait "$lean_pid"; then echo "ok    lean: $(grep -o 'audited .*' "$log/lean")"
else fail=1; echo "FAIL  lean"; grep -A15 'error' "$log/lean" | head -80; fi
[ ${#pids[@]} -gt 0 ] || { echo "FAIL  no SymPy tests found"; fail=1; }
exit $fail
