#!/usr/bin/env bash
# Check all finished Lean proofs once more with three programs that do not use Lean's kernel: nanoda, con-ron and con-leche.
# They come with the Lean toolchain. Run check.sh first, because this script reads the compiled files.
# Run from the repository root:  bash proofs/recheck.sh [first group [last group]]
# Every group has 100 modules and is checked together with everything it uses from Mathlib. It needs about 9 GB of memory,
# and the script waits until so much is free.
set -uo pipefail
export PATH="$HOME/.elan/bin:$PATH"
build="${RTS_LEAN_BUILD:-$HOME/.cache/rts-verify/lean}"; out="$HOME/.cache/rts-verify/recheck"; size=100
cd "$build" || { echo "FAIL  no build in $build: run check.sh first"; exit 1; }
tc="$(lean --print-prefix)/bin"; mkdir -p "$out"
for p in leanexport nanoda_bin con-ron con-leche; do [ -x "$tc/$p" ] || { echo "FAIL  $p is missing in $tc"; exit 1; }; done

# one line for each module: its name and the names of all its theorems, definitions and instances
cat > "$out/Names.lean" <<'LEAN'
import RTS
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let some f ← IO.getEnv "RTS_NAMES" | throwError "RTS_NAMES is not set"
  let mut s := ""
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    unless (`RTS).isPrefixOf m && m != `RTS do continue
    let mut l := toString m
    for c in data.constNames do
      if c.isInternalDetail || (`_private).isPrefixOf c then continue
      l := l ++ " " ++ toString c
    s := s ++ l ++ "\n"
  IO.FS.writeFile f s
LEAN
RTS_NAMES="$out/names.txt" lake env lean "$out/Names.lean" || { echo "FAIL  the list of names"; exit 1; }
LEAN_PATH="$(lake env printenv LEAN_PATH)"; export LEAN_PATH
n=$(wc -l < "$out/names.txt"); groups=$(( (n + size - 1) / size )); first=${1:-1}; last=${2:-$groups}; fail=0; done_names=0
[ "$n" -gt 0 ] || { echo "FAIL  no modules found"; exit 1; }
echo "$n modules in $groups groups"
for i in $(seq "$first" "$last"); do
  until [ "$(awk '/MemAvailable/ {print int($2/1048576)}' /proc/meminfo)" -ge "${RTS_FREE_GB:-9}" ]; do sleep 10; done
  t0=$SECONDS; f="$out/group$i.ndjson"
  sed -n "$(( (i - 1) * size + 1 )),$(( i * size ))p" "$out/names.txt" > "$out/group$i.txt"
  mapfile -t mods < <(cut -d' ' -f1 "$out/group$i.txt"); mapfile -t names < <(cut -d' ' -f2- -s "$out/group$i.txt" | tr ' ' '\n' | grep .)
  if ! nice "$tc/leanexport" "${mods[@]}" -- "${names[@]}" > "$f" 2> "$out/export.log"; then
    fail=1; echo "FAIL  group $i: export"; tail -3 "$out/export.log" | cut -c1-300; rm -f "$f"; continue; fi
  cat > "$out/nanoda.json" <<JSON
{"export_file_path": "$f", "use_stdin": false, "num_threads": 3, "stack_size_bytes": 268435456,
 "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true,
 "nat_extension": true, "string_extension": true, "print_success_message": true}
JSON
  a="$(nice "$tc/nanoda_bin" "$out/nanoda.json" 2>&1)"; ra=$?
  b="$(nice "$tc/con-ron" --jobs=3 "$f" 2>&1)"; rb=$?
  c="$(nice "$tc/con-leche" --jobs=3 "$f" 2>&1)"; rc=$?
  rm -f "$f"
  if [ $ra -eq 0 ] && [ $rb -eq 0 ] && [ $rc -eq 0 ] && grep -q 'no typechecker errors' <<< "$a" && grep -q '^accepted\|accepted [0-9]' <<< "$b" && grep -q 'accepted [0-9]' <<< "$c"; then
    done_names=$(( done_names + ${#names[@]} )); echo "ok    group $i: ${#mods[@]} modules, ${#names[@]} names, accepted by all three ($((SECONDS - t0)) s)"
  else fail=1; echo "FAIL  group $i: nanoda $ra, con-ron $rb, con-leche $rc"; printf '%s\n' "$a" "$b" "$c" | tail -12 | cut -c1-400; fi
done
[ $fail -eq 0 ] && echo "ok    $done_names names in groups $first to $last of $groups"
exit $fail
