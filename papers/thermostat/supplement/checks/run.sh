#!/bin/bash
# run.sh [SCRIPT ...]: runs the named checks of this folder, or all of them, with one thread and one after another.
# The exit code is the number of scripts that fail.
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
all="friction_and_halves skewed_errors size_of_bias epoch_heat automatic_step many_data cost one_estimate noise_limit unseen_errors near_normal nonlinear_price explicit_bias reference_points linear_growth long_runs epoch_price running_text"
cd "$(dirname "$0")" || exit 1
bad=0
for s in ${@:-$all}; do
  s=${s%.py}
  if out=$(~/.venvs/default/bin/python "$s.py" 2>&1); then r=passed; else r=FAILED; bad=$((bad + 1)); fi
  if [ $# = 1 ] || [ $r = FAILED ]; then echo "$out"; fi
  echo "$s $r: $(echo "$out" | tail -1)"
done
exit $bad
