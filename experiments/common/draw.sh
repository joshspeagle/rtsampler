#!/usr/bin/env bash
# Draw a figure of one of the two papers from stored data, without a log.
#   bash experiments/common/draw.sh PAPER SCRIPT [ARGUMENTS]
#   bash experiments/common/draw.sh raytracer puzzle.py
# A drawing script reads experiments/PAPER/data/ and writes figures/ and numbers/.
# RTSAMPLER selects the package source as in run.sh. By default scripts use the
# repository's root package src/ (rtsampler v0.2.1). Never mix versions in one figure.
experiments=$(cd "$(dirname "$0")/.." && pwd)
paper=$1 script=$2
shift 2 || exit 1
cd "$experiments/$paper/scripts" || exit 1
package="${RTSAMPLER:-$experiments/../src}"
py="${RTS_PYTHON:-python3}"
export PYTHONPATH="$package:$experiments/common:$experiments/thermostat/scripts"
export PYTHONDONTWRITEBYTECODE=1
export MPLCONFIGDIR="${MPLCONFIGDIR:-/tmp/mpl-cache}"
export JAX_ENABLE_X64=1 JAX_PLATFORMS="${JAX_PLATFORMS:-cpu}"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
exec "$py" -u "$script" "$@"
