#!/usr/bin/env bash
# Run an experiment script for one of the two papers and log output to PAPER/logs.
#   bash experiments/common/run.sh PAPER SCRIPT [ARGUMENTS]
#   bash experiments/common/run.sh thermostat bands.py doctor
# PAPER is "thermostat" or "raytracer". By default scripts use the repository's
# root package src/ (rtsampler v0.2.1). Override RTSAMPLER to test another tree.
# Every run defaults to one CPU thread and double precision (set JAX_PLATFORMS=cuda
# for GPU benchmarks).
experiments=$(cd "$(dirname "$0")/.." && pwd)
paper=$1 script=$2
shift 2 || exit 1
cd "$experiments/$paper/scripts" || exit 1
package="${RTSAMPLER:-$experiments/../src}"
py="${RTS_PYTHON:-python3}"
export PYTHONPATH="$package:$experiments/common:$experiments/thermostat/scripts"
export JAX_ENABLE_X64=1 JAX_PLATFORMS="${JAX_PLATFORMS:-cpu}"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export XLA_FLAGS="--xla_cpu_multi_thread_eigen=false intra_op_parallelism_threads=1"
mkdir -p ../logs
name=$(echo "${script%.py} $*" | tr -c 'A-Za-z0-9._\n-' '_')
version=$("$py" -c 'import rtsampler; print(rtsampler.__version__)')
{
  echo "package rtsampler-$version, $(date '+%F %T'), cores 1: $script $*"
  "$py" -u "$script" "$@"
  echo "exit $?, $(date '+%F %T')"
} 2>&1 | tee "../logs/$name.log"
