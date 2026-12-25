# Published C Comparison Driver

This directory contains the unmodified C source files from Peter Behroozi's Ray Tracing Sampler (`raytrace.c` and `raytrace.h`, commit `0184db2`, Copyright 2025 Peter Behroozi) alongside our lockstep comparison harness used to reproduce Figure 1 of Paper 1.

## Licenses

- `raytrace.c` and `raytrace.h`: **Apache License, Version 2.0** (Copyright 2025 Peter Behroozi; license header preserved verbatim in `raytrace.c`, full license text in [LICENSE-APACHE-2.0](LICENSE-APACHE-2.0)).
- Comparison harness (`ubdriver.c`, `ubcore.h`, `ubmirror.h`, `ubrng.h`, `ubanalyze.py`, `ubfit.py`, `build.sh`, `run_queue.sh`, `queue.txt`): **MIT License** (see repository root [LICENSE](../../../../LICENSE)).

## Building and Running

From the repository root (requires `gcc`):

```bash
bash experiments/raytracer/scripts/published_driver/build.sh
bash experiments/raytracer/scripts/published_driver/run_queue.sh
bash experiments/common/draw.sh raytracer puzzle.py
```

Outputs are written under `experiments/raytracer/data/published_code/` (ignored by Git).
