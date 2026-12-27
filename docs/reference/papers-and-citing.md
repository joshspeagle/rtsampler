# Papers, Licenses, and Citing

The `rtsampler` repository accompanies two companion *Journal of Machine Learning Research* manuscripts (Speagle, 2026). Both build on the Ray Tracing Sampler of Behroozi (2026).

## Companion Manuscripts and Supplements

| Document | Title | GitHub PDF |
|---|---|---|
| Paper 1 | *Constant-Speed Ray Tracing MCMC: Implicit Friction, Scaling Limits, and Boundaries Under Exact and Noisy Gradients* (Speagle, 2026) | [main.pdf](https://github.com/joshspeagle/rtsampler/blob/main/papers/raytracer/paper/main.pdf) |
| Paper 1 Supplement | Unified Lean-linked Online Supplement for Paper 1 | [supplement.pdf](https://github.com/joshspeagle/rtsampler/blob/main/papers/raytracer/supplement/supplement.pdf) |
| Paper 2 | *Self-Tuning Matrix-Free Directional Friction for Stochastic Gradient MCMC* (Speagle, 2026) | [main.pdf](https://github.com/joshspeagle/rtsampler/blob/main/papers/thermostat/paper/main.pdf) |
| Paper 2 Supplement | Unified Lean-linked Online Supplement for Paper 2 | [supplement.pdf](https://github.com/joshspeagle/rtsampler/blob/main/papers/thermostat/supplement/supplement.pdf) |

Source LaTeX files and build instructions live in `papers/` on GitHub. For the formal statement ledgers linked to each paper, see the [Proof Explorer](../proofs/index.md).

## Upstream Method Citation (Behroozi, 2026)

When referencing the constant-speed Ray Tracing Sampler or the Figure 1 comparison harness, also cite:

- Peter Behroozi (2026). *The Ray Tracing Sampler: Bayesian Sampling of Neural Networks for Everyone*. *The Open Journal of Astrophysics*, 9. DOI: [10.33232/001c.165932](https://doi.org/10.33232/001c.165932), `arXiv:2510.25824`.

## Machine-Readable Citation and BibTeX

Machine-readable citation metadata for the software, both companion papers, and Behroozi (2026) is maintained in [CITATION.cff](https://github.com/joshspeagle/rtsampler/blob/main/CITATION.cff).

```bibtex
@software{speagle2026rtsampler,
  author  = {Speagle, Joshua S.},
  title   = {rtsampler: samplers for Bayesian models with exact and mini-batch gradients},
  version = {0.2.1},
  year    = {2026},
  url     = {https://github.com/joshspeagle/rtsampler},
  license = {MIT}
}

@article{speagle2026raytracer,
  author = {Speagle, Joshua S.},
  title  = {Constant-Speed Ray Tracing MCMC: Implicit Friction, Scaling Limits, and Boundaries Under Exact and Noisy Gradients},
  year   = {2026},
  note   = {Companion manuscript (Paper 1, Journal of Machine Learning Research preprint)}
}

@article{speagle2026thermostat,
  author = {Speagle, Joshua S.},
  title  = {Self-Tuning Matrix-Free Directional Friction for Stochastic Gradient MCMC},
  year   = {2026},
  note   = {Companion manuscript (Paper 2, Journal of Machine Learning Research preprint)}
}

@article{behroozi2026raytracing,
  author  = {Behroozi, Peter},
  title   = {The Ray Tracing Sampler: Bayesian Sampling of Neural Networks for Everyone},
  journal = {The Open Journal of Astrophysics},
  volume  = {9},
  year    = {2026},
  doi     = {10.33232/001c.165932},
  eprint  = {2510.25824}
}
```

## License Breakdown

Repository components carry three distinct open-source licenses:

| Component | Path | License |
|---|---|---|
| Python package, experiment scripts, comparison harness, and Lean 4 / SymPy proof archive | `src/`, `tests/`, `examples/`, `proofs/`, `experiments/` (except the two files below) | [MIT License](https://github.com/joshspeagle/rtsampler/blob/main/LICENSE) (`Copyright (c) 2026 Josh Speagle`) |
| Companion manuscripts, online supplements, LaTeX sources, and vector figures | `papers/` (bundled `jmlr2e.sty` retains its upstream terms) | [CC BY 4.0](https://github.com/joshspeagle/rtsampler/blob/main/papers/LICENSE) (`Copyright (c) 2026 Joshua S. Speagle`) |
| Unmodified Behroozi (2026) C comparison source files | `experiments/raytracer/scripts/published_driver/raytrace.c`, `raytrace.h` (commit `0184db2`) | [Apache License 2.0](https://github.com/joshspeagle/rtsampler/blob/main/experiments/raytracer/scripts/published_driver/LICENSE-APACHE-2.0) (`Copyright 2025 Peter Behroozi`) |
