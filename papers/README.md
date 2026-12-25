# Companion Papers and Online Supplements

This directory contains the LaTeX sources, vector figures, and compiled PDFs for both companion manuscripts prepared for the *Journal of Machine Learning Research* and their Lean-linked online supplements:

- `raytracer/`: **Paper 1** (*Constant-Speed Ray Tracing MCMC: Implicit Friction, Scaling Limits, and Boundaries Under Exact and Noisy Gradients*)
  - `paper/main.pdf` and `supplement/supplement.pdf`
- `thermostat/`: **Paper 2** (*Self-Tuning Matrix-Free Directional Friction for Stochastic Gradient MCMC*)
  - `paper/main.pdf` and `supplement/supplement.pdf`
- `common/macros_common.tex`: Shared notation contract loaded by both papers and supplements.

## Building

From either paper folder, run alternating `latexmk -pdf` passes so mutual `xr-hyper` cross-references (`S-` and `M-` prefixes) settle:

```bash
cd supplement && TEXINPUTS=.:../paper: latexmk -pdf supplement.tex
cd ../paper && latexmk -pdf main.tex
cd ../supplement && TEXINPUTS=.:../paper: latexmk -pdf supplement.tex
cd ../paper && latexmk -pdf main.tex
```

Verify statement parity against the Lean 4 archive from the repository root with `python3 proofs/check_ledger.py`.

## License

The manuscripts, online supplements, LaTeX sources, and figures in this directory are licensed under **Creative Commons Attribution 4.0 International (CC BY 4.0)**; see [LICENSE](LICENSE). The bundled `jmlr2e.sty` style file remains under its upstream terms.
