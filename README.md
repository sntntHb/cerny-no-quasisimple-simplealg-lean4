# No Quasi-Simple Automaton Has Simple Synchronized Algebra (`arXiv:2612.02285`)

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0_(Init--only)-blue)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![Verify Lean 4](https://github.com/sntntHb/cerny-no-quasisimple-simplealg-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/cerny-no-quasisimple-simplealg-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25076106.svg)](https://doi.org/10.5281/zenodo.25076106)

Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms) negative resolution of **Remark 4.10 (`rem:quasisimple-simplealg`)** from Emanuele Rodaro and Riccardo Venturi, *Structure of Possible Minimal Counterexamples to the Černý Conjecture* (`arXiv:2612.02285`, December 1, 2026; `MATH-10534`).

## Main Results

1. **No Monolith (`CernyNoQuasiSimpleSimpleAlg.no_monolith_of_non_simple_simple_algebra`):** Every non-simple deterministic finite automaton $\mathcal{A}$ with simple synchronized algebra $R_K(\mathcal{A}) \simeq \mathbb{M}_d(K)$ over any field $K$ of characteristic $0$ (in particular $K = \mathbb{C}$) possesses two nontrivial congruences $\theta_1, \theta_2$ with trivial intersection $\theta_1 \cap \theta_2 = \Delta_Q$, hence has **no monolith**.
2. **Negative Resolution of Remark 4.10 (`CernyNoQuasiSimpleSimpleAlg.no_quasisimple_with_simple_algebra`):** **No quasi-simple automaton can have simple synchronized algebra $R_K(\mathcal{A}) \simeq \mathbb{M}_d(K)$** over any field $K$ of characteristic $0$.
3. **Sharp 5-State Witness (`sharpDFA5_sync`, `sharpDFA5_not_simple`, `sharpDFA5_simple_algebra`, `sharpDFA5_no_monolith`):** Explicit 5-state, 2-letter synchronizing non-simple DFA ($\lvert M(\mathcal{A}_5) \rvert = 7$, reset word $bab$) with $R_K(\mathcal{A}_5) \simeq \mathbb{M}_2(K)$ ($k = 2$) and 3 proper nontrivial congruences with trivial intersection, proving non-vacuity and sharpness.

The proof constructs commutative rings, characteristic $0$ fields, polynomials, Gauss's lemma for $k$-th roots of monic integer polynomials, Laplace determinants with $\det(AB) = \det(A)\det(B)$, characteristic polynomials, Kronecker products, idempotent diagonalization, $0$-minimal ideals of finite transformation monoids, and Burnside's lemma from scratch.

## Files

- [`NoQuasiSimpleSimpleAlgebra.lean`](NoQuasiSimpleSimpleAlgebra.lean) — 7,152-line standalone pure Lean 4 (`Init`-only) formalization (6 main exported theorems audited to standard axioms only).
- [`verify_all.py`](verify_all.py) — portable stdlib-only verifier (static audit, Lean 4 compilation + axiom check, and exact rational/congruence-lattice check of `sharpDFA5`).
- [`REPORT.md`](REPORT.md) — complete proof and verification summary.

## Verification

```bash
lean NoQuasiSimpleSimpleAlgebra.lean
python verify_all.py
```

Requires Lean 4 `v4.36.0` and Python 3.10+.
