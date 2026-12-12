# Nonlinear-VRJPs

A Lean 4 formalization of

> A. Collevecchio and T.-M. Nguyen, *Strongly vertex-reinforced jump process on
> graphs with bounded degree*.

The pinned LaTeX source and bibliography are in [`paper/`](paper/).

## Main results targeted

| Result | Paper lines | Status |
| --- | --- | --- |
| Theorem 1.2(a): finite range of the strongly reinforced VRJP on bounded-degree graphs | 136–139 | statement frozen (approved), proof open |
| Theorem 1.2(b): a unique vertex with infinite local time; star-shaped localisation | 140–148 | statement frozen (approved), proof open |
| Theorem 1.3, law of large numbers for the rescaled local times | 153–164 | statement frozen (approved), proof open |
| ODE well-posedness for Theorem 1.3 (line 158) | 157–158, 2232–2236 | **proved** (frozen anchor sealed) |
| Theorem 1.3, Gaussian fluctuations in `D([0,T], ℝ^V)` | 166–167 | design pending (Skorokhod space, Gaussian process) |
| Corollary 1.4: Gaussian free field limit at fixed times | 174–179 | design pending |

See [`docs/STATUS.md`](docs/STATUS.md) for the dated, declaration-level status.

## Proved auxiliary results (sorry-free)

| Paper | Lean |
| --- | --- |
| Lemma B.2 (matrix determinant lemma, Sherman–Morrison) | `NonlinearVRJP.det_add_vecMulVec`, `NonlinearVRJP.inv_add_vecMulVec` |
| Lemma B.4 (polynomial decay of a perturbed recursion) | `NonlinearVRJP.isBoundedUnder_rpow_mul_of_recursion` |
| Prop 3.3, analytic step: Grönwall inequality for right Dini derivatives | `NonlinearVRJP.le_exp_neg_mul_of_liminf_slope` |
| Section 2 construction: adjacency, jump/local-time formulas, monotonicity, conservation, consistency of `L(v, t)` at jump times | `NonlinearVRJP/Construction/Skeleton.lean` (definitions proposed, awaiting approval) |

## Building

Toolchain `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`, plus
[google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers)
pinned by commit.

```bash
lake exe cache get   # Mathlib binary cache, where reachable
lake build
```

## Workflow

Main statements are frozen only after the authors approve the exact Lean text
(frozen-anchor workflow; see [`CLAUDE.md`](CLAUDE.md)). The records are:

- [`docs/SOURCE_TRANSCRIPTION.md`](docs/SOURCE_TRANSCRIPTION.md): planning transcription of the results;
- [`docs/FINDINGS.md`](docs/FINDINGS.md): candidate errors in the paper;
- [`docs/DEVIATIONS.md`](docs/DEVIATIONS.md): deliberate formalization choices awaiting rulings;
- [`docs/BACKGROUND.md`](docs/BACKGROUND.md): survey of reusable Lean libraries.
