# Nonlinear-VRJPs

A Lean 4 formalization of

> A. Collevecchio and T.-M. Nguyen, *Strongly vertex-reinforced jump process on
> graphs with bounded degree*.

The pinned LaTeX source and bibliography are in [`paper/`](paper/).

## Main results targeted

| Result | Paper lines | Status |
| --- | --- | --- |
| Theorem 1.2(a): finite range of the strongly reinforced VRJP on bounded-degree graphs | 136–139 | **proved** in [Thm12a.lean](NonlinearVRJP/Frozen/Thm12a.lean) |
| Theorem 1.2(b): a unique vertex with infinite local time; star-shaped localisation | 140–148 | statement frozen (approved), proof open |
| Theorem 1.3, law of large numbers for the rescaled local times | 153–164 | **proved** in [Thm13LLN.lean](NonlinearVRJP/Frozen/Thm13LLN.lean) |
| ODE well-posedness for Theorem 1.3 (line 158) | 157–158, 2232–2236 | **proved** (frozen anchor sealed) |
| Theorem 1.3, Gaussian fluctuations in `D([0,T], ℝ^V)` | 166–167 | design pending (Skorokhod space, Gaussian process) |
| Corollary 1.4: Gaussian free field limit at fixed times | 174–179 | ODE and variance integral proved, distributional limit open |

See [`docs/STATUS.md`](docs/STATUS.md) for the dated, declaration-level status.

## Proof of finite range

We count the vertices visited by the first `N` jumps. At the first visit to a vertex or one of its neighbours, all the clocks based at these vertices are still unused. When the nearby local times are bounded, we have a uniform positive probability of staying in this ball. Otherwise, a previously visited vertex nearby has a large first clock. Summing over vertices, we obtain a bound on the expected number of visited vertices that is uniform in `N`. See [the proof](NonlinearVRJP/Provider/FiniteRange.lean).

## Proof of the law of large numbers

For the exponential clock construction of Section 2 we prove uniform convergence in probability on every bounded time interval. We allow any coupling between different values of `n`. First we compare the number of jumps along each directed edge with the integrated rate, including the part of the current clock already used. Using the strong law for the clocks, the Poisson equation on short intervals and Grönwall’s inequality, we prove the limit in line 164. The second moment bound in line 2241 and the Gaussian limit in line 166 remain open.

## Proved auxiliary results

| Paper | Lean |
| --- | --- |
| Lemma B.2 (matrix determinant lemma, Sherman–Morrison) | `NonlinearVRJP.det_add_vecMulVec`, `NonlinearVRJP.inv_add_vecMulVec` |
| Lemma B.4 (polynomial decay of a perturbed recursion) | `NonlinearVRJP.isBoundedUnder_rpow_mul_of_recursion` |
| Prop 3.3, analytic step: Grönwall inequality for right Dini derivatives | `NonlinearVRJP.le_exp_neg_mul_of_liminf_slope` |
| Section 2 construction: adjacency, jump/local-time formulas, monotonicity, conservation, consistency of `L(v, t)` at jump times | `NonlinearVRJP/Construction/Skeleton.lean` |
| Proposition 2.2 under the assumptions of Theorem 1.2 | `NonlinearVRJP.ae_tendsto_skeleton_time_of_bounded_degree` |
| Proposition 3.2 at jump times | `NonlinearVRJP.exists_conditional_confinement` |
| Lemma 5.10(a), finite crossings, and the characterisation of infinite visits | `NonlinearVRJP.ae_bddAbove_jumps_of_totalLocalTime_ne_top`, `NonlinearVRJP.ae_infinite_visits_iff` |

## Building

Toolchain `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`, plus
[google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers)
pinned by commit.

```bash
lake exe cache get   # Mathlib binary cache, where reachable
lake build NonlinearVRJP NonlinearVRJP.Frozen.Thm12a NonlinearVRJP.Frozen.OdeWellPosed NonlinearVRJP.Frozen.Thm13LLN
python3 scripts/check_frozen.py
```

## Workflow

Main statements are frozen only after the authors approve the exact Lean text
(frozen-anchor workflow; see [`CLAUDE.md`](CLAUDE.md)). The records are:

- [`docs/SOURCE_TRANSCRIPTION.md`](docs/SOURCE_TRANSCRIPTION.md): planning transcription of the results;
- [`docs/FINDINGS.md`](docs/FINDINGS.md): candidate errors in the paper;
- [`docs/DEVIATIONS.md`](docs/DEVIATIONS.md): approved conventions and pending proof choices;
- [`docs/BACKGROUND.md`](docs/BACKGROUND.md): survey of reusable Lean libraries.
