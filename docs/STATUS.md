# Verification status, 12 December 2026

We proved the law of large numbers in Theorem 1.3, line 164 of `paper/main.tex`, with the approved exponential clock construction. We retain every binder of the approved statement. The clock arrays may have arbitrary dependence across different scales. See [the proof outline](PLAN.md) and [the Lean proof](../NonlinearVRJP/Provider/LocalTimeLLN.lean).

| Result | Lean declaration | Status |
| --- | --- | --- |
| Theorem 1.2(a) | `NonlinearVRJP.finite_range_ae` | Open |
| Theorem 1.2(b) | `NonlinearVRJP.exists_unique_vertex_totalLocalTime_eq_top_ae` | Open |
| ODE in Theorem 1.3 | `NonlinearVRJP.ode_wellPosed` | Proved |
| Theorem 1.3, law of large numbers | `NonlinearVRJP.tendsto_rescaled_localTime` | Proved |
| Theorem 1.3, Gaussian fluctuations | No approved declaration | Open |
| Corollary 1.4 | No approved declaration for the distributional limit | Open |

## Verification of the law of large numbers

We checked the exact approved signature against the source at lines 153–164 and the construction at lines 225–266, with conventions D1–D4 and D7. We checked an application at the original type independently of the proof. The statement digest, starting at `theorem` and ending immediately before the proof assignment, is `79eba070d3d1cd8ffc8071d51ef2fa9edefa371efaeb97715aff50907d9f3035`. The original declaration including its draft proof is bound by `approved_draft_sha256` in [the manifest](../frozen/manifest.json).

We compiled the Lean modules directly with Lean 4.36.0 and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, using the options from `lakefile.toml`. We checked the 21 modules in the proof individually with `leanchecker`. We also replayed all 214 project declarations in this dependency closure together with `Lean.Kernel.Environment.replay`. The axiom checks on both the provider and the final theorem reported only `propext`, `Classical.choice` and `Quot.sound`. The all-at-once invocation of the standalone checker crashed. The individual runs and the joint replay through Lean's API succeeded.

| Binder | Source or convention |
| --- | --- |
| `V`, `G` | Vertex type and undirected graph, line 153 |
| `G.LocallyFinite` | Typing for the skeleton, automatic for finite graphs |
| `Fintype V`, `hconn` | Finite connected graph, line 153 |
| `Nontrivial V` | D3, at least two vertices |
| `ϑ`, `hϑ` | Positive initial profile, lines 153–154 |
| `α`, `hα` | Power exponent greater than one, line 153 |
| `ρ` | Fixed starting vertex, line 153 |
| `y`, `hy0`, `hy` | Any solution of the initial value problem on the nonnegative half-line, lines 157–158 and D7 |
| `Ω`, `MeasurableSpace Ω`, `P`, `IsProbabilityMeasure P` | Ambient probability space |
| `χ`, `hχ_indep`, `hχ_law` | Independent mean-one exponential clocks in each row, lines 225–227 and D1 |
| `T`, `hT` | Positive time horizon, line 163 |
| `ε`, `hε` | Arbitrary positive tolerance for convergence in probability, line 164 |

For every positive integer `n`, `nullMeasurableSet_rescaled_localTime_deviation` verifies measurability of the uniform deviation event in the completed probability space. Its proof uses continuity and a countable dense subset of the time interval.

## Localisation and fluctuations

We proved non-explosion under the initial-time and weight assumptions of Theorem 1.2, using the first exponential clocks on directed trails. We also proved Lemma 5.10(a) on locally finite graphs. Almost surely a vertex is visited infinitely often exactly when it or a neighbour has infinite local time.

For Theorem 1.2(a), `finite_range_ae_of_confinement` proves the iteration and the reduction from the three probability estimates at lines 558–576. The bounds on the cut-set local times, the outward jump and subsequent confinement still require proofs. For Theorem 1.2(b), `ae_star_of_local_exclusion` proves all the visit conclusions on the event of finite range and no two vertices of infinite local time at distance one or two. The pair exclusions remain open.

For continuous monotone weights, `ae_tendsto_jumps_div_localTime` proves convergence of the number of crossings from a vertex with infinite local time to one with finite local time, divided by the local time at the starting vertex, to the final weight at the destination. We also proved `ae_eventually_incoming_bounds` at jump times. The lower bound there involves the mass of the adjacent vertices in the chosen set. The comparison with the entire cluster in Lemma 5.10(c) still needs the lower bound in part (b).

For the Gaussian fluctuation theorem and Corollary 1.4, we verified the explicit ODE in the equal-initial-time case and the scalar variance and covariance integrals in `Analysis/EqualInitial.lean`. The distributional limits and the quantitative estimates in lines 2239–2241 remain open.

## Proved (sorry-free, standard axioms only)

| Paper | Lean declaration | File |
| --- | --- | --- |
| Lemma B.2, determinant | `NonlinearVRJP.det_add_vecMulVec` | `NonlinearVRJP/Appendix/ShermanMorrison.lean` |
| Lemma B.2, inverse | `NonlinearVRJP.inv_add_vecMulVec` | `NonlinearVRJP/Appendix/ShermanMorrison.lean` |
| Lemma B.4 | `NonlinearVRJP.isBoundedUnder_rpow_mul_of_recursion` | `NonlinearVRJP/Appendix/RecursiveDecay.lean` |
| helper for B.4 | `NonlinearVRJP.log_div_le_sum_inv`, `NonlinearVRJP.exp_neg_mul_sum_inv_le` | `NonlinearVRJP/Appendix/RecursiveDecay.lean` |
| ODE existence (explicit branch + inverse of `Θ`) | `NonlinearVRJP.Provider.exists_ode_solution` | `NonlinearVRJP/Provider/OdeExistence.lean` |
| ODE uniqueness (positivity, conserved quantities, `Σ y = Σ ϑ + t`) | `NonlinearVRJP.Provider.ode_solution_unique` | `NonlinearVRJP/Provider/OdeUniqueness.lean` |
| Poisson equation `HQ = I − Π` with `Q` by formula (Qz) (Prop 4.2 route D8) | `NonlinearVRJP.Poisson.gen_poissonQ` | `NonlinearVRJP/Poisson/Basic.lean` |
| Maximum principle (invertibility of `H^{(j)}`, lines 782–786) | `NonlinearVRJP.Poisson.eq_zero_of_gen_eq_zero` | `NonlinearVRJP/Poisson/Basic.lean` |
| Stationarity `πH = 0` (def:pi) | `NonlinearVRJP.Poisson.sum_invariant_mul_gen` | `NonlinearVRJP/Poisson/Basic.lean` |
| Prop 3.3, analytic step (lines 516–531) | `NonlinearVRJP.le_exp_neg_mul_of_liminf_slope` | `NonlinearVRJP/Analysis/DiniGronwall.lean` |
| Section 2, construction API | `neighborSet_nonempty_of_connected`, `adj_skeleton_pos_succ`, `skeleton_pos_succ_ne`, `skeleton_time_eq_sum`, `skeleton_localTime_eq_sum`, `sum_skeleton_localTime`, `admissible_skeleton`, `holding_nonneg`, `monotone_skeleton_time`, `monotone_skeleton_localTime`, `localTime_skeleton_time` | `NonlinearVRJP/Construction/Skeleton.lean` |

## Repository checks

```text
DRAFT_ANCHORS: 2 NonlinearVRJP/Frozen/Thm12a.lean NonlinearVRJP/Frozen/Thm12b.lean
UNREGISTERED_SORRIES: 0
DRAFT_IMPORT_VIOLATIONS: 0
SEALED_THIS_TURN: 1 NonlinearVRJP.tendsto_rescaled_localTime
```
