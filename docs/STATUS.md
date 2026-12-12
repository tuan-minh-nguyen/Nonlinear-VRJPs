# Verification status, 12 December 2026

We proved both parts of Theorem 1.2, both limits in Theorem 1.3 and Corollary 1.4 for the approved exponential clock construction. The four previously approved statements are unchanged. The two Gaussian limits await approval of the precise theorem statements. The clock arrays may have arbitrary dependence across different scales. See [the proof outline](PLAN.md), [the finite range proof](../NonlinearVRJP/Provider/FiniteRange.lean) and [the law of large numbers](../NonlinearVRJP/Provider/LocalTimeLLN.lean).

| Result | Lean declaration | Status |
| --- | --- | --- |
| Theorem 1.2(a) | `NonlinearVRJP.finite_range_ae` | Proved |
| Theorem 1.2(b) | `NonlinearVRJP.exists_unique_vertex_totalLocalTime_eq_top_ae` | [Proved for real $\beta>1$](../NonlinearVRJP/Frozen/Thm12bV2.lean#L44) |
| ODE in Theorem 1.3 | `NonlinearVRJP.ode_wellPosed` | Proved |
| Theorem 1.3, law of large numbers | `NonlinearVRJP.tendsto_rescaled_localTime` | Proved |
| Theorem 1.3, Gaussian fluctuations | [`Provider.exists_continuous_fluctuation_limit`](../NonlinearVRJP/Provider/Fluctuations.lean#L37) | Proved in both topologies, pending statement approval |
| Corollary 1.4 | [`Provider.pinned_density_and_localTime_limit`](../NonlinearVRJP/Provider/GaussianField.lean#L34) | Proved with the density of line 171, pending statement approval |

The [README](../README.md#verification-status) lists every numbered result in the manuscript, including both appendices.

We checked all 320 project modules with the pinned Lean compiler. We replayed the declarations together using Lean’s replay API. Of 2695 declarations, the compiler generated one implementation of the recursion in `fastTrail` marked unsafe. Lean omits this implementation from proof replay. No project proof depends on a custom axiom. We also checked the finite range, localisation and law of large numbers statements against independently written types. We checked the two proposed Gaussian statements separately. Neither has been registered.

## Scaling exponent in Theorem 1.2(b)

On 12 December 2026 we applied the approved correction to the exponent in [version 2](../NonlinearVRJP/Frozen/Thm12bV2.lean#L51). We checked that the statement agrees with the approved draft and that the only change from version 1 is the real exponent. We record the justification and outstanding recommendations in [Suggested changes](SUGGESTED_CHANGES.md).

The independent type check and the axiom checks on the theorem and its proof reported only `propext`, `Classical.choice` and `Quot.sound`. We also checked the axiom dependencies of 449 distinct declarations across the project.

## Conditional jump law

In [Lemma B.6](../NonlinearVRJP/Construction/RaceMinimum.lean#L81) we prove the joint law of the minimum, its minimiser and all remaining residuals for arbitrary Borel sets. For [Proposition 2.1](../paper/main.tex#L271) we verify the [sample path properties](../NonlinearVRJP/Construction/BeforeExplosion.lean#L198) and the occupation formula before explosion. We assume positive initial times and positive locally bounded Borel reinforcement. We may extend the weight by one at zero, since every local time stays strictly positive.

For each jump number we condition on the observed jump times, positions, local times and traversal counts. We prove the [product exponential law for the residual clocks](../NonlinearVRJP/Construction/ResidualSurvival.lean#L147) and the [law of the next holding time and destination](../NonlinearVRJP/Construction/NextJump.lean#L48).

At each fixed $t\ge0$, we observe the path up to $t$ with an additional state at and after explosion. We prove [measurability of the history](../NonlinearVRJP/Construction/LiveObservation.lean#L170) on the completed probability space. We bound the rates within distance two of the current vertex. We prove the conditional limits for [one specified jump](../NonlinearVRJP/Construction/LiveTransition.lean#L55) and for [two or more jumps](../NonlinearVRJP/Construction/LiveTransition.lean#L90) as $h\downarrow0$ through all positive reals.

In [Proposition 2.2](../NonlinearVRJP/Localisation/RecordNonExplosion.lean#L153) we prove the full boundary sum criterion, including the case $\ell_*=0$. We only require measurability and local boundedness on the open positive half-line. See the [proof by summation over first visits](PLAN.md#non-explosion).

## Verification of finite range

We checked the approved statement against lines 95–116, 125–129 and 136–139, using conventions D1–D4. Its SHA-256 digest from `theorem` to just before the proof assignment is `9d35120087818254e3567680e86e6c9501f6348bcb2e62af09c8957fa2292a76`. The original file digest is recorded in [the manifest](../frozen/manifest.json). We derive countability of the graph from connectedness and local finiteness. We require neither differentiability nor either scaling condition in part (b). The proof of `Provider.finite_range_ae` depends only on `propext`, `Classical.choice` and `Quot.sound`.

For [Proposition 3.2](../NonlinearVRJP/Localisation/ContinuousConfinement.lean#L84) we prove a uniform positive lower bound on the conditional probability of staying within distance one of the starting vertex at every real time $t\ge0$. On each confined path with regular clocks, we prove that the [jump times diverge](../NonlinearVRJP/Localisation/ContinuousConfinement.lean#L62). For measurable clocks we identify the [conditioning σ-algebra](../NonlinearVRJP/Localisation/ContinuousConfinement.lean#L73) of line 395. For clocks measurable up to null sets, we take its intersection with the ambient σ-algebra. We also proved the corresponding estimate on first entry at a neighbour. Counting first visits by distance, we prove the [geometric bound in Theorem 3.1](../NonlinearVRJP/Provider/GeometricRange.lean#L232) and deduce finite range. Separately, we prove the [conditional tail in Proposition 3.3](../NonlinearVRJP/Localisation/CutLocalTime.lean#L74) and strict positivity of the denominator.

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

Using finite range, we proved that the vertices of infinite local time form a finite nonempty set and that a vertex is visited infinitely often exactly when it or a neighbour belongs to this set. Across any partition of this set into two nonempty parts, some pair has distance at most two. See [`ae_finite_nonempty_infinite_localTime`](../NonlinearVRJP/Localisation/InfiniteSet.lean).

For Proposition 5.9 we proved an eventual lower bound on the ratio of the local time at a vertex of infinite local time to the sum at its neighbours. We work simultaneously at all vertices, both at jump times and for all sufficiently large real times. Our proof compares the integrated rates on incoming and outgoing edges and sums the increments until the local time at the vertex doubles.

For the two claims in the proof of Proposition 5.9, we verify the [times and levels](../NonlinearVRJP/Localisation/RatioClaims.lean#L84) directly. We prove the [two assertions](../NonlinearVRJP/Localisation/RatioClaims.lean#L134) as consequences of Theorem 5.8. We first prove Proposition 5.9 by a separate argument using the clocks. We do not invoke either claim in the proof of Theorem 5.8. Separately we [deduce Claim 2 from Claim 1](../NonlinearVRJP/Localisation/RatioRecursion.lean#L179) by the Borel–Cantelli lemma and induction. Using Lemma B.4 we [exclude the exceptional event from Claim 2](../NonlinearVRJP/Localisation/RatioRecursion.lean#L266) without any uniqueness hypothesis.

| Statement | Checked declarations |
| --- | --- |
| Proposition 4.2, finite graph identities for the explicit solution | `gen_poissonQ`, `poissonQ_gen`, `sum_poissonQ`, `sum_invariant_mul_poissonQ` |
| Proposition 5.1(a), paths and moments | `ae_isCadlag_compensatedPhi`, `exists_bound_compensatedPhi`, `memLp_compensatedPhi_at_time` |
| Proposition 5.1(a), carré du champ | `gen_phi_sq_sub_two_mul_gen_phi`, `bracketIntegrand_eq` |
| Proposition 5.1(a), martingale and predictable quadratic variation | `integral_jump_compensation`, `integral_pairProcess_holding`, `martingale_compensatedPhi_bracket` |
| Proposition 5.1(b), explicit solution | `phiPartial_eq_sum`, `intervalIntegrable_phiPartial`, `phiDrift_eq_integral` |
| Proposition 5.2, explicit solution | `integral_occupation`, `reciprocalTime_sub_eq`, `ae_reciprocalTime_sub_eq` |
| Lemma 5.4 | `abs_kappa_le_of_adj`, `le_abs_kappa`, `abs_derivWithin_kappaCurve_le_of_adj` |
| Proposition 5.5, convergence and tail bounds | `ae_pair_limit_of_liminf_pos`, `eventually_bracketTail_of_adj`, `abs_phiPartial_le_of_adj` |
| Lemma 5.6 | `abs_kappa_le_of_dist_eq_two`, `le_sum_abs_kappa_of_dist_eq_two`, `abs_derivWithin_kappaCurve_le_of_dist_eq_two` |
| Proposition 5.7, convergence and tail bounds | `ae_pair_limit_of_liminf_pos`, `eventually_integral_exitRate_le`, `exists_bracketTail_of_dist_eq_two`, `ae_pair_bracket_tails` |
| Propositions 5.5 and 5.7, measurability | `measurableSet_pair_ratios`, `measurableSet_separated`, `stronglyAdapted_phiDrift`, `adapted_jump_bounds` |
| Propositions 5.5 and 5.7, time change, variation and stopping times | `exists_timeChange_ae_pair_bracket`, `ae_phiDrift_paths`, `ae_pair_variation_and_jumps_nnreal`, `condExp_sq_jumpAt_stoppingTime_right` |
| Propositions 5.5 and 5.7, hypotheses of Proposition 4.1 | `ZeroDriftConditions.centred`, `exists_timeChange_pair_conditions` |
| Proposition 5.9 | `exists_neighbour_localTime_lower_bound` |
| Lemma 5.10(a) | `ae_bddAbove_jumps_of_totalLocalTime_ne_top`, `finite_crossings_iff` |
| Lemma 5.10(b) | `two_le_dist_of_notMem`, `exists_dist_eq_two_of_finite_range`, `exists_cluster_localTime_lower_bound` |
| Lemma 5.10(c) | `ae_tendsto_jumps_div_localTime`, `exists_cluster_crossing_bounds`, `exists_cluster_crossing_bounds_real` |
| Lemma 5.10(d) | `exists_cluster_rate_bounds` |
| Proposition 5.11 | `exists_localTime_ratio_of_finite_range`, `ae_cluster_comparison_and_linear_growth` |
| Theorem 1.2(b), restriction to finite balls | `skeleton_induce`, `totalLocalTime_induce`, `ae_star_or_ball_pair` |
| Proposition 4.1, zero drift and continuous predictable quadratic variation | `ZeroDriftConditions.measure_tendsto_zero`, `integral_stopped_moments`, `ZeroDriftConditions.exists_observation_error`, `ZeroDriftConditions.ae_not_mem` |
| Propositions 5.5 and 5.7 | `ae_liminf_min_weight_div_sum_eq_zero`, `measure_separated_pair_eq_zero` |
| Theorem 5.8 | `ae_unique_or_pair`, `ae_no_pair`, `ae_unique_on_finite_graph` |
| Theorem 1.2(b) | `clock_law_completion`, `ae_star_of_reinforcement`, `exists_unique_vertex_totalLocalTime_eq_top_ae` |

For Lemma 5.10(b)–(d), we take a deterministic upper bound on the number of vertices in a cluster. The number of vertices in the finite graph suffices. In part (c) we count arrivals strictly before the specified real time.

In Propositions 5.1 and 5.2 we work with the explicit Poisson solution. We have verified [its equality to the semigroup integral](../NonlinearVRJP/Poisson/PoissonIntegral.lean#L78) and proved Proposition 4.2 for all finite irreducible chains. In [Proposition 5.1(a)](../NonlinearVRJP/Poisson/Martingale.lean#L96) we prove the two martingale identities and identify the predictable quadratic variation in the completed right-continuous filtration of the position. We also prove the drift formula and the pathwise decomposition.

For Propositions 5.5 and 5.7 we verify the [hypotheses of Proposition 4.1](../NonlinearVRJP/Poisson/ZeroDrift.lean#L37) with $\Psi=0$ and [convergence on each pair event](../NonlinearVRJP/Poisson/PairConditions.lean#L84). The same deterministic time change works at both distances. We prove the estimates at distance two on the original process.

We prove [non-convergence](../NonlinearVRJP/Nonconvergence/Exclusion.lean#L30) using bounded stopping times and a second moment estimate. For a locally square-integrable martingale we [localise](../NonlinearVRJP/Nonconvergence/Localization.lean#L30) both the martingale and its compensated square. We [bound the jump at each stopping time](../NonlinearVRJP/Nonconvergence/StoppedJump.lean#L147) using condition (v) on $\Gamma$. We allow a random $\mathcal F_0$-measurable initial value. For the two applications in Section 5 we verify continuity of the predictable quadratic variation and exclude both pair events. We prove [uniqueness on finite graphs](../NonlinearVRJP/Localisation/Nonconvergence.lean#L118) and [localisation on graphs of bounded degree](../NonlinearVRJP/Localisation/Nonconvergence.lean#L126) on arbitrary probability spaces. In [Proposition 4.1](../paper/main.tex#L612) we leave open the cases of nonzero drift and discontinuous predictable quadratic variation. See [the note on adaptedness](SUGGESTED_CHANGES.md#adaptedness-in-proposition-41).

## Theorem 1.3 and Corollary 1.4

| Manuscript | Verified assertion | Lean proof |
| --- | --- | --- |
| [Lines 2196–2198](../paper/main.tex#L2196) | Unit current equation and uniqueness of the potential difference | [Resistance](../NonlinearVRJP/Analysis/Resistance.lean#L62) |
| [Lines 2238–2239](../paper/main.tex#L2238) | Second moment of the supremum of the error in the integral equation | [Indicator of a single vertex](../NonlinearVRJP/Analysis/QuantitativeAveraging.lean#L79) |
| [Lines 2240–2241](../paper/main.tex#L2240) | Second moment of the largest deviation from the ODE, uniformly over vertices and time | [Grönwall estimate](../NonlinearVRJP/Analysis/QuantitativeLLN.lean#L84) |
| [Lines 2251–2264](../paper/main.tex#L2251) | Exact decomposition and uniform martingale approximation for power reinforcement | [Identity](../NonlinearVRJP/Analysis/PowerOccupation.lean#L85) · [Bound](../NonlinearVRJP/Analysis/PowerApproximation.lean#L66) |
| [Lines 2266–2288](../paper/main.tex#L2266) | Predictable covariations, convergence to the resistance integral and vanishing jumps | [Normalised martingales](../NonlinearVRJP/Analysis/FluctuationBracket.lean#L117) |
| [Lines 2289–2292](../paper/main.tex#L2289) | Joint Gaussian limit at arbitrary finite collections of times and tightness of the transformed paths | [Characteristic functions](../NonlinearVRJP/Limit/Characteristic.lean#L225) · [Finite-dimensional laws](../NonlinearVRJP/Limit/LocalTime.lean#L46) · [Tightness and identification](../NonlinearVRJP/Limit/Transformed.lean#L69) |
| [Lines 2294–2306](../paper/main.tex#L2294) | Uniform recovery of the local time fluctuations in probability | [Taylor estimate](../NonlinearVRJP/Analysis/FluctuationPaths.lean#L60) · [Convergence](../NonlinearVRJP/Analysis/LocalTimeRecovery.lean#L32) |
| [Lines 166 and 2307](../paper/main.tex#L166) | Functional convergence of the rescaled local times on every compact interval | [Continuous mapping and Slutsky](../NonlinearVRJP/Limit/PathRecovery.lean#L57) · [Skorokhod topology](../NonlinearVRJP/Limit/Skorokhod.lean#L99) · [Combined proof](../NonlinearVRJP/Provider/Fluctuations.lean#L37) |
| [Lines 170–173](../paper/main.tex#L170) | Covariance and density of the pinned Gaussian free field for unit conductances | [Reduced Laplacian](../NonlinearVRJP/Limit/FieldGreen.lean#L46) · [Dirichlet energy](../NonlinearVRJP/Limit/FieldGreen.lean#L104) · [Density](../NonlinearVRJP/Limit/FieldDensity.lean#L41) |
| [Lines 2310–2321](../paper/main.tex#L2310) | Convergence at every fixed positive time with the pinned field defined by its density | [Existence](../NonlinearVRJP/Limit/EqualLocalTime.lean#L73) · [Uniqueness in law](../NonlinearVRJP/Limit/PinnedLaw.lean#L45) · [Limit](../NonlinearVRJP/Provider/GaussianField.lean#L34) |

We index the positive scales by $n+1$ and allow arbitrary dependence of the clock arrays across scales. We construct the martingales on the completion and [transfer convergence in law](../NonlinearVRJP/Limit/Completion.lean#L28) to the original probability space. No completeness assumption occurs in the combined proof. We construct a probability measure on continuous paths for each horizon $T>0$. We prove the Gaussian process property, zero means, simultaneous pinning and the covariance in [line 160](../paper/main.tex#L160). The convergence in the uniform topology holds for versions which agree with the formulas of the paper almost surely at all times simultaneously.

For Corollary 1.4 we construct the pinned vector, prove the density in [line 171](../paper/main.tex#L171) and verify the limit for every field with this density. We require neither a Gaussian law nor the covariance as a separate hypothesis. We proved the quantitative estimate in [Lemma 6.1](../paper/main.tex#L2205) and both second moment bounds in [lines 2239–2241](../paper/main.tex#L2239) for every real scale $n\ge1$. See [the proof outline](PLAN.md#fluctuations-on-a-finite-graph) and [the statements for review](SUGGESTED_CHANGES.md#statements-for-review).

## Proved (sorry-free, standard axioms only)

| Paper | Lean declaration | File |
| --- | --- | --- |
| Theorem 3.1 | Provider.prob_position_outwardBoundary_le_geometric | [Hitting probabilities](../NonlinearVRJP/Provider/GeometricRange.lean#L232) |
| Proposition 3.2 | exists_conditional_confinement_position | [Continuous time](../NonlinearVRJP/Localisation/ContinuousConfinement.lean#L84) |
| Proposition 3.3 | conditional_cut_localTime | [Cut-set occupation](../NonlinearVRJP/Localisation/CutLocalTime.lean#L74) |
| Proposition 4.2 | Poisson.poissonIntegral_apply, Poisson.poissonIntegral_diag, Poisson.poissonQ_eq_integral | [Semigroup integral](../NonlinearVRJP/Poisson/PoissonIntegral.lean#L47) |
| Lemma 6.1 | quantitative_averaging | [Second moment](../NonlinearVRJP/Analysis/QuantitativeAveraging.lean#L35) |
| Proposition 5.3 | Poisson.det_reduced, Poisson.cofactor_reduced | [Degree weights](../NonlinearVRJP/Poisson/ForestWeight.lean#L56) |
| Proposition A.1 | DirectedForest.det_delete, DirectedForest.cofactor_delete | [Directed spanning forests](../NonlinearVRJP/Appendix/MatrixTree.lean#L93) |
| Lemma B.1 | exp_fromBlocks_upper, exp_fromBlocks_zero_upper | [Block exponential](../NonlinearVRJP/Appendix/BlockExponential.lean#L89) |
| Lemma B.3 | summable_integral_weightedClockTerm, integral_exp_weightedClockTerm | [Summability and mean](../NonlinearVRJP/Appendix/WeightedSeries.lean#L130) · [Moment](../NonlinearVRJP/Appendix/WeightedSeriesMoment.lean#L29) |
| Lemma B.5 | integral_ratio_rpow_le_of_monotone, integral_ratio_rpow_le | [Stieltjes integral](../NonlinearVRJP/Appendix/Stieltjes.lean#L85) |
| Lemma B.7 | conditional_chernoff | [Both conditional bounds](../NonlinearVRJP/Appendix/Chernoff.lean#L267) |
| Lemma B.2, determinant | `NonlinearVRJP.det_add_vecMulVec` | `NonlinearVRJP/Appendix/ShermanMorrison.lean` |
| Lemma B.2, inverse | `NonlinearVRJP.inv_add_vecMulVec` | `NonlinearVRJP/Appendix/ShermanMorrison.lean` |
| Lemma B.4 | `NonlinearVRJP.isBoundedUnder_rpow_mul_of_recursion_of_bddAbove` | `NonlinearVRJP/Appendix/RecursiveDecay.lean` |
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
DRAFT_ANCHORS: 0
UNREGISTERED_SORRIES: 0
DRAFT_IMPORT_VIOLATIONS: 0
SEALED_THIS_TURN: 0
```
