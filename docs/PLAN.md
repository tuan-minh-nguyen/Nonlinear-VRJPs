# Proof plan: source dependency outline (planning evidence, 2026-12-12)

This is a working outline, not the reviewed dependency database of the
`build-proof-dependency-graph` workflow. That database is built only after the
root statements are approved and frozen. Edges point from prerequisite to consumer.
Status codes:

- `P` = proved in Lean (sorry-free, standard axioms);
- `S` = statement elaborated, proof open;
- `-` = not started;
- `X` = external input, not proved in the paper.

## Theorem 1.2(a): finite range (lines 136–139)

| Node | Lines | Needs | Status |
| --- | --- | --- | --- |
| Construction (Section 2) | 225–266 | | definitions frozen, basic lemmas and measurability `P` |
| Lemma B.6, exponential race | 2517–2539 | | `-` (formal-papers has the measure identity without `T`) |
| Prop 2.1, the construction is a VRJP: conditional independence (cond.ind) | 271–311 | B.6 | `-` |
| Prop 2.2, non-explosion | 316–372 | first clocks along directed trails | `P` under the assumptions of Theorem 1.2 |
| Lemma B.3, law of `S_∞` (Poisson marking, Campbell) | 2395–2429 | | `-` |
| Prop 3.2, stay in `ℬ_1(v)` with probability `≥ p(M)` given `𝒢_v` | 393–468 | independent edge clocks | `P` at jump times |
| Prop 3.3 analytic step (Dini-derivative Gronwall) | 516–531 | | `P` (`le_exp_neg_mul_of_liminf_slope`) |
| Prop 3.3, cut-set tail `e^{−w(ℓ_*)u}` | 479–533 | 2.1, analytic step | `-` |
| Theorem 3.1, `P(T_{3k} < ∞) ≤ γ^k` | 379–590 | 3.2, 3.3, outward step | iteration proved, probability bounds open |
| **Theorem 1.2(a)** | 136–139 | first visits and counting | `P` |

### Counting first visits

Let $d$ bound the degrees, let $c$ and $I$ be lower and upper bounds on the initial local times, and put $b=(d+1)^2$. We take $A=bd$ and $M=I+A/w(c)$. Write $H_N$ for the expected number of vertices visited by jump $N$.

* At first entry into the ball of radius one about $v$, we inspect the local times within distance two. This event depends only on clocks based outside the smaller ball. See `exists_measurable_first_star`.
* When all these local times are at most $M$, we impose conditions on the unused clocks of the smaller ball. With probability at least $p>0$, uniform in $v$, the walk remains in the ball. We can enter at a neighbour of $v$. See `exists_entryEvent_probability` and `confinement_of_entryEvent`. On any path, at most $b$ vertices can be centres of eventual confinement.
* If the bound fails, we have already visited some $y$ at distance at most two from $v$ with a first outgoing clock above $A$. Each $y$ can be counted at most $b$ times. Whether we reach $y$ by jump $N$ is independent of the clocks based at $y$. See `first_star_cover`, `exists_measurable_visit` and `prob_inter_badVertex_le`.

Summing in `finite_range_of_counting`, we obtain
$$H_N \le 1+b/p+bd e^{-A} H_N.$$
Since $bd e^{-A}<1$, the bound on $H_N$ is uniform in $N$. We conclude by the first Borel–Cantelli lemma. We assemble the proof in `Provider.finite_range_of_bounds` and apply it to the approved statement in `Frozen/Thm12a.lean`.

## Theorem 1.2(b): localisation (lines 140–148)

| Node | Lines | Needs | Status |
| --- | --- | --- | --- |
| Prop 4.1, Raimond–Tarrès non-convergence | 612–658 | | `X` (must be proved: continuous-time semimartingales) |
| Poisson equation via explicit `Q` (D8) | 664–814 | | `P` (`gen_poissonQ`; D8 ruling pending) |
| Prop A.1, weighted directed matrix-tree theorem | 2349–2357 | | `-` |
| Prop 5.1, martingale `M_ij`, angle bracket | 882–937 | Dynkin formula for `(X, L)` | `-` |
| Prop 5.2, decomposition of `R_i − R_j` | 942–959 | 5.1, Poisson | `-` |
| Prop 5.3 and Lemmas 5.4, 5.6, `κ` bounds | 982–1371 | A.1 | `-` |
| Props 5.5, 5.7, non-convergence for neighbours and for distance 2 | 1068–1598 | 4.1, 5.2, 5.4, 5.6 | `-` |
| Prop 5.9, `L(i)/L(𝒩_i)` bounded below | 1623–1732 | B.4 | `-`; B.4 `P` |
| Lemma 5.10, Prop 5.11, cluster comparison | 1739–2111 | B.5, B.7, 5.9 | 5.10(a) proved, cluster comparison open |
| Theorem 5.8, finite graph | 1605–2167 | 5.5, 5.7, 5.10, 5.11 | `-` |
| **Theorem 1.2(b)** | 140–148, 2172–2183 | pair exclusions, 1.2(a) | `S`, visit assertions proved on the uniqueness event |

## Theorem 1.3, law of large numbers (lines 153–164)

We prove the qualitative limit for the clock construction of Section 2 by the following argument. Every step in this table is checked in Lean. All paths are relative to `NonlinearVRJP/`.

| Step | Proof | Principal declarations |
| --- | --- | --- |
| ODE | Existence, positivity, conservation and uniqueness on the positive half-line | `ode_wellPosed` |
| Clock sums | We apply the strong law to one row and transfer the bound in probability to the other rows by equality in distribution. | `ae_tendsto_clock_average`, `tendsto_measure_clock_count_error` |
| Local time | We bound the increments and sum the local times at arbitrary real times. | `localTime_sub_mem_Icc`, `sum_localTime` |
| Integrated rates | We bound each rate by consecutive clock sums. We also bound its increments using the endpoint weights. | `rateAt_clock_bounds`, `rateAt_sub_bounds` |
| Averaging | We telescope the jump counts against a test function. Using a column of the Poisson equation on each short interval, we compare the local times with their averaged integral. | `sum_jumps_mul_sub`, `exists_rescaled_rate_of_clock_count_bound`, `Poisson.exists_interval_estimate`, `exists_delta_of_generator_bound` |
| Stability | Using Grönwall’s inequality, we bound the uniform error by a constant times the integral error. | `exists_bound_of_ode_residual`, `tendsto_measure_rescaled_localTime_of_residual` |
| Theorem 1.3, line 164 | We combine the estimates for the actual clock arrays. | `Provider.tendsto_rescaled_localTime`, `tendsto_rescaled_localTime` |

## Remaining results in Section 6

The qualitative argument does not establish the second moment estimate of Lemma 6.1 or the rate in line 2241. For the Gaussian fluctuation theorem we still need a formulation of convergence on path space and the probabilistic limit argument. For Corollary 1.4 we have the equal-initial-time ODE and the scalar covariance calculation in `Analysis/EqualInitial.lean`. The convergence to the centred field remains open.
