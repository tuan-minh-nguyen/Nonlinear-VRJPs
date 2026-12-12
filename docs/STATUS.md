# Status (2026-12-12)

Counted by declarations. "Proved" means the declaration compiles at the pinned
toolchain, contains no `sorry`, and `#print axioms` reports only `propext`,
`Classical.choice` and `Quot.sound`. An independent audit (second key) is still
outstanding for everything below, including the sealed `ode_wellPosed`.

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

The construction definitions are frozen (approved 2026-12-12); the lemmas above are proved about them.

Check run: `lake build NonlinearVRJP` (success). Axioms were printed from an
untracked probe `scratch/AxiomProbe.lean`.

## Frozen anchors (approved 2026-12-12, proofs open)

| Anchor | Export | File | State |
| --- | --- | --- | --- |
| VRJP construction (definitions) | `NonlinearVRJP.skeleton` etc. | `NonlinearVRJP/Construction/Defs.lean` | FROZEN |
| Theorem 1.2(a) | `NonlinearVRJP.finite_range_ae` | `NonlinearVRJP/Frozen/Thm12a.lean` | DRAFT_SORRY |
| Theorem 1.2(b) | `NonlinearVRJP.exists_unique_vertex_totalLocalTime_eq_top_ae` | `NonlinearVRJP/Frozen/Thm12b.lean` | DRAFT_SORRY |
| ODE well-posedness | `NonlinearVRJP.ode_wellPosed` | `NonlinearVRJP/Frozen/OdeWellPosed.lean` | **PROVED** (sealed 2026-12-12; provider `NonlinearVRJP.Provider.ode_wellPosed`) |
| Theorem 1.3 (LLN) | `NonlinearVRJP.tendsto_rescaled_localTime` | `NonlinearVRJP/Frozen/Thm13LLN.lean` | DRAFT_SORRY |

Each anchor is registered in `frozen/manifest.json` with file and declaration hashes.
`python3 scripts/check_frozen.py` verifies the hashes, the registered `sorry` bodies and the
quarantine (no non-frozen module imports an anchor).



## Not started

- Statements of Theorem 1.3 (Gaussian fluctuations) and Corollary 1.4: these wait on path-space rulings.
- The proofs of the main theorems.

Proof dependencies still missing in any Lean library:
- the Raimond–Tarrès non-convergence theorem (Prop 4.1);
- Dynkin/carré-du-champ martingales for `(X, L)` (Prop 5.1);
- the weighted directed matrix-tree theorem (Prop A.1);
- a continuous-time martingale functional CLT (Thm 1.3).

## Campaign fields

```text
DRAFT_ANCHORS: 3 (NonlinearVRJP/Frozen/{Thm12a,Thm12b,Thm13LLN}.lean)
UNREGISTERED_SORRIES: 0
DRAFT_IMPORT_VIOLATIONS: 0
SEALED_THIS_TURN: 0 (ode_wellPosed was sealed in the previous turn)
```
