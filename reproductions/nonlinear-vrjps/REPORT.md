# Strongly vertex-reinforced jump process on graphs with bounded degree — statement and proof audit

**Source version:** LaTeX supplied by Tuan-Minh Nguyen on 2026-12-13; supplied SHA-256 `0f65027e7bbef146ce2f9462a5a96bf5fcd2982e1e8e1ba9dad618018f7871ac`. Manuscript commit `aa59dfc`. Repository `paper/main.tex` differs only by trailing-whitespace removal.

**Status:** 35 results inventoried; 35 have explicit Lean declarations or scoped variants; 28 are proved with full paper-general statement fidelity; Propositions 5.5/5.7 are proved only with an extra hypothesis; Proposition 4.1 is refuted as written without adaptedness; Proposition 2.1 is a repaired pre-explosion/raw-filtration variant; Theorem 5.8 omits the singleton graph; the Gaussian fluctuation and Corollary 1.4 providers are compiled but unapproved, with no global-horizon coherence theorem for 1.3. Proof routes are reported separately. No fatal error was found in the main results. All 320 project modules build. Every one of 1,146 reachable declarations checked uses only `propext`, `Classical.choice`, and `Quot.sound`; no custom axiom or sorryAx occurs.

## 1. Paper and scope

The audit covers all 32 numbered theorem/proposition/lemma/corollary/claim environments, with Lemma 5.10(a)–(d) counted separately, plus the proof-critical unnumbered assertions considered by the section teams. Main-result status was established in the earlier focused audit and then rechecked here. `claims.md` gives stable result ids. `issues.md` records paper, coverage and metadata issues separately.

“MATCH” means the formal statement covers the manuscript statement under the approved construction conventions. “ALTERNATIVE_PROOF” does not imply a defect: it means the proof is not the paper's argument. A scoped variant or extra hypothesis is never silently counted as exact fidelity. Approved conventions D1–D7 include the strong exponential-clock model, tie handling, nontrivial finite graphs for scaling results, jump-chain local times and the chosen limit-infimum/ODE encodings. The arbitrary infinitesimal-process wrapper is not separately proved.

## 2. Main results and proof strategy

- **Theorem 1.2:** geometric trapping gives finite range; finite-graph pair exclusion gives localisation. Its two components are frozen and proved.
- **Theorem 1.3:** ODE and LLN are frozen and proved. Gaussian fluctuations are proved on continuous paths for each horizon and embedded in a genuine Skorokhod J1 space, but are unapproved and only horizon-local.
- **Corollary 1.4:** the equal-initial covariance integral and unit-conductance pinned-field limit are compiled, but unapproved as a frozen main statement.

The paper's strategy uses cut sets, Poisson potentials, matrix-tree formulas, stopped semimartingale non-convergence, cluster comparisons, martingale averaging and a martingale functional CLT. Lean sometimes uses these arguments and sometimes substitutes direct clocks, potentials, balanced cuts, direct characteristic functions or Arzelà–Ascoli tightness.

## 3. Issues

The complete issue register is in [issues.md](issues.md). Principal findings:

- **Literal manuscript error:** Proposition 4.1 omits adaptedness; a Rademacher-tail counterexample satisfies all printed hypotheses but has sure convergence to zero. This is routine to repair but must be stated.
- **Formalisation restrictions:** Propositions 5.5 and 5.7 add and actually use polynomial upper scaling absent from their subsection's standing hypotheses.
- **Repairable manuscript omissions:** Lemma 5.10(b)'s min/cardinality step, 5.10(c)'s absorption of $\ell_u$, Proposition 5.1(a)'s true-martingale localization, 5.1(b)'s integration/zero diagonal term, and B.1's Duhamel inference.
- **Manuscript typo:** line 2209 omits $nt$; Lean uses the definition at line 159.
- **Finalisation/provenance:** both Gaussian providers remain unapproved; no globally coherent Gaussian process is proved for Theorem 1.3. ODE statement metadata disagrees with its reproducible hash. Many manuscript line anchors are stale, and `GaussianStatements.lean` is missing.

## 4. Reproduction and independent computations

| item | method/evidence | expected | observed | verdict |
| --- | --- | --- | --- | --- |
| Full Lean library | `lake build NonlinearVRJP` and four frozen targets, Lean 4.36.0 | successful build | 7,456 jobs, exit 0 | agree |
| Frozen-source checks | clean `git archive` export then `python3 scripts/check_frozen.py` | no draft/sorry/import violation | 320 Lean files; all counts zero; exit 0 | agree |
| Transitive axioms | environment-wide `collectAxioms` on `NonlinearVRJP` declarations | only standard logical axioms or explicit exceptions | 1,146 declarations, only `propext`, `Classical.choice`, `Quot.sound`; exit 0 | agree |
| Main-result specialist checks | targeted modules and `#print axioms` | every named main export present and standard | all main exports pass | agree |
| Fresh-source independent check | copied 21 result source files, appended only audit commands and elaborated | 32 named declarations standard | all 21 files exit 0; all 32 records present | agree |
| Directed matrix-tree small cases | exact SymPy enumeration over loopless digraphs at $n=1,2,3$ | determinant/cofactor identities | 2,913 identities and singleton case pass | agree |

No trust bypass is used: no project `sorry`, `admit`, custom `axiom`, `native_decide`, or external-assumption module was added.

## 5. Lean status

All entries below compiled in the central run and their relevant targeted axiom records contain only the three standard axioms, but closure applies to the stated Lean variant, not automatically to unsupported paper-generalizations.

| id | paper result | Lean declaration(s) | statement fidelity | proof-route fidelity |
| --- | --- | --- | --- | --- |
| R1 | Thm 1.2 | `finite_range_ae`; `exists_unique_vertex_totalLocalTime_eq_top_ae` | MATCH under approved D1/D4; frozen proofs | ALTERNATIVE finite-range/localisation assembly |
| R2 | Thm 1.3 | `ode_wellPosed`; `tendsto_rescaled_localTime`; `Provider.exists_continuous_fluctuation_limit` | ODE/LLN frozen MATCH; Gaussian fixed-$T$ match but unapproved and no global $\mathbb R_+$ process/coherence | ALTERNATIVE ODE, averaging, CLT and tightness; F1 pending |
| R3 | Cor. 1.4 | `Provider.pinned_density_and_localTime_limit` | Unit-conductance MATCH but unapproved; general conductance paragraph not separately exported | Corollary deduction FOLLOWS_PAPER; prerequisites ALTERNATIVE; F2 pending |
| R4 | Prop. 2.1 | `ae_position_before_explosion`; `exists_live_conditional_one_jump_rate`; `exists_live_conditional_two_jump_rate` | REPAIRED pre-explosion scope; raw path history, not literal completed/right-continuous filtration | Same exponential-race route with repairs; stronger all-times specialization |
| R5 | Prop. 2.2 | `ae_tendsto_skeleton_time_of_boundary_sum_Ioi` | MATCH including $(0,\infty)$ domain and unbounded initial times | ALTERNATIVE compensated record jumps |
| R6 | Thm 3.1 | `Provider.prob_hitEvent_le_geometric_of_bounds`; `prob_position_outwardBoundary_le_geometric` | MATCH | ALTERNATIVE geometric visit counting/root trap; paper-route auxiliaries also present |
| R7 | Prop. 3.2 | `exists_conditional_confinement`; `exists_conditional_confinement_position` | MATCH with explicit dependencies and stronger uniformity | ALTERNATIVE explicit clock traps |
| R8 | Prop. 3.3 | `conditional_cut_localTime` | MATCH/generalised cut configuration | ALTERNATIVE first-entry compensation and discrete recurrence |
| E1 | Prop. 4.1 | `ZeroDriftConditions.measure_tendsto_zero`; `ae_not_mem` | Literal statement FALSE without adaptedness (I1); only zero drift/continuous bracket/$\mathcal F_0$ target repaired and formalised | ALTERNATIVE discrete observation/second-moment argument; full proposition partial |
| R9 | Prop. 4.2 | `Poisson.poissonIntegral_apply`; `poissonIntegral_diag` | MATCH, including valid singleton generality | ALTERNATIVE Doeblin contraction/reduced-system argument; diagonal specializes |
| R10 | Prop. 5.1 | `martingale_compensatedPhi_bracket`; `phiDrift_eq_integral` | MATCH with stronger L²/true-martingale conclusions; zero diagonal/right derivative correct | (a) ALTERNATIVE holding-interval compensation; (b) FOLLOWS_PAPER; omissions I5/I6 repaired |
| R11 | Prop. 5.2 | `reciprocalTime_sub_eq`; `ae_reciprocalTime_sub_eq` | MATCH and strengthens to $i=j$; non-explosion discharged a.s. | FOLLOWS_PAPER occupation/change-of-variable route |
| R12 | Prop. 5.3 | `Poisson.det_reduced`; `cofactor_reduced` | MATCH including signs, root products and adjugate transpose | FOLLOWS_PAPER/matrix-tree; internal proof replaces external citation |
| R13 | Lemma 5.4 | `abs_kappa_le_of_adj`; `le_abs_kappa`; `abs_derivWithin_kappaCurve_le_of_adj` | STRENGTHENED constants 1 and 2 imply paper constants | ALTERNATIVE potentials/maximum principle/finite differences |
| R14 | Prop. 5.5 | `ae_liminf_min_weight_div_sum_eq_zero` | PARTIAL: conclusion matches but upper-scaling `hscale` is extra and actually used (F4) | ALTERNATIVE time change/cluster growth; exact paper-general statement not proved |
| R15 | Lemma 5.6 | `abs_kappa_le_of_dist_eq_two`; `le_sum_abs_kappa_of_dist_eq_two`; `abs_derivWithin_kappaCurve_le_of_dist_eq_two` | MATCH/generalised with $K=2/b,4/b$ | ALTERNATIVE Dirichlet potentials and maximum principle |
| R16 | Prop. 5.7 | `measure_separated_pair_eq_zero` | PARTIAL: same extra upper-scaling hypothesis (F5) | ALTERNATIVE un-stopped conditions and later cluster comparison |
| R17 | Thm 5.8 | `ae_unique_on_finite_graph` | MATCH for nontrivial finite connected graphs; singleton omitted (F6) | ALTERNATIVE pairwise comparison replacing largest-cluster reduction |
| R18 | Prop. 5.9 | `exists_neighbour_localTime_lower_bound` | STRENGTHENED uniform constant, jump and real time | ALTERNATIVE clock SLLN/arrival-departure balance/first doubling |
| R19 | Claim 1 | `ratio_claim_one` | Statement faithful, even without smallness restriction; stochastic paper proof not formalised (I7) | ALTERNATIVE null exceptional event using Theorem 5.8; not an independent paper-route proof |
| R20 | Claim 2 | `ratio_claim_two`; `RatioClaims.ratio_claim_two_of_one_exceptional` | Faithful with almost-sure qualifier made explicit (I8) | ALTERNATIVE null exceptional event; conditional Claim-1 recursion FOLLOWS_PAPER |
| R21 | Lemma 5.10(a) | `ae_bddAbove_jumps_of_totalLocalTime_ne_top` | MATCH simultaneously for all directed edges | ALTERNATIVE direct exponential-clock bookkeeping |
| R22 | Lemma 5.10(b) | `two_le_dist_of_notMem`; `exists_dist_eq_two_of_finite_range`; `exists_cluster_localTime_lower_bound` | MATCH by components; stronger uniform eventual bound | Distance FOLLOWS_PAPER; ratio same path iteration with min/cardinality repair (I3) |
| R23 | Lemma 5.10(c) | `exists_cluster_crossing_bounds`; `exists_cluster_crossing_bounds_real` | MATCH including exact strict-before-time count | ALTERNATIVE exact crossing limits/interpolation; avoids initial-local-time omission (I4) |
| R24 | Lemma 5.10(d) | `exists_cluster_rate_bounds` | MATCH and no finite-local-time hypothesis on outside vertex | FOLLOWS_PAPER with domain/threshold details |
| R25 | Prop. 5.11 | `ae_cluster_comparison_and_linear_growth`; `exists_localTime_ratio_of_finite_range` | STRICTLY STRONGER arbitrary time-varying subsets plus linear growth | ALTERNATIVE balanced cuts/partition induction, not six-step Chernoff/Borel–Cantelli route |
| R26 | Lemma 6.1 | `quantitative_averaging` | MATCH on nontrivial finite graphs, stronger real-index/uniformity | ALTERNATIVE quantitative residual/Occupation bounds; specific $h=Qf$ Dynkin route omitted |
| E2 | Prop. A.1 | `DirectedForest.det_delete`; `cofactor_delete` | MATCH/generalised arbitrary real weights, signs and empty forests | ALTERNATIVE row expansion/rooted parent maps; Tutte pinpoint only partially verified |
| R27 | Lemma B.1 | `exp_fromBlocks_upper`; `exp_fromBlocks_zero_upper` | MATCH/generalised to all real $t$ | REPAIRED Duhamel/FTC completion of omitted inference and special case (I10) |
| E3 | Lemma B.2 | `det_add_vecMulVec`; `inv_add_vecMulVec` | MATCH/generalised finite index types and degenerate cases | ALTERNATIVE determinant lemma and right-inverse verification; Hager primary source checked |
| R28 | Lemma B.3 | `summable_integral_weightedClockTerm`; `integral_exp_weightedClockTerm` | MATCH with explicit mutual independence and signed $y$ | ALTERNATIVE direct arrival integration and renewal/MGF identity; Last–Penrose sources checked |
| R29 | Lemma B.4 | `isBoundedUnder_rpow_mul_of_recursion_of_bddAbove`; `isBoundedUnder_rpow_mul_of_recursion` | MATCH via bounded partial sums; Summable wrapper is stronger | FOLLOWS_PAPER; signed remainders and factor positivity checked |
| R30 | Lemma B.5 | `integral_ratio_rpow_le_of_monotone`; `integral_ratio_rpow_le` | MATCH/generalised, preserving manuscript constant and giving sharper intermediate | ALTERNATIVE superlevel/layer-cake proof |
| R31 | Lemma B.6 | `measure_min_residual`; `ae_strict_min_expMeasure`; `measure_min_index` | MATCH in stronger arbitrary-Borel joint-law form; ties handled a.s. | FOLLOWS_PAPER density/memorylessness argument |
| R32 | Lemma B.7 | `conditional_chernoff` | MATCH/generalised: explicit universal constant and no deterministic time bound | ALTERNATIVE deterministic-horizon induction/monotone limit replacing optional sampling; exponent calculation retained |

### Unnumbered Section 6 proof components

| id | Lean declaration(s) | statement fidelity | proof-route fidelity |
| --- | --- | --- | --- |
| U1 | compensated-potential and power-occupation instances | Rescaled generator formula correct; no generic test-function wrapper formalised | ALTERNATIVE_INSTANCE |
| U2 | `quantitative_ode_residual` | MATCH, with I9's `nt` definition corrected | FOLLOWS_PAPER via Lemma 6.1 and occupation formula |
| U3 | `quantitative_localTime_lln` | MATCH in rate/order; paper's displayed constant is not separately retained | ALTERNATIVE residual input, same Grönwall conclusion |
| U4 | `fluctuationDifference`; `exists_power_approximation` | Transform, Dynkin/Poisson identities and approximation MATCH | FOLLOWS_PAPER |
| U5 | `exists_fluctuation_bracket` | Predictable mixed covariation and jump bounds MATCH | FOLLOWS_PAPER with explicit polarisation |
| U6 | `average_mixedBracket`; `average_bracket_eq_effectiveResistance` | Needed averaged bracket/resistance identity MATCH; standalone Dirichlet energy identity omitted | ALTERNATIVE generator-product derivation |
| U7 | `tendsto_measure_integral_mixedBracket` | Uniform-in-probability covariation limit MATCH | ALTERNATIVE qualitative occupation averaging |
| U8 | `exists_gaussian_limit_localTime_samples`; `Provider.exists_continuous_fluctuation_limit`; `Limit.PathRecovery` | Finite-dimensional and path-limit conclusions MATCH under D1/D3; global coherence and approval limits remain F1 | ALTERNATIVE direct characteristic functions, fourth moments and Arzelà–Ascoli; recovery follows Taylor/mass algebra |
| U9 | `Analysis.FluctuationRecovery`; `Analysis.LocalTimeRecovery`; `Limit.PathRecovery` | Taylor recovery and weighted-mean centring MATCH | Formula FOLLOWS_PAPER; scaled-error convergence ALTERNATIVE |
| U10 | `pinned_density_of_covariance`; `Limit.FieldGreen`; `Limit.PinnedLaw` | Pinned density and resistance covariance MATCH | ALTERNATIVE direct linear/Gaussian proofs replacing citation-only assertions |
| U11 | `ode_eq_of_eq_const`; `integral_eq_variance_factor`; `Analysis.EqualField` | Affine ODE, resistance scaling and $\sigma^2(t)$ integral MATCH | FOLLOWS_PAPER for corollary-specific deduction |

## 6. External assumptions and citation checks

Lean does not import custom external axioms. Standard probabilistic/combinatorial citations were used to assess the manuscript proof and proof-route fidelity only. `E` ids restate results whose proofs the paper cites rather than supplies; Lean nevertheless proves them without custom axioms.

| id/reference | source check | status/use |
| --- | --- | --- |
| Raimond–Tarrès, arXiv:2311.02978v1, Thm 2.1.1 | Primary source read directly; exact scalar/multiplicative specialization checked. Adaptedness omission is also present in the cited formulation. | Confirms E1 transcription and I1; Lean proves an independent specialization rather than invoking it. |
| Tutte, *Graph Theory* (1984), §§VI.5–VI.6 | Directed matrix-tree setting corroborated; exact section text access-controlled, so the two-forest cofactor pinpoint is only partially verified. | E2 remains partially source-checked at citation pinpoint, independently proved in Lean and by exact small-case enumeration. |
| Hager, *Updating the Inverse of a Matrix* (1989) | Author-hosted primary PDF, pp. 221–222, checked. Sign reversal gives the stated plus-update/minus-correction; Schur determinant relations give the determinant lemma. | E3 citation appropriate for both formulas. |
| Last–Penrose, *Lectures on the Poisson Process*, Prop. 2.7, Thm 3.9, Exercise 3.4, Thm 5.6 | Author manuscript read directly. Campbell/marking/Laplace identities and sign split for $y<0$ versus $y\ge0$ checked. | Supports R28; Lean uses an alternative renewal proof. |
| Lyons–Peres, Chapter 2 | Official book source checked for effective resistance, unit current and voltage. | Supports resistance convention in Section 6; Lean proves required uniqueness and identities. |
| Sheffield 2007, §4.1 | Primary arXiv source checked for harmonic-crystal density and Green-function covariance. | Supports the field density; Lean proves both covariance-to-density and density-to-law implications. |
| Bakry–Gentil–Ledoux, §1.4 | Dynkin and carré-du-champ conventions checked. The normalized bracket is $2\Gamma(\phi,\phi)$; local-versus-true martingale distinction matters. | Supports R10's source proof and I5. Lean provides direct compact-time closure. |
| Rebolledo 1980, Proposition II.1 | Original proposition text could not be accessed without authorization; standard martingale FCLT schema was checked only through corroborating open sources. | Exact proposition remains partially source-checked. Lean proves the finite-dimensional limit directly by characteristic functions. |
| Davis 1990 | Original article not retrieved; independent primary later sources confirm Rubin's exponential-clock construction and its attribution to Davis's appendix. | Bibliography/attribution supported, original page-level check not claimed. |

The paper contains **41 citation keys**. The sources above are the proof-relevant/motivational set audited by the section teams. The remaining **31 background/literature-review references** resolve bibliographically but were not individually source-verified; they are not Lean proof premises and have no axiom-closure consequence. Volkov's private-communication attribution was not independently verified and is provenance only.

## 7. Commands and versions

- Lean: **4.36.0** (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), reproduced project-locally under `.scratch/toolchains/`.
- Mathlib revision: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (v4.36.0).
- `lake build NonlinearVRJP NonlinearVRJP.Frozen.Thm12a NonlinearVRJP.Frozen.Thm12bV2 NonlinearVRJP.Frozen.OdeWellPosed NonlinearVRJP.Frozen.Thm13LLN` — **exit 0** (7,456 jobs).
- Clean-export `python3 scripts/check_frozen.py .scratch/clean-check` — **exit 0** (320 files, zero registered violations).
- `lake env lean .scratch/main-audit/AllAxioms.lean` — **exit 0**, 1,146 declarations standard axioms only; output `.scratch/main-audit/all-axioms.txt`.
- `python3 .ultramath/smxmfruj7/m2/check_current_sources.py` — **exit 0**, 21 files and 32 declarations.
- `python3 .ultramath/smxmfruj7/m1/.scratch/check_matrix_tree.py` — **exit 0**, 2,913 identities and singleton boundary.
- Independent section/module reports and their exact targeted audit files are preserved in the `.ultramath` run directories. The main focused report is `.ultramath/smxme29a0/m5/repository_audit.md`; the final exhaustive coverage crosswalk is `.ultramath/smxmgnhb7/m1/final_inventory.md`.

An invocation of `python3 scripts/check_frozen.py` directly in the working root also scanned the downloaded toolchain under `.scratch`, producing irrelevant errors. It is not counted as a project failure; the valid clean-export result above is what is reported.

## 8. Not done and review limits

- No literal arbitrary-infinitesimal-VRJP wrapper and no general nonzero-drift/discontinuous-bracket version of Proposition 4.1 is proved.
- Propositions 5.5/5.7 lack a declaration under the paper's standing hypotheses alone.
- Theorem 5.8 lacks the trivial singleton case; Proposition 2.1 lacks the literal raw-history-to-completed-right-continuous lifting.
- The main Gaussian theorem lacks a global $\mathbb R_+$ process/coherence construction and both Gaussian statements await approval. The general-conductance GFF paragraph is not separately exported.
- Claim 1's original stochastic excursion proof, the specific $h=Qf$ averaging presentation, and the standalone Dirichlet-form energy identity were bypassed by proved alternatives rather than formalised verbatim.
- Rebolledo Proposition II.1 and Tutte §§VI.5–VI.6 remain only partially source-checked; Davis 1990 was checked through later independent sources rather than the original full article.
- The report does not assert that all Lean proofs follow the paper. Alternative proofs and repaired presentations are labelled explicitly in the status table.

**Reviewers:** theorem-specific audits and independent repository/inventory checks were performed by separate Kimi agents. The coordinator verified reported declarations against the current manuscript, ran the complete build and global axiom scan, reran targeted/fresh-source checks and the exact matrix-tree computation, and directly checked the Proposition 4.1 adaptedness counterexample and Proposition 5.5/5.7 scaling restrictions. No self-review is represented as independent verification.
