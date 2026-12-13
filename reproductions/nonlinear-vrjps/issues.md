# Audit issues

Statuses separate manuscript problems from formalisation coverage/metadata problems. “Minor” means routine to repair or an editorial defect; “major” means substantial new proof work remains. No fatal error in the main results was confirmed.

## Manuscript issues

| id | result/location | kind | severity | status and evidence | Lean repair/status |
| --- | --- | --- | --- | --- | --- |
| I1 | Proposition 4.1, 621–667 | unstated assumption | minor as written (routine repair); literal statement is false | **Confirmed.** The Rademacher-tail construction gives sure convergence to zero while all printed estimates hold, but no adaptedness of Z. Primary RT source v1 has the same omission (FINDINGS F5). | `ZeroDriftConditions.measure_tendsto_zero` requires an $\mathcal F_0$-measurable target, but Lean proves only zero drift/continuous bracket. Time-zero convention also needs stating. |
| I2 | Proposition 2.1, 280–320 and definition at 104 | scope ambiguity/presentation | minor-to-major verification qualification | **Confirmed qualification.** General proof is only up to explosion. Current source also requires completed right-continuous natural filtration, while supplied Lean conditional rates use raw generated live history. | Pre-explosion `Option V` implementation and raw-history conditional theorems are closed. A separate non-explosive all-times version exists; literal completed/right-continuous lifting is not present. |
| I3 | Lemma 5.10(b), 1779–1781 | proof omission | minor | **Confirmed.** Iterating the neighbour bound needs a base at most one and comparison with total cluster mass needs a cardinality denominator. | Lean explicitly uses `min ε 1` and divides by the cardinality bound. Same path proof, repaired. |
| I4 | Lemma 5.10(c), 1794–1796 | proof omission | minor | **Confirmed.** Part (b) does not directly yield $L(u,t)-\ell_u\ge(\gamma_0/2)L(U,t)$. Absorb $\ell_u$ after enlarging the time threshold (e.g. use $\gamma_0/4$). Statement survives. | Alternative exact crossing-limit proof avoids the step. |
| I5 | Proposition 5.1(a), 905–930 | omitted localized/true-martingale step | minor | **Confirmed.** Dynkin supplies a local martingale; compact-time boundedness/UI, càdlàg verification and completed filtration passage are not written. | Lean proves compact-box bounds, true martingales and L² at every fixed time using holding intervals. |
| I6 | Proposition 5.1(b), 938–946 | omitted final step | minor/editorial | **Confirmed.** Time integration and restoration of the zero $h=k$ term are not stated. | Lean proves the zero derivative and integrates the identity. |
| I7 | Claim 1, 1656–1697 | expository conditional-coupling gap | minor/suspected presentation issue, not false statement | Conditional stochastic domination, stopped measurability and conditional independence are asserted tersely. Scaling and Chernoff computations check out; no counterexample found. FINDINGS F6 remains an open source-proof concern, not a confirmed counterexample. | Exported claim uses the later null exceptional event, not this stochastic proof. The stochastic excursion argument is not formalised. |
| I8 | Claim 2, 1702–1704 | omitted quantifier | minor/editorial | **Confirmed.** Proof/use requires an almost-sure qualifier absent from the displayed wording. | Lean states it explicitly; conditional Claim-1-to-Claim-2 route is also proved. |
| I9 | Rescaled local time, 2209 | typo affecting formula | minor | **Confirmed.** Line recalls $L^{(n)}(v,t)/n$ instead of $L^{(n)}(v,nt)/n$ defined at 159. Literal formula gives the wrong total mass. | All Lean statements use `n*t`. |
| I10 | Lemma B.1, 2388–2396 | proof omission | minor/editorial | **Confirmed.** Paper stops after the IVP, without variation-of-parameters/uniqueness or the special-case integration. | Lean supplies a general Duhamel product-derivative identity and FTC evaluation. |
| I11 | Forest notation, 983 | index typo | minor/editorial | **Confirmed.** Second sequence ends $u_1u_2\cdots v_q$; intended final index is $u_q$. | Formal reachability/forest definitions use the intended meaning. |

## Formalisation coverage and governance issues

| id | result | severity | status and evidence |
| --- | --- | --- | --- |
| F1 | Theorem 1.3 Gaussian fluctuations | major for literal global statement/minor governance | Provider is compiled and theorem-shaped but unapproved/unfrozen. It constructs $Q_T$ separately for every finite horizon, not one global process or coherent family on $\mathbb R_+$. |
| F2 | Corollary 1.4 | minor governance | Unit-conductance provider is compiled and source-faithful but unapproved/unfrozen. General-conductance preliminary paragraph is not separately exported. |
| F3 | Proposition 4.1 | major for full proposition | Only zero drift, continuous bracket and $\mathcal F_0$-measurable target are formalised. Nonzero drift and discontinuous predictable brackets are absent. Both Section 5 applications fit the proved case. |
| F4 | Proposition 5.5 | major for full paper generality | Lean additionally requires and actually uses polynomial upper scaling `hscale`; subsection 970–972 assumes only lower regularity. |
| F5 | Proposition 5.7 | major for full paper generality | Same additional scaling restriction; later cluster comparison supplies linear growth. No declaration under only the paper's standing hypotheses was found. |
| F6 | Theorem 5.8 | minor boundary omission | Nontrivial finite connected graphs are covered; the trivial one-vertex case is omitted by the construction. |
| F7 | ODE statement metadata | minor integrity | `statement_sha256` is `47f1f8ed…` in manifest but current declaration hashes to `7e447c21…` under the convention reproducing the other three hashes. File hash and mathematical statement match. |
| F8 | Provenance and review artefacts | minor | Many paper line anchors are stale (95 changed link targets in the manifest/source audit). `GaussianStatements.lean` and its recorded digest are absent. Current source hash matches despite stale ranges. |
| F9 | Model scope | qualification, not hidden error | Results concern the strong exponential-clock construction, not every process given only by the infinitesimal definition. Approved D1/D2/D3/D4/D5/D6/D7 conventions apply; DEVIATIONS does not exhaust all alternative routes/restrictions. |
| F10 | Proof-route fidelity | classification requirement | Many results use alternative valid proofs rather than the manuscript route. “Formalised” must not be read as proof-route equivalence. Conditional/descendant proofs of Claims 1–2 and bypassed Section 6 presentations are explicitly identified in the report. |

## External-citation verification limits

- **Raimond–Tarrès Theorem 2.1.1:** primary v1 source retrieved and compared. Transcription is substantively correct; adaptedness omission confirmed.
- **Tutte A.1:** directed matrix-tree result corroborated, but exact text of §§VI.5–VI.6 was access-controlled and remains only partially verified. Lean and 2,913 exact small-graph identities independently verify the formulas.
- **Hager B.2:** author-hosted primary article checked; sign convention and determinant mechanism apply.
- **Last–Penrose B.3:** primary author manuscript checked for marking, Campbell, Laplace and positive-exponential formulas, including signed $y$ handling.
- **Lyons–Peres effective resistance and Sheffield GFF:** primary sources checked for the used interpretations. Lean independently proves the required identities.
- **Rebolledo Proposition II.1:** exact original hypotheses/numbering were not accessible and remain only partially verified. A standard martingale FCLT with covariation convergence and negligible jumps supports the schema; Lean proves a direct characteristic-function alternative.
- **Davis 1990:** original full text was not retrieved; multiple independent sources confirm the Rubin exponential-clock attribution and location in Davis's appendix.
