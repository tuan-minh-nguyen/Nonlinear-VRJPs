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
| Construction (Section 2) | 225–266 | | definitions proposed; API `P` |
| Lemma B.6, exponential race | 2517–2539 | | `-` (formal-papers has the measure identity without `T`) |
| Prop 2.1, the construction is a VRJP: conditional independence (cond.ind) | 271–311 | B.6 | `-` |
| Prop 2.2, non-explosion | 316–372 | 2.1 | `-` |
| Lemma B.3, law of `S_∞` (Poisson marking, Campbell) | 2395–2429 | | `-` |
| Prop 3.2, stay in `ℬ_1(v)` with probability `≥ p(M)` given `𝒢_v` | 393–468 | 2.1, B.3 | `-` |
| Prop 3.3 analytic step (Dini-derivative Gronwall) | 516–531 | | `P` (`le_exp_neg_mul_of_liminf_slope`) |
| Prop 3.3, cut-set tail `e^{−w(ℓ_*)u}` | 479–533 | 2.1, analytic step | `-` |
| Theorem 3.1, `P(T_{3k} < ∞) ≤ γ^k` | 379–590 | 3.2, 3.3, strong Markov property of `(X, L)` | `-` |
| **Theorem 1.2(a)** | 136–139 | 3.1 | `S` |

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
| Lemma 5.10, Prop 5.11, cluster comparison | 1739–2111 | B.5, B.7, 5.9 | `-` |
| Theorem 5.8, finite graph | 1605–2167 | 5.5, 5.7, 5.10, 5.11 | `-` |
| **Theorem 1.2(b)** | 140–148, 2172–2183 | 5.8, 3.1 | `S` |

## Theorem 1.3, law of large numbers (lines 153–164)

| Node | Lines | Needs | Status |
| --- | --- | --- | --- |
| ODE well-posedness | 2232–2236 | | `P` — sealed anchor `ode_wellPosed` |
| Lemma 6.1, averaging estimate | 2205–2229 | Poisson equation, Dynkin martingale, Doob | `-` |
| **Theorem 1.3 (LLN)** | 2238–2242 | 6.1, Gronwall | `S` |

## Suggested packets for later sessions

Packets are listed in dependency order, and each is a bounded, self-contained task:

1. Lemma B.6 in joint-law form. Use formal-papers `expRace_restrict_prod_map_residual` with TauCeti `map_sub_cond_expMeasure`.
2. ~~ODE well-posedness~~ (done, sealed 2026-12-12).
3. ~~Poisson equation `HQ = I − Π`~~ (done; `QH` is never used downstream).
4. Lemma B.7 (Chernoff), from the supermartingale `exp(θΣξ − (e^θ − 1)Σp)` and optional sampling.
5. Prop A.1 (weighted directed matrix-tree theorem). Lattice-Probability `CodedMatrixTree` is a possible starting point.
6. Prop 2.1 in jump-chain form: one-step conditional law of `(τ_{n+1} − τ_n, X_{τ_{n+1}})`.
