# Source transcription (planning evidence)

Source: `paper/main.tex` at its pinned hash (see `paper/README.md`). Line
numbers refer to that file. This note is planning evidence only. A result here
has no formal status until its exact Lean declaration has been approved by the
author and frozen.

## Model (lines 94–123)

- Graph `𝒢 = (V, E)`: connected, undirected, infinite, no loops, bounded degree
  `d = sup deg(v) < ∞` (95–97). Theorem 1.3 instead uses a finite connected graph (153).
- Initial local times `ℓ = (ℓ_v)`, all positive; `ℓ_* = inf ℓ_v` (98).
- Reinforcement `w : [ℓ_*, ∞) → (0, ∞)`, Borel (98).
- VRJP(ℓ, w) (99–106): a càdlàg, nearest-neighbour jump process whose rate of
  jumping to a neighbour `v` of `X_t` is `w(L(v, t))`.
- Local time `L(v, t) = ℓ_v + ∫_0^t 1{X_s = v} ds`; `L(U, t) = Σ_{v∈U} L(v, t)` (110–112).
- Strongly reinforced: `1/w ∈ L¹([ℓ_*, ∞))` (114–116).
- `δ` is graph distance; balls `ℬ_r(x)` and outer boundary `∂ℬ_r(x)`; `𝒩_x` is the set of neighbours (118–123).

## Strong construction (Section 2, lines 225–266; Prop 2.1, 271–311)

Independent rate-one Poisson processes on the directed edges, with i.i.d. mean-one
exponential inter-arrival times `χ^e_n`. Recursive skeleton
`(τ_n, X_{τ_n}, L(·, τ_n), 𝔢_n, γ_n)`:

- `τ_{n+1} = τ_n + min_{j∼i} 𝔢_n(i,j)/w(L(j,τ_n))` on `{X_{τ_n} = i}`;
- `X_{τ_{n+1}}` is the minimiser;
- only `L(i, ·)` increases;
- the residual of the used edge is refreshed with the next unused clock
  `χ_{γ_n(i,j)+1}`, other residuals at `i` are reduced by the consumed hazard,
  and residuals at other vertices are unchanged.

`X_t = X_{τ_n}` on `[τ_n, τ_{n+1})`. Prop 2.1 states that this process is a VRJP(ℓ, w).

Prop 2.2 (316–372), non-explosion: `w` locally bounded and
`Σ_r 1/max_{v∈∂ℬ_r(ρ)} w(ℓ_v) = ∞` imply `τ_∞ = ∞` a.s.

## Assumption 1.1 (125–132)

(i) `ℓ_* > 0` and `ℓ^* = sup ℓ_v < ∞`; (ii) `1/w ∈ L¹([ℓ_*, ∞))` and `w` non-decreasing.

## Theorem 1.2 (136–149): keystone

For a VRJP(ℓ, w) on 𝒢 under Assumption 1.1:

- (a) almost surely the process eventually gets stuck in a finite subgraph;
- (b) if `w ∈ C¹([ℓ_*, ∞))` and there exist `β > 1`, `C > 0`, `λ_0 ∈ (0, 1]`
  with `w(λt) ≤ C λ^β w(t)` for all `t ≥ ℓ_*` and `0 < λ ≤ λ_0` with `λt ≥ ℓ_*`,
  and `liminf_{t→∞} w(ct)/w(t) > 0` for every `c > 0`, then almost surely
  there is a unique `v` with `L(v, ∞) = ∞`, every neighbour of `v` is visited
  infinitely often, and every vertex at distance `≥ 2` from `v` is visited
  finitely often.

Gates: Theorem 3.1 (379–387, geometric bound `P(T_{3k} < ∞) ≤ γ^k` implies a
finite range) gives (a). Theorem 5.8 (1605–1607, finite graph: a.s. a unique
vertex with infinite local time) gives (b) by the localisation argument (2172–2183).

## Theorem 1.3 (153–168): keystone

Finite connected 𝒢, `ϑ ∈ (0,∞)^V`, `w(t) = t^α` with `α > 1`, `X^{(n)} = VRJP(nϑ, w)`
from `ρ`, and `L̄^{(n)}(v,t) = L^{(n)}(v, nt)/n`. Here `y` is the unique solution of
`y_v' = y_v^α / Σ_u y_u^α`, `y(0) = ϑ` (158), and `𝒵` is a centred Gaussian
process with `𝒵_ρ = 0` and covariance (160) built from effective resistances
`r_z` for conductances `z_u^α z_v^α`. For every `T > 0`:

- (LLN, 164) `max_v sup_{t≤T} |L̄^{(n)}(v,t) − y_v(t)| → 0` in probability;
- (CLT, 166–167) `n^{(α+1)/2}(L̄^{(n)} − y) ⇒ (−y_v^α[𝒵_v − Σ_u y_u^α 𝒵_u / Σ_u y_u^α])`
  in `D([0,T], ℝ^V)`, Skorokhod `J_1`.

## Corollary 1.4 (174–179)

With `ϑ_v = θ`, for each fixed `t > 0`, the fixed-time vector
`n^{(α+1)/2}(L̄^{(n)}(v,t) − θ − t/|V|)_v` converges in distribution to
`(θ + t/|V|)^α σ(t)(ψ_v − |V|^{-1} Σ_u ψ_u)`. Here `ψ` is the GFF pinned at `ρ`
with unit conductances (171–173), and `σ²(t)` is given by (178).

## External input

Prop 4.1 (612–658) is quoted from Raimond–Tarrès, arXiv:2311.02978, Thm 2.1.1:
a non-convergence theorem for semimartingales. It is not proved in the paper.

## Self-contained auxiliary results

| Result | Lines | Content |
| --- | --- | --- |
| Prop 4.2 | 682–814 | Poisson-equation solution `Q_ij = π_j(π^{(j)} − e_i^{(j)})(H^{(j)})^{-1}1ᵀ` |
| Prop A.1 | 2349–2357 | weighted directed matrix-tree theorem (cited, Tutte) |
| Lemma B.1 | 2362–2378 | exponential of a block upper-triangular matrix |
| Lemma B.2 | 2380–2388 | matrix determinant lemma / Sherman–Morrison (cited, Hager) |
| Lemma B.3 | 2395–2429 | law of `Σ η_j / w(c + λ^{-1}Σ_{k≤j} ξ_k)` (Poisson marking) |
| Lemma B.4 | 2431–2470 | recursive decay `a_k = O((ν+k)^{-p})` |
| Lemma B.5 | 2474–2515 | Stieltjes bound `∫(f/g)^α dN ≤ c(1+α²/(α−1)) η^{α−1} f(t)` |
| Lemma B.6 | 2517–2539 | memorylessness of an exponential race |
| Lemma B.7 | 2541–2586 | Chernoff bounds for adapted `[0,1]`-valued sequences |
