# Findings ledger: candidate errors in the source

Each entry gives a pinned location in `paper/main.tex`, the quoted text, the
evidence, and a status. A status other than `OPEN` needs the author's
confirmation. Each entry must also be independently verified before release.

| ID | Location | Quoted text | Evidence | Status |
| --- | --- | --- | --- | --- |
| F1 | line 160, (eq:cov) | `\int_0^{s\wedge t}\frac{r_{y(t)}(u,\rho)+\dots}{\sum_{j}y_j(t)^\alpha}\rmd t` | The integration variable `t` clashes with the outer time `t`, and `u` is both a vertex and (later, line 2286) the dummy variable. The intended integrand is `r_{y(τ)}(u,ρ)+r_{y(τ)}(v,ρ)−r_{y(τ)}(u,v)` over `Σ_j y_j(τ)^α`, integrated in `dτ` over `[0, s∧t]` (cf. 2286, 2318). | OPEN |
| F2 | line 72, abstract | `the initial local times local times are propositional to $n$` | Duplicated words; "propositional" should be "proportional". Not mathematical. | OPEN |
| F3 | line 86 | `whose covariance matrix depending strongly on the geometry of the original tree` | The setting is a general finite connected graph, not a tree. Wording only. | OPEN |
| F4 | lines 2431–2441, Lemma B.4 | `$\sum_{k=0}^{\infty}r_k<\infty$` | `r_k` is not stated to be non-negative. The proof only uses upper bounds on the partial sums; the application (1728) has `r_k > 0`. We proved both [versions](SUGGESTED_CHANGES.md#for-review). | OPEN |
| F5 | lines 613–618, Proposition 4.1 | $Z$ is described as a real-valued càdlàg process | We suggest specifying that $Z$ is adapted. For an anticipative initial value we can have $Z_t=M_t-M_\infty\to0$ almost surely. See the [example](SUGGESTED_CHANGES.md#adaptedness-in-proposition-41). | OPEN |
| F6 | lines 1647–1658, proof of Claim 1 in Proposition 5.9 | “$H_k^{(n)}$ stochastically dominates a Poisson random variable” | When the required increment is never reached, the walk may avoid $i$ forever. We suggest a [comparison on paths where the increment is reached](SUGGESTED_CHANGES.md#the-poisson-comparison-in-claim-1). | OPEN |
