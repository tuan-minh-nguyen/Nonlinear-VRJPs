# Suggested changes

Updated 12 December 2026. We distinguish changes to the Lean statements from suggestions for the manuscript. We retain the [pinned manuscript](../paper/README.md) unchanged.

## Approved and applied

### Theorem 1.2(b) · Real scaling exponent

In [version 1](https://github.com/tuan-minh-nguyen/Nonlinear-VRJPs/blob/7b9ef244211d224fb7cf7a10682b7feacf681bd3/NonlinearVRJP/Frozen/Thm12b.lean), Lean inferred a natural number for the exponent. In [version 2](../NonlinearVRJP/Frozen/Thm12bV2.lean#L51), approved on 12 December 2026, we explicitly quantify over real $\beta>1$ as in [the manuscript](../paper/main.tex#L140).

For example, take $w(t)=t^{3/2}$. We may choose $\beta=3/2$ and $C=1$. For every integer $\beta\ge2$, the ratio $\lambda^{3/2-\beta}$ is unbounded as $\lambda$ decreases to zero. We can take $t=\ell_*/\lambda$ throughout. Thus the previous statement excluded this reinforcement.

We checked the type independently. Reversing the exponent edit in the approved draft reproduced the previous declaration's SHA-256 digest. We then replaced the proof body, retaining the approved statement. We record both versions in the [manifest](../frozen/manifest.json).

| Check | Scope |
| --- | --- |
| Source | We retain the reinforcement hypotheses and all three conclusions in [lines 136–148](../paper/main.tex#L136). |
| Standing assumptions | We retain the connected infinite graph of bounded degree, initial local times, starting vertex and [Assumption 1.1](../paper/main.tex#L125). |
| Lean types | We specify the graph, locally finite neighbourhoods, probability space and real exponent. |
| Approved conventions | We retain the clock array, definition of visits, lower bound and uniqueness conventions in [D1, D2 and D4–D6](DEVIATIONS.md). |
| Additional hypotheses | None. We prove the pathwise jump bounds and the bounds on compact time intervals [for both pairs](../NonlinearVRJP/Poisson/PairConditions.lean#L85). |

## For review

We have applied none of the following suggestions to the manuscript. We record the original wording in [the findings](FINDINGS.md) and the proof convention in [D8](DEVIATIONS.md).

| Reference | Suggested change | Reason |
| --- | --- | --- |
| [F1 · Covariance in Theorem 1.3](../paper/main.tex#L160) | Write $a$ for the integration variable throughout, with $y(a)$ in all three resistances and in the denominator, and integrate with respect to $a$ from $0$ to $s\wedge t$. | We reserve $s,t$ for the two observation times. Compare the [bracket limit](../paper/main.tex#L2286). |
| [F2 · Abstract](../paper/main.tex#L72) | Write “the initial local times are proportional to $n$”. | We remove the repeated words and correct the adjective. |
| [F3 · Introduction](../paper/main.tex#L86) | Write “whose covariance matrix depends on the geometry of the graph”. | Theorem 1.3 covers every finite connected graph. |
| [F4 · Lemma B.4](../paper/main.tex#L2431) | Specify that the series of remainders converges to a finite real number if this is the intended assumption. Alternatively, state that its partial sums are bounded above. | We use convergence in [the Lean proof](../NonlinearVRJP/Appendix/RecursiveDecay.lean#L68). We need only an upper bound for the partial sums in the logarithmic estimate. |
| [D8 · Proposition 4.2](../paper/main.tex#L682) | Retain the explicit Poisson solution for the localisation proof. Treat its identification with the semigroup integral separately. | We prove the [Poisson identities](../NonlinearVRJP/Poisson/Identities.lean) by finite-dimensional linear algebra. We have proved [Lemma B.1](../NonlinearVRJP/Appendix/BlockExponential.lean#L89) and the [integral representation](../NonlinearVRJP/Poisson/PoissonIntegral.lean#L47) for a general finite irreducible chain. |

## The lifetime in Section 2

In [Proposition 2.1](../paper/main.tex#L271), we suggest adding “up to the explosion time $\tau_\infty$” as in [the last line of the proof](../paper/main.tex#L310). The intervals in the definition cover $[0,\tau_\infty)$. In the [Lean proof](../NonlinearVRJP/Construction/LiveObservation.lean#L48) we take a cemetery state on $[\tau_\infty,\infty)$. Under [Proposition 2.2](../paper/main.tex#L316) we never reach this state almost surely.

For Proposition 2.2 we can alternatively sum the reciprocal boundary weights at first visits. We give the [short argument](PLAN.md#non-explosion) and [proof in Lean](../NonlinearVRJP/Localisation/RecordNonExplosion.lean#L153).

## Adaptedness in Proposition 4.1

**F5.** In the [statement in the manuscript](../paper/main.tex#L613), we suggest writing “let $Z$ be an adapted real-valued càdlàg process”. Equivalently, in this decomposition we can require $Z_0$ to be $\mathcal F_0$-measurable. We already verify adaptedness in [both applications](../NonlinearVRJP/Poisson/ZeroDrift.lean#L79). This suggestion concerns the wording of the manuscript.

To see why this matters, take independent symmetric signs $\varepsilon_n$ revealed at the positive integers, with their completed right-continuous filtration. Put $m=\lfloor t\rfloor$ and set

$$
M_t=\sum_{n=1}^{m}2^{-n}\varepsilon_n,\quad
Z_t=M_t-M_\infty,\quad
\Psi_t=R_t=0,\quad \Gamma=\Omega.
$$

Take $\tau(t)=t+1$, $\alpha(t)^2=4^{-m}/3$ and $\varsigma_t=4^{-m}$. By independence, $\langle M\rangle_t=\sum_{n=1}^{m}4^{-n}$. Hence

$$
\langle M\rangle_\infty-\langle M\rangle_t=\alpha(t)^2,\quad
\langle M\rangle_{t+1}-\langle M\rangle_t=\alpha(t)^2-\alpha(t+1)^2.
$$

For every stopping time $S\ge t$, on $\{S<\infty\}$ we have $(\Delta M_S)^2\le 4^{-m}$. Taking conditional expectations, we verify (v). Nevertheless, $Z_t\to0$ surely. Here $Z_0=-M_\infty$ depends on the future signs. This example is a mathematical observation for review, separate from the Lean verification.

## Claims in the proof of Proposition 5.9

In [Claim 2](../paper/main.tex#L1693) we suggest adding “almost surely” before the assertion about all sufficiently large $n$. The argument uses summability of the probabilities in Claim 1. In Lean we first prove Proposition 5.9 directly using the clocks. After proving Theorem 5.8, we can exclude the [exceptional event](../NonlinearVRJP/Localisation/RatioClaims.lean#L134) for every $\varepsilon>0$. On the event that the local time at $i$ tends to infinity, the sum of its neighbours’ local times stays bounded almost surely. We therefore recover both claims as corollaries. This argument does not verify the intermediate conditional comparison with a Poisson variable in the manuscript.

## Two observations from the auxiliary proofs

**[Proposition 5.3](../paper/main.tex#L982).** We suggest mentioning that we allow an isolated root in a two-component spanning forest. At such a root $v$ the exponent $\deg_F(v)-1$ is $-1$. The factor $w(z_v)^{-1}$ cancels the factor $w(z_v)$ outside the product. Equivalently, we may define the weight directly as the product of $w(z_u)$ over all edges directed towards their endpoint $u$. We prove the [equality of these expressions](../NonlinearVRJP/Poisson/ForestWeight.lean#L35).

**[Lemma B.5](../paper/main.tex#L2474).** We may replace $1+\alpha^2/(\alpha-1)$ by $\alpha/(\alpha-1)$. We only need positivity and continuity of $f,g$, the bound $f(r)\le f(t)$ and the two stated comparisons with $g$, together with the hypotheses on $N$. Write $H=(f/g)^\alpha$. For $u>0$, if $\{r\in[s,t]\colon H(r)\ge u\}$ is nonempty, let $r_u$ be its largest point. The Stieltjes measure of $\{r\in(s,t]\colon H(r)>u\}$ is at most

$$
N(r_u)\le c g(r_u)\le c f(t)u^{-1/\alpha}.
$$

For $u>\eta^\alpha$ the set is empty. Integrating in $u$ from zero to $\eta^\alpha$, we obtain

$$
\int_{(s,t]} H(r)\,\mathrm dN(r)
\le \frac{c\alpha}{\alpha-1}\eta^{\alpha-1}f(t).
$$

We checked both the [sharper inequality](../NonlinearVRJP/Appendix/Stieltjes.lean#L85) and the [original bound](../NonlinearVRJP/Appendix/Stieltjes.lean#L138).

## Scope of the proof

For [Proposition 4.1](../paper/main.tex#L612), which cites Raimond and Tarrès, Theorem 2.1.1, we prove the [zero-drift case used here](../NonlinearVRJP/Nonconvergence/Exclusion.lean#L31) under the additional bounds verified for this walk. We make no change to the general proposition. We prove [Propositions 5.5 and 5.7 and Theorem 5.8](../NonlinearVRJP/Localisation/Nonconvergence.lean#L89), and then [Theorem 1.2(b)](../NonlinearVRJP/Provider/Localisation.lean#L42). See the [verification status](STATUS.md) for the remaining results.

## Optional proof revision for Section 6

**For review, 12 December 2026.** We can present a proof of the [covariation limit](../paper/main.tex#L2286) and the [recovery estimate](../paper/main.tex#L2306) which needs only qualitative averaging and a maximal probability bound. We suggest retaining Lemma 6.1 as a separate quantitative result if its rate is of independent interest. We have independently proved [the full second moment estimate](../NonlinearVRJP/Analysis/QuantitativeAveraging.lean#L35) and left the manuscript unchanged.

In [the Lean argument](PLAN.md#fluctuations-on-a-finite-graph) we work on a fixed time interval. We compare two vertices where the deviations from the ODE have opposite signs. By the mean value theorem and conservation of total local time, we bound the scaled deviations by a constant times the norm of the transformed differences. We then apply a maximal inequality to the approximating martingales. We have also proved the [Gaussian functional limit](../NonlinearVRJP/Provider/Fluctuations.lean#L37). We can retain the citation to Rebolledo, Proposition II.1, in [line 2289](../paper/main.tex#L2289). For Lean we prove the required case directly by characteristic functions and fourth moments.

## Statements for review

**Theorem 1.3, line 166.** We suggest stating the convergence first on continuous paths with the uniform topology. We prove continuity of the inclusion into the Skorokhod space by the identity time change, so we also obtain the stated $J_1$ convergence. We construct the limiting Gaussian law separately on each $[0,T]$. We choose continuous versions of the rescaled local times which agree with the clock formulas at every time on one event of probability one. We impose no additional assumption on the probability space. See the [time-change criterion](../NonlinearVRJP/Limit/Skorokhod.lean#L99) and [proof](../NonlinearVRJP/Provider/Fluctuations.lean#L37).

**Corollary 1.4, lines 170–179.** We suggest keeping the density in line 171 as the definition. For the unit conductances in the corollary, we have verified both the density and the covariance in line 173. If an explanation is useful after line 173, we suggest the following sentence.

> To see this, we delete the row and column of $\rho$ from the graph Laplacian and identify the inverse of the resulting matrix with the covariance matrix of the field off $\rho$.

See the [inverse identity](../NonlinearVRJP/Limit/FieldGreen.lean#L46), [density](../NonlinearVRJP/Limit/FieldDensity.lean#L41) and [fixed-time limit](../NonlinearVRJP/Provider/GaussianField.lean#L34). In the last result we prescribe only the pinned value and the density. We derive Gaussianity, the means and the covariances. The same field describes the marginal limits, with no assertion about joint distributions at several times.

We have left the manuscript and the four approved theorem statements unchanged. The new Gaussian statements await approval before registration.

The review file `GaussianStatements.lean` contains the checked commands `tendsto_gaussian_fluctuations` and `tendsto_equal_localTime_field`. We index the positive integer scales by $n+1$ in both statements. For the graph we make the finite sums explicit by specifying decidable equality and adjacency. We retain the nontriviality convention in [D3](DEVIATIONS.md) and the choice of any solution of the ODE in [D7](DEVIATIONS.md).

The SHA-256 digest of the review file is `998c122656fb329e0db55715495c82d925a3bc618e74c6b4d6e94a827d11ecb6`.
