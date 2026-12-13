# Strongly vertex-reinforced jump process on graphs with bounded degree

Lean formalisation of Theorems 1.2 and 1.3 and Corollary 1.4 of the manuscript
*Strongly vertex-reinforced jump process on graphs with bounded degree* by
Andrea Collevecchio and [Tuan-Minh Nguyen](https://sites.google.com/site/minhbsu/), in progress.

[Manuscript PDF](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Verification status](#verification-status) · [Suggested changes](docs/SUGGESTED_CHANGES.md)

## Model

Let $\mathcal G=(V,E)$ be a connected, undirected graph of bounded degree.
We fix a starting vertex $\rho$. The positive initial local times are

$$
(\ell_v)_{v\in V}.
$$

The reinforcement function $w$ is positive and Borel measurable on
$[\ell_{\ast},\infty)$, where

$$
\ell_{\ast}=\inf_{v\in V}\ell_v.
$$

We consider the vertex-reinforced jump process $X=(X_t)_{t\ge0}$ started at $\rho$.
At time $t$ the process jumps to each neighbour $v$ of $X_t$ at rate
$w(L(v,t))$, where

$$
L(v,t)=\ell_v+\int_0^t \mathbf{1}_{\{X_s=v\}}\,\mathrm{d}s.
$$

We write $L(v,\infty)=\lim_{t\to\infty}L(v,t)$ and
$L(U,t)=\sum_{v\in U}L(v,t)$ for $U\subseteq V$.

## Theorem 1.2 — Finite range and localisation

Suppose that $\mathcal G$ is infinite, that $w$ is non-decreasing and that

$$
0<\ell_{\ast}\le \sup_{v\in V}\ell_v<\infty,\quad
\int_{\ell_{\ast}}^{\infty}\frac{\mathrm{d}u}{w(u)}<\infty.
$$

**(a)** Almost surely, the process visits only finitely many vertices.

**(b)** Suppose in addition that $w$ is continuously differentiable and that
there exist $\beta>1$, $C>0$ and $\lambda_0\in(0,1]$ such that

$$
w(\lambda t)\le C\lambda^\beta w(t)
\quad\text{for }0<\lambda\le\lambda_0,\quad \lambda t\ge\ell_{\ast},
$$

and, for each $c>0$,

$$
\liminf_{t\to\infty}\frac{w(ct)}{w(t)}>0.
$$

Almost surely, there is a unique vertex $v$ with $L(v,\infty)=\infty$.
Every neighbour of $v$ is visited infinitely often, and every vertex at
distance at least two from $v$ is visited only finitely often.

## Theorem 1.3 — Law of large numbers and Gaussian fluctuations

Suppose now that $\mathcal G$ is finite and $w(u)=u^\alpha$ with $\alpha>1$.
For each $n\ge1$, we start the process at $\rho$ with initial local times
$n\vartheta_v$, where $\vartheta_v>0$ for every $v\in V$. We write
$\overline L^{(n)}(v,t)=L^{(n)}(v,nt)/n$.
Let $y=(y_v)_{v\in V}$ solve

$$
y_v'(t)=\frac{y_v(t)^\alpha}{\sum_{u\in V}y_u(t)^\alpha},\quad
y_v(0)=\vartheta_v.
$$

For each $T>0$,

$$
\max_{v\in V}\sup_{0\le t\le T}
\left|\overline L^{(n)}(v,t)-y_v(t)\right|
\xrightarrow{\mathbb P}0.
$$

For a positive vector $z$, let $r_z(u,v)$ be the effective resistance between
$u$ and $v$ when the conductance of an edge $\{i,j\}$ is $z_i^\alpha z_j^\alpha$.
Let $\mathcal Z$ be the centred Gaussian process pinned at $\rho$ with covariance

$$
\mathbb E[\mathcal Z_u(t)\mathcal Z_v(s)]
=\int_0^{s\wedge t}
\frac{r_{y(a)}(u,\rho)+r_{y(a)}(v,\rho)-r_{y(a)}(u,v)}
{\sum_{j\in V} y_j(a)^\alpha}\,\mathrm{d}a.
$$

In $D([0,T],\mathbb R^V)$ with the Skorokhod $J_1$ topology,

$$
n^{(\alpha+1)/2}
\left(\overline L^{(n)}(v,t)-y_v(t)\right)_{v\in V}
\Longrightarrow
\left(-y_v(t)^\alpha\left[
\mathcal Z_v(t)-
\frac{\sum_{u\in V}y_u(t)^\alpha\mathcal Z_u(t)}
{\sum_{u\in V}y_u(t)^\alpha}
\right]\right)_{v\in V}.
$$

## Corollary 1.4 — Gaussian free field limit

Suppose that $\vartheta_v=\theta>0$ for every $v\in V$.
Let $N$ be the number of vertices and let $\psi$ be the Gaussian free field
on $\mathcal G$ pinned at $\rho$, with unit edge conductances.
For each fixed $t>0$,

$$
n^{(\alpha+1)/2}
\left(\overline L^{(n)}(v,t)-\theta-\frac{t}{N}\right)_{v\in V}
\Longrightarrow
\left(\theta+\frac{t}{N}\right)^\alpha\sigma(t)
\left(\psi_v-\frac1N\sum_{u\in V}\psi_u\right)_{v\in V},
$$

where $\sigma(t)\ge0$ and

$$
\sigma^2(t)=\frac{2}{3\alpha-1}
\left[\theta^{1-3\alpha}-\left(\theta+\frac{t}{N}\right)^{1-3\alpha}\right].
$$

## Verification

[![Lean and manuscript checks](https://github.com/tuan-minh-nguyen/Nonlinear-VRJPs/actions/workflows/lean-checks.yml/badge.svg?branch=main)](https://github.com/tuan-minh-nguyen/Nonlinear-VRJPs/actions/workflows/lean-checks.yml)

We use Lean 4.36.0 with the dependencies pinned in
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json).

### Verification status

For the [exponential clock construction](NonlinearVRJP/Construction/Defs.lean), we have proved both parts of Theorem 1.2 and both limits in Theorem 1.3.
In Corollary 1.4 we have proved fixed-time convergence for the pinned Gaussian free field defined by its density.
We record the [statements awaiting approval](docs/SUGGESTED_CHANGES.md#statements-for-review) separately.
The table covers every theorem, proposition and lemma, including the appendices.

| Manuscript statement | Lean status |
| --- | --- |
| [Theorem 1.2(a) · Finite range](paper/main.tex#L139) | **Formalised.** We deduce finite range from the geometric bound in Theorem 3.1. [Statement](NonlinearVRJP/Frozen/Thm12a.lean#L44) · [Proof](NonlinearVRJP/Provider/FiniteRange.lean#L47) |
| [Theorem 1.2(b) · Localisation at a unique vertex](paper/main.tex#L140) | **Formalised.** We prove uniqueness, infinitely many visits to every neighbour and finitely many visits to each vertex at distance at least two, for real $\beta>1$. [Statement](NonlinearVRJP/Frozen/Thm12bV2.lean#L44) · [Finite balls](NonlinearVRJP/Localisation/Nonconvergence.lean#L126) · [Proof](NonlinearVRJP/Provider/Localisation.lean#L42) |
| [Theorem 1.3 · Existence and uniqueness for the ODE](paper/main.tex#L157) | **Formalised.** We solve the initial value problem on the non-negative half-line. [Lean](NonlinearVRJP/Frozen/OdeWellPosed.lean#L46) |
| [Theorem 1.3 · Law of large numbers](paper/main.tex#L164) | **Formalised.** We prove uniform convergence in probability on each bounded time interval. We also prove the rate $C_T n^{-(\alpha+1)}$ for the expected squared maximum deviation. We allow arbitrary dependence between different values of $n$. [ODE residual](NonlinearVRJP/Analysis/QuantitativeAveraging.lean#L79) · [Rate](NonlinearVRJP/Analysis/QuantitativeLLN.lean#L84) · [Statement](NonlinearVRJP/Frozen/Thm13LLN.lean#L44) · [Proof](NonlinearVRJP/Provider/LocalTimeLLN.lean#L82) |
| [Theorem 1.3 · Gaussian fluctuations](paper/main.tex#L166) | **Proof verified, statement awaiting approval.** We construct the centred continuous Gaussian process with the stated covariance and prove convergence of the local time fluctuations in the uniform and Skorokhod $J_1$ topologies. [Finite-dimensional laws](NonlinearVRJP/Limit/LocalTime.lean#L46) · [Tightness](NonlinearVRJP/Limit/Transformed.lean#L37) · [Path limit](NonlinearVRJP/Provider/Fluctuations.lean#L37) |
| [Corollary 1.4 · Gaussian free field limit](paper/main.tex#L174) | **Proof verified, statement awaiting approval.** We construct the pinned field, verify its density and resistance covariance, and prove the limit for every fixed $t>0$. [Density](NonlinearVRJP/Limit/FieldDensity.lean#L41) · [Existence](NonlinearVRJP/Limit/EqualLocalTime.lean#L73) · [Limit](NonlinearVRJP/Provider/GaussianField.lean#L34) |
| [Section 2 · Exponential clocks and local times](paper/main.tex#L225) | **Formalised.** We construct the jump chain and prove the recursion formulas, monotonicity, conservation and measurability. [Construction](NonlinearVRJP/Construction/Defs.lean) · [Jump times](NonlinearVRJP/Construction/Skeleton.lean) · [Measurability](NonlinearVRJP/Construction/Measurability.lean) |
| [Proposition 2.1 · Conditional jump rates](paper/main.tex#L271) | **Formalised up to explosion.** We prove the path properties and both conditional rates at each fixed time for locally bounded Borel reinforcement. We take the completion of the probability space for the conditional probabilities. [Paths](NonlinearVRJP/Construction/BeforeExplosion.lean#L198) · [Residual clocks](NonlinearVRJP/Construction/ResidualSurvival.lean#L147) · [Next jump](NonlinearVRJP/Construction/NextJump.lean#L48) · [One jump](NonlinearVRJP/Construction/LiveTransition.lean#L55) · [Two or more jumps](NonlinearVRJP/Construction/LiveTransition.lean#L90) |
| [Proposition 2.2 · Non-explosion](paper/main.tex#L316) | **Formalised.** We prove non-explosion under the boundary sum criterion. We allow $\inf_v\ell_v=0$, unbounded initial local times and nonmonotone reinforcement. [Boundary maximum](NonlinearVRJP/Localisation/RecordBoundary.lean#L55) · [First visits](NonlinearVRJP/Localisation/RecordNonExplosion.lean#L47) · [Proof](NonlinearVRJP/Localisation/RecordNonExplosion.lean#L153) |
| [Theorem 3.1 · Geometric bound on hitting probabilities](paper/main.tex#L379) | **Formalised.** We prove $\mathbb P(T_{3k}<\infty)\le\gamma^k$ for all $k\ge0$ with a single $\gamma\in(0,1)$. [Counting visits](NonlinearVRJP/Localisation/GeometricCounting.lean#L124) · [Jump chain](NonlinearVRJP/Provider/GeometricRange.lean#L183) · [Continuous time](NonlinearVRJP/Provider/GeometricRange.lean#L232) |
| [Proposition 3.2 · Confinement to a ball of radius one](paper/main.tex#L393) | **Formalised.** We prove a uniform positive lower bound on the conditional probability of staying at the starting vertex or its neighbours for all $t\ge0$. We require the upper bound on initial local times only within distance two. [Continuous time](NonlinearVRJP/Localisation/ContinuousConfinement.lean#L84) · [Jump times](NonlinearVRJP/Localisation/Confinement.lean#L42) · [First entry at a neighbour](NonlinearVRJP/Localisation/EntryPath.lean#L33) |
| [Proposition 3.3 · Local time of a cut-set](paper/main.tex#L479) | **Formalised.** We prove positivity of the probability of entry and the conditional exponential tail at the first entry time. [Occupation estimate](NonlinearVRJP/Localisation/CutOccupation.lean#L44) · [Conditional bound](NonlinearVRJP/Localisation/CutLocalTime.lean#L74) |
| [Proposition 4.1 · Non-convergence of semimartingales](paper/main.tex#L612) | **Formalised for the case used in Section 5.** We prove non-convergence for $\Psi=0$, an adapted initial value and a locally square-integrable martingale with continuous predictable quadratic variation. The cases of nonzero drift or jumps in the predictable quadratic variation remain open. [Source note](docs/SUGGESTED_CHANGES.md#adaptedness-in-proposition-41) · [Hypotheses](NonlinearVRJP/Poisson/ZeroDrift.lean#L37) · [Proof](NonlinearVRJP/Nonconvergence/Exclusion.lean#L30) · [Applications](NonlinearVRJP/Poisson/PairConditions.lean#L84) |
| [Proposition 4.2 · Formula for the Poisson solution](paper/main.tex#L682) | **Formalised.** For a finite irreducible chain we prove exponential convergence, integrability and the inverse formula for every entry. [Semigroup](NonlinearVRJP/Poisson/Semigroup.lean#L97) · [General formula](NonlinearVRJP/Poisson/PoissonIntegral.lean#L47) · [Diagonal](NonlinearVRJP/Poisson/PoissonIntegral.lean#L55) · [VRJP](NonlinearVRJP/Poisson/PoissonIntegral.lean#L78) |
| [Proposition 5.1 · Martingale and finite variation terms](paper/main.tex#L882) | **Both parts formalised for the explicit Poisson solution.** We prove that $M_{ij}$ is a càdlàg square-integrable martingale in the completed right-continuous position filtration. We identify its predictable quadratic variation and prove the drift formula. [Martingale and bracket](NonlinearVRJP/Poisson/Martingale.lean#L96) · [Rate](NonlinearVRJP/Poisson/BracketProcess.lean#L49) · [Drift](NonlinearVRJP/Poisson/Decomposition.lean#L60) |
| [Proposition 5.2 · Decomposition of the difference of reciprocal-weight integrals](paper/main.tex#L942) | **Formalised for the explicit Poisson solution.** We prove the decomposition simultaneously for every pair of vertices and every nonnegative real time. [Occupation formula](NonlinearVRJP/Construction/Occupation.lean#L134) · [Pathwise identity](NonlinearVRJP/Poisson/Decomposition.lean#L92) · [Almost sure identity](NonlinearVRJP/Poisson/PairLimit.lean#L52) |
| [Proposition 5.3 · Tree and forest formulas](paper/main.tex#L982) | **Formalised.** We prove the determinant and every cofactor of the reduced generator with the degree weights in the manuscript. [Generator](NonlinearVRJP/Poisson/GeneratorMinor.lean#L71) · [Determinant](NonlinearVRJP/Poisson/ForestWeight.lean#L56) · [Cofactor](NonlinearVRJP/Poisson/ForestWeight.lean#L64) |
| [Lemma 5.4 · Bounds for adjacent vertices](paper/main.tex#L996) | **Formalised.** We prove both bounds on $\kappa$ and the derivative bound by the maximum principle. We can take the constants $1$ and $2$ in the two upper bounds. [Values](NonlinearVRJP/Poisson/PotentialBounds.lean#L128) · [Derivative](NonlinearVRJP/Poisson/KappaDerivative.lean#L78) |
| [Proposition 5.5 · Relative weights at adjacent vertices](paper/main.tex#L1068) | **Formalised.** We prove that the smaller relative weight of two adjacent vertices has limit inferior zero almost surely. [Bracket](NonlinearVRJP/Poisson/PairBracket.lean#L77) · [Proof](NonlinearVRJP/Localisation/Nonconvergence.lean#L89) |
| [Lemma 5.6 · Bounds at distance two](paper/main.tex#L1291) | **Formalised.** We prove the bounds on $\kappa$, the sum of its absolute values over neighbours and its derivative. For the two upper bounds we can take the common constant $4/w(\ell_{\ast})$. [Values](NonlinearVRJP/Poisson/PotentialBounds.lean#L145) · [Derivative](NonlinearVRJP/Poisson/KappaDerivative.lean#L91) |
| [Proposition 5.7 · Occupation proportions at distance two](paper/main.tex#L1374) | **Formalised.** We prove that the intersection of the positive lower occupation event with the separation event has probability zero. [Separation](NonlinearVRJP/Poisson/SeparationEvent.lean#L82) · [Proof](NonlinearVRJP/Localisation/Nonconvergence.lean#L108) |
| [Theorem 5.8 · Uniqueness on finite graphs](paper/main.tex#L1605) | **Formalised.** Almost surely exactly one vertex has infinite local time. [Pair alternatives](NonlinearVRJP/Localisation/PairAlternatives.lean#L50) · [Proof](NonlinearVRJP/Localisation/Nonconvergence.lean#L118) |
| [Proposition 5.9 · Local time relative to the neighbours](paper/main.tex#L1623) | **Formalised.** We prove the lower bound for all sufficiently large real times by comparing incoming and outgoing jumps and summing over successive doublings of neighbourhood local time. [Lean](NonlinearVRJP/Localisation/NeighbourLower.lean#L114) · [Jump counts](NonlinearVRJP/Localisation/OutgoingBalance.lean#L122) · [Increments](NonlinearVRJP/Localisation/WeightedIncrements.lean#L61) |
| [Claim 1 · Tail bound for the increment between stopping times](paper/main.tex#L1641) | **Proved as a corollary.** By Theorem 5.8 we prove that the exceptional event has probability zero. We prove Proposition 5.9 independently of both claims. [Times](NonlinearVRJP/Localisation/RatioClaims.lean#L84) · [Bound](NonlinearVRJP/Localisation/RatioClaims.lean#L144) · [Source note F6](docs/SUGGESTED_CHANGES.md#the-poisson-comparison-in-claim-1) |
| [Claim 2 · Recursion for the local time ratio](paper/main.tex#L1693) | **Formalised from Claim 1.** By the Borel–Cantelli lemma and induction, we prove the eventual inequality almost surely. Applying Lemma B.4, we exclude the exceptional event. [Recursion](NonlinearVRJP/Localisation/RatioRecursion.lean#L179) · [Conclusion](NonlinearVRJP/Localisation/RatioRecursion.lean#L282) |
| [Lemma 5.10(a) · Finite crossings](paper/main.tex#L1739) | **Formalised.** We prove that there are only finitely many crossings between vertices of finite local time. [Lean](NonlinearVRJP/Localisation/Visits.lean#L161) |
| [Lemma 5.10(b) · Distance between clusters and local time within a cluster](paper/main.tex#L1742) | **Formalised.** We prove that each cluster is at distance two from the union of the others whenever there is more than one cluster. Each vertex eventually accounts for a fixed positive fraction of its cluster’s local time. [Distance](NonlinearVRJP/Localisation/ClusterDistance.lean#L43) · [Local times](NonlinearVRJP/Localisation/ClusterLower.lean#L41) |
| [Lemma 5.10(c) · Crossings from a cluster](paper/main.tex#L1744) | **Formalised.** We prove both bounds on the number of arrivals at a neighbouring vertex of bounded local time, counting jumps strictly before the observation time. [Jump times](NonlinearVRJP/Localisation/ClusterCrossings.lean#L58) · [Real times](NonlinearVRJP/Localisation/ClusterCrossings.lean#L168) |
| [Lemma 5.10(d) · Weights on the neighbours in a cluster](paper/main.tex#L1748) | **Formalised.** We compare the sum of adjacent weights with the weight of the total cluster local time for all sufficiently large real times. [Lean](NonlinearVRJP/Localisation/ClusterRates.lean#L55) |
| [Proposition 5.11 · Comparison between distinct clusters](paper/main.tex#L1810) | **Formalised.** We prove that the ratio of the smallest to the largest cluster local time has positive limit inferior. The comparison holds for any two nonempty subsets of the vertices of infinite local time, even when the subsets vary with time. [Lean](NonlinearVRJP/Localisation/ClusterComparison.lean#L114) · [Crossings](NonlinearVRJP/Localisation/CutBalance.lean#L69) · [Returns](NonlinearVRJP/Localisation/ReturnBound.lean#L142) |
| [Lemma 6.1 · Quantitative averaging](paper/main.tex#L2205) | **Formalised.** We prove integrability of the squared supremum and the bound $C_T n^{-(\alpha+1)}$ for every real $n\ge1$. [Maximal inequality](NonlinearVRJP/Analysis/QuantitativeMaximal.lean#L154) · [Occupation integral](NonlinearVRJP/Analysis/QuantitativeIntegralRescaled.lean#L78) · [Second moment](NonlinearVRJP/Analysis/QuantitativeAveraging.lean#L35) |
| [Proposition A.1 · Matrix-tree theorem for weighted directed graphs](paper/main.tex#L2349) | **Formalised.** We prove both identities, including the signs for different deleted rows and columns. [Determinant](NonlinearVRJP/Appendix/MatrixTree.lean#L93) · [Cofactor](NonlinearVRJP/Appendix/MatrixTree.lean#L100) · [Tutte, Sections VI.5–VI.6](paper/main.tex#L2357) |
| [Lemma B.1 · Exponential of a block upper triangular matrix](paper/main.tex#L2362) | **Formalised.** We prove the integral formula and its specialisation when the first diagonal block vanishes and the second is invertible. [General case](NonlinearVRJP/Appendix/BlockExponential.lean#L89) · [Special case](NonlinearVRJP/Appendix/BlockExponential.lean#L111) |
| [Lemma B.2 · Sherman–Morrison formula](paper/main.tex#L2380) | **Formalised.** We prove the determinant and inverse identities. [Determinant](NonlinearVRJP/Appendix/ShermanMorrison.lean#L33) · [Inverse](NonlinearVRJP/Appendix/ShermanMorrison.lean#L45) |
| [Lemma B.3 · Weighted series of exponential variables](paper/main.tex#L2395) | **Formalised.** We prove almost sure convergence, the exact mean and the exponential moment for every $y<w_*$. [Convergence and mean](NonlinearVRJP/Appendix/WeightedSeries.lean#L130) · [Exponential moment](NonlinearVRJP/Appendix/WeightedSeriesMoment.lean#L29) |
| [Lemma B.4 · Polynomial decay for a recursive sequence](paper/main.tex#L2431) | **Formalised.** We only need the partial sums of the remainders to be bounded above, together with the stated pointwise bound. [General bound](NonlinearVRJP/Appendix/RecursiveDecay.lean#L64) · [Summable case](NonlinearVRJP/Appendix/RecursiveDecay.lean#L235) · [Source note F4](docs/FINDINGS.md) |
| [Lemma B.5 · Stieltjes integral estimate](paper/main.tex#L2474) | **Formalised.** We prove the stated inequality and the sharper bound with coefficient $\alpha/(\alpha-1)$. [Manuscript bound](NonlinearVRJP/Appendix/Stieltjes.lean#L138) · [Sharper bound](NonlinearVRJP/Appendix/Stieltjes.lean#L85) |
| [Lemma B.6 · Residual exponential clocks](paper/main.tex#L2517) | **Formalised.** We prove that ties have probability zero and that, conditional on the minimum and the minimiser, the remaining clocks are independent exponential random variables with mean one. [Joint law](NonlinearVRJP/Construction/RaceMinimum.lean#L81) · [Minimum and minimiser](NonlinearVRJP/Construction/RaceMinimum.lean#L108) |
| [Lemma B.7 · Conditional Chernoff bounds](paper/main.tex#L2541) | **Formalised.** We prove both conditional inequalities for finite stopping times with no deterministic upper bound. [Lean](NonlinearVRJP/Appendix/Chernoff.lean#L267) |

In Propositions 5.1 and 5.2 we take $Q$ from the explicit formula in Proposition 4.2.
We prove its [equality with the semigroup integral](NonlinearVRJP/Poisson/PoissonIntegral.lean#L78).

In Lemma 5.10 and Proposition 5.11 we call a connected component of the set of vertices of infinite
local time a cluster. In Lemma 5.10 the bounds are uniform over clusters of at most $D$ vertices.
On a finite graph we may take $D=N$.

We checked all 320 Lean modules locally and replayed the proofs. The four registered theorems have proofs.
We have also verified the two distributional limits. We await approval of their statements before registration.

[Detailed verification report](docs/STATUS.md) · [Proof outline](docs/PLAN.md) ·
[Formalisation conventions](docs/DEVIATIONS.md) · [Source notes](docs/FINDINGS.md)

### Reproducing the checks

Run the following commands from the repository root with the pinned toolchain installed.

```bash
lake exe mathlib/cache get $(git grep -hE '^(public )?import Mathlib\.' -- '*.lean' | awk '{print ($1 == "public" ? $3 : $2)}' | sort -u)
lake build NonlinearVRJP NonlinearVRJP.Frozen.Thm12a NonlinearVRJP.Frozen.Thm12bV2 \
  NonlinearVRJP.Frozen.OdeWellPosed NonlinearVRJP.Frozen.Thm13LLN
python3 scripts/check_frozen.py
```

The [statement check](scripts/check_frozen.py) verifies the manuscript and
frozen file hashes and reports any unregistered placeholders or imports of drafts.

## License

This formalisation is licensed under the [Apache License 2.0](LICENSE).
