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
| Lemma B.6, residual clocks | 2517–2539 | independent exponential clocks | Proved for all Borel sets |
| Prop 2.1, conditional transition law | 271–311 | B.6, translation of one active clock | Proved at jump times and at fixed times before explosion. |
| Prop 2.2, non-explosion | 316–372 | first visits to outer boundaries, jump compensation | Proved under the boundary sum criterion |
| Lemma B.3, law of `S_∞` (exponential arrival times) | 2395–2429 | | `P` |
| Prop 3.2, stay in `ℬ_1(v)` with probability `≥ p(M)` given `𝒢_v` | 393–468 | independent edge clocks | Proved at jump times and [in continuous time](../NonlinearVRJP/Localisation/ContinuousConfinement.lean#L84) |
| Prop 3.3 analytic step (Dini-derivative Gronwall) | 516–531 | | `P` (`le_exp_neg_mul_of_liminf_slope`) |
| Prop 3.3, cut-set tail `e^{−w(ℓ_*)u}` | 479–533 | jump compensation and first entry | `P` |
| Theorem 3.1, `P(T_{3k} < ∞) ≤ γ^k` | 379–590 | first visits and confinement | Proved in continuous time |
| **Theorem 1.2(a)** | 136–139 | first visits and counting | `P` |

### The next jump

In [ResidualPos.lean](../NonlinearVRJP/Construction/ResidualPos.lean) we exclude ties at every jump. Suppose a residual first vanishes at jump number $n$. We replace the corresponding clock by a larger integer. Up to that jump we preserve the holding times. From the new residual and the integer we can recover the old clock. This event has probability zero by independence and the absence of atoms. We take a countable union over the jump number, directed edge, clock index and integer.

In [ResidualSurvival.lean](../NonlinearVRJP/Construction/ResidualSurvival.lean) we partition by the number of traversals of each directed edge. At a fixed count, subtracting a positive amount $a$ smaller than the active residual preserves the entire observed history. Using the exponential density, we obtain a factor $e^{-a}$ in the probability of the survival event. Iterating over any finite set of edges, we prove conditional independence of the residuals. We apply [Lemma B.6](../NonlinearVRJP/Construction/RaceMinimum.lean) to the outgoing residuals. Given the history at jump number $n$ with current vertex $v$, we write $r_j=w(L(j,\tau_n))$ for $j\sim v$ and $r=\sum_{j\sim v}r_j$. In [NextJump.lean](../NonlinearVRJP/Construction/NextJump.lean) we prove that the conditional law of the holding time and destination $j$ is the exponential law of rate $r$ multiplied by $r_j/r$.

### Conditional transition rates at a fixed time

Fix $t\ge 0$ and let $A$ be observable by time $t$. We take an extra state at and after explosion. On $\{X_t=v\}$ we [partition the event](../NonlinearVRJP/Construction/LiveObservation.lean#L125) according to the index of the last jump before or at $t$. We integrate the [survival probability](../NonlinearVRJP/Construction/SurvivalLaw.lean#L85) up to $t$ and, after the next jump, the [survival probability](../NonlinearVRJP/Construction/SecondInterval.lean#L78) up to $t+h$.

Let $d$ bound the degrees. For $0\le h\le 1$ we bound the first two total jump rates by

$$
M_v=d\max_{u\in\mathcal B_2(v)}\sup_{\ell_u\le s\le\ell_u+t+1}w(s).
$$

Fix $j\sim v$. Write $D_h$ for the event that $X_t=v$ and exactly one jump occurs in $(t,t+h]$, from $v$ to $j$. Write $B_h$ for the event of at least two jumps in this interval. With $W=\mathbf1_{\{X_t=v\}}w(L(j,t))$, we prove the [first estimate](../NonlinearVRJP/Construction/LiveRate.lean#L75) and the [second estimate](../NonlinearVRJP/Construction/LiveRate.lean#L100) below.

$$
\begin{aligned}
h(1-2M_vh)\int_A W\,\mathrm d\mathbb P
&\le \mathbb P(D_h\cap A)\le h\int_A W\,\mathrm d\mathbb P,\\
\mathbb P(B_h\cap A\cap\{X_t=v\})&\le 2M_v^2 h^2\mathbb P(A).
\end{aligned}
$$

We recover the [local times](../NonlinearVRJP/Construction/LiveWeight.lean#L46) from rational observations. On the completed space we choose [versions of the conditional probabilities](../NonlinearVRJP/Construction/LiveTransition.lean#L55) and combine the estimates over the countable vertex set. Dividing by $h$ and taking the right limit, we obtain $W$ and $0$, respectively.

### Non-explosion

For [Proposition 2.2](../paper/main.tex#L316), let $b_k$ be the [maximum](../NonlinearVRJP/Localisation/RecordBoundary.lean#L55) of $w(\ell_v)$ over all vertices at distance $k+1$ from $\rho$. Write $T_k$ for the first visit to this set, with $T_k=\infty$ if the process never visits it. For each $T>0$ we bound the expected sum

$$
\mathbb E\left[\sum_{k\ge0}\frac{\mathbf 1_{\{T_k\le T\}}}{b_k}\right]\le dT.
$$

We sum over jump numbers. On a first visit to a new boundary, the rate towards the new vertex is still its initial weight. By [compensation on a fixed edge](../NonlinearVRJP/Localisation/RecordEdge.lean#L60), we bound its expected contribution by the expected length of the holding interval before $T$. Summing over the neighbours and then over the holding intervals, we prove [almost sure summability](../NonlinearVRJP/Localisation/RecordNonExplosion.lean#L47).

On a path with bounded jump times, we exclude finite range by summing the independent exponential clocks on each edge. Every path of infinite range must visit all boundaries. By the [divergence assumption](../NonlinearVRJP/Localisation/RecordPath.lean#L136), the sum is then infinite for every integer $T$ above the explosion time. Taking the countable union over $T$, we prove [non-explosion](../NonlinearVRJP/Localisation/RecordNonExplosion.lean#L153).

### Counting first visits

Let $d$ bound the degrees, let $c$ and $I$ be lower and upper bounds on the initial local times, and put $b=(d+1)^2$. We take $A=bd$ and $M=I+A/w(c)$. Write $H_N$ for the expected number of vertices visited by jump $N$.

* At first entry into the ball of radius one about $v$, we inspect the local times within distance two. This event depends only on clocks based outside the smaller ball. See `exists_measurable_first_star`.
* When all these local times are at most $M$, we impose conditions on the unused clocks of the smaller ball. With probability at least $p>0$, uniform in $v$, the walk remains in the ball. We can enter at a neighbour of $v$. See `exists_entryEvent_probability` and `confinement_of_entryEvent`. On any path, at most $b$ vertices can be centres of eventual confinement.
* If the bound fails, we have already visited some $y$ at distance at most two from $v$ with a first outgoing clock above $A$. Each $y$ can be counted at most $b$ times. Whether we reach $y$ by jump $N$ is independent of the clocks based at $y$. See `first_star_cover`, `exists_measurable_visit` and `prob_inter_badVertex_le`.

Let $H_N(k)$ be the expected number of distinct vertices visited by jump $N$ at distance at least $2k$ from $\rho$. We write $\delta=d e^{-A}$. Counting first visits, we obtain $H_N(0)\le 1+b/p+b\delta H_N(0)$. Since $b\delta<1$, we have a bound uniform in $N$. For a successful confinement at distance at least $2k+2$, the path must already have visited some vertex at distance $2k$ by jump $N$. Counting only such centres in [the same argument](../NonlinearVRJP/Localisation/GeometricCounting.lean#L124), we obtain

$$
H_N(k+1)\le \frac bp\big(H_N(k)-H_N(k+1)\big)+ b\delta H_N(k).
$$

Iterating and letting $N$ tend to infinity, we obtain a bound $C\theta^k$ with $\theta<1$. For small $k$ we also have a uniform positive probability of staying within distance one of $\rho$. Combining these estimates, we prove [Theorem 3.1](../NonlinearVRJP/Provider/GeometricRange.lean#L232) with no multiplicative constant. We then prove [Theorem 1.2(a)](../NonlinearVRJP/Provider/FiniteRange.lean#L47).

### Occupation of a cut-set

For [Proposition 3.3](../paper/main.tex#L479), write $U$ for the increase of the cut-set local time and $R_N(a)$ for the probability of entry by jump $N$ with $U>a$ at entry. At each vertex of the cut-set we fix one neighbour in the upper set. Up to the first entry the rate of jumping to that neighbour is at least $w(\ell_*)$. By [jump compensation](../NonlinearVRJP/Localisation/CutStep.lean#L94) on each holding interval, we bound the expected time spent in the cut-set with $a<U\le b$. Summing over vertices and jumps, we obtain

$$
(1+w(\ell_*)(b-a))R_N(b)\le R_N(a).
$$

Taking equal subdivisions of $[0,u]$, we prove the [exponential bound](../NonlinearVRJP/Localisation/CutTail.lean#L162). We let $N$ tend to infinity and divide by the [positive probability of entry](../NonlinearVRJP/Localisation/CutPositive.lean#L100). We identify the [first entry in continuous time](../NonlinearVRJP/Localisation/CutLocalTime.lean#L74) with the corresponding jump.

## Theorem 1.2(b): localisation (lines 140–148)

| Node | Lines | Needs | Status |
| --- | --- | --- | --- |
| Prop 4.1, Raimond–Tarrès non-convergence | 612–658 | | Proved for $\Psi=0$ with an adapted initial value and continuous predictable quadratic variation. We verify these conditions in both applications. |
| Prop 4.2, Poisson equation and semigroup integral | 664–814 | contraction and maximum principle | Proved for every finite irreducible generator |
| Prop A.1, weighted directed matrix-tree theorem | 2349–2357 | | `P` |
| Prop 5.1(a), martingale and predictable quadratic variation | 882–924 | conditional jump law | `P` for the explicit solution |
| Prop 5.1(b), drift integral | 888–893, 925–934 | derivatives of the explicit Poisson solution | `P` for the explicit solution |
| Prop 5.2, decomposition of `R_i − R_j` | 942–959 | occupation formula, explicit Poisson solution | `P` for the explicit solution |
| Prop 5.3, tree and forest formulas | 982–995 | A.1 | `P` |
| Lemmas 5.4 and 5.6, bounds on κ | 996–1067, 1291–1373 | maximum principle and differentiation of the Dirichlet solution | `P` |
| Props 5.5 and 5.7, pairs at distances one and two | 1068–1290, 1374–1598 | 4.1, 5.1, 5.2, 5.4, 5.6 | `P` |
| Prop 5.9, `L(i)/L(𝒩_i)` bounded below | 1623–1732 | clock averages and the first scaling inequality | `P` |
| Lemma 5.10(a)–(d), crossings and comparisons within each cluster | 1739–1806 | 5.9, clock averages and weight scaling | `P` |
| Prop 5.11, comparison between distinct clusters | 1810–2111 | 5.9, crossing limits and return counts | `P` |
| Theorem 5.8, finite graph | 1605–2167 | 5.5, 5.7, 5.10, 5.11 | `P` |
| **Theorem 1.2(b)** | 140–148, 2172–2183 | pair exclusions, 1.2(a) | `P` for real $\beta>1$ |

### Poisson equation and the two pair estimates

For the finite graph let $r_v=w(z_v)$, where $z_v$ is the local time at $v$, and put $W=\sum_v r_v$. In [Identities.lean](../NonlinearVRJP/Poisson/Identities.lean) we prove $HQ=QH=I-\Pi$ and $Q\mathbf 1=0$ for the explicit formula in Proposition 4.2. We also verify $\pi Q=0$. For a general finite irreducible generator $H$, we prove [strict positivity](../NonlinearVRJP/Poisson/Transition.lean#L133) of $e^H$ and choose $m>0$ with $e^H\ge m\Pi$ entrywise. Using the row sums, we bound the operator norm of $e^H-m\Pi$ by $1-m$. Iterating, we prove [exponential convergence](../NonlinearVRJP/Poisson/Semigroup.lean#L97). Integrating the derivative of $e^{tH}$, we verify both Poisson equations. By the [maximum principle](../NonlinearVRJP/Poisson/DirichletInverse.lean) we can invert the reduced generator. Solving the reduced system for the differences $Q_{jj}-Q_{ij}$ and using $\pi Q=0$, we obtain [the entry formula and its identification for the VRJP](../NonlinearVRJP/Poisson/PoissonIntegral.lean#L47).

For fixed vertices $i,j$ we divide the difference of the two Dirichlet solutions in lines 877–878 by $W$. Writing $u$ for the resulting function, we have

$$
r_k(Hu)_k=\mathbf 1_{\{k=j\}}-\mathbf 1_{\{k=i\}},
\quad
\kappa_{i,j,h}(k,z)=W(u_k-u_h).
$$

By the maximum principle the maximum is attained at $i$ and the minimum at $j$. For adjacent vertices we bound the difference at the endpoints using the equation at $i$. At distance two we compare both endpoints with a common neighbour. To estimate the derivative with respect to $z_k$, we vary only $r_k$. Applying the maximum principle to the difference of the two solutions off $k$, we control the change of $u_k-u_h$. We then pass to the derivative, including the right derivative at the lower endpoint. This proof of Lemmas 5.4 and 5.6 is independent of Proposition 5.3.

For Proposition 5.1(a), we condition on the jump history. In [SignedCompensation.lean](../NonlinearVRJP/Construction/SignedCompensation.lean#L43) we integrate a function of the history, the next jump time and the traversed edge against the conditional jump law. We replace this expectation by the integral up to the next jump with the appropriate rate. In [PairCompensation.lean](../NonlinearVRJP/Poisson/PairCompensation.lean#L51) we sum over the directed edges. For each holding interval we prove that the expected increments vanish when tested against any event observable at the earlier time.

In [Martingale.lean](../NonlinearVRJP/Poisson/Martingale.lean#L96) we sum up to the $n$th jump. By non-explosion and the deterministic bounds on compact time intervals, we can let $n$ tend to infinity. In the completed right-continuous filtration of the position we prove the martingale property of both $M_{ij}$ and

$$
M_{ij}(t)^2-\int_0^t\Lambda_{ij}(u)\,du.
$$

We choose a continuous nondecreasing predictable version of the integral, starting at zero. Outside one null set the formula for its increments holds for all pairs of times.

Along a path we integrate the spatial part of the generator by changing variables on each holding interval. In [Decomposition.lean](../NonlinearVRJP/Poisson/Decomposition.lean) we prove the identity in Proposition 5.2 and the drift formula in Proposition 5.1(b). In [PairLimit.lean](../NonlinearVRJP/Poisson/PairLimit.lean) we prove the limit in lines 1091–1105 and 1415–1421 on the respective events.

In [SeparatedTail.lean](../NonlinearVRJP/Poisson/SeparatedTail.lean#L120) we prove both estimates on a single event of probability one. On the event in Proposition 5.5 we take $p=3$. On the event in Proposition 5.7, including separation of the vertices of infinite local time, we take $p=2$. For each pair on the corresponding event there are positive constants $b,B$, possibly depending on the path, such that for all sufficiently large $t$ we have

$$
b\int_{t+\sum_v\ell_v}^{\infty}\frac{du}{w(u)^p}
\le \int_t^\infty \Lambda_{ij}(u)\,du
\le B\int_{t+\sum_v\ell_v}^{\infty}\frac{du}{w(u)^p}.
$$

At distance two we first bound the [integrated exit rate](../NonlinearVRJP/Poisson/ExitIntegral.lean#L35) by a constant times $1+t$. We apply the strong law to the exponential clocks at jump times and interpolate on each holding interval. Using this bound on [successive intervals](../NonlinearVRJP/Poisson/LinearIntegral.lean#L31) with endpoints $u$ and $2u$, we prove integrability and the upper estimate. For the lower estimate we integrate over the times spent at $i$. In [PairBracket.lean](../NonlinearVRJP/Poisson/PairBracket.lean#L77) we prove the existence of the finite limit of the predictable bracket on each event and verify both bracket estimates of Proposition 4.1.

### Estimates for the non-convergence argument

For $p=2,3$ write $R_p(t)$ for the integral of $w^{-p}$ from $t+\sum_v\ell_v$ to infinity. In [TimeChange.lean](../NonlinearVRJP/Poisson/TimeChange.lean) we choose $\sigma_p(t)$ by the equality $R_p(\sigma_p(t))=R_p(t+1)/(t+2)$. Taking the maximum of the two functions, we obtain a single continuous nondecreasing time change $\tau$ with $\tau(t)\ge t+1$. In [TailTime.lean](../NonlinearVRJP/Poisson/TailTime.lean) we prove the estimates in Proposition 4.1(ii) and (iii) for the integrals of $\Lambda_{ij}$.

Write $r_k(t)=w(L(k,t))$ and $U(t)=w(t+\sum_v\ell_v)$. At vertices of infinite local time we apply Proposition 5.11. At the remaining vertices the weights are bounded. In [WeightGrowth.lean](../NonlinearVRJP/Poisson/WeightGrowth.lean) we prove that for all sufficiently large $t$ and all $u\ge t$,

$$
\frac{r_k(u)}{r_k(t)}\le C_k\frac{U(u)}{U(t)}.
$$

Using the occupation formula, we integrate the derivative of $-1/w$ with respect to local time at each vertex. In [PairVariation.lean](../NonlinearVRJP/Poisson/PairVariation.lean) we prove that the total variation of $A_{ij}$ on $(t,\infty)$ is $o(\sqrt{R_p(t)})$ on the respective events. For every $s\ge t$ we bound the absolute jump of $M_{ij}$ by $1/(r_i(t)r_j(t))$ at distance one and by $2/(w(\ell_*)\min(r_i(t),r_j(t)))$ at distance two. The squares of these bounds are $o(R_p(t))$. In [JumpStopping.lean](../NonlinearVRJP/Poisson/JumpStopping.lean#L110) we prove the conditional second moment inequalities for stopping times in the filtration of Proposition 5.1. We work with the original process at distance two.

In [PairConditions.lean](../NonlinearVRJP/Poisson/PairConditions.lean#L84) we verify all the hypotheses together for $\Psi=0$. We take $Z=M_{ij}+A_{ij}-\varrho_{ij}$, where $\varrho_{ij}$ is the deterministic limit in lines 1091–1105. We prove that $Z$ converges to zero on each of the two events. For both pairs the predictable quadratic variation is continuous. We can take the [localising times](../NonlinearVRJP/Poisson/ZeroDrift.lean#L76) equal to infinity.

### Non-convergence for the two pair events

We prove the case of [Proposition 4.1](../paper/main.tex#L612) needed here. Let $M$ be a locally square-integrable martingale with continuous predictable quadratic variation $B$. Let $R$ be the adapted càdlàg process of finite variation. For each $\mathcal F_0$-measurable $z$ we exclude convergence of $M+R$ to $z$ on $\Gamma$. Fix $s<T$ and write $a$ for a positive integer multiple of $\alpha(s)$.

We first restrict to $\{\mathbb P(\Gamma\mid\mathcal F_s)>0\}$. For a fixed finite stopping time $S\ge s$, we replace $S$ by infinity outside $\{q<(\Delta M_S)^2\le N\}$, where $q$ is rational and $N$ is a positive integer. Applying condition (v) and taking a countable union, we obtain the [bound on the stopped jump](../NonlinearVRJP/Nonconvergence/StoppedJump.lean#L147) almost surely on this set. For each event of positive probability observable at $s$, we [choose a localising time](../NonlinearVRJP/Nonconvergence/Localization.lean#L30) for $M$ and $M^2-B$ so that the probability of stopping before $T$ is arbitrarily small relative to that of the event. We work with these stopped processes below.

We [stop](../NonlinearVRJP/Nonconvergence/Exit.lean) at the first crossing of an upper bound $Ca^2$ by $B-B_s$, or at $T$ if earlier. Write $X$ for the resulting increment of $M$. We write $Y$ for the increment when we also stop at the first exit from the interval of radius $Ka$ about $M_s$. By [approximation of bounded stopping times](../NonlinearVRJP/Nonconvergence/OptionalApproximation.lean#L120) and uniform integrability, we prove optional sampling. We then obtain [the same integral](../NonlinearVRJP/Nonconvergence/Optional.lean#L133) for $XY$, $Y^2$ and the earlier bracket increment on every event observable at $s$.

We [compare these moments](../NonlinearVRJP/Nonconvergence/Moment.lean) after truncating the predictor $z-M_s-R_s$. On each such event where $\varsigma_s\le a^2$, we prove a [uniform lower bound](../NonlinearVRJP/Nonconvergence/Estimate.lean#L45) on the conditional probability that either the bracket increment lies outside the prescribed bounds or the prediction error exceeds a fixed multiple of $a$. On an event of convergence we prove the opposite bounds at [sufficiently late integer times](../NonlinearVRJP/Nonconvergence/Tail.lean). By [Lévy's upward theorem](../NonlinearVRJP/Nonconvergence/Density.lean), such an event has probability zero. We [apply this argument](../NonlinearVRJP/Nonconvergence/Exclusion.lean#L30) for each of a countable family of upper and lower bounds.

### Local time comparisons

We proved `exists_neighbour_localTime_lower_bound` directly from the clocks. Up to the next doubling of the local time at a vertex, we bound the incoming rate by using twice the current local time at the vertex. The number of departures through the next jump is at most one plus the number of arrivals so far. Using the strong law for every clock sequence, we bound the integrated outgoing rate in `eventually_outgoingRate_le`. Applying the first scaling condition at a neighbour of maximal local time and summing over successive doublings of the neighbourhood sum in `weighted_increments_le`, we rule out a sufficiently small local time ratio at any vertex of infinite local time.

We separately check the argument from [Claim 1](../paper/main.tex#L1641) onwards. Summing over both indices and applying the Borel–Cantelli lemma, we rule out all but finitely many violations of the increment bound. By induction on $k$, we prove [Claim 2](../NonlinearVRJP/Localisation/RatioRecursion.lean#L179) for all sufficiently large $n$ almost surely on the exceptional event. Applying [Lemma B.4](../NonlinearVRJP/Localisation/RatioRecursion.lean#L201) with $p=2$ to the ratios, we bound the local time at the successive levels. We thereby [exclude the exceptional event](../NonlinearVRJP/Localisation/RatioRecursion.lean#L282) from Claim 1 alone. In the proof of Theorem 5.8 we follow the direct argument above. After proving uniqueness we recover [Claim 1](../NonlinearVRJP/Localisation/RatioClaims.lean#L144) for every positive threshold.

We extend the local time comparison to real times in `eventually_mul_sum_localTime_le`. By comparison along paths in each cluster we obtain the uniform lower bound of Lemma 5.10(b). Using the crossing limits at neighbouring vertices of finite local time, we prove the real-time bounds in part (c). Applying the second scaling condition, we prove part (d). For Proposition 5.11 we compare any two nonempty subsets of the vertices of infinite local time.

Fix a partition of these vertices into two nonempty sets. If some edge joins the two sets, we apply Proposition 5.9. Otherwise, we count the jumps from the first set to the common neighbours of the two sets. Write $F(n)$ for the number of these jumps among the first $n$ jumps. Eventually, over every interval, the number of jumps in the reverse direction differs from the number of forward jumps by at most one.

Starting at jump $m$, we stop when $F(n)$ first reaches $K F(m)$. By the crossing limits, until this jump the local time at each departure vertex is at most a constant times $K F(m)$. If the sum of local times at the neighbours of each common neighbour were sufficiently large compared with $F(m)$, we could bound the number of returns by a constant times $F(m)$ independently of $K$. For large $K$ this contradicts the preceding count. Thus we can compare some pair of vertices across each partition. By finiteness we can compare all pairs simultaneously. Finally we pass from jump times to all sufficiently large real times.

Using conservation of local times over the finite range, we obtain a positive lower bound on the asymptotic proportion of time spent at each vertex of infinite local time. On a finite graph we apply the lower scaling condition to the relative weights. In `ae_unique_or_pair` we prove that failure of uniqueness requires one of the events in Propositions 5.5 and 5.7.

### Restriction to finite balls

In [InducedPath.lean](../NonlinearVRJP/Localisation/InducedPath.lean) we restrict the same clock array to an induced subgraph. If the original path stays in the subgraph, the unique minimising neighbour remains available at every jump. We prove equality of all jump times, visited vertices and local times on the subgraph. By finite range, almost surely the path stays in every sufficiently large ball centred at the initial vertex. In [BallTransfer.lean](../NonlinearVRJP/Localisation/BallTransfer.lean#L121) we prove that failure of the conclusions of Theorem 1.2(b) requires a pair event in each such ball, outside a single null set.

In [ClockCompletion.lean](../NonlinearVRJP/Construction/ClockCompletion.lean#L31) we retain independence and the marginal laws on completing the probability space. We can therefore start with the original clock array in Theorem 1.2(b). In [Nonconvergence.lean](../NonlinearVRJP/Localisation/Nonconvergence.lean#L126) we exclude the two pair events simultaneously on all finite balls. We conclude that almost surely there is exactly one vertex of infinite local time, that each neighbour is visited infinitely often and that each more distant vertex is visited only finitely often.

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

## Quantitative averaging

For [Lemma 6.1](../NonlinearVRJP/Analysis/QuantitativeAveraging.lean#L35) we prove a [uniform second moment bound](../NonlinearVRJP/Analysis/QuantitativeMax.lean#L126) for the transformed differences using Doob's maximal inequality. By conservation of total local time and the mean value theorem, we control the deviations from the ODE. Using the Lipschitz bound for the invariant probabilities, we then bound the [integrated differences](../NonlinearVRJP/Analysis/QuantitativeResidual.lean#L80) between the occupation indicators and the invariant probabilities. For each observable we integrate by parts along the rescaled path. We take the supremum of the squared error over $[0,T]$ and use continuity to check measurability on a countable dense set. We obtain the rate $n^{-(\alpha+1)}$ uniformly in the clock array.

Taking the indicator of a single vertex in Lemma 6.1, we [identify the centred occupation integral](../NonlinearVRJP/Analysis/QuantitativeAveraging.lean#L79) with the error in the integral equation of [line 2239](../paper/main.tex#L2239). For [line 2241](../paper/main.tex#L2241) we bound these errors simultaneously at all vertices before applying Grönwall’s inequality. We prove [integrability and the same second moment rate](../NonlinearVRJP/Analysis/QuantitativeLLN.lean#L84) for the maximum deviation from the solution of the ODE.

## Fluctuations on a finite graph

We write $r_n=n^{(\alpha+1)/2}$ for the fluctuation scale, $x_n(t)$ for the vector of rescaled local times and $Z_n(t)$ for the transformed differences in [line 2251](../paper/main.tex#L2251). We take the norm of a vector to be the maximum absolute value of its entries. All bounds below hold on a fixed interval $[0,T]$.

### Approximation and covariation

Using the [reciprocal weight integrals](../NonlinearVRJP/Analysis/PowerOccupation.lean#L56), we express $Z_n$ in terms of the martingales in Proposition 5.1. We evaluate these martingales at time $nt$ and multiply them by $r_n n^{\alpha-1}$. We denote the resulting vector by $M_n$. On the box of possible rescaled local times, we bound the [Poisson solution, its derivative and the bracket rate](../NonlinearVRJP/Analysis/PowerPotential.lean#L144) at the original scale by constant multiples of $n^{-2\alpha}$, $n^{-2\alpha-1}$ and $n^{-3\alpha}$, respectively. We obtain

```math
\sup_{0\le t\le T}\|Z_n(t)-M_n(t)\|\le C_T/r_n.
```

By continuity of $Z_n$, we bound every jump of $M_n$ by $2C_T/r_n$. We compute the predictable quadratic covariations by [polarisation](../NonlinearVRJP/Analysis/Polarization.lean#L42) and [change of variables](../NonlinearVRJP/Analysis/BracketRescaling.lean#L34). In [the averaging argument](../NonlinearVRJP/Analysis/OccupationLimit.lean#L83) we divide the time interval into short intervals. On each one, we replace the weight by its value along the ODE at the left endpoint. Using the law of large numbers, we then compare the two increments of each local time. We sum over vertices and apply the [resistance identity](../NonlinearVRJP/Analysis/Resistance.lean#L169). We prove [the approximation, jump estimate and convergence of the predictable covariations](../NonlinearVRJP/Analysis/FluctuationBracket.lean#L117) for the same family of martingales.

### Recovery of local time fluctuations

We prove [the Taylor estimate](../NonlinearVRJP/Analysis/FluctuationRecovery.lean#L116) and also use the fact that the sum of the deviations $x_n(t)-y(t)$ is zero. Comparing two vertices at which the deviations have opposite signs, we obtain

```math
r_n\|x_n(t)-y(t)\|\le D_T\|Z_n(t)\|.
```

For the norm $E_n(t)$ of the error in [line 2306](../paper/main.tex#L2306), we prove the [pathwise bound](../NonlinearVRJP/Analysis/FluctuationPaths.lean#L83)

```math
r_n E_n(t)\le B_T\|Z_n(t)\|^2.
```

By the [maximal inequality](../NonlinearVRJP/Analysis/BracketMaximal.lean#L139) and the bracket bound, for every vertex $i$ and $L>0$ we have

```math
\mathbb P\left(\sup_{0\le t\le T}|Z_{n,i}(t)|>C_T/r_n+L\right)\le C_T/L^2.
```

We first choose $L$ large and then let $n$ tend to infinity. Taking a union over the finite vertex set, we prove [uniform convergence of the recovery error in probability](../NonlinearVRJP/Analysis/LocalTimeRecovery.lean#L32). We prove the quantitative bound of Lemma 6.1 separately.

### Finite-dimensional convergence

We prove directly the part of [Rebolledo, Proposition II.1, cited in line 2289](../paper/main.tex#L2289) that we need for the walk. For observation times $t_i$ and real coefficients $w_i$, we consider the [stopped sum](../NonlinearVRJP/Limit/Projection.lean#L113) $Y(t)=\sum_i w_i M_{n,i}(t\wedge t_i)$. We write $A$ for its predictable quadratic variation. Using the two martingales $Y$ and $Y^2-A$, we cancel the terms of first and second order in the [Taylor expansion](../NonlinearVRJP/Limit/Exponential.lean) of $\exp(\mathrm iY+A/2)$. On sufficiently short deterministic intervals, both increments are uniformly small. We choose the interval length separately for each $n$. Summing the [bounds for the remainders](../NonlinearVRJP/Limit/Characteristic.lean#L225), we prove convergence of the characteristic function at every frequency.

We prove that the [covariance matrix is positive semidefinite](../NonlinearVRJP/Limit/GaussianExistence.lean#L30) and construct the joint Gaussian law, allowing singular matrices. Using Lévy’s continuity theorem, we obtain the [joint limit](../NonlinearVRJP/Limit/LocalTime.lean#L46) at all the prescribed times.

### Tightness and convergence on path space

For a single martingale $M$ and $h=t-s$, we prove a [fourth moment bound](../NonlinearVRJP/Limit/FourthMoment.lean#L133) with $K$ independent of $n$,

$$
\mathbb E[(M(t)-M(s))^4]\le 8K^2 h^2+12(K/r_n)^2Kh.
$$

We apply a maximal inequality on overlapping intervals and [bound the oscillations](../NonlinearVRJP/Limit/MartingaleModulus.lean#L61). For large $n$ we transfer this bound to the transformed paths $Z_n$ by uniform approximation. For the finitely many remaining scales we apply the Lipschitz estimate. By [Arzelà–Ascoli](../NonlinearVRJP/Limit/Tight.lean#L70) we obtain tightness. Using [Prokhorov’s theorem and uniqueness of the finite-dimensional distributions](../NonlinearVRJP/Limit/PathLimit.lean#L71), we prove convergence in law on continuous paths with the uniform topology.

We verify continuity of the path transformation in [line 166](../paper/main.tex#L166). Using [Slutsky’s theorem](../NonlinearVRJP/Limit/PathRecovery.lean#L57) and the uniform recovery estimate, we obtain the local time limit. We prove continuity of the inclusion into [Skorokhod space](../NonlinearVRJP/Limit/Skorokhod.lean#L120) by taking the identity time change. See [Billingsley, 1999, cited in line 2307](../paper/main.tex#L2307). We combine these arguments [on the original clock space](../NonlinearVRJP/Provider/Fluctuations.lean#L37).

### Equal initial local times

We compute the [covariance integral](../NonlinearVRJP/Analysis/Resistance.lean#L125). By rescaling a positive-time Gaussian sample, we construct a [centred Gaussian field pinned at the starting vertex](../NonlinearVRJP/Limit/FieldExistence.lean#L32) with the resistance covariance in line 173. We prove the [fixed-time convergence](../NonlinearVRJP/Limit/EqualLocalTime.lean#L73) for this field.

Let $L$ be the graph Laplacian with the row and column of the starting vertex $\rho$ removed. Let $C$ be the covariance matrix in line 173 on the remaining vertices. By the unit current equations, we prove [$LC=I$](../NonlinearVRJP/Limit/FieldGreen.lean#L46). For a vector $x$ on the remaining vertices, write $z$ for its extension by zero at $\rho$. We verify the [energy identity](../NonlinearVRJP/Limit/FieldGreen.lean#L104),

$$
x^\mathsf{T} C^{-1}x=\sum_{\{i,j\}\in E}(z_i-z_j)^2.
$$

We express a nonsingular Gaussian vector as an [invertible linear image](../NonlinearVRJP/Limit/GaussianLinear.lean#L45) of independent standard normal variables. By [change of variables](../NonlinearVRJP/Limit/GaussianDensity.lean#L32), we obtain the [density in line 171](../NonlinearVRJP/Limit/FieldDensity.lean#L41) for the unit conductances of Corollary 1.4. Comparing the total masses, we prove [uniqueness of the pinned law](../NonlinearVRJP/Limit/PinnedLaw.lean#L45). We then verify the [convergence in distribution](../NonlinearVRJP/Provider/GaussianField.lean#L34) for every realisation of the field with this density. The statement concerns each fixed time separately.

## Auxiliary results

For [Proposition A.1](../paper/main.tex#L2349), cited from Tutte (1984), Sections VI.5–VI.6, we expand each non-root row of the [outgoing Laplacian](../NonlinearVRJP/Appendix/ForestExpansion.lean) over its outgoing edges. Each summand corresponds to a parent map. If a vertex cannot reach the roots, we prove that the [determinant vanishes](../NonlinearVRJP/Appendix/ParentMatrix.lean). Otherwise, ordering the vertices by distance to the roots, we have a triangular matrix with diagonal one. Moving each [replacement row](../NonlinearVRJP/Appendix/RootRows.lean) along its path to a root, we count the two possible orders with opposite signs. For [Proposition 5.3](../NonlinearVRJP/Poisson/ForestWeight.lean), we take the edge weight to be the jump rate at the destination and group the factors by destination.

For [Lemma B.3](../paper/main.tex#L2395), we compute the [mean](../NonlinearVRJP/Appendix/WeightedSeries.lean#L130) by partitioning the positive half-line at the successive arrival times. Let $T_n$ be the sum of the first $n$ rate-one waiting times and $S_n$ the weighted sum in the lemma. For $y<w_*$ we put

$$
F(t)=\exp\left(\int_t^\infty \frac{y}{w(c+u/\lambda)-y}\,\mathrm du\right).
$$

Integrating over one independent pair of waiting time and mark, we prove the [identity](../NonlinearVRJP/Appendix/SeriesMGFIteration.lean) $\mathbb E[e^{yS_n}F(T_n)]=F(0)$. We have $F(T_n)\to1$ almost surely and $F$ is bounded above and away from zero. By Fatou's lemma and dominated convergence, we obtain the [exponential moment](../NonlinearVRJP/Appendix/WeightedSeriesMoment.lean#L29).

For [Lemma B.1](../NonlinearVRJP/Appendix/BlockExponential.lean) we integrate the differential equation for the upper right block. For [Lemma B.5](../NonlinearVRJP/Appendix/Stieltjes.lean) we integrate the measures of the superlevel sets. For [Lemma B.7](../NonlinearVRJP/Appendix/Chernoff.lean), we work first up to a deterministic time and pass to the limit on the events $\{L\le n\}$. In both inequalities we may take $c=\min\{(1-\log 2)/2,2\log 2-1\}$.
