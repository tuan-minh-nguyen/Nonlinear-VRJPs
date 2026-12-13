# Claims inventory

Current source: `source/main.tex`. The 32 numbered environments give 35 entries when Lemma 5.10(a)–(d) is split. External restatements receive `E` ids; the paper’s own proved results receive `R` ids. This inventory does not itself confer proof status.

| id | location | statement (exact paraphrase) | paper proof | depends on | role |
| --- | --- | --- | --- | --- | --- |
| R1 | Theorem 1.2, 139–152 | Finite range and unique infinite-local-time vertex/localisation | given | R6, R14, R16–R18, R21–R25 | main |
| R2 | Theorem 1.3, 165–171 | ODE well-posedness, uniform LLN and Gaussian fluctuations | given | R26 and Section 6 assertions | main |
| R3 | Corollary 1.4, 177–182 | Equal-initial-time pinned-field limit and variance formula | given | R2 | main |
| R4 | Proposition 2.1, 280–283 | Exponential-clock construction has càdlàg nearest-neighbour paths and VRJP rates | given | R31, R5 | step |
| R5 | Proposition 2.2, 325–332 | Non-explosion under the spherical-maximum boundary-sum criterion | given | clock construction | step |
| R6 | Theorem 3.1, 388–396 | Geometric hitting bound and almost-sure finite range | given | R7, R8 | step |
| R7 | Proposition 3.2, 402–409 | Uniform positive probability of confinement to a radius-one ball | given | R28 | step |
| R8 | Proposition 3.3, 481–493 | Conditional exponential tail for cut-set occupation before upper entry | given | construction | step |
| E1 | Proposition 4.1, 621–667 | Raimond–Tarrès non-convergence theorem for semimartingales | citation only | external RT2023 | external |
| R9 | Proposition 4.2, 691–701 | Explicit entries and diagonal of the Poisson-equation solution | given | R27, E3 | step |
| R10 | Proposition 5.1, 891–901 | Martingale, predictable bracket and explicit drift | given | R9 and Dynkin/carré-du-champ | step |
| R11 | Proposition 5.2, 951–954 | Decomposition of reciprocal-weight integral differences | given | R9, R10 | step |
| R12 | Proposition 5.3, 991–996 | Reduced-generator determinant and cofactor forest formulas | given | E2 | step |
| R13 | Lemma 5.4, 1005–1014 | Adjacent-vertex κ and derivative bounds | given | R12 | step |
| R14 | Proposition 5.5, 1077–1079 | Adjacent minimum relative weight has zero liminf | given | R10, R13, E1 | step |
| R15 | Lemma 5.6, 1300–1313 | Distance-two κ, neighbour-sum and derivative bounds | given | R12 | step |
| R16 | Proposition 5.7, 1383–1391 | Distance-two positive-occupation/separation event has probability zero | given | R10, R15, E1 | step |
| R17 | Theorem 5.8, 1614–1616 | Finite graph has exactly one infinite-local-time vertex | given | R14, R16, R22, R25 | step |
| R18 | Proposition 5.9, 1632–1635 | Uniform positive lower bound on centre/neighbour local-time ratios | given | R19, R20, R29 | step |
| R19 | Claim 1, 1650–1655 | Exponential tail for large increments between stopping times | given | stochastic coupling and Chernoff | step |
| R20 | Claim 2, 1702–1704 | Almost-sure eventual local-time-ratio recursion | given | R19, R29 | step |
| R21 | Lemma 5.10(a), 1748–1750 | Finite crossings between vertices with finite total local time | given | local-martingale convergence | step |
| R22 | Lemma 5.10(b), 1751–1752 | Clusters are distance two apart and each vertex keeps positive cluster fraction | given | R18, R21 | step |
| R23 | Lemma 5.10(c), 1753–1756 | Arrivals at a finite-local-time neighbour are comparable to cluster local time | given | R22 and local-martingale strong law | step |
| R24 | Lemma 5.10(d), 1757–1760 | Adjacent reinforcement-weight sums are comparable to cluster total weight | given | R22, lower regularity | step |
| R25 | Proposition 5.11, 1819–1821 | Smallest/largest cluster local-time ratio has positive liminf | given | R18, R22–R24, R30, R32 | step |
| R26 | Lemma 6.1, 2214–2218 | Quadratic averaging bound of order n^{-(α+1)} | given | R9 and Dynkin/carré-du-champ | step |
| E2 | Proposition A.1, 2367–2373 | Weighted directed matrix-tree determinant and cofactor formulas | citation only | external Tutte | external |
| R27 | Lemma B.1, 2380–2386 | Exponential of block upper-triangular matrices and special case | given | FTC/Duhamel | step |
| E3 | Lemma B.2, 2398–2404 | Rank-one determinant and Sherman–Morrison inverse formulas | citation only | external Hager | external |
| R28 | Lemma B.3, 2413–2416 | Convergence, mean and exponential moment of weighted exponential series | given | external Last–Penrose | step |
| R29 | Lemma B.4, 2449–2460 | Polynomial decay for a recursive sequence | given | elementary recursion | step |
| R30 | Lemma B.5, 2492–2501 | Stieltjes integral estimate | given | integration by parts | step |
| R31 | Lemma B.6, 2535–2540 | Independent residual exponential clocks after a race | given | exponential memorylessness | step |
| R32 | Lemma B.7, 2559–2570 | Conditional Chernoff bounds at finite stopping times | given | exponential supermartingale/optional sampling | step |

## Principal proof strategies

- **R1:** prove finite range using geometric trapping, then reduce to a finite graph and exclude adjacent and distance-two pairs of vertices with infinite local time.
- **R2:** identify the ODE from averaged jump rates, prove local-time convergence, identify predictable covariations through effective resistances, apply a martingale functional CLT, and recover local-time fluctuations using the reciprocal-weight transform.
- **R3:** use the affine solution for equal initial data and resistance scaling, then evaluate the covariance integral as a pinned gradient Gaussian free field.

## Unnumbered assertions

The following Section 6 proof-critical components were checked separately from the 35 numbered entries. A valid alternative proof is distinguished from an actual unproduced logical premise.

| id | location | statement (exact paraphrase) | paper proof | depends on | role |
| --- | --- | --- | --- | --- | --- |
| U1 | 2210 | Rescaled generator formula | given | compensated-potential instances; no generic test-function wrapper | step |
| U2 | 2250–2251 (`gff:odeapprox`) | Second-moment ODE-residual estimate | given | R26, Grönwall | step |
| U3 | 2256–2258 (`gff:llnrate`) | Uniform second-moment local-time bound of order $n^{-(\alpha+1)}$ | given | U2, Grönwall/Markov | step |
| U4 | 2260–2280 | Transform, occupation, Poisson and Dynkin approximation identities | given | R9 and compact-box estimates | step |
| U5 | 2281–2286, 2305–2306 | Predictable covariation and negligible-jump bounds | given | U4 and polarisation | step |
| U6 | 2288–2299 | Averaged bracket equals resistance-normalized covariance | given | generator product/polarisation; standalone energy form optional | step |
| U7 | 2300–2304 | Uniform-in-probability covariation-limit identity | given | U2, U6 and occupation averaging | step |
| U8 | 2307–2310 | Finite-dimensional and functional Gaussian convergence | given | U5, U7, Rebolledo/Cramér–Wold or direct characteristic functions | step |
| U9 | 2313–2325 | Taylor recovery and weighted-mean centring for local-time fluctuations | given | ODE residuals and mass conservation | step |
| U10 | 173–176 | Unit-conductance pinned-field density and resistance covariance | given | reduced Laplacian inverse/Gaussian change of variables | step |
| U11 | 2329–2339 | Equal-initial ODE, resistance scaling and covariance-integral evaluation | given | U10, conservation and Gaussian symmetry | step |
