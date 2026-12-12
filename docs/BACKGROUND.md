# Background libraries surveyed (2026-12-12)

| Library | Pin inspected | Toolchain | Relevance |
| --- | --- | --- | --- |
| [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) `PaperLib` | `6fbdced` | v4.36.0 (+ TauCeti, cslib) | Lake dependency of this project |
| [scottnarmstrong/MarkovProcess](https://github.com/scottnarmstrong/MarkovProcess) | `2486404` | v4.35.0 | Mine and port when needed |
| [nitromannitol/Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) | `22677ec` | v4.35.0-rc2 | Mine and port when needed |

## Ingredients by paper location

| Paper ingredient | Where it exists | Notes |
| --- | --- | --- |
| Exponential race, memorylessness (Lemma B.6); Rubin clock array (Section 2) | `PaperLib/Probability/MarkovChain/ExponentialRace.lean` (`expRace_restrict_prod_map_residual`, `rubinClockMeasure`, `ae_ne_pi_expMeasure`) | `rubinClockMeasure` needs a finite index; infinite graphs need `Measure.infinitePi` over darts. |
| Exponential law, `HasLaw`, `iIndepFun` | Mathlib (`expMeasure`, `ProbabilityTheory.HasLaw`, `iIndepFun`) | Used in the candidate statements. |
| Convergence in probability / distribution | Mathlib `TendstoInMeasure`, `TendstoInDistribution` | Real `liminf`/`sup` junk values avoided (D5). |
| Skorokhod space `D([0,T], ℝ^V)`, `J_1` (Thm 1.3 CLT) | `PaperLib/Probability/SkorokhodSpace/{HalfLine,UnitInterval}.lean` | Half-line `SkorokhodSpace E` and real-valued `SkorokhodD01`. No `D([0,T], ℝ^V)` yet: design question for phase 2. |
| Martingale CLT (Rebolledo, Thm 1.3) | `PaperLib/Probability/CentralLimitTheorem/{MartingaleArray,MartingaleLindeberg,McLeishOptional}.lean` | Discrete martingale arrays; the paper needs a continuous-time functional version. |
| Effective resistance (Thm 1.3, Cor 1.4) | `PaperLib/Probability/RandomWalk/ElectricalNetwork/CommuteTime.lean` (`effectiveResistance c a b`), `PaperLib/Combinatorics/ElectricalNetwork/Basic.lean` | Characterisation (gff:resistance) must be proved before use. |
| Matrix-tree theorem (Prop A.1, Prop 5.3) | Lattice-Probability `Graph/SpanningForest/CodedMatrixTree.lean`; PaperLib `RandomWalk/SpanningTreeLaw/Kirchhoff.lean` | The paper needs the weighted directed (incoming forest) version. |
| Gaussian free field (Cor 1.4) | Lattice-Probability `Gauss.lean`, `Support/GFFBridge.lean`; Mathlib `multivariateGaussian` | |
| Dynkin martingale / carré du champ (Prop 5.1) | MarkovProcess `Trajectory/Dynkin*.lean`; PaperLib `StochasticDifferentialEquation/PoissonJumpDynkin.lean` | Not directly in the form `(X_t, L(t))` with a time-dependent generator. |
| Non-explosion (Prop 2.2) | MarkovProcess `Lifetime/Nonexplosion.lean` | Different setting (Feller/semigroup). |
| Regular variation | PaperLib `BanachRegularVariation`; Lattice-Probability `Prob/Karamata.lean` | Only needed to check the remark after Thm 1.2. |
| Raimond–Tarrès non-convergence (Prop 4.1) | Not found | External input; must be proved in the campaign. |
| Sherman–Morrison, matrix determinant lemma (Lemma B.2) | Mathlib `det_add_replicateCol_mul_replicateRow`, `add_mul_mul_inv_eq_sub` | Proved here: `NonlinearVRJP/Appendix/ShermanMorrison.lean`. |
