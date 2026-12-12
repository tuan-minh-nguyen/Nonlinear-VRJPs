/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Localisation.RatioClaimsTimes
public import NonlinearVRJP.Localisation.Nonconvergence
import NonlinearVRJP.Localisation.Visits
import NonlinearVRJP.Construction.EdgeClocks

/-!
# Claims 1 and 2 in the proof of Proposition 5.9

We prove the statements in `paper/main.tex`, lines 1641–1646 and 1690–1695, as
corollaries of Theorem 5.8. Our proof of that theorem uses the independent
clock argument for Proposition 5.9 and does not depend on these claims.
At the unique vertex of infinite local time the neighbourhood local time is
bounded. We therefore exclude the event of line 1630 for every positive `ε`.

We interpret Claim 2 almost surely, as in the Borel–Cantelli argument on
line 1725. We do not prove the intermediate conditional stochastic comparisons
in the manuscript or the stopping-time argument for Proposition 5.9.
-/

public section

open SimpleGraph MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace NonlinearVRJP

open RatioClaims

variable {V Ω : Type*} {G : SimpleGraph V} [G.LocallyFinite] {c : ℝ}
  {w : ℝ → ℝ} {ℓ : V → ℝ}

section Paths

variable {hG : ∀ v, (G.neighborSet v).Nonempty} {ρ : V} {X : G.Dart → ℕ → ℝ}
  (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v) (hpos : ∀ v, 0 < ℓ v)
  (hX : ∀ e k, 0 ≤ X e k)

local notation "L" => localTime hG w ℓ ρ X
local notation "S" => skeleton hG w ℓ ρ X
local notation "Z" => totalLocalTime hG w ℓ ρ X

include hw hc hX

/-- Under non-explosion, divergence of the real-time local time is equivalent
to infinite total local time as defined using the jump chain. -/
theorem ratio_localTime_tendsto_iff (hd : Tendsto (fun n ↦ (S n).time) atTop atTop) (i : V) :
    Tendsto (L i) atTop atTop ↔ Z i = ⊤ := by
  constructor
  · intro ht
    by_contra h
    obtain ⟨B, hB⟩ := (totalLocalTime_ne_top_iff i).mp h
    obtain ⟨n, hn⟩ := ((ht.comp hd).eventually (eventually_gt_atTop B)).exists
    rw [Function.comp_apply, localTime_skeleton_time hw hc hX] at hn
    exact hn.not_ge (hB (mem_range_self n))
  · intro ht
    have hm : Monotone (L i) := fun _ _ h ↦ sub_nonneg.mp
      (localTime_sub_mem_Icc hw hc hX i h).1
    apply hm.tendsto_atTop_atTop
    intro B
    by_contra! h
    apply ((totalLocalTime_ne_top_iff i).mpr ?_) ht
    refine ⟨B, ?_⟩
    rintro _ ⟨n, rfl⟩
    change (S n).localTime i ≤ B
    rw [← localTime_skeleton_time hw hc hX]
    exact (h _).le

include hpos

private theorem ratio_neighbour_positive (i : V) (t : ℝ) (ht : 0 ≤ t) :
    0 < N G i L t := by
  have : Nonempty (G.neighborSet i) := (hG i).to_subtype
  exact Finset.sum_pos (fun j _ ↦ (hpos j).trans_le
    (localTime_mem_Icc hw hc hX j ht).1) Finset.univ_nonempty

/-- We verify finiteness and the local time identity of line 1635 on the
exceptional event directly, without applying the uniqueness theorem. -/
theorem ratio_claim_times (i : V) {ε : ℝ} (he : 0 < ε)
    (h : exceptional G i L ε) (n k : ℕ) :
    T G i L ε n ≠ ⊤ ∧ (n : ℝ) ≤ ν G i L ε n ∧ σ G i L ε n k ≠ ⊤ ∧
      N G i L (σ G i L ε n k).toReal = (ν G i L ε n + k) ^ 2 ∧
      γ G i L ε n k = L i (σ G i L ε n k).toReal / N G i L (σ G i L ε n k).toReal := by
  have hcont (v : V) : Continuous (L v) := (lipschitzWith_localTime hw hc hX v).continuous
  refine finite_levels he h (hcont i) (continuous_finsetSum _ fun j _ ↦ hcont j)
    ?_ (ratio_neighbour_positive hw hc hpos hX i) n k
  exact fun _ _ hst ↦ Finset.sum_le_sum fun j _ ↦ sub_nonneg.mp
    (localTime_sub_mem_Icc hw hc hX j hst).1

private theorem not_ratio_exceptional_of_unique
    (hd : Tendsto (fun n ↦ (S n).time) atTop atTop) (hu : ∃! v, Z v = ⊤)
    (i : V) {ε : ℝ} (he : 0 < ε) : ¬ exceptional G i L ε := by
  intro h
  have hi := (ratio_localTime_tendsto_iff hw hc hX hd i).mp h.1
  have hbound (j : G.neighborSet i) : ∃ B : ℝ, ∀ n, (S n).localTime j ≤ B := by
    have hj : Z j ≠ ⊤ := fun heq ↦ (show G.Adj i j from j.property).ne (hu.unique hi heq)
    obtain ⟨B, hB⟩ := (totalLocalTime_ne_top_iff (j : V)).mp hj
    exact ⟨B, fun n ↦ hB (mem_range_self n)⟩
  choose B hB using hbound
  obtain ⟨t, -, -, ht⟩ := exists_low_ratio he h (ratio_neighbour_positive hw hc hpos hX i)
    ((∑ j, B j) + 1)
  obtain ⟨n, hn⟩ := (hd.eventually (eventually_ge_atTop t)).exists
  have hle : N G i L t ≤ ∑ j, B j := by
    refine Finset.sum_le_sum fun j _ ↦ le_trans ?_ (hB j n)
    rw [← localTime_skeleton_time hw hc hX]
    exact sub_nonneg.mp (localTime_sub_mem_Icc hw hc hX j hn).1
  exact (lt_add_one _).not_ge (ht.trans hle)

end Paths

variable [Fintype V] [Nontrivial V] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {β C r : ℝ} (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t)
  (hm : MonotoneOn w (Ici c)) (hc : ∀ v, c ≤ ℓ v) (hpos : ∀ v, 0 < ℓ v)
  (hC : ContDiffOn ℝ 1 w (Ici c)) (hint : IntegrableOn (fun u ↦ (w u)⁻¹) (Ici c))
  (hβ : 1 < β) (hconst : 0 < C) (hr : 0 < r)
  (hscale : ∀ t, c ≤ t → ∀ q : ℝ, 0 < q → q ≤ r → c ≤ q * t → w (q * t) ≤ C * q ^ β * w t)
  (hlower : ∀ q > 0, ∃ a > 0, ∀ᶠ t in atTop, a ≤ w (q * t) / w t)
  (ρ : V) (χ : G.Dart → ℕ → Ω → ℝ)
  (hind : iIndepFun (fun q : G.Dart × ℕ ↦ χ q.1 q.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)

local notation "L" => (fun ω ↦ localTime (neighborSet_nonempty_of_connected hconn)
  w ℓ ρ (fun e k ↦ χ e k ω))

include hw hm hc hpos hC hint hβ hconst hr hscale hlower hind hlaw

/-- The exceptional event in line 1630 has probability zero for every
positive threshold on a finite graph. -/
theorem measure_ratio_exceptional_zero (i : V) {ε : ℝ} (he : 0 < ε) :
    P {ω | exceptional G i (L ω) ε} = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [ae_unique_on_finite_graph hconn hw hm hc hpos hC hint hβ hconst
    hr hscale hlower ρ χ hind hlaw, ae_clock_regular hconn P χ hind hlaw,
    ae_tendsto_skeleton_time_of_finite hconn hw hm hc ρ P χ hind hlaw] with ω hu hω hd
  exact not_ratio_exceptional_of_unique hw hc hpos hω.1 hd hu i he

/-- **Claim 1** in the proof of Proposition 5.9, lines 1641–1646.
We may take the constant to be one since the intersection has probability zero. -/
theorem ratio_claim_one (i : V) {ε : ℝ} (he : 0 < ε) :
    ∃ c₁ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      P.real {ω | exceptional G i (L ω) ε ∧ A G i (L ω) ε n k ∧
        2 * q G i C β * (ν G i (L ω) ε n + k) * γ G i (L ω) ε n k ^ β ≤
          Δ G i (L ω) ε n k} ≤ Real.exp (-c₁ * ((n : ℝ) + k)) := by
  have h := measure_ratio_exceptional_zero hconn hw hm hc hpos hC hint hβ hconst hr hscale
    hlower ρ χ hind hlaw i he
  refine ⟨1, zero_lt_one, Eventually.of_forall fun n k ↦ ?_⟩
  refine (le_of_eq ?_).trans (Real.exp_pos _).le
  rw [measureReal_def, ← ENNReal.toReal_zero]
  exact congrArg ENNReal.toReal (measure_mono_null (fun _ hmem ↦ hmem.1) h)

/-- **Claim 2** in the proof of Proposition 5.9, lines 1690–1695 and 1725.
Almost surely on the exceptional event, the recursion holds for all sufficiently
large `n` and every nonnegative integer `k`. -/
theorem ratio_claim_two (i : V) {ε : ℝ} (he : 0 < ε) :
    ∀ᵐ ω ∂P, exceptional G i (L ω) ε →
      ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, D G i (L ω) ε C β n k := by
  have h := measure_ratio_exceptional_zero hconn hw hm hc hpos hC hint hβ hconst hr hscale
    hlower ρ χ hind hlaw i he
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with ω hω
  exact fun hmem ↦ (hω hmem).elim

end NonlinearVRJP
