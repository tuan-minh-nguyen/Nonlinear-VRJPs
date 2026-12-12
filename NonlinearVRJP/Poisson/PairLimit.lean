/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.Decomposition
public import NonlinearVRJP.Localisation.NonExplosion
import NonlinearVRJP.Poisson.PhiBounds
import NonlinearVRJP.Poisson.WeightLimit

/-!
# The decomposition along paths of the jump process

We apply Proposition 5.2 at all real times on a single event of probability one.
For a pair at distance one or two with infinite local times we identify the
limit of the process M + A (`paper/main.tex`, lines 1072–1105 and 1400–1421).
-/

public section

open SimpleGraph Finset Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NonlinearVRJP

open Poisson

variable {V Ω : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [G.LocallyFinite] [DecidableRel G.Adj] {hG : ∀ v, (G.neighborSet v).Nonempty}
  {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ} {ρ : V} {χ : G.Dart → ℕ → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Ici c))
  (hc : ∀ v, c ≤ ℓ v) (hC : ContDiffOn ℝ 1 w (Ici c))

local notation "X" => position hG w ℓ ρ χ
local notation "L" => localTime hG w ℓ ρ χ
local notation "S" => skeleton hG w ℓ ρ χ

include hw hc in
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem position_zero_of_pos (hχ : ∀ e n, 0 < χ e n) : X 0 = ρ := by
  have htime : 0 < (S (0 + 1)).time := by
    rw [skeleton_succ_time, skeleton_zero_time, zero_add]
    let q := (S 0).next hG w
    exact div_pos (hχ ⟨((S 0).pos, q), q.2⟩ 0) (hw (ℓ q) (hc q))
  exact (position_between_jumps hw hc (fun e n ↦ (hχ e n).le) (n := 0) le_rfl htime).trans
    (skeleton_zero_pos hG w ℓ ρ χ)

include hconn hw hm hc hC in
/-- Almost surely the decomposition holds simultaneously for all pairs
and all nonnegative times, with the prescribed initial vertex. -/
theorem ae_reciprocalTime_sub_eq [Nontrivial V] (ρ : V) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (χ : G.Dart → ℕ → Ω → ℝ)
    (hind : iIndepFun (fun q : G.Dart × ℕ ↦ χ q.1 q.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) :
    ∀ᵐ ω ∂P,
      let g := neighborSet_nonempty_of_connected hconn
      let Y := fun e k ↦ χ e k ω
      let T := localTime g w ℓ ρ Y
      let p := position g w ℓ ρ Y
      p 0 = ρ ∧ ∀ i j : V, ∀ t : ℝ, 0 ≤ t →
        reciprocalTime g w ℓ ρ Y i t - reciprocalTime g w ℓ ρ Y j t =
          phiAt G (fun v ↦ w (T v t)) i j (p t) - phiAt G (fun v ↦ w (ℓ v)) i j ρ -
            compensatedPhi g c w ℓ ρ Y i j t - phiDrift g c w ℓ ρ Y i j t := by
  have : Countable G.Dart := Dart.toProd_injective.countable
  have hp : ∀ᵐ ω ∂P, ∀ e n, 0 < χ e n ω :=
    ae_all_iff.mpr fun e ↦ ae_all_iff.mpr fun n ↦ ae_pos_of_hasLaw_expMeasure (hlaw e n)
  filter_upwards [hp, ae_tendsto_skeleton_time_of_bounded_degree hconn
    (Set.finite_range fun i ↦ G.degree i).bddAbove hw hm hc (Set.finite_range ℓ).bddAbove
    ρ P χ hind hlaw] with ω hω ht
  exact ⟨position_zero_of_pos hw hc hω, fun i j _ h ↦
    reciprocalTime_sub_eq hconn hw hc (fun e n ↦ (hω e n).le) hC ht i j h⟩

include hconn hw hm hc hC in
/-- In both pair arguments the sum of the compensated process and drift
converges to the same deterministic expression when both local times diverge. -/
theorem tendsto_compensatedPhi_add_phiDrift (hχ : ∀ e n, 0 ≤ χ e n)
    (htend : Tendsto (fun n ↦ (S n).time) atTop atTop)
    (hint : IntegrableOn (fun u ↦ (w u)⁻¹) (Ici c))
    {i j : V} (hij : G.Adj i j ∨ G.dist i j = 2)
    (hi : totalLocalTime hG w ℓ ρ χ i = ⊤) (hj : totalLocalTime hG w ℓ ρ χ j = ⊤) :
    Tendsto (fun t ↦ compensatedPhi hG c w ℓ ρ χ i j t + phiDrift hG c w ℓ ρ χ i j t)
      atTop (𝓝 ((∫ u in Ioi (ℓ j), (w u)⁻¹) - (∫ u in Ioi (ℓ i), (w u)⁻¹) -
        phiAt G (fun v ↦ w (ℓ v)) i j ρ)) := by
  let r := fun t v ↦ w (L v t)
  have hl (t : ℝ) (v : V) : c ≤ L v t := by
    classical
    refine (hc v).trans (le_add_of_nonneg_right (tsum_nonneg fun n ↦ ?_))
    split
    · exact sub_nonneg.mpr (min_le_min_right _
        (monotone_skeleton_time hw hc hχ (Nat.le_succ n)))
    · exact le_rfl
  have hr (t : ℝ) (v : V) : 0 < r t v := hw _ (hl t v)
  have hri := tendsto_weight_localTime_of_eq_top hw hm hc hχ hint i hi
  have hrj := tendsto_weight_localTime_of_eq_top hw hm hc hχ hint j hj
  have hzero : Tendsto (fun t ↦ phi hconn (hr t) i j (X t)) atTop (𝓝 0) := by
    rcases hij with h | h
    · exact tendsto_phi_of_adj hconn hr h hri hrj _
    · exact tendsto_phi_of_dist_eq_two hconn hr h (hw c le_rfl)
        (fun t v ↦ hm le_rfl (hl t v) (hl t v)) hri hrj _
  have hR := tendsto_reciprocalTime_sub hw hc hχ hint j i hj hi
  have ht := (hR.add hzero).sub_const (phiAt G (fun v ↦ w (ℓ v)) i j ρ)
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t h
  rw [← phiAt_eq_phi hconn (hr t)]
  have he := reciprocalTime_sub_eq hconn hw hc hχ hC htend i j h
  unfold r
  linarith only [he]


private theorem exists_fraction_of_liminf_pos {f g W : ℝ → ℝ}
    (hp : ∀ᶠ t in atTop, 0 ≤ f t ∧ 0 ≤ g t ∧ 0 < W t)
    (h : 0 < liminf (fun t ↦ min (f t) (g t) / W t) atTop) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t in atTop, ε * W t ≤ f t ∧ ε * W t ≤ g t := by
  obtain ⟨ε, hε, hε'⟩ := exists_between h
  have hb := isBoundedUnder_of_eventually_ge (a := (0 : ℝ))
    (u := fun t ↦ min (f t) (g t) / W t)
    (hp.mono fun _ ht ↦ div_nonneg (le_min ht.1 ht.2.1) ht.2.2.le)
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hp, eventually_lt_of_lt_liminf hε' hb] with t ht he
  exact le_min_iff.mp ((lt_div_iff₀ ht.2.2).mp he).le

include hconn hw hm hc hC in
/-- The convergence required in the proofs of Propositions 5.5 and 5.7.
For the second limit we do not need the additional separation condition. -/
theorem ae_pair_limit_of_liminf_pos [Nontrivial V] (hpos : ∀ v, 0 < ℓ v)
    (hint : IntegrableOn (fun u ↦ (w u)⁻¹) (Ici c))
    (ρ : V) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : G.Dart → ℕ → Ω → ℝ) (hind : iIndepFun (fun q : G.Dart × ℕ ↦ χ q.1 q.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) :
    ∀ᵐ ω ∂P,
      let g := neighborSet_nonempty_of_connected hconn
      let Y := fun e k ↦ χ e k ω
      let T := localTime g w ℓ ρ Y
      let W := fun t ↦ ∑ k, w (T k t)
      ∀ i j : V, (G.Adj i j ∧ 0 < liminf (fun t ↦ min (w (T i t)) (w (T j t)) / W t) atTop) ∨
          (G.dist i j = 2 ∧ 0 < liminf (fun t ↦ min (T i t) (T j t) / t) atTop) →
        Tendsto (fun t ↦ compensatedPhi g c w ℓ ρ Y i j t + phiDrift g c w ℓ ρ Y i j t)
          atTop (𝓝 ((∫ u in Ioi (ℓ j), (w u)⁻¹) - (∫ u in Ioi (ℓ i), (w u)⁻¹) -
            phiAt G (fun v ↦ w (ℓ v)) i j ρ)) := by
  filter_upwards [ae_clock_regular hconn P χ hind hlaw,
    ae_tendsto_skeleton_time_of_bounded_degree hconn (Set.finite_range fun i ↦ G.degree i).bddAbove
      hw hm hc (Set.finite_range ℓ).bddAbove ρ P χ hind hlaw] with ω hω ht
  intro g Y T W i j h
  have hL (v : V) {t : ℝ} (hp : 0 ≤ t) : ℓ v ≤ T v t := (localTime_mem_Icc hw hc hω.1 v hp).1
  have hrate (v : V) {t : ℝ} (hp : 0 ≤ t) : 0 < w (T v t) := hw _ ((hc v).trans (hL v hp))
  rcases h with ⟨ha, h⟩ | ⟨hd, h⟩
  · obtain ⟨v, hv⟩ := exists_totalLocalTime_eq_top_of_finite_range hw hm hc hω.1 hω.2
      (Set.toFinite (Set.range fun n ↦ (skeleton g w ℓ ρ Y n).pos))
    have hW : Tendsto W atTop atTop := by
      refine tendsto_atTop_mono' _ ?_ (tendsto_weight_localTime_of_eq_top hw hm hc hω.1 hint v hv)
      filter_upwards [eventually_ge_atTop 0] with t ht'
      exact single_le_sum (f := fun z ↦ w (T z t)) (fun z _ ↦ (hrate z ht').le) (mem_univ v)
    obtain ⟨ε, hε, hb⟩ := exists_fraction_of_liminf_pos
      (f := fun t ↦ w (T i t)) (g := fun t ↦ w (T j t)) (W := W)
      ((eventually_ge_atTop 0).mono fun t ht' ↦ ⟨(hrate i ht').le, (hrate j ht').le,
        sum_pos (fun z _ ↦ hrate z ht') univ_nonempty⟩) h
    exact tendsto_compensatedPhi_add_phiDrift hconn hw hm hc hC hω.1 ht hint (Or.inl ha)
      (totalLocalTime_eq_top_of_weight_lower hw hm hc hω.1 i hW hε (hb.mono fun _ b ↦ b.1))
      (totalLocalTime_eq_top_of_weight_lower hw hm hc hω.1 j hW hε (hb.mono fun _ b ↦ b.2))
  · obtain ⟨a, ha, hb⟩ := exists_fraction_of_liminf_pos (f := T i) (g := T j) (W := id)
      ((eventually_gt_atTop 0).mono fun _ ht' ↦ ⟨(hpos i).le.trans (hL i ht'.le),
        (hpos j).le.trans (hL j ht'.le), ht'⟩) h
    have top (k : V) (hk : ∀ᶠ t in atTop, a * t ≤ T k t) : totalLocalTime g w ℓ ρ Y k = ⊤ := by
      by_contra hn
      obtain ⟨B, hB⟩ := (totalLocalTime_ne_top_iff k).mp hn
      have hdv : Tendsto (T k) atTop atTop :=
        tendsto_atTop_mono' _ hk (tendsto_id.const_mul_atTop ha)
      obtain ⟨t, hlt⟩ := (hdv.eventually (eventually_gt_atTop B)).exists
      exact hlt.not_ge (localTime_le_of_skeleton_bound hw hc hω.1 k
        (fun n ↦ hB (Set.mem_range_self n)) t)
    exact tendsto_compensatedPhi_add_phiDrift hconn hw hm hc hC hω.1 ht hint (Or.inr hd)
      (top i (hb.mono fun _ b ↦ b.1)) (top j (hb.mono fun _ b ↦ b.2))

end NonlinearVRJP
