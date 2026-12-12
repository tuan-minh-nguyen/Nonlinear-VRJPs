/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Localisation.NeighbourTimes
public import NonlinearVRJP.Localisation.NonExplosion
import NonlinearVRJP.Localisation.OutgoingBalance
import NonlinearVRJP.Localisation.WeightComparison
import NonlinearVRJP.Localisation.WeightedIncrements
import NonlinearVRJP.Localisation.NeighbourRealTime
import NonlinearVRJP.Construction.ClockStrongLaw

/-!
# A lower bound on local time at a vertex of infinite local time

We prove Proposition 5.9 (`paper/main.tex`, lines 1623–1732) on graphs with
bounded degree. We compare the outgoing and incoming counts using the strong
law of large numbers for each clock sequence. If the local time at a vertex
were too small compared with the local time of its neighbours, we could sum
the subsequent increments up to its first doubling. Using the first scaling
condition, we would find that their sum is too small for a doubling.
-/

public section

noncomputable section

open SimpleGraph Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NonlinearVRJP

variable {V Ω : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ z, (G.neighborSet z).Nonempty} {w : ℝ → ℝ} {ℓ : V → ℝ}
  {ρ : V} {χ : G.Dart → ℕ → ℝ} {c β C r d ε : ℝ}
  (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c))
  (hc : ∀ z, c ≤ ℓ z) (hpos : ∀ z, 0 < ℓ z)
  (hβ : 1 < β) (hC : 0 < C) (hr : 0 < r)
  (hscale : ∀ t, c ≤ t → ∀ q : ℝ, 0 < q → q ≤ r → c ≤ q * t →
    w (q * t) ≤ C * q ^ β * w t)

local notation "S" => skeleton hG w ℓ ρ χ

include hw hm hc hpos hβ hC hr hscale in
private lemma eventual_lower_bound (hχ : ∀ e i, 0 ≤ χ e i)
    (havg : ∀ e, Tendsto (fun m : ℕ ↦ (∑ k ∈ range m, χ e k) / m) atTop (𝓝 1))
    (i : V) (hi : totalLocalTime hG w ℓ ρ χ i = ⊤) (hd : 0 < d)
    (hdeg : (G.degree i : ℝ) ≤ d) (hε : 0 < ε)
    (hsmall : ∀ x y u : ℝ, 0 < x → 0 < y → 0 < u → x < ε * y →
      2 * d * x ≤ r * y ∧
      C * (2 * d * x) ^ β / u * (8 * u) * (2 / (1 - (2 : ℝ) ^ (1 - β))) *
        y ^ (1 - β) < x) :
    ∀ᶠ n in atTop, ε * neighbourTime G i (S n) ≤ (S n).localTime i := by
  classical
  let X := fun n ↦ (S n).localTime i
  let Y := fun n ↦ neighbourTime G i (S n)
  let A := fun n ↦ outgoingRate i χ (S n)
  have hX : Monotone X := monotone_skeleton_localTime hw hc hχ i
  have hY : Monotone Y := monotone_neighbourTime hw hc hχ i
  have hYpos : ∀ k, 0 < Y k := neighbourTime_pos hw hc hχ hpos i
  have hA : ∀ k, 0 ≤ A k := outgoingRate_nonneg hw hc hχ i
  have hL (k) := (admissible_skeleton (hG := hG) (ρ := ρ) hw hc hχ k).2
  have ht : Tendsto X atTop atTop := tendsto_atTop_atTop_of_monotone' hX
    (fun h ↦ (totalLocalTime_ne_top_iff _).mpr h hi)
  by_cases hy : BddAbove (Set.range Y)
  · obtain ⟨B, hB⟩ := hy
    filter_upwards [ht.eventually (eventually_ge_atTop (ε * B))] with n hn
    exact (mul_le_mul_of_nonneg_left (hB (Set.mem_range_self n)) hε.le).trans hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_outgoingRate_le hw hm hc hpos hχ havg i
    (tendsto_atTop_atTop_of_monotone' hY hy))
  filter_upwards [eventually_ge_atTop N] with m hmN
  by_contra! hs
  have hxm : 0 < X m := (hpos i).trans_le (hL m i)
  have hcm : c ≤ X m := (hc i).trans (hL m i)
  have hwm := hw (2 * X m) (by linarith)
  obtain ⟨hratio, hbound⟩ := hsmall (X m) (Y m) _ hxm (hYpos m) hwm hs
  have hex : ∃ n, 2 * X m ≤ X n := (ht.eventually (eventually_ge_atTop _)).exists
  let n := Nat.find hex
  have hn : 2 * X m ≤ X n := Nat.find_spec hex
  have hmn : m ≤ n := by
    by_contra! h
    linarith [hX h.le]
  let B := C * (2 * d * X m) ^ β / w (2 * X m)
  have hB : 0 < B := by unfold B; positivity
  have hinc (k : ℕ) (hmk : m ≤ k) (_ : k < n) :
      Y k ^ β * (X (k + 1) - X k) ≤ B * (A (k + 1) - A k) := by
    obtain ⟨j, hj⟩ := exists_neighbourTime_le_degree_mul hG i (S k)
    have hjp := (hpos j).trans_le (hL k j)
    have hlarge := hj.trans (mul_le_mul_of_nonneg_right hdeg hjp.le)
    have hyk : 2 * d * X m ≤ r * Y k :=
      hratio.trans (mul_le_mul_of_nonneg_left (hY hmk) hr.le)
    have hle := weight_comparison_of_small_ratio hβ hC hd hw hscale hxm (hYpos k) hjp hcm
      ((hc j).trans (hL k j)) hlarge hyk
    refine (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr (hX (Nat.le_succ k)))).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_localTime_sub_le_outgoingRate_sub hw hc hχ i k j) hB.le
  have hcap (k : ℕ) (hmk : m ≤ k) (hkn : k < n) (_ : X k < X (k + 1)) :
      A (k + 1) ≤ 8 * w (2 * X m) * Y k := by
    have hxk : X k < 2 * X m := lt_of_not_ge (Nat.find_min hex hkn)
    have hxw := hm (hcm.trans (hX hmk)) (hcm.trans (hX hmk) |>.trans hxk.le) hxk.le
    exact (hN k (hmN.trans hmk)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hxw (by norm_num : (0 : ℝ) ≤ 8)) (hYpos k).le)
  have hlt := (weighted_increments_le hβ hB (by positivity : 0 < 8 * w (2 * X m))
    hY hYpos hX hA hmn hinc hcap).trans_lt hbound
  linarith only [hlt, hn]


include hw hm hc hpos hβ hC hr hscale in
/-- Proposition 5.9. We choose the same positive constant for every vertex.
At any vertex of infinite local time the inequality holds eventually, both
at the jump times and for all sufficiently large real times. -/
theorem exists_neighbour_localTime_lower_bound [Nontrivial V] (hconn : G.Connected)
    (hdeg : BddAbove (Set.range fun i ↦ G.degree i)) (hℓ : BddAbove (Set.range ℓ))
    (ρ : V) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : G.Dart → ℕ → Ω → ℝ) (hind : iIndepFun (fun q : G.Dart × ℕ ↦ χ q.1 q.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᵐ ω ∂P,
      let g := neighborSet_nonempty_of_connected hconn
      let X := fun e k ↦ χ e k ω
      ∀ i : V, totalLocalTime g w ℓ ρ X i = ⊤ →
        (∀ᶠ n in atTop, ε * neighbourTime G i (skeleton g w ℓ ρ X n) ≤
          (skeleton g w ℓ ρ X n).localTime i) ∧
        ∀ᶠ t in atTop, ε * (∑ j : G.neighborSet i, localTime g w ℓ ρ X j t) ≤
          localTime g w ℓ ρ X i t := by
  obtain ⟨D, hD⟩ := hdeg
  have hd : 0 < (D : ℝ) + 1 := by positivity
  obtain ⟨ε, hε, hsmall⟩ := exists_small_ratio_bound hβ hC hr hd
  refine ⟨ε, hε, ?_⟩
  filter_upwards [ae_clock_regular hconn P χ hind hlaw, ae_tendsto_clock_average hconn P χ hind hlaw,
    ae_tendsto_skeleton_time_of_bounded_degree hconn ⟨D, hD⟩ hw hm hc hℓ ρ P χ hind hlaw]
    with ω hω havg ht
  intro g X i hi
  have hiD : (G.degree i : ℝ) ≤ (D : ℝ) + 1 :=
    (Nat.cast_le.mpr (hD (Set.mem_range_self i))).trans (by linarith)
  have h := eventual_lower_bound hw hm hc hpos hβ hC hr hscale hω.1 havg i hi hd hiD hε hsmall
  exact ⟨h, eventually_mul_sum_localTime_le hw hc hω.1 i hε.le ht h⟩

end NonlinearVRJP
