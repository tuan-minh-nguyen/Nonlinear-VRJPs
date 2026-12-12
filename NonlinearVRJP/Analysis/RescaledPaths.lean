/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.IntegratedRate
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import NonlinearVRJP.Analysis.JumpBalance
import NonlinearVRJP.Localisation.Visits

/-!
# Rescaling the integrated rates

For the scaling of `paper/main.tex`, lines 153–164 and 2202–2203, we divide each
integrated jump rate by `r * r ^ α`. We show that a single uniform estimate on
the clocks suffices for the balance inequality on every interval in `[0,T]`.
-/

public section

open SimpleGraph Filter Set

namespace NonlinearVRJP

private lemma rpow_div_mul_sub_div {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (y z α : ℝ) :
    (x / r) ^ α * (y / r - z / r) = x ^ α * (y - z) / (r * r ^ α) := by
  rw [Real.div_rpow hx hr.le, ← sub_div, div_mul_div_comm, mul_comm (r ^ α)]

variable {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
  [DecidableRel G.Adj] [G.LocallyFinite]

/-- The rescaled cumulative rates obey the endpoint and balance inequalities used
in the averaging argument for the law of large numbers. -/
theorem exists_rescaled_rate_of_clock_count_bound (hconn : G.Connected)
    {ϑ : V → ℝ} (hϑ : ∀ i, 0 < ϑ i) {α : ℝ} (hα : 1 < α) (ρ : V)
    {χ : G.Dart → ℕ → ℝ} (hχ : ∀ e k, 0 ≤ χ e k)
    (hdiv : ∀ e, ¬ BddAbove (Set.range fun n ↦ ∑ k ∈ Finset.range n, χ e k))
    {r T C δ : ℝ} (hr : 0 < r) (_hT : 0 < T) (hC : 0 < C)
    (hbox : ∀ i, ϑ i + T ≤ C) (hδ : 0 < δ) (hscale : 2 / (r * r ^ α) ≤ δ / 2)
    (herr : ∀ (e : G.Dart) (m : ℕ) (H : ℝ),
      (∑ k ∈ Finset.range m, χ e k) ≤ H → H ≤ (∑ k ∈ Finset.range (m + 1), χ e k) →
      H ≤ (r * C) ^ α * (r * T) →
      |(m : ℝ) - H| ≤ δ / (8 * ((Fintype.card G.Dart : ℝ) + 1)) * (r * r ^ α)) :
    let X : ℝ → V → ℝ := fun t v ↦
      localTime (neighborSet_nonempty_of_connected hconn) (fun z ↦ z ^ α)
        (fun u ↦ r * ϑ u) ρ χ v (r * t) / r
    ∃ H : G.Dart → ℝ → ℝ,
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → ∀ e : G.Dart,
        X s e.snd ^ α * (X t e.fst - X s e.fst) ≤ H e t - H e s ∧
        H e t - H e s ≤ X t e.snd ^ α * (X t e.fst - X s e.fst)) ∧
      (∀ q : V → ℝ, (∀ v, |q v| ≤ 1) → ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
        |∑ e : G.Dart, (H e t - H e s) * (q e.snd - q e.fst)| ≤ δ) := by
  intro X
  let hG := neighborSet_nonempty_of_connected hconn
  let w (z : ℝ) := z ^ α
  let ℓ (i : V) := r * ϑ i
  let S := skeleton hG w ℓ ρ χ
  let L := localTime hG w ℓ ρ χ
  let D := r * r ^ α
  have hD : 0 < D := mul_pos hr (Real.rpow_pos_of_pos hr _)
  obtain ⟨i, hi⟩ := Finite.exists_min ℓ
  have hℓ (v : V) : 0 < ℓ v := mul_pos hr (hϑ v)
  have hw (z : ℝ) (hz : ℓ i ≤ z) : 0 < w z := Real.rpow_pos_of_pos ((hℓ i).trans_le hz) _
  have hm : MonotoneOn w (Ici (ℓ i)) :=
    fun _ ha _ _ hab ↦ Real.rpow_le_rpow ((hℓ i).le.trans ha) hab (zero_le_one.trans hα.le)
  have htop : Tendsto (fun n ↦ (S n).time) atTop atTop :=
    tendsto_skeleton_time_of_finite_range hw hm hi hχ hdiv (Set.toFinite _)
  have hindex (t : ℝ) : ∃ n : ℕ, t ∈ Icc 0 T →
      (S n).time ≤ r * t ∧ r * t < (S (n + 1)).time := by
    obtain ⟨n, _, hl, hu⟩ := htop.exists_le_lt_succ (a := 0) (x := r * max t 0)
      (show 0 ≤ r * max t 0 from mul_nonneg hr.le (le_max_right _ _))
    refine ⟨n, fun ht ↦ ?_⟩
    rw [max_eq_left ht.1] at hl hu
    exact ⟨hl, hu⟩
  choose k hk using hindex
  let A (t : ℝ) (e : G.Dart) := rateAt hG w ℓ ρ χ e (k t) (r * t)
  have hL (t : ℝ) (ht : t ∈ Icc 0 T) (v : V) :
      L v (r * t) ∈ Icc (ℓ v) (ℓ v + r * t) :=
    localTime_mem_Icc hw hi hχ v (mul_nonneg hr.le ht.1)
  have hnonneg (t : ℝ) (ht : t ∈ Icc 0 T) (v : V) : 0 ≤ L v (r * t) :=
    (hℓ v).le.trans (hL t ht v).1
  refine ⟨fun e t ↦ A t e / D, ?_, ?_⟩
  · intro s hs t ht hst e
    have h := rateAt_sub_bounds hw hm hi hχ e (mul_le_mul_of_nonneg_left hst hr.le)
      (hk s hs).1 (hk s hs).2 (hk t ht).1 (hk t ht).2
    change (L e.snd (r * s) / r) ^ α * (L e.fst (r * t) / r - L e.fst (r * s) / r) ≤
      A t e / D - A s e / D ∧ A t e / D - A s e / D ≤
      (L e.snd (r * t) / r) ^ α * (L e.fst (r * t) / r - L e.fst (r * s) / r)
    rw [rpow_div_mul_sub_div hr (hnonneg s hs _), rpow_div_mul_sub_div hr (hnonneg t ht _),
      ← sub_div]
    exact ⟨div_le_div_of_nonneg_right h.1 hD.le, div_le_div_of_nonneg_right h.2 hD.le⟩
  · have hcount (t : ℝ) (ht : t ∈ Icc 0 T) (e : G.Dart) :
        |((S (k t)).jumps e : ℝ) - A t e| ≤ δ / (8 * ((Fintype.card G.Dart : ℝ) + 1)) * D := by
      obtain ⟨hl, hu⟩ := hk t ht
      have hb := rateAt_clock_bounds hw hi hχ e hl hu.le
      refine herr e _ _ hb.1 hb.2 ((rateAt_le hw hi hχ hm e hl hu.le).trans ?_)
      have hv (v : V) : L v (r * t) ≤ r * C :=
        (hL t ht v).2.trans (by
          unfold ℓ
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left ((add_le_add_right ht.2 _).trans (hbox v)) hr.le)
      have hd : L e.fst (r * t) - ℓ e.fst ≤ r * T :=
        (sub_le_iff_le_add'.mpr (hL t ht e.fst).2).trans (mul_le_mul_of_nonneg_left ht.2 hr.le)
      exact mul_le_mul (Real.rpow_le_rpow (hnonneg t ht _) (hv _) (zero_le_one.trans hα.le))
        hd (sub_nonneg.mpr (hL t ht _).1) (Real.rpow_pos_of_pos (mul_pos hr hC) _).le
    intro q hq s hs t ht _
    exact abs_sum_sub_div_mul_sub_le hG w ℓ ρ χ hD hδ hscale (k s) (k t) (A s) (A t)
      (hcount s hs) (hcount t ht) q hq

end NonlinearVRJP
