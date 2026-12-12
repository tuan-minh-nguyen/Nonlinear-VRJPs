/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.ReciprocalTime
import NonlinearVRJP.Construction.EdgeClocks

/-!
# Divergence of the weight at a vertex

For Propositions 5.5 and 5.7 (`paper/main.tex`, lines 1090–1094 and 1414–1420),
we prove that the weight tends to infinity at every vertex of infinite local
time. Conversely, we prove that a vertex whose weight stays above a positive
fraction of a diverging function has infinite local time.
-/

public section

open SimpleGraph Filter MeasureTheory

namespace NonlinearVRJP

variable {c : ℝ} {w : ℝ → ℝ}

/-- A positive nondecreasing weight with integrable reciprocal tends to infinity. -/
theorem tendsto_weight_atTop (hw : ∀ t, c ≤ t → 0 < w t)
    (hm : MonotoneOn w (Set.Ici c)) (hint : IntegrableOn (fun t ↦ (w t)⁻¹) (Set.Ici c)) :
    Tendsto w atTop atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  have hex : ∃ x, c ≤ x ∧ b ≤ w x := by
    by_contra! h
    have hb := (hw c le_rfl).trans (h c le_rfl)
    have hs : IntegrableOn (fun _ ↦ b⁻¹) (Set.Ici c) := by
      refine Integrable.mono' hint aestronglyMeasurable_const
        (ae_restrict_of_forall_mem measurableSet_Ici fun x hx ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb)]
      exact inv_anti₀ (hw x hx) (h x hx).le
    simp [integrableOn_const_iff, Real.volume_Ici, hb.ne'] at hs
  obtain ⟨x, hx, hbx⟩ := hex
  filter_upwards [eventually_ge_atTop x] with y hy
  exact hbx.trans (hm hx (hx.trans hy) hy)

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ v, (G.neighborSet v).Nonempty} {ℓ : V → ℝ} {ρ : V} {χ : G.Dart → ℕ → ℝ}

local notation "L" => localTime hG w ℓ ρ χ
local notation "S" => skeleton hG w ℓ ρ χ

/-- The weight at a vertex of infinite local time tends to infinity in real time. -/
theorem tendsto_weight_localTime_of_eq_top (hw : ∀ t, c ≤ t → 0 < w t)
    (hm : MonotoneOn w (Set.Ici c)) (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e k, 0 ≤ χ e k)
    (hint : IntegrableOn (fun t ↦ (w t)⁻¹) (Set.Ici c)) (i : V)
    (hi : totalLocalTime hG w ℓ ρ χ i = ⊤) :
    Tendsto (fun t ↦ w (L i t)) atTop atTop :=
  (tendsto_weight_atTop hw hm hint).comp (tendsto_localTime_atTop_of_eq_top hw hc hχ i hi)

/-- A uniform bound at the jump times bounds the truncated sum of holding
times at every real time, even if the jump times have a finite limit. -/
theorem localTime_le_of_skeleton_bound (hw : ∀ t, c ≤ t → 0 < w t)
    (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e k, 0 ≤ χ e k) (i : V)
    {B : ℝ} (hB : ∀ n, (S n).localTime i ≤ B) (t : ℝ) : L i t ≤ B := by
  classical
  have hmono := monotone_skeleton_time (hG := hG) (ρ := ρ) hw hc hχ
  unfold localTime
  refine le_sub_iff_add_le'.mp (Real.tsum_le_of_sum_range_le ?_ ?_)
  · intro k
    split
    · exact sub_nonneg.mpr (min_le_min_right _ (hmono (Nat.le_succ k)))
    · exact le_rfl
  · intro n
    have h := hB n
    rw [skeleton_localTime_eq_sum] at h
    refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_) (le_sub_iff_add_le'.mpr h)
    split
    · have hh := holding_nonneg (hG := hG) (ρ := ρ) hw hc hχ k
      rw [skeleton_succ_time]
      simp only [min_def]
      split_ifs <;> linarith
    · exact le_rfl

/-- In particular, we can take `W` to be the sum of the weights on a finite graph. -/
theorem totalLocalTime_eq_top_of_weight_lower (hw : ∀ t, c ≤ t → 0 < w t)
    (hm : MonotoneOn w (Set.Ici c)) (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e k, 0 ≤ χ e k)
    (i : V) {W : ℝ → ℝ} {ε : ℝ} (hW : Tendsto W atTop atTop) (hε : 0 < ε)
    (hlower : ∀ᶠ t in atTop, ε * W t ≤ w (L i t)) :
    totalLocalTime hG w ℓ ρ χ i = ⊤ := by
  by_contra h
  obtain ⟨B, hB⟩ := (totalLocalTime_ne_top_iff i).mp h
  have hbound := localTime_le_of_skeleton_bound (hG := hG) (ρ := ρ) hw hc hχ i
    (B := B) (fun n ↦ hB (Set.mem_range_self n))
  obtain ⟨t, ht, hlt, hle⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (((hW.const_mul_atTop hε).eventually (eventually_gt_atTop (w B))).and hlower)).exists
  have ht' := (hc i).trans (localTime_mem_Icc (hG := hG) (ρ := ρ) hw hc hχ i ht).1
  exact hlt.not_ge (hle.trans (hm ht' (ht'.trans (hbound t)) (hbound t)))

end NonlinearVRJP
