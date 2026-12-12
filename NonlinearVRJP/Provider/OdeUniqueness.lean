/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Provider.OdeExistence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Uniqueness for the ODE of Theorem 1.3, and well-posedness

Source: `paper/main.tex`, (gff:ode) line 158 and lines 2232–2249.

Any solution of `y_v' = y_v^α / Σ_u y_u^α`, `y(0) = ϑ > 0` on `[0, ∞)` satisfies:

1. `y_v ≥ ϑ_v` (by real induction: while `y > 0` the right-hand side is non-negative);
2. `d/dt y_v^{−(α−1)} = −(α−1)/Σ_u y_u^α` for every `v`, so `y_v^{−(α−1)} − y_u^{−(α−1)}` is
   constant (the conserved quantities of line 2249);
3. `Σ_v y_v(t) = Σ_v ϑ_v + t`.

Hence `y(t) = Y(σ(t))` with `Σ_v (Y_v(σ(t)) − ϑ_v) = t`; the left side is strictly increasing
in `σ`, so `σ(t)` and therefore `y(t)` are determined.
-/

public section

noncomputable section

open Filter Topology Set

namespace NonlinearVRJP.Provider

variable {V : Type*} [Fintype V] [Nonempty V]

/-- A solution of (gff:ode) on `[0, ∞)` started at `ϑ`. -/
@[expose] def IsOdeSolution (ϑ : V → ℝ) (α : ℝ) (y : ℝ → V → ℝ) : Prop :=
  y 0 = ϑ ∧ ∀ t, 0 ≤ t →
    HasDerivWithinAt y (fun v ↦ y t v ^ α / ∑ u, y t u ^ α) (Set.Ici 0) t

omit [Nonempty V] in
theorem IsOdeSolution.continuousOn {ϑ : V → ℝ} {α : ℝ} {y : ℝ → V → ℝ}
    (hy : IsOdeSolution ϑ α y) : ContinuousOn y (Ici 0) := fun t ht ↦
  (hy.2 t ht).continuousWithinAt

omit [Nonempty V] in
theorem IsOdeSolution.hasDerivWithinAt_coord {ϑ : V → ℝ} {α : ℝ} {y : ℝ → V → ℝ}
    (hy : IsOdeSolution ϑ α y) {t : ℝ} (ht : 0 ≤ t) (v : V) :
    HasDerivWithinAt (fun s ↦ y s v) (y t v ^ α / ∑ u, y t u ^ α) (Ici 0) t :=
  hasDerivWithinAt_pi.mp (hy.2 t ht) v

omit [Nonempty V] in
/-- A solution stays above its initial value. -/
theorem IsOdeSolution.ge {ϑ : V → ℝ} (hϑ : ∀ v, 0 < ϑ v) {α : ℝ} {y : ℝ → V → ℝ}
    (hy : IsOdeSolution ϑ α y) : ∀ t, 0 ≤ t → ∀ v, ϑ v ≤ y t v := by
  set s : Set ℝ := {t | ∀ v, ϑ v ≤ y t v} with hs
  have hcont := hy.continuousOn
  suffices h : ∀ b, 0 < b → Icc 0 b ⊆ s by
    intro t ht v
    exact h (t + 1) (by linarith) ⟨ht, by linarith⟩ v
  intro b hb
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ (by simp [hs, hy.1]) ?_
  · have hcl : IsClosed {z : V → ℝ | ∀ v, ϑ v ≤ z v} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun v ↦ isClosed_le continuous_const (continuous_apply v)
    have := (hcont.mono (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) b ⊆ Set.Ici 0)).preimage_isClosed_of_isClosed
      isClosed_Icc hcl
    rwa [inter_comm] at this
  · rintro x ⟨hxs, hx0, -⟩
    -- near `x` from the right all coordinates stay positive
    have hpos_x : y x ∈ {z : V → ℝ | ∀ u, 0 < z u} := fun u ↦ (hϑ u).trans_le (hxs u)
    have hopen : IsOpen {z : V → ℝ | ∀ u, 0 < z u} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun u ↦ isOpen_lt continuous_const (continuous_apply u)
    have hev : ∀ᶠ t in 𝓝[Ici 0] x, ∀ u, 0 < y t u :=
      (hcont x hx0).eventually (hopen.mem_nhds hpos_x)
    have hev' : ∀ᶠ t in 𝓝[≥] x, ∀ u, 0 < y t u :=
      hev.filter_mono (nhdsWithin_mono _ (Ici_subset_Ici.mpr hx0))
    obtain ⟨c, hxc, hc⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hev'
    have hxc' : x < c := hxc
    set d := (x + c) / 2 with hd
    have hxd : x < d := by rw [hd]; linarith
    have hdc : d < c := by rw [hd]; linarith
    have hmono : ∀ v, MonotoneOn (fun t ↦ y t v) (Icc x d) := by
      intro v
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x d)
        (f' := fun t ↦ y t v ^ α / ∑ u, y t u ^ α)
        (fun t ht ↦ ((continuous_apply v).continuousWithinAt.comp
          (hcont t (hx0.trans ht.1)) (mapsTo_univ _ _)).mono
          (Set.Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hx0)))
        (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      · rw [interior_Icc] at ht ⊢
        exact (hy.hasDerivWithinAt_coord (hx0.trans ht.1.le) v).mono
          ((Set.Ioo_subset_Ioi_self.trans Set.Ioi_subset_Ici_self).trans (Ici_subset_Ici.mpr hx0))
      · rw [interior_Icc] at ht
        have hpos : ∀ u, 0 < y t u := hc ⟨ht.1.le, ht.2.trans hdc⟩
        exact div_nonneg (Real.rpow_pos_of_pos (hpos v) _).le
          (Finset.sum_nonneg fun u _ ↦ (Real.rpow_pos_of_pos (hpos u) _).le)
    refine mem_of_superset (Ioo_mem_nhdsGT hxd) fun t ht v ↦ ?_
    exact (hxs v).trans (hmono v ⟨le_rfl, hxd.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le)

/-- Along a solution, `y_v^{−(α−1)}` has derivative `−(α−1)/Σ_u y_u^α`. -/
theorem IsOdeSolution.hasDerivWithinAt_rpow {ϑ : V → ℝ} (hϑ : ∀ v, 0 < ϑ v) {α : ℝ}
    (_hα : 1 < α) {y : ℝ → V → ℝ} (hy : IsOdeSolution ϑ α y) {t : ℝ} (ht : 0 ≤ t) (v : V) :
    HasDerivWithinAt (fun s ↦ y s v ^ (-(α - 1))) (-(α - 1) / ∑ u, y t u ^ α) (Ici 0) t := by
  have hpos : ∀ u, 0 < y t u := fun u ↦ (hϑ u).trans_le (hy.ge hϑ t ht u)
  have h := (hy.hasDerivWithinAt_coord ht v).rpow_const (p := -(α - 1)) (Or.inl (hpos v).ne')
  convert h using 1
  have hS : 0 < ∑ u, y t u ^ α :=
    Finset.sum_pos (fun u _ ↦ Real.rpow_pos_of_pos (hpos u) _) Finset.univ_nonempty
  have hkey : y t v ^ α * y t v ^ (-(α - 1) - 1) = 1 := by
    rw [← Real.rpow_add (hpos v)]
    norm_num
  have e : y t v ^ α / (∑ u, y t u ^ α) * -(α - 1) * y t v ^ (-(α - 1) - 1) =
      -(α - 1) / (∑ u, y t u ^ α) * (y t v ^ α * y t v ^ (-(α - 1) - 1)) := by ring
  rw [e, hkey, mul_one]

/-- Along a solution, `Σ_v y_v(t) = Σ_v ϑ_v + t`. -/
theorem IsOdeSolution.sum_eq {ϑ : V → ℝ} (hϑ : ∀ v, 0 < ϑ v) {α : ℝ} {y : ℝ → V → ℝ}
    (hy : IsOdeSolution ϑ α y) : ∀ t, 0 ≤ t → ∑ v, y t v = ∑ v, ϑ v + t := by
  intro t ht
  have key := eq_of_has_deriv_right_eq (a := 0) (b := t + 1) (f := fun s ↦ ∑ v, y s v)
    (g := fun s ↦ ∑ v, ϑ v + s) (f' := fun _ ↦ 1)
    (fun s hs ↦ ?_) (fun s _ ↦ (hasDerivWithinAt_id s _).const_add _)
    ((continuous_finsetSum _ fun v _ ↦ continuous_apply v).comp_continuousOn
      (hy.continuousOn.mono Icc_subset_Ici_self))
    (by fun_prop) (by simp [hy.1])
  · exact key t ⟨ht, by linarith⟩
  · have hpos : ∀ u, 0 < y s u := fun u ↦ (hϑ u).trans_le (hy.ge hϑ s hs.1 u)
    have hS : 0 < ∑ u, y s u ^ α :=
      Finset.sum_pos (fun u _ ↦ Real.rpow_pos_of_pos (hpos u) _) Finset.univ_nonempty
    have := HasDerivWithinAt.fun_sum (u := Finset.univ) (x := s) (s := Ici 0)
      (A := fun v r ↦ y r v) (fun v _ ↦ hy.hasDerivWithinAt_coord hs.1 v)
    have hsum1 : ∑ v, y s v ^ α / ∑ u, y s u ^ α = 1 := by
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, mul_inv_cancel₀ hS.ne']
    rw [hsum1] at this
    exact this.mono (Ici_subset_Ici.mpr hs.1)

/-- Along a solution, `y_v^{−(α−1)} − y_u^{−(α−1)}` is constant. -/
theorem IsOdeSolution.rpow_sub_rpow {ϑ : V → ℝ} (hϑ : ∀ v, 0 < ϑ v) {α : ℝ} (hα : 1 < α)
    {y : ℝ → V → ℝ} (hy : IsOdeSolution ϑ α y) (u v : V) :
    ∀ t, 0 ≤ t → y t v ^ (-(α - 1)) - y t u ^ (-(α - 1)) =
      ϑ v ^ (-(α - 1)) - ϑ u ^ (-(α - 1)) := by
  intro t ht
  have hcont : ∀ w, ContinuousOn (fun s ↦ y s w ^ (-(α - 1))) (Icc 0 (t + 1)) := by
    intro w s hs
    exact (hy.hasDerivWithinAt_rpow hϑ hα hs.1 w).continuousWithinAt.mono Icc_subset_Ici_self
  have key := eq_of_has_deriv_right_eq (a := 0) (b := t + 1)
    (f := fun s ↦ y s v ^ (-(α - 1)) - y s u ^ (-(α - 1)))
    (g := fun _ ↦ ϑ v ^ (-(α - 1)) - ϑ u ^ (-(α - 1))) (f' := fun _ ↦ 0)
    (fun s hs ↦ ?_) (fun s _ ↦ hasDerivWithinAt_const _ _ _)
    ((hcont v).sub (hcont u)) continuousOn_const (by simp [hy.1])
  · exact key t ⟨ht, by linarith⟩
  · have := (hy.hasDerivWithinAt_rpow hϑ hα hs.1 v).sub (hy.hasDerivWithinAt_rpow hϑ hα hs.1 u)
    rw [sub_self] at this
    exact this.mono (Ici_subset_Ici.mpr hs.1)

/-- **Uniqueness** of solutions of (gff:ode) on `[0, ∞)`. -/
theorem ode_solution_unique (ϑ : V → ℝ) (hϑ : ∀ v, 0 < ϑ v) (α : ℝ) (hα : 1 < α)
    (y₁ y₂ : ℝ → V → ℝ) (h₁ : IsOdeSolution ϑ α y₁) (h₂ : IsOdeSolution ϑ α y₂) :
    Set.EqOn y₁ y₂ (Set.Ici 0) := by
  have hβ : 0 < α - 1 := by linarith
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  set a : V → ℝ := fun v ↦ ϑ v ^ (-(α - 1)) with ha
  -- every solution is `Y(σ)` for a `σ` in the domain of the branch
  have hrep : ∀ y, IsOdeSolution ϑ α y → ∀ t, 0 ≤ t → ∃ σ : ℝ,
      (∀ v, (α - 1) * σ < a v) ∧ ∀ v, y t v = odeBranch α (a v) σ := by
    intro y hy t ht
    refine ⟨(a v₀ - y t v₀ ^ (-(α - 1))) / (α - 1), fun v ↦ ?_, fun v ↦ ?_⟩ <;>
    · have hpos : 0 < y t v := (hϑ v).trans_le (hy.ge hϑ t ht v)
      have hdiff := hy.rpow_sub_rpow hϑ hα v₀ v t ht
      have hbase : a v - (α - 1) * ((a v₀ - y t v₀ ^ (-(α - 1))) / (α - 1)) =
          y t v ^ (-(α - 1)) := by
        rw [mul_div_cancel₀ _ hβ.ne']; simp only [ha] at hdiff ⊢; linarith
      first
        | (rw [← sub_pos, hbase]; exact Real.rpow_pos_of_pos hpos _)
        | (rw [odeBranch, hbase, ← Real.rpow_mul hpos.le]
           have : -(α - 1) * (-1 / (α - 1)) = 1 := by field_simp
           rw [this, Real.rpow_one])
  intro t ht
  obtain ⟨σ₁, hd₁, hy₁⟩ := hrep y₁ h₁ t ht
  obtain ⟨σ₂, hd₂, hy₂⟩ := hrep y₂ h₂ t ht
  -- `Θ(σ_i) = t` for both solutions
  have hΘ : ∀ y σ, IsOdeSolution ϑ α y →
      (∀ v, y t v = odeBranch α (a v) σ) → ∑ v, (odeBranch α (a v) σ - ϑ v) = t := by
    intro y σ hy hyσ
    rw [Finset.sum_sub_distrib]
    simp_rw [← hyσ]
    linarith [hy.sum_eq hϑ t ht]
  have e₁ := hΘ y₁ σ₁ h₁ hy₁
  have e₂ := hΘ y₂ σ₂ h₂ hy₂
  have hσ : σ₁ = σ₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v (_ : v ∈ Finset.univ) ↦
        sub_lt_sub_right (odeBranch_lt_odeBranch hα (hd₂ v) hlt) (ϑ v)
      linarith
    · have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v (_ : v ∈ Finset.univ) ↦
        sub_lt_sub_right (odeBranch_lt_odeBranch hα (hd₁ v) hlt) (ϑ v)
      linarith
  funext v
  rw [hy₁ v, hy₂ v, hσ]

/-- **Well-posedness** of (gff:ode): provider for the frozen anchor
`NonlinearVRJP.ode_wellPosed` (exact same statement). -/
theorem ode_wellPosed (ϑ : V → ℝ) (hϑ : ∀ v, 0 < ϑ v) (α : ℝ) (hα : 1 < α) :
    (∃ y : ℝ → V → ℝ, y 0 = ϑ ∧ ∀ t, 0 ≤ t →
      HasDerivWithinAt y (fun v ↦ y t v ^ α / ∑ u, y t u ^ α) (Set.Ici 0) t) ∧
    ∀ y₁ y₂ : ℝ → V → ℝ,
      (y₁ 0 = ϑ ∧ ∀ t, 0 ≤ t →
        HasDerivWithinAt y₁ (fun v ↦ y₁ t v ^ α / ∑ u, y₁ t u ^ α) (Set.Ici 0) t) →
      (y₂ 0 = ϑ ∧ ∀ t, 0 ≤ t →
        HasDerivWithinAt y₂ (fun v ↦ y₂ t v ^ α / ∑ u, y₂ t u ^ α) (Set.Ici 0) t) →
      Set.EqOn y₁ y₂ (Set.Ici 0) :=
  ⟨exists_ode_solution ϑ hϑ α hα, fun y₁ y₂ h₁ h₂ ↦ ode_solution_unique ϑ hϑ α hα y₁ y₂ h₁ h₂⟩

end NonlinearVRJP.Provider
