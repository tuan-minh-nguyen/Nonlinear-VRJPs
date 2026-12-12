/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Existence for the ODE of Theorem 1.3

Source: `paper/main.tex`, (gff:ode) line 158 and lines 2232–2249.

For `α > 1` and `ϑ ∈ (0, ∞)^V` we construct a solution of
`y_v' = y_v^α / Σ_u y_u^α`, `y(0) = ϑ` on `[0, ∞)`.

Proof route (conserved quantities, paper line 2249): along a solution the quantities
`Φ(y_v) = y_v^{1−α}/(α−1)` decrease at the common rate `1/Σ_u y_u^α`. Hence
`y_v(t) = Y_v(σ(t))` with the explicit branch `Y_v(σ) = (ϑ_v^{1−α} − (α−1)σ)^{−1/(α−1)}`.
Since `Y_v' = Y_v^α`, the scalar time change `σ` is the inverse of
`Θ(σ) = Σ_v (Y_v(σ) − ϑ_v)`, which is strictly increasing and tends to `+∞` at the
blow-up point. Its inverse `g` is continuous with `g' = 1/Σ_v Y_v^α`, and `y = Y ∘ g`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set Finset

namespace NonlinearVRJP.Provider

/-- The explicit branch `Y(σ) = (a − (α−1)σ)^{−1/(α−1)}`. -/
def odeBranch (α a σ : ℝ) : ℝ := (a - (α - 1) * σ) ^ (-1 / (α - 1))

theorem odeBranch_pos {α a σ : ℝ} (h : (α - 1) * σ < a) : 0 < odeBranch α a σ :=
  Real.rpow_pos_of_pos (by linarith) _

theorem hasDerivAt_odeBranch {α a σ : ℝ} (hα : 1 < α) (h : (α - 1) * σ < a) :
    HasDerivAt (fun s ↦ odeBranch α a s) (odeBranch α a σ ^ α) σ := by
  have hβ : α - 1 ≠ 0 := by linarith
  have hb : 0 < a - (α - 1) * σ := by linarith
  have h1 : HasDerivAt (fun s ↦ a - (α - 1) * s) (-((α - 1) * 1)) σ :=
    ((hasDerivAt_id σ).const_mul (α - 1)).const_sub a
  have h2 := h1.rpow_const (p := -1 / (α - 1)) (Or.inl hb.ne')
  show HasDerivAt (fun s ↦ (a - (α - 1) * s) ^ (-1 / (α - 1))) _ σ
  convert h2 using 1
  rw [odeBranch, ← Real.rpow_mul hb.le]
  have hc : -((α - 1) * 1) * (-1 / (α - 1)) = 1 := by field_simp
  rw [hc, one_mul]
  congr 1
  field_simp
  ring

theorem odeBranch_zero {α x : ℝ} (hα : 1 < α) (hx : 0 < x) :
    odeBranch α (x ^ (-(α - 1))) 0 = x := by
  have hβ : α - 1 ≠ 0 := by linarith
  rw [odeBranch, mul_zero, sub_zero, ← Real.rpow_mul hx.le]
  have : -(α - 1) * (-1 / (α - 1)) = 1 := by field_simp
  rw [this, Real.rpow_one]

theorem odeBranch_lt_odeBranch {α a σ₁ σ₂ : ℝ} (hα : 1 < α) (h₂ : (α - 1) * σ₂ < a)
    (h12 : σ₁ < σ₂) : odeBranch α a σ₁ < odeBranch α a σ₂ := by
  have hβ : 0 < α - 1 := by linarith
  refine Real.rpow_lt_rpow_of_neg (by linarith) (by nlinarith) ?_
  exact div_neg_of_neg_of_pos (by norm_num) hβ

variable {V : Type*} [Fintype V] [Nonempty V]

/-- **Existence** of a solution of (gff:ode) on `[0, ∞)`. -/
theorem exists_ode_solution (ϑ : V → ℝ) (hϑ : ∀ v, 0 < ϑ v) (α : ℝ) (hα : 1 < α) :
    ∃ y : ℝ → V → ℝ, y 0 = ϑ ∧ ∀ t, 0 ≤ t →
      HasDerivWithinAt y (fun v ↦ y t v ^ α / ∑ u, y t u ^ α) (Set.Ici 0) t := by
  have hβ : 0 < α - 1 := by linarith
  set a : V → ℝ := fun v ↦ ϑ v ^ (-(α - 1)) with ha_def
  have ha : ∀ v, 0 < a v := fun v ↦ Real.rpow_pos_of_pos (hϑ v) _
  obtain ⟨v₀, hv₀⟩ := Finite.exists_min a
  set σs := a v₀ / (α - 1) with hσs
  have hσs_pos : 0 < σs := div_pos (ha v₀) hβ
  -- domain of the branch: `σ < σs`
  have hdom : ∀ σ, σ < σs → ∀ v, (α - 1) * σ < a v := by
    intro σ hσ v
    have : (α - 1) * σ < a v₀ := by
      rw [hσs, lt_div_iff₀ hβ] at hσ; linarith
    linarith [hv₀ v]
  set Θ : ℝ → ℝ := fun σ ↦ ∑ v, (odeBranch α (a v) σ - ϑ v) with hΘ
  set S : ℝ → ℝ := fun σ ↦ ∑ v, odeBranch α (a v) σ ^ α with hS
  have hS_pos : ∀ σ, σ < σs → 0 < S σ := fun σ hσ ↦
    Finset.sum_pos (fun v _ ↦ Real.rpow_pos_of_pos (odeBranch_pos (hdom σ hσ v)) _)
      Finset.univ_nonempty
  have hΘ_deriv : ∀ σ, σ < σs → HasDerivAt Θ (S σ) σ := by
    intro σ hσ
    have := HasDerivAt.sum (u := Finset.univ) (A := fun v s ↦ odeBranch α (a v) s - ϑ v)
      (fun v _ ↦ (hasDerivAt_odeBranch hα (hdom σ hσ v)).sub_const (ϑ v))
    convert this using 1
    funext s
    simp only [hΘ, Finset.sum_apply]
  have hΘ_cont : ContinuousOn Θ (Iio σs) := fun σ hσ ↦
    (hΘ_deriv σ hσ).continuousAt.continuousWithinAt
  have hΘ_mono : StrictMonoOn Θ (Iio σs) := by
    intro σ₁ _ σ₂ h₂ h12
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ ↦
      sub_lt_sub_right (odeBranch_lt_odeBranch hα (hdom σ₂ h₂ v) h12) _
  have hΘ0 : Θ 0 = 0 := by
    simp only [hΘ, ha_def]
    exact Finset.sum_eq_zero fun v _ ↦ by rw [odeBranch_zero hα (hϑ v), sub_self]
  -- `Θ → ∞` at the blow-up point
  have hΘ_top : Tendsto Θ (𝓝[<] σs) atTop := by
    have hbase : Tendsto (fun σ ↦ a v₀ - (α - 1) * σ) (𝓝[<] σs) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : a v₀ - (α - 1) * σs = 0 := by rw [hσs]; field_simp; ring
        rw [← this]
        exact ((continuous_const.sub (continuous_const.mul continuous_id)).tendsto σs).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with σ hσ
        exact sub_pos.mpr (hdom σ hσ v₀)
    have hY : Tendsto (fun σ ↦ odeBranch α (a v₀) σ) (𝓝[<] σs) atTop :=
      (tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num) hβ)).comp hbase
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-∑ v, ϑ v) hY)
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hle : odeBranch α (a v₀) σ ≤ ∑ v, odeBranch α (a v) σ :=
      Finset.single_le_sum (f := fun v ↦ odeBranch α (a v) σ)
        (fun v _ ↦ (odeBranch_pos (hdom σ hσ v)).le) (Finset.mem_univ v₀)
    simp only [hΘ, Finset.sum_sub_distrib]
    linarith
  -- surjectivity of `Θ` from `(-1, σs)` onto `(Θ(-1), ∞)`
  have hm1 : (-1 : ℝ) < σs := by linarith
  have hΘm1 : Θ (-1) < 0 := by
    rw [← hΘ0]; exact hΘ_mono hm1 hσs_pos (by norm_num)
  have hsurj : ∀ t, Θ (-1) < t → ∃ σ ∈ Ioo (-1) σs, Θ σ = t := by
    intro t ht
    obtain ⟨b, hbt, hbI⟩ := ((hΘ_top.eventually (eventually_ge_atTop t)).and
      (Ioo_mem_nhdsLT hm1)).exists
    have hcont : ContinuousOn Θ (Icc (-1) b) :=
      hΘ_cont.mono fun σ hσ ↦ lt_of_le_of_lt hσ.2 hbI.2
    obtain ⟨σ, hσ, hσt⟩ := intermediate_value_Icc hbI.1.le hcont ⟨ht.le, hbt⟩
    refine ⟨σ, ⟨lt_of_le_of_ne hσ.1 ?_, lt_of_le_of_lt hσ.2 hbI.2⟩, hσt⟩
    rintro rfl
    exact absurd hσt (ne_of_lt ht)
  -- the inverse `g`
  set g : ℝ → ℝ := fun t ↦
    if h : Θ (-1) < t then Classical.choose (hsurj t h) else 0 with hg_def
  have hg_spec : ∀ t, Θ (-1) < t → g t ∈ Ioo (-1) σs ∧ Θ (g t) = t := by
    intro t ht
    simp only [hg_def, ht, ↓reduceDIte]
    exact Classical.choose_spec (hsurj t ht)
  have hg_lt : ∀ t, Θ (-1) < t → g t < σs := fun t ht ↦ (hg_spec t ht).1.2
  have hΘ_inj : ∀ σ₁ σ₂, σ₁ < σs → σ₂ < σs → Θ σ₁ = Θ σ₂ → σ₁ = σ₂ :=
    fun σ₁ σ₂ h₁ h₂ h ↦ hΘ_mono.injOn h₁ h₂ h
  have hg_mono : StrictMonoOn g (Ioi (Θ (-1))) := by
    intro t₁ h₁ t₂ h₂ h12
    by_contra hle
    push Not at hle
    have := hΘ_mono.monotoneOn (hg_lt t₂ h₂) (hg_lt t₁ h₁) hle
    rw [(hg_spec t₁ h₁).2, (hg_spec t₂ h₂).2] at this
    linarith
  have hg_image : Ioo (-1) σs ⊆ g '' Ioi (Θ (-1)) := by
    intro σ hσ
    have hΘσ : Θ (-1) < Θ σ := hΘ_mono hm1 hσ.2 hσ.1
    exact ⟨Θ σ, hΘσ, hΘ_inj _ _ (hg_lt _ hΘσ) hσ.2 (hg_spec _ hΘσ).2⟩
  have hg_cont : ∀ t, Θ (-1) < t → ContinuousAt g t := fun t ht ↦
    hg_mono.continuousAt_of_image_mem_nhds (Ioi_mem_nhds ht)
      (mem_of_superset (Ioo_mem_nhds (hg_spec t ht).1.1 (hg_spec t ht).1.2) hg_image)
  have hg_deriv : ∀ t, Θ (-1) < t → HasDerivAt g (S (g t))⁻¹ t := fun t ht ↦
    HasDerivAt.of_local_left_inverse (hg_cont t ht) (hΘ_deriv _ (hg_lt t ht))
      (hS_pos _ (hg_lt t ht)).ne'
      (eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ (hg_spec s hs).2)
  have hg0 : g 0 = 0 := hΘ_inj _ _ (hg_lt 0 hΘm1) hσs_pos (by rw [(hg_spec 0 hΘm1).2, hΘ0])
  -- the solution
  refine ⟨fun t v ↦ odeBranch α (a v) (g t), ?_, fun t ht ↦ ?_⟩
  · funext v
    simp only [hg0, ha_def]
    exact odeBranch_zero hα (hϑ v)
  · have ht' : Θ (-1) < t := lt_of_lt_of_le hΘm1 ht
    refine (hasDerivAt_pi.mpr fun v ↦ ?_).hasDerivWithinAt
    have := (hasDerivAt_odeBranch hα (hdom _ (hg_lt t ht') v)).comp t (hg_deriv t ht')
    simpa [hS, div_eq_mul_inv, Function.comp_def] using this

end NonlinearVRJP.Provider
