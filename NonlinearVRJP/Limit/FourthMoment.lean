/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Limit.Cancellation
public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fourth moments of martingale increments

For tightness in Theorem 1.3 (`paper/main.tex`, lines 2289–2292), we
bound the fourth moment of an increment of the rescaled martingale.
We partition the interval so that every increment has absolute value
at most twice the bound for a jump. We then sum the conditional moment
estimates over this partition.
-/

public section

open MeasureTheory Filter
open scoped NNReal

namespace NonlinearVRJP

private lemma fourth_increment_le {x d m n a D B : ℝ}
    (hd : |d| ≤ 2 * D) (ha : |a| ≤ B) (hn : n = d ^ 2 + 2 * m * d - a) :
    (x + d) ^ 4 ≤ x ^ 4 + d * (4 * x ^ 3 - 2 * m * (8 * x ^ 2 + 12 * D ^ 2)) +
      n * (8 * x ^ 2 + 12 * D ^ 2) + (8 * x ^ 2 + 12 * D ^ 2) * B := by
  have hd₂ := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hd₂
  rw [hn]
  linarith only [mul_le_mul_of_nonneg_left hd₂ (sq_nonneg d), sq_nonneg (d * (x - d)),
    mul_le_mul_of_nonneg_left ((le_abs_self a).trans ha)
      (show 0 ≤ 8 * x ^ 2 + 12 * D ^ 2 by positivity)]

private lemma le_of_short_increments {s t : ℝ≥0} {f : ℝ≥0 → ℝ} {η L : ℝ}
    (hst : s ≤ t) (hη : 0 < η) (hf : f s = 0)
    (h : ∀ u v : ℝ≥0, s ≤ u → u ≤ v → v ≤ t → (v : ℝ) - u ≤ η →
      f v ≤ f u + L * ((v : ℝ) - u)) :
    f t ≤ L * ((t : ℝ) - s) := by
  obtain ⟨m, hm⟩ := exists_lt_nsmul hη ((t : ℝ) - s)
  rw [nsmul_eq_mul] at hm
  suffices ∀ n : ℕ, ∀ v : ℝ≥0, s ≤ v → v ≤ t → (v : ℝ) - s ≤ n * η →
      f v ≤ L * ((v : ℝ) - s) from this m t hst le_rfl hm.le
  intro n
  induction n with
  | zero =>
    intro v hv _ h
    have he : v = s := le_antisymm (NNReal.coe_le_coe.mp
      (le_of_sub_nonpos (by simpa using h))) hv
    simp [he, hf]
  | succ n ih =>
    intro v hv ht hstep
    let u : ℝ≥0 := ⟨max (s : ℝ) ((v : ℝ) - η), s.2.trans (le_max_left _ _)⟩
    have hu : s ≤ u := le_max_left (s : ℝ) _
    have huv : u ≤ v := max_le (NNReal.coe_le_coe.mpr hv) (sub_le_self _ hη.le)
    have hδ : (v : ℝ) - u ≤ η := sub_le_comm.mp (le_max_right _ _)
    have hu' : (u : ℝ) - s ≤ n * η := by
      rw [Nat.cast_succ] at hstep
      exact sub_le_iff_le_add.mpr (max_le (le_add_of_nonneg_left (by positivity)) (by linarith))
    refine (h u v hu huv ht hδ).trans ?_
    linarith only [ih u hu (huv.trans ht) hu']

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝒢 : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}

private lemma integral_fourth_step {s u v : ℝ≥0} {C D B : ℝ}
    (hM : Martingale M 𝒢 P) (hA : Martingale (fun t ω ↦ M t ω ^ 2 - A t ω) 𝒢 P)
    (hsu : s ≤ u) (huv : u ≤ v) (hs : ∀ᵐ ω ∂P, |M s ω| ≤ C)
    (hu : ∀ᵐ ω ∂P, |M u ω| ≤ C)
    (hd : ∀ᵐ ω ∂P, |M v ω - M u ω| ≤ 2 * D ∧ |A v ω - A u ω| ≤ B) :
    (∫ ω, (M v ω - M s ω) ^ 4 ∂P) ≤ (∫ ω, (M u ω - M s ω) ^ 4 ∂P) +
      (8 * (∫ ω, (M u ω - M s ω) ^ 2 ∂P) + 12 * D ^ 2) * B := by
  let X := fun ω ↦ M u ω - M s ω
  let G := fun ω ↦ 8 * X ω ^ 2 + 12 * D ^ 2
  let F := fun ω ↦ 4 * X ω ^ 3 - 2 * M u ω * G ω
  have hX : StronglyMeasurable[𝒢 u] X :=
    (hM.stronglyMeasurable u).sub ((hM.stronglyMeasurable s).mono (𝒢.mono hsu))
  have hG : StronglyMeasurable[𝒢 u] G := ((hX.pow 2).const_mul 8).add_const _
  have hF : StronglyMeasurable[𝒢 u] F :=
    ((hX.pow 3).const_mul 4).sub (((hM.stronglyMeasurable u).const_mul 2).mul hG)
  have hx : ∀ᵐ ω ∂P, |X ω| ≤ C + C := by
    filter_upwards [hs, hu] with ω hs' hu'
    exact (abs_sub _ _).trans (add_le_add hu' hs')
  have hi (k : ℕ) : Integrable (fun ω ↦ X ω ^ k) P := by
    refine Integrable.of_bound ((hX.pow k).mono (𝒢.le u)).aestronglyMeasurable
      ((C + C) ^ k) ?_
    filter_upwards [hx] with ω h
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h _
  let R := 8 * (C + C) ^ 2 + 12 * D ^ 2
  have hg : ∀ᵐ ω ∂P, ‖G ω‖ ≤ R := by
    filter_upwards [hx] with ω h
    dsimp only [G, R]
    rw [Real.norm_of_nonneg (by positivity), ← sq_abs (X ω)]
    gcongr
  have hf : ∀ᵐ ω ∂P, ‖F ω‖ ≤ 4 * (C + C) ^ 3 + 2 * C * R := by
    filter_upwards [hx, hg, hu] with ω hx' hg' hu'
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      gcongr
    · rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      have hC : 0 ≤ C := (abs_nonneg _).trans hu'
      gcongr
  obtain ⟨hiF, hzF⟩ := integral_martingale_sub_smul_eq_zero hM huv hF hf
  obtain ⟨hiG, hzG⟩ := integral_martingale_sub_smul_eq_zero hA huv hG hg
  have hgi : Integrable G P := ((hi 2).const_mul 8).add (integrable_const _)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun ω ↦ by
      change (0 : ℝ) ≤ (M v ω - M s ω) ^ 4
      positivity) ((((hi 4).add hiF).add hiG).add (hgi.mul_const B)) ?_).trans ?_
  · filter_upwards [hd] with ω h
    have he := fourth_increment_le (x := X ω) (m := M u ω)
      (n := (M v ω ^ 2 - A v ω) - (M u ω ^ 2 - A u ω)) h.1 h.2 (by ring)
    rw [show X ω + (M v ω - M u ω) = M v ω - M s ω by unfold X; ring] at he
    exact he
  · rw [integral_add' (((hi 4).add hiF).add hiG) (hgi.mul_const B),
      integral_add' ((hi 4).add hiF) hiG, integral_add' (hi 4) hiF, hzF, hzG, add_zero, add_zero,
      integral_mul_const]
    have hgi' : (∫ ω, G ω ∂P) = 8 * (∫ ω, X ω ^ 2 ∂P) + 12 * D ^ 2 := by
      unfold G
      rw [integral_add ((hi 2).const_mul 8) (integrable_const _), integral_const_mul]
      simp
    rw [hgi']

/-- Under the increment bounds for the normalised martingales, we bound
the fourth moment on every deterministic interval in [0,T]. The first
term is quadratic in the interval length. In the second term the coefficient
of the length tends to zero as the normalisation r tends to infinity. -/
theorem integral_martingale_increment_fourth_le {T s t : ℝ≥0} {K r : ℝ}
    (hM : Martingale M 𝒢 P) (hA : Martingale (fun u ω ↦ M u ω ^ 2 - A u ω) 𝒢 P)
    (h₀ : ∀ᵐ ω ∂P, M 0 ω = 0 ∧ A 0 ω = 0) (hK : 0 < K) (hr : 0 < r)
    (hb : ∀ᵐ ω ∂P, ∀ u v : ℝ≥0, u ≤ v → v ≤ T →
      |A v ω - A u ω| ≤ K * ((v : ℝ) - u) ∧
      |M v ω - M u ω| ≤ K / r + K * r * ((v : ℝ) - u))
    (hst : s ≤ t) (ht : t ≤ T) :
    (∫ ω, (M t ω - M s ω) ^ 4 ∂P) ≤
      8 * K ^ 2 * ((t : ℝ) - s) ^ 2 + 12 * (K / r) ^ 2 * K * ((t : ℝ) - s) := by
  have hbound (u : ℝ≥0) (hu : u ≤ T) : ∀ᵐ ω ∂P, |M u ω| ≤ K / r + K * r * T := by
    filter_upwards [h₀, hb] with ω he h
    have hm := (h 0 u zero_le hu).2
    rw [he.1, sub_zero, NNReal.coe_zero, sub_zero] at hm
    exact hm.trans (by gcongr)
  have hint (u : ℝ≥0) (hu : u ≤ T) : Integrable (A u) P := by
    have hi := hM.integrable u
    have hs := hi.bdd_mul hi.aestronglyMeasurable (c := K / r + K * r * T)
      (by simpa only [Real.norm_eq_abs] using hbound u hu)
    simpa only [← sq, sub_sub_cancel] using hs.sub' (hA.integrable u)
  have hs := hbound s (hst.trans ht)
  have hmean (u : ℝ≥0) (hu : s ≤ u) (hut : u ≤ t) :
      (∫ ω, (M u ω - M s ω) ^ 2 ∂P) ≤ K * ((t : ℝ) - s) := by
    rw [integral_sq_sub_eq_integral_sub hM hA hu hs (hbound u (hut.trans ht))]
    have he : (fun ω ↦ A u ω - A s ω) ≤ᵐ[P] fun _ ↦ K * ((t : ℝ) - s) := by
      filter_upwards [hb] with ω h
      exact ((le_abs_self _).trans (h s u hu (hut.trans ht)).1).trans (by gcongr)
    simpa using integral_mono_ae ((hint u (hut.trans ht)).sub' (hint s (hst.trans ht)))
      (integrable_const _) he
  let L := (8 * (K * ((t : ℝ) - s)) + 12 * (K / r) ^ 2) * K
  have he : 8 * K ^ 2 * ((t : ℝ) - s) ^ 2 + 12 * (K / r) ^ 2 * K * ((t : ℝ) - s) =
      L * ((t : ℝ) - s) := by unfold L; ring
  rw [he]
  refine le_of_short_increments (f := fun u ↦ ∫ ω, (M u ω - M s ω) ^ 4 ∂P)
    (η := K / r / (K * r)) hst (by positivity) (by simp) ?_
  intro u v hu huv hv hδ
  have hd : ∀ᵐ ω ∂P, |M v ω - M u ω| ≤ 2 * (K / r) ∧
      |A v ω - A u ω| ≤ K * ((v : ℝ) - u) := by
    filter_upwards [hb] with ω h
    obtain ⟨ha, hm⟩ := h u v huv (hv.trans ht)
    refine ⟨hm.trans ?_, ha⟩
    rw [two_mul, mul_comm (K * r)]
    exact add_le_add le_rfl ((le_div_iff₀ (mul_pos hK hr)).mp hδ)
  refine (integral_fourth_step hM hA hu huv hs (hbound u ((huv.trans hv).trans ht)) hd).trans ?_
  unfold L
  rw [mul_assoc _ K ((v : ℝ) - u)]
  have hpos := mul_nonneg hK.le (sub_nonneg.mpr (NNReal.coe_le_coe.mpr huv))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left (hmean u hu (huv.trans hv)) (by norm_num)) le_rfl) hpos)

end NonlinearVRJP
