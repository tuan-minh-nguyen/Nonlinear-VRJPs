/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.HoldingContinuity
public import NonlinearVRJP.Construction.ClockLaw

/-!
# Values before and after a jump

In Proposition 5.1(a) (`paper/main.tex`, lines 874–888 and 897–924) the
integrals are unchanged at a jump. We evaluate each process with a
prescribed terminal vertex and bound its absolute value uniformly over
all vertices and times in a bounded interval.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph

namespace NonlinearVRJP

open Poisson

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [G.LocallyFinite] [DecidableRel G.Adj]
  {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v)
  (hC : ContDiffOn ℝ 1 w (Ici c))

/-- The rate of the bracket at vertex k when the local time vector is z. -/
def bracketAtVertex (G : SimpleGraph V) [G.LocallyFinite] [DecidableRel G.Adj]
    (w : ℝ → ℝ) (i j k : V) (z : V → ℝ) : ℝ :=
  let r := fun v ↦ w (z v)
  ∑ a ∈ G.neighborFinset k, r a * (phiAt G r i j a - phiAt G r i j k) ^ 2

include hconn hw hC in
theorem continuousOn_bracketAtVertex (i j k : V) :
    ContinuousOn (bracketAtVertex G w i j k) {z | ∀ v, c ≤ z v} := by
  have hφ (v : V) := (contDiffOn_phiAt hconn hw hC i j v).continuousOn
  refine continuousOn_finsetSum _ fun a _ ↦ ?_
  have hW : ContinuousOn (fun z : V → ℝ ↦ w (z a)) {z | ∀ v, c ≤ z v} :=
    hC.continuousOn.comp (continuous_apply a).continuousOn fun z hz ↦ hz a
  exact hW.mul (((hφ a).sub (hφ k)).pow 2)

omit [DecidableEq V] in
private lemma exists_bound_vertices (hℓ : ∀ v, c ≤ ℓ v) (T : ℝ)
    {f : V → (V → ℝ) → ℝ} (hf : ∀ k, ContinuousOn (f k) {z | ∀ v, c ≤ z v}) :
    ∃ C ≥ 0, ∀ k z, z ∈ Icc ℓ (fun v ↦ ℓ v + T) → ‖f k z‖ ≤ C := by
  let F := fun z k ↦ f k z
  have hF : ContinuousOn F (Icc ℓ (fun v ↦ ℓ v + T)) :=
    continuousOn_pi.mpr fun k ↦ (hf k).mono fun z hz v ↦ (hℓ v).trans (hz.1 v)
  obtain ⟨C, h⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  exact ⟨max C 0, le_max_right _ _, fun k z hz ↦
    (norm_le_pi_norm (F z) k).trans ((h z hz).trans (le_max_left _ _))⟩

include hw hc hC in
private theorem exists_bound_pairAt (ρ : V) (i j : V) (sq : Bool) {T : ℝ} (hT : 0 ≤ T)
    [Nontrivial V] :
    let g := neighborSet_nonempty_of_connected hconn
    ∃ C ≥ 0, ∀ χ : G.Dart → ℕ → ℝ, (∀ e n, 0 ≤ χ e n) →
      ∀ k t, t ∈ Icc 0 T → |pairAt g c w ℓ ρ χ i j sq k t| ≤ C := by
  intro g
  obtain ⟨B, hB, hφ⟩ := exists_bound_vertices hc T
    (f := fun k z ↦ phiAt G (fun v ↦ w (z v)) i j k)
    (fun k ↦ (contDiffOn_phiAt hconn hw hC i j k).continuousOn)
  obtain ⟨D, hD, hgen⟩ := exists_bound_vertices hc T (continuousOn_phiGenerator hconn hw hC i j)
  obtain ⟨E, hE, hbr⟩ := exists_bound_vertices hc T (continuousOn_bracketAtVertex hconn hw hC i j)
  let A := B + B + D * T
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨max A (A ^ 2 + E * T), hA.trans (le_max_left _ _), ?_⟩
  intro χ hχ k t ht
  let L := fun u v ↦ localTime g w ℓ ρ χ v u
  let X := position g w ℓ ρ χ
  let base := phiAt G (fun v ↦ w (L t v)) i j k - phiAt G (fun v ↦ w (ℓ v)) i j ρ -
    (∫ u in (0 : ℝ)..t, phiGenerator G c w i j (X u) (L u))
  have hL (u) (hu : u ∈ Icc 0 T) : L u ∈ Icc ℓ (fun v ↦ ℓ v + T) :=
    ⟨fun v ↦ (localTime_mem_Icc hw hc hχ v hu.1).1,
      fun v ↦ (localTime_mem_Icc hw hc hχ v hu.1).2.trans (add_le_add_right hu.2 _)⟩
  have h0 : ℓ ∈ Icc ℓ (fun v ↦ ℓ v + T) := ⟨le_rfl, fun _ ↦ le_add_of_nonneg_right hT⟩
  have hI {f : V → (V → ℝ) → ℝ} {C : ℝ} (hC' : 0 ≤ C)
      (hf : ∀ a z, z ∈ Icc ℓ (fun v ↦ ℓ v + T) → ‖f a z‖ ≤ C) :
      ‖∫ u in (0 : ℝ)..t, f (X u) (L u)‖ ≤ C * T := by
    have hb : ‖∫ u in (0 : ℝ)..t, f (X u) (L u)‖ ≤ C * |t - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      rw [uIoc_of_le ht.1]
      exact fun u hu ↦ hf (X u) _ (hL u ⟨hu.1.le, hu.2.trans ht.2⟩)
    rw [sub_zero, abs_of_nonneg ht.1] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left ht.2 hC')
  have hb : ‖base‖ ≤ A := (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (hφ k _ (hL t ht)) (hφ ρ _ h0))) (hI hD hgen))
  rw [← Real.norm_eq_abs]
  cases sq
  · exact hb.trans (le_max_left _ _)
  have hsq : ‖base ^ 2‖ ≤ A ^ 2 := by rw [norm_pow]; gcongr
  exact ((norm_sub_le _ _).trans (add_le_add hsq (hI hE hbr))).trans (le_max_right _ _)

variable [Nontrivial V] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (ρ : V) (χ : G.Dart → ℕ → Ω → ℝ)
  (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "Y" => (fun ω e k ↦ χ e k ω)

include hw hc hC hind hlaw

theorem exists_bound_pairProcess (i j : V) (sq : Bool) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C ≥ 0, ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, |pairProcess g c w ℓ ρ (Y ω) i j sq t| ≤ C := by
  obtain ⟨C, hC', hb⟩ := exists_bound_pairAt hconn hw hc hC ρ i j sq hT
  refine ⟨C, hC', ?_⟩
  filter_upwards [ae_clock_regular hconn P χ hind hlaw] with ω hω
  exact fun t ht ↦ hb (Y ω) hω.1 (position g w ℓ ρ (Y ω) t) t ht

theorem exists_bound_pairJump (i j : V) (sq : Bool) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C ≥ 0, ∀ᵐ ω ∂P, ∀ k a t, t ∈ Icc 0 T → |pairJump g c w ℓ ρ (Y ω) i j sq k a t| ≤ C := by
  obtain ⟨C, hC', hb⟩ := exists_bound_pairAt hconn hw hc hC ρ i j sq hT
  refine ⟨C + C, add_nonneg hC' hC', ?_⟩
  filter_upwards [ae_clock_regular hconn P χ hind hlaw] with ω hω
  intro k a t ht
  rw [pairJump_eq_sub]
  exact (abs_sub _ _).trans (add_le_add (hb (Y ω) hω.1 a t ht) (hb (Y ω) hω.1 k t ht))

end NonlinearVRJP
