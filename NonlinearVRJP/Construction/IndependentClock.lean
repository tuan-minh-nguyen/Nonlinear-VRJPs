/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.ClockLaw
public import NonlinearVRJP.Construction.Measurability

/-!
# Independence after replacing one clock

For the coupling in the proof of Theorem 1.2(b) (`paper/main.tex`,
lines 2172–2183), we will exclude ties at every jump of the original
construction. If we replace a fixed clock by a constant, the new
residuals are independent of the original value of that clock.
-/

public section

open Set Filter MeasureTheory ProbabilityTheory SimpleGraph

namespace NonlinearVRJP

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma ae_ne_expMeasure_of_indep {X Y : Ω → ℝ}
    (hi : IndepFun X Y P) (hX : HasLaw X (expMeasure 1) P) (hY : AEMeasurable Y P) :
    ∀ᵐ ω ∂P, X ω ≠ Y ω := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hm := hX.aemeasurable.prodMk hY
  refine ae_of_ae_map hm (p := fun x ↦ x.1 ≠ x.2) ?_
  rw [hi.map_prod_eq_prod_map_map hX.aemeasurable hY, hX.map_eq, ae_iff]
  simp only [not_not]
  rw [Measure.prod_apply_symm (measurableSet_eq_fun measurable_fst measurable_snd)]
  have h (y : ℝ) : expMeasure 1 ((fun x ↦ (x,y)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
    change expMeasure 1 {y} = 0
    exact withDensity_absolutelyContinuous _ _ (measure_singleton y)
  simp only [h, lintegral_zero]

omit [IsProbabilityMeasure P] in
private lemma indepFun_replace {ι : Type*} [Countable ι] [DecidableEq ι] {X : ι → Ω → ℝ}
    (hi : iIndepFun X P) (hm : ∀ i, AEMeasurable (X i) P) (k : ι) (b : ℝ) :
    IndepFun (X k) (fun ω i ↦ if i = k then b else X i ω) P := by
  let U := ({k} : Set ι)ᶜ
  let F (x : U → ℝ) (i : ι) := if h : i = k then b else x ⟨i, h⟩
  have hF : Measurable F := by
    refine Measurable.of_eval fun i ↦ ?_
    by_cases h : i = k
    · simp only [F, dite_eq_left h]
      exact measurable_const
    · simp only [F, dite_eq_right h]
      exact measurable_pi_apply _
  have hi' := hi.congr fun i ↦ (hm i).ae_eq_mk
  have hh := hi'.indepFun_set {k} U disjoint_compl_right fun i ↦ (hm i).measurable_mk
  refine (hh.comp (measurable_pi_apply (⟨k,rfl⟩ : ({k} : Set ι))) hF).congr
    (hm k).ae_eq_mk.symm ?_
  filter_upwards [ae_all_iff.mpr fun i ↦ (hm i).ae_eq_mk] with ω hω
  ext i
  simp only [F, Function.comp_apply]
  split <;> simp_all only

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] [Countable V]
  {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ} {χ : G.Dart → ℕ → Ω → ℝ}

/-- Almost surely the value of a clock is different from the difference
between a fixed replacement and the resulting residual at any fixed step. -/
theorem ae_ne_replaced_residual_of_measurable [DecidableEq (G.Dart × ℕ)]
    (hG : ∀ v, (G.neighborSet v).Nonempty) (ρ : V)
    (hw : ∀ t, c ≤ t → 0 < w t) (hwm : Measurable (fun t ↦ w (max c t))) (hc : ∀ v, c ≤ ℓ v)
    (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)
    (e : G.Dart) (k n b : ℕ) :
    ∀ᵐ ω ∂P, χ e k ω ≠ b - (skeleton hG w ℓ ρ
      (fun d j ↦ if (d,j) = (e,k) then (b : ℝ) else χ d j ω) n).residual e := by
  let : MeasurableSpace V := ⊤
  let : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  have : Countable G.Dart := Dart.toProd_injective.countable
  let X := fun p : G.Dart × ℕ ↦ χ p.1 p.2
  let Y := fun ω (p : G.Dart × ℕ) ↦ if p = (e,k) then (b : ℝ) else X p ω
  have hx (p : G.Dart × ℕ) : AEMeasurable (X p) P := (hlaw p.1 p.2).aemeasurable
  have hy : AEMeasurable Y P := by
    refine AEMeasurable.of_eval fun p ↦ ?_
    by_cases h : p = (e,k)
    · simp only [Y, ite_eq_left h]
      exact aemeasurable_const
    · simp only [Y, ite_eq_right h]
      exact hx p
  have hnn : ∀ᵐ y ∂P.map Y, ∀ d j, 0 ≤ y (d,j) := by
    refine (ae_map_iff hy ?_).mpr ?_
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun d ↦ MeasurableSet.iInter fun j ↦
        measurableSet_le measurable_const (measurable_pi_apply (d,j))
    · have hp : ∀ᵐ ω ∂P, ∀ d j, 0 < χ d j ω :=
        ae_all_iff.mpr fun d ↦ ae_all_iff.mpr fun j ↦ ae_pos_of_hasLaw_expMeasure (hlaw d j)
      filter_upwards [hp] with ω hω d j
      unfold Y
      split
      · exact Nat.cast_nonneg _
      · exact (hω d j).le
  let F := fun y : G.Dart × ℕ → ℝ ↦ (b : ℝ) -
    (skeleton hG w ℓ ρ (fun d j ↦ y (d,j)) n).residual e
  have hF : AEMeasurable F (P.map Y) :=
    aemeasurable_const.sub ((aemeasurable_skeleton_of_measurable (χ := fun d j (y : G.Dart × ℕ → ℝ) ↦ y (d,j))
      hG ρ hw hwm hc (fun d j ↦ (measurable_pi_apply _).aemeasurable) hnn n).2.2.2.1 e)
  have hi : IndepFun (χ e k) Y P := indepFun_replace hind hx (e,k) b
  exact ae_ne_expMeasure_of_indep (hi.comp₀ (hx (e,k)) hy measurable_id.aemeasurable hF)
    (hlaw e k) (hF.comp_aemeasurable hy)

/-- Absence of ties for nondecreasing reinforcement. -/
theorem ae_ne_replaced_residual [DecidableEq (G.Dart × ℕ)]
    (hG : ∀ v, (G.neighborSet v).Nonempty) (ρ : V)
    (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Ici c)) (hc : ∀ v, c ≤ ℓ v)
    (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)
    (e : G.Dart) (k n b : ℕ) :
    ∀ᵐ ω ∂P, χ e k ω ≠ b - (skeleton hG w ℓ ρ
      (fun d j ↦ if (d,j) = (e,k) then (b : ℝ) else χ d j ω) n).residual e :=
  ae_ne_replaced_residual_of_measurable
    hG ρ hw (measurable_weight_max_of_monotoneOn hm) hc hind hlaw e k n b

end NonlinearVRJP
