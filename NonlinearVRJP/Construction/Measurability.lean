/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.Skeleton
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Measurability of the jump chain

We verify measurability of the recursion in `paper/main.tex`, lines 225–266.
At a fixed vertex the chosen minimiser depends only on the nonempty set of
minimisers. This set takes finitely many values, including on ties.
For Proposition 2.2 (lines 316–323) we allow measurable reinforcement on
the range of possible local times.
-/

public section

noncomputable section

open SimpleGraph MeasureTheory Set

namespace NonlinearVRJP

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem aemeasurable_select {ι β : Type*} [MeasurableSpace ι]
    [Countable ι] [MeasurableSingletonClass ι] [MeasurableSpace β] {i : Ω → ι}
    {f : ι → Ω → β} (hi : AEMeasurable i P) (hf : ∀ j, AEMeasurable (f j) P) :
    AEMeasurable (fun ω ↦ f (i ω) ω) P := by
  have hcov : (⋃ j, {ω | i ω = j}) = univ := by ext; simp
  have h : AEMeasurable (fun ω ↦ f (i ω) ω) (P.restrict (⋃ j, {ω | i ω = j})) := by
    refine AEMeasurable.iUnion fun j ↦ (hf j).restrict.congr ?_
    filter_upwards [ae_restrict_mem₀ (hi.eq_const j).setOf] with ω hω
    change i ω = j at hω
    rw [hω]
  rwa [hcov, Measure.restrict_univ] at h

private theorem aemeasurable_ite {β : Type*} [MeasurableSpace β] {p : Ω → Prop}
    [DecidablePred p] {f g : Ω → β} (hp : AEMeasurable p P)
    (hf : AEMeasurable f P) (hg : AEMeasurable g P) :
    AEMeasurable (fun ω ↦ if p ω then f ω else g ω) P := by
  classical
  have h := aemeasurable_select (f := fun b : Prop ↦ if b then f else g) hp
    (fun b ↦ by split <;> assumption)
  convert h using 1
  ext ω
  by_cases hω : p ω <;> simp [hω]

private theorem aemeasurable_choose_min {ι : Type*} [Finite ι] [MeasurableSpace ι]
    (f : Ω → ι → ℝ) (hf : ∀ i, AEMeasurable (fun ω ↦ f ω i) P)
    (hmin : ∀ ω, ∃ i, ∀ j, f ω i ≤ f ω j) :
    AEMeasurable (fun ω ↦ Classical.choose (hmin ω)) P := by
  let M : Ω → Set ι := fun ω ↦ {i | ∀ j, f ω i ≤ f ω j}
  have hM : AEMeasurable M P := by
    apply AEMeasurable.of_mem
    intro i
    exact AEMeasurable.forall (p := fun j ω ↦ f ω i ≤ f ω j)
      fun j ↦ nullMeasurableSet_setOfPred.mp (nullMeasurableSet_le (hf i) (hf j))
  let pick : {s : Set ι // s.Nonempty} → ι := fun s ↦ Classical.choose s.2
  exact (measurable_of_countable pick).comp_aemeasurable
    (hM.subtype_mk (s := {s : Set ι | s.Nonempty}) (hfs := fun ω ↦ hmin ω))

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] [Countable V]
  [MeasurableSpace V] [MeasurableSingletonClass V] {hG : ∀ v, (G.neighborSet v).Nonempty}
  {w : ℝ → ℝ} {s : Ω → SkeletonState G}

/-- Measurability of the holding time and destination of a jump. -/
theorem aemeasurable_next_holding (hpos : AEMeasurable (fun ω ↦ (s ω).pos) P)
    (hres : ∀ e, AEMeasurable (fun ω ↦ (s ω).residual e) P)
    (hw : ∀ v, AEMeasurable (fun ω ↦ w ((s ω).localTime v)) P) :
    AEMeasurable (fun ω ↦ ((s ω).next hG w : V)) P ∧
    AEMeasurable (fun ω ↦ (s ω).holdingTime hG w) P := by
  let R := fun (v : V) (ω : Ω) (u : G.neighborSet v) ↦
    (s ω).residual ⟨(v, u), u.2⟩ / w ((s ω).localTime u)
  have hR (v : V) (u : G.neighborSet v) : AEMeasurable (fun ω ↦ R v ω u) P :=
    (hres ⟨(v, u), u.2⟩).div (hw u)
  have hmin (v : V) (ω : Ω) : ∃ u, ∀ j, R v ω u ≤ R v ω j := by
    have := (hG v).to_subtype
    obtain ⟨u, _, hu⟩ := Finset.univ.exists_min_image (R v ω) Finset.univ_nonempty
    exact ⟨u, fun j ↦ hu j (Finset.mem_univ _)⟩
  let dest := fun v ω ↦ Classical.choose (hmin v ω)
  have hm (v : V) : AEMeasurable (dest v) P := aemeasurable_choose_min (R v) (hR v) (hmin v)
  constructor
  · exact aemeasurable_select (f := fun v ω ↦ (dest v ω : V)) hpos
      fun v ↦ measurable_subtype_coe.comp_aemeasurable (hm v)
  · exact aemeasurable_select (f := fun v ω ↦ R v ω (dest v ω)) hpos fun v ↦
      aemeasurable_select (f := fun u ω ↦ R v ω u) (hm v) (hR v)

variable {ℓ : V → ℝ} {χ : G.Dart → ℕ → Ω → ℝ} {c : ℝ}

/-- Measurability of the jump times, positions, local times, residual clocks and
numbers of jumps of the strong construction. -/
theorem aemeasurable_skeleton_of_measurable (hG : ∀ v, (G.neighborSet v).Nonempty) (ρ : V)
    (hw : ∀ t, c ≤ t → 0 < w t) (hm : Measurable (fun t ↦ w (max c t))) (hc : ∀ v, c ≤ ℓ v)
    (hχ : ∀ e j, AEMeasurable (χ e j) P) (hnn : ∀ᵐ ω ∂P, ∀ e j, 0 ≤ χ e j ω) (n : ℕ) :
    let S := fun ω ↦ skeleton hG w ℓ ρ (fun e i ↦ χ e i ω) n
    AEMeasurable (fun ω ↦ (S ω).time) P ∧ AEMeasurable (fun ω ↦ (S ω).pos) P ∧
    (∀ v, AEMeasurable (fun ω ↦ (S ω).localTime v) P) ∧
    (∀ e, AEMeasurable (fun ω ↦ (S ω).residual e) P) ∧
    (∀ e, AEMeasurable (fun ω ↦ (S ω).jumps e) P) := by
  classical
  induction n with
  | zero =>
    exact ⟨aemeasurable_const, aemeasurable_const, fun _ ↦ aemeasurable_const,
      fun e ↦ hχ e 0, fun _ ↦ aemeasurable_const⟩
  | succ n ih =>
    let S := fun ω ↦ skeleton hG w ℓ ρ (fun e i ↦ χ e i ω) n
    obtain ⟨ht, hx, hL, hr, hj⟩ := ih
    have hwL (v) : AEMeasurable (fun ω ↦ w ((S ω).localTime v)) P := by
      refine (hm.comp_aemeasurable (hL v)).congr ?_
      filter_upwards [hnn] with ω hω
      have hle := (hc v).trans ((admissible_skeleton (hG := hG) (ρ := ρ) hw hc hω n).2 v)
      exact congrArg w (max_eq_right hle)
    obtain ⟨hnext, hhold⟩ := aemeasurable_next_holding (s := S) (hG := hG) hx hr hwL
    simp only [skeleton_succ, SkeletonState.step]
    refine ⟨ht.add hhold, hnext, fun v ↦ ?_, fun e ↦ ?_, fun e ↦ ?_⟩
    · have heq : (fun ω ↦ Function.update (S ω).localTime (S ω).pos
          ((S ω).localTime (S ω).pos + (S ω).holdingTime hG w) v) =
          (fun ω ↦ if (S ω).pos = v then (S ω).localTime v + (S ω).holdingTime hG w
            else (S ω).localTime v) := by
        funext ω
        by_cases h : (S ω).pos = v
        · rw [h, Function.update_self, ite_eq_left rfl]
        · rw [Function.update_of_ne (Ne.symm h), ite_eq_right h]
      exact heq.symm ▸ aemeasurable_ite (hx.eq_const v) ((hL v).add hhold) (hL v)
    · have hread := aemeasurable_select (f := fun j ↦ χ e (j + 1)) (hj e)
        (fun j ↦ hχ e (j + 1))
      exact aemeasurable_ite (hx.const_eq e.fst)
        (aemeasurable_ite (hnext.const_eq e.snd) hread ((hr e).sub ((hwL e.snd).mul hhold))) (hr e)
    · exact aemeasurable_ite ((hx.const_eq e.fst).and (hnext.const_eq e.snd))
        ((hj e).add aemeasurable_const) (hj e)

/-- A nondecreasing reinforcement law above c is measurable after extension
by the value w(c) below c. -/
theorem measurable_weight_max_of_monotoneOn (hm : MonotoneOn w (Ici c)) :
    Measurable (fun t ↦ w (max c t)) := by
  have h : Monotone (fun t ↦ w (max c t)) :=
    fun _ _ ht ↦ hm (le_max_left _ _) (le_max_left _ _) (max_le_max_left c ht)
  exact h.measurable

/-- Measurability of the jump chain for nondecreasing reinforcement. -/
theorem aemeasurable_skeleton (hG : ∀ v, (G.neighborSet v).Nonempty) (ρ : V)
    (hw : ∀ t, c ≤ t → 0 < w t) (hmono : MonotoneOn w (Ici c)) (hc : ∀ v, c ≤ ℓ v)
    (hχ : ∀ e j, AEMeasurable (χ e j) P) (hnn : ∀ᵐ ω ∂P, ∀ e j, 0 ≤ χ e j ω) (n : ℕ) :
    let S := fun ω ↦ skeleton hG w ℓ ρ (fun e i ↦ χ e i ω) n
    AEMeasurable (fun ω ↦ (S ω).time) P ∧ AEMeasurable (fun ω ↦ (S ω).pos) P ∧
    (∀ v, AEMeasurable (fun ω ↦ (S ω).localTime v) P) ∧
    (∀ e, AEMeasurable (fun ω ↦ (S ω).residual e) P) ∧
    (∀ e, AEMeasurable (fun ω ↦ (S ω).jumps e) P) :=
  aemeasurable_skeleton_of_measurable hG ρ hw
    (measurable_weight_max_of_monotoneOn hmono) hc hχ hnn n

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- Any set of vertices can be tested at a fixed jump number. -/
theorem nullMeasurableSet_skeleton_pos (hG : ∀ v, (G.neighborSet v).Nonempty) (ρ : V)
    (hw : ∀ t, c ≤ t → 0 < w t) (hmono : MonotoneOn w (Ici c)) (hc : ∀ v, c ≤ ℓ v)
    (hχ : ∀ e j, AEMeasurable (χ e j) P) (hnn : ∀ᵐ ω ∂P, ∀ e j, 0 ≤ χ e j ω)
    (n : ℕ) (U : Set V) :
    NullMeasurableSet {ω | (skeleton hG w ℓ ρ (fun e i ↦ χ e i ω) n).pos ∈ U} P := by
  let : MeasurableSpace V := ⊤
  let : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  exact (aemeasurable_skeleton hG ρ hw hmono hc hχ hnn n).2.1.nullMeasurable
    (show MeasurableSet U from trivial)

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- Measurability of `L(v,t)`, also for a random time `t`. -/
theorem aemeasurable_localTime (hG : ∀ v, (G.neighborSet v).Nonempty) (ρ : V)
    (hw : ∀ t, c ≤ t → 0 < w t) (hmono : MonotoneOn w (Ici c)) (hc : ∀ v, c ≤ ℓ v)
    (hχ : ∀ e j, AEMeasurable (χ e j) P) (hnn : ∀ᵐ ω ∂P, ∀ e j, 0 ≤ χ e j ω)
    (v : V) {t : Ω → ℝ} (ht : AEMeasurable t P) :
    AEMeasurable (fun ω ↦ localTime hG w ℓ ρ (fun e i ↦ χ e i ω) v (t ω)) P := by
  let : MeasurableSpace V := ⊤
  let : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  classical
  have hm := aemeasurable_skeleton hG ρ hw hmono hc hχ hnn
  unfold localTime
  refine AEMeasurable.add aemeasurable_const (AEMeasurable.tsum ?_)
  intro n
  exact aemeasurable_ite ((hm n).2.1.eq_const v)
    (((hm (n + 1)).1.min ht).sub ((hm n).1.min ht)) aemeasurable_const

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- Measurability of the total local time, possibly infinite. -/
theorem aemeasurable_totalLocalTime (hG : ∀ v, (G.neighborSet v).Nonempty) (ρ : V)
    (hw : ∀ t, c ≤ t → 0 < w t) (hmono : MonotoneOn w (Ici c)) (hc : ∀ v, c ≤ ℓ v)
    (hχ : ∀ e j, AEMeasurable (χ e j) P) (hnn : ∀ᵐ ω ∂P, ∀ e j, 0 ≤ χ e j ω) (v : V) :
    AEMeasurable (fun ω ↦ totalLocalTime hG w ℓ ρ (fun e i ↦ χ e i ω) v) P := by
  let : MeasurableSpace V := ⊤
  let : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  unfold totalLocalTime
  apply AEMeasurable.iSup
  exact fun n ↦ ((aemeasurable_skeleton hG ρ hw hmono hc hχ hnn n).2.2.1 v).ennreal_ofReal

end NonlinearVRJP
