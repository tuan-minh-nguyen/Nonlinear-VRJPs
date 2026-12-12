/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.ShiftPath
public import NonlinearVRJP.Construction.Measurability

/-!
# Measurability of histories and clock events

For the conditional independence in Proposition 2.1 (`paper/main.tex`,
lines 275–298), we treat the original probability space and the joint
law of the clocks with the same measurability hypotheses.
-/

public section

open MeasureTheory SimpleGraph Set

namespace NonlinearVRJP

variable {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G : SimpleGraph V}
  [Countable V] {χ : G.Dart → ℕ → Ω → ℝ}

/-- Under the joint law all the clocks are nonnegative simultaneously. -/
theorem ae_regular_map_clocks (hχ : ∀ d j, AEMeasurable (χ d j) P)
    (hnn : ∀ᵐ ω ∂P, ∀ d j, 0 ≤ χ d j ω) :
    ∀ᵐ x ∂P.map (fun ω (q : G.Dart × ℕ) ↦ χ q.1 q.2 ω), ∀ d j, 0 ≤ x (d,j) := by
  have : Countable G.Dart := Dart.toProd_injective.countable
  have hm : AEMeasurable (fun ω (q : G.Dart × ℕ) ↦ χ q.1 q.2 ω) P :=
    AEMeasurable.of_eval fun q ↦ hχ _ _
  refine (ae_map_iff hm ?_).mpr hnn
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun d ↦ MeasurableSet.iInter fun j ↦
    measurableSet_le measurable_const (measurable_pi_apply (d,j))

variable [G.LocallyFinite] [MeasurableSpace V] [MeasurableSingletonClass V]
  (hG : ∀ v, (G.neighborSet v).Nonempty) (ρ : V) {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}
  (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Ici c))
  (hwm : Measurable (fun t ↦ w (max c t))) (hc : ∀ v, c ≤ ℓ v)
  (hχ : ∀ d j, AEMeasurable (χ d j) P) (hnn : ∀ᵐ ω ∂P, ∀ d j, 0 ≤ χ d j ω) (n : ℕ)

include hw hc hχ hnn

include hwm in
/-- Joint measurability of the observations up to jump n, up to a null set. -/
theorem aemeasurable_jumpHistory_of_measurable :
    AEMeasurable (fun ω ↦ jumpHistory hG w ℓ ρ (fun d j ↦ χ d j ω) n) P := by
  have : Countable G.Dart := Dart.toProd_injective.countable
  refine AEMeasurable.of_eval fun k ↦ ?_
  obtain ⟨ht, hp, hl, _, hj⟩ := aemeasurable_skeleton_of_measurable hG ρ hw hwm hc hχ hnn k.val
  exact ht.prodMk (hp.prodMk ((AEMeasurable.of_eval hl).prodMk (AEMeasurable.of_eval hj)))

include hm in
/-- Measurability of the history for nondecreasing reinforcement. -/
theorem aemeasurable_jumpHistory :
    AEMeasurable (fun ω ↦ jumpHistory hG w ℓ ρ (fun d j ↦ χ d j ω) n) P :=
  aemeasurable_jumpHistory_of_measurable
    hG ρ hw (measurable_weight_max_of_monotoneOn hm) hc hχ hnn n

include hwm in
/-- Any history event intersected with finitely many survival conditions
on the active clocks belongs to the completion. -/
theorem nullMeasurableSet_history_of_measurable
    {A : Set (Fin (n + 1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ))} (hA : MeasurableSet A)
    (I : Finset G.Dart) (a : G.Dart → ℝ) :
    NullMeasurableSet {ω | jumpHistory hG w ℓ ρ (fun d j ↦ χ d j ω) n ∈ A ∧
      ∀ d ∈ I, a d < (skeleton hG w ℓ ρ (fun e j ↦ χ e j ω) n).residual d} P := by
  have : Countable G.Dart := Dart.toProd_injective.countable
  have h := (aemeasurable_jumpHistory_of_measurable hG ρ hw hwm hc hχ hnn n).nullMeasurableSet_preimage hA
  have hr := (aemeasurable_skeleton_of_measurable hG ρ hw hwm hc hχ hnn n).2.2.2.1
  have hs : NullMeasurableSet {ω | ∀ d ∈ I, a d <
      (skeleton hG w ℓ ρ (fun e j ↦ χ e j ω) n).residual d} P := by
    simp only [ofPred_forall]
    exact NullMeasurableSet.iInter fun d ↦ NullMeasurableSet.iInter fun _ ↦
      nullMeasurableSet_lt aemeasurable_const (hr d)
  exact h.inter hs

include hm in
/-- Measurability of history and residual events for nondecreasing reinforcement. -/
theorem nullMeasurableSet_history
    {A : Set (Fin (n + 1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ))} (hA : MeasurableSet A)
    (I : Finset G.Dart) (a : G.Dart → ℝ) :
    NullMeasurableSet {ω | jumpHistory hG w ℓ ρ (fun d j ↦ χ d j ω) n ∈ A ∧
      ∀ d ∈ I, a d < (skeleton hG w ℓ ρ (fun e j ↦ χ e j ω) n).residual d} P :=
  nullMeasurableSet_history_of_measurable
    hG ρ hw (measurable_weight_max_of_monotoneOn hm) hc hχ hnn n hA I a

end NonlinearVRJP
