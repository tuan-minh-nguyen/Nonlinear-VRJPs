/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.ResidualSurvival

/-!
# Outgoing residual clocks at jump times

For Proposition 2.1 (`paper/main.tex`, lines 275–298), we index the clocks
at a fixed vertex by its neighbours. At jump number n the joint law of
the observations up to that jump and the outgoing residuals is the product
of the history law and the mean-one exponential laws.
-/

public section

open SimpleGraph Set MeasureTheory ProbabilityTheory

namespace NonlinearVRJP

variable {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Nontrivial V] [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {G : SimpleGraph V} [G.LocallyFinite] {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t)
  (hm : MonotoneOn w (Ici c))
  (hwm : Measurable (fun t ↦ w (max c t))) (hc : ∀ v, c ≤ ℓ v)
  (ρ : V) (χ : G.Dart → ℕ → Ω → ℝ)
  (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "S" => (fun ω ↦ skeleton g w ℓ ρ (fun e k ↦ χ e k ω))
local notation "H" => (fun ω ↦ jumpHistory g w ℓ ρ (fun e k ↦ χ e k ω))

include hw hc hind hlaw

include hwm in
/-- The law at a fixed vertex v, with the residuals in the same order
as the neighbours in the definition of the holding time. -/
theorem map_history_outgoing_of_measurable (n : ℕ) (v : V) :
    P.map (fun ω ↦ (H ω n, fun j : G.neighborSet v ↦
      (S ω n).residual ⟨(v,j), j.property⟩)) =
      (P.map (fun ω ↦ H ω n)).prod (Measure.pi (fun _ : G.neighborSet v ↦ expMeasure 1)) := by
  classical
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let d : G.neighborSet v → G.Dart := fun j ↦ ⟨(v,j), j.property⟩
  let I := Finset.univ.image d
  let f : G.neighborSet v → I := fun j ↦ ⟨d j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro j k h
      exact Subtype.ext (congrArg (fun e : I ↦ e.val.snd) h)
    · intro e
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp e.property
      exact ⟨j, Subtype.ext hj⟩
  let σ := MeasurableEquiv.piCongrLeft (fun _ : I ↦ ℝ) (Equiv.ofBijective f hf)
  have hσ := MeasurePreserving.symm σ
    (measurePreserving_piCongrLeft (fun _ : I ↦ expMeasure 1) (Equiv.ofBijective f hf))
  have hx : ∀ e k, AEMeasurable (χ e k) P := fun e k ↦ (hlaw e k).aemeasurable
  have hnn := (ae_clock_regular hconn P χ hind hlaw).mono fun _ h ↦ h.1
  have hh := aemeasurable_jumpHistory_of_measurable g ρ hw hwm hc hx hnn n
  have hr := (aemeasurable_skeleton_of_measurable g ρ hw hwm hc hx hnn n).2.2.2.1
  have hy : AEMeasurable (fun ω (j : G.neighborSet v) ↦ (S ω n).residual (d j)) P :=
    AEMeasurable.of_eval fun j ↦ hr (d j)
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [Measure.map_apply_of_aemeasurable (hh.prodMk hy) (hA.prod hB),
    Measure.prod_prod, Measure.map_apply_of_aemeasurable hh hA, mul_comm]
  have h := measure_jumpHistory_residual_of_measurable hconn hw hwm hc ρ χ hind hlaw n hA I
    (σ.symm.measurable hB)
  rw [hσ.measure_preimage hB.nullMeasurableSet] at h
  exact h

include hm in
/-- Outgoing clock law for nondecreasing reinforcement. -/
theorem map_history_outgoing (n : ℕ) (v : V) :
    P.map (fun ω ↦ (H ω n, fun j : G.neighborSet v ↦
      (S ω n).residual ⟨(v,j), j.property⟩)) =
      (P.map (fun ω ↦ H ω n)).prod (Measure.pi (fun _ : G.neighborSet v ↦ expMeasure 1)) :=
  map_history_outgoing_of_measurable
    hconn hw (measurable_weight_max_of_monotoneOn hm) hc ρ χ hind hlaw n v

end NonlinearVRJP
