/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Localisation.TrapProbability
import NonlinearVRJP.Localisation.EntryLaw

/-!
# Entering a prescribed ball and remaining in it

For the step after the first visit in `paper/main.tex`, lines 553–572, we
require the clocks at each neighbour to favour an immediate jump to the
centre. We bound the later holding times using the remaining return clocks.
All our conditions concern clocks based at the centre and its neighbours.
-/

@[expose] public section

open SimpleGraph MeasureTheory ProbabilityTheory Finset

namespace NonlinearVRJP

variable {V Ω : Type*} {G : SimpleGraph V}

/-- The clock conditions at a vertex `v` and its neighbours, allowing the initial
vertex to be any neighbour of `v`. -/
def entryEvent (w : ℝ → ℝ) (c M : ℝ) (K : ℕ) (v : V) : Set (G.Dart → ℕ → ℝ) :=
  {χ | (∀ e : G.Dart, e.fst = v → χ e ∈ trapOut K) ∧
    (∀ e : G.Dart, e.snd = v → χ e 0 ≤ w c ∧
      (fun k ↦ χ e (k + 1)) ∈ trapBack w c (M + 1) K) ∧
    (∀ e : G.Dart, G.Adj v e.fst → e.snd ≠ v → 2 * w (M + 2) < χ e 0)}

variable [G.LocallyFinite] (w : ℝ → ℝ) (c M : ℝ) (K : ℕ) (v : V)

private lemma measurableSet_entryBack : MeasurableSet
    {x : ℕ → ℝ | x 0 ≤ w c ∧ (fun k ↦ x (k + 1)) ∈ trapBack w c (M + 1) K} := by
  have h : Measurable (fun (x : ℕ → ℝ) k ↦ x (k + 1)) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (k + 1)
  exact (measurableSet_le (measurable_pi_apply 0) measurable_const).inter
    (h (measurableSet_trapBack w c (M + 1) K))

private lemma measurableSet_entryAway :
    MeasurableSet {x : ℕ → ℝ | 2 * w (M + 2) < x 0} :=
  measurableSet_lt measurable_const (measurable_pi_apply 0)

/-- The clock conditions for entry to the ball define a measurable set. -/
theorem measurableSet_entryEvent :
    MeasurableSet (entryEvent (G := G) w c M K v) :=
  measurableSet_starEvent v (measurableSet_trapOut K)
    (measurableSet_entryBack w c M K) (measurableSet_entryAway w M)

variable [MeasurableSpace Ω] {P : Measure Ω} {χ : G.Dart → ℕ → Ω → ℝ}

/-- The event is independent of the σ-algebra `𝒢ᵥ` in lines 394–397. -/
theorem prob_inter_entryEvent [Countable V]
    (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
    (hm : ∀ e k, AEMeasurable (χ e k) P) {B : Set Ω}
    (hB : MeasurableSet[MeasurableSpace.comap
      (fun ω (e : {e : G.Dart // e.fst ≠ v ∧ ¬ G.Adj v e.fst}) k ↦ χ e k ω)
      inferInstance] B) :
    P.real (B ∩ (fun ω e k ↦ χ e k ω) ⁻¹' entryEvent w c M K v) =
      P.real B * P.real ((fun ω e k ↦ χ e k ω) ⁻¹' entryEvent w c M K v) :=
  prob_inter_starEvent v (measurableSet_trapOut K)
    (measurableSet_entryBack w c M K) (measurableSet_entryAway w M) hind hm hB

universe u

/-- A uniform lower bound for the probability of the clock conditions at an
arbitrary centre of a graph with maximum degree at most `d`. -/
theorem exists_entryEvent_probability {w : ℝ → ℝ} {c M : ℝ} (hw : ∀ t, c ≤ t → 0 < w t)
    (hm : MonotoneOn w (Set.Ici c)) (hint : IntegrableOn (fun t ↦ (w t)⁻¹) (Set.Ici c))
    (hM : c ≤ M) (d : ℕ) :
    ∃ K : ℕ, ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧
      ∀ {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] (_hd : ∀ v, G.degree v ≤ d)
        (v : V) {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (χ : G.Dart → ℕ → Ω → ℝ),
      iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P →
      (∀ e k, HasLaw (χ e k) (expMeasure 1) P) →
      p ≤ P.real ((fun ω e k ↦ χ e k ω) ⁻¹' entryEvent w c M K v) := by
  obtain ⟨K, p, hp, hp1, h⟩ := exists_entry_probability.{u} hw hm hint hM
  refine ⟨K, p ^ ((d + 1) * d), pow_pos hp _, pow_le_one₀ hp.le hp1, ?_⟩
  intro V G _ hd v Ω _ P _ χ hind hlaw
  refine le_prob_starEvent v (measurableSet_trapOut K)
    (measurableSet_entryBack w c M K) (measurableSet_entryAway w M) hd hind hlaw hp hp1 ?_
  intro e
  exact h P (χ e) (hind.precomp (g := fun k ↦ (e, k)) (fun _ _ h ↦ congrArg Prod.snd h)) (hlaw e)

end NonlinearVRJP
