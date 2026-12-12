/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Localisation.TrapPath
public import NonlinearVRJP.Localisation.TrapProbability
public import NonlinearVRJP.Localisation.ConditionalBound
import NonlinearVRJP.Construction.Measurability

/-!
# Conditional probability of confinement

We prove the estimate of Proposition 3.2 (`paper/main.tex`, lines 393–398)
for all jump times, with a constant uniform in the graph, the centre and the
initial profile. Between consecutive jump times the walk stays at the vertex
of the earlier jump. For the non-explosion result see `NonExplosion.lean`.
-/

public section

noncomputable section

open SimpleGraph MeasureTheory ProbabilityTheory

namespace NonlinearVRJP

universe u v

/-- The σ-algebra of clocks with starting point outside the centre and its
neighbours. With almost surely measurable clocks we take its intersection
with the ambient σ-algebra. For measurable clocks this is exactly 𝒢ᵥ. -/
abbrev outsideClocks {V Ω : Type*} {G : SimpleGraph V} [mΩ : MeasurableSpace Ω]
    (x : V) (χ : G.Dart → ℕ → Ω → ℝ) : MeasurableSpace Ω :=
  MeasurableSpace.comap
    (fun ω (e : {e : G.Dart // e.fst ≠ x ∧ ¬ G.Adj x e.fst}) k ↦ χ e k ω) inferInstance ⊓ mΩ

/-- Proposition 3.2 in the jump chain formulation. For fixed weight and lower
bound, we choose the probability bound using only the upper bound within
distance two and the degree bound. -/
theorem exists_conditional_confinement {w : ℝ → ℝ} {c M : ℝ}
    (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c))
    (hint : IntegrableOn (fun t ↦ (w t)⁻¹) (Set.Ici c)) (hM : c ≤ M) (d : ℕ) :
    ∃ p : ℝ, 0 < p ∧
      ∀ {V : Type v} {G : SimpleGraph V} [G.LocallyFinite] (_hconn : G.Connected)
        (hG : ∀ z, (G.neighborSet z).Nonempty) (_hd : ∀ z, G.degree z ≤ d)
        (x : V) (ℓ : V → ℝ) (_hc : ∀ z, c ≤ ℓ z) (_hu : ∀ z, G.dist x z ≤ 2 → ℓ z ≤ M)
        {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (χ : G.Dart → ℕ → Ω → ℝ),
        iIndepFun (fun q : G.Dart × ℕ ↦ χ q.1 q.2) P →
        (∀ e k, HasLaw (χ e k) (expMeasure 1) P) →
        let A := {ω | ∀ n, G.dist x (skeleton hG w ℓ x (fun e k ↦ χ e k ω) n).pos ≤ 1}
        ∀ᵐ ω ∂P, p ≤ (P[A.indicator (fun _ ↦ (1 : ℝ)) | outsideClocks x χ]) ω := by
  obtain ⟨K, p, hp, -, h⟩ := exists_trapEvent_probability.{u,v} hw hm hint hM d
  refine ⟨p, hp, ?_⟩
  intro V G _ hconn hG hd x ℓ hc hu Ω _ P _ χ hind hlaw A
  have : Countable V := countable_of_connected hconn
  have hme := fun e k ↦ (hlaw e k).aemeasurable
  have hnn := (ae_clock_regular hconn P χ hind hlaw).mono (fun _ hω ↦ hω.1)
  have hA : NullMeasurableSet A P := by
    simp only [A, Set.ofPred_forall]
    exact NullMeasurableSet.iInter fun n ↦
      nullMeasurableSet_skeleton_pos hG x hw hm hc hme hnn n {z | G.dist x z ≤ 1}
  apply ae_le_condExp_indicator (m := outsideClocks x χ) inf_le_right hA
  intro B hB
  have hB' := prob_inter_trapEvent w c M K x hind hme (B := B) hB.1
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left (h hd x P χ hind hlaw) measureReal_nonneg).trans ?_
  rw [← hB', Measure.real, Measure.real]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hnn] with ω hω
  exact fun hh ↦ ⟨hh.1, fun n ↦ (confinement_of_trapEvent
    (hG := hG) hw hm hc hω hu hh.2 n).1⟩

end NonlinearVRJP
