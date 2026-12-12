/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.ClockLaw
public import NonlinearVRJP.Construction.Measurability
import NonlinearVRJP.Provider.GeometricRange
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Almost sure finiteness of the range

For Theorem 1.2(a), `paper/main.tex`, lines 136–139, we apply the geometric
hitting estimate of Theorem 3.1, lines 379–387, to the jump chain.
-/

public section

noncomputable section

open SimpleGraph MeasureTheory ProbabilityTheory Filter

namespace NonlinearVRJP.Provider

universe u v

variable {V : Type v} {G : SimpleGraph V} [G.LocallyFinite]

/-- We prove finiteness of the range with arbitrary explicit bounds on the
initial local times and degree. -/
theorem finite_range_of_bounds (hconn : G.Connected) (hG : ∀ z, (G.neighborSet z).Nonempty)
    {d : ℕ} (hd : ∀ z, G.degree z ≤ d) {ℓ : V → ℝ} {w : ℝ → ℝ} {c I : ℝ}
    (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c))
    (hint : IntegrableOn (fun t ↦ (w t)⁻¹) (Set.Ici c))
    (hc : ∀ z, c ≤ ℓ z) (hI : ∀ z, ℓ z ≤ I)
    (ρ : V) {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : G.Dart → ℕ → Ω → ℝ) (hind : iIndepFun (fun q : G.Dart × ℕ ↦ χ q.1 q.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, (Set.range fun n ↦ (skeleton hG w ℓ ρ (fun e k ↦ χ e k ω) n).pos).Finite := by
  obtain ⟨γ, hγ, hhit⟩ :=
    prob_hitEvent_le_geometric_of_bounds hconn hG hd hw hm hint hc hI ρ P χ hind hlaw
  exact finite_range_ae_of_geometric_bound hconn hG w ℓ ρ χ hγ.1.le hγ.2 hhit

/-- **Theorem 1.2(a)** (paper, lines 136–139). -/
theorem finite_range_ae [Infinite V] (hconn : G.Connected)
    (hdeg : BddAbove (Set.range fun v ↦ G.degree v))
    (ℓ : V → ℝ) (hℓ : ∀ v, 0 < ℓ v) (w : ℝ → ℝ) (hw : ∀ t, (⨅ v, ℓ v) ≤ t → 0 < w t)
    (_hℓ_inf : 0 < ⨅ v, ℓ v) (hℓ_sup : BddAbove (Set.range ℓ))
    (hw_int : IntegrableOn (fun t ↦ (w t)⁻¹) (Set.Ici (⨅ v, ℓ v)))
    (hw_mono : MonotoneOn w (Set.Ici (⨅ v, ℓ v)))
    (ρ : V) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : G.Dart → ℕ → Ω → ℝ) (hχ_indep : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
    (hχ_law : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, (Set.range fun n ↦
      (skeleton (neighborSet_nonempty_of_connected hconn) w ℓ ρ (fun e k ↦ χ e k ω) n).pos).Finite := by
  obtain ⟨d, hd⟩ := hdeg
  obtain ⟨I, hI⟩ := hℓ_sup
  have hb : BddBelow (Set.range ℓ) := ⟨0, by rintro _ ⟨z, rfl⟩; exact (hℓ z).le⟩
  exact finite_range_of_bounds (d := d) (I := I) hconn (neighborSet_nonempty_of_connected hconn)
    (fun z ↦ hd (Set.mem_range_self z)) hw hw_mono hw_int
    (fun z ↦ ciInf_le hb z) (fun z ↦ hI (Set.mem_range_self z)) ρ P χ hχ_indep hχ_law

end NonlinearVRJP.Provider
