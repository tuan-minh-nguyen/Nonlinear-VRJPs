/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Localisation.ClusterDistance
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import NonlinearVRJP.Provider.FiniteRange

/-!
# Vertices of infinite local time

Under the assumptions of Theorem 1.2(a), `paper/main.tex`, lines 125–139,
we prove that the set of vertices of infinite local time is almost surely
finite and nonempty. For a partition of this set into two nonempty parts
some pair across the partition has distance at most two. We also identify
all the vertices visited infinitely often.
-/

public section

open SimpleGraph MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NonlinearVRJP

variable {V Ω : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- Almost sure properties of the set `I` of vertices of infinite local time,
without the additional smoothness or scaling conditions of Theorem 1.2(b). -/
theorem ae_finite_nonempty_infinite_localTime [Nontrivial V] (hconn : G.Connected)
    (hdeg : BddAbove (Set.range fun i ↦ G.degree i)) {ℓ : V → ℝ} {w : ℝ → ℝ} {c : ℝ}
    (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c))
    (hint : IntegrableOn (fun t ↦ (w t)⁻¹) (Set.Ici c))
    (hc : ∀ i, c ≤ ℓ i) (hℓ : BddAbove (Set.range ℓ))
    (ρ : V) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : G.Dart → ℕ → Ω → ℝ) (hind : iIndepFun (fun q : G.Dart × ℕ ↦ χ q.1 q.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) :
    ∀ᵐ ω ∂P,
      let g := neighborSet_nonempty_of_connected hconn
      let X := fun e k ↦ χ e k ω
      let I := {i | totalLocalTime g w ℓ ρ X i = ⊤}
      I.Finite ∧ I.Nonempty ∧
      (∀ U : Set V, U ⊆ I → U.Nonempty → (I \ U).Nonempty →
        ∃ x ∈ U, ∃ y ∈ I \ U, G.dist x y ≤ 2) ∧
      ∀ v, {n | (skeleton g w ℓ ρ X n).pos = v}.Infinite ↔ v ∈ I ∨ ∃ u ∈ I, G.Adj v u := by
  obtain ⟨d, hd⟩ := hdeg
  obtain ⟨M, hM⟩ := hℓ
  let hG := neighborSet_nonempty_of_connected hconn
  have hf := Provider.finite_range_of_bounds (d := d) (I := M) hconn hG
    (fun z ↦ hd (Set.mem_range_self z)) hw hm hint hc
    (fun z ↦ hM (Set.mem_range_self z)) ρ P χ hind hlaw
  filter_upwards [hf, ae_clock_regular hconn P χ hind hlaw,
    ae_infinite_visits_iff hconn hw hm hc ρ P χ hind hlaw] with ω hfin hω hvisit
  intro g X I
  refine ⟨hfin.subset ?_, exists_totalLocalTime_eq_top_of_finite_range hw hm hc hω.1 hω.2 hfin,
    ?_, ?_⟩
  · intro i hi
    exact (infinite_visits_of_totalLocalTime_eq_top hw hm hc hω.1 hi).nonempty
  · rintro U hsub hu ⟨y, hy, hyu⟩
    by_cases ha : ∃ x ∈ U, ∃ z ∈ I \ U, G.Adj x z
    · obtain ⟨x, hx, z, hz, h⟩ := ha
      exact ⟨x, hx, z, hz, (dist_eq_one_iff_adj.mpr h).le.trans (by decide)⟩
    have hclosed (x) (hx : x ∈ U) (z) (hxz : G.Adj x z) (hz : z ∈ I) : z ∈ U :=
      Classical.byContradiction fun h ↦ ha ⟨x, hx, z, ⟨hz, h⟩, hxz⟩
    obtain ⟨x, hx, z, hzu, hz, heq⟩ := exists_dist_eq_two_of_finite_range hconn hw hm hc
      hω.1 hω.2 hfin hu (fun _ hx ↦ hsub hx) hclosed ⟨y, hyu, hy⟩
    exact ⟨x, hx, z, ⟨hz, hzu⟩, heq.le⟩
  · intro v
    exact (hvisit v).trans (or_congr_right (exists_congr fun _ ↦ and_comm))

end NonlinearVRJP
