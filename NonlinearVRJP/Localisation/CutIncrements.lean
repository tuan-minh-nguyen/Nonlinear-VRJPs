/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.Skeleton
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Increments of the local time of a finite cut-set

For Proposition 3.3 of `paper/main.tex`, lines 479–535, we first identify
the increment of the local time of a finite set C during a single holding
interval. We then sum the estimates for the possible current vertices in C.
-/

public section

open Set MeasureTheory

namespace NonlinearVRJP

variable {V : Type*}

section Path

variable [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
  (hG : ∀ v, (G.neighborSet v).Nonempty) (w : ℝ → ℝ) (ℓ : V → ℝ) (ρ : V)
  (χ : G.Dart → ℕ → ℝ)

local notation "S" => skeleton hG w ℓ ρ χ

/-- During the n-th holding interval we add its length to the local time
of C exactly when the current vertex belongs to C. -/
theorem cut_increment (C : Finset V) (n : ℕ) :
    (∑ v ∈ C, ((S (n+1)).localTime v - ℓ v)) =
      (∑ v ∈ C, ((S n).localTime v - ℓ v)) +
        (if (S n).pos ∈ C then (S (n+1)).time - (S n).time else 0) := by
  rw [skeleton_succ_time, add_sub_cancel_left, ← Finset.sum_ite_eq C (S n).pos
    (fun _ ↦ holding hG w ℓ ρ χ n), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [skeleton_localTime_eq_sum, skeleton_localTime_eq_sum, add_comm (ℓ v),
    add_sub_cancel_right, Finset.sum_range_succ, add_comm (ℓ v), add_sub_cancel_right]
  by_cases h : (S n).pos = v <;> simp [h]

end Path

/-- We sum the conditional estimates over the disjoint events on which X
is a specified vertex of C. The integrand vanishes outside C. -/
theorem integral_cut_partition {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (C : Finset V) {X : Ω → V} {A B : Set Ω} {f : Ω → ℝ} {c : ℝ}
    (hX : ∀ v, NullMeasurableSet {ω | X ω = v} P)
    (hA : NullMeasurableSet A P) (hB : NullMeasurableSet B P) (hf : Integrable f P)
    (h0 : ∀ ω, X ω ∉ C → f ω = 0)
    (hstep : ∀ v ∈ C, c * (∫ ω in {ω | X ω = v ∧ ω ∈ A}, f ω ∂P) ≤
      P.real ({ω | X ω = v} ∩ B)) :
    c * (∫ ω in A, f ω ∂P) ≤ P.real B := by
  classical
  let D := fun v ↦ {ω | X ω = v ∧ ω ∈ A}
  let E := fun v ↦ {ω | X ω = v} ∩ B
  have hD (v : V) : NullMeasurableSet (D v) P := (hX v).inter hA
  have he : A.indicator f = fun ω ↦ ∑ v ∈ C, (D v).indicator f ω := by
    funext ω
    rw [Finset.sum_eq_single (X ω)]
    · simp [D, indicator]
    · intro v _ hv
      exact indicator_of_notMem (show ω ∉ D v from fun h ↦ hv h.1.symm) _
    · intro h
      simp [indicator, h0 ω h]
  have hd : (C : Set V).Pairwise (Function.onFun (AEDisjoint P) E) := by
    intro i _ j _ hij
    apply Disjoint.aedisjoint
    exact disjoint_left.mpr fun _ hi hj ↦ hij (hi.1.symm.trans hj.1)
  rw [← integral_indicator₀ hA, he,
    integral_finsetSum C (fun v _ ↦ hf.indicator₀ (hD v)), Finset.mul_sum]
  calc
    _ ≤ ∑ v ∈ C, P.real (E v) := by
      refine Finset.sum_le_sum fun v hv ↦ ?_
      rw [integral_indicator₀ (hD v)]
      exact hstep v hv
    _ = P.real (⋃ v ∈ C, E v) :=
      (measureReal_biUnion_finset₀ hd (fun v _ ↦ (hX v).inter hB)).symm
    _ ≤ P.real B := measureReal_mono (iUnion₂_subset fun _ _ ↦ inter_subset_right)

end NonlinearVRJP
