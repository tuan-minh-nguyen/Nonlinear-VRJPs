/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.ObservationPartition

/-!
# Two or more jumps during a short interval

For Proposition 2.1 (`paper/main.tex`, lines 299–308), we sum over
the possible first destinations after t and then over the vertex
occupied at t. The events specifying the latter vertex are disjoint.
-/

public section

open SimpleGraph Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace NonlinearVRJP

variable {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Nontrivial V] [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {G : SimpleGraph V} [G.LocallyFinite] {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t)
  (hm : MonotoneOn w (Ici c)) (hc : ∀ v, c ≤ ℓ v)
  (ρ : V) (χ : G.Dart → ℕ → Ω → ℝ)
  (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "S" => (fun ω ↦ skeleton g w ℓ ρ (fun e k ↦ χ e k ω))
local notation "Y" => (fun ω e k ↦ χ e k ω)
local notation "X" => (fun ω ↦ position g w ℓ ρ (Y ω))

include hw hm hc hind hlaw

/-- If the probability of a second jump after each given destination
is bounded by 2Mrh² times the mass at the current vertex, we obtain a
bound with coefficient 2M² on every observed event, where M = dr. -/
theorem measure_two_jumps_sum {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d)
    (hℓ : BddAbove (Set.range ℓ)) {t r h : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.comap
      (fun ω (s : Icc (0 : ℝ) t) ↦ X ω s.val) inferInstance] A)
    (hsum :
      let M := (d : ℝ) * r
      let E := fun v ↦ {ω | X ω t = v ∧ ω ∈ A}
      let B := fun v (j : G.neighborSet v) ↦ {ω | ω ∈ E v ∧ ∃ n : ℕ,
        (S ω n).time ≤ t ∧ t < (S ω (n+1)).time ∧ (S ω (n+1)).time ≤ t+h ∧
        (S ω (n+1)).pos = j.val}
      let C := fun v (j : G.neighborSet v) ↦ {ω | ω ∈ E v ∧ ∃ n : ℕ,
        (S ω n).time ≤ t ∧ t < (S ω (n+1)).time ∧ (S ω (n+1)).time ≤ t+h ∧
        (S ω (n+1)).pos = j.val ∧ t+h < (S ω (n+2)).time}
      ∀ v (j : G.neighborSet v), P (B v j \ C v j) ≤ ENNReal.ofReal (2 * M * r * h^2) * P (E v)) :
    let M := (d : ℝ) * r
    P {ω | ω ∈ A ∧ ∃ n : ℕ, (S ω n).time ≤ t ∧ t < (S ω (n+1)).time ∧
      (S ω (n+2)).time ≤ t+h} ≤ ENNReal.ofReal (2 * M^2 * h^2) * P A := by
  intro M
  let E := fun v ↦ {ω | X ω t = v ∧ ω ∈ A}
  let B := fun v (j : G.neighborSet v) ↦ {ω | ω ∈ E v ∧ ∃ n : ℕ,
    (S ω n).time ≤ t ∧ t < (S ω (n+1)).time ∧ (S ω (n+1)).time ≤ t+h ∧
    (S ω (n+1)).pos = j.val}
  let C := fun v (j : G.neighborSet v) ↦ {ω | ω ∈ E v ∧ ∃ n : ℕ,
    (S ω n).time ≤ t ∧ t < (S ω (n+1)).time ∧ (S ω (n+1)).time ≤ t+h ∧
    (S ω (n+1)).pos = j.val ∧ t+h < (S ω (n+2)).time}
  let D := fun v ↦ ⋃ j : G.neighborSet v, B v j \ C v j
  have hb : BddAbove (Set.range fun v ↦ G.degree v) :=
    ⟨d, by rintro _ ⟨v, rfl⟩; exact hdeg v⟩
  have hE (v) : NullMeasurableSet (E v) P := by
    obtain ⟨_, _, hD, he, -⟩ :=
      exists_observation_partition hconn hw hm hc ρ χ hind hlaw hb hℓ ht v hA
    exact (NullMeasurableSet.iUnion hD).congr he.symm
  have hd : Pairwise (Function.onFun Disjoint E) := fun _ _ hv ↦
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hv (h₁.1.symm.trans h₂.1)
  have hu : ⋃ v, E v = A := by ext ω; simp [E]
  have he : ∑' v, P (E v) = P A := by rw [← measure_iUnion₀ hd.aedisjoint hE, hu]
  have hD (v : V) : P (D v) ≤ ENNReal.ofReal (2 * M^2 * h^2) * P (E v) := by
    refine (measure_iUnion_fintype_le P (fun j ↦ B v j \ C v j)).trans
      ((Finset.sum_le_sum (fun j _ ↦ hsum v j)).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, G.card_neighborSet_eq_degree, nsmul_eq_mul,
      ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
    have hM : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) hr
    calc
      _ ≤ (d : ℝ) * (2 * M * r * h^2) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hdeg v)) (by positivity)
      _ = _ := by unfold M; ring
  refine (measure_mono_ae (t := ⋃ v, D v) ?_).trans ((measure_iUnion_le D).trans
    ((tsum_le_tsum (f := fun v ↦ P (D v))
      («g» := fun v ↦ ENNReal.ofReal (2 * M^2 * h^2) * P (E v)) hD).trans_eq ?_))
  · filter_upwards [ae_clock_regular hconn P χ hind hlaw] with ω hω
    rintro ⟨ha, n, hl, hu, hh⟩
    have hmono := monotone_skeleton_time (hG := g) (ρ := ρ) hw hc hω.1
    have hx := position_between_jumps hw hc hω.1 hl hu
    let v := (S ω n).pos
    let j : G.neighborSet v := ⟨(S ω (n+1)).pos, adj_skeleton_pos_succ g w ℓ ρ (Y ω) n⟩
    refine mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨j, ⟨⟨hx, ha⟩, n, hl, hu,
      (hmono (Nat.le_succ (n+1))).trans hh, rfl⟩, ?_⟩⟩
    rintro ⟨-, m, hm₁, hm₂, -, -, hlast⟩
    have hmn : m = n := le_antisymm
      (le_of_not_gt fun h ↦ hu.not_ge ((hmono h).trans hm₁))
      (le_of_not_gt fun h ↦ hm₂.not_ge ((hmono h).trans hl))
    subst m
    exact hlast.not_ge hh
  · rw [ENNReal.tsum_mul_left, he]

end NonlinearVRJP
