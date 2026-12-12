/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.ShiftPath
public import NonlinearVRJP.Construction.Occupation
public import NonlinearVRJP.Construction.ClockLaw

/-!
# The observed positions up to a deterministic time

In Proposition 2.1 (`paper/main.tex`, lines 99–106 and 296–306), on
the event τₙ ≤ t < τₙ₊₁, we recover each observed position up to t from
the first n jumps. We first read the history backwards up to the last
jump before or at the observation time. This requires no assumption on
the path after t.
-/

public section

open SimpleGraph Set MeasureTheory ProbabilityTheory

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V}

noncomputable def readPosition (s : ℝ) :
    (n : ℕ) → (Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ)) → V
  | 0, z => (z 0).2.1
  | n+1, z =>
    if (z (Fin.last (n+1))).1 ≤ s then (z (Fin.last (n+1))).2.1
    else readPosition s n (fun i ↦ z i.castSucc)

theorem measurable_readPosition [MeasurableSpace V] (s : ℝ) (n : ℕ) :
    Measurable (readPosition (G := G) s n) := by
  induction n with
  | zero => exact (measurable_pi_apply 0).snd.fst
  | succ n ih =>
    exact Measurable.ite (measurableSet_le (measurable_pi_apply (Fin.last (n+1))).fst
      measurable_const) (measurable_pi_apply (Fin.last (n+1))).snd.fst
      (ih.comp (Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc))

variable [G.LocallyFinite] {hG : ∀ v, (G.neighborSet v).Nonempty}
  {w : ℝ → ℝ} {ℓ : V → ℝ} {ρ : V} {χ : G.Dart → ℕ → ℝ} {c : ℝ}

theorem readPosition_jumpHistory (hw : ∀ t, c ≤ t → 0 < w t)
    (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e n, 0 ≤ χ e n) (n : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (hu : s < (skeleton hG w ℓ ρ χ (n+1)).time) :
    readPosition s n (jumpHistory hG w ℓ ρ χ n) = position hG w ℓ ρ χ s := by
  induction n with
  | zero => exact (position_between_jumps hw hc hχ (n := 0) hs hu).symm
  | succ n ih =>
    rw [readPosition]
    split
    · rename_i hl
      exact (position_between_jumps hw hc hχ (n := n+1) hl hu).symm
    · rename_i h
      exact ih (lt_of_not_ge h)

/-- The local time of each neighbour remains fixed on the entire closed
holding interval. -/
theorem localTime_neighbour_eq (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v)
    (hχ : ∀ e n, 0 ≤ χ e n) {n : ℕ} {t : ℝ} {v : V}
    (hl : (skeleton hG w ℓ ρ χ n).time ≤ t) (hu : t ≤ (skeleton hG w ℓ ρ χ (n+1)).time)
    (hp : (skeleton hG w ℓ ρ χ n).pos = v) (j : G.neighborSet v) :
    localTime hG w ℓ ρ χ j t = (skeleton hG w ℓ ρ χ n).localTime j := by
  have hne : v ≠ j.val := (show G.Adj v j.val from j.property).ne
  rw [localTime_between_jumps hw hc hχ hl hu, hp, ite_eq_right hne, add_zero]

/-- Before the next jump the entire observed past up to t can be read
from the history through jump n, even if jump n occurs after t. -/
theorem exists_jumpHistory_event_before {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Nontrivial V] [MeasurableSpace V]
    (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v)
    (ρ : V) (χ : G.Dart → ℕ → Ω → ℝ)
    (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) (n : ℕ) (t : ℝ) {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.comap (fun ω (s : Icc (0 : ℝ) t) ↦
      position (neighborSet_nonempty_of_connected hconn) w ℓ ρ (fun e k ↦ χ e k ω) s.val)
        inferInstance] A) :
    ∃ C : Set (Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ)), MeasurableSet C ∧
      ∀ᵐ ω ∂P,
        let g := neighborSet_nonempty_of_connected hconn
        let Y := fun e k ↦ χ e k ω
        t < (skeleton g w ℓ ρ Y (n+1)).time →
          (ω ∈ A ↔ jumpHistory g w ℓ ρ Y n ∈ C) := by
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  let f := fun z (s : Icc (0 : ℝ) t) ↦ readPosition (G := G) s.val n z
  have hf : Measurable f := Measurable.of_eval fun s ↦ measurable_readPosition s.val n
  refine ⟨f ⁻¹' B, hf hB, ?_⟩
  filter_upwards [ae_clock_regular hconn P χ hind hlaw] with ω hω
  intro g Y hu
  have he : f (jumpHistory g w ℓ ρ Y n) =
      fun s : Icc (0 : ℝ) t ↦ position g w ℓ ρ Y s.val :=
    funext fun s ↦ readPosition_jumpHistory hw hc hω.1 n s.property.1 (s.property.2.trans_lt hu)
  simp only [mem_preimage, he]
  exact Iff.rfl

/-- On the nth holding interval we may test any event in the σ-algebra
of the observed positions up to t by a measurable set of jump histories. -/
theorem exists_jumpHistory_event {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Nontrivial V] [MeasurableSpace V]
    (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v)
    (ρ : V) (χ : G.Dart → ℕ → Ω → ℝ)
    (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) (n : ℕ) (t : ℝ) {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.comap (fun ω (s : Icc (0 : ℝ) t) ↦
      position (neighborSet_nonempty_of_connected hconn) w ℓ ρ (fun e k ↦ χ e k ω) s.val)
        inferInstance] A) :
    ∃ C : Set (Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ)), MeasurableSet C ∧
      ∀ᵐ ω ∂P,
        let g := neighborSet_nonempty_of_connected hconn
        let Y := fun e k ↦ χ e k ω
        (skeleton g w ℓ ρ Y n).time ≤ t → t < (skeleton g w ℓ ρ Y (n+1)).time →
          (ω ∈ A ↔ jumpHistory g w ℓ ρ Y n ∈ C) := by
  obtain ⟨C, hC, he⟩ := exists_jumpHistory_event_before hconn hw hc ρ χ hind hlaw n t hA
  exact ⟨C, hC, he.mono fun _ h _ ↦ h⟩

end NonlinearVRJP
