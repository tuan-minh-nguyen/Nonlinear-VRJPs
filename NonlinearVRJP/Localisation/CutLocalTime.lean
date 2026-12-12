/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Localisation.CutOccupation
public import NonlinearVRJP.Localisation.CutPath
import NonlinearVRJP.Localisation.CutTail
import NonlinearVRJP.Localisation.CutPositive
import NonlinearVRJP.Localisation.NonExplosion
import NonlinearVRJP.Construction.ResidualPos

/-!
# Conditional exponential bound for occupation of a cut-set

Proposition 3.3, `paper/main.tex`, lines 471–535. We write W for the set beyond the
cut-set C. We need only the existence of a neighbour in W at every vertex of C.
The numerator in the conditional probability records the first entry time itself.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearVRJP

variable {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Nontrivial V]
  {G : SimpleGraph V} [G.LocallyFinite] {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t)
  (hm : MonotoneOn w (Ici c)) (hc : ∀ v, c ≤ ℓ v)
  (ρ : V) (χ : G.Dart → ℕ → Ω → ℝ)
  (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "S" => (fun ω ↦ skeleton g w ℓ ρ (fun e k ↦ χ e k ω))
local notation "Xn" => (fun n ω ↦ SkeletonState.pos (S ω n))

include hw hm hc hind hlaw

/-- At the jump of first entry, the time spent in C has an exponential tail
after multiplication by the probability of entry. -/
theorem prob_cut_at_jump (W : Set V) (hρ : ρ ∉ W) (C : Finset V)
    (hC : ∀ v ∈ C, ∃ j : G.neighborSet v, j.val ∈ W) (u : ℝ) (hu : 0 ≤ u) :
    let E := firstEntry Xn W
    let U := fun n ω ↦ ∑ v ∈ C, ((S ω n).localTime v - ℓ v)
    P.real (⋃ n, E n ∩ {ω | u < U n ω}) ≤ Real.exp (-(w c * u)) * P.real (⋃ n, E n) := by
  intro E U
  have : Countable V := countable_of_connected hconn
  let : MeasurableSpace V := ⊤
  have : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  have hn := (ae_clock_regular hconn P χ hind hlaw).mono fun _ h ↦ h.1
  have hS := aemeasurable_skeleton g ρ hw hm hc (fun e k ↦ (hlaw e k).aemeasurable) hn
  have hE : ∀ n, NullMeasurableSet (E n) P :=
    nullMeasurableSet_firstEntry (x := Xn) (fun n ↦ (hS n).2.1) W
  have hU (m : ℕ) : AEMeasurable (U m) P := Finset.aemeasurable_fun_sum _ fun v _ ↦
    ((hS m).2.2.1 v).sub aemeasurable_const
  have he : E 0 = ∅ := Set.eq_empty_of_forall_notMem fun _ h ↦ hρ h.1
  refine prob_cut_tail_le P E U hE hU (disjoint_firstEntry Xn W) he ?_ (hw c le_rfl)
    (cut_occupation_step hconn hw hm hc ρ χ hind hlaw W C hC) u hu
  filter_upwards [hn] with ω hω
  constructor
  · change ∑ v ∈ C, (ℓ v - ℓ v) = 0
    simp
  intro m n hmn
  exact Finset.sum_le_sum fun v _ ↦ sub_le_sub
    (monotone_skeleton_localTime (hG := g) (ρ := ρ) hw hc hω v hmn) le_rfl

/-- Proposition 3.3. The denominator is positive for every nonempty upper set.
The estimate holds even without reciprocal integrability of the reinforcement. -/
theorem conditional_cut_localTime (hdeg : BddAbove (range fun v ↦ G.degree v))
    (hℓ : BddAbove (range ℓ)) (W : Set V) (hW : W.Nonempty) (hρ : ρ ∉ W)
    (C : Finset V) (hC : ∀ v ∈ C, ∃ j : G.neighborSet v, j.val ∈ W)
    (u : ℝ) (hu : 0 ≤ u) :
    let X := fun ω ↦ position g w ℓ ρ (fun e k ↦ χ e k ω)
    let L := fun ω ↦ localTime g w ℓ ρ (fun e k ↦ χ e k ω)
    let A := {ω | ∃ t : ℝ, 0 ≤ t ∧ X ω t ∈ W}
    let B := {ω | ∃ t : ℝ, 0 ≤ t ∧ X ω t ∈ W ∧
      (∀ s, 0 ≤ s → s < t → X ω s ∉ W) ∧ u < ∑ v ∈ C, (L ω v t - ℓ v)}
    0 < P.real A ∧ P.real B / P.real A ≤ Real.exp (-(w c * u)) := by
  intro X L A B
  have hp := prob_position_mem_pos hconn hw hm hc ρ P χ hind hlaw W hW
  have hpA : 0 < P.real A := hp
  refine ⟨hpA, (div_le_iff₀ hpA).mpr ?_⟩
  let E := firstEntry Xn W
  let U := fun n ω ↦ ∑ v ∈ C, ((S ω n).localTime v - ℓ v)
  have hd := ae_tendsto_skeleton_time_of_bounded_degree hconn hdeg hw hm hc hℓ ρ P χ hind hlaw
  have hs := ae_strictMono_skeleton_time hconn hw hm hc ρ P χ hind hlaw
  have hn := ae_clock_regular hconn P χ hind hlaw
  have he : A =ᵐ[P] ⋃ n, E n := by
    filter_upwards [hd, hs, hn] with ω hd' hs' hω
    rw [Set.mem_iUnion]
    exact exists_position_mem_iff_first_entry hw hc hω.1 hd' hs' W
  have hb : B =ᵐ[P] ⋃ n, E n ∩ {ω | u < U n ω} := by
    filter_upwards [hd, hs, hn] with ω hd' hs' hω
    rw [Set.mem_iUnion]
    exact exists_first_entry_cut_iff hw hc hω.1 hd' hs' W C u
  rw [measureReal_congr he, measureReal_congr hb]
  exact prob_cut_at_jump hconn hw hm hc ρ χ hind hlaw W hρ C hC u hu

end NonlinearVRJP
