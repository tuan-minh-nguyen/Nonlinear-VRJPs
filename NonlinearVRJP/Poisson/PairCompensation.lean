/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.EdgeCompensation
import NonlinearVRJP.Poisson.HoldingIncrement
import NonlinearVRJP.Construction.ResidualPos
import NonlinearVRJP.Localisation.Visits

/-!
# Centring the increment on a holding interval

For Proposition 5.1(a) (`paper/main.tex`, lines 882–924), we sum the
compensated increments over the directed edges. At a jump we retain
exactly the edge traversed. In the time integral we retain all edges
out of the occupied vertex.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace NonlinearVRJP

open SimpleGraph

variable {Ω V : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Nontrivial V] [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {G : SimpleGraph V} [G.LocallyFinite] [DecidableRel G.Adj]
  {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t)
  (hm : MonotoneOn w (Ici c)) (hc : ∀ v, c ≤ ℓ v) (hC : ContDiffOn ℝ 1 w (Ici c))
  (ρ : V) (χ : G.Dart → ℕ → Ω → ℝ)
  (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "Y" => (fun ω e k ↦ χ e k ω)
local notation "S" => (fun ω ↦ skeleton g w ℓ ρ (Y ω))
local notation "X" => (fun ω ↦ position g w ℓ ρ (Y ω))
local notation "Z" => (fun ω ↦ pairProcess g c w ℓ ρ (Y ω))
local notation "J" => (fun ω ↦ pairJump g c w ℓ ρ (Y ω))

include hw hm hc hC hind hlaw

/-- For either process the extra increment when we include one more
holding interval has mean zero on every event observed by time s. -/
theorem integral_pairProcess_holding (i j : V) (sq : Bool) (n : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.comap
      (fun ω (u : Icc (0 : ℝ) s) ↦ X ω u.val) inferInstance] A) :
    let D := A.indicator (fun ω ↦
      (Z ω i j sq (min t (S ω (n+1)).time) - Z ω i j sq (min s (S ω (n+1)).time)) -
      (Z ω i j sq (min t (S ω n).time) - Z ω i j sq (min s (S ω n).time)))
    Integrable D P ∧ (∫ ω, D ω ∂P) = 0 := by
  intro D
  let F := fun k (a : G.neighborSet k) ↦ A.indicator (fun ω ↦ if (S ω n).pos = k then
      (if (S ω (n+1)).pos = a.val ∧ s < (S ω (n+1)).time ∧ (S ω (n+1)).time ≤ t
        then J ω i j sq k a.val (S ω (n+1)).time else 0) -
      (∫ u in Ioc s t, if (S ω n).time ≤ u ∧ u < (S ω (n+1)).time then
        J ω i j sq k a.val u * w ((S ω n).localTime a.val) else 0)
      else 0)
  have hf (k) (a : G.neighborSet k) : Integrable (F k a) P ∧ (∫ ω, F k a ω ∂P) = 0 :=
    integral_pairJump_on_edge hconn hw hm hc hC ρ χ hind hlaw i j sq n k a hs hst hA
  have hi (k) : Integrable (fun ω ↦ ∑ a, F k a ω) P :=
    integrable_finsetSum _ fun a _ ↦ (hf k a).1
  have hall : Integrable (fun ω ↦ ∑ k, ∑ a, F k a ω) P :=
    integrable_finsetSum _ fun k _ ↦ hi k
  have he : D =ᵐ[P] fun ω ↦ ∑ k, ∑ a, F k a ω := by
    filter_upwards [ae_clock_regular hconn P χ hind hlaw,
      ae_tendsto_skeleton_time_of_finite hconn hw hm hc ρ P χ hind hlaw,
      ae_strictMono_skeleton_time hconn hw hm hc ρ P χ hind hlaw] with ω hω hd hs'
    by_cases ha : ω ∈ A
    · rw [Finset.sum_eq_single (S ω n).pos]
      · unfold D
        rw [indicator_of_mem ha,
          pairProcess_holding_increment hconn hw hc hω.1 hC hd hs' i j sq n hs hst]
        simp only [F, indicator_of_mem ha, ite_true, Finset.sum_sub_distrib]
        congr 1
        let a : G.neighborSet (S ω n).pos :=
          ⟨(S ω (n+1)).pos, adj_skeleton_pos_succ g w ℓ ρ (Y ω) n⟩
        rw [Finset.sum_eq_single a]
        · simp [a]
        · intro b _ hba
          exact ite_eq_right fun h ↦ hba (Subtype.ext h.1.symm)
        · simp
      · intro k _ hk
        simp [F, ha, Ne.symm hk]
      · simp
    · simp [D, F, ha]
  refine ⟨hall.congr he.symm, (integral_congr_ae he).trans ?_⟩
  rw [integral_finsetSum _ (fun k _ ↦ hi k)]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [integral_finsetSum _ (fun a _ ↦ (hf k a).1)]
  exact Finset.sum_eq_zero fun a _ ↦ (hf k a).2

end NonlinearVRJP
