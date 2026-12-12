/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.HoldingDefs
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuity with the position held fixed

For Proposition 5.1(a) (`paper/main.tex`, lines 874–888 and 897–924) we
extend the compensated processes continuously up to the right endpoint
of each holding interval. The difference from the value after the jump
is the increment at that jump.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory Set

namespace NonlinearVRJP

open Poisson

private lemma continuousOn_holding_primitive {f : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → IntervalIntegrable f volume 0 t) :
    ContinuousOn (fun s ↦ ∫ u in (0 : ℝ)..s, f u) (Ici 0) := by
  intro s hs
  obtain ⟨t, ht⟩ := exists_gt s
  have h := intervalIntegral.continuousOn_primitive_interval'
    (hf t (le_trans hs ht.le)) left_mem_uIcc
  rw [uIcc_of_le (le_trans hs ht.le)] at h
  exact (h s ⟨hs, ht.le⟩).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin (Ici 0) (Iic_mem_nhds ht))

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [G.LocallyFinite] [DecidableRel G.Adj]
  (hG : ∀ v, (G.neighborSet v).Nonempty) (c : ℝ) (w : ℝ → ℝ) (ℓ : V → ℝ)
  (ρ : V) (χ : G.Dart → ℕ → ℝ)

local notation "S" => skeleton hG w ℓ ρ χ
local notation "X" => position hG w ℓ ρ χ
local notation "L" => localTime hG w ℓ ρ χ
local notation "R" => (fun t v ↦ w (L v t))

/-- The value of M with the terminal position replaced by k. -/
def compensatedAt (i j k : V) (t : ℝ) : ℝ :=
  phiAt G (R t) i j k - phiAt G (fun v ↦ w (ℓ v)) i j ρ -
    (∫ s in (0 : ℝ)..t, phiGenerator G c w i j (X s) (fun v ↦ L v s))

/-- The two compensated processes with terminal position k. -/
def pairAt (i j : V) (sq : Bool) (k : V) (t : ℝ) : ℝ :=
  if sq then compensatedAt hG c w ℓ ρ χ i j k t ^ 2 -
    (∫ s in (0 : ℝ)..t, bracketIntegrand hG w ℓ ρ χ i j s)
  else compensatedAt hG c w ℓ ρ χ i j k t

theorem pairProcess_eq_pairAt (i j : V) (sq : Bool) (t : ℝ) :
    pairProcess hG c w ℓ ρ χ i j sq t =
      pairAt hG c w ℓ ρ χ i j sq (X t) t := rfl

theorem pairJump_eq_sub (i j : V) (sq : Bool) (k a : V) (t : ℝ) :
    pairJump hG c w ℓ ρ χ i j sq k a t =
      pairAt hG c w ℓ ρ χ i j sq a t - pairAt hG c w ℓ ρ χ i j sq k t := by
  cases sq <;> simp [pairJump, pairAt, compensatedAt]
  ring

variable {hG c w ℓ ρ χ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v)
  (hχ : ∀ e n, 0 ≤ χ e n) (hC : ContDiffOn ℝ 1 w (Ici c))
  (htend : Tendsto (fun n ↦ (skeleton hG w ℓ ρ χ n).time) atTop atTop)

include hconn hw hc hχ hC

theorem continuousOn_phiAt_localTime (i j k : V) :
    ContinuousOn (fun u ↦ phiAt G (R u) i j k) (Ici 0) := by
  have hL : Continuous (fun u v ↦ L v u) :=
    continuous_pi fun v ↦ (lipschitzWith_localTime hw hc hχ v).continuous
  exact (contDiffOn_phiAt hconn hw hC i j k).continuousOn.comp hL.continuousOn
    fun u hu v ↦ (hc v).trans (localTime_mem_Icc hw hc hχ v hu).1

theorem continuousOn_phiGenerator_localTime (i j k : V) :
    ContinuousOn (fun u ↦ phiGenerator G c w i j k (fun v ↦ L v u)) (Ici 0) := by
  have hL : Continuous (fun u v ↦ L v u) :=
    continuous_pi fun v ↦ (lipschitzWith_localTime hw hc hχ v).continuous
  exact (continuousOn_phiGenerator hconn hw hC i j k).comp hL.continuousOn
    fun u hu v ↦ (hc v).trans (localTime_mem_Icc hw hc hχ v hu).1

include htend

theorem intervalIntegrable_phiGenerator (i j : V) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun u ↦ phiGenerator G c w i j (X u) (fun v ↦ L v u))
      volume 0 t := by
  exact intervalIntegrable_position hw hc hχ htend ht
    (F := fun k u ↦ phiGenerator G c w i j k (fun v ↦ L v u))
    (continuousOn_phiGenerator_localTime hconn hw hc hχ hC i j)

theorem continuousOn_compensatedAt (i j k : V) :
    ContinuousOn (compensatedAt hG c w ℓ ρ χ i j k) (Ici 0) := by
  exact ((continuousOn_phiAt_localTime hconn hw hc hχ hC i j k).sub continuousOn_const).sub
    (continuousOn_holding_primitive fun _ ↦
      intervalIntegrable_phiGenerator hconn hw hc hχ hC htend i j)

theorem continuousOn_pairAt (i j : V) (sq : Bool) (k : V) :
    ContinuousOn (pairAt hG c w ℓ ρ χ i j sq k) (Ici 0) := by
  have h := continuousOn_compensatedAt hconn hw hc hχ hC htend i j k
  cases sq
  · exact h
  · exact (h.pow 2).sub (continuousOn_holding_primitive fun _ ↦
      intervalIntegrable_bracketIntegrand hconn hw hc hχ hC htend i j)

theorem continuousOn_pairJump (i j : V) (sq : Bool) (k a : V) :
    ContinuousOn (pairJump hG c w ℓ ρ χ i j sq k a) (Ici 0) := by
  have h := continuousOn_pairAt hconn hw hc hχ hC htend i j sq
  exact ((h a).sub (h k)).congr fun u _ ↦ pairJump_eq_sub hG c w ℓ ρ χ i j sq k a u

end NonlinearVRJP
