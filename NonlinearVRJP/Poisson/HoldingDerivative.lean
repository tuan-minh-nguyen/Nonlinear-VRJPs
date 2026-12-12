/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.HoldingContinuity
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Derivatives between consecutive jumps

For Proposition 5.1(a) (`paper/main.tex`, lines 874–888 and 897–924),
only the local time of the occupied vertex increases between consecutive
jumps. We differentiate φ in that coordinate. After subtracting the full
generator, the derivative of M is the negative of the spatial generator.
-/

public section

noncomputable section

open Filter Topology MeasureTheory Set

namespace NonlinearVRJP

open Poisson

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [G.LocallyFinite] [DecidableRel G.Adj] {hG : ∀ v, (G.neighborSet v).Nonempty}
  {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ} {ρ : V} {χ : G.Dart → ℕ → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v)
  (hχ : ∀ e n, 0 ≤ χ e n) (hC : ContDiffOn ℝ 1 w (Ici c))
  (htend : Tendsto (fun n ↦ (skeleton hG w ℓ ρ χ n).time) atTop atTop)

local notation "S" => skeleton hG w ℓ ρ χ
local notation "X" => position hG w ℓ ρ χ
local notation "L" => localTime hG w ℓ ρ χ
local notation "R" => (fun t v ↦ w (L v t))

include hconn hw hc hχ hC

/-- In the interior of a holding interval the relevant local time is
strictly above c, even for a first visit with initial local time c. -/
theorem hasDerivAt_phiAt_holding (i j : V) {n : ℕ} {t : ℝ}
    (ht : t ∈ Ioo (S n).time (S (n+1)).time) :
    HasDerivAt (fun u ↦ phiAt G (R u) i j (S n).pos)
      (phiPartial G c w i j (S n).pos (fun v ↦ L v t)) t := by
  let k := (S n).pos
  have h0 : 0 ≤ (S n).time := monotone_skeleton_time hw hc hχ (Nat.zero_le n)
  have hk : c < L k t := by
    rw [localTime_between_jumps hw hc hχ ht.1.le ht.2.le, ite_eq_left (show (S n).pos = k from rfl)]
    exact lt_add_of_le_of_pos ((hc k).trans ((admissible_skeleton hw hc hχ n).2 k))
      (sub_pos.mpr ht.1)
  let F := fun r ↦ Function.update (R t) k (w r)
  have hF : DifferentiableAt ℝ F (L k t) := by
    refine differentiableAt_pi.mpr fun v ↦ ?_
    by_cases hv : v = k
    · simp only [F, hv, Function.update_self]
      exact (hC.differentiableOn one_ne_zero _ hk.le).differentiableAt (Ici_mem_nhds hk)
    · simp only [F, Function.update_of_ne hv]
      exact differentiableAt_const _
  have hpos (v) : 0 < F (L k t) v := by
    have he : F (L k t) = R t := by simp [F]
    rw [he]
    exact hw _ ((hc v).trans (localTime_mem_Icc hw hc hχ v (h0.trans ht.1.le)).1)
  have hφ : HasDerivAt (fun r ↦ phiAt G (F r) i j k)
      (phiPartial G c w i j k (fun v ↦ L v t)) (L k t) := by
    rw [phiPartial, derivWithin_of_mem_nhds (Ici_mem_nhds hk)]
    exact (((contDiffAt_phiAt hconn hpos i j k).differentiableAt one_ne_zero).comp _ hF).hasDerivAt
  have hL : HasDerivAt (L k) 1 t := by
    refine (((hasDerivAt_id' t).sub_const (S n).time).const_add
      ((S n).localTime k)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    rw [localTime_between_jumps hw hc hχ hu.1.le hu.2.le, ite_eq_left (show (S n).pos = k from rfl)]
  have h := hφ.comp t hL
  rw [mul_one] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  have he : F (L k u) = R u := by
    funext v
    by_cases hv : v = k
    · simp [F, hv]
    · dsimp [F]
      rw [Function.update_of_ne hv,
        localTime_between_jumps hw hc hχ ht.1.le ht.2.le v,
        localTime_between_jumps hw hc hχ hu.1.le hu.2.le v,
        ite_eq_right (Ne.symm hv), ite_eq_right (Ne.symm hv)]
  exact congrArg (fun r ↦ phiAt G r i j k) he.symm

omit hconn hC [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma hasDerivAt_holding_primitive {n : ℕ} {t : ℝ}
    (ht : t ∈ Ioo (S n).time (S (n+1)).time) {f : V → ℝ → ℝ}
    (hf : ContinuousOn (f (S n).pos) (Ici 0))
    (hi : IntervalIntegrable (fun u ↦ f (X u) u) volume 0 t) :
    HasDerivAt (fun r ↦ ∫ u in (0 : ℝ)..r, f (X u) u) (f (S n).pos t) t := by
  have h0 : 0 ≤ (S n).time := monotone_skeleton_time hw hc hχ (Nat.zero_le n)
  have hcont : ContinuousOn (fun u ↦ f (X u) u) (Ioo (S n).time (S (n+1)).time) := by
    refine (hf.mono (show Ioo (S n).time (S (n+1)).time ⊆ Ici 0 from fun _ hu ↦ h0.trans hu.1.le)).congr ?_
    intro u hu
    change f (X u) u = f (S n).pos u
    rw [position_between_jumps hw hc hχ hu.1.le hu.2]
  have h := intervalIntegral.integral_hasDerivAt_right hi
    (hcont.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hcont.continuousAt (Ioo_mem_nhds ht.1 ht.2))
  rw [position_between_jumps hw hc hχ ht.1.le ht.2] at h
  exact h

include htend

theorem hasDerivAt_compensatedAt_holding (i j : V) {n : ℕ} {t : ℝ}
    (ht : t ∈ Ioo (S n).time (S (n+1)).time) :
    HasDerivAt (compensatedAt hG c w ℓ ρ χ i j (S n).pos)
      (-(gen G (R t) (phiAt G (R t) i j) (S n).pos)) t := by
  have h0 : 0 ≤ (S n).time := monotone_skeleton_time hw hc hχ (Nat.zero_le n)
  have h := hasDerivAt_holding_primitive hw hc hχ ht
    (f := fun k u ↦ phiGenerator G c w i j k (fun v ↦ L v u))
    (continuousOn_phiGenerator_localTime hconn hw hc hχ hC i j _)
    (intervalIntegrable_phiGenerator hconn hw hc hχ hC htend i j (h0.trans ht.1.le))
  have h' := ((hasDerivAt_phiAt_holding hconn hw hc hχ hC i j ht).sub_const
    (phiAt G (fun v ↦ w (ℓ v)) i j ρ)).sub h
  rw [phiGenerator, sub_add_cancel_left] at h'
  exact h'

private lemma hasDerivAt_bracket_holding (i j : V) {n : ℕ} {t : ℝ}
    (ht : t ∈ Ioo (S n).time (S (n+1)).time) :
    HasDerivAt (fun r ↦ ∫ u in (0 : ℝ)..r, bracketIntegrand hG w ℓ ρ χ i j u)
      (∑ a ∈ G.neighborFinset (S n).pos,
        R t a * (phiAt G (R t) i j a - phiAt G (R t) i j (S n).pos) ^ 2) t := by
  have h0 : 0 ≤ (S n).time := monotone_skeleton_time hw hc hχ (Nat.zero_le n)
  have hR (v) : ContinuousOn (fun u ↦ R u v) (Ici 0) :=
    hC.continuousOn.comp (lipschitzWith_localTime hw hc hχ v).continuous.continuousOn
      fun u hu ↦ (hc v).trans (localTime_mem_Icc hw hc hχ v hu).1
  have hφ := continuousOn_phiAt_localTime (hG := hG) (ρ := ρ) hconn hw hc hχ hC i j
  refine hasDerivAt_holding_primitive hw hc hχ ht
    (f := fun k u ↦ ∑ a ∈ G.neighborFinset k,
      R u a * (phiAt G (R u) i j a - phiAt G (R u) i j k) ^ 2) ?_
    (intervalIntegrable_bracketIntegrand hconn hw hc hχ hC htend i j (h0.trans ht.1.le))
  exact continuousOn_finsetSum _ fun a _ ↦ (hR a).mul (((hφ a).sub (hφ _)).pow 2)

/-- The derivative on the open holding interval is minus the sum over
possible jumps of the increment times the corresponding rate. -/
theorem hasDerivAt_pairAt_holding (i j : V) (sq : Bool) {n : ℕ} {t : ℝ}
    (ht : t ∈ Ioo (S n).time (S (n+1)).time) :
    HasDerivAt (pairAt hG c w ℓ ρ χ i j sq (S n).pos)
      (-(∑ a : G.neighborSet (S n).pos,
        pairJump hG c w ℓ ρ χ i j sq (S n).pos a.val t * w ((S n).localTime a.val))) t := by
  let k := (S n).pos
  let M := compensatedAt hG c w ℓ ρ χ i j k
  let δ := fun a ↦ phiAt G (R t) i j a - phiAt G (R t) i j k
  let g := gen G (R t) (phiAt G (R t) i j) k
  let Λ := ∑ a ∈ G.neighborFinset k, R t a * δ a ^ 2
  have hrate (a : G.neighborSet k) : R t a.val = w ((S n).localTime a.val) := by
    have hne : (S n).pos ≠ a.val := (show G.Adj k a.val from a.property).ne
    dsimp
    rw [localTime_between_jumps hw hc hχ ht.1.le ht.2.le, ite_eq_right hne, add_zero]
  have hM : HasDerivAt M (-g) t := hasDerivAt_compensatedAt_holding hconn hw hc hχ hC htend i j ht
  have hsum (f : V → ℝ) : (∑ a ∈ G.neighborFinset k, f a) =
      ∑ a : G.neighborSet k, f a.val :=
    Finset.sum_subtype _ (fun v ↦ G.mem_neighborFinset k v) f
  have hgen : g = ∑ a ∈ G.neighborFinset k, R t a * δ a := by
    unfold g gen
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext v
    simp
  cases sq
  · have hg : g = ∑ a : G.neighborSet k, δ a.val * w ((S n).localTime a.val) := by
      rw [hgen, hsum]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [hrate, mul_comm]
    rw [hg] at hM
    exact hM
  · have hΛ : HasDerivAt (fun r ↦ ∫ u in (0 : ℝ)..r, bracketIntegrand hG w ℓ ρ χ i j u)
        Λ t := hasDerivAt_bracket_holding hconn hw hc hχ hC htend i j ht
    have hd := (hM.fun_pow 2).sub hΛ
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at hd
    have hg : 2 * M t * -g - Λ = -(∑ a : G.neighborSet k,
        (2 * M t * δ a.val + δ a.val ^ 2) * w ((S n).localTime a.val)) := by
      rw [show 2 * M t * -g - Λ = -(2 * M t * g + Λ) from by ring]
      congr 1
      rw [hgen]
      unfold Λ
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, hsum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hrate]
      ring
    rw [hg] at hd
    exact hd

end NonlinearVRJP
