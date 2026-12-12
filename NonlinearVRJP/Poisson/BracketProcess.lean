/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.BracketBounds
public import NonlinearVRJP.Poisson.PhiSmooth
public import NonlinearVRJP.Construction.Occupation

/-!
# The carré du champ along the path

For the integrand Λ in Proposition 5.1(a) (`paper/main.tex`, lines 882–888),
we sum the squared increments of φ weighted by the current jump rates. We
identify the resulting expression with the sum in terms of κ and prove
integrability on bounded time intervals. For the tail estimates in
Propositions 5.5 and 5.7 (lines 1123–1147 and 1444–1464), we also check
measurability with respect to time on every interval `(t, ∞)` with `t ≥ 0`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace NonlinearVRJP

open Poisson

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [G.LocallyFinite] [DecidableRel G.Adj]
  (hG : ∀ v, (G.neighborSet v).Nonempty) (w : ℝ → ℝ) (ℓ : V → ℝ)
  (ρ : V) (χ : G.Dart → ℕ → ℝ)

local notation "X" => position hG w ℓ ρ χ
local notation "L" => localTime hG w ℓ ρ χ

/-- The rate Λ at time `u`, with the current position and local times. -/
def bracketIntegrand (i j : V) (u : ℝ) : ℝ :=
  let r := fun v ↦ w (L v u)
  ∑ h ∈ G.neighborFinset (X u), r h * (phiAt G r i j h - phiAt G r i j (X u)) ^ 2

variable {hG w ℓ ρ χ} {c : ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v)
  (hχ : ∀ e n, 0 ≤ χ e n)

theorem bracketIntegrand_eq (i j : V) {u : ℝ} (hu : 0 ≤ u) :
    bracketIntegrand hG w ℓ ρ χ i j u =
      bracketRate hconn (r := fun v ↦ w (L v u))
        (fun v ↦ hw _ ((hc v).trans (localTime_mem_Icc hw hc hχ v hu).1)) i j (X u) := by
  let r := fun v ↦ w (L v u)
  have hr (v) : 0 < r v := hw _ ((hc v).trans (localTime_mem_Icc hw hc hχ v hu).1)
  have hφ : phiAt G r i j = phi hconn hr i j := funext (phiAt_eq_phi hconn hr i j)
  change (∑ h ∈ G.neighborFinset (X u), r h *
    (phiAt G r i j h - phiAt G r i j (X u)) ^ 2) = bracketRate hconn hr i j (X u)
  rw [hφ, bracketRate_eq_gen, gen_sq_sub_two_mul_gen]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext h
  simp

variable (hC : ContDiffOn ℝ 1 w (Ici c))
  (htend : Tendsto (fun n ↦ (skeleton hG w ℓ ρ χ n).time) atTop atTop)

include hconn hw hc hχ hC htend

/-- We integrate over each holding interval with the position fixed. -/
theorem intervalIntegrable_bracketIntegrand (i j : V) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (bracketIntegrand hG w ℓ ρ χ i j) volume 0 t := by
  let R := fun u v ↦ w (L v u)
  let F := fun k u ↦ ∑ h ∈ G.neighborFinset k,
    R u h * (phiAt G (R u) i j h - phiAt G (R u) i j k) ^ 2
  have hL : Continuous (fun u v ↦ L v u) :=
    continuous_pi fun v ↦ (lipschitzWith_localTime hw hc hχ v).continuous
  have hR (v) : ContinuousOn (fun u ↦ R u v) (Ici 0) :=
    hC.continuousOn.comp (lipschitzWith_localTime hw hc hχ v).continuous.continuousOn
      fun u hu ↦ (hc v).trans (localTime_mem_Icc hw hc hχ v hu).1
  have hφ (v) : ContinuousOn (fun u ↦ phiAt G (R u) i j v) (Ici 0) :=
    (contDiffOn_phiAt hconn hw hC i j v).continuousOn.comp hL.continuousOn
      fun u hu a ↦ (hc a).trans (localTime_mem_Icc hw hc hχ a hu).1
  refine intervalIntegrable_position hw hc hχ htend ht (F := F) fun k ↦ ?_
  exact continuousOn_finsetSum _ fun h _ ↦ (hR h).mul (((hφ h).sub (hφ k)).pow 2)

/-- Time measurability on a half-line, by a countable union of bounded intervals. -/
theorem aestronglyMeasurable_bracketIntegrand (i j : V) {t : ℝ} (ht : 0 ≤ t) :
    AEStronglyMeasurable (bracketIntegrand hG w ℓ ρ χ i j) (volume.restrict (Ioi t)) := by
  have hcov : (⋃ n : ℕ, Ioc (0 : ℝ) n) = Ioi 0 :=
    iUnion_Ioc_eq_Ioi_self_iff.mpr fun x _ ↦ exists_nat_ge x
  refine AEStronglyMeasurable.mono_set (Ioi_subset_Ioi ht) ?_
  rw [← hcov, aestronglyMeasurable_iUnion_iff]
  intro n
  exact (intervalIntegrable_bracketIntegrand hconn hw hc hχ hC htend i j
    (Nat.cast_nonneg n)).1.aestronglyMeasurable

end NonlinearVRJP
