/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.PhiDerivative
public import NonlinearVRJP.Poisson.HitDifferentiable
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Continuous differentiability of φ in the local times

For Propositions 5.1 and 5.2 (`paper/main.tex`, lines 864–891 and 949–955),
we prove that φ is continuously differentiable in the vector of positive
rates. For a weight function of class `C¹` on `[c, ∞)`, we then prove
continuity of the partial derivative at the current vertex, including
the right derivative when the local time at that vertex is `c`.
-/

@[expose] public section

noncomputable section

open Finset Set

namespace NonlinearVRJP.Poisson

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Extension of φ to all rate vectors by the formula for the two columns of Q. -/
def phiAt (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → ℝ) (i j k : V) : ℝ :=
  invariant r i * (∑ h, invariant r h * hitAt G r i h - hitAt G r i k) / r i -
    invariant r j * (∑ h, invariant r h * hitAt G r j h - hitAt G r j k) / r j

/-- Partial derivative with respect to the local time at the current vertex `k`.
At the lower endpoint `c` we take the right derivative. -/
def phiPartial (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) (w : ℝ → ℝ)
    (i j k : V) (z : V → ℝ) : ℝ :=
  derivWithin (fun t ↦ phiAt G (Function.update (fun v ↦ w (z v)) k (w t)) i j k)
    (Ici c) (z k)

variable {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
  {r : V → ℝ} (hr : ∀ v, 0 < r v)

theorem phiAt_eq_phi (i j k : V) : phiAt G r i j k = phi hconn hr i j k := by
  simp only [phiAt, phi, poissonQ, hitAt_eq_hit hconn hr]

include hconn hr in
theorem contDiffAt_phiAt (i j k : V) :
    ContDiffAt ℝ 1 (fun s ↦ phiAt G s i j k) r := by
  have hh (a b : V) : ContDiffAt ℝ 1 (fun s ↦ hitAt G s a b) r :=
    contDiffAt_pi.mp (contDiffAt_hitAt hconn hr a) b
  have he (v : V) : ContDiffAt ℝ 1 (fun s : V → ℝ ↦ s v) r :=
    contDiffAt_pi.mp contDiffAt_id v
  have hsum : ContDiffAt ℝ 1 (fun s : V → ℝ ↦ ∑ v, s v) r :=
    ContDiffAt.sum fun v _ ↦ he v
  have hpos : 0 < ∑ v, r v := sum_pos (fun v _ ↦ hr v) ⟨k, mem_univ _⟩
  have hp (v : V) : ContDiffAt ℝ 1 (fun s ↦ invariant s v) r :=
    (he v).div hsum hpos.ne'
  have hq (a : V) : ContDiffAt ℝ 1 (fun s ↦ invariant s a *
      (∑ h, invariant s h * hitAt G s a h - hitAt G s a k) / s a) r := by
    have hm : ContDiffAt ℝ 1 (fun s ↦ ∑ h, invariant s h * hitAt G s a h) r :=
      ContDiffAt.sum fun h _ ↦ (hp h).mul (hh a h)
    exact ((hp a).mul (hm.sub (hh a k))).div (he a) (hr a).ne'
  exact (hq i).sub (hq j)

variable {w : ℝ → ℝ} {c : ℝ} (hw : ∀ t, c ≤ t → 0 < w t)
  (hC : ContDiffOn ℝ 1 w (Ici c))

include hC in
omit [DecidableEq V] in
private theorem contDiffOn_rates :
    ContDiffOn ℝ 1 (fun z : V → ℝ ↦ fun v ↦ w (z v)) {z | ∀ v, c ≤ z v} := by
  refine contDiffOn_pi.mpr fun v ↦ ?_
  exact hC.comp (contDiffOn_pi.mp contDiffOn_id v) fun _ hz ↦ hz v

include hconn hw hC

theorem contDiffOn_phiAt (i j k : V) :
    ContDiffOn ℝ 1 (fun z : V → ℝ ↦ phiAt G (fun v ↦ w (z v)) i j k)
      {z | ∀ v, c ≤ z v} := by
  intro z hz
  exact (contDiffAt_phiAt hconn (fun v ↦ hw (z v) (hz v)) i j k).comp_contDiffWithinAt z
    (contDiffOn_rates hC z hz)

/-- We differentiate with respect to the local time at `k`, keeping all other
local times fixed. The derivative is continuous in the full local time vector. -/
theorem continuousOn_phiPartial (i j k : V) :
    ContinuousOn (phiPartial G c w i j k) {z | ∀ v, c ≤ z v} := by
  unfold phiPartial
  let S := {z : V → ℝ | ∀ v, c ≤ z v}
  let R := fun z : V → ℝ ↦ fun v ↦ w (z v)
  let D := fun z : V → ℝ ↦ fun v ↦ if v = k then derivWithin w (Ici c) (z k) else 0
  let F := fun s ↦ phiAt G s i j k
  have hR : ContinuousOn R S := (contDiffOn_rates hC).continuousOn
  have hF (z : V → ℝ) (hz : z ∈ S) : ContDiffAt ℝ 1 F (R z) :=
    contDiffAt_phiAt hconn (fun v ↦ hw _ (hz v)) i j k
  have hDF : ContinuousOn (fun z ↦ fderiv ℝ F (R z)) S := fun z hz ↦
    ((hF z hz).continuousAt_fderiv one_ne_zero).comp_continuousWithinAt (hR z hz)
  have hD : ContinuousOn D S := by
    refine continuousOn_pi.mpr fun v ↦ ?_
    by_cases hv : v = k
    · simp only [D, hv, ite_true]
      exact (hC.continuousOn_derivWithin (uniqueDiffOn_Ici c) le_rfl).comp
        (continuous_apply k).continuousOn fun _ hz ↦ hz k
    · simp only [D, ite_eq_right hv]
      exact continuousOn_const
  refine (hDF.clm_apply hD).congr ?_
  intro z hz
  have hd : HasDerivWithinAt (fun t ↦ Function.update (R z) k (w t))
      (D z) (Ici c) (z k) := by
    refine hasDerivWithinAt_pi.mpr fun v ↦ ?_
    by_cases hv : v = k
    · simp only [D, hv, ite_true, Function.update_self]
      exact (hC.differentiableOn one_ne_zero (z k) (hz k)).hasDerivWithinAt
    · simp only [D, ite_eq_right hv, Function.update_of_ne hv]
      exact hasDerivWithinAt_const _ _ _
  have he : R z = Function.update (R z) k (w (z k)) := by simp [R]
  exact (((hF z hz).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivWithinAt_of_eq
    (z k) hd he).derivWithin (uniqueDiffOn_Ici c _ (hz k))

/-- The derivative in the drift term of Proposition 5.1(b), written in terms
of κ and its derivative at the current local time (`paper/main.tex`, line 891). -/
theorem phiPartial_eq_sum (i j k : V) {z : V → ℝ} (hz : ∀ v, c ≤ z v) :
    phiPartial G c w i j k z =
      let r := fun v ↦ w (z v)
      ∑ h, r h / (∑ v, r v) ^ 2 *
        (2 * derivWithin w (Ici c) (z k) / (∑ v, r v) * kappaCurve G r w i j k h (z k) -
          derivWithin (kappaCurve G r w i j k h) (Ici c) (z k)) := by
  let R := fun v ↦ w (z v)
  have hR : ∀ v, 0 < R v := fun v ↦ hw _ (hz v)
  have he : EqOn (fun t ↦ phiAt G (Function.update R k (w t)) i j k)
      (phiCurve G R w i j k) (Ici c) := by
    intro t ht
    exact (phiAt_eq_phi hconn (updated_rate_pos hR k (hw t ht)) i j k).trans
      (phiCurve_eq_phi_update hconn hR i j k (hw t ht)).symm
  have hd := (hC.differentiableOn one_ne_zero (z k) (hz k)).hasDerivWithinAt
  unfold phiPartial
  rw [derivWithin_congr he (he (hz k)),
    derivWithin_phiCurve hconn hR i j k (hz k) (show w (z k) = R k from rfl) hd]
  refine sum_congr rfl fun h _ ↦ ?_
  rw [kappaCurve_eq_kappa hconn hR i j k h (show w (z k) = R k from rfl)]

end NonlinearVRJP.Poisson
