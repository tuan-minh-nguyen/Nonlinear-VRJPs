/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.PositionPath
public import NonlinearVRJP.Construction.ResidualPos
import NonlinearVRJP.Localisation.NonExplosion

/-!
# The sample path assertion of Proposition 2.1

For the bounded degree graphs of Theorem 1.2 we verify the path properties
in `paper/main.tex`, lines 99–101, 111–113 and 271–275. We work in any
Hausdorff topology on the vertices, in particular the discrete topology.
The conditional transition probabilities in lines 102–106 are separate.
-/

public section

open SimpleGraph Filter MeasureTheory ProbabilityTheory Set

namespace NonlinearVRJP

open Classical in
/-- Almost surely the process starts at ρ, is càdlàg, and jumps exactly
at the positive jump times of the skeleton. At each jump the endpoints
are adjacent. The local times have the stated occupation formula. -/
theorem ae_isCadlag_position {V Ω : Type*} [TopologicalSpace V] [T2Space V]
    [Nontrivial V] {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected)
    (hdeg : BddAbove (Set.range fun v ↦ G.degree v)) {w : ℝ → ℝ} {ℓ : V → ℝ} {c : ℝ}
    (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Ici c))
    (hc : ∀ v, c ≤ ℓ v) (hℓ : BddAbove (Set.range ℓ))
    (ρ : V) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : G.Dart → ℕ → Ω → ℝ) (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) :
    ∀ᵐ ω ∂P,
      let g := neighborSet_nonempty_of_connected hconn
      let Y := fun e k ↦ χ e k ω
      let X := position g w ℓ ρ Y
      X 0 = ρ ∧ IsCadlag X ∧
      (∀ t, (Function.leftLim X t ≠ X t ↔ ∃ n : ℕ, t = (skeleton g w ℓ ρ Y (n+1)).time) ∧
        (Function.leftLim X t ≠ X t → G.Adj (Function.leftLim X t) (X t))) ∧
      (∀ v t, 0 ≤ t → localTime g w ℓ ρ Y v t =
        ℓ v + ∫ u in (0 : ℝ)..t, if X u = v then (1 : ℝ) else 0) := by
  filter_upwards [ae_clock_regular hconn P χ hind hlaw,
    ae_strictMono_skeleton_time hconn hw hm hc ρ P χ hind hlaw,
    ae_tendsto_skeleton_time_of_bounded_degree hconn hdeg hw hm hc hℓ ρ P χ hind hlaw]
    with ω hω hs hd
  intro g Y X
  refine ⟨position_between_jumps hw hc hω.1 (n := 0) le_rfl (hs (Nat.lt_succ_self 0)),
    isCadlag_position hw hc hω.1 hd, position_jump_iff hw hc hω.1 hd hs, ?_⟩
  intro v t ht
  have h := integral_occupation hw hc hω.1 hd v ht (continuousOn_const (c := (1 : ℝ)))
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
  exact (add_sub_cancel _ _).symm.trans (congrArg (ℓ v + ·) h.symm)

end NonlinearVRJP
