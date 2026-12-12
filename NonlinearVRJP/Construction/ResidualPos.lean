/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.IndependentClock
import NonlinearVRJP.Construction.EnlargeClock

/-!
# Positivity of residual clocks at all jump times

For the coupling in `paper/main.tex`, lines 2172–2183, we exclude ties
without using the conditional transition law. If a residual vanishes for
the first time, we replace its active clock by a larger integer. The new
residual determines the old clock, contrary to independence and the
absence of atoms. We take a countable union over all choices.
-/

public section

open SimpleGraph Filter MeasureTheory ProbabilityTheory Set

namespace NonlinearVRJP

variable {V Ω : Type*} [Nontrivial V] {G : SimpleGraph V} [G.LocallyFinite]
  {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Ici c))
  (hwm : Measurable (fun t ↦ w (max c t)))
  (hc : ∀ v, c ≤ ℓ v) (ρ : V) [MeasurableSpace Ω] (P : Measure Ω)
  [IsProbabilityMeasure P] (χ : G.Dart → ℕ → Ω → ℝ)
  (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "Y" => (fun ω e k ↦ χ e k ω)

include hw hc hind hlaw

include hwm in
/-- All residual clocks are strictly positive at all steps. -/
theorem ae_residual_pos_of_measurable :
    ∀ᵐ ω ∂P, ∀ n e, 0 < (skeleton g w ℓ ρ (Y ω) n).residual e := by
  classical
  have : Countable V := countable_of_connected hconn
  have : Countable G.Dart := Dart.toProd_injective.countable
  have hpos : ∀ᵐ ω ∂P, ∀ e m, 0 < χ e m ω :=
    ae_all_iff.mpr fun e ↦ ae_all_iff.mpr fun m ↦ ae_pos_of_hasLaw_expMeasure (hlaw e m)
  have hne := ae_all_iff.mpr fun e ↦ ae_all_iff.mpr fun m ↦
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun b ↦
      ae_ne_replaced_residual_of_measurable g ρ hw hwm hc hind hlaw e m n b
  filter_upwards [hpos, hne] with ω hω hdiff
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro e
    have hnonneg := (admissible_skeleton (hG := g) (ρ := ρ) hw hc
      (fun d j ↦ (hω d j).le) n).1 e
    refine hnonneg.lt_of_ne fun he ↦ ?_
    let m := (skeleton g w ℓ ρ (Y ω) n).jumps e
    obtain ⟨b, hb⟩ := exists_nat_gt (χ e m ω)
    let ψ := fun d j ↦ if (d,j) = (e,m) then (b : ℝ) else χ d j ω
    have heq : ψ e m = b := ite_eq_left rfl
    have hr := residual_eq_sub_of_enlarge (hG := g) (ρ := ρ) (χ' := ψ)
      hw hc hω e m n (hb.trans_eq heq.symm) (fun d j h ↦ ite_eq_right h) ih rfl he.symm
    rw [heq] at hr
    exact hdiff e m n b (eq_sub_iff_add_eq.mpr (by
      change χ e m ω + (skeleton g w ℓ ρ ψ n).residual e = b
      rw [hr, add_sub_cancel]))

include hm in
/-- Strict positivity of the residuals for nondecreasing reinforcement. -/
theorem ae_residual_pos :
    ∀ᵐ ω ∂P, ∀ n e, 0 < (skeleton g w ℓ ρ (Y ω) n).residual e :=
  ae_residual_pos_of_measurable
    hconn hw (measurable_weight_max_of_monotoneOn hm) hc ρ P χ hind hlaw

include hm in
/-- In particular, consecutive jumps occur at distinct times. -/
theorem ae_strictMono_skeleton_time :
    ∀ᵐ ω ∂P, StrictMono (fun n ↦ (skeleton g w ℓ ρ (Y ω) n).time) := by
  filter_upwards [ae_residual_pos hconn hw hm hc ρ P χ hind hlaw,
    ae_clock_regular hconn P χ hind hlaw] with ω hω hreg
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hs := admissible_skeleton (hG := g) (ρ := ρ) hw hc hreg.1 n
  simp only [skeleton_succ_time]
  exact lt_add_of_pos_right _ (div_pos (hω n _) (hw _ ((hc _).trans (hs.2 _))))

end NonlinearVRJP
