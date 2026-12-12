/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.ClockLaw
public import NonlinearVRJP.Construction.Occupation
import NonlinearVRJP.Construction.JumpDensity
import NonlinearVRJP.Construction.ResidualPos

/-!
# Positive probability of a visit to a nonempty set

For Proposition 3.3 (`paper/main.tex`, lines 479–489), we prove positivity of
the conditioning probability. Starting from the initial vertex, we follow a
finite path. At each step the conditional probability of a jump to the next
vertex is strictly positive.
-/

public section

open SimpleGraph MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace NonlinearVRJP

variable {V Ω : Type*} [Nontrivial V] {G : SimpleGraph V} [G.LocallyFinite]
  {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Ici c))
  (hc : ∀ v, c ≤ ℓ v) (ρ : V) [MeasurableSpace Ω] (P : Measure Ω)
  [IsProbabilityMeasure P] (χ : G.Dart → ℕ → Ω → ℝ)
  (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "Y" => (fun ω e k ↦ χ e k ω)
local notation "S" => (fun ω ↦ skeleton g w ℓ ρ (Y ω))

include hw hm hc hind hlaw

private theorem prob_skeleton_succ_pos {n : ℕ} {v j : V} (haj : G.Adj v j)
    (hv : 0 < P {ω | (S ω n).pos = v}) :
    0 < P {ω | (S ω (n + 1)).pos = j} := by
  classical
  have : Countable V := countable_of_connected hconn
  let : MeasurableSpace V := ⊤
  let : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  let k : G.neighborSet v := ⟨j, haj⟩
  let r := fun ω (i : G.neighborSet v) ↦ w ((S ω n).localTime i)
  let R := fun ω ↦ ∑ i, r ω i
  let D := {ω | (S ω n).pos = v}
  let F := D.indicator (fun ω ↦ ENNReal.ofReal (r ω k / R ω))
  have hr (i : G.neighborSet v) : AEMeasurable (fun ω ↦ r ω i) P :=
    aemeasurable_skeleton_weight hconn hw hm hc ρ χ hind hlaw n i
  have hR : AEMeasurable R P := Finset.aemeasurable_fun_sum _ fun i _ ↦ hr i
  have hn := (ae_clock_regular hconn P χ hind hlaw).mono fun _ h ↦ h.1
  have hS := aemeasurable_skeleton g ρ hw hm hc (fun e l ↦ (hlaw e l).aemeasurable) hn n
  have hD : NullMeasurableSet D P := (hS.2.1.eq_const v).setOf
  have hF : AEMeasurable F P := ((hr k).div hR).ennreal_ofReal.indicator₀ hD
  have hp : ∀ᵐ ω ∂P, 0 < R ω ∧ 0 < r ω k := by
    filter_upwards [hn] with ω hω
    have hi (i : G.neighborSet v) : 0 < r ω i :=
      hw _ ((hc i).trans ((admissible_skeleton (hG := g) (ρ := ρ) hw hc hω n).2 i))
    have : Nonempty (G.neighborSet v) := ⟨k⟩
    exact ⟨Finset.sum_pos (fun i _ ↦ hi i) Finset.univ_nonempty, hi k⟩
  have hI : 0 < ∫⁻ ω, F ω ∂P := by
    refine pos_iff_ne_zero.mpr fun h ↦ hv.ne' ?_
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hp, (lintegral_eq_zero_iff' hF).mp h] with ω hω heq
    intro hmem
    have hpos : 0 < F ω := by
      rw [show F ω = _ from indicator_of_mem (show ω ∈ D from hmem) _]
      exact ENNReal.ofReal_pos.mpr (div_pos hω.2 hω.1)
    exact hpos.ne' heq
  have he := measure_next_jump hconn hw hm hc ρ χ hind hlaw n v k MeasurableSet.univ
  refine hI.trans_le (le_trans (le_of_eq (Eq.trans ?_ he.symm))
    (measure_mono (fun _ h ↦ h.2.1)))
  refine lintegral_congr_ae ?_
  filter_upwards [hp] with ω hω
  have : IsProbabilityMeasure (expMeasure (R ω)) := isProbabilityMeasure_expMeasure hω.1
  change F ω = if (S ω n).pos = v then
    ENNReal.ofReal (r ω k / R ω) * expMeasure (R ω) {u | True} else 0
  simp [F, D, indicator]

/-- Every vertex has positive probability at some finite jump number. -/
theorem exists_prob_skeleton_pos (v : V) :
    ∃ n, 0 < P {ω | (S ω n).pos = v} := by
  have hr := (reachable_iff_reflTransGen _ _).mp (hconn.preconnected ρ v)
  induction hr with
  | refl =>
    refine ⟨0, ?_⟩
    change 0 < P {ω | ρ = ρ}
    simp
  | tail _ h ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, prob_skeleton_succ_pos hconn hw hm hc ρ P χ hind hlaw h hn⟩

/-- The probability of a visit to a nonempty set `W` is strictly positive. -/
theorem prob_position_mem_pos (W : Set V) (hW : W.Nonempty) :
    0 < P.real {ω | ∃ t : ℝ, 0 ≤ t ∧ position g w ℓ ρ (Y ω) t ∈ W} := by
  obtain ⟨v, hv⟩ := hW
  obtain ⟨n, hn⟩ := exists_prob_skeleton_pos hconn hw hm hc ρ P χ hind hlaw v
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  refine (hn.trans_le (measure_mono_ae ?_)).ne'
  filter_upwards [ae_clock_regular hconn P χ hind hlaw,
    ae_strictMono_skeleton_time hconn hw hm hc ρ P χ hind hlaw] with ω hω hs
  intro hpos
  refine ⟨(S ω n).time, hs.monotone (Nat.zero_le n), ?_⟩
  rw [position_between_jumps hw hc hω.1 le_rfl (hs (Nat.lt_succ_self n)),
    show (S ω n).pos = v from hpos]
  exact hv

end NonlinearVRJP
