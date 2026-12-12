/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Analysis.PowerApproximation
public import NonlinearVRJP.Construction.ClockCompletion
import NonlinearVRJP.Poisson.PairConditions
import NonlinearVRJP.Analysis.BracketMaximal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A uniform probability bound for the transformed fluctuations

We apply the martingale estimate at time nT to the process in
`paper/main.tex`, lines 2251–2268. A bound on the bracket suffices
to control the error in the recovery of local times, lines 2294–2307.
We work on the completion of the given probability space.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearVRJP

variable {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype V] [Nontrivial V] {G : SimpleGraph V} [G.LocallyFinite]
  {ϑ : V → ℝ} {α T : ℝ}

local notation "Y" => (fun (χ : G.Dart → ℕ → Ω → ℝ) ω e k ↦ χ e k ω)

private theorem measureReal_fluctuation_tail_complete [P.IsComplete] (hconn : G.Connected)
    (hϑ : ∀ v, 0 < ϑ v) (hα : 1 < α) (hT : 0 ≤ T) (ρ : V) :
    ∃ C > (0 : ℝ), ∀ (n : ℝ), 0 < n → ∀ (χ : G.Dart → ℕ → Ω → ℝ),
    iIndepFun (fun q : G.Dart × ℕ ↦ χ q.1 q.2) P →
    (∀ e k, HasLaw (χ e k) (expMeasure 1) P) → ∀ i : V, ∀ L : ℝ, 0 < L →
    let g := neighborSet_nonempty_of_connected hconn
    let x := fun ω t v ↦ localTime g (fun u ↦ u ^ α) (fun j ↦ n * ϑ j)
      ρ (Y χ ω) v (n * t) / n
    let r := n ^ ((α + 1) / 2)
    P.real {ω | ∃ t ∈ Icc 0 T, C / r + L < |fluctuationDifference α r ρ (x ω t) ϑ i|} ≤
      C / L ^ 2 := by
  classical
  let : MeasurableSpace V := ⊤
  let : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  obtain ⟨C, hC, ha⟩ := exists_power_approximation hconn
    (neighborSet_nonempty_of_connected hconn) hϑ hα hT
  refine ⟨C, hC, ?_⟩
  intro n hn χ hind hlaw i L hL g x r
  let w := fun u : ℝ ↦ u ^ α
  let ℓ := fun v ↦ n * ϑ v
  obtain ⟨j, hj⟩ := Finite.exists_min ℓ
  let c := ℓ j
  have hc : 0 < c := mul_pos hn (hϑ j)
  have hw (s : ℝ) (hs : c ≤ s) : 0 < w s := Real.rpow_pos_of_pos (hc.trans_le hs) _
  have hm : MonotoneOn w (Ici c) :=
    fun _ hu _ _ huv ↦ Real.rpow_le_rpow (hc.le.trans hu) huv (zero_le_one.trans hα.le)
  have hdiff : ContDiffOn ℝ 1 w (Ici c) :=
    contDiffOn_id.rpow_const_of_ne (fun _ hu ↦ (hc.trans_le hu).ne')
  let U : ℝ≥0 := ⟨n * T, mul_nonneg hn.le hT⟩
  let M := fun (u : ℝ≥0) ω ↦ compensatedPhi g c w ℓ ρ (Y χ ω) i ρ u
  let A := fun (u : ℝ≥0) ω ↦ ∫ s in (0 : ℝ)..(u : ℝ), bracketIntegrand g w ℓ ρ (Y χ ω) i ρ s
  let D := r * n ^ (α - 1)
  have hD : 0 < D := mul_pos (Real.rpow_pos_of_pos hn _) (Real.rpow_pos_of_pos hn _)
  obtain ⟨-, hpath, hmM, hmA, -⟩ :=
    martingale_compensatedPhi_bracket hconn hw hm hj hdiff ρ χ hind hlaw i ρ
  have hzero : ∀ᵐ ω ∂P, M 0 ω = 0 := ae_compensatedPhi_zero hconn hw hj ρ χ hlaw i ρ
  have ha0 : ∀ᵐ ω ∂P, A 0 ω = 0 := Eventually.of_forall fun ω ↦ by simp [A]
  have hreg := ae_clock_regular hconn P χ hind hlaw
  have hb : ∀ᵐ ω ∂P, ∀ u ≤ U, A u ω ≤ C / D ^ 2 := by
    filter_upwards [hreg] with ω hω
    intro u hu
    have ht : (u : ℝ) / n ∈ Icc 0 T :=
      ⟨div_nonneg u.2 hn.le, (div_le_iff₀' hn).mpr hu⟩
    have h := (ha ρ (Y χ ω) hω.1 hω.2 n c hn hc hj i _ ht).2
    rw [mul_div_cancel₀ _ hn.ne'] at h
    exact (le_abs_self _).trans ((le_div_iff₀' (sq_pos_of_pos hD)).mpr h)
  have hmax := measureReal_exists_lt_abs_of_bracket (M := M) (A := A)
    hmM hmA hpath hzero ha0 hb (div_pos hL hD)
  have hprob : P.real {ω | ∃ u : ℝ≥0, u ≤ U ∧ L / D < |M u ω|} ≤ C / L ^ 2 := by
    refine hmax.trans_eq ?_
    field_simp
  refine le_trans ?_ hprob
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply measure_mono_ae
  filter_upwards [hreg] with ω hω
  rintro ⟨t, ht, hlarge⟩
  let u : ℝ≥0 := ⟨n * t, mul_nonneg hn.le ht.1⟩
  refine ⟨u, mul_le_mul_of_nonneg_left ht.2 hn.le, (div_lt_iff₀' hD).mpr ?_⟩
  have he : |fluctuationDifference α r ρ (x ω t) ϑ i - D * M u ω| ≤ C / r :=
    (ha ρ (Y χ ω) hω.1 hω.2 n c hn hc hj i t ht).1
  have ht' := abs_sub_abs_le_abs_sub (fluctuationDifference α r ρ (x ω t) ϑ i) (D * M u ω)
  rw [abs_mul, abs_of_pos hD] at ht'
  linarith only [hlarge, ht'.trans he]

/-- We control every scale under the original law of the clocks. -/
theorem exists_measureReal_fluctuation_tail (hconn : G.Connected)
    (hϑ : ∀ v, 0 < ϑ v) (hα : 1 < α) (hT : 0 ≤ T) (ρ : V)
    (χ : ℕ → G.Dart → ℕ → Ω → ℝ)
    (hind : ∀ n, iIndepFun (fun q : G.Dart × ℕ ↦ χ n q.1 q.2) P)
    (hlaw : ∀ n e k, HasLaw (χ n e k) (expMeasure 1) P) :
    let g := neighborSet_nonempty_of_connected hconn
    let x := fun (n : ℕ) ω (t : ℝ) v ↦ localTime g (fun u ↦ u ^ α) (fun j ↦ (n : ℝ) * ϑ j)
      ρ (Y (χ n) ω) v (n * t) / n
    let r := fun n : ℕ ↦ (n : ℝ) ^ ((α + 1) / 2)
    ∃ C > (0 : ℝ), ∀ n : ℕ, 0 < n → ∀ i : V, ∀ L : ℝ, 0 < L →
      P.real {ω | ∃ t ∈ Icc 0 T, C / r n + L <
        |fluctuationDifference α (r n) ρ (x n ω t) ϑ i|} ≤ C / L ^ 2 := by
  intro g x r
  obtain ⟨C, hC, hb⟩ :=
    measureReal_fluctuation_tail_complete (P := P.completion) hconn hϑ hα hT ρ
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  obtain ⟨hind', hlaw'⟩ := clock_law_completion (hind n) (fun q ↦ hlaw n q.1 q.2)
  exact hb n (Nat.cast_pos.mpr hn) (χ n) hind' (fun e k ↦ hlaw' (e, k))

end NonlinearVRJP
