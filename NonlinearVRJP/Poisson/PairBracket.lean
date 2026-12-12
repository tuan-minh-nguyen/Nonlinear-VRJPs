/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.Martingale
public import NonlinearVRJP.Poisson.TailTime
public import NonlinearVRJP.Poisson.BracketLimit

/-!
# Predictable quadratic variation on the two pair events

In Propositions 5.5 and 5.7 (`paper/main.tex`, lines 1121–1177 and
1435–1510), we verify conditions (ii) and (iii) of Proposition 4.1 for the
predictable process in Proposition 5.1(a). We choose the time change once
for all pairs, independently of the clocks. On each compact time interval
we also bound the martingale and its predictable bracket by a deterministic
constant, using the bounds for the martingale and its compensated square.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace NonlinearVRJP

open Asymptotics Topology
open scoped NNReal MeasureTheory.Filtration

private theorem restrict_timeChange {σ : ℝ → ℝ} (hc : ContinuousOn σ (Ici 0))
    (hm : MonotoneOn σ (Ici 0)) (hlt : ∀ t, 0 ≤ t → t < σ t)
    (ht : ∀ t, 0 ≤ t → Tendsto (fun n : ℕ ↦ σ^[n] t) atTop atTop) :
    let τ := fun t : ℝ≥0 ↦ (σ t).toNNReal
    Continuous τ ∧ Monotone τ ∧ (∀ t, t < τ t) ∧
      (∀ t, Tendsto (fun n : ℕ ↦ τ^[n] t) atTop atTop) ∧
      (∀ t, (τ t : ℝ) = σ t) := by
  intro τ
  have he (t : ℝ≥0) : (τ t : ℝ) = σ t := Real.coe_toNNReal _ (t.2.trans (hlt t t.2).le)
  refine ⟨continuous_real_toNNReal.comp
    (hc.comp_continuous NNReal.continuous_coe fun t ↦ t.2),
    fun s t h ↦ Real.toNNReal_mono (hm s.2 t.2 h), ?_, ?_, he⟩
  · intro t
    change (t : ℝ) < (τ t : ℝ)
    rw [he]
    exact hlt t t.2
  · intro t
    refine NNReal.tendsto_coe_atTop.mp ((ht t t.2).congr fun n ↦ ?_)
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', he, ih]

open SimpleGraph

variable {Ω V : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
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
local notation "X" => (fun ω ↦ position g w ℓ ρ (Y ω))

include hw hm hc hC hind hlaw

local notation "a₀" => (∑ v, ℓ v)

/-- On each of the two events the predictable bracket has a finite limit.
We bound the increment up to τ(t) from below and the remaining increment
up to infinity from above, with the same time change for both events. -/
theorem exists_timeChange_ae_pair_bracket (hpos : ∀ v, 0 < ℓ v)
    (hint : IntegrableOn (fun u ↦ (w u)⁻¹) (Ici c))
    (hlower : ∀ q > 0, ∃ ε > 0, ∀ᶠ t in atTop, ε ≤ w (q * t) / w t) :
    let ℱ := (positionFiltration P X
      (measurable_position_history_finite hconn hw hm hc ρ χ hind hlaw))₊
    let α := fun (p : ℕ) (t : ℝ≥0) ↦ Real.sqrt (reciprocalTail w p (t + a₀))
    ∃ τ : ℝ≥0 → ℝ≥0, Continuous τ ∧ Monotone τ ∧ (∀ t, t < τ t) ∧
      (∀ t, Tendsto (fun n : ℕ ↦ τ^[n] t) atTop atTop) ∧
      (∀ p, 1 ≤ p → Continuous (α p) ∧ StrictAnti (α p) ∧
        (∀ t, 0 < α p t) ∧ Tendsto (α p) atTop (𝓝 0)) ∧
      ∀ i j : V,
        let M := fun (t : ℝ≥0) (ω : Ω) ↦ compensatedPhi g c w ℓ ρ (Y ω) i j t
        ∃ B : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ B ∧
          (∀ ω, B 0 ω = 0 ∧ Continuous (fun t ↦ B t ω) ∧ Monotone (fun t ↦ B t ω)) ∧
          Martingale (fun t ω ↦ M t ω ^ 2 - B t ω) ℱ P ∧
          (∀ T : ℝ≥0, ∃ K ≥ 0, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → |M t ω| ≤ K ∧ |B t ω| ≤ K) ∧
          ∀ᵐ ω ∂P,
            let T := localTime g w ℓ ρ (Y ω)
            let I := {v | totalLocalTime g w ℓ ρ (Y ω) v = ⊤}
            let bounds := fun p ↦ ∃ L : ℝ, Tendsto (fun t ↦ B t ω) atTop (𝓝 L) ∧
              ((fun t ↦ α p t ^ 2 - α p (τ t) ^ 2) =O[atTop] (fun t ↦ B (τ t) ω - B t ω)) ∧
              ((fun t ↦ L - B t ω) =O[atTop] (fun t ↦ α p t ^ 2))
            (G.Adj i j →
              0 < liminf (fun t ↦ min (w (T i t)) (w (T j t)) / (∑ v, w (T v t))) atTop →
              bounds 3) ∧
            ((∀ v ∈ I, ∀ z ∈ I, v ≠ z → 2 ≤ G.dist v z) → G.dist i j = 2 →
              0 < liminf (fun t ↦ min (T i t) (T j t) / t) atTop → bounds 2) := by
  intro ℱ α
  obtain ⟨σ, hct, hmt, hlt, htend, hest⟩ :=
    exists_timeChange_ae_pair_estimates hconn hw hm hc hpos hC hint hlower ρ P χ hind hlaw
  obtain ⟨hcτ, hmτ, hltτ, htτ, -⟩ := restrict_timeChange hct hmt hlt htend
  let τ := fun t : ℝ≥0 ↦ (σ t).toNNReal
  refine ⟨τ, hcτ, hmτ, hltτ, htτ, ?_, ?_⟩
  · intro p hp
    have ha : c ≤ a₀ := (hc ρ).trans
      (Finset.single_le_sum (f := ℓ) (fun v _ ↦ (hpos v).le) (Finset.mem_univ ρ))
    obtain ⟨hcα, hmα, hpα, htα⟩ := sqrt_reciprocalTail_add hw hm hC.continuousOn hint hp ha
    exact ⟨hcα.comp_continuous NNReal.continuous_coe (fun t ↦ t.2),
      fun s t h ↦ hmα s.2 t.2 h, fun t ↦ hpα t t.2,
      htα.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)⟩
  intro i j M
  obtain ⟨-, -, -, -, B, hpB, heB, hcB, hMB⟩ :=
    martingale_compensatedPhi_bracket hconn hw hm hc hC ρ χ hind hlaw i j
  refine ⟨B, hpB, hcB, hMB, ?_, ?_⟩
  · intro T
    obtain ⟨C₁, h₁, hM⟩ := exists_bound_pairProcess hconn hw hc hC ρ χ hind hlaw i j false T.2
    obtain ⟨C₂, h₂, hQ⟩ := exists_bound_pairProcess hconn hw hc hC ρ χ hind hlaw i j true T.2
    refine ⟨C₁ + C₁ ^ 2 + C₂, add_nonneg (add_nonneg h₁ (sq_nonneg _)) h₂, ?_⟩
    filter_upwards [heB, hM, hQ] with ω hB hmω hqω
    intro t ht
    have hm' : |M t ω| ≤ C₁ := hmω t ⟨t.2, ht⟩
    have hq' : |M t ω ^ 2 - B t ω| ≤ C₂ := by
      rw [hB.1 t]
      exact hqω t ⟨t.2, ht⟩
    refine ⟨(hm'.trans (le_add_of_nonneg_right (sq_nonneg _))).trans
      (le_add_of_nonneg_right h₂), ?_⟩
    rw [← sub_sub_cancel (M t ω ^ 2) (B t ω)]
    refine (abs_sub _ _).trans (add_le_add ?_ hq')
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hm' _).trans (le_add_of_nonneg_left h₁)
  filter_upwards [heB, hest, ae_pair_bracket_tails hconn hw hm hc hpos hC hint hlower
    ρ P χ hind hlaw, ae_clock_regular hconn P χ hind hlaw,
    ae_tendsto_skeleton_time_of_finite hconn hw hm hc ρ P χ hind hlaw] with ω hB hE hT hω hd
  intro T I bounds
  let F := bracketIntegrand g w ℓ ρ (Y ω) i j
  have hloc : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable F volume 0 t :=
    fun _ ht ↦ intervalIntegrable_bracketIntegrand hconn hw hc hω.1 hC hd i j ht
  constructor
  · intro hij hlim
    obtain ⟨_, -, _, -, ht⟩ := hT.1 i j hij hlim
    exact bracket_estimates_of_integral_estimates (f := F) (τ := σ)
      (B := fun t ↦ B t ω) (α := fun t ↦ Real.sqrt (reciprocalTail w 3 (t + a₀)))
      hloc (ht.mono fun _ h ↦ h.1) hB.2 hlt (hE.1 i j hij hlim)
  · intro hsep hij hlim
    obtain ⟨_, -, _, -, ht⟩ := hT.2 hsep i j hij hlim
    exact bracket_estimates_of_integral_estimates (f := F) (τ := σ)
      (B := fun t ↦ B t ω) (α := fun t ↦ Real.sqrt (reciprocalTail w 2 (t + a₀)))
      hloc (ht.mono fun _ h ↦ h.1) hB.2 hlt (hE.2 hsep i j hij hlim)

end NonlinearVRJP
