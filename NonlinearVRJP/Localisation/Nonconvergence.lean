/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.PairConditions
public import NonlinearVRJP.Localisation.BallTransfer
public import NonlinearVRJP.Construction.ClockCompletion

/-!
# Reduction of localisation to non-convergence with Ψ = 0

For Theorem 5.8 and Theorem 1.2(b) (`paper/main.tex`, lines 1605–1607
and 2112–2183), we combine the two pair arguments and the restriction
to finite balls. We pass to the completion of the given probability
space only for the martingale argument. The remaining alternative is
excluded by the zero-drift case of Proposition 4.1, lines 612–658.
We do not assume that non-convergence result here.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace NonlinearVRJP

open SimpleGraph Topology
open scoped NNReal

/-- A positive-probability event of convergence to a deterministic
level under the hypotheses of Proposition 4.1 with Ψ = 0. The filtration,
event and processes are fixed before choosing the sample path. -/
@[expose] def HasPositiveConvergenceEvent {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) : Prop :=
  ∃ (ℱ : Filtration ℝ≥0 mΩ) (Γ : Set Ω) (M R B σ : ℝ≥0 → Ω → ℝ)
    (α : ℝ≥0 → ℝ) (τ : ℝ≥0 → ℝ≥0) (z : ℝ),
    ZeroDriftConditions P ℱ Γ M R B σ α τ ∧ 0 < P Γ ∧
      ∀ᵐ ω ∂P, ω ∈ Γ → Tendsto (fun t ↦ M t ω + R t ω - z) atTop (𝓝 0)

variable {V Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Nontrivial V] {G : SimpleGraph V} [G.LocallyFinite] {c β C r : ℝ}
  {w : ℝ → ℝ} {ℓ : V → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Ici c))
  (hc : ∀ v, c ≤ ℓ v) (hpos : ∀ v, 0 < ℓ v)
  (hC : ContDiffOn ℝ 1 w (Ici c)) (hint : IntegrableOn (fun u ↦ (w u)⁻¹) (Ici c))
  (hβ : 1 < β) (hconst : 0 < C) (hr : 0 < r)
  (hscale : ∀ t, c ≤ t → ∀ q : ℝ, 0 < q → q ≤ r → c ≤ q * t → w (q * t) ≤ C * q ^ β * w t)
  (hlower : ∀ q > 0, ∃ ε > 0, ∀ᶠ t in atTop, ε ≤ w (q * t) / w t)
  (ρ : V) (χ : G.Dart → ℕ → Ω → ℝ)
  (hind : iIndepFun (fun q : G.Dart × ℕ ↦ χ q.1 q.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "Y" => (fun ω e k ↦ χ e k ω)

omit [IsProbabilityMeasure P] in
private theorem ae_not_mem_of_convergence
    (h : ¬ HasPositiveConvergenceEvent P)
    {ℱ : Filtration ℝ≥0 mΩ} {Γ : Set Ω} {M R B σ : ℝ≥0 → Ω → ℝ}
    {α : ℝ≥0 → ℝ} {τ : ℝ≥0 → ℝ≥0} {z : ℝ}
    (he : ZeroDriftConditions P ℱ Γ M R B σ α τ ∧
      ∀ᵐ ω ∂P, ω ∈ Γ → Tendsto (fun t ↦ M t ω + R t ω - z) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ω ∉ Γ := by
  have hΓ : P Γ = 0 := not_lt.mp (fun hp ↦
    h ⟨ℱ, Γ, M, R, B, σ, α, τ, z, he.1, hp, he.2⟩) |>.antisymm bot_le
  exact ae_iff.mpr (by simpa using hΓ)

include hw hm hc hpos hC hint hβ hconst hr hscale hlower hind hlaw

/-- On a finite graph we can discard both pair events simultaneously
unless one of the centred processes converges on an event of positive
probability under the hypotheses of Proposition 4.1. -/
theorem ae_no_pair_or_convergence [Fintype V] [P.IsComplete] :
    (∀ᵐ ω ∂P, ¬ pairEvent g w ℓ ρ (Y ω)) ∨ HasPositiveConvergenceEvent P := by
  classical
  let : MeasurableSpace V := ⊤
  let : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  refine or_iff_not_imp_right.mpr fun hn ↦ ?_
  obtain ⟨τ, hτ⟩ := exists_timeChange_pair_conditions hconn hw hm hc hC ρ χ hind hlaw
    hpos hint hβ hconst hr hscale hlower
  let I := fun ω ↦ {v | totalLocalTime g w ℓ ρ (Y ω) v = ⊤}
  let T := fun ω ↦ localTime g w ℓ ρ (Y ω)
  have ha (i j : V) : ∀ᵐ ω ∂P, G.Adj i j →
      ¬ 0 < liminf (fun t ↦ min (w (T ω i t)) (w (T ω j t)) / (∑ v, w (T ω v t))) atTop := by
    obtain ⟨B, h, -⟩ := hτ i j
    by_cases hij : G.Adj i j
    · exact (ae_not_mem_of_convergence hn (h hij)).mono fun _ hω _ ↦ hω
    · exact Eventually.of_forall fun _ h ↦ (hij h).elim
  have hd (i j : V) : ∀ᵐ ω ∂P, G.dist i j = 2 →
      (∀ u ∈ I ω, ∀ v ∈ I ω, u ≠ v → 2 ≤ G.dist u v) →
      ¬ 0 < liminf (fun t ↦ min (T ω i t) (T ω j t) / t) atTop := by
    obtain ⟨B, -, h⟩ := hτ i j
    by_cases hij : G.dist i j = 2
    · exact (ae_not_mem_of_convergence hn (h hij)).mono fun _ hω _ hs hr ↦ hω ⟨hs, hr⟩
    · exact Eventually.of_forall fun _ h ↦ (hij h).elim
  filter_upwards [ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (ha i)),
    ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (hd i))] with ω ha' hd'
  rintro (⟨i, j, hij, h⟩ | ⟨hs, i, j, hij, h⟩)
  · exact ha' i j hij h
  · exact hd' i j hij hs h

/-- Reduction of Theorem 5.8 for an arbitrary underlying probability space. -/
theorem ae_unique_or_convergence [Fintype V] :
    (∀ᵐ ω ∂P, ∃! i, totalLocalTime g w ℓ ρ (Y ω) i = ⊤) ∨
      HasPositiveConvergenceEvent P.completion := by
  let χ' : G.Dart → ℕ → NullMeasurableSpace Ω P → ℝ := χ
  obtain ⟨hind', hlaw'⟩ := clock_law_completion hind (fun q ↦ hlaw q.1 q.2)
  rcases ae_no_pair_or_convergence hconn hw hm hc hpos hC hint hβ hconst hr hscale hlower ρ
    χ' hind' (fun e k ↦ hlaw' (e, k)) with h | h
  · left
    have hp : ∀ᵐ ω ∂P, ¬ pairEvent g w ℓ ρ (Y ω) := h
    filter_upwards [hp, ae_unique_or_pair hconn hw hm hC.continuousOn hc hpos hint hβ hconst
      hr hscale hlower ρ P χ hind hlaw] with ω hn ha
    exact ha.resolve_right hn
  · exact .inr h

/-- Reduction of all three conclusions in Theorem 1.2(b). The second
alternative involves only real processes on the completed probability
space and contains no graph or reinforcement parameters. -/
theorem ae_star_or_convergence (hdeg : BddAbove (Set.range fun v ↦ G.degree v))
    (hℓ : BddAbove (Set.range ℓ)) :
    (∀ᵐ ω ∂P,
      let X := fun n ↦ (skeleton g w ℓ ρ (Y ω) n).pos
      let L := totalLocalTime g w ℓ ρ (Y ω)
      ∃ v, (L v = ⊤ ∧ ∀ u, L u = ⊤ → u = v) ∧
        (∀ u, G.Adj v u → {n | X n = u}.Infinite) ∧
        (∀ u, 2 ≤ G.dist v u → {n | X n = u}.Finite)) ∨
      HasPositiveConvergenceEvent P.completion := by
  refine or_iff_not_imp_right.mpr fun hn ↦ ?_
  let χ' : G.Dart → ℕ → NullMeasurableSpace Ω P → ℝ := χ
  obtain ⟨hind', hlaw'⟩ := clock_law_completion hind (fun q ↦ hlaw q.1 q.2)
  have hball (n : ℕ) : ∀ᵐ ω ∂P, ¬ ballPairEvent hconn w ℓ ρ (Y ω) n := by
    let U := {v | G.dist ρ v ≤ n + 1}
    let : Fintype U := (finite_setOf_dist_le hconn ρ (n + 1)).fintype
    let : Nontrivial U := nontrivial_dist_le_succ hconn ρ n
    let : (G.induce U).LocallyFinite := fun v ↦ ((G.induce U).neighborSet v).toFinite.fintype
    have hρ : ρ ∈ U := by simp [U]
    have hU : (G.induce U).Connected := connected_induce_dist_le hconn ρ (n + 1)
    have h := ae_no_pair_or_convergence (ℓ := fun v : U ↦ ℓ v) hU hw hm (fun v ↦ hc v)
      (fun v ↦ hpos v) hC hint hβ hconst hr hscale hlower ⟨ρ, hρ⟩
      (fun e ↦ χ' (inducedDart U e)) (iIndepFun_inducedDart hind' U)
      (fun e k ↦ hlaw' (inducedDart U e, k))
    exact h.resolve_right hn
  filter_upwards [ae_all_iff.mpr hball, ae_star_or_ball_pair hconn hw hm hC.continuousOn
    hc hpos hint hβ hconst hr hscale hlower ρ P χ hind hlaw hdeg hℓ] with ω hall halt
  refine halt.resolve_right fun h ↦ ?_
  obtain ⟨n, hn'⟩ := h.exists
  exact hall n hn'

end NonlinearVRJP
