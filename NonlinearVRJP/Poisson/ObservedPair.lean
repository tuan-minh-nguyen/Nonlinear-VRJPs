/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.PairObservation
public import NonlinearVRJP.Construction.ObservedHistory
import NonlinearVRJP.Localisation.Visits

/-!
# The compensated processes in the filtration of the position

For Proposition 5.1(a) (`paper/main.tex`, lines 874–888), we recover
both compensated processes from the observed path up to a fixed time.
We also express their possible jump increments on a closed holding
interval as measurable functions of the time and the history at the
start of the interval.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph

namespace NonlinearVRJP

variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
  {G : SimpleGraph V} [G.LocallyFinite] [DecidableRel G.Adj]
  {m : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Ici c))
  (hc : ∀ v, c ≤ ℓ v) (hC : ContDiffOn ℝ 1 w (Ici c))
  (ρ : V) (χ : G.Dart → ℕ → Ω → ℝ)
  (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "Y" => (fun ω e k ↦ χ e k ω)
local notation "S" => (fun ω ↦ skeleton g w ℓ ρ (Y ω))
local notation "H" => (fun ω ↦ jumpHistory g w ℓ ρ (Y ω))
local notation "X" => (fun ω ↦ position g w ℓ ρ (Y ω))

include hw hm hc hC hind hlaw

/-- At time t we require only measurability of the positions on [0,t]. -/
theorem aestronglyMeasurable_pairProcess (i j : V) (sq : Bool) {t : ℝ} (ht : 0 ≤ t)
    (hX : ∀ u ∈ Icc (0 : ℝ) t, ∀ v, MeasurableSet[m] {ω | X ω u = v}) :
    AEStronglyMeasurable[m] (fun ω ↦ pairProcess g c w ℓ ρ (Y ω) i j sq t) P := by
  let Z := fun ω u ↦ X ω (min u t)
  have hZ (u : ℝ) (hu : 0 ≤ u) (v : V) : MeasurableSet[m] {ω | Z ω u = v} :=
    hX _ ⟨le_min hu ht, min_le_right _ _⟩ v
  obtain ⟨f, hf, he⟩ := @exists_measurable_pairAt Ω V m _ _ G _ _ c w ℓ hconn hw hc hC ρ g i j sq Z hZ
  let F := fun ω ↦ ∑ k, {x | X x t = k}.indicator (fun x ↦ f k (x,t)) ω
  have hF : Measurable[m] F := by
    let : MeasurableSpace Ω := m
    exact Finset.measurable_fun_sum _ fun k _ ↦
      ((hf k).comp (measurable_id.prodMk measurable_const)).indicator (hX _ ⟨ht, le_rfl⟩ k)
  refine hF.aestronglyMeasurable.congr ?_
  filter_upwards [ae_clock_regular hconn P χ hind hlaw,
    ae_tendsto_skeleton_time_of_finite hconn hw hm hc ρ P χ hind hlaw] with ω hω hd
  have h (u) (hu : u ∈ Ioo 0 t) : Z ω u = X ω u := by simp [Z, min_eq_left hu.2.le]
  change F ω = _
  rw [pairProcess_eq_pairAt]
  simp [F, Set.indicator, he ω (Y ω) hω.1 hd t ht h]

/-- The value of the possible increment at the right endpoint still
depends only on the past history, the time and the proposed jump. -/
theorem exists_pairJump_history [MeasurableSpace V] [MeasurableSingletonClass V]
    (i j : V) (sq : Bool) (k a : V) (n : ℕ) :
    ∃ f : ((Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ)) × ℝ) → ℝ, Measurable f ∧
      ∀ᵐ ω ∂P, ∀ u ∈ Icc (S ω n).time (S ω (n+1)).time,
        f (H ω n,u) = pairJump g c w ℓ ρ (Y ω) i j sq k a u := by
  let Z := fun z u ↦ readPosition (G := G) u n z
  have hZ (u : ℝ) (_ : 0 ≤ u) (v : V) : MeasurableSet {z | Z z u = v} :=
    measurable_readPosition (G := G) u n (measurableSet_singleton v)
  obtain ⟨f, hf, he⟩ := exists_measurable_pairAt hconn hw hc hC ρ g i j sq Z hZ
  refine ⟨fun p ↦ f a p - f k p, (hf a).sub (hf k), ?_⟩
  filter_upwards [ae_clock_regular hconn P χ hind hlaw,
    ae_tendsto_skeleton_time_of_finite hconn hw hm hc ρ P χ hind hlaw] with ω hω hd
  intro u hu
  have hu₀ : 0 ≤ u :=
    (monotone_skeleton_time (hG := g) (ρ := ρ) hw hc hω.1 (Nat.zero_le n)).trans hu.1
  have h (s) (hs : s ∈ Ioo 0 u) : Z (H ω n) s = X ω s :=
    readPosition_jumpHistory hw hc hω.1 n hs.1.le (hs.2.trans_le hu.2)
  rw [pairJump_eq_sub]
  exact congrArg₂ (· - ·) (he _ _ hω.1 hd u hu₀ h a) (he _ _ hω.1 hd u hu₀ h k)

end NonlinearVRJP
