/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.CompactBounds
public import NonlinearVRJP.Localisation.Visits
import NonlinearVRJP.Construction.Measurability
import NonlinearVRJP.Construction.PositionPath

/-!
# Square integrability of the compensated process

In Proposition 5.1(a) (`paper/main.tex`, lines 882–907) we prove
measurability of M at random times by integrating on the product of
the probability space and the time interval. We then apply the uniform
bound for all nonnegative clock arrays. The martingale assertion requires
an additional conditional expectation identity.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped ENNReal

namespace NonlinearVRJP

open Poisson

variable {V Ω : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
  {w : ℝ → ℝ} {c : ℝ} {ℓ : V → ℝ} [MeasurableSpace Ω]

/-- Measurability at a nonnegative random time for functions of the current
vertex and the local times which are continuous in the local times. -/
theorem aemeasurable_position_localTime (hG : ∀ v, (G.neighborSet v).Nonempty)
    (ρ : V) (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Ici c))
    (hc : ∀ v, c ≤ ℓ v) {P : Measure Ω} {χ : G.Dart → ℕ → Ω → ℝ}
    (hχ : ∀ e n, AEMeasurable (χ e n) P) (hnn : ∀ᵐ ω ∂P, ∀ e n, 0 ≤ χ e n ω)
    (hd : ∀ᵐ ω ∂P, Tendsto (fun n ↦
      (skeleton hG w ℓ ρ (fun e k ↦ χ e k ω) n).time) atTop atTop)
    {s : Ω → ℝ} (hs : AEMeasurable s P) (hs0 : ∀ᵐ ω ∂P, 0 ≤ s ω)
    {F : V → (V → ℝ) → ℝ} (hF : ∀ k, ContinuousOn (F k) {z | ∀ v, c ≤ z v}) :
    AEMeasurable (fun ω ↦ F (position hG w ℓ ρ (fun e k ↦ χ e k ω) (s ω))
      (fun v ↦ localTime hG w ℓ ρ (fun e k ↦ χ e k ω) v (s ω))) P := by
  let S := fun n ω ↦ skeleton hG w ℓ ρ (fun e k ↦ χ e k ω) n
  let L := fun ω v ↦ localTime hG w ℓ ρ (fun e k ↦ χ e k ω) v (s ω)
  let C := fun z : V → ℝ ↦ fun v ↦ max c (z v)
  have hC : Continuous C := continuous_pi fun v ↦ continuous_const.max (continuous_apply v)
  have hL : AEMeasurable L P := AEMeasurable.of_eval fun v ↦
    aemeasurable_localTime hG ρ hw hm hc hχ hnn v hs
  have hf (k) : AEMeasurable (fun ω ↦ F k (L ω)) P := by
    have hf' := (hF k).comp_continuous hC (fun z v ↦ le_max_left _ _)
    refine (hf'.measurable.comp_aemeasurable hL).congr ?_
    filter_upwards [hnn, hs0] with ω hω h₀
    have he : C (L ω) = L ω := funext fun v ↦ max_eq_right
      ((hc v).trans (localTime_mem_Icc hw hc hω v h₀).1)
    exact congrArg (F k) he
  let : MeasurableSpace V := ⊤
  let : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  have hS := aemeasurable_skeleton hG ρ hw hm hc hχ hnn
  let D := fun q : ℕ × V ↦ {ω | (S q.1 ω).time ≤ s ω} ∩
    {ω | s ω < (S (q.1+1) ω).time} ∩ {ω | (S q.1 ω).pos = q.2}
  have hcover : ∀ᵐ ω ∂P, ω ∈ ⋃ q, D q := by
    filter_upwards [hd, hs0] with ω hdω h₀
    obtain ⟨n, hn, hn'⟩ := exists_holding_interval_right rfl hdω h₀
    exact mem_iUnion.mpr ⟨(n, (S n ω).pos), ⟨⟨hn, hn'⟩, rfl⟩⟩
  rw [← Measure.restrict_eq_self_of_ae_mem hcover]
  apply AEMeasurable.iUnion
  rintro ⟨n, k⟩
  have hd' : NullMeasurableSet (D (n, k)) P :=
    ((nullMeasurableSet_le (hS n).1 hs).inter (nullMeasurableSet_lt hs (hS (n+1)).1)).inter
      (((hS n).2.1.eq_const k).setOf)
  refine (hf k).restrict.congr ?_
  filter_upwards [ae_restrict_mem₀ hd', ae_restrict_of_ae hnn] with ω h hω
  have he := position_between_jumps (hG := hG) (ρ := ρ) (n := n) hw hc hω h.1.1 h.1.2
  exact congrArg (fun v ↦ F v (L ω)) (he.trans h.2).symm

private lemma integral_to_random_time {P : Measure Ω} {s : Ω → ℝ}
    (hs : AEMeasurable s P) (hs0 : ∀ᵐ ω ∂P, 0 ≤ s ω) (H : Ω → ℝ → ℝ)
    (hI : AEMeasurable (fun x : Ω × ℝ ↦ H x.1 x.2) (P.prod (volume.restrict (Ioi 0)))) :
    AEMeasurable (fun ω ↦ ∫ u in (0 : ℝ)..s ω, H ω u) P := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  have hf : QuasiMeasurePreserving Prod.fst (P.prod ν) P :=
    Measure.quasiMeasurePreserving_fst
  have hD : NullMeasurableSet {x : Ω × ℝ | x.2 ≤ s x.1} (P.prod ν) :=
    nullMeasurableSet_le measurable_snd.aemeasurable (hs.comp_quasiMeasurePreserving hf)
  refine (hI.indicator₀ hD).aestronglyMeasurable.integral_prod_right'.aemeasurable.congr ?_
  filter_upwards [hs0] with ω hω
  change (∫ u in Ioi (0 : ℝ), (Iic (s ω)).indicator (H ω) u) = ∫ u in (0 : ℝ)..s ω, H ω u
  rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, intervalIntegral.integral_of_le hω]

/-- Integration up to a nonnegative random time. We restrict the product
integrand to times u with 0 < u ≤ s(ω). -/
theorem aemeasurable_integral_position_localTime (hG : ∀ v, (G.neighborSet v).Nonempty)
    (ρ : V) (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Ici c))
    (hc : ∀ v, c ≤ ℓ v) {P : Measure Ω} {χ : G.Dart → ℕ → Ω → ℝ}
    (hχ : ∀ e n, AEMeasurable (χ e n) P) (hnn : ∀ᵐ ω ∂P, ∀ e n, 0 ≤ χ e n ω)
    (hd : ∀ᵐ ω ∂P, Tendsto (fun n ↦
      (skeleton hG w ℓ ρ (fun e k ↦ χ e k ω) n).time) atTop atTop)
    {s : Ω → ℝ} (hs : AEMeasurable s P) (hs0 : ∀ᵐ ω ∂P, 0 ≤ s ω)
    {F : V → (V → ℝ) → ℝ} (hF : ∀ k, ContinuousOn (F k) {z | ∀ v, c ≤ z v}) :
    AEMeasurable (fun ω ↦ ∫ u in (0 : ℝ)..s ω, F (position hG w ℓ ρ (fun e k ↦ χ e k ω) u)
      (fun v ↦ localTime hG w ℓ ρ (fun e k ↦ χ e k ω) v u)) P := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  let H := fun ω u ↦ F (position hG w ℓ ρ (fun e k ↦ χ e k ω) u)
    (fun v ↦ localTime hG w ℓ ρ (fun e k ↦ χ e k ω) v u)
  have hf : QuasiMeasurePreserving Prod.fst (P.prod ν) P :=
    Measure.quasiMeasurePreserving_fst
  have hu : ∀ᵐ x ∂P.prod ν, 0 ≤ x.2 :=
    Measure.quasiMeasurePreserving_snd.ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ h ↦ (le_of_lt h))
  apply integral_to_random_time hs hs0 H
  exact aemeasurable_position_localTime (Ω := Ω × ℝ) (P := P.prod ν) hG ρ hw hm hc
    (χ := fun e k x ↦ χ e k x.1) (fun e k ↦ (hχ e k).comp_quasiMeasurePreserving hf)
    (hf.ae hnn) (hf.ae hd) (s := Prod.snd) measurable_snd.aemeasurable hu (F := F) hF

variable [DecidableEq V] [DecidableRel G.Adj] [Nontrivial V]
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Ici c))
  (hc : ∀ v, c ≤ ℓ v) (hC : ContDiffOn ℝ 1 w (Ici c))
  (ρ : V) (P : Measure Ω) [IsProbabilityMeasure P]
  (χ : G.Dart → ℕ → Ω → ℝ) (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "Y" => (fun ω e k ↦ χ e k ω)
local notation "M" => (fun ω ↦ compensatedPhi g c w ℓ ρ (Y ω))

include hw hm hc hC hind hlaw

/-- Both terms in the compensation formula are measurable at a
nonnegative random time. -/
theorem aemeasurable_compensatedPhi (i j : V) {s : Ω → ℝ} (hs : AEMeasurable s P)
    (hs0 : ∀ᵐ ω ∂P, 0 ≤ s ω) :
    AEMeasurable (fun ω ↦ M ω i j (s ω)) P := by
  have hχ : ∀ e n, AEMeasurable (χ e n) P := fun e n ↦ (hlaw e n).aemeasurable
  have hnn : ∀ᵐ ω ∂P, ∀ e n, 0 ≤ χ e n ω :=
    (ae_clock_regular hconn P χ hind hlaw).mono fun _ h ↦ h.1
  have hd := ae_tendsto_skeleton_time_of_finite hconn hw hm hc ρ P χ hind hlaw
  have hφ := aemeasurable_position_localTime g ρ hw hm hc hχ hnn hd hs hs0
    (F := fun k z ↦ phiAt G (fun v ↦ w (z v)) i j k)
    (fun k ↦ (contDiffOn_phiAt hconn hw hC i j k).continuousOn)
  exact (hφ.sub aemeasurable_const).sub
    (aemeasurable_integral_position_localTime g ρ hw hm hc hχ hnn hd hs hs0
      (continuousOn_phiGenerator hconn hw hC i j))

/-- The time of observation may be any bounded nonnegative random time. -/
theorem memLp_compensatedPhi_at_time (i j : V) {T : ℝ} (hT : 0 ≤ T)
    {s : Ω → ℝ} (hs : AEMeasurable s P) (hsT : ∀ᵐ ω ∂P, s ω ∈ Icc 0 T) (p : ℝ≥0∞) :
    MemLp (fun ω ↦ M ω i j (s ω)) p P := by
  obtain ⟨C, _, hC'⟩ := exists_bound_compensatedPhi hconn hw hc hC g hT
  have hM := aemeasurable_compensatedPhi hconn hw hm hc hC ρ P χ hind hlaw i j hs
    (hsT.mono fun _ h ↦ h.1)
  refine MemLp.of_bound hM.aestronglyMeasurable C ?_
  filter_upwards [ae_clock_regular hconn P χ hind hlaw, hsT] with ω hω h
  rw [Real.norm_eq_abs]
  exact hC' ρ (Y ω) hω.1 i j (s ω) h

/-- In particular M(t) belongs to L² at every nonnegative time t. -/
theorem memLp_compensatedPhi (i j : V) {t : ℝ} (ht : 0 ≤ t) (p : ℝ≥0∞) :
    MemLp (fun ω ↦ M ω i j t) p P :=
  memLp_compensatedPhi_at_time hconn hw hm hc hC ρ P χ hind hlaw i j ht
    (s := fun _ ↦ t) aemeasurable_const (Eventually.of_forall fun _ ↦ ⟨ht, le_rfl⟩) p

end NonlinearVRJP
