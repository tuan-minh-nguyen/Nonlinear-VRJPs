/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.JumpPath
public import NonlinearVRJP.Localisation.Visits
import NonlinearVRJP.Construction.Measurability

/-!
# Jumps at random times

For the conditional moment estimates of Propositions 5.5 and 5.7
(`paper/main.tex`, lines 1254–1266 and 1575–1586), we prove measurability
of the jump at any real random time. We partition the sample space
according to the two holding intervals and the vertices occupied
immediately before and at the observation time.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph

namespace NonlinearVRJP

open Poisson

variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
  {G : SimpleGraph V} [G.LocallyFinite] [DecidableRel G.Adj]
  {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Ici c))
  (hc : ∀ v, c ≤ ℓ v) (hC : ContDiffOn ℝ 1 w (Ici c))
  (ρ : V) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (χ : G.Dart → ℕ → Ω → ℝ) (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "Y" => (fun ω e k ↦ χ e k ω)
local notation "M" => (fun ω ↦ compensatedPhi g c w ℓ ρ (Y ω))

include hw hm hc hC hind hlaw

/-- The non-explosive clock construction has càdlàg compensated processes
simultaneously for all pairs. -/
theorem ae_isCadlag_compensatedPhi :
    ∀ᵐ ω ∂P, ∀ i j, IsCadlag (fun t ↦ M ω i j (max t 0)) := by
  filter_upwards [ae_clock_regular hconn P χ hind hlaw,
    ae_tendsto_skeleton_time_of_finite hconn hw hm hc ρ P χ hind hlaw] with ω hω ht
  exact isCadlag_compensatedPhi hconn hw hc hω.1 hC ht

/-- The random time need not be a stopping time. -/
theorem aemeasurable_jumpAt_compensatedPhi (i j : V) {s : Ω → ℝ}
    (hs : AEMeasurable s P) : AEMeasurable (fun ω ↦ jumpAt (M ω i j) (s ω)) P := by
  let S := fun n ω ↦ skeleton g w ℓ ρ (Y ω) n
  let τ := fun n ω ↦ (S n ω).time
  let Z := fun n ω ↦ (S n ω).pos
  let L := fun ω v ↦ localTime g w ℓ ρ (Y ω) v (s ω)
  let Φ := fun k ω ↦ phiAt G (fun v ↦ w (L ω v)) i j k
  have hχ : ∀ e k, AEMeasurable (χ e k) P := fun e k ↦ (hlaw e k).aemeasurable
  have hnn : ∀ᵐ ω ∂P, ∀ e k, 0 ≤ χ e k ω := (ae_clock_regular hconn P χ hind hlaw).mono
    fun _ h ↦ h.1
  have ht := ae_tendsto_skeleton_time_of_finite hconn hw hm hc ρ P χ hind hlaw
  have hL : AEMeasurable L P := AEMeasurable.of_eval fun v ↦
    aemeasurable_localTime g ρ hw hm hc hχ hnn v hs
  have hΦ (k : V) : AEMeasurable (Φ k) P := by
    let C := fun z : V → ℝ ↦ fun v ↦ max c (z v)
    have hC' : Continuous C := continuous_pi fun v ↦ continuous_const.max (continuous_apply v)
    have hφ := (contDiffOn_phiAt hconn hw hC i j k).continuousOn.comp_continuous
      hC' (fun z v ↦ le_max_left _ _)
    refine (hφ.measurable.comp_aemeasurable hL).congr ?_
    filter_upwards [hnn] with ω hω
    have he : C (L ω) = L ω := by
      ext v
      have h₀ : ℓ v ≤ L ω v := by
        by_cases h : 0 ≤ s ω
        · exact (localTime_mem_Icc hw hc hω v h).1
        have he : L ω v = ℓ v := by
          have hτ := monotone_skeleton_time (hG := g) (ρ := ρ) hw hc hω
          have hu (n : ℕ) : s ω ≤ (S n ω).time :=
            (le_of_not_ge h).trans (hτ (Nat.zero_le n))
          have hmin (n : ℕ) :
              min (skeleton g w ℓ ρ (Y ω) n).time (s ω) = s ω := min_eq_right (hu n)
          simp only [L, localTime, hmin, sub_self, ite_self, tsum_zero, add_zero]
        exact he.ge
      exact max_eq_right ((hc v).trans h₀)
    change phiAt G (fun v ↦ w (C (L ω) v)) i j k = Φ k ω
    rw [he]
  let : MeasurableSpace V := ⊤
  let : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  have hS := aemeasurable_skeleton g ρ hw hm hc hχ hnn
  have hτ (n) : AEMeasurable (τ n) P := (hS n).1
  have hZ (n) (k) : NullMeasurableSet {ω | Z n ω = k} P := ((hS n).2.1.eq_const k).setOf
  let D : Option ((ℕ × V) × (ℕ × V)) → Set Ω
    | none => {ω | s ω ≤ 0}
    | some ((n,k),(m,h)) => {ω | τ n ω < s ω} ∩ {ω | s ω ≤ τ (n+1) ω} ∩
        {ω | Z n ω = k} ∩ {ω | τ m ω ≤ s ω} ∩ {ω | s ω < τ (m+1) ω} ∩ {ω | Z m ω = h}
  have hcover : ∀ᵐ ω ∂P, ω ∈ ⋃ q, D q := by
    filter_upwards [ht] with ω htω
    rcases le_or_gt (s ω) 0 with h | h
    · exact mem_iUnion.mpr ⟨none, h⟩
    obtain ⟨n, hn, hn'⟩ := exists_holding_interval_left rfl htω h
    obtain ⟨m, hm, hm'⟩ := exists_holding_interval_right rfl htω h.le
    exact mem_iUnion.mpr ⟨some ((n,Z n ω),(m,Z m ω)), ⟨⟨⟨⟨⟨hn, hn'⟩, rfl⟩, hm⟩, hm'⟩, rfl⟩⟩
  rw [← Measure.restrict_eq_self_of_ae_mem hcover]
  apply AEMeasurable.iUnion
  rintro (_ | ⟨⟨n,k⟩,⟨m,h⟩⟩)
  · refine (aemeasurable_const (b := (0 : ℝ))).congr ?_
    filter_upwards [ae_restrict_mem₀ (nullMeasurableSet_le hs aemeasurable_const)] with ω hω
    exact (jumpAt_eq_zero_of_nonpos _ hω).symm
  have hd : NullMeasurableSet (D (some ((n,k),(m,h)))) P :=
    (((((nullMeasurableSet_lt (hτ n) hs).inter (nullMeasurableSet_le hs (hτ (n+1)))).inter
      (hZ n k)).inter (nullMeasurableSet_le (hτ m) hs)).inter
        (nullMeasurableSet_lt hs (hτ (m+1)))).inter (hZ m h)
  refine ((hΦ h).sub (hΦ k)).restrict.congr ?_
  filter_upwards [ae_restrict_mem₀ hd, ae_restrict_of_ae hnn, ae_restrict_of_ae ht] with ω hdω hω htω
  obtain ⟨⟨⟨⟨⟨hn, hn'⟩, hk⟩, hm⟩, hm'⟩, hh⟩ := hdω
  have hx := position_between_jumps (hG := g) (ρ := ρ) (n := m) hw hc hω hm hm'
  change Z n ω = k at hk
  change Z m ω = h at hh
  subst k h
  exact ((jumpAt_compensatedPhi_eq hconn hw hc hω hC htω i j (n := n) hn hn').trans
    (congrArg (fun v ↦ Φ v ω - Φ (Z n ω) ω) hx)).symm

end NonlinearVRJP
