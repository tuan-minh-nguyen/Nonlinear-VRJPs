/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Localisation.RecordEdge
public import NonlinearVRJP.Localisation.RecordBoundary
import NonlinearVRJP.Localisation.RecordSum
import NonlinearVRJP.Localisation.VisitCount
import NonlinearVRJP.Construction.ClockLaw

/-!
# Non-explosion by summation over the boundaries of balls

For Proposition 2.2 (`paper/main.tex`, lines 313–323) we sum the reciprocal
boundary weights at the first visits before time T. By compensation their
expected sum is at most dT. On any path with infinitely many jumps by time T,
the same sum diverges almost surely.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearVRJP

section

variable {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Nontrivial V] [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {G : SimpleGraph V} [G.LocallyFinite] {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t)
  (hm : Measurable (fun t ↦ w (max c t))) (hc : ∀ v, c ≤ ℓ v)
  (ρ : V) (χ : G.Dart → ℕ → Ω → ℝ)
  (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "S" => (fun ω ↦ skeleton g w ℓ ρ (fun e k ↦ χ e k ω))
local notation "X" => (fun ω n ↦ SkeletonState.pos (S ω n))

include hw hm hc hind hlaw

open Classical in
theorem ae_summable_recordJump {d : ℕ} (hd : ∀ v, G.degree v ≤ d)
    {b : ℕ → ℝ} (hb : ∀ k, 0 < b k)
    (hbound : ∀ k v, G.dist ρ v = k + 1 → w (ℓ v) ≤ b k)
    {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ ω ∂P, Summable (fun n ↦ if recordJump G ρ (X ω) n ∧ (S ω (n+1)).time ≤ T then
      (b (G.dist ρ (X ω (n+1)) - 1))⁻¹ else 0) := by
  let F := fun n ω ↦ if recordJump G ρ (X ω) n ∧ (S ω (n+1)).time ≤ T then
    (b (G.dist ρ (X ω (n+1)) - 1))⁻¹ else 0
  let τ := fun n ω ↦ (S ω n).time
  have hn := (ae_clock_regular hconn P χ hind hlaw).mono fun _ h ↦ h.1
  have hS := aemeasurable_skeleton_of_measurable g ρ hw hm hc
    (fun e k ↦ (hlaw e k).aemeasurable) hn
  have hX (m) : AEMeasurable (fun ω ↦ X ω m) P := (hS m).2.1
  have hdist (m) := (measurable_of_countable (G.dist ρ)).comp_aemeasurable (hX m)
  have hF (n) : AEMeasurable (F n) P := by
    have hR : NullMeasurableSet {ω | recordJump G ρ (X ω) n} P := by
      simp only [recordJump, Set.ofPred_forall]
      exact NullMeasurableSet.iInter fun m ↦ NullMeasurableSet.iInter fun _ ↦
        nullMeasurableSet_lt (hdist m) (hdist (n+1))
    have hA := hR.inter (nullMeasurableSet_le (hS (n+1)).1 (aemeasurable_const (b := T)))
    have hB := (measurable_of_countable (fun v ↦ (b (G.dist ρ v - 1))⁻¹)).comp_aemeasurable
      (hX (n+1))
    refine (hB.indicator₀ hA).congr (Eventually.of_forall fun ω ↦ ?_)
    simp only [indicator, mem_inter_iff, mem_ofPred_eq, Function.comp_apply, F]
  have hU (m) : AEMeasurable (fun ω ↦ min (τ m ω) T) P := (hS m).1.min aemeasurable_const
  have hadj (ω n) := adj_skeleton_pos_succ g w ℓ ρ (fun e k ↦ χ e k ω) n
  refine ae_summable_of_lintegral_le_time (τ := τ) (d := d) hT
    (Eventually.of_forall fun _ ↦ rfl)
    (hn.mono fun _ h ↦ monotone_skeleton_time (hG := g) (ρ := ρ) hw hc h)
    (fun n ↦ (hS n).1) hF (Eventually.of_forall fun ω n ↦ ?_) ?_
  · exact ite_nonneg (inv_nonneg.mpr (hb _).le) le_rfl
  intro n
  obtain ⟨D, hD⟩ := exists_finset_of_adj_paths (ρ := ρ) hconn X (fun _ ↦ rfl) hadj n
  exact lintegral_le_degree_of_edge_le («X» := fun ω ↦ X ω n) (Y := fun ω ↦ X ω (n+1))
    hd (fun ω ↦ hadj ω n) ⟨D, fun ω ↦ hD ω n le_rfl⟩
    (fun v ↦ ((hX n).eq_const v).setOf) (fun v ↦ ((hX (n+1)).eq_const v).setOf)
    (hF n).ennreal_ofReal ((hU (n+1)).sub (hU n)).ennreal_ofReal
    (lintegral_record_edge hconn hw hm hc ρ χ hind hlaw hb hbound T n)

end

/-- Proposition 2.2. No positive uniform lower bound or finite uniform upper
bound on the initial local times is required. -/
theorem ae_tendsto_skeleton_time_of_boundary_sum {V Ω : Type*} [Infinite V]
    {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected)
    (hdeg : BddAbove (Set.range fun v ↦ G.degree v))
    {w : ℝ → ℝ} {ℓ : V → ℝ} {c : ℝ} (hℓ : ∀ v, 0 < ℓ v)
    (hw : ∀ t, c ≤ t → 0 < w t) (hm : Measurable (fun t ↦ w (max c t)))
    (hc : ∀ v, c ≤ ℓ v) (hlocal : ∀ a b : ℝ, 0 < a → BddAbove (w '' Icc a b))
    (ρ : V) (hdiv : ¬ Summable (fun k ↦ (boundaryWeight G ρ ℓ w k)⁻¹))
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : G.Dart → ℕ → Ω → ℝ) (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (skeleton (neighborSet_nonempty_of_connected hconn)
      w ℓ ρ (fun e k ↦ χ e k ω) n).time) atTop atTop := by
  classical
  have : Countable V := countable_of_connected hconn
  let : MeasurableSpace V := ⊤
  have : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  obtain ⟨d, hd⟩ := hdeg
  have hb := boundaryWeight_spec hconn ρ ℓ w (fun v ↦ hw _ (hc v))
  have hsum (k : ℕ) := ae_summable_recordJump hconn hw hm hc ρ χ hind hlaw
    (d := d) (fun v ↦ hd (mem_range_self v)) (fun i ↦ (hb i).1) (fun i ↦ (hb i).2.1)
    (Nat.cast_nonneg (α := ℝ) k)
  filter_upwards [ae_clock_regular hconn P χ hind hlaw, ae_all_iff.mpr hsum] with ω hω hs
  let g := neighborSet_nonempty_of_connected hconn
  let S := skeleton g w ℓ ρ (fun e k ↦ χ e k ω)
  apply tendsto_atTop.2
  intro a
  obtain ⟨k, hk⟩ := exists_nat_gt a
  have hex : ∃ n, (k : ℝ) < (S n).time := by
    by_contra! h
    exact not_summable_recordJump_of_bounded_time hconn g hℓ hw hc hlocal hω.1 hω.2 ρ hdiv h
      (hs k)
  obtain ⟨n, hn⟩ := hex
  exact (eventually_ge_atTop n).mono fun _ h ↦
    (hk.trans hn).le.trans (monotone_skeleton_time (hG := g) (ρ := ρ) hw hc hω.1 h)


private theorem skeleton_eq_of_positive {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : ∀ v, (G.neighborSet v).Nonempty) {w w' : ℝ → ℝ} {ℓ : V → ℝ}
    (ρ : V) {χ : G.Dart → ℕ → ℝ} (hℓ : ∀ v, 0 < ℓ v)
    (hw : ∀ t, 0 ≤ t → 0 < w' t) (he : ∀ t, 0 < t → w t = w' t)
    (hχ : ∀ e k, 0 ≤ χ e k) (n : ℕ) :
    skeleton hG w ℓ ρ χ n = skeleton hG w' ℓ ρ χ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [skeleton_succ, skeleton_succ, ih]
    let s := skeleton hG w' ℓ ρ χ n
    have hL (v : V) : w (s.localTime v) = w' (s.localTime v) :=
      he _ ((hℓ v).trans_le ((admissible_skeleton hw (fun u ↦ (hℓ u).le) hχ n).2 v))
    have hR : s.ratio w = s.ratio w' := by
      funext j
      exact congrArg (s.residual ⟨(s.pos,j),j.2⟩ / ·) (hL j)
    have hN : s.next hG w = s.next hG w' := by
      unfold SkeletonState.next
      congr 1
      rw [hR]
    change s.step hG w χ = s.step hG w' χ
    unfold SkeletonState.step SkeletonState.holdingTime
    rw [hR, hN]
    simp only [hL]

/-- The boundary criterion for a Borel weight defined only on the open
positive half-line. We allow any value of its extension at zero. -/
theorem ae_tendsto_skeleton_time_of_boundary_sum_Ioi {V Ω : Type*} [Infinite V]
    {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected)
    (hdeg : BddAbove (Set.range fun v ↦ G.degree v))
    {w : ℝ → ℝ} {ℓ : V → ℝ} (hℓ : ∀ v, 0 < ℓ v)
    (hw : ∀ t, 0 < t → 0 < w t) (hm : Measurable (fun t : Ioi (0 : ℝ) ↦ w t))
    (hlocal : ∀ a b : ℝ, 0 < a → BddAbove (w '' Icc a b))
    (ρ : V) (hdiv : ¬ Summable (fun k ↦ (boundaryWeight G ρ ℓ w k)⁻¹))
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : G.Dart → ℕ → Ω → ℝ) (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (skeleton (neighborSet_nonempty_of_connected hconn)
      w ℓ ρ (fun e k ↦ χ e k ω) n).time) atTop atTop := by
  let f := fun t : ℝ ↦ if 0 < t then w t else 1
  have he (t) (ht : 0 < t) : w t = f t := (ite_eq_left ht).symm
  have hf : Measurable f := by
    refine measurable_of_restrict_of_restrict_compl (measurableSet_Ioi (a := (0 : ℝ))) ?_ ?_
    · convert hm using 1
      exact funext fun t ↦ (he t t.2).symm
    · have h : (Ioi (0 : ℝ))ᶜ.domRestrict f = fun _ ↦ 1 :=
        funext fun t ↦ ite_eq_right (show ¬ 0 < t.val from t.2)
      rw [h]
      exact measurable_const
  have hp (t) (_ : 0 ≤ t) : 0 < f t := by
    unfold f
    split
    · exact hw t ‹_›
    exact zero_lt_one
  have hb (a b : ℝ) (ha : 0 < a) : BddAbove (f '' Icc a b) := by
    rw [show f '' Icc a b = w '' Icc a b from
      Set.EqOn.image_eq fun t ht ↦ (he t (ha.trans_le ht.1)).symm]
    exact hlocal a b ha
  have hbw : boundaryWeight G ρ ℓ w = boundaryWeight G ρ ℓ f := by
    unfold boundaryWeight
    rw [show (fun v ↦ w (ℓ v)) = fun v ↦ f (ℓ v) from funext fun v ↦ he _ (hℓ v)]
  rw [hbw] at hdiv
  filter_upwards [ae_clock_regular hconn P χ hind hlaw,
    ae_tendsto_skeleton_time_of_boundary_sum hconn hdeg hℓ hp
      (hf.comp (measurable_const.max measurable_id)) (fun v ↦ (hℓ v).le) hb ρ hdiv P χ hind hlaw]
    with ω hω ht
  exact ht.congr' (Eventually.of_forall fun n ↦
    congrArg SkeletonState.time (skeleton_eq_of_positive _ ρ hℓ hp he hω.1 n).symm)

end NonlinearVRJP
