/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Localisation.Visits
import NonlinearVRJP.Construction.LocalTime

/-!
# Non-explosion under the assumptions of Theorem 1.2

We prove the case of Proposition 2.2 needed for Theorem 1.2
(`paper/main.tex`, lines 125–139 and 316–372). We assume a uniform upper
bound on the initial local times and monotonicity of the weight. We do not
need integrability of the reciprocal weight.

For a sufficiently small `a > 0`, we rule out arbitrarily long trails from
any fixed vertex on which every first clock is at most `a`. If the jump times
are bounded, every vertex has finitely many visits and, after sufficiently many
jumps, every edge traversed has first clock at most `a`. Following the last
departure from each vertex would then produce such trails.
-/

public section

noncomputable section

open SimpleGraph Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NonlinearVRJP

variable {V Ω : Type*} {G : SimpleGraph V} [G.LocallyFinite]

section Trails

variable [DecidableEq V]

/-- The directed edges in `s` have first clocks at most `a`, and we can continue
from `v` for `n` steps with the same property and without reusing any edge. -/
private def fastTrail (X : G.Dart → ℝ) (a : ℝ) : ℕ → Finset G.Dart → V → Prop
  | 0, s, _ => ∀ e ∈ s, X e ≤ a
  | n + 1, s, v => ∃ u : G.neighborSet v,
      (⟨(v, u), u.2⟩ : G.Dart) ∉ s ∧ fastTrail X a n (insert ⟨(v, u), u.2⟩ s) u

omit [G.LocallyFinite] in
private lemma fastTrail_of_finite_visits {X : G.Dart → ℝ} {a : ℝ} {x : ℕ → V}
    (hadj : ∀ n, G.Adj (x n) (x (n + 1)))
    (hfin : ∀ v, {n | x n = v}.Finite) {N : ℕ}
    (hsmall : ∀ n ≥ N, X ⟨(x n, x (n + 1)), hadj n⟩ ≤ a)
    (k : ℕ) {s : Finset G.Dart} (hs : ∀ e ∈ s, X e ≤ a)
    {n : ℕ} (hn : N ≤ n) (havoid : ∀ e ∈ s, ∀ i ≥ n, x i ≠ e.fst) :
    fastTrail X a k s (x n) := by
  induction k generalizing s n with
  | zero => exact hs
  | succ k ih =>
    obtain ⟨m, hm, hmax⟩ := Set.Finite.exists_maximalFor id _ (hfin (x n)) ⟨n, rfl⟩
    change x m = x n at hm
    have hnm : n ≤ m := le_of_not_gt fun h ↦ h.not_ge (hmax (show x n = x n from rfl) h.le)
    let e : G.Dart := ⟨(x m, x (m + 1)), hadj m⟩
    have he : e ∉ s := fun h ↦ havoid e h m hnm rfl
    rw [← hm, fastTrail]
    refine ⟨⟨x (m + 1), hadj m⟩, he, ih (s := insert e s) ?_ (n := m + 1)
      (hn.trans (hnm.trans (Nat.le_succ m))) ?_⟩
    · intro d hd
      rcases mem_insert.mp hd with rfl | hd
      · exact hsmall m (hn.trans hnm)
      · exact hs _ hd
    · intro d hd i hi heq
      rcases mem_insert.mp hd with rfl | hd
      · have hi' : x i = x n := heq.trans hm
        exact (Nat.not_succ_le_self m) (hi.trans (hmax hi' (Nat.le_of_succ_le hi)))
      · exact havoid d hd i (hnm.trans (Nat.le_of_succ_le hi)) heq

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma prob_fastTrail_le {X : G.Dart → Ω → ℝ} (hi : iIndepFun X P)
    (hX : ∀ e, HasLaw (X e) (expMeasure 1) P) {d : ℕ} (hd : ∀ v, G.degree v ≤ d)
    {a : ℝ} (ha : 0 < a) (n : ℕ) (s : Finset G.Dart) (v : V) :
    P.real {ω | fastTrail (fun e ↦ X e ω) a n s v} ≤ a ^ s.card * (d * a) ^ n := by
  induction n generalizing s v with
  | zero =>
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
    have hprob (e) : P (X e ⁻¹' Set.Iic a) ≤ ENNReal.ofReal a := by
      have h : P (X e ⁻¹' Set.Iic a) = expMeasure 1 (Set.Iic a) :=
        (hX e).measure_eq (p := fun t ↦ t ≤ a) measurableSet_Iic
      rw [h, ← ofReal_cdf, cdf_expMeasure_eq zero_lt_one, ite_eq_left ha.le, one_mul]
      exact ENNReal.ofReal_le_ofReal (by linarith only [Real.add_one_le_exp (-a)])
    have hset : {ω | fastTrail (fun e ↦ X e ω) a 0 s v} = ⋂ e ∈ s, X e ⁻¹' Set.Iic a := by
      ext; simp [fastTrail]
    rw [hset, Measure.real, hi.measure_inter_preimage_eq_mul s
      (sets := fun _ ↦ Set.Iic a) (fun _ _ ↦ measurableSet_Iic), pow_zero, mul_one]
    have hprod : (∏ e ∈ s, P (X e ⁻¹' Set.Iic a)) ≤ ENNReal.ofReal (a ^ s.card) := by
      rw [ENNReal.ofReal_pow ha.le, ← prod_const]
      exact prod_le_prod (fun e _ ↦ hprob e)
    exact ENNReal.toReal_le_of_le_ofReal (pow_nonneg ha.le _) hprod
  | succ n ih =>
    let U := fun u : G.neighborSet v ↦
      {ω | (⟨(v, u), u.2⟩ : G.Dart) ∉ s ∧
        fastTrail (fun e ↦ X e ω) a n (insert ⟨(v, u), u.2⟩ s) u}
    have hU (u : G.neighborSet v) : P.real (U u) ≤ a ^ (s.card + 1) * (d * a) ^ n := by
      let e : G.Dart := ⟨(v, u), u.2⟩
      by_cases h : e ∈ s
      · have hempty : U u = ∅ := Set.eq_empty_of_forall_notMem fun _ hω ↦ hω.1 h
        rw [hempty, measureReal_empty]
        positivity
      · have hstep := ih (insert e s) u
        rw [card_insert_of_notMem h] at hstep
        refine le_trans ?_ hstep
        exact measureReal_mono fun _ hω ↦ hω.2
    have hsub : {ω | fastTrail (fun e ↦ X e ω) a (n + 1) s v} ⊆ ⋃ u, U u := by
      rintro ω hω
      change fastTrail (fun e ↦ X e ω) a (n + 1) s v at hω
      rw [fastTrail] at hω
      exact Set.mem_iUnion.mpr hω
    refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le U).trans ?_)
    refine (sum_le_sum (fun u _ ↦ hU u)).trans ?_
    rw [sum_const, card_univ, G.card_neighborSet_eq_degree, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd v)) (by positivity)).trans ?_
    rw [pow_succ, pow_succ]
    exact le_of_eq (by ring)

private lemma ae_no_fast_trail (hconn : G.Connected)
    {X : G.Dart → Ω → ℝ} (hi : iIndepFun X P)
    (hX : ∀ e, HasLaw (X e) (expMeasure 1) P) {d : ℕ} (hd : ∀ v, G.degree v ≤ d)
    {a : ℝ} (ha : 0 < a) (hda : d * a < 1) :
    ∀ᵐ ω ∂P, ∀ v, ¬ ∀ n, fastTrail (fun e ↦ X e ω) a n ∅ v := by
  have := countable_of_connected hconn
  refine ae_all_iff.mpr fun v ↦ ?_
  rw [ae_iff, ← measureReal_eq_zero_iff]
  simp only [not_not]
  refine le_antisymm (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg (Nat.cast_nonneg _) ha.le) hda) fun n ↦ ?_) measureReal_nonneg
  have h := prob_fastTrail_le hi hX hd ha n ∅ v
  rw [card_empty, pow_zero, one_mul] at h
  exact le_trans (measureReal_mono fun _ hω ↦ hω n) h

end Trails

section Paths

variable {hG : ∀ v, (G.neighborSet v).Nonempty} {w : ℝ → ℝ} {ℓ : V → ℝ}
  {ρ : V} {χ : G.Dart → ℕ → ℝ} {c : ℝ}
  (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c))
  (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e i, 0 ≤ χ e i)
  (hdiv : ∀ e, ¬ BddAbove (Set.range fun n ↦ ∑ i ∈ range n, χ e i))

include hw hc hχ in
private lemma skeleton_time_increment (v : V) {m n : ℕ} (hmn : m ≤ n) :
    (skeleton hG w ℓ ρ χ n).localTime v - (skeleton hG w ℓ ρ χ m).localTime v ≤
      (skeleton hG w ℓ ρ χ n).time - (skeleton hG w ℓ ρ χ m).time := by
  have h := (localTime_sub_mem_Icc (hG := hG) (ρ := ρ) hw hc hχ v
    (monotone_skeleton_time (hG := hG) (ρ := ρ) hw hc hχ hmn)).2
  rw [localTime_skeleton_time hw hc hχ, localTime_skeleton_time hw hc hχ] at h
  exact h

include hw hm hc hχ in
private lemma first_clock_le (n : ℕ) :
    let s := skeleton hG w ℓ ρ χ
    let e : G.Dart := ⟨((s n).pos, (s (n + 1)).pos), adj_skeleton_pos_succ hG w ℓ ρ χ n⟩
    χ e 0 ≤ w ((s (n + 1)).localTime e.snd) * ((s (n + 1)).localTime e.fst - ℓ e.fst) := by
  classical
  intro s e
  have hj : 0 < (s (n + 1)).jumps e := by
    dsimp only [s]
    rw [skeleton_jumps_succ, ite_eq_left (show e.fst = _ ∧ e.snd = _ from ⟨rfl, rfl⟩)]
    exact Nat.succ_pos _
  have hsum : χ e 0 ≤ ∑ i ∈ range ((s (n + 1)).jumps e), χ e i :=
    single_le_sum (f := fun i ↦ χ e i) (fun i _ ↦ hχ e i) (mem_range.mpr hj)
  exact hsum.trans ((skeleton_consumed_bounds hw hc hχ e (n + 1)).1.trans
    (skeleton_consumed_comparison hw hm hc hχ e (n + 1)).2)

include hw hm hc hχ hdiv in
private lemma finite_visits_of_bounded_time {T : ℝ}
    (ht : ∀ n, (skeleton hG w ℓ ρ χ n).time ≤ T) (v : V) :
    {n | (skeleton hG w ℓ ρ χ n).pos = v}.Finite := by
  have hfin (u : V) : totalLocalTime hG w ℓ ρ χ u ≠ ⊤ := by
    apply (totalLocalTime_ne_top_iff _).mpr
    refine ⟨ℓ u + T, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h := skeleton_time_increment (hG := hG) (ρ := ρ) hw hc hχ u (Nat.zero_le n)
    rw [skeleton_zero_time, skeleton_zero_localTime, sub_zero] at h
    exact sub_le_iff_le_add'.mp (h.trans (ht n))
  by_contra h
  rcases (infinite_visits_iff hw hm hc hχ hdiv v).mp h with hv | ⟨u, _, hu⟩
  · exact hfin v hv
  · exact hfin u hu

include hw hm hc hχ hdiv in
private theorem eventually_first_clock_le (hℓ : BddAbove (Set.range ℓ))
    {T : ℝ} (ht : ∀ n, (skeleton hG w ℓ ρ χ n).time ≤ T) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n in atTop,
      χ ⟨((skeleton hG w ℓ ρ χ n).pos, (skeleton hG w ℓ ρ χ (n + 1)).pos),
        adj_skeleton_pos_succ hG w ℓ ρ χ n⟩ 0 ≤ a := by
  classical
  let S := skeleton hG w ℓ ρ χ
  let x := fun n ↦ (S n).pos
  let τ := fun n ↦ (S n).time
  obtain ⟨M, hM⟩ := hℓ
  have hbound (n : ℕ) (u : V) : (S n).localTime u ≤ M + T := by
    have h := skeleton_time_increment (hG := hG) (ρ := ρ) hw hc hχ u (Nat.zero_le n)
    rw [skeleton_zero_time, skeleton_zero_localTime, sub_zero] at h
    exact (sub_le_iff_le_add'.mp (h.trans (ht n))).trans
      (add_le_add (hM (Set.mem_range_self u)) le_rfl)
  have hpos := hw _ ((hc ρ).trans ((admissible_skeleton (hG := hG) (ρ := ρ) hw hc hχ 0).2 ρ
    |>.trans (hbound 0 ρ)))
  have hb : BddAbove (Set.range τ) := ⟨T, by rintro _ ⟨n, rfl⟩; exact ht n⟩
  obtain ⟨_, ⟨m, rfl⟩, hm'⟩ := exists_lt_of_lt_csSup (Set.range_nonempty τ)
    (sub_lt_self _ (div_pos ha hpos))
  have hfinite : (⋃ i ∈ (range m : Set ℕ), {n | x n = x i}).Finite :=
    (range m).finite_toSet.biUnion fun i _ ↦
      finite_visits_of_bounded_time hw hm hc hχ hdiv ht (x i)
  obtain ⟨N, hN⟩ := hfinite.bddAbove
  filter_upwards [eventually_gt_atTop N, eventually_ge_atTop m] with n hn hmn
  have heq : (S m).localTime (x n) = ℓ (x n) := by
    change (skeleton _ _ _ _ _ m).localTime (x n) = _
    rw [skeleton_localTime_eq_sum, sum_eq_zero, add_zero]
    intro i hi
    exact ite_eq_right fun h ↦ hn.not_ge (hN (Set.mem_biUnion hi (Eq.symm h)))
  have hinc : (S (n + 1)).localTime (x n) - ℓ (x n) ≤ a / w (M + T) := by
    rw [← heq]
    refine (skeleton_time_increment hw hc hχ _ (hmn.trans (Nat.le_succ n))).trans ?_
    have hsup : τ (n + 1) ≤ sSup (Set.range τ) :=
      le_csSup hb (Set.mem_range_self (n + 1))
    change τ (n + 1) - τ m ≤ _
    linarith only [hsup, hm']
  have hadm : Admissible ℓ (S (n + 1)) := admissible_skeleton hw hc hχ (n + 1)
  have hr := hm ((hc (x (n + 1))).trans (hadm.2 _))
    ((hc ρ).trans ((hadm.2 _).trans (hbound (n + 1) _))) (hbound (n + 1) _)
  refine (first_clock_le (hG := hG) (ρ := ρ) hw hm hc hχ n).trans ?_
  exact (mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr (hadm.2 (x n)))).trans
    ((le_div_iff₀' hpos).mp hinc)

end Paths

/-- Non-explosion for a positive, non-decreasing weight on a connected graph
of bounded degree with bounded initial local times (Proposition 2.2 under
the assumptions used in Theorem 1.2). -/
theorem ae_tendsto_skeleton_time_of_bounded_degree [Nontrivial V] (hconn : G.Connected)
    (hdeg : BddAbove (Set.range fun v ↦ G.degree v)) {w : ℝ → ℝ} {ℓ : V → ℝ} {c : ℝ}
    (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c))
    (hc : ∀ v, c ≤ ℓ v) (hℓ : BddAbove (Set.range ℓ))
    (ρ : V) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : G.Dart → ℕ → Ω → ℝ) (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (skeleton (neighborSet_nonempty_of_connected hconn)
      w ℓ ρ (fun e k ↦ χ e k ω) n).time) atTop atTop := by
  classical
  obtain ⟨d, hd⟩ := hdeg
  let a : ℝ := 1 / (d + 1 : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hda : d * a < 1 := by
    rw [show a = 1 / (d + 1 : ℝ) from rfl, ← mul_div_assoc, mul_one, div_lt_one (by positivity)]
    exact lt_add_one _
  have hi : iIndepFun (fun e ↦ χ e 0) P :=
    hind.precomp (g := fun e ↦ (e, 0)) (fun _ _ h ↦ congrArg Prod.fst h)
  have hno := ae_no_fast_trail hconn hi (fun e ↦ hlaw e 0)
    (fun v ↦ hd (Set.mem_range_self v)) ha hda
  filter_upwards [ae_clock_regular hconn P χ hind hlaw, hno] with ω hω hno'
  apply (monotone_skeleton_time hw hc hω.1).tendsto_atTop_atTop
  intro T
  by_contra! hT
  let g := neighborSet_nonempty_of_connected hconn
  let X := fun e i ↦ χ e i ω
  let x := fun n ↦ (skeleton g w ℓ ρ X n).pos
  have ht : ∀ n, (skeleton g w ℓ ρ X n).time ≤ T := fun n ↦ (hT n).le
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_first_clock_le hw hm hc hω.1 hω.2 hℓ ht ha)
  apply hno' (x N)
  intro k
  exact fastTrail_of_finite_visits (x := x) (adj_skeleton_pos_succ g w ℓ ρ X)
    (finite_visits_of_bounded_time hw hm hc hω.1 hω.2 ht) hN k
    (by simp) le_rfl (by simp)

end NonlinearVRJP
