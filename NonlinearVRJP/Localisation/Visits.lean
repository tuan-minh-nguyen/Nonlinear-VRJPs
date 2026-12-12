/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.EdgeClocks
public import NonlinearVRJP.Construction.ClockLaw

/-!
# Infinite visits and infinite local times

For the jump chain in Section 2, we prove the crossing assertion in Lemma 5.10(a)
(`paper/main.tex`, lines 1739–1741) directly from the exponential clocks.
On a locally finite graph, the vertices visited infinitely often form the union of the
closed neighbourhoods of the vertices of infinite local time. On finite-range paths
each sufficiently late jump has an endpoint of infinite local time (line 1770).
-/

public section

noncomputable section

open SimpleGraph Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ v, (G.neighborSet v).Nonempty} {w : ℝ → ℝ} {ℓ : V → ℝ}
  {ρ : V} {χ : G.Dart → ℕ → ℝ} {c : ℝ}

section Paths

variable (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c))
  (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e k, 0 ≤ χ e k)
  (hdiv : ∀ e, ¬ BddAbove (Set.range fun n ↦ ∑ k ∈ range n, χ e k))

include hw hm hc hχ in
/-- From a vertex of infinite local time, every outgoing edge is used infinitely often. -/
theorem infinite_crossings_of_totalLocalTime_eq_top (e : G.Dart)
    (hi : totalLocalTime hG w ℓ ρ χ e.fst = ⊤) :
    {n | e.fst = (skeleton hG w ℓ ρ χ n).pos ∧
      e.snd = (skeleton hG w ℓ ρ χ (n+1)).pos}.Infinite :=
  fun hf ↦ totalLocalTime_ne_top_of_bddAbove_jumps hw hm hc hχ e
    ((finite_crossings_iff e).mp hf) hi

include hw hm hc hχ in
theorem infinite_visits_of_totalLocalTime_eq_top {v : V}
    (hv : totalLocalTime hG w ℓ ρ χ v = ⊤) :
    {n | (skeleton hG w ℓ ρ χ n).pos = v}.Infinite := by
  obtain ⟨u, hu⟩ := hG v
  have hi := infinite_crossings_of_totalLocalTime_eq_top hw hm hc hχ
    (⟨(v, u), hu⟩ : G.Dart) hv
  refine hi.mono ?_
  intro n hn
  exact hn.1.symm

include hw hm hc hχ in
theorem infinite_visits_of_adj_totalLocalTime_eq_top {v u : V} (hvu : G.Adj v u)
    (hv : totalLocalTime hG w ℓ ρ χ v = ⊤) :
    {n | (skeleton hG w ℓ ρ χ n).pos = u}.Infinite := by
  have hi := infinite_crossings_of_totalLocalTime_eq_top hw hm hc hχ
    (⟨(v, u), hvu⟩ : G.Dart) hv
  refine Set.infinite_iff_exists_gt.mpr fun N ↦ ?_
  obtain ⟨n, hn, hN⟩ := Set.infinite_iff_exists_gt.mp hi N
  exact ⟨n + 1, hn.2.symm, hN.trans (Nat.lt_succ_self _)⟩

include hw hm hc hχ hdiv in
/-- At each vertex of finite local time there are only finitely many departures
towards other vertices of finite local time. -/
theorem finite_departures_between_finite_localTimes (v : V) :
    {n | (skeleton hG w ℓ ρ χ n).pos = v ∧ totalLocalTime hG w ℓ ρ χ v ≠ ⊤ ∧
      totalLocalTime hG w ℓ ρ χ (skeleton hG w ℓ ρ χ (n+1)).pos ≠ ⊤}.Finite := by
  let s := skeleton hG w ℓ ρ χ
  let L := totalLocalTime hG w ℓ ρ χ
  by_cases hv : L v = ⊤
  · exact Set.finite_empty.subset fun _ h ↦ (h.2.1 hv).elim
  have hf : (⋃ u ∈ {u ∈ G.neighborSet v | L u ≠ ⊤},
      {n | v = (s n).pos ∧ u = (s (n+1)).pos}).Finite := by
    refine ((G.neighborSet v).toFinite.subset (Set.sep_subset _ _)).biUnion fun u hu ↦ ?_
    let e : G.Dart := ⟨(v, u), hu.1⟩
    exact (finite_crossings_iff e).mpr
      (bddAbove_jumps_of_totalLocalTime_ne_top hw hm hc hχ e (hdiv e) hv hu.2)
  apply hf.subset
  rintro n ⟨hn, _, hu⟩
  have ha : G.Adj v (s (n+1)).pos := hn ▸ adj_skeleton_pos_succ hG w ℓ ρ χ n
  exact Set.mem_iUnion₂.mpr ⟨(s (n+1)).pos, ⟨ha, hu⟩, hn.symm, rfl⟩

include hw hm hc hχ hdiv in
/-- We characterise infinite visits without assuming finite range or uniqueness. -/
theorem infinite_visits_iff (v : V) :
    {n | (skeleton hG w ℓ ρ χ n).pos = v}.Infinite ↔
      totalLocalTime hG w ℓ ρ χ v = ⊤ ∨ ∃ u, G.Adj v u ∧ totalLocalTime hG w ℓ ρ χ u = ⊤ := by
  constructor
  · intro hi
    by_contra! h
    apply hi
    refine (finite_departures_between_finite_localTimes (hG := hG) (ρ := ρ)
      hw hm hc hχ hdiv v).subset fun n hn ↦ ⟨hn, h.1, h.2 _ ?_⟩
    change (skeleton hG w ℓ ρ χ n).pos = v at hn
    rw [← hn]
    exact adj_skeleton_pos_succ hG w ℓ ρ χ n
  · rintro (hv | ⟨u, ha, hu⟩)
    · exact infinite_visits_of_totalLocalTime_eq_top hw hm hc hχ hv
    · exact infinite_visits_of_adj_totalLocalTime_eq_top hw hm hc hχ ha.symm hu

include hw hm hc hχ hdiv in
theorem eventually_top_endpoint_of_finite_range
    (hf : (Set.range fun n ↦ (skeleton hG w ℓ ρ χ n).pos).Finite) :
    ∀ᶠ n in atTop, totalLocalTime hG w ℓ ρ χ (skeleton hG w ℓ ρ χ n).pos = ⊤ ∨
      totalLocalTime hG w ℓ ρ χ (skeleton hG w ℓ ρ χ (n+1)).pos = ⊤ := by
  have hfin := hf.biUnion (fun v _ ↦
    finite_departures_between_finite_localTimes (hG := hG) (ρ := ρ) hw hm hc hχ hdiv v)
  obtain ⟨N, hN⟩ := hfin.bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  by_contra! h
  exact hn.not_ge (hN (Set.mem_biUnion (Set.mem_range_self n) ⟨rfl, h⟩))

include hw hm hc hχ hdiv in
theorem exists_totalLocalTime_eq_top_of_finite_range
    (hf : (Set.range fun n ↦ (skeleton hG w ℓ ρ χ n).pos).Finite) :
    ∃ v, totalLocalTime hG w ℓ ρ χ v = ⊤ := by
  obtain ⟨n, hn⟩ := (eventually_top_endpoint_of_finite_range hw hm hc hχ hdiv hf).exists
  exact hn.elim (fun h ↦ ⟨_, h⟩) (fun h ↦ ⟨_, h⟩)

include hw hm hc hχ hdiv in
/-- Non-explosion on every finite-range path satisfying the clock conditions. -/
theorem tendsto_skeleton_time_of_finite_range
    (hf : (Set.range fun n ↦ (skeleton hG w ℓ ρ χ n).pos).Finite) :
    Tendsto (fun n ↦ (skeleton hG w ℓ ρ χ n).time) atTop atTop := by
  classical
  obtain ⟨v, hv⟩ := exists_totalLocalTime_eq_top_of_finite_range hw hm hc hχ hdiv hf
  apply (monotone_skeleton_time hw hc hχ).tendsto_atTop_atTop
  intro B
  by_contra! hB
  refine (totalLocalTime_ne_top_iff v).mpr ⟨ℓ v + B, ?_⟩ hv
  rintro _ ⟨n, rfl⟩
  refine le_trans ?_ (add_le_add le_rfl (hB n).le)
  dsimp only
  rw [skeleton_localTime_eq_sum, skeleton_time_eq_sum]
  apply add_le_add le_rfl
  refine sum_le_sum fun k _ ↦ ?_
  split
  · exact le_rfl
  · exact holding_nonneg hw hc hχ k

end Paths

section Probability

variable [Nontrivial V] (hconn : G.Connected)
  (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c)) (hc : ∀ v, c ≤ ℓ v)
  (ρ : V) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (χ : G.Dart → ℕ → Ω → ℝ) (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)

include hw hm hc hind hlaw

/-- Lemma 5.10(a), simultaneously on all edges, also for infinite graphs. -/
theorem ae_bddAbove_jumps_of_totalLocalTime_ne_top :
    ∀ᵐ ω ∂P, ∀ e : G.Dart,
      let X := fun e k ↦ χ e k ω
      let g := neighborSet_nonempty_of_connected hconn
      totalLocalTime g w ℓ ρ X e.fst ≠ ⊤ → totalLocalTime g w ℓ ρ X e.snd ≠ ⊤ →
        BddAbove (Set.range fun n ↦ (skeleton g w ℓ ρ X n).jumps e) := by
  filter_upwards [ae_clock_regular hconn P χ hind hlaw] with ω hω
  exact fun e hi hj ↦ bddAbove_jumps_of_totalLocalTime_ne_top hw hm hc hω.1 e (hω.2 e) hi hj

theorem ae_infinite_visits_iff :
    ∀ᵐ ω ∂P, ∀ v, let g := neighborSet_nonempty_of_connected hconn
      let X := fun e k ↦ χ e k ω
      {n | (skeleton g w ℓ ρ X n).pos = v}.Infinite ↔
        totalLocalTime g w ℓ ρ X v = ⊤ ∨ ∃ u, G.Adj v u ∧ totalLocalTime g w ℓ ρ X u = ⊤ := by
  filter_upwards [ae_clock_regular hconn P χ hind hlaw] with ω hω
  exact infinite_visits_iff hw hm hc hω.1 hω.2

/-- Proposition 2.2 for finite graphs and positive monotone weights. -/
theorem ae_tendsto_skeleton_time_of_finite [Finite V] :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (skeleton (neighborSet_nonempty_of_connected hconn)
      w ℓ ρ (fun e k ↦ χ e k ω) n).time) atTop atTop := by
  filter_upwards [ae_clock_regular hconn P χ hind hlaw] with ω hω
  exact tendsto_skeleton_time_of_finite_range hw hm hc hω.1 hω.2 (Set.toFinite _)

end Probability

end NonlinearVRJP
