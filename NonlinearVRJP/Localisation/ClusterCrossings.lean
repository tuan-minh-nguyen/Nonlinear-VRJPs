/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Localisation.CrossingLimits
public import NonlinearVRJP.Localisation.ClusterLower
import NonlinearVRJP.Construction.LocalTime

/-!
# Arrivals from a cluster of vertices of infinite local time

For Lemma 5.10(c) (`paper/main.tex`, lines 1744–1747 and 1774–1793),
we count arrivals by jump index. A single neighbour in the cluster accounts
for a positive fraction of its local time. We combine this comparison with
the bounds for arrivals from all neighbouring vertices in the cluster.
-/

public section

open SimpleGraph Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NonlinearVRJP

variable {V Ω : Type*} {G : SimpleGraph V} [G.LocallyFinite]

open Classical in
omit [G.LocallyFinite] in
private lemma eventually_cluster_crossings_of_bounds {U : Finset V} {v : V}
    {x : ℕ → V → ℝ} {N : ℕ → ℝ} {a b γ : ℝ} (ha : 0 < a)
    (hx : ∀ n i, 0 ≤ x n i) (hadj : ∃ u ∈ U, G.Adj u v)
    (hlow : ∀ᶠ n in atTop, ∀ i ∈ U, γ * (∑ j ∈ U, x n j) ≤ x n i)
    (hcross : ∀ᶠ n in atTop,
      a * (∑ u ∈ U, if G.Adj u v then x n u else 0) ≤ N n ∧
      N n ≤ b * (∑ i ∈ U, x n i)) :
    ∀ᶠ n in atTop, a * γ * (∑ i ∈ U, x n i) ≤ N n ∧
      N n ≤ max b 1 * (∑ i ∈ U, x n i) := by
  obtain ⟨u, hu, huv⟩ := hadj
  filter_upwards [hlow, hcross] with n hn h
  refine ⟨?_, h.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (sum_nonneg fun i _ ↦ hx n i))⟩
  rw [mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left ((hn u hu).trans ?_) ha.le) h.1
  have he : x n u = if G.Adj u v then x n u else 0 := (ite_eq_left huv).symm
  rw [he]
  exact single_le_sum (f := fun i ↦ if G.Adj i v then x n i else 0)
    (fun i _ ↦ by split <;> [exact hx n i; exact le_rfl]) hu

variable {w : ℝ → ℝ} {ℓ : V → ℝ} {c β C r : ℝ}

open Classical in
/-- Lemma 5.10(c) at jump times. For any connected set of at most `D` vertices
of infinite local time, we compare the number of jumps from that set to an
adjacent vertex of total local time at most `m` with the local time on the set.
The two constants are uniform in the set and in the adjacent vertex. -/
theorem exists_cluster_crossing_bounds [Nontrivial V]
    (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c))
    (hcont : ContinuousOn w (Set.Ici c)) (hc : ∀ z, c ≤ ℓ z) (hpos : ∀ z, 0 < ℓ z)
    (hβ : 1 < β) (hC : 0 < C) (hr : 0 < r)
    (hscale : ∀ t, c ≤ t → ∀ q : ℝ, 0 < q → q ≤ r → c ≤ q * t →
      w (q * t) ≤ C * q ^ β * w t)
    (hconn : G.Connected) (hdeg : BddAbove (Set.range fun i ↦ G.degree i))
    (hℓ : BddAbove (Set.range ℓ)) (ρ : V) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (χ : G.Dart → ℕ → Ω → ℝ)
    (hind : iIndepFun (fun q : G.Dart × ℕ ↦ χ q.1 q.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) (D : ℕ) (hD : 0 < D)
    (m : ℝ) (hm0 : 0 < m) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ᵐ ω ∂P, ∀ (v : V) (U : Finset V),
      let g := neighborSet_nonempty_of_connected hconn
      let X := fun e k ↦ χ e k ω
      let S := skeleton g w ℓ ρ X
      let L := totalLocalTime g w ℓ ρ X
      let N := fun n ↦ ∑ u ∈ U, if h : G.Adj u v then ((S n).jumps ⟨(u,v), h⟩ : ℝ) else 0
      U.card ≤ D → (G.induce (U : Set V)).Preconnected → (∀ i ∈ U, L i = ⊤) →
        L v ≤ ENNReal.ofReal m → (∃ u ∈ U, G.Adj u v) →
        ∀ᶠ n in atTop, c₁ * (∑ i ∈ U, (S n).localTime i) ≤ N n ∧
          N n ≤ c₂ * (∑ i ∈ U, (S n).localTime i) := by
  obtain ⟨γ, hγ, hU⟩ := exists_cluster_localTime_lower_bound hw hm hc hpos hβ hC hr hscale
    hconn hdeg hℓ ρ P χ hind hlaw D hD
  have ha := half_pos (hw c le_rfl)
  refine ⟨w c / 2 * γ, mul_pos ha hγ, max (2 * w m) 1, lt_of_lt_of_le zero_lt_one
    (le_max_right _ _), ?_⟩
  filter_upwards [hU, ae_clock_regular hconn P χ hind hlaw,
    ae_eventually_incoming_bounds hconn hw hm hcont hc hpos ρ P χ hind hlaw] with ω hl hω hi
  intro v U g X S L N hcard hconnU htop hv hadj
  obtain ⟨u, hu, huv⟩ := hadj
  have hb := (hi v U m hm0 hv ⟨u, hu, huv, htop u hu⟩).2.2
  have hx (n : ℕ) (i : V) : 0 ≤ (S n).localTime i :=
    (hpos i).le.trans ((admissible_skeleton (hG := g) (ρ := ρ) hw hc hω.1 n).2 i)
  exact eventually_cluster_crossings_of_bounds (G := G) (U := U) (v := v) (γ := γ)
    (x := fun n ↦ (S n).localTime)
    (N := N) (b := 2 * w m) ha hx ⟨u, hu, huv⟩ (hl U hcard hconnU htop).1
      (hb.mono fun _ h ↦ ⟨h.1, h.2.2⟩)

section RealTimes

variable {hG : ∀ z, (G.neighborSet z).Nonempty} {ρ : V} {X : G.Dart → ℕ → ℝ}

local notation "S" => skeleton hG w ℓ ρ X

private lemma exists_interval_before {τ : ℕ → ℝ} (hm : Monotone τ)
    (ht : Tendsto τ atTop atTop) {N : ℕ} {t : ℝ} (h : τ N < t) :
    ∃ n ≥ N, τ n < t ∧ t ≤ τ (n + 1) := by
  classical
  have hex : ∃ n, t ≤ τ n := (ht.eventually (eventually_ge_atTop t)).exists
  have hle : t ≤ τ (Nat.find hex) := Nat.find_spec hex
  have hN : N < Nat.find hex := lt_of_not_ge fun h' ↦ h.not_ge (hle.trans (hm h'))
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt hN))
  rw [hn] at hle hN
  exact ⟨n, Nat.le_of_lt_succ hN, lt_of_not_ge (Nat.find_min hex (by rw [hn]; exact n.lt_succ_self)),
    hle⟩

open Classical in
private lemma incoming_increment_le (v : V) (U : Finset V) (n : ℕ) :
    (∑ u ∈ U, if h : G.Adj u v then ((S (n + 1)).jumps ⟨(u,v), h⟩ : ℝ) else 0) ≤
    (∑ u ∈ U, if h : G.Adj u v then ((S n).jumps ⟨(u,v), h⟩ : ℝ) else 0) + U.card := by
  have he : (U.card : ℝ) = ∑ _u ∈ U, (1 : ℝ) := by simp
  rw [he, ← sum_add_distrib]
  refine sum_le_sum fun u _ ↦ ?_
  by_cases h : G.Adj u v
  · rw [dite_eq_left h, dite_eq_left h, skeleton_jumps_succ]
    split <;> simp
  · simp [h]

private lemma crossing_bounds_between_jumps (hw : ∀ t, c ≤ t → 0 < w t)
    (hc : ∀ z, c ≤ ℓ z) (hpos : ∀ z, 0 < ℓ z) (hX : ∀ e k, 0 ≤ X e k)
    (ht : Tendsto (fun n ↦ (S n).time) atTop atTop)
    {U : Finset V} {u : V} (hu : u ∈ U) (hu' : totalLocalTime hG w ℓ ρ X u = ⊤)
    {N : ℕ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hstep : ∀ n, N (n + 1) ≤ N n + U.card)
    (h : ∀ᶠ n in atTop, a * (∑ i ∈ U, (S n).localTime i) ≤ N n ∧
      N n ≤ b * (∑ i ∈ U, (S n).localTime i)) :
    ∀ᶠ t in atTop, ∃ n, (S n).time < t ∧ t ≤ (S (n + 1)).time ∧
      a / 2 * (∑ i ∈ U, localTime hG w ℓ ρ X i t) ≤ N n ∧
      N n ≤ b * (∑ i ∈ U, localTime hG w ℓ ρ X i t) := by
  have htop : Tendsto (fun n ↦ (S n).localTime u) atTop atTop :=
    tendsto_atTop_atTop_of_monotone' (monotone_skeleton_localTime hw hc hX u)
      (fun h' ↦ (totalLocalTime_ne_top_iff _).mpr h' hu')
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    (h.and (htop.eventually (eventually_ge_atTop ((U.card : ℝ) / a))))
  filter_upwards [eventually_gt_atTop (S m).time] with t ht'
  obtain ⟨n, hn, hl, hr⟩ := exists_interval_before (monotone_skeleton_time hw hc hX) ht ht'
  refine ⟨n, hl, hr, ?_, ?_⟩
  · have hge (i : V) : 0 ≤ (S n).localTime i :=
      (hpos _).le.trans ((admissible_skeleton hw hc hX n).2 i)
    have hN : (U.card : ℝ) ≤ N n :=
      ((div_le_iff₀' ha).mp ((hm n hn).2.trans
        (single_le_sum (f := (S n).localTime) (fun i _ ↦ hge i) hu))).trans (hm n hn).1.1
    have hsum : (∑ i ∈ U, localTime hG w ℓ ρ X i t) ≤ ∑ i ∈ U, (S (n+1)).localTime i := by
      refine sum_le_sum fun i _ ↦ ?_
      rw [← localTime_skeleton_time hw hc hX]
      exact sub_nonneg.mp (localTime_sub_mem_Icc hw hc hX i hr).1
    have hle := (mul_le_mul_of_nonneg_left hsum ha.le).trans
      (hm (n + 1) (hn.trans (Nat.le_succ _))).1.1
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith only [hle, hN, hstep n]
  · refine (hm n hn).1.2.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_) hb.le)
    rw [← localTime_skeleton_time hw hc hX]
    exact sub_nonneg.mp (localTime_sub_mem_Icc hw hc hX i hl.le).1

end RealTimes

open Classical in
/-- Lemma 5.10(c) for all sufficiently large real times. We choose `n` with
`τ n < t ≤ τ (n + 1)`, so that `N n` counts arrivals strictly before `t`. -/
theorem exists_cluster_crossing_bounds_real [Nontrivial V]
    (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c))
    (hcont : ContinuousOn w (Set.Ici c)) (hc : ∀ z, c ≤ ℓ z) (hpos : ∀ z, 0 < ℓ z)
    (hβ : 1 < β) (hC : 0 < C) (hr : 0 < r)
    (hscale : ∀ t, c ≤ t → ∀ q : ℝ, 0 < q → q ≤ r → c ≤ q * t →
      w (q * t) ≤ C * q ^ β * w t)
    (hconn : G.Connected) (hdeg : BddAbove (Set.range fun i ↦ G.degree i))
    (hℓ : BddAbove (Set.range ℓ)) (ρ : V) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (χ : G.Dart → ℕ → Ω → ℝ)
    (hind : iIndepFun (fun q : G.Dart × ℕ ↦ χ q.1 q.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) (D : ℕ) (hD : 0 < D)
    (m : ℝ) (hm0 : 0 < m) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ᵐ ω ∂P, ∀ (v : V) (U : Finset V),
      let g := neighborSet_nonempty_of_connected hconn
      let X := fun e k ↦ χ e k ω
      let S := skeleton g w ℓ ρ X
      let L := totalLocalTime g w ℓ ρ X
      let N := fun n ↦ ∑ u ∈ U, if h : G.Adj u v then ((S n).jumps ⟨(u,v), h⟩ : ℝ) else 0
      U.card ≤ D → (G.induce (U : Set V)).Preconnected → (∀ i ∈ U, L i = ⊤) →
        L v ≤ ENNReal.ofReal m → (∃ u ∈ U, G.Adj u v) →
        ∀ᶠ t in atTop, ∃ n, (S n).time < t ∧ t ≤ (S (n + 1)).time ∧
          c₁ * (∑ i ∈ U, localTime g w ℓ ρ X i t) ≤ N n ∧
          N n ≤ c₂ * (∑ i ∈ U, localTime g w ℓ ρ X i t) := by
  obtain ⟨a, ha, b, hb, h⟩ := exists_cluster_crossing_bounds hw hm hcont hc hpos hβ hC hr hscale
    hconn hdeg hℓ ρ P χ hind hlaw D hD m hm0
  refine ⟨a / 2, half_pos ha, b, hb, ?_⟩
  filter_upwards [h, ae_clock_regular hconn P χ hind hlaw,
    ae_tendsto_skeleton_time_of_bounded_degree hconn hdeg hw hm hc hℓ ρ P χ hind hlaw]
    with ω hω hreg ht
  intro v U g X S L N hcard hconnU htop hv hadj
  obtain ⟨u, hu, huv⟩ := hadj
  exact crossing_bounds_between_jumps (N := N) hw hc hpos hreg.1 ht hu (htop u hu) ha hb
    (incoming_increment_le v U) (hω v U hcard hconnU htop hv ⟨u, hu, huv⟩)

end NonlinearVRJP
