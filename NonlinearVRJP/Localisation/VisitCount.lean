/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Localisation.ClockRows

/-!
# Visits and large initial clocks

For the finite range assertion in `paper/main.tex`, lines 136–139, we count
the possible centres of confinement. If a vertex accumulates a large local
time before a neighbour is visited, its first clock towards the neighbour
must be large. We bound the probability of such a clock on events determined
by clocks based elsewhere.
-/

@[expose] public section

open SimpleGraph Finset MeasureTheory ProbabilityTheory Filter

namespace NonlinearVRJP

variable {V Ω : Type*} {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}

/-- A vertex is bad if one of its first outgoing clocks exceeds `A`. -/
def badVertex (χ : G.Dart → ℕ → Ω → ℝ) (A : ℝ) (y : V) : Set Ω :=
  {ω | ∃ e : G.Dart, e.fst = y ∧ A < χ e 0 ω}

/-- The probability that a vertex is bad on an event determined by clocks
from other vertices, up to an almost sure equality. -/
theorem prob_inter_badVertex_le [Countable V] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {χ : G.Dart → ℕ → Ω → ℝ} (hd : ∀ y, G.degree y ≤ d)
    (A : ℝ) (hA : 0 ≤ A) (y : V)
    (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) {H B : Set Ω}
    (hB : MeasurableSet[MeasurableSpace.comap
      (fun ω (e : {e : G.Dart // e.fst ≠ y}) k ↦ χ e k ω) inferInstance] B)
    (hBH : B =ᵐ[P] H) :
    P.real (H ∩ badVertex χ A y) ≤ d * Real.exp (-A) * P.real H := by
  let E := fun u : G.neighborSet y ↦ H ∩ {ω | A < χ (G.dartOfNeighborSet y u) 0 ω}
  have heq (u : G.neighborSet y) : P.real (E u) = P.real H * Real.exp (-A) := by
    have h := prob_inter_firstClock_gt (G.dartOfNeighborSet y u) A hA hind hlaw hB
    rw [measureReal_congr hBH] at h
    refine (measureReal_congr ?_).trans h
    filter_upwards [hBH] with ω hω
    exact and_congr hω.symm Iff.rfl
  have hsub : H ∩ badVertex χ A y ⊆ ⋃ u, E u := by
    rintro ω ⟨hH, e, he, hbig⟩
    subst y
    exact Set.mem_iUnion.mpr ⟨⟨e.snd, e.adj⟩, hH, hbig⟩
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le E).trans ?_)
  simp only [heq, sum_const, card_univ, G.card_neighborSet_eq_degree, nsmul_eq_mul]
  rw [mul_assoc (d : ℝ), mul_comm (Real.exp (-A))]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd y))
    (mul_nonneg measureReal_nonneg (Real.exp_pos _).le)

/-- A bound on the number of centres at distance at most two from a fixed vertex. -/
theorem card_le_of_dist_le_two (hconn : G.Connected) (hd : ∀ y, G.degree y ≤ d)
    (y : V) (S : Finset V) (h : ∀ v ∈ S, G.dist v y ≤ 2) :
    S.card ≤ (d + 1) ^ 2 := by
  classical
  let D := fun z ↦ insert z (G.neighborFinset z)
  have hD (z : V) : (D z).card ≤ d + 1 := by
    refine (card_insert_le _ _).trans ?_
    rw [G.card_neighborFinset_eq_degree]
    exact Nat.succ_le_succ (hd z)
  have hnear {u v : V} (hu : G.dist v u ≤ 1) : v ∈ D u := by
    by_cases hv : v = u
    · exact mem_insert.mpr (Or.inl hv)
    refine mem_insert.mpr (Or.inr ((G.mem_neighborFinset u v).mpr ?_))
    by_contra hn
    exact (hconn.one_lt_dist_of_ne_of_not_adj hv (fun ha ↦ hn ha.symm)).not_ge hu
  have hsub : S ⊆ (D y).biUnion D := by
    intro v hv
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v y
    have hp' := hp.le.trans (h v hv)
    cases p with
    | nil => exact mem_biUnion.mpr ⟨_, mem_insert_self _ _, mem_insert_self _ _⟩
    | @cons a b c ha q =>
      have hq : q.length ≤ 1 := Nat.le_of_succ_le_succ hp'
      exact mem_biUnion.mpr ⟨b, hnear ((dist_le q).trans hq),
        mem_insert.mpr (Or.inr ((G.mem_neighborFinset _ _).mpr ha.symm))⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (g := fun _ ↦ d + 1) (fun z _ ↦ hD z)).trans ?_
  rw [sum_const, smul_eq_mul, sq]
  exact Nat.mul_le_mul_right _ (hD y)

/-- The same bound applies to the centres whose radius-one balls eventually
contain the path. -/
theorem card_le_of_eventually_dist_le_one (hconn : G.Connected)
    (hd : ∀ y, G.degree y ≤ d) (x : ℕ → V) (S : Finset V)
    (h : ∀ v ∈ S, ∀ᶠ k in atTop, G.dist v (x k) ≤ 1) :
    S.card ≤ (d + 1) ^ 2 := by
  have hev : ∀ᶠ k in atTop, ∀ v ∈ S, G.dist v (x k) ≤ 1 :=
    (eventually_all_finset S).mpr h
  obtain ⟨k, hk⟩ := hev.exists
  exact card_le_of_dist_le_two hconn hd (x k) S fun v hv ↦ (hk v hv).trans (by decide)

/-- A finite ball contains all paths from `ρ` up to and including jump `N`. -/
theorem exists_finset_of_adj_paths (hconn : G.Connected) {ρ : V} (x : Ω → ℕ → V)
    (hx : ∀ ω, x ω 0 = ρ) (hadj : ∀ ω n, G.Adj (x ω n) (x ω (n + 1))) (N : ℕ) :
    ∃ D : Finset V, ∀ ω, ∀ n ≤ N, x ω n ∈ D := by
  refine ⟨(finite_setOf_dist_le hconn ρ N).toFinset, ?_⟩
  intro ω n hn
  rw [Set.Finite.mem_toFinset]
  change G.dist ρ (x ω n) ≤ N
  refine le_trans ?_ hn
  clear hn
  induction n with
  | zero => simp [hx]
  | succ n ih =>
    refine (hconn.dist_triangle (v := x ω n)).trans ?_
    rw [dist_eq_one_iff_adj.mpr (hadj ω n)]
    exact Nat.succ_le_succ ih

end NonlinearVRJP
