/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.EdgeClocks
public import NonlinearVRJP.Construction.FiniteBall
import Mathlib.Tactic.Linarith

/-!
# First visits to the successive boundaries

For Proposition 2.2 (`paper/main.tex`, lines 316–372), we consider a path on
which all jump times are at most T. For every vertex y we bound the weight
at y on the interval [ℓ y, ℓ y + T]. We then bound the number of jumps across
each edge and prove that the path must reach every distance from ρ.
-/

@[expose] public section

open SimpleGraph Finset Filter

namespace NonlinearVRJP

variable {V : Type*}

/-- The jump from n to n+1 reaches a strictly greater distance from ρ than
all the previous positions. -/
def recordJump (G : SimpleGraph V) (ρ : V) (X : ℕ → V) (n : ℕ) : Prop :=
  ∀ m ≤ n, G.dist ρ (X m) < G.dist ρ (X (n+1))

variable {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ v, (G.neighborSet v).Nonempty} {ℓ : V → ℝ} {w : ℝ → ℝ} {c : ℝ}
  {ρ : V} {χ : G.Dart → ℕ → ℝ}

private theorem finite_visits_of_locally_bounded {T : ℝ}
    (hℓ : ∀ v, 0 < ℓ v) (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v)
    (hlocal : ∀ a b : ℝ, 0 < a → BddAbove (w '' Set.Icc a b))
    (hχ : ∀ e k, 0 ≤ χ e k)
    (hχdiv : ∀ e, ¬ BddAbove (Set.range fun n ↦ ∑ k ∈ range n, χ e k))
    (hT : ∀ n, (skeleton hG w ℓ ρ χ n).time ≤ T) (v : V) :
    {n | (skeleton hG w ℓ ρ χ n).pos = v}.Finite := by
  classical
  let S := skeleton hG w ℓ ρ χ
  have hL (y : V) (n : ℕ) : (S n).localTime y ∈ Set.Icc (ℓ y) (ℓ y + T) := by
    refine ⟨(admissible_skeleton hw hc hχ n).2 y, ?_⟩
    refine le_trans ?_ (add_le_add le_rfl (hT n))
    unfold S
    rw [skeleton_localTime_eq_sum, skeleton_time_eq_sum]
    refine add_le_add le_rfl (sum_le_sum fun k _ ↦ ?_)
    split
    · exact le_rfl
    · exact holding_nonneg hw hc hχ k
  have hj (e : G.Dart) : BddAbove (Set.range fun n ↦ (S n).jumps e) := by
    obtain ⟨B, hB⟩ := hlocal _ (ℓ e.snd + T) (hℓ e.snd)
    have hrate (n) : w ((S n).localTime e.snd) ≤ B :=
      hB (Set.mem_image_of_mem w (hL e.snd n))
    have hB0 : 0 ≤ B := (hw _ ((hc _).trans (hL e.snd 0).1)).le.trans (hrate 0)
    have hu (n : ℕ) : (S n).consumed χ e ≤ B * ((S n).localTime e.fst - ℓ e.fst) := by
      induction n with
      | zero => simp [S, SkeletonState.consumed, SkeletonState.init]
      | succ n ih =>
        have hinc : (S n).localTime e.fst ≤ (S (n+1)).localTime e.fst :=
          monotone_skeleton_localTime hw hc hχ _ (Nat.le_succ n)
        have he : (S (n+1)).consumed χ e = (S n).consumed χ e +
            w ((S n).localTime e.snd) * ((S (n+1)).localTime e.fst - (S n).localTime e.fst) := by
          simp only [S, skeleton_succ]
          exact SkeletonState.consumed_step hG χ hw hc (admissible_skeleton hw hc hχ n) e
        rw [he]
        refine (add_le_add ih (mul_le_mul_of_nonneg_right (hrate n)
          (sub_nonneg.mpr hinc))).trans_eq ?_
        rw [← mul_add, sub_add_sub_cancel']
    by_contra hh
    refine hχdiv e ⟨B * T, ?_⟩
    rintro _ ⟨k, rfl⟩
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := not_bddAbove_iff.mp hh k
    refine (sum_le_sum_of_subset_of_nonneg (range_mono hn.le)
      (fun i _ _ ↦ hχ e i)).trans ?_
    refine ((skeleton_consumed_bounds hw hc hχ e n).1.trans (hu n)).trans ?_
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (hL e.fst n).2) hB0
  have hf : (⋃ u ∈ G.neighborSet v, {n | v = (S n).pos ∧ u = (S (n+1)).pos}).Finite := by
    refine (G.neighborSet v).toFinite.biUnion fun u hu ↦ ?_
    let e : G.Dart := ⟨(v, u), hu⟩
    exact (finite_crossings_iff e).mpr (hj e)
  refine hf.subset fun n hn ↦ ?_
  have ha : G.Adj v (S (n+1)).pos := hn ▸ adj_skeleton_pos_succ hG w ℓ ρ χ n
  exact Set.mem_iUnion₂.mpr ⟨(S (n+1)).pos, ha, hn.symm, rfl⟩

/-- On a finite-range path, local boundedness suffices for non-explosion
(`paper/main.tex`, lines 363–372). -/
theorem tendsto_skeleton_time_of_finite_range_of_locally_bounded
    (hℓ : ∀ v, 0 < ℓ v) (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v)
    (hlocal : ∀ a b : ℝ, 0 < a → BddAbove (w '' Set.Icc a b))
    (hχ : ∀ e k, 0 ≤ χ e k)
    (hχdiv : ∀ e, ¬ BddAbove (Set.range fun n ↦ ∑ k ∈ range n, χ e k))
    (hf : (Set.range fun n ↦ (skeleton hG w ℓ ρ χ n).pos).Finite) :
    Tendsto (fun n ↦ (skeleton hG w ℓ ρ χ n).time) atTop atTop := by
  apply (monotone_skeleton_time hw hc hχ).tendsto_atTop_atTop
  intro T
  by_contra! h
  have hfin := hf.biUnion fun v _ ↦ finite_visits_of_locally_bounded (hG := hG) (ρ := ρ)
    hℓ hw hc hlocal hχ hχdiv (T := T) (fun n ↦ (h n).le) v
  exact Set.infinite_univ (α := ℕ) (hfin.subset fun n _ ↦
    Set.mem_biUnion (Set.mem_range_self n) rfl)

/-- The first jump beyond the ball of radius k ends at distance k+1. -/
theorem exists_recordJump_of_infinite_range (hconn : G.Connected)
    {X : ℕ → V} (hx : X 0 = ρ) (hadj : ∀ n, G.Adj (X n) (X (n+1)))
    (hf : (Set.range X).Infinite) (k : ℕ) :
    ∃ n, recordJump G ρ X n ∧ G.dist ρ (X (n+1)) = k + 1 := by
  classical
  have h : ∃ m, k < G.dist ρ (X m) := by
    by_contra! h
    apply hf
    refine (finite_setOf_dist_le hconn ρ k).subset ?_
    rintro _ ⟨m, rfl⟩
    exact h m
  have hn : k < G.dist ρ (X (Nat.find h)) := Nat.find_spec h
  have hprev (j : ℕ) (hj : j < Nat.find h) : G.dist ρ (X j) ≤ k :=
    le_of_not_gt (Nat.find_min h hj)
  cases he : Nat.find h with
  | zero => simp [he, hx] at hn
  | succ n =>
    rw [he] at hn
    have hp (j) (hj : j ≤ n) := hprev j (he.symm ▸ Nat.lt_succ_of_le hj)
    refine ⟨n, fun j hj ↦ (hp j hj).trans_lt hn, le_antisymm ?_ hn⟩
    refine (hconn.dist_triangle (v := X n)).trans ?_
    rw [dist_eq_one_iff_adj.mpr (hadj n)]
    exact Nat.succ_le_succ (hp n le_rfl)

open Classical in
/-- For Proposition 2.2 (`paper/main.tex`, lines 316–372), if every jump occurs
before or at time T, then the series of reciprocal bounds at the first visits
to successive boundaries diverges. -/
theorem not_summable_recordJump_of_bounded_time (hconn : G.Connected)
    (hG : ∀ v, (G.neighborSet v).Nonempty)
    (hℓ : ∀ v, 0 < ℓ v) (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v)
    (hlocal : ∀ a b : ℝ, 0 < a → BddAbove (w '' Set.Icc a b))
    (hχ : ∀ e k, 0 ≤ χ e k)
    (hχdiv : ∀ e, ¬ BddAbove (Set.range fun n ↦ ∑ k ∈ range n, χ e k))
    (ρ : V) {b : ℕ → ℝ} (hdiv : ¬ Summable (fun k ↦ (b k)⁻¹))
    {T : ℝ} (hT : ∀ n, (skeleton hG w ℓ ρ χ n).time ≤ T) :
    let S := skeleton hG w ℓ ρ χ
    ¬ Summable (fun n ↦ if recordJump G ρ (fun m ↦ (S m).pos) n ∧ (S (n+1)).time ≤ T
      then (b (G.dist ρ (S (n+1)).pos - 1))⁻¹ else 0) := by
  intro S hsum
  let X := fun m ↦ (S m).pos
  have hf : (Set.range X).Infinite := by
    intro hfin
    have hlim := tendsto_skeleton_time_of_finite_range_of_locally_bounded
      (hG := hG) (ρ := ρ) hℓ hw hc hlocal hχ hχdiv hfin
    obtain ⟨n, hn⟩ := (hlim.eventually (eventually_gt_atTop T)).exists
    exact hn.not_ge (hT n)
  choose j hj he using exists_recordJump_of_infinite_range hconn (ρ := ρ) (X := X)
    rfl (adj_skeleton_pos_succ hG w ℓ ρ χ) hf
  have hi : Function.Injective j := by
    intro k m hkm
    exact Nat.succ.inj ((he k).symm.trans
      ((congrArg (fun n ↦ G.dist ρ (X (n+1))) hkm).trans (he m)))
  apply hdiv
  refine (hsum.comp_injective hi).congr fun k ↦ ?_
  change (if recordJump G ρ X (j k) ∧ (S (j k+1)).time ≤ T
    then (b (G.dist ρ (X (j k+1)) - 1))⁻¹ else 0) = (b k)⁻¹
  rw [ite_eq_left ⟨hj k, hT _⟩, he k, Nat.add_sub_cancel]

end NonlinearVRJP
