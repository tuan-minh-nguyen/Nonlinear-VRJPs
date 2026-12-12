/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Localisation.TrapEvent
public import NonlinearVRJP.Localisation.NonExplosion

/-!
# Confinement to the starting vertex and its neighbours

For Proposition 3.2 (`paper/main.tex`, lines 393–468), we count excursions along
each edge separately. After the next jump from the centre to a given neighbour,
we bound the local time at the centre from below by the sum of the clocks used
on that edge, divided by the largest possible rate. We then bound the holding
time at the neighbour by the corresponding term in the weighted return sum.
-/

public section

noncomputable section

open SimpleGraph Finset

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ z, (G.neighborSet z).Nonempty} {w : ℝ → ℝ} {ℓ : V → ℝ}
  {ρ v : V} {χ : G.Dart → ℕ → ℝ} {c W R : ℝ} {K a : ℕ} {b : G.Dart → ℕ → ℝ}
  (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c))
  (hc : ∀ z, c ≤ ℓ z) (hχ : ∀ e i, 0 ≤ χ e i)

local notation "S" => skeleton hG w ℓ ρ χ

/-- Lower bound on the local time of the centre after `j` crossings from the
centre to the current neighbour. Here `W` bounds the local time of that neighbour. -/
@[expose] def centreBound (w : ℝ → ℝ) (c W : ℝ) (K : ℕ) : ℕ → ℝ
  | 0 => c
  | m + 1 => c + ((m : ℝ) / 2 + K) / w W

lemma centreBound_ge (hwW : 0 < w W) (j : ℕ) :
    c ≤ centreBound w c W K j := by
  cases j with
  | zero => exact le_rfl
  | succ m => exact le_add_of_nonneg_right (by positivity : 0 ≤ ((m : ℝ) / 2 + K) / w W)

include hw hm hc hχ in
private lemma holding_at_neighbour (n : ℕ) (e : G.Dart) (hu : e.snd = (S n).pos)
    (hout : χ e ∈ trapOut K) (hL : (S n).localTime e.snd ≤ W) :
    holding hG w ℓ ρ χ n ≤ χ e.symm ((S n).jumps e.symm) /
      w (centreBound w c W K ((S n).jumps e)) := by
  have hs := (admissible_skeleton (hG := hG) (ρ := ρ) hw hc hχ n).2
  have hcW := ((hc e.snd).trans (hs _)).trans hL
  have hwW := hw W hcW
  have hvL : centreBound w c W K ((S n).jumps e) ≤ (S n).localTime e.fst := by
    cases hj : (S n).jumps e with
    | zero => exact (hc e.fst).trans (hs _)
    | succ m =>
      have hsum := (skeleton_consumed_bounds (hG := hG) (ρ := ρ) hw hc hχ e n).1.trans
        (skeleton_consumed_comparison hw hm hc hχ e n).2
      rw [hj] at hsum
      have hclock : (m : ℝ) / 2 + K ≤ w W * ((S n).localTime e.fst - ℓ e.fst) :=
        ((hout m).trans hsum).trans (mul_le_mul_of_nonneg_right
          (hm ((hc _).trans (hs _)) hcW hL) (sub_nonneg.mpr (hs _)))
      rw [mul_comm] at hclock
      rw [centreBound]
      linarith [(div_le_iff₀ hwW).mpr hclock, hc e.fst]
  have hbase := centreBound_ge (c := c) (K := K) hwW ((S n).jumps e)
  have hmin := (S n).ratio_next_le hG w ⟨e.fst, hu ▸ e.adj.symm⟩
  have hd : (⟨((S n).pos, e.fst), hu ▸ e.adj.symm⟩ : G.Dart) = e.symm := by
    ext
    · exact hu.symm
    · rfl
  simp only [SkeletonState.ratio, hd] at hmin
  have hr := skeleton_residual_le_clock (hG := hG) (ρ := ρ) hw hc hχ e.symm n
  exact hmin.trans (div_le_div₀ (hχ _ _) hr (hw _ hbase) (hm hbase (hbase.trans hvL) hvL))

/-- At each neighbour we count completed returns and the possible current visit.
The first visit may precede the first visit to the centre, in which case `a = 1`.
For each return edge, `b e k` bounds the duration of the visit with index `k`. -/
private def visitBounds (ℓ : V → ℝ) (v : V) (W : ℝ) (a : ℕ)
    (b : G.Dart → ℕ → ℝ) (s : SkeletonState G) : Prop :=
  (s.pos = v ∨ G.Adj v s.pos) ∧
  (∀ z, z ≠ v → G.dist v z ≤ 2 → s.localTime z ≤ W) ∧
  ∀ e : G.Dart, e.fst = v →
    s.jumps e.symm ≤ s.jumps e + a ∧
    (e.snd = s.pos → s.jumps e.symm < s.jumps e + a) ∧
    s.localTime e.snd ≤ ℓ e.snd + ∑ k ∈ range (s.jumps e.symm), b e.symm k

variable (hW : ∀ z, G.Adj v z → ℓ z + R ≤ W)
  (hout : ∀ e : G.Dart, e.fst = v → χ e ∈ trapOut K)
  (hback : ∀ e : G.Dart, e.snd = v → ∀ j k : ℕ, k < j + a →
    χ e k / w (centreBound w c W K j) ≤ b e k)
  (hsum : ∀ e : G.Dart, e.snd = v → ∀ m, (∑ k ∈ range m, b e k) ≤ R)
  (haway : ∀ e : G.Dart, G.Adj v e.fst → e.snd ≠ v → R * w W < χ e 0)

include hw hm hc hχ hW hout hback hsum haway in
private lemma visitBounds_step (n : ℕ) (h : visitBounds ℓ v W a b (S n)) :
    visitBounds ℓ v W a b (S (n + 1)) := by
  classical
  let u := (S n).pos
  let z := (S (n + 1)).pos
  have haz : G.Adj u z := adj_skeleton_pos_succ hG w ℓ ρ χ n
  have huL (e : G.Dart) (he : e.fst = v) (hu : e.snd = u) :
      (S (n + 1)).localTime e.snd ≤ ℓ e.snd +
        ∑ k ∈ range ((S n).jumps e.symm + 1), b e.symm k := by
    have ha : G.Adj v e.snd := he ▸ e.adj
    have hL := h.2.1 _ ha.ne' (by rw [dist_eq_one_iff_adj.mpr ha]; decide)
    have hh := (holding_at_neighbour hw hm hc hχ n e hu (hout e he) hL).trans
      (hback e.symm he _ _ ((h.2.2 e he).2.1 hu))
    rw [skeleton_succ_localTime, sum_range_succ, ← add_assoc]
    have ht := (h.2.2 e he).2.2
    rw [hu] at ht ⊢
    rw [Function.update_self]
    exact add_le_add ht hh
  have hlim (ha : G.Adj v u) : (S (n + 1)).localTime u ≤ ℓ u + R := by
    let e : G.Dart := ⟨(v, u), ha⟩
    exact (huL e rfl rfl).trans (add_le_add_right (hsum e.symm rfl _) _)
  have hL (y : V) (hy : y ≠ v) (hd : G.dist v y ≤ 2) : (S (n + 1)).localTime y ≤ W := by
    by_cases h' : y = u
    · subst y
      have ha := h.1.resolve_left hy
      exact (hlim ha).trans (hW _ ha)
    rw [skeleton_succ_localTime, Function.update_of_ne h']
    exact h.2.1 y hy hd
  have hret (ha : G.Adj v u) : z = v := by
    by_contra hz
    let f : G.Dart := ⟨(u, z), haz⟩
    have hbig : R * w W < χ f 0 := haway f ha hz
    have hsmall : χ f 0 ≤ w ((S (n + 1)).localTime z) * ((S (n + 1)).localTime u - ℓ u) :=
      first_clock_le (hG := hG) (ρ := ρ) hw hm hc hχ n
    have hs := (admissible_skeleton (hG := hG) (ρ := ρ) hw hc hχ (n + 1)).2
    have hzc := (hc z).trans (hs z)
    have hzW := hL z hz (dist_le (.cons ha (.cons haz .nil)))
    apply hbig.not_ge
    refine hsmall.trans ?_
    rw [mul_comm R]
    exact mul_le_mul (hm hzc (hzc.trans hzW) hzW) (by linarith [hlim ha])
      (sub_nonneg.mpr (hs u)) (hw W (hzc.trans hzW)).le
  refine ⟨h.1.elim (fun hv ↦ Or.inr (hv ▸ haz)) (fun ha ↦ Or.inl (hret ha)), hL,
    fun e he ↦ ?_⟩
  have ha : G.Adj v e.snd := he ▸ e.adj
  obtain ⟨hj, hj', ht⟩ := h.2.2 e he
  by_cases hu : e.snd = u
  · have hz : z = v := hret (hu ▸ ha)
    have hne : e.fst ≠ u := he.symm ▸ (hu ▸ ha.ne)
    rw [skeleton_jumps_succ, ite_eq_left (show e.symm.fst = u ∧ e.symm.snd = z
      from ⟨hu, he.trans hz.symm⟩), skeleton_jumps_succ, ite_eq_right (fun hh ↦ hne hh.1)]
    exact ⟨hj' hu, fun hez ↦ (ha.ne' (hez.trans hz)).elim, huL e he hu⟩
  · rw [skeleton_jumps_succ, ite_eq_right (fun hh ↦ hu hh.1), skeleton_succ_localTime,
      Function.update_of_ne hu, skeleton_jumps_succ]
    split
    · exact ⟨by omega, fun _ ↦ by omega, ht⟩
    · next hn =>
      refine ⟨hj, fun hz ↦ ?_, ht⟩
      obtain hv | hv := h.1
      · exact (hn ⟨he.trans hv.symm, hz⟩).elim
      · exact (ha.ne' (hz.trans (hret hv))).elim


/-- Monotonicity of the lower bound on the local time at the centre. -/
lemma centreBound_mono (hwW : 0 < w W) : Monotone (centreBound w c W K) := by
  refine monotone_nat_of_le_succ ?_
  rintro (_ | m)
  · exact centreBound_ge hwW 1
  · rw [centreBound, centreBound]
    gcongr
    exact Nat.le_succ _

include hw hm hc hχ hW hout hback hsum haway in
/-- At the first visit to the centre or one of its neighbours, the clocks of
all edges starting at these vertices are unused. We allow `a = 1` when this
first visit is at a neighbour. -/
theorem confinement_from_first_visit {N : ℕ}
    (hN : (S N).pos = v ∨ G.Adj v (S N).pos) (ha : (S N).pos = v ∨ 0 < a)
    (hprev : ∀ i < N, (S i).pos ≠ v ∧ ¬ G.Adj v (S i).pos)
    (hL : ∀ z, G.dist v z ≤ 2 → (S N).localTime z ≤ W)
    (n : ℕ) (hn : N ≤ n) :
    G.dist v (S n).pos ≤ 1 ∧ ∀ z, G.Adj v z → (S n).localTime z ≤ ℓ z + R := by
  classical
  have hj (e : G.Dart) (he : e.fst = v ∨ G.Adj v e.fst) : (S N).jumps e = 0 := by
    suffices ∀ i ≤ N, (S i).jumps e = 0 from this N le_rfl
    intro i
    induction i with
    | zero => exact fun _ ↦ rfl
    | succ i ih =>
      intro hi
      have hx := hprev i hi
      have hne : e.fst ≠ (S i).pos := fun h ↦ by
        rw [h] at he
        exact he.elim hx.1 hx.2
      rw [skeleton_jumps_succ, ite_eq_right (fun hh ↦ hne hh.1)]
      exact ih (Nat.le_of_succ_le hi)
  have hb : visitBounds ℓ v W a b (S n) := by
    induction n, hn using Nat.le_induction with
    | base =>
      refine ⟨hN, fun z _ ↦ hL z, fun e he ↦ ?_⟩
      have hadj : G.Adj v e.snd := he ▸ e.adj
      rw [hj e (Or.inl he), hj e.symm (Or.inr hadj), zero_add, range_zero, sum_empty, add_zero]
      refine ⟨Nat.zero_le _, fun hu ↦ ha.resolve_left (fun h ↦ hadj.ne' (hu.trans h)), ?_⟩
      rw [skeleton_localTime_eq_sum, sum_eq_zero, add_zero]
      intro i hi
      exact ite_eq_right fun (hi' : (S i).pos = e.snd) ↦ (hprev i (mem_range.mp hi)).2 (hi'.symm ▸ hadj)
    | succ i _ ih => exact visitBounds_step hw hm hc hχ hW hout hback hsum haway i ih
  refine ⟨?_, fun z hz ↦ ?_⟩
  · obtain hv | hv := hb.1
    · simp [hv]
    · exact (dist_eq_one_iff_adj.mpr hv).le
  · let e : G.Dart := ⟨(v, z), hz⟩
    exact (hb.2.2 e rfl).2.2.trans (add_le_add_right (hsum e.symm rfl _) _)

include hw hm hc hχ in
/-- Under the three clock conditions, the walk stays at the centre and its
neighbours. Each neighbour receives at most one unit of additional time. -/
theorem confinement_of_trapEvent {M : ℝ}
    (hM : ∀ z, G.dist v z ≤ 2 → ℓ z ≤ M) (ht : χ ∈ trapEvent w c M K v) (n : ℕ) :
    G.dist v (skeleton hG w ℓ v χ n).pos ≤ 1 ∧
      ∀ z, G.Adj v z → (skeleton hG w ℓ v χ n).localTime z ≤ ℓ z + 1 := by
  let b := fun e (k : ℕ) ↦ χ e k / w (centreBound w c (M + 1) K (k + 1))
  have hcM : c ≤ M + 1 := (hc v).trans ((hM v (by simp)).trans (by linarith))
  have hwM := hw _ hcM
  refine confinement_from_first_visit (N := 0) (a := 0) (b := b) (W := M + 1) hw hm hc hχ
    (fun z hz ↦ add_le_add_left (hM _ (by rw [dist_eq_one_iff_adj.mpr hz]; decide)) _)
    ht.1 ?_ ht.2.1 ?_ (Or.inl rfl) (Or.inl rfl) (by simp) ?_ n (Nat.zero_le n)
  · intro e _ j k hk
    exact div_le_div_of_nonneg_left (hχ _ _) (hw _ (centreBound_ge hwM _))
      (hm (centreBound_ge hwM _) (centreBound_ge hwM _) (centreBound_mono hwM hk))
  · intro e he hne
    rw [one_mul]
    exact ht.2.2 e he hne
  · intro z hz
    exact (hM z hz).trans (by linarith)

end NonlinearVRJP
