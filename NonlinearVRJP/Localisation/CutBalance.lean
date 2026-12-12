/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Localisation.Visits

/-!
# Crossing counts between two families of clusters

For the comparison in Proposition 5.11 (`paper/main.tex`, lines 1810–1827
and 1854–1859), we consider a nonempty proper union `U` of clusters of
vertices of infinite local time. We count jumps from `U` to the common
neighbours of the two families, and jumps in the reverse direction. On a
path of finite range, we prove that the two counts differ by at most one
on every sufficiently late interval of jump indices.
-/

public section

open SimpleGraph Finset Filter
open scoped ENNReal

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ v, (G.neighborSet v).Nonempty} {w : ℝ → ℝ} {ℓ : V → ℝ}
  {ρ : V} {χ : G.Dart → ℕ → ℝ} {c : ℝ}

local notation "L" => totalLocalTime hG w ℓ ρ χ
local notation "S" => skeleton hG w ℓ ρ χ

open Classical in
private lemma cut_balance {B : Finset G.Dart} {C : Set V} {m n : ℕ} (hmn : m ≤ n)
    (hcut : ∀ e : G.Dart, L e.fst = ⊤ ∨ L e.snd = ⊤ →
      (e ∈ B ↔ e.fst ∈ C ∧ e.snd ∉ C))
    (hstep : ∀ k ≥ m, L (S k).pos = ⊤ ∨ L (S (k+1)).pos = ⊤) :
    (∑ e ∈ B, (((S n).jumps e : ℝ) - (S m).jumps e)) -
      (∑ e ∈ B, (((S n).jumps e.symm : ℝ) - (S m).jumps e.symm)) =
      (if (S m).pos ∈ C then 1 else 0) - (if (S n).pos ∈ C then 1 else 0) := by
  rw [sum_sub_distrib, sum_sub_distrib]
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    let d : G.Dart := ⟨((S n).pos, (S (n+1)).pos), adj_skeleton_pos_succ hG w ℓ ρ χ n⟩
    have he (e : G.Dart) :
        ((S (n+1)).jumps e : ℝ) = ((S n).jumps e : ℝ) + if e = d then 1 else 0 := by
      rw [skeleton_jumps_succ]
      by_cases h : e = d
      · subst e
        rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, Nat.cast_add_one]
      · have hn : ¬ (e.fst = (S n).pos ∧ e.snd = (S (n+1)).pos) :=
          fun heq ↦ h (Dart.ext _ _ (Prod.ext heq.1 heq.2))
        rw [ite_eq_right hn, ite_eq_right h, add_zero]
    have hs (e : G.Dart) : e.symm = d ↔ e = d.symm :=
      ⟨fun h ↦ congrArg Dart.symm h, fun h ↦ congrArg Dart.symm h⟩
    have hd : d ∈ B ↔ (S n).pos ∈ C ∧ (S (n+1)).pos ∉ C := hcut d (hstep n hmn)
    have hd' : d.symm ∈ B ↔ (S (n+1)).pos ∈ C ∧ (S n).pos ∉ C :=
      hcut d.symm (hstep n hmn).symm
    simp_rw [he, hs, sum_add_distrib, sum_ite_eq', hd, hd']
    by_cases hx : (S n).pos ∈ C <;> by_cases hy : (S (n+1)).pos ∈ C <;>
      simp only [hx, hy, not_true_eq_false, not_false_eq_true, and_true, and_false,
        ite_true, ite_false] at ih ⊢ <;> linarith only [ih]

/-- We count all directed edges from `U` to vertices of finite local time
adjacent to a vertex of infinite local time outside `U`. On any sufficiently
late interval, the counts in the two directions differ by at most one. -/
theorem exists_balanced_cut_of_finite_range
    (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c))
    (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e k, 0 ≤ χ e k)
    (hdiv : ∀ e, ¬ BddAbove (Set.range fun n ↦ ∑ k ∈ range n, χ e k))
    (hf : (Set.range fun n ↦ (S n).pos).Finite)
    {U : Set V} (hU : U.Nonempty) (htop : ∀ x ∈ U, L x = ⊤)
    (hclosed : ∀ x ∈ U, ∀ y, G.Adj x y → L y = ⊤ → y ∈ U)
    (hout : ∃ y, y ∉ U ∧ L y = ⊤) :
    ∃ B : Finset G.Dart, B.Nonempty ∧
      (∀ e, e ∈ B ↔ e.fst ∈ U ∧ L e.snd ≠ ⊤ ∧ ∃ z, L z = ⊤ ∧ z ∉ U ∧ G.Adj e.snd z) ∧
      ∀ᶠ m in atTop, ∀ n ≥ m, |(∑ e ∈ B, (((S n).jumps e : ℝ) - (S m).jumps e)) -
        ∑ e ∈ B, (((S n).jumps e.symm : ℝ) - (S m).jumps e.symm)| ≤ 1 := by
  classical
  have hUf : U.Finite := hf.subset fun x hx ↦
    (infinite_visits_of_totalLocalTime_eq_top hw hm hc hχ (htop x hx)).nonempty
  let W := fun v ↦ ∃ z, L z = ⊤ ∧ z ∉ U ∧ G.Adj v z
  let C := {v | v ∈ U ∨ (L v ≠ ⊤ ∧ ¬ W v)}
  let A := hUf.toFinset.biUnion fun x ↦ univ.image (G.dartOfNeighborSet x)
  let B := A.filter fun e ↦ L e.snd ≠ ⊤ ∧ W e.snd
  have hA (e : G.Dart) : e ∈ A ↔ e.fst ∈ U := by
    unfold A
    rw [mem_biUnion]
    constructor
    · rintro ⟨x, hx, he⟩
      obtain ⟨z, _, rfl⟩ := mem_image.mp he
      exact hUf.mem_toFinset.mp hx
    · intro h
      exact ⟨e.fst, hUf.mem_toFinset.mpr h,
        mem_image.mpr ⟨⟨e.snd, e.adj⟩, mem_univ _, rfl⟩⟩
  have hB (e : G.Dart) : e ∈ B ↔ e.fst ∈ U ∧ L e.snd ≠ ⊤ ∧ W e.snd := by
    unfold B
    rw [mem_filter, hA]
  have hcut (e : G.Dart) (he : L e.fst = ⊤ ∨ L e.snd = ⊤) :
      e ∈ B ↔ e.fst ∈ C ∧ e.snd ∉ C := by
    rw [hB]
    constructor
    · rintro ⟨hx, hy, hz⟩
      refine ⟨Or.inl hx, ?_⟩
      rintro (hu | ⟨_, hw'⟩)
      · exact hy (htop _ hu)
      · exact hw' hz
    · rintro ⟨hx, hy⟩
      have hy' : e.snd ∉ U := fun hu ↦ hy (Or.inl hu)
      have hu : e.fst ∈ U := hx.resolve_right fun h ↦
        h.2 ⟨e.snd, he.resolve_left h.1, hy', e.adj⟩
      have hfin : L e.snd ≠ ⊤ := fun ht ↦ hy' (hclosed _ hu _ e.adj ht)
      exact ⟨hu, hfin, Classical.byContradiction fun h ↦ hy (Or.inr ⟨hfin, h⟩)⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_top_endpoint_of_finite_range hw hm hc hχ hdiv hf)
  refine ⟨B, ?_, hB, eventually_atTop.mpr ⟨N, fun m hmN n hmn ↦ ?_⟩⟩
  · obtain ⟨x, hx⟩ := hU
    obtain ⟨y, hy, hy'⟩ := hout
    obtain ⟨m, hm', hmN⟩ := Set.infinite_iff_exists_gt.mp
      (infinite_visits_of_totalLocalTime_eq_top hw hm hc hχ (htop x hx)) N
    obtain ⟨n, hn, hmn⟩ := Set.infinite_iff_exists_gt.mp
      (infinite_visits_of_totalLocalTime_eq_top hw hm hc hχ hy') m
    have hx' : (S m).pos ∈ C := (show (S m).pos = x from hm').symm ▸
      (show x ∈ C from Or.inl hx)
    have hy'' : (S n).pos ∉ C := by
      rw [show (S n).pos = y from hn]
      exact fun h ↦ (h.resolve_left hy).1 hy'
    have h := cut_balance hmn.le hcut fun k hk ↦ hN k (hmN.le.trans hk)
    by_contra hb
    rw [not_nonempty_iff_eq_empty.mp hb, sum_empty, sum_empty,
      ite_eq_left hx', ite_eq_right hy''] at h
    norm_num at h
  · have h := cut_balance hmn hcut fun k hk ↦ hN k (hmN.trans hk)
    rw [h]
    split_ifs <;> norm_num

end NonlinearVRJP
