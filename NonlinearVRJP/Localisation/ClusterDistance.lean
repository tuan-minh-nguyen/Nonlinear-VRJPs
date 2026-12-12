/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Localisation.Visits

/-!
# Distance between clusters of vertices of infinite local time

We prove the distance assertion in Lemma 5.10(b) of `paper/main.tex`,
lines 1735–1743 and 1770. On a path of finite range, each sufficiently
late jump has at least one endpoint of infinite local time. After a late
visit to one cluster, we can therefore reach another cluster only by
passing through a common neighbour.
-/

public section

open SimpleGraph Finset Filter
open scoped ENNReal

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ v, (G.neighborSet v).Nonempty} {w : ℝ → ℝ} {ℓ : V → ℝ}
  {ρ : V} {χ : G.Dart → ℕ → ℝ} {c : ℝ}

local notation "L" => totalLocalTime hG w ℓ ρ χ

/-- If `U` contains every neighbour of infinite local time of each of its
vertices, every vertex of infinite local time outside `U` is at distance
at least two from each vertex in `U`. -/
theorem two_le_dist_of_notMem (hconn : G.Connected) {U : Set V}
    (hclosed : ∀ x ∈ U, ∀ y, G.Adj x y → L y = ⊤ → y ∈ U)
    {x y : V} (hx : x ∈ U) (hy : y ∉ U) (hy' : L y = ⊤) : 2 ≤ G.dist x y :=
  hconn.one_lt_dist_of_ne_of_not_adj (fun h ↦ hy (h ▸ hx))
    (fun ha ↦ hy (hclosed x hx y ha hy'))

/-- Lemma 5.10(b), first assertion. We can also take `U` to be a nonempty
union of clusters, provided there is a vertex of infinite local time outside it. -/
theorem exists_dist_eq_two_of_finite_range (hconn : G.Connected)
    (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c))
    (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e k, 0 ≤ χ e k)
    (hdiv : ∀ e, ¬ BddAbove (Set.range fun n ↦ ∑ k ∈ range n, χ e k))
    (hf : (Set.range fun n ↦ (skeleton hG w ℓ ρ χ n).pos).Finite)
    {U : Set V} (hU : U.Nonempty) (htop : ∀ x ∈ U, L x = ⊤)
    (hclosed : ∀ x ∈ U, ∀ y, G.Adj x y → L y = ⊤ → y ∈ U)
    (hout : ∃ y, y ∉ U ∧ L y = ⊤) :
    ∃ x ∈ U, ∃ y, y ∉ U ∧ L y = ⊤ ∧ G.dist x y = 2 := by
  let X := fun n ↦ (skeleton hG w ℓ ρ χ n).pos
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_top_endpoint_of_finite_range hw hm hc hχ hdiv hf)
  obtain ⟨u, hu⟩ := hU
  obtain ⟨n, hn, hnN⟩ := Set.infinite_iff_exists_gt.mp
    (infinite_visits_of_totalLocalTime_eq_top hw hm hc hχ (htop u hu)) N
  change X n = u at hn
  by_contra h
  have hstay (m : ℕ) (hmn : n ≤ m) :
      X m ∈ U ∨ (L (X m) ≠ ⊤ ∧ ∃ x ∈ U, G.Adj x (X m)) := by
    induction m, hmn using Nat.le_induction with
    | base => exact Or.inl (hn.symm ▸ hu)
    | succ m hnm ih =>
      have ha : G.Adj (X m) (X (m + 1)) := adj_skeleton_pos_succ hG w ℓ ρ χ m
      rcases ih with hm | ⟨hfin, x, hx, hxm⟩
      · by_cases ht : L (X (m + 1)) = ⊤
        · exact Or.inl (hclosed _ hm _ ha ht)
        · exact Or.inr ⟨ht, X m, hm, ha⟩
      · have ht : L (X (m + 1)) = ⊤ := (hN m (hnN.le.trans hnm)).resolve_left hfin
        left
        by_contra hout'
        refine h ⟨x, hx, X (m + 1), hout', ht, le_antisymm ?_
          (two_le_dist_of_notMem hconn hclosed hx hout' ht)⟩
        exact dist_le (.cons hxm (.cons ha .nil))
  obtain ⟨y, hy, hy'⟩ := hout
  obtain ⟨m, hm, hmn⟩ := Set.infinite_iff_exists_gt.mp
    (infinite_visits_of_totalLocalTime_eq_top hw hm hc hχ hy') n
  change X m = y at hm
  have hfinal := hstay m hmn.le
  rw [hm] at hfinal
  exact (hfinal.resolve_left hy).1 hy'

/-- In particular, if no two vertices of infinite local time are adjacent,
any two distinct such vertices witness the existence of a pair at distance two. -/
theorem exists_dist_eq_two_of_no_adj (hconn : G.Connected)
    (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c))
    (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e k, 0 ≤ χ e k)
    (hdiv : ∀ e, ¬ BddAbove (Set.range fun n ↦ ∑ k ∈ range n, χ e k))
    (hf : (Set.range fun n ↦ (skeleton hG w ℓ ρ χ n).pos).Finite)
    (hsep : ∀ x y, L x = ⊤ → L y = ⊤ → ¬ G.Adj x y)
    {x y : V} (hx : L x = ⊤) (hy : L y = ⊤) (hne : y ≠ x) :
    ∃ z, L z = ⊤ ∧ G.dist x z = 2 := by
  have ht : ∀ u ∈ ({x} : Set V), L u = ⊤ := by simpa using hx
  obtain ⟨u, hu, z, _, hz, hd⟩ :=
    exists_dist_eq_two_of_finite_range hconn hw hm hc hχ hdiv hf
      (Set.singleton_nonempty x) ht
      (fun u hu v ha hv ↦ (hsep u v (ht u hu) hv ha).elim) ⟨y, hne, hy⟩
  exact ⟨z, hz, (Set.mem_singleton_iff.mp hu) ▸ hd⟩

end NonlinearVRJP
