/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Localisation.TrapPath
public import NonlinearVRJP.Localisation.EntryProbability

/-!
# Confinement after the first visit to a vertex or one of its neighbours

For Theorem 1.2(a) (`paper/main.tex`, lines 136–139 and 553–576), we need
confinement when the first visit is at a neighbour of the centre. At each
neighbour we allow one unit of time for the first return to the centre and
one further unit for all later returns combined.
-/

public section

open SimpleGraph Finset Filter

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ z, (G.neighborSet z).Nonempty} {w : ℝ → ℝ} {ℓ : V → ℝ}
  {ρ v : V} {χ : G.Dart → ℕ → ℝ} {c M : ℝ} {K : ℕ}

local notation "S" => skeleton hG w ℓ ρ χ

/-- On the prescribed clock event the walk stays in the closed ball of
radius one from its first visit onwards. -/
theorem confinement_of_entryEvent (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c))
    (hc : ∀ z, c ≤ ℓ z) (hχ : ∀ e i, 0 ≤ χ e i) (ht : χ ∈ entryEvent w c M K v)
    {N : ℕ} (hN : (S N).pos = v ∨ G.Adj v (S N).pos)
    (hprev : ∀ i < N, (S i).pos ≠ v ∧ ¬ G.Adj v (S i).pos)
    (hL : ∀ z, G.dist v z ≤ 2 → (S N).localTime z ≤ M) :
    ∀ᶠ n in atTop, G.dist v (S n).pos ≤ 1 := by
  let W := M + 1 + 1
  have hW : W = M + 2 := by unfold W; ring
  have hs := (admissible_skeleton (hG := hG) (ρ := ρ) hw hc hχ N).2
  have hM := ((hc v).trans (hs v)).trans (hL v (by simp))
  have hwW := hw W (by linarith)
  let b := fun e k ↦ χ e k / w (centreBound w c W K k)
  have hb (e : G.Dart) (he : e.snd = v) (m : ℕ) : (∑ k ∈ range m, b e k) ≤ 2 := by
    cases m with
    | zero => simp
    | succ m =>
      have h0 : b e 0 ≤ 1 := (div_le_one (hw _ le_rfl)).mpr (ht.2.1 e he).1
      have h1 : ∑ k ∈ range m, b e (k + 1) ≤ 1 := (ht.2.1 e he).2 m
      rw [sum_range_succ']
      linarith
  filter_upwards [eventually_ge_atTop N] with n hn
  refine (confinement_from_first_visit (a := 1) (W := W) hw hm hc hχ ?_ ht.1 ?_ hb ?_
    hN (Or.inr (by decide)) hprev ?_ n hn).1
  · intro z hz
    have h := (hs z).trans (hL z (by rw [dist_eq_one_iff_adj.mpr hz]; decide))
    linarith
  · intro e _ j k hk
    exact div_le_div_of_nonneg_left (hχ _ _) (hw _ (centreBound_ge hwW _))
      (hm (centreBound_ge hwW _) (centreBound_ge hwW _)
        (centreBound_mono hwW (Nat.le_of_lt_succ hk)))
  · intro e he hne
    rw [hW]
    exact ht.2.2 e he hne
  · intro z hz
    linarith [hL z hz]

end NonlinearVRJP
