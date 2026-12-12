/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.WeightLimit
import NonlinearVRJP.Localisation.LinearWeights
import NonlinearVRJP.Construction.EdgeClocks

/-!
# Weight estimates for separated vertices of infinite local time

For Proposition 5.7 (`paper/main.tex`, lines 1374–1407), we bound the sum of
the weights of the neighbours of a vertex of infinite local time. On a finite
graph we also compare the weight at each of two vertices with the sum over
the whole graph when both local times grow at least linearly.
-/

public section

open SimpleGraph Finset Filter

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ v, (G.neighborSet v).Nonempty} {w : ℝ → ℝ} {ℓ : V → ℝ} {ρ : V}
  {χ : G.Dart → ℕ → ℝ} {c : ℝ}

local notation "S" => skeleton hG w ℓ ρ χ
local notation "L" => localTime hG w ℓ ρ χ

/-- If no two adjacent vertices have infinite local time, the sum of the
weights of the neighbours of `i` stays bounded whenever `i` has infinite
local time. -/
theorem exists_neighbour_weight_bound (hw : ∀ t, c ≤ t → 0 < w t)
    (hm : MonotoneOn w (Set.Ici c)) (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e k, 0 ≤ χ e k)
    (i : V) (hi : totalLocalTime hG w ℓ ρ χ i = ⊤)
    (hsep : ∀ i j, G.Adj i j → totalLocalTime hG w ℓ ρ χ i = ⊤ →
      totalLocalTime hG w ℓ ρ χ j ≠ ⊤) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ t : ℝ, 0 ≤ t → (∑ v ∈ G.neighborFinset i, w (L v t)) ≤ γ := by
  let M (v : V) := sSup (Set.range fun n ↦ (S n).localTime v)
  have hM (v) (hv : v ∈ G.neighborFinset i) (n : ℕ) : (S n).localTime v ≤ M v :=
    le_csSup ((totalLocalTime_ne_top_iff v).mp
      (hsep i v ((G.mem_neighborFinset i v).mp hv) hi)) (Set.mem_range_self n)
  have hcM (v) (hv : v ∈ G.neighborFinset i) : c ≤ M v := (hc v).trans (hM v hv 0)
  refine ⟨∑ v ∈ G.neighborFinset i, w (M v), ?_, fun t ht ↦ ?_⟩
  · obtain ⟨j, hj⟩ := hG i
    exact sum_pos (fun v hv ↦ hw _ (hcM v hv)) ⟨j, (G.mem_neighborFinset i j).mpr hj⟩
  · refine sum_le_sum fun v hv ↦ ?_
    exact hm ((hc v).trans (localTime_mem_Icc hw hc hχ v ht).1) (hcM v hv)
      (localTime_le_of_skeleton_bound hw hc hχ v (hM v hv) t)

/-- When the smaller of two local times has a positive limit inferior after
division by time, both weights stay above a common positive fraction of the
sum of all weights. -/
theorem exists_pair_weight_fraction [Fintype V] (hw : ∀ t, c ≤ t → 0 < w t)
    (hm : MonotoneOn w (Set.Ici c)) (hc : ∀ v, c ≤ ℓ v) (hpos : ∀ v, 0 < ℓ v)
    (hχ : ∀ e k, 0 ≤ χ e k)
    (hlower : ∀ q > 0, ∃ ε > 0, ∀ᶠ t in atTop, ε ≤ w (q * t) / w t)
    (i j : V) (hlim : 0 < liminf (fun t ↦ min (L i t) (L j t) / t) atTop) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t in atTop, ε * (∑ v, w (L v t)) ≤ min (w (L i t)) (w (L j t)) := by
  have : Nonempty V := ⟨i⟩
  have hL (v : V) (t : ℝ) (ht : 0 ≤ t) : ℓ v ≤ L v t :=
    (localTime_mem_Icc hw hc hχ v ht).1
  have hb := isBoundedUnder_of_eventually_ge (a := (0 : ℝ))
    (u := fun t ↦ min (L i t) (L j t) / t)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ div_nonneg
      (le_min ((hpos i).le.trans (hL i t ht)) ((hpos j).le.trans (hL j t ht))) ht)
  obtain ⟨a, ha, ha'⟩ := exists_between hlim
  have hlin : ∀ᶠ t in atTop, ∀ v ∈ ({i, j} : Set V), a * t ≤ L v t := by
    filter_upwards [eventually_lt_of_lt_liminf ha' hb, eventually_gt_atTop 0] with t h ht
    have hpair := le_min_iff.mp ((lt_div_iff₀ ht).mp h).le
    simpa only [Set.forall_mem_insert, Set.forall_mem_singleton] using hpair
  obtain ⟨ε, hε, hε'⟩ :=
    exists_weight_lower_bound_of_linear_localTime hw hm hc hpos hχ hlower ha hlin
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hε', eventually_ge_atTop 0] with t h ht
  have hW : 0 < ∑ v, w (L v t) :=
    sum_pos (fun v _ ↦ hw _ ((hc v).trans (hL v t ht))) univ_nonempty
  exact le_min ((le_div_iff₀ hW).mp (h i (by simp))) ((le_div_iff₀ hW).mp (h j (by simp)))

end NonlinearVRJP
