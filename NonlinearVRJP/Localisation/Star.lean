/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Localisation.Visits

/-!
# Localisation on a star

The last argument of Theorem 5.8 (`paper/main.tex`, lines 2139–2166) excludes
pairs of vertices with infinite local time, first at distance one and then at
distance two. We prove the remaining implication on the original graph.
Once the range is finite, each sufficiently late jump has at least one endpoint
of infinite local time. If no such pair exists, all late jumps share one endpoint.
-/

public section

noncomputable section

open SimpleGraph Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {hG : ∀ v, (G.neighborSet v).Nonempty}
  {w : ℝ → ℝ} {ℓ : V → ℝ} {ρ : V} {χ : G.Dart → ℕ → ℝ} {c : ℝ}

/-- The trajectory eventually alternates between one vertex and its neighbours
if that vertex is isolated among the vertices of infinite local time up to distance two. -/
theorem eventually_center_of_isolated (hconn : G.Connected)
    (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c))
    (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e k, 0 ≤ χ e k)
    (hdiv : ∀ e, ¬ BddAbove (Set.range fun n ↦ ∑ k ∈ Finset.range n, χ e k))
    (hf : (Set.range fun n ↦ (skeleton hG w ℓ ρ χ n).pos).Finite) {v : V}
    (hv : totalLocalTime hG w ℓ ρ χ v = ⊤)
    (hiso : ∀ u, G.dist v u ≤ 2 → totalLocalTime hG w ℓ ρ χ u = ⊤ → u = v) :
    ∀ᶠ n in atTop, (skeleton hG w ℓ ρ χ n).pos = v ∨ (skeleton hG w ℓ ρ χ (n+1)).pos = v := by
  let X := fun n ↦ (skeleton hG w ℓ ρ χ n).pos
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_top_endpoint_of_finite_range hw hm hc hχ hdiv hf)
  obtain ⟨k, hk, hNk⟩ := Set.infinite_iff_exists_gt.mp
    (infinite_visits_of_totalLocalTime_eq_top hw hm hc hχ hv) N
  have ha (n : ℕ) : G.Adj (X n) (X (n+1)) := adj_skeleton_pos_succ _ _ _ _ _ n
  refine eventually_atTop.mpr ⟨k, fun n hn ↦ ?_⟩
  change X n = v ∨ X (n+1) = v
  induction n, hn using Nat.le_induction with
  | base => exact Or.inl hk
  | succ n hn ih =>
    rcases ih with h | h
    · have hd : G.dist v (X (n+1)) = 1 := by rw [← h]; exact dist_eq_one_iff_adj.mpr (ha n)
      rcases hN (n+1) (by omega) with htop | htop
      · exact Or.inl (hiso _ (hd.le.trans (by decide)) htop)
      · right
        apply hiso _ _ htop
        exact (hconn.dist_triangle (v := X (n+1))).trans
          (Nat.add_le_add hd.le (dist_eq_one_iff_adj.mpr (ha (n+1))).le)
    · exact Or.inl h

/-- Under the assumptions on the clocks, the absence of a second vertex within
distance two can be checked separately at distances one and two. -/
theorem unique_of_isolated (hconn : G.Connected)
    (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c))
    (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e k, 0 ≤ χ e k)
    (hdiv : ∀ e, ¬ BddAbove (Set.range fun n ↦ ∑ k ∈ Finset.range n, χ e k))
    (hf : (Set.range fun n ↦ (skeleton hG w ℓ ρ χ n).pos).Finite) {v : V}
    (hv : totalLocalTime hG w ℓ ρ χ v = ⊤)
    (hiso : ∀ u, G.dist v u ≤ 2 → totalLocalTime hG w ℓ ρ χ u = ⊤ → u = v) :
    ∀ u, totalLocalTime hG w ℓ ρ χ u = ⊤ → u = v := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_center_of_isolated hconn hw hm hc hχ hdiv hf hv hiso)
  intro u hu
  obtain ⟨n, hn, hNn⟩ := Set.infinite_iff_exists_gt.mp
    (infinite_visits_of_totalLocalTime_eq_top hw hm hc hχ hu) N
  change (skeleton hG w ℓ ρ χ n).pos = u at hn
  rcases hN n hNn.le with h | h
  · exact hn.symm.trans h
  · refine hiso _ ?_ hu
    rw [← h, ← hn, dist_eq_one_iff_adj.mpr (adj_skeleton_pos_succ hG w ℓ ρ χ n).symm]
    decide

/-- Almost surely, on the finite-range event the two local exclusions suffice
for all three conclusions of Theorem 1.2(b), including the assertions about visits. -/
theorem ae_star_of_local_exclusion [Nontrivial V] (hconn : G.Connected)
    (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c)) (hc : ∀ v, c ≤ ℓ v)
    (ρ : V) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : G.Dart → ℕ → Ω → ℝ) (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) :
    ∀ᵐ ω ∂P,
      let g := neighborSet_nonempty_of_connected hconn
      let X := fun n ↦ (skeleton g w ℓ ρ (fun e k ↦ χ e k ω) n).pos
      let L := totalLocalTime g w ℓ ρ (fun e k ↦ χ e k ω)
      (Set.range X).Finite →
      (∀ i j, G.Adj i j → L i = ⊤ → L j ≠ ⊤) →
      (∀ i j, G.dist i j = 2 → L i = ⊤ → L j ≠ ⊤) →
      ∃ v, (L v = ⊤ ∧ ∀ u, L u = ⊤ → u = v) ∧
        (∀ u, G.Adj v u → {n | X n = u}.Infinite) ∧
        (∀ u, 2 ≤ G.dist v u → {n | X n = u}.Finite) := by
  filter_upwards [ae_clock_regular hconn P χ hind hlaw,
    ae_infinite_visits_iff hconn hw hm hc ρ P χ hind hlaw] with ω hω hvisit
  intro g X L hf h₁ h₂
  obtain ⟨v, hv⟩ := exists_totalLocalTime_eq_top_of_finite_range hw hm hc hω.1 hω.2 hf
  have hiso (u : V) (hu : G.dist v u ≤ 2) (ht : L u = ⊤) : u = v := by
    by_contra hne
    have h0 : G.dist v u ≠ 0 := fun h ↦ hne (hconn.dist_eq_zero_iff.mp h).symm
    have h1 : G.dist v u ≠ 1 := fun h ↦ h₁ v u (dist_eq_one_iff_adj.mp h) hv ht
    exact h₂ v u (by omega) hv ht
  have hun := unique_of_isolated hconn hw hm hc hω.1 hω.2 hf hv hiso
  refine ⟨v, ⟨hv, hun⟩, fun u ha ↦ (hvisit u).mpr (Or.inr ⟨v, ha.symm, hv⟩), ?_⟩
  intro u hu
  by_contra hi
  rcases (hvisit u).mp hi with ht | ⟨j, hj, ht⟩
  · rw [hun u ht, dist_self] at hu
    omega
  · rw [hun j ht] at hj
    rw [dist_eq_one_iff_adj.mpr hj.symm] at hu
    omega

end NonlinearVRJP
