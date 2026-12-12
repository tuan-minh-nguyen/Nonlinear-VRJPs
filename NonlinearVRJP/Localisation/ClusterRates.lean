/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.LocalTime
public import NonlinearVRJP.Localisation.ClusterLower
import NonlinearVRJP.Localisation.ClusterWeights

/-!
# Weights of neighbours in a cluster

For Lemma 5.10(d) (`paper/main.tex`, lines 1748–1751 and 1795–1805), we compare
the sum of the weights of the neighbours in a cluster with the weight of its
total local time. The comparison holds simultaneously for all connected sets
of vertices of infinite local time with a prescribed upper bound on their size.
-/

public section

open SimpleGraph Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ z, (G.neighborSet z).Nonempty} {w : ℝ → ℝ} {ℓ : V → ℝ}
  {ρ : V} {χ : G.Dart → ℕ → ℝ} {c : ℝ}

/-- We need just one vertex of infinite local time for the sum on a finite
set to tend to infinity in real time. -/
theorem tendsto_sum_localTime_of_mem (hw : ∀ t, c ≤ t → 0 < w t)
    (hc : ∀ z, c ≤ ℓ z) (hpos : ∀ z, 0 < ℓ z) (hχ : ∀ e k, 0 ≤ χ e k)
    {U : Finset V} {i : V} (hi : i ∈ U) (htop : totalLocalTime hG w ℓ ρ χ i = ⊤) :
    Tendsto (fun t ↦ ∑ j ∈ U, localTime hG w ℓ ρ χ j t) atTop atTop := by
  have h : ¬ BddAbove (Set.range fun n ↦ (skeleton hG w ℓ ρ χ n).localTime i) :=
    fun hb ↦ (totalLocalTime_ne_top_iff _).mpr hb htop
  refine tendsto_atTop.2 fun b ↦ ?_
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := not_bddAbove_iff.mp h b
  filter_upwards [eventually_ge_atTop (skeleton hG w ℓ ρ χ n).time, eventually_ge_atTop 0]
    with t ht ht0
  refine hn.le.trans ?_
  change (skeleton hG w ℓ ρ χ n).localTime i ≤ _
  rw [← localTime_skeleton_time hw hc hχ n i]
  exact (sub_nonneg.mp (localTime_sub_mem_Icc (hG := hG) (ρ := ρ) hw hc hχ i ht).1).trans
    (single_le_sum (fun j _ ↦ (hpos j).le.trans ((localTime_mem_Icc (hG := hG) (ρ := ρ) hw hc hχ j ht0).1)) hi)

variable {Ω : Type*} {β C r : ℝ}

open Classical in
/-- Lemma 5.10(d) at all sufficiently large real times. The deterministic
constants are uniform in the choice of the set and the adjacent vertex.
The vertex may itself have infinite local time. -/
theorem exists_cluster_rate_bounds [Nontrivial V] (hw : ∀ t, c ≤ t → 0 < w t)
    (hm : MonotoneOn w (Set.Ici c)) (hc : ∀ z, c ≤ ℓ z) (hpos : ∀ z, 0 < ℓ z)
    (hβ : 1 < β) (hC : 0 < C) (hr : 0 < r)
    (hscale : ∀ t, c ≤ t → ∀ q : ℝ, 0 < q → q ≤ r → c ≤ q * t →
      w (q * t) ≤ C * q ^ β * w t)
    (hw_lower : ∀ q > 0, ∃ ε > 0, ∀ᶠ t in atTop, ε ≤ w (q * t) / w t)
    (hconn : G.Connected) (hdeg : BddAbove (Set.range fun i ↦ G.degree i))
    (hℓ : BddAbove (Set.range ℓ)) (ρ : V)
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : G.Dart → ℕ → Ω → ℝ) (hind : iIndepFun (fun q : G.Dart × ℕ ↦ χ q.1 q.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) (D : ℕ) (hD : 0 < D) :
    ∃ c₃ > 0, ∃ c₄ > 0, ∀ᵐ ω ∂P,
      let g := neighborSet_nonempty_of_connected hconn
      let X := fun e k ↦ χ e k ω
      ∀ U : Finset V, U.card ≤ D → (G.induce (U : Set V)).Preconnected →
        (∀ i ∈ U, totalLocalTime g w ℓ ρ X i = ⊤) →
        ∀ v : V, (∃ i ∈ U, G.Adj v i) → ∀ᶠ t in atTop,
          c₃ * w (∑ j ∈ U, localTime g w ℓ ρ X j t) ≤
            (∑ i ∈ U with G.Adj v i, w (localTime g w ℓ ρ X i t)) ∧
          (∑ i ∈ U with G.Adj v i, w (localTime g w ℓ ρ X i t)) ≤
            c₄ * w (∑ j ∈ U, localTime g w ℓ ρ X j t) := by
  obtain ⟨γ, hγ, hb⟩ := exists_cluster_localTime_lower_bound hw hm hc hpos hβ hC hr hscale
    hconn hdeg hℓ ρ P χ hind hlaw D hD
  obtain ⟨c₃, h₃, c₄, h₄, h⟩ := exists_eventually_cluster_weight_bounds
    (V := V) (ι := ℝ) hD hγ hw hm (hw_lower γ hγ)
  refine ⟨c₃, h₃, c₄, h₄, ?_⟩
  filter_upwards [hb, ae_clock_regular hconn P χ hind hlaw] with ω hω hreg
  intro g X U hcard hU htop v hadj
  obtain ⟨i, hi, ha⟩ := hadj
  have hsub : U.filter (G.Adj v) ⊆ U := filter_subset _ _
  have hne : (U.filter (G.Adj v)).Nonempty := ⟨i, mem_filter.mpr ⟨hi, ha⟩⟩
  refine h U _ ((card_le_card hsub).trans hcard) hsub hne
    (fun t j ↦ localTime g w ℓ ρ X j t) ?_ ?_ ?_
  · intro j _
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hc j).trans (localTime_mem_Icc (hG := g) (ρ := ρ) hw hc hreg.1 j ht).1
  · exact (eventually_all_finset U).mp (hω U hcard hU htop).2
  · exact tendsto_sum_localTime_of_mem hw hc hpos hreg.1 hi (htop i hi)

end NonlinearVRJP
