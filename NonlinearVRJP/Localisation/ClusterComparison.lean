/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Localisation.NeighbourLower
public import NonlinearVRJP.Localisation.InfiniteSet
import NonlinearVRJP.Localisation.CrossingLimits
import NonlinearVRJP.Localisation.CutBalance
import NonlinearVRJP.Localisation.ReturnBound
import NonlinearVRJP.Localisation.BoundaryGrowth
import NonlinearVRJP.Localisation.PartitionRatio
import NonlinearVRJP.Localisation.RatioRealTime
import NonlinearVRJP.Localisation.LinearTime
import NonlinearVRJP.Construction.ClockStrongLaw
import NonlinearVRJP.Provider.FiniteRange

/-!
# Local times on opposite sides of a partition

For Proposition 5.11 (`paper/main.tex`, lines 1810–2111), let `I` denote the
vertices of infinite local time. For each nonempty proper subset `U` of `I`
we compare a local time in `U` with one in its complement in `I`. For adjacent
vertices we apply Proposition 5.9. Otherwise we count crossings between `U`
and the common neighbours of the two sets.
-/

public section

open SimpleGraph Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NonlinearVRJP

variable {V Ω : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ z, (G.neighborSet z).Nonempty} {w : ℝ → ℝ} {ℓ : V → ℝ}
  {ρ : V} {χ : G.Dart → ℕ → ℝ} {c β C r : ℝ}
  (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c))
  (hcont : ContinuousOn w (Set.Ici c)) (hc : ∀ z, c ≤ ℓ z) (hpos : ∀ z, 0 < ℓ z)
  (hβ : 1 < β) (hC : 0 < C) (hr : 0 < r)
  (hscale : ∀ t, c ≤ t → ∀ q : ℝ, 0 < q → q ≤ r → c ≤ q * t →
    w (q * t) ≤ C * q ^ β * w t)

local notation "S" => skeleton hG w ℓ ρ χ
local notation "L" => totalLocalTime hG w ℓ ρ χ

include hw hm hcont hc hpos hβ hC hr hscale in
/-- Simultaneous comparison at jump times, on every path with finite range
and converging clock averages that satisfies the bound of Proposition 5.9. -/
theorem exists_localTime_ratio_of_finite_range (hχ : ∀ e k, 0 ≤ χ e k)
    (hdiv : ∀ e, ¬ BddAbove (Set.range fun n ↦ ∑ k ∈ range n, χ e k))
    (havg : ∀ e, Tendsto (fun m : ℕ ↦ (∑ k ∈ range m, χ e k) / m) atTop (𝓝 1))
    (hf : (Set.range fun n ↦ (S n).pos).Finite) {ε : ℝ} (hε : 0 < ε)
    (hadj : ∀ i, L i = ⊤ → ∀ᶠ n in atTop, ε * neighbourTime G i (S n) ≤ (S n).localTime i) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, ∀ i, L i = ⊤ → ∀ j, L j = ⊤ →
      a * (S n).localTime j ≤ (S n).localTime i := by
  let I := {i | L i = ⊤}
  have hI : I.Finite := hf.subset fun _ hi ↦
    (infinite_visits_of_totalLocalTime_eq_top hw hm hc hχ hi).nonempty
  have hne : I.Nonempty := exists_totalLocalTime_eq_top_of_finite_range hw hm hc hχ hdiv hf
  have hp (n i) : 0 < (S n).localTime i :=
    (hpos i).trans_le ((admissible_skeleton (hG := hG) (ρ := ρ) hw hc hχ n).2 i)
  have hsum (n : ℕ) {i j : V} (hij : G.Adj i j) :
      (S n).localTime j ≤ neighbourTime G i (S n) :=
    single_le_sum (f := fun z : G.neighborSet i ↦ (S n).localTime z)
      (fun z _ ↦ (hp n z).le) (mem_univ (⟨j, hij⟩ : G.neighborSet i))
  refine exists_ratio_of_partition hI hne (fun n ↦ (S n).localTime) (fun n i _ ↦ hp n i) ?_
  rintro U hsub hu ⟨y, hy, hyu⟩
  by_cases he : ∃ i ∈ U, ∃ j ∈ I \ U, G.Adj i j
  · obtain ⟨i, hi, j, hj, hij⟩ := he
    refine ⟨ε, hε, ?_⟩
    filter_upwards [hadj i (hsub hi)] with n hn
    exact ⟨i, hi, j, hj, (mul_le_mul_of_nonneg_left (hsum n hij) hε.le).trans hn⟩
  have hclosed (x) (hx : x ∈ U) (z) (hxz : G.Adj x z) (hz : L z = ⊤) : z ∈ U :=
    Classical.byContradiction fun h ↦ he ⟨x, hx, z, ⟨hz, h⟩, hxz⟩
  obtain ⟨B, hB, hmem, hbal⟩ := exists_balanced_cut_of_finite_range hw hm hc hχ hdiv hf hu
    (fun _ hx ↦ hsub hx) hclosed ⟨y, hyu, hy⟩
  have htop (e : G.Dart) (he : e ∈ B) : L e.fst = ⊤ := hsub ((hmem e).mp he).1
  have hfin (e : G.Dart) (he : e ∈ B) : L e.snd ≠ ⊤ := ((hmem e).mp he).2.1
  have hj (e : G.Dart) (he : e ∈ B) :
      Tendsto (fun n ↦ ((S n).jumps e : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop_of_monotone'
      (monotone_skeleton_jumps (hG := hG) (ρ := ρ) (w := w) (ℓ := ℓ) (χ := χ) e) (fun hb ↦
        totalLocalTime_ne_top_of_bddAbove_jumps hw hm hc hχ e hb (htop e he)))
  have hlim (e : G.Dart) (he : e ∈ B) : ∃ b : ℝ, 0 < b ∧ Tendsto
      (fun n ↦ ((S n).jumps e : ℝ) / (S n).localTime e.fst) atTop (𝓝 b) := by
    refine ⟨w (L e.snd).toReal, hw _ ?_, tendsto_jumps_div_localTime hw hm hcont hc hpos hχ e (havg e)
      (htop e he) (hfin e he)⟩
    exact (hc e.snd).trans <| (ENNReal.ofReal_le_iff_le_toReal (hfin e he)).mp
      (le_iSup (fun k ↦ ENNReal.ofReal ((S k).localTime e.snd)) 0)
  obtain ⟨a, ha, h⟩ := exists_comparable_boundary_times (s := B)
    (J := fun n e ↦ ((S n).jumps e : ℝ)) (R := fun n e ↦ ((S n).jumps e.symm : ℝ))
    (x := fun n e ↦ (S n).localTime e.fst) (y := fun n e ↦ neighbourTime G e.snd (S n))
    (d := fun e ↦ (G.degree e.snd : ℝ))
    hB hβ hr (fun e _ ↦ Nat.cast_pos.mpr e.adj.degree_pos_right)
    (fun _ _ ↦ Nat.cast_nonneg _) (fun _ _ ↦ Nat.cast_nonneg _)
    (fun n e ↦ hp n e.fst) (fun n e ↦ neighbourTime_pos (ρ := ρ) (hG := hG) hw hc hχ hpos e.snd n)
    hj hlim hbal (fun e he ↦ eventually_return_jumps_le (ρ := ρ) (hG := hG) hw hm hc hpos hχ havg hβ hC hr
      hscale e (htop e he) (hfin e he))
  refine ⟨a, ha, ?_⟩
  filter_upwards [h] with n hn
  obtain ⟨e, he, f, hf, hle⟩ := hn
  obtain ⟨z, hz, hzu, hez⟩ := ((hmem e).mp he).2.2
  exact ⟨f.fst, ((hmem f).mp hf).1, z, ⟨hz, hzu⟩,
    (mul_le_mul_of_nonneg_left (hsum n hez) ha.le).trans hle⟩

include hw hm hcont hc hpos hβ hC hr hscale in
/-- Proposition 5.11 and the linear lower bound in the proof of Theorem 5.8
(`paper/main.tex`, lines 2117–2136). Almost surely the ratio has positive
limit inferior for any two nonempty subsets of the vertices of infinite local
time, even when the subsets depend on time. In particular we can select the
smallest and largest clusters at each time. -/
theorem ae_cluster_comparison_and_linear_growth [Nontrivial V] (hconn : G.Connected)
    (hdeg : BddAbove (Set.range fun i ↦ G.degree i)) (hℓ : BddAbove (Set.range ℓ))
    (hint : IntegrableOn (fun t ↦ (w t)⁻¹) (Set.Ici c))
    (ρ : V) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : G.Dart → ℕ → Ω → ℝ) (hind : iIndepFun (fun q : G.Dart × ℕ ↦ χ q.1 q.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) :
    ∀ᵐ ω ∂P,
      let g := neighborSet_nonempty_of_connected hconn
      let X := fun e k ↦ χ e k ω
      let I := {i | totalLocalTime g w ℓ ρ X i = ⊤}
      let T := localTime g w ℓ ρ X
      (∀ U W : ℝ → Finset V,
        (∀ᶠ t in atTop, (U t : Set V) ⊆ I ∧ (U t).Nonempty) →
        (∀ᶠ t in atTop, (W t : Set V) ⊆ I ∧ (W t).Nonempty) →
        0 < liminf (fun t ↦ (∑ i ∈ U t, T i t) / (∑ j ∈ W t, T j t)) atTop) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ t in atTop, ∀ i ∈ I, a * t ≤ T i t := by
  obtain ⟨ε, hε, hadj⟩ := exists_neighbour_localTime_lower_bound hw hm hc hpos hβ hC hr
    hscale hconn hdeg hℓ ρ P χ hind hlaw
  have ht := ae_tendsto_skeleton_time_of_bounded_degree hconn hdeg hw hm hc hℓ ρ P χ hind hlaw
  obtain ⟨d, hd⟩ := hdeg
  obtain ⟨M, hM⟩ := hℓ
  have hfin := Provider.finite_range_of_bounds (d := d) (I := M) hconn
    (neighborSet_nonempty_of_connected hconn) (fun z ↦ hd (Set.mem_range_self z))
    hw hm hint hc (fun z ↦ hM (Set.mem_range_self z)) ρ P χ hind hlaw
  filter_upwards [hadj, ht, hfin, ae_clock_regular hconn P χ hind hlaw,
    ae_tendsto_clock_average hconn P χ hind hlaw] with ω hω htω hf hreg havg
  intro g X I T
  have hI : I.Finite := hf.subset fun _ hi ↦
    (infinite_visits_of_totalLocalTime_eq_top hw hm hc hreg.1 hi).nonempty
  have hne : I.Nonempty := exists_totalLocalTime_eq_top_of_finite_range hw hm hc hreg.1 hreg.2 hf
  have hpair := exists_localTime_ratio_of_finite_range hw hm hcont hc hpos hβ hC hr hscale
    hreg.1 hreg.2 havg hf hε (fun i hi ↦ (hω i hi).1)
  exact ⟨liminf_sum_ratio_pos hw hc hpos hreg.1 htω hI hne hpair,
    eventually_linear_of_finite_range hw hc hpos hreg.1 htω hf
      (eventually_sum_ratio_real hw hc hpos hreg.1 htω hI hne hpair)⟩

end NonlinearVRJP
