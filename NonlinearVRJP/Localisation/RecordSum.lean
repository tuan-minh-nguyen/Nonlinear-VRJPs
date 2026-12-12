/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Summing the estimates over edges and jump numbers

For Proposition 2.2 (`paper/main.tex`, lines 316–372), we sum a bound on each
oriented edge, then sum over all jump numbers. We truncate the jump times at
a deterministic time `T`, so that the sum of their increments is bounded by `T`.
-/

public section

open MeasureTheory SimpleGraph Set
open scoped ENNReal

namespace NonlinearVRJP

variable {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω}

open Classical in
private theorem lintegral_sum_position {X : Ω → V} {F : Ω → ℝ≥0∞}
    {D : Finset V} (hD : ∀ ω, X ω ∈ D)
    (hX : ∀ v, NullMeasurableSet {ω | X ω = v} P) (hF : AEMeasurable F P) :
    (∫⁻ ω, F ω ∂P) = ∑ v ∈ D, ∫⁻ ω, if X ω = v then F ω else 0 ∂P := by
  let f := fun v ω ↦ if X ω = v then F ω else 0
  have hf (v : V) (_ : v ∈ D) : AEMeasurable (f v) P := by
    refine (hF.indicator₀ (hX v)).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [indicator, mem_ofPred_eq, f]
  rw [← lintegral_finsetSum' D hf]
  refine lintegral_congr fun ω ↦ ?_
  simp [f, hD ω]

open Classical in
/-- We bound the integral of `F` by summing the estimates on the edges from
`X` to `Y`. Here `d` is an upper bound for the degree of each vertex. -/
theorem lintegral_le_degree_of_edge_le {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} {X Y : Ω → V} {F L : Ω → ℝ≥0∞}
    (hd : ∀ v, G.degree v ≤ d) (ha : ∀ ω, G.Adj (X ω) (Y ω))
    (hD : ∃ D : Finset V, ∀ ω, X ω ∈ D)
    (hX : ∀ v, NullMeasurableSet {ω | X ω = v} P)
    (hY : ∀ v, NullMeasurableSet {ω | Y ω = v} P)
    (hF : AEMeasurable F P) (hL : AEMeasurable L P)
    (he : ∀ v (j : G.neighborSet v),
      (∫⁻ ω, if X ω = v ∧ Y ω = j.val then F ω else 0 ∂P) ≤
        ∫⁻ ω, if X ω = v then L ω else 0 ∂P) :
    (∫⁻ ω, F ω ∂P) ≤ d * ∫⁻ ω, L ω ∂P := by
  obtain ⟨D, hD⟩ := hD
  rw [lintegral_sum_position hD hX hF, lintegral_sum_position hD hX hL, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  let f := fun (j : G.neighborSet v) ω ↦ if X ω = v ∧ Y ω = j.val then F ω else 0
  have hf (j : G.neighborSet v) (_ : j ∈ Finset.univ) : AEMeasurable (f j) P := by
    refine (hF.indicator₀ ((hX v).inter (hY j))).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [indicator, mem_inter_iff, mem_ofPred_eq, f]
  let I := ∫⁻ ω, if X ω = v then L ω else 0 ∂P
  calc
    _ = ∑ j : G.neighborSet v, ∫⁻ ω, f j ω ∂P := by
      rw [← lintegral_finsetSum' _ hf]
      refine lintegral_congr fun ω ↦ ?_
      by_cases hv : X ω = v
      · let k : G.neighborSet v := ⟨Y ω, hv ▸ ha ω⟩
        rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
        · simp [f, hv, k]
        · intro j _ hne
          have hy : Y ω ≠ j.val := fun h ↦ hne (Subtype.ext h.symm)
          simp [f, hy]
      · simp [f, hv]
    _ ≤ ∑ _ : G.neighborSet v, I := Finset.sum_le_sum fun j _ ↦ he v j
    _ ≤ d * I := by
      rw [Finset.sum_const, Finset.card_univ, G.card_neighborSet_eq_degree, nsmul_eq_mul]
      exact mul_le_mul_left (Nat.cast_le.mpr (hd v)) _

/-- If the mean of each nonnegative term is bounded by `d` times the mean
length of its holding interval before `T`, we obtain almost sure summability. -/
theorem ae_summable_of_lintegral_le_time [IsProbabilityMeasure P]
    {d : ℕ} {T : ℝ} {τ F : ℕ → Ω → ℝ}
    (hT : 0 ≤ T) (h₀ : ∀ᵐ ω ∂P, τ 0 ω = 0)
    (hm : ∀ᵐ ω ∂P, Monotone (fun n ↦ τ n ω))
    (hτ : ∀ n, AEMeasurable (τ n) P) (hF : ∀ n, AEMeasurable (F n) P)
    (hpos : ∀ᵐ ω ∂P, ∀ n, 0 ≤ F n ω)
    (he : ∀ n, (∫⁻ ω, ENNReal.ofReal (F n ω) ∂P) ≤
      (d : ℝ≥0∞) * ∫⁻ ω, ENNReal.ofReal (min (τ (n + 1) ω) T - min (τ n ω) T) ∂P) :
    ∀ᵐ ω ∂P, Summable (fun n ↦ F n ω) := by
  let U := fun n ω ↦ min (τ n ω) T
  let L := fun n ω ↦ ENNReal.ofReal (U (n + 1) ω - U n ω)
  have hU (n : ℕ) : AEMeasurable (U n) P := (hτ n).min aemeasurable_const
  have hL (n : ℕ) : AEMeasurable (L n) P := ((hU (n + 1)).sub (hU n)).ennreal_ofReal
  have hbound (N : ℕ) : (∑ n ∈ Finset.range N, ∫⁻ ω, L n ω ∂P) ≤ ENNReal.ofReal T := by
    rw [← lintegral_finsetSum' _ (fun n _ ↦ hL n)]
    refine le_trans (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal T) ?_) ?_
    · filter_upwards [h₀, hm] with ω hzero hmono
      have hinc (n : ℕ) (_ : n ∈ Finset.range N) : 0 ≤ U (n + 1) ω - U n ω :=
        sub_nonneg.mpr (min_le_min (hmono (Nat.le_succ n)) le_rfl)
      unfold L
      rw [← ENNReal.ofReal_sum_of_nonneg hinc, Finset.sum_range_sub (fun n ↦ U n ω)]
      apply ENNReal.ofReal_le_ofReal
      simp only [U, hzero, min_eq_left hT, sub_zero]
      exact min_le_right _ _
    · simp
  have hmeas (n : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal (F n ω)) P :=
    (hF n).ennreal_ofReal
  have hsum : (∫⁻ ω, ∑' n, ENNReal.ofReal (F n ω) ∂P) ≤ d * ENNReal.ofReal T := by
    rw [lintegral_tsum hmeas, ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N ↦ ?_
    refine (Finset.sum_le_sum (fun n (_ : n ∈ Finset.range N) ↦ he n)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_right (hbound N) _
  have hfin := ae_lt_top' (AEMeasurable.tsum hmeas)
    (hsum.trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top)).ne
  filter_upwards [hfin, hpos] with ω hω hp
  refine (ENNReal.summable_toReal (f := fun n ↦ ENNReal.ofReal (F n ω)) hω.ne).congr ?_
  exact fun n ↦ ENNReal.toReal_ofReal (hp n)

end NonlinearVRJP
