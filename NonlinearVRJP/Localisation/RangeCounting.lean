/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Counting visited vertices

For the finite range assertion of `paper/main.tex`, lines 136–139, we give a
counting argument in place of the cut-set argument starting at line 537.

We sum the probabilities of visits before a fixed jump number. Apart from the
starting vertex, we count either a good visit or a visit to a related vertex
where a bad event occurs. We bound the contribution of the first kind by
counting the possible centres of confinement. We bound the second contribution
by a fraction of the original sum. Finally we apply the first Borel–Cantelli lemma.
-/

public section

open Filter MeasureTheory Set Topology

namespace NonlinearVRJP

variable {V Ω : Type*} [MeasurableSpace Ω]

/-- We visit `v` by jump number `N`, counting the initial position as jump number zero. -/
abbrev visitedBy (x : Ω → ℕ → V) (v : V) (N : ℕ) : Set Ω :=
  {ω | ∃ n ≤ N, x ω n = v}

private theorem sum_prob_le_of_multiplicity {P : Measure Ω} [IsProbabilityMeasure P]
    (S : Finset V) (A : V → Set Ω) {b : ℕ}
    (hm : ∀ v ∈ S, NullMeasurableSet (A v) P)
    (hc : ∀ᵐ ω ∂P, ∀ T : Finset V, T ⊆ S → (∀ v ∈ T, ω ∈ A v) → T.card ≤ b) :
    ∑ v ∈ S, P.real (A v) ≤ b := by
  classical
  let f (v : V) := (A v).indicator (fun _ ↦ (1 : ℝ))
  have hi (v : V) (hv : v ∈ S) : Integrable (f v) P :=
    (integrable_const _).indicator₀ (hm v hv)
  calc
    ∑ v ∈ S, P.real (A v) = ∑ v ∈ S, ∫ ω, f v ω ∂P := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      simp only [f, integral_indicator₀ (hm v hv), setIntegral_const, smul_eq_mul, mul_one]
    _ = ∫ ω, ∑ v ∈ S, f v ω ∂P := (integral_finsetSum S hi).symm
    _ ≤ ∫ _ : Ω, (b : ℝ) ∂P := by
      refine integral_mono_ae (integrable_finsetSum S hi) (integrable_const _) ?_
      filter_upwards [hc] with ω hω
      have h := hω (S.filter fun v ↦ ω ∈ A v) (Finset.filter_subset _ _)
        (fun v hv ↦ (Finset.mem_filter.mp hv).2)
      simp only [f, Set.indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      exact_mod_cast h
    _ = b := by simp

private theorem sum_related_le (D S : Finset V) (R : V → V → Prop) [DecidableRel R]
    {b : ℕ} (hR : ∀ y (T : Finset V), (∀ v ∈ T, R v y) → T.card ≤ b)
    (f : V → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (∑ v ∈ S, ∑ y ∈ D with R v y, f y) ≤ b * ∑ y ∈ D, f y := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hf y)
  exact_mod_cast hR y _ (fun v hv ↦ (Finset.mem_filter.mp hv).2)

/-- A uniform bound on the sum of the visit probabilities suffices for almost sure
finiteness of the range. We need no measurability assumption on the path. -/
theorem finite_range_of_sum_prob_le [Countable V] (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω → ℕ → V) {C : ℝ}
    (h : ∀ N (S : Finset V), ∑ v ∈ S, P.real (visitedBy x v N) ≤ C) :
    ∀ᵐ ω ∂P, (Set.range (x ω)).Finite := by
  let A (v : V) := ⋃ N, visitedBy x v N
  have hlim (v : V) : Tendsto (fun N ↦ P.real (visitedBy x v N)) atTop (𝓝 (P.real (A v))) := by
    have hm : Monotone (visitedBy x v) := by
      rintro N M hNM ω ⟨n, hn, he⟩
      exact ⟨n, hn.trans hNM, he⟩
    exact (ENNReal.tendsto_toReal (measure_ne_top P (A v))).comp
      (tendsto_measure_iUnion_atTop (μ := P) hm)
  have hs : Summable (fun v ↦ P.real (A v)) := by
    refine summable_of_sum_le (c := C) (fun _ ↦ measureReal_nonneg) fun S ↦ ?_
    exact le_of_tendsto (tendsto_finsetSum S fun v _ ↦ hlim v)
      (Eventually.of_forall fun N ↦ h N S)
  have hfin : ∑' v, P (A v) ≠ ⊤ := by
    simpa only [ofReal_measureReal (measure_ne_top P _)] using hs.tsum_ofReal_ne_top
  filter_upwards [ae_finite_setOfPred_mem hfin] with ω hω
  apply hω.subset
  rintro _ ⟨n, rfl⟩
  exact mem_iUnion.mpr ⟨n, n, le_rfl, rfl⟩

/-- Suppose that, away from the initial vertex `ρ`, every visit by time `N` is good
or there is a visited vertex `y` related by `R` at which `bad y` occurs. For each
vertex other than `ρ`, the success probability is at least `p` times the outer
probability of a good visit. At most `b` such vertices can succeed on the same
path, and at most `b` vertices are related to any given `y`. We assume that the
outer probability of visiting `y` and having `bad y` occur is at most `δ` times
the outer probability of visiting `y`. For `b δ < 1`, we visit only finitely many
vertices almost surely. -/
theorem finite_range_of_counting [Countable V] (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω → ℕ → V) (ρ : V) (good success : V → ℕ → Set Ω)
    (bad : V → Set Ω) (R : V → V → Prop) {b : ℕ} {δ p : ℝ}
    (hδ : 0 ≤ δ) (hb : (b : ℝ) * δ < 1) (hp : 0 < p)
    (hD : ∀ N : ℕ, ∃ D : Finset V, ∀ᵐ ω ∂P, ∀ n ≤ N, x ω n ∈ D)
    (hR : ∀ y (S : Finset V), (∀ v ∈ S, R v y) → S.card ≤ b)
    (hcover : ∀ v, v ≠ ρ → ∀ N, ∀ᵐ ω ∂P, ω ∈ visitedBy x v N →
      ω ∈ good v N ∨ ∃ y, R v y ∧ ω ∈ visitedBy x y N ∩ bad y)
    (hbad : ∀ y N, P.real (visitedBy x y N ∩ bad y) ≤ δ * P.real (visitedBy x y N))
    (hsuc : ∀ v, v ≠ ρ → ∀ N, p * P.real (good v N) ≤ P.real (success v N))
    (hmeas : ∀ v, v ≠ ρ → ∀ N, NullMeasurableSet (success v N) P)
    (hcard : ∀ N, ∀ᵐ ω ∂P, ∀ S : Finset V,
      (∀ v ∈ S, v ≠ ρ ∧ ω ∈ success v N) → S.card ≤ b) :
    ∀ᵐ ω ∂P, (Set.range (x ω)).Finite := by
  classical
  apply finite_range_of_sum_prob_le P x (C := (1 + b / p) / (1 - b * δ))
  intro N S
  obtain ⟨D₀, hD₀⟩ := hD N
  let D := insert ρ (D₀ ∪ S)
  let T := D.erase ρ
  let H (v : V) := P.real (visitedBy x v N)
  have hρ : ρ ∈ D := Finset.mem_insert_self _ _
  have hT (v : V) (hv : v ∈ T) : v ≠ ρ := (Finset.mem_erase.mp hv).1
  have hgood : ∑ v ∈ T, P.real (good v N) ≤ b / p := by
    rw [le_div_iff₀ hp, mul_comm, Finset.mul_sum]
    refine (Finset.sum_le_sum fun v hv ↦ hsuc v (hT v hv) N).trans ?_
    refine sum_prob_le_of_multiplicity T (fun v ↦ success v N)
      (fun v hv ↦ hmeas v (hT v hv) N) ?_
    filter_upwards [hcard N] with ω hω
    exact fun U hU hmem ↦ hω U fun v hv ↦ ⟨hT v (hU hv), hmem v hv⟩
  have hvisit (v : V) (hv : v ∈ T) :
      H v ≤ P.real (good v N) + ∑ y ∈ D with R v y, δ * H y := by
    let E (y : V) := visitedBy x y N ∩ bad y
    let J := D.filter (R v)
    have hsub : visitedBy x v N ≤ᵐ[P] good v N ∪ ⋃ y ∈ J, E y := by
      filter_upwards [hcover v (hT v hv) N, hD₀] with ω hω hωD
      intro h
      rcases hω h with hgood | ⟨y, hy, hE⟩
      · exact Or.inl hgood
      obtain ⟨n, hn, he⟩ := hE.1
      have hyD : y ∈ D₀ := he ▸ hωD n hn
      have hyJ : y ∈ J := Finset.mem_filter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ hyD), hy⟩
      exact Or.inr (mem_iUnion₂.mpr ⟨y, hyJ, hE⟩)
    refine (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub)).trans ?_
    refine (measureReal_union_le _ _).trans (add_le_add le_rfl ?_)
    exact (measureReal_biUnion_finset_le J E).trans (Finset.sum_le_sum fun y _ ↦ hbad y N)
  have hbadSum : (∑ v ∈ T, ∑ y ∈ D with R v y, δ * H y) ≤ b * δ * ∑ y ∈ D, H y := by
    rw [mul_assoc, Finset.mul_sum D H δ]
    exact sum_related_le D T R hR (fun y ↦ δ * H y)
      (fun _ ↦ mul_nonneg hδ measureReal_nonneg)
  have htotal : ∑ y ∈ D, H y ≤ 1 + (b / p + b * δ * ∑ y ∈ D, H y) := by
    have hsum := Finset.sum_le_sum hvisit
    rw [Finset.sum_add_distrib] at hsum
    calc
      ∑ y ∈ D, H y = H ρ + ∑ v ∈ T, H v := (D.add_sum_erase H hρ).symm
      _ ≤ _ := add_le_add measureReal_le_one (hsum.trans (add_le_add hgood hbadSum))
  have hSD : S ⊆ D := fun v hv ↦ Finset.mem_insert_of_mem (Finset.mem_union_right _ hv)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hSD fun _ _ _ ↦ measureReal_nonneg).trans ?_
  rw [le_div_iff₀ (sub_pos.mpr hb)]
  change (∑ y ∈ D, H y) * (1 - b * δ) ≤ _
  linarith

end NonlinearVRJP
