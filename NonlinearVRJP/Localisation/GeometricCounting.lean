/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Localisation.RangeCounting
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Geometric decay of probabilities of reaching large distance

For Theorem 3.1 (`paper/main.tex`, lines 379–388), we count the vertices
visited by jump N at distance at least 2k from the starting point. For a
successful confinement at distance at least 2k + 2, we must already have
visited a vertex at distance 2k. We compare the two counts and then let
N tend to infinity.
-/

public section

open Set MeasureTheory Filter Topology

namespace NonlinearVRJP

variable {V Ω : Type*} [MeasurableSpace Ω]

private lemma exists_eq_level_of_le {f : ℕ → ℕ} (hf : f 0 = 0)
    (hstep : ∀ n, f (n+1) ≤ f n + 1) {n k : ℕ} (hn : k ≤ f n) :
    ∃ m ≤ n, f m = k := by
  induction n with
  | zero => exact ⟨0, le_rfl, by omega⟩
  | succ n ih =>
    by_cases h : k ≤ f n
    · obtain ⟨m, hm, he⟩ := ih h
      exact ⟨m, hm.trans (Nat.le_succ n), he⟩
    · exact ⟨n+1, le_rfl, by have := hstep n; omega⟩

private lemma sum_prob_le_on_event {P : Measure Ω} [IsProbabilityMeasure P]
    (S : Finset V) (A : V → Set Ω) {b : ℕ} {B : Set Ω}
    (hm : ∀ v ∈ S, NullMeasurableSet (A v) P)
    (hB : NullMeasurableSet B P) (hs : ∀ v ∈ S, A v ≤ᵐ[P] B)
    (hc : ∀ᵐ ω ∂P, ∀ T : Finset V, T ⊆ S → (∀ v ∈ T, ω ∈ A v) → T.card ≤ b) :
    ∑ v ∈ S, P.real (A v) ≤ b * P.real B := by
  classical
  let f := fun v ↦ (A v).indicator (fun _ ↦ (1 : ℝ))
  have hi (v : V) (hv : v ∈ S) : Integrable (f v) P :=
    (integrable_const _).indicator₀ (hm v hv)
  have hs' : ∀ᵐ ω ∂P, ∀ v ∈ S, ω ∈ A v → ω ∈ B :=
    (eventually_all_finset S).mpr hs
  calc
    _ = ∫ ω, ∑ v ∈ S, f v ω ∂P := by
      rw [integral_finsetSum S hi]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      simp only [f, integral_indicator₀ (hm v hv), setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ ∫ ω, B.indicator (fun _ ↦ (b : ℝ)) ω ∂P := by
      refine integral_mono_ae (integrable_finsetSum S hi)
        ((integrable_const _).indicator₀ hB) ?_
      filter_upwards [hc, hs'] with ω hω hω'
      by_cases h : ω ∈ B
      · rw [indicator_of_mem h]
        have he := hω (S.filter fun v ↦ ω ∈ A v) (Finset.filter_subset _ _)
          (fun v hv ↦ (Finset.mem_filter.mp hv).2)
        simp only [f, Set.indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast he
      · rw [indicator_of_notMem h]
        exact le_of_eq (Finset.sum_eq_zero fun v hv ↦
          indicator_of_notMem (mt (hω' v hv) h) _)
    _ = _ := by rw [integral_indicator₀ hB, setIntegral_const, smul_eq_mul, mul_comm]

private lemma sum_visit_le_of_counting {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → ℕ → V} {ρ : V} {good success : V → ℕ → Set Ω}
    {bad : V → Set Ω} {R : V → V → Prop} {b : ℕ} {δ p : ℝ} {N : ℕ}
    (hδ : 0 ≤ δ) (hp : 0 < p)
    (hR : ∀ y (S : Finset V), (∀ v ∈ S, R v y) → S.card ≤ b)
    (hcover : ∀ v, v ≠ ρ → ∀ N, ∀ᵐ ω ∂P, ω ∈ visitedBy x v N →
      ω ∈ good v N ∨ ∃ y, R v y ∧ ω ∈ visitedBy x y N ∩ bad y)
    (hbad : ∀ y N, P.real (visitedBy x y N ∩ bad y) ≤ δ * P.real (visitedBy x y N))
    (hsuc : ∀ v, v ≠ ρ → ∀ N, p * P.real (good v N) ≤ P.real (success v N))
    (hmeas : ∀ v, v ≠ ρ → ∀ N, NullMeasurableSet (success v N) P)
    (hcard : ∀ N, ∀ᵐ ω ∂P, ∀ S : Finset V,
      (∀ v ∈ S, v ≠ ρ ∧ ω ∈ success v N) → S.card ≤ b)
    {S U : Finset V} (hne : ∀ v ∈ S, v ≠ ρ)
    (hu : ∀ v ∈ S, ∀ᵐ ω ∂P, ∀ n ≤ N, R v (x ω n) → x ω n ∈ U)
    {B : Set Ω} (hB : NullMeasurableSet B P) (hs : ∀ v ∈ S, success v N ≤ᵐ[P] B) :
    ∑ v ∈ S, P.real (visitedBy x v N) ≤
      b / p * P.real B + b * δ * ∑ y ∈ U, P.real (visitedBy x y N) := by
  classical
  let H := fun v ↦ P.real (visitedBy x v N)
  have hgood : ∑ v ∈ S, P.real (good v N) ≤ b / p * P.real B := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm, Finset.mul_sum]
    refine (Finset.sum_le_sum fun v hv ↦ hsuc v (hne v hv) N).trans ?_
    refine sum_prob_le_on_event S (fun v ↦ success v N)
      (fun v hv ↦ hmeas v (hne v hv) N) hB hs ?_
    filter_upwards [hcard N] with ω hω
    exact fun T hT hmem ↦ hω T fun v hv ↦ ⟨hne v (hT hv), hmem v hv⟩
  have hvisit (v : V) (hv : v ∈ S) :
      H v ≤ P.real (good v N) + ∑ y ∈ U with R v y, δ * H y := by
    let E (y : V) := visitedBy x y N ∩ bad y
    let J := U.filter (R v)
    have hsub : visitedBy x v N ≤ᵐ[P] good v N ∪ ⋃ y ∈ J, E y := by
      filter_upwards [hcover v (hne v hv) N, hu v hv] with ω hω hωU
      intro h
      rcases hω h with hg | ⟨y, hy, hE⟩
      · exact Or.inl hg
      obtain ⟨n, hn, he⟩ := hE.1
      have hyU : y ∈ U := by rw [← he]; exact hωU n hn (he.symm ▸ hy)
      exact Or.inr (mem_iUnion₂.mpr ⟨y, Finset.mem_filter.mpr ⟨hyU, hy⟩, hE⟩)
    refine (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub)).trans ?_
    refine (measureReal_union_le _ _).trans (add_le_add le_rfl ?_)
    exact (measureReal_biUnion_finset_le J E).trans (Finset.sum_le_sum fun y _ ↦ hbad y N)
  have hsum := Finset.sum_le_sum hvisit
  rw [Finset.sum_add_distrib] at hsum
  refine hsum.trans (add_le_add hgood ?_)
  rw [mul_assoc, Finset.mul_sum U _ δ]
  exact sum_related_le U S R hR (fun y ↦ δ * H y)
    (fun _ ↦ mul_nonneg hδ measureReal_nonneg)

/-- A geometric estimate for a path whose level starts at zero and increases by
at most one at each step. We count confinement events with centres of level at
least 2k+2 only on paths which have already reached level 2k. -/
theorem geometric_tail_of_counting (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω → ℕ → V) (ρ : V) (good success : V → ℕ → Set Ω)
    (bad : V → Set Ω) (R : V → V → Prop) (r : V → ℕ) {b : ℕ} {δ p : ℝ}
    (hδ : 0 ≤ δ) (hb : (b : ℝ) * δ < 1) (hp : 0 < p)
    (hD : ∀ N : ℕ, ∃ D : Finset V, ∀ᵐ ω ∂P, ∀ n ≤ N, x ω n ∈ D)
    (hR : ∀ y (S : Finset V), (∀ v ∈ S, R v y) → S.card ≤ b)
    (hcover : ∀ v, v ≠ ρ → ∀ N, ∀ᵐ ω ∂P, ω ∈ visitedBy x v N →
      ω ∈ good v N ∨ ∃ y, R v y ∧ ω ∈ visitedBy x y N ∩ bad y)
    (hbad : ∀ y N, P.real (visitedBy x y N ∩ bad y) ≤ δ * P.real (visitedBy x y N))
    (hsuc : ∀ v, v ≠ ρ → ∀ N, p * P.real (good v N) ≤ P.real (success v N))
    (hmeas : ∀ v, v ≠ ρ → ∀ N, NullMeasurableSet (success v N) P)
    (hcard : ∀ N, ∀ᵐ ω ∂P, ∀ S : Finset V,
      (∀ v ∈ S, v ≠ ρ ∧ ω ∈ success v N) → S.card ≤ b)
    (hr : r ρ = 0) (hnear : ∀ v y, R v y → r v ≤ r y + 2)
    (hstart : ∀ ω, x ω 0 = ρ) (hstep : ∀ ω n, r (x ω (n+1)) ≤ r (x ω n) + 1)
    (hvis : ∀ v N, NullMeasurableSet (visitedBy x v N) P)
    (hreach : ∀ v N, ∀ᵐ ω ∂P, ω ∈ success v N → ∃ n ≤ N, r v ≤ r (x ω n) + 1) :
    ∃ C > (0 : ℝ), ∃ θ ∈ Ioo (0 : ℝ) 1, ∀ k : ℕ,
      P.real {ω | ∃ n, 2 * k ≤ r (x ω n)} ≤ C * θ ^ k := by
  classical
  let a := (b : ℝ) / p
  let d := (b : ℝ) * δ
  have ha : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hp.le
  have hd : 0 ≤ d := mul_nonneg (Nat.cast_nonneg _) hδ
  have hd' : d < 1 := hb
  let C := (1 + a) / (1 - d)
  let θ := (1 + a + d) / (2 + a)
  have hc : 0 < C := div_pos (by positivity) (sub_pos.mpr hd')
  have ht : 0 < θ := by unfold θ; positivity
  have ht' : θ < 1 := (div_lt_one (by positivity : 0 < 2 + a)).mpr (by linarith)
  refine ⟨C, hc, θ, ⟨ht, ht'⟩, ?_⟩
  intro k
  let A (N : ℕ) := {ω | ∃ n ≤ N, 2 * k ≤ r (x ω n)}
  have hN (N : ℕ) : P.real (A N) ≤ C * θ ^ k := by
    obtain ⟨D₀, hD₀⟩ := hD N
    let D := insert ρ D₀
    have hD' : ∀ᵐ ω ∂P, ∀ n ≤ N, x ω n ∈ D :=
      hD₀.mono fun ω hω n hn ↦ Finset.mem_insert_of_mem (hω n hn)
    let S (j : ℕ) := D.filter (fun v ↦ 2 * j ≤ r v)
    let H := fun v ↦ P.real (visitedBy x v N)
    let L (j : ℕ) := ∑ v ∈ S j, H v
    have hbase : L 0 ≤ C := by
      have h0 : S 0 = D := by simp [S]
      have hne (v : V) (hv : v ∈ D.erase ρ) := (Finset.mem_erase.mp hv).1
      have hsum : (∑ v ∈ D.erase ρ, H v) ≤ a * P.real univ + d * ∑ v ∈ D, H v := by
        refine sum_visit_le_of_counting hδ hp hR hcover hbad hsuc hmeas hcard hne
          (fun _ _ ↦ hD'.mono fun _ hω n hn _ ↦ hω n hn)
          MeasurableSet.univ.nullMeasurableSet ?_
        exact fun _ _ ↦ ae_of_all _ fun _ _ ↦ mem_univ _
      rw [probReal_univ, mul_one] at hsum
      have hroot : H ρ ≤ 1 := measureReal_le_one
      have he := D.add_sum_erase H (show ρ ∈ D from Finset.mem_insert_self _ _)
      unfold L C
      rw [h0, le_div_iff₀ (sub_pos.mpr hd')]
      linarith only [hsum, hroot, he]
    have hdec (j : ℕ) : L (j+1) ≤ θ * L j := by
      let J := S j \ S (j+1)
      let B := ⋃ v ∈ J, visitedBy x v N
      have hm : NullMeasurableSet B P :=
        NullMeasurableSet.biUnion J.countable_toSet (fun v _ ↦ hvis v N)
      have hsub : S (j+1) ⊆ S j := by
        intro v hv
        obtain ⟨hmem, hrv⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨hmem, by omega⟩
      have hB : P.real B ≤ L j - L (j+1) := by
        refine (measureReal_biUnion_finset_le J (fun v ↦ visitedBy x v N)).trans ?_
        rw [le_sub_iff_add_le]
        exact le_of_eq (Finset.sum_sdiff hsub)
      have hne (v : V) (hv : v ∈ S (j+1)) : v ≠ ρ := by
        have hv' := (Finset.mem_filter.mp hv).2
        intro he
        rw [he, hr] at hv'
        omega
      have hu (v : V) (hv : v ∈ S (j+1)) :
          ∀ᵐ ω ∂P, ∀ n ≤ N, R v (x ω n) → x ω n ∈ S j := by
        have hv' := (Finset.mem_filter.mp hv).2
        filter_upwards [hD'] with ω hω n hn hr'
        have := hnear _ _ hr'
        exact Finset.mem_filter.mpr ⟨hω n hn, by omega⟩
      have hs (v : V) (hv : v ∈ S (j+1)) : success v N ≤ᵐ[P] B := by
        have hv' := (Finset.mem_filter.mp hv).2
        filter_upwards [hD', hreach v N] with ω hω hω' h
        obtain ⟨n, hn, hn'⟩ := hω' h
        have hx : r (x ω 0) = 0 := by rw [hstart, hr]
        obtain ⟨m, hmn, he⟩ := exists_eq_level_of_le (f := fun i ↦ r (x ω i))
          hx (hstep ω) (k := 2*j) (n := n) (by omega)
        have hmem : x ω m ∈ J := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
            ⟨hω m (hmn.trans hn), he.ge⟩, ?_⟩
          intro hm'
          have := (Finset.mem_filter.mp hm').2
          omega
        exact mem_iUnion₂.mpr ⟨x ω m, hmem, m, hmn.trans hn, rfl⟩
      have hrec : L (j+1) ≤ a * (L j - L (j+1)) + d * L j :=
        (sum_visit_le_of_counting hδ hp hR hcover hbad hsuc hmeas hcard hne hu hm hs).trans
          (add_le_add (mul_le_mul_of_nonneg_left hB ha) le_rfl)
      have hle : L (j+1) ≤ L j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ measureReal_nonneg)
      unfold θ
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2 + a)]
      linarith only [hrec, hle]
    have htail : L k ≤ C * θ ^ k := by
      clear A
      induction k with
      | zero => simpa using hbase
      | succ j ih =>
        refine (hdec j).trans ((mul_le_mul_of_nonneg_left ih ht.le).trans_eq ?_)
        rw [pow_succ]
        ring
    have hsub : A N ≤ᵐ[P] ⋃ v ∈ S k, visitedBy x v N := by
      filter_upwards [hD'] with ω hω h
      obtain ⟨n, hn, hr'⟩ := h
      exact mem_iUnion₂.mpr ⟨x ω n, Finset.mem_filter.mpr ⟨hω n hn, hr'⟩, n, hn, rfl⟩
    exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub)).trans
      ((measureReal_biUnion_finset_le (S k) (fun v ↦ visitedBy x v N)).trans htail)
  have hm : Monotone A := by
    rintro N M hNM ω ⟨n, hn, h⟩
    exact ⟨n, hn.trans hNM, h⟩
  have he : {ω | ∃ n, 2 * k ≤ r (x ω n)} = ⋃ N, A N := by
    ext ω
    exact ⟨fun ⟨n, hn⟩ ↦ mem_iUnion.mpr ⟨n, n, le_rfl, hn⟩,
      fun h ↦ by obtain ⟨_, n, _, hn⟩ := mem_iUnion.mp h; exact ⟨n, hn⟩⟩
  rw [he]
  exact le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top P _)).comp
    (tendsto_measure_iUnion_atTop (μ := P) hm)) (Eventually.of_forall hN)

end NonlinearVRJP
