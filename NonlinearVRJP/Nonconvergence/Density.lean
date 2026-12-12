/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Events observed at two integer times

For the zero-drift case of Proposition 4.1 (`paper/main.tex`, lines
612–658), we apply convergence of conditional probabilities to the
observations at integer times. We use this argument only for events
described by countably many observations.
-/

public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace NonlinearVRJP

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

omit [IsFiniteMeasure P] in
private theorem ae_avoid_of_zero {A : Set Ω} (h : P A = 0) : ∀ᵐ ω ∂P, ω ∉ A :=
  ae_iff.mpr (by simpa using h)

/-- Given a terminal event of positive probability, we can choose an event
observable at a finite time on which the conditional error is small.
We can impose any observable restriction H that holds on E after N. -/
private theorem exists_observed_set (ℱ : Filtration ℕ mΩ) {E : Set Ω}
    (hE : MeasurableSet[⨆ n, ℱ n] E) (hp : P E ≠ 0) {H : ℕ → Set Ω}
    (hm : ∀ n, MeasurableSet[ℱ n] (H n)) (N : ℕ) (hH : ∀ n ≥ N, E ⊆ H n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n ≥ N, ∃ A : Set Ω, MeasurableSet[ℱ n] A ∧ A ⊆ H n ∧ 0 < P.real A ∧
      P.real (A \ E) < ε * P.real A := by
  have hle : (⨆ n, ℱ n) ≤ mΩ := iSup_le ℱ.le
  let f := Eᶜ.indicator (fun _ ↦ (1 : ℝ))
  have hf : Integrable f P := (integrable_const _).indicator (hle _ hE.compl)
  have hfm : StronglyMeasurable[⨆ n, ℱ n] f := stronglyMeasurable_const.indicator hE.compl
  let A := fun n ↦ H n ∩ {ω | P[f | ℱ n] ω < ε / 2}
  have ha (n : ℕ) : MeasurableSet[ℱ n] (A n) :=
    (hm n).inter (measurableSet_lt stronglyMeasurable_condExp.measurable measurable_const)
  have hx : ∃ n ≥ N, P (A n) ≠ 0 := by
    by_contra! h
    apply hp
    have hne : ∀ᵐ ω ∂P, ω ∉ E := by
      filter_upwards [hf.tendsto_ae_condExp (ℱ := ℱ) hfm,
        ae_all_iff.mpr (fun n ↦ ae_all_iff.mpr (fun hn ↦ ae_avoid_of_zero (h n hn)))]
        with ω hω hno
      intro he
      have he' : f ω = 0 := indicator_of_notMem (notMem_compl_iff.mpr he) _
      rw [he'] at hω
      obtain ⟨n, hn, hv⟩ := ((eventually_ge_atTop N).and
        (hω.eventually_lt_const (half_pos hε))).exists
      exact hno n hn ⟨hH n hn he, hv⟩
    simpa using ae_iff.mp hne
  obtain ⟨n, hn, hpos⟩ := hx
  have hp' : 0 < P.real (A n) := ENNReal.toReal_pos hpos (measure_ne_top _ _)
  refine ⟨n, hn, A n, ha n, inter_subset_left, hp', ?_⟩
  calc
    P.real (A n \ E) = ∫ ω in A n, f ω ∂P := by
      unfold f
      rw [setIntegral_indicator (hle _ hE.compl),
        setIntegral_one_eq_measureReal, sdiff_eq]
    _ = ∫ ω in A n, P[f | ℱ n] ω ∂P := (setIntegral_condExp (ℱ.le n) hf (ha n)).symm
    _ ≤ ∫ _ in A n, ε / 2 ∂P := setIntegral_mono_on integrable_condExp.integrableOn
      (integrable_const _).integrableOn (ℱ.le n _ (ha n)) (fun _ h ↦ h.2.le)
    _ = ε / 2 * P.real (A n) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ < _ := mul_lt_mul_of_pos_right (half_lt_self hε) hp'

private theorem exists_late_observation {A E : Set Ω} (hA : MeasurableSet A)
    {G : ℕ → Set Ω} (hm : ∀ k, MeasurableSet (G k))
    (he : ∀ ω ∈ E, ∀ᶠ k in atTop, ω ∈ G k) {b : ℝ}
    (hb : P.real (A \ E) < b) (n : ℕ) :
    ∃ k ≥ n, P.real (A \ G k) ≤ b := by
  let D := fun k ↦ A \ ⋂ j ≥ k, G j
  have hd (k : ℕ) : MeasurableSet (D k) :=
    hA.diff (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ hm j)
  have hanti : Antitone D :=
    fun i j hij _ h ↦ ⟨h.1, fun he ↦ h.2 (mem_iInter₂.mpr fun l hl ↦
      mem_iInter₂.mp he l (hij.trans hl))⟩
  have hsub : (⋂ k, D k) ⊆ A \ E := by
    intro ω hω
    refine ⟨(mem_iInter.mp hω 0).1, fun h ↦ ?_⟩
    obtain ⟨k, hk⟩ := eventually_atTop.1 (he ω h)
    exact (mem_iInter.mp hω k).2 (mem_iInter₂.mpr hk)
  have ht : Tendsto (fun k ↦ P.real (D k)) atTop (𝓝 (P.real (⋂ k, D k))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iInter_atTop (μ := P) (fun k ↦ (hd k).nullMeasurableSet)
        hanti ⟨0, measure_ne_top _ _⟩)
  obtain ⟨k, hk, hk'⟩ := ((eventually_ge_atTop n).and
    (ht.eventually_lt_const ((measureReal_mono hsub).trans_lt hb))).exists
  have hsub' : A \ G k ⊆ D k := fun _ h ↦ ⟨h.1, fun he ↦ h.2 (mem_iInter₂.mp he k le_rfl)⟩
  exact ⟨k, hk, (measureReal_mono hsub').trans hk'.le⟩

/-- If an error of size ε is unavoidable at every pair of observation
times, then the success events cannot persist on a set of positive
probability. The later time may depend on the earlier one. -/
theorem ae_not_eventually_of_observed_error (ℱ : Filtration ℕ mΩ)
    {H : ℕ → Set Ω} {G : ℕ → ℕ → Set Ω} (hH : ∀ n, MeasurableSet[ℱ n] (H n))
    (hG : ∀ n k, MeasurableSet[⨆ j, ℱ j] (G n k)) {ε : ℝ} (hε : 0 < ε)
    (herr : ∀ n k : ℕ, n ≤ k → ∀ A : Set Ω, MeasurableSet[ℱ n] A →
      A ⊆ H n → 0 < P.real A → P.real (A \ G n k) ≤ ε * P.real A → False) :
    ∀ᵐ ω ∂P, ¬ ∀ᶠ n in atTop, ω ∈ H n ∧ ∀ᶠ k in atTop, ω ∈ G n k := by
  let E := fun N ↦ ⋂ n ≥ N, H n ∩ (⋃ j : ℕ, ⋂ k ≥ j, G n k)
  have hE (N : ℕ) : MeasurableSet[⨆ n, ℱ n] (E N) := by
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact (le_iSup (fun j ↦ ℱ j) n _ (hH n)).inter
      (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun k ↦
        MeasurableSet.iInter fun _ ↦ hG n k)
  have hz (N : ℕ) : P (E N) = 0 := by
    by_contra hp
    obtain ⟨n, hn, A, hA, hs, ha, he⟩ := exists_observed_set ℱ (hE N) hp hH N
      (fun n hn _ h ↦ (mem_iInter₂.mp h n hn).1) hε
    have hle : (⨆ j, ℱ j) ≤ mΩ := iSup_le ℱ.le
    obtain ⟨k, hk, hv⟩ := exists_late_observation (ℱ.le n _ hA) (G := G n)
      (fun k ↦ hle _ (hG n k)) (fun ω h ↦ by
        obtain ⟨j, hj⟩ := mem_iUnion.mp (mem_iInter₂.mp h n hn).2
        exact eventually_atTop.2 ⟨j, mem_iInter₂.mp hj⟩) he n
    exact herr n k hk A hA hs ha hv
  filter_upwards [ae_all_iff.mpr (fun N ↦ ae_avoid_of_zero (hz N))] with ω hω
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  apply hω N
  refine mem_iInter₂.mpr fun n hn ↦ ⟨(hN n hn).1, ?_⟩
  obtain ⟨j, hj⟩ := eventually_atTop.mp (hN n hn).2
  exact mem_iUnion.mpr ⟨j, mem_iInter₂.mpr hj⟩

end NonlinearVRJP
