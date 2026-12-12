/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.ClockLaw
public import NonlinearVRJP.Construction.Measurability
import NonlinearVRJP.Localisation.EntryPath
import NonlinearVRJP.Localisation.FirstHit
import NonlinearVRJP.Localisation.FirstStarCover
import NonlinearVRJP.Localisation.VisitCount
import NonlinearVRJP.Localisation.GeometricCounting
import NonlinearVRJP.Localisation.TrapPath
import NonlinearVRJP.Localisation.TrapProbability
public import NonlinearVRJP.Analysis.FiniteRange
public import NonlinearVRJP.Construction.Occupation
import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Geometric decay of hitting probabilities

For Theorem 3.1 (`paper/main.tex`, lines 379–387), we compare the expected numbers
of visited vertices at distances at least 2k and 2k+2. At first entry to the
ball of radius one about z we inspect the local times within distance two. We
apply the confinement estimate when these local times are bounded. Otherwise,
we charge the visit to a nearby vertex with a large first clock.

We first prove the bound up to a multiplicative constant. Using the positive
probability of staying within distance one of the initial vertex, we then
obtain the estimate for every k.
-/

public section

noncomputable section

open SimpleGraph MeasureTheory ProbabilityTheory Filter

namespace NonlinearVRJP.Provider

universe u v

variable {V : Type v} {G : SimpleGraph V} [G.LocallyFinite]

/-- Geometric decay for the probability of reaching distance at least 2k. -/
theorem geometric_distance_of_bounds (hconn : G.Connected) (hG : ∀ z, (G.neighborSet z).Nonempty)
    {d : ℕ} (hd : ∀ z, G.degree z ≤ d) {ℓ : V → ℝ} {w : ℝ → ℝ} {c I : ℝ}
    (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c))
    (hint : IntegrableOn (fun t ↦ (w t)⁻¹) (Set.Ici c))
    (hc : ∀ z, c ≤ ℓ z) (hI : ∀ z, ℓ z ≤ I)
    (ρ : V) {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : G.Dart → ℕ → Ω → ℝ) (hind : iIndepFun (fun q : G.Dart × ℕ ↦ χ q.1 q.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) :
    ∃ C > (0 : ℝ), ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ,
      P.real {ω | ∃ n, 2 * k ≤ G.dist ρ
        (skeleton hG w ℓ ρ (fun e j ↦ χ e j ω) n).pos} ≤ C * θ ^ k := by
  classical
  have : Countable V := countable_of_connected hconn
  let b := (d + 1) ^ 2
  let A : ℝ := b * (d : ℝ)
  have hA : 0 ≤ A := by unfold A; positivity
  have hδ : (b : ℝ) * (d * Real.exp (-A)) < 1 := by
    rw [← mul_assoc, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact lt_of_lt_of_le (lt_add_one A) (Real.add_one_le_exp A)
  let M := I + A / w c
  have hcM : c ≤ M := ((hc ρ).trans (hI ρ)).trans
    (le_add_of_nonneg_right (div_nonneg hA (hw c le_rfl).le))
  obtain ⟨K, p, hp, -, hprob⟩ := exists_entryEvent_probability.{u,v} hw hm hint hcM d
  let S := fun ω ↦ skeleton hG w ℓ ρ (fun e k ↦ χ e k ω)
  let x := fun ω n ↦ (S ω n).pos
  let good (z : V) (N : ℕ) := {ω | ∃ n ≤ N, (x ω n = z ∨ G.Adj z (x ω n)) ∧
    (∀ i < n, x ω i ≠ z ∧ ¬ G.Adj z (x ω i)) ∧
    ∀ y, G.dist z y ≤ 2 → (S ω n).localTime y ≤ M}
  let success (z : V) (N : ℕ) :=
    {ω | ∀ᶠ n in atTop, G.dist z (x ω n) ≤ 1} ∩ {ω | ∃ n ≤ N, G.dist z (x ω n) ≤ 1}
  have hme := fun e k ↦ (hlaw e k).aemeasurable
  have hnn := (ae_clock_regular hconn P χ hind hlaw).mono (fun _ hω ↦ hω.1)
  have hne (z u : V) (h : G.dist z u ≤ 1) : G.dist ρ z ≤ G.dist ρ u + 1 := by
    refine (hconn.dist_triangle (v := u)).trans (Nat.add_le_add_left ?_ _)
    rwa [G.dist_comm]
  refine geometric_tail_of_counting P x ρ good success (badVertex χ A)
    (fun z y ↦ G.dist z y ≤ 2) (G.dist ρ)
    (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) hδ hp ?_
    (card_le_of_dist_le_two hconn hd) ?_ ?_ ?_ ?_ ?_ (by simp) ?_ (fun _ ↦ rfl) ?_ ?_ ?_
  · intro N
    obtain ⟨D, hD⟩ := exists_finset_of_adj_paths (ρ := ρ) hconn x (fun _ ↦ rfl)
      (fun ω ↦ adj_skeleton_pos_succ hG w ℓ ρ (fun e k ↦ χ e k ω)) N
    exact ⟨D, ae_of_all P hD⟩

  · intro z _ N
    filter_upwards [hnn] with ω hω
    exact first_star_cover (hG := hG) (ρ := ρ) hconn hw hm hc hω hI hA z N
  · intro y N
    obtain ⟨B, hB, he⟩ := exists_measurable_visit hG ρ hw hm hc hme hnn y N
    exact prob_inter_badVertex_le hd A hA y hind hlaw hB he
  · intro z _ N
    obtain ⟨B, hB, he⟩ := exists_measurable_first_star hG ρ hw hm hc hme hnn z N M
    change B =ᵐ[P] good z N at he
    rw [← measureReal_congr he, mul_comm]
    refine (mul_le_mul_of_nonneg_left (hprob hd z P χ hind hlaw) measureReal_nonneg).trans ?_
    rw [← prob_inter_entryEvent w c M K z hind hme hB, Measure.real, Measure.real]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hnn, he] with ω hω heq
    rintro ⟨h₁, h₂⟩
    have hh : ω ∈ good z N := heq.mp h₁
    obtain ⟨n, hn, hpos, hprev, hL⟩ := hh
    refine ⟨confinement_of_entryEvent (hG := hG) (ρ := ρ) hw hm hc hω h₂ hpos hprev hL,
      n, hn, ?_⟩
    rcases hpos with he | ha
    · simp [he]
    · exact (dist_eq_one_iff_adj.mpr ha).le
  · intro z _ N
    have hdist (n : ℕ) : NullMeasurableSet {ω | G.dist z (x ω n) ≤ 1} P :=
      nullMeasurableSet_skeleton_pos hG ρ hw hm hc hme hnn n {y | G.dist z y ≤ 1}
    refine NullMeasurableSet.inter ?_ ?_
    · simp only [eventually_atTop, Set.ofPred_exists, Set.ofPred_forall]
      exact NullMeasurableSet.iUnion fun _ ↦ NullMeasurableSet.iInter fun n ↦
        NullMeasurableSet.iInter fun _ ↦ hdist n
    · simp only [Set.ofPred_exists]
      refine NullMeasurableSet.iUnion fun n ↦ ?_
      by_cases hn : n ≤ N
      · simpa only [hn, true_and] using hdist n
      · simp [hn]
  · intro N
    exact ae_of_all P fun ω T hT ↦
      card_le_of_eventually_dist_le_one hconn hd (x ω) T fun z hz ↦ (hT z hz).2.1
  · intro z y h
    refine (hconn.dist_triangle (v := y)).trans (Nat.add_le_add_left ?_ _)
    rwa [G.dist_comm]
  · intro ω n
    exact hne _ _ (dist_eq_one_iff_adj.mpr
      (adj_skeleton_pos_succ hG w ℓ ρ (fun e k ↦ χ e k ω) n).symm).le
  · intro z N
    simp only [visitedBy, Set.ofPred_exists]
    refine NullMeasurableSet.iUnion fun n ↦ ?_
    by_cases hn : n ≤ N
    · simp only [hn, true_and]
      exact nullMeasurableSet_skeleton_pos hG ρ hw hm hc hme hnn n {z}
    · simp [hn]
  · intro z N
    refine ae_of_all P fun ω h ↦ ?_
    obtain ⟨n, hn, hdist⟩ := h.2
    exact ⟨n, hn, hne _ _ hdist⟩

private lemma exists_geometric_bound {f : ℕ → ℝ} {p C θ : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hsmall : ∀ k, f k ≤ 1 - p) (hlarge : ∀ k, f k ≤ C * θ ^ k) :
    ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ k, f k ≤ γ ^ k := by
  let q := (1 + θ) / 2
  have hq : 0 < q := by unfold q; linarith [hθ.1]
  have hq' : q < 1 := by unfold q; linarith [hθ.2]
  have hr : θ / q < 1 := (div_lt_one hq).mpr (by unfold q; linarith [hθ.2])
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hθ.1.le hq.le) hr).const_mul C
  rw [mul_zero] at ht
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds zero_lt_one))
  let a := p / ((N : ℝ) + 1)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := (div_le_one (by positivity : 0 < (N : ℝ) + 1)).mpr
    (hp'.trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  refine ⟨max q (1 - a), ⟨hq.trans_le (le_max_left _ _),
    max_lt hq' (sub_lt_self _ ha)⟩, ?_⟩
  intro k
  rcases le_or_gt N k with hk | hk
  · refine (hlarge k).trans (le_trans ?_ (pow_le_pow_left₀ hq.le (le_max_left _ _) k))
    have h := hN k hk
    rw [div_pow, ← mul_div_assoc, div_lt_one (pow_pos hq k)] at h
    exact h.le
  · have hk' : (k : ℝ) ≤ (N : ℝ) + 1 :=
      (Nat.cast_le.mpr hk.le).trans (le_add_of_nonneg_right zero_le_one)
    have he : (k : ℝ) * a ≤ p :=
      (mul_le_mul_of_nonneg_right hk' ha.le).trans_eq
        (mul_div_cancel₀ _ (by positivity : (N : ℝ) + 1 ≠ 0))
    refine (hsmall k).trans (le_trans ?_
      (pow_le_pow_left₀ (sub_nonneg.mpr ha') (le_max_right q (1 - a)) k))
    rw [sub_eq_add_neg]
    exact (show 1 + -p ≤ 1 + (k : ℝ) * -a by linarith).trans
      (one_add_mul_le_pow (by linarith : -2 ≤ -a) k)

/-- Theorem 3.1 for the jump chain (`paper/main.tex`, lines 379–387). -/
theorem prob_hitEvent_le_geometric_of_bounds (hconn : G.Connected) (hG : ∀ z, (G.neighborSet z).Nonempty)
    {d : ℕ} (hd : ∀ z, G.degree z ≤ d) {ℓ : V → ℝ} {w : ℝ → ℝ} {c I : ℝ}
    (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c))
    (hint : IntegrableOn (fun t ↦ (w t)⁻¹) (Set.Ici c))
    (hc : ∀ z, c ≤ ℓ z) (hI : ∀ z, ℓ z ≤ I)
    (ρ : V) {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : G.Dart → ℕ → Ω → ℝ) (hind : iIndepFun (fun q : G.Dart × ℕ ↦ χ q.1 q.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) :
    ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ,
      P.real (hitEvent G ρ
        (fun ω n ↦ (skeleton hG w ℓ ρ (fun e j ↦ χ e j ω) n).pos) (3 * k)) ≤ γ ^ k := by
  have : Countable V := countable_of_connected hconn
  let x := fun ω n ↦ (skeleton hG w ℓ ρ (fun e j ↦ χ e j ω) n).pos
  let B := {ω | ∀ n, G.dist ρ (x ω n) ≤ 1}
  have hnn := (ae_clock_regular hconn P χ hind hlaw).mono (fun _ hω ↦ hω.1)
  have hB : NullMeasurableSet B P := by
    simp only [B, Set.ofPred_forall]
    exact NullMeasurableSet.iInter fun n ↦ nullMeasurableSet_skeleton_pos hG ρ hw hm hc
      (fun e j ↦ (hlaw e j).aemeasurable) hnn n {z | G.dist ρ z ≤ 1}
  obtain ⟨K, p, hp, hp', htrap⟩ :=
    exists_trapEvent_probability.{u,v} hw hm hint ((hc ρ).trans (hI ρ)) d
  have hstay : p ≤ P.real B := by
    refine (htrap hd ρ P χ hind hlaw).trans ?_
    apply ENNReal.toReal_mono (measure_ne_top P _)
    apply measure_mono_ae
    filter_upwards [hnn] with ω hω ht n
    exact (confinement_of_trapEvent (hG := hG) hw hm hc hω (fun z _ ↦ hI z) ht n).1
  obtain ⟨C, -, θ, hθ, hdist⟩ :=
    geometric_distance_of_bounds hconn hG hd hw hm hint hc hI ρ P χ hind hlaw
  refine exists_geometric_bound hp hp' hθ ?_ (C := C) ?_
  · intro k
    have hsub : hitEvent G ρ x (3 * k) ⊆ Bᶜ := by
      rintro ω ⟨n, hn⟩ hω
      have he : G.dist ρ (x ω n) = 3 * k + 2 := hn.1
      have := hω n
      omega
    refine (measureReal_mono hsub).trans ?_
    rw [probReal_compl_eq_one_sub₀ hB]
    exact sub_le_sub_left hstay _
  · intro k
    refine (measureReal_mono ?_).trans (hdist k)
    rintro ω ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [hn.1]
    omega

/-- Theorem 3.1 in continuous time (`paper/main.tex`, lines 379–387).
We express finiteness of the first hitting time by existence of a nonnegative
time at which the process visits the specified boundary. -/
theorem prob_position_outwardBoundary_le_geometric [Infinite V] (hconn : G.Connected)
    (hdeg : BddAbove (Set.range fun v ↦ G.degree v))
    (ℓ : V → ℝ) (hℓ : ∀ v, 0 < ℓ v) (w : ℝ → ℝ) (hw : ∀ t, (⨅ v, ℓ v) ≤ t → 0 < w t)
    (_hℓ_inf : 0 < ⨅ v, ℓ v) (hℓ_sup : BddAbove (Set.range ℓ))
    (hw_int : IntegrableOn (fun t ↦ (w t)⁻¹) (Set.Ici (⨅ v, ℓ v)))
    (hw_mono : MonotoneOn w (Set.Ici (⨅ v, ℓ v)))
    (ρ : V) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : G.Dart → ℕ → Ω → ℝ) (hχ_indep : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
    (hχ_law : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) :
    ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ,
      P.real {ω | ∃ t : ℝ, 0 ≤ t ∧
        position (neighborSet_nonempty_of_connected hconn) w ℓ ρ
          (fun e j ↦ χ e j ω) t ∈ outwardBoundary G ρ (3 * k)} ≤ γ ^ k := by
  obtain ⟨d, hd⟩ := hdeg
  obtain ⟨I, hI⟩ := hℓ_sup
  have hb : BddBelow (Set.range ℓ) := ⟨0, by rintro _ ⟨z, rfl⟩; exact (hℓ z).le⟩
  obtain ⟨γ, hγ, hhit⟩ :=
    prob_hitEvent_le_geometric_of_bounds (d := d) (I := I) hconn
      (neighborSet_nonempty_of_connected hconn) (fun z ↦ hd (Set.mem_range_self z))
      hw hw_mono hw_int (fun z ↦ ciInf_le hb z) (fun z ↦ hI (Set.mem_range_self z))
      ρ P χ hχ_indep hχ_law
  refine ⟨γ, hγ, fun k ↦ (measureReal_mono ?_).trans (hhit k)⟩
  rintro ω ⟨t, -, ht⟩
  unfold position at ht
  split at ht
  · exact ⟨_, ht⟩
  · exact ⟨0, ht⟩

end NonlinearVRJP.Provider
