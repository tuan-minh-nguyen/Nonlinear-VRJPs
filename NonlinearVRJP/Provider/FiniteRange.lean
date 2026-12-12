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
import NonlinearVRJP.Localisation.RangeCounting
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Almost sure finiteness of the range

For Theorem 1.2(a), `paper/main.tex`, lines 136–139, we count the visits
up to jump `N`. At first entry into the ball of radius one about a vertex
`v`, we inspect the local times within distance two. If they are bounded
by `M`, we have a uniform positive probability of staying in this ball.
Otherwise we have visited a vertex within distance two with a large first
clock. Both estimates use independence of unused clocks at first visits.

We sum over the vertices. We bound the number of possible centres of eventual
confinement by the size of a ball of radius two. Each vertex with a large
clock is also counted at most this many times. By choosing the threshold on
the clocks large enough, we obtain a uniform bound on the expected number of
vertices visited by jump `N`.
-/

public section

noncomputable section

open SimpleGraph MeasureTheory ProbabilityTheory Filter

namespace NonlinearVRJP.Provider

universe u v

variable {V : Type v} {G : SimpleGraph V} [G.LocallyFinite]

/-- We prove finiteness of the range with arbitrary explicit bounds on the
initial local times and degree. -/
theorem finite_range_of_bounds (hconn : G.Connected) (hG : ∀ z, (G.neighborSet z).Nonempty)
    {d : ℕ} (hd : ∀ z, G.degree z ≤ d) {ℓ : V → ℝ} {w : ℝ → ℝ} {c I : ℝ}
    (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c))
    (hint : IntegrableOn (fun t ↦ (w t)⁻¹) (Set.Ici c))
    (hc : ∀ z, c ≤ ℓ z) (hI : ∀ z, ℓ z ≤ I)
    (ρ : V) {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : G.Dart → ℕ → Ω → ℝ) (hind : iIndepFun (fun q : G.Dart × ℕ ↦ χ q.1 q.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, (Set.range fun n ↦ (skeleton hG w ℓ ρ (fun e k ↦ χ e k ω) n).pos).Finite := by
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
  let success (z : V) (_ : ℕ) := {ω | ∀ᶠ n in atTop, G.dist z (x ω n) ≤ 1}
  have hme := fun e k ↦ (hlaw e k).aemeasurable
  have hnn := (ae_clock_regular hconn P χ hind hlaw).mono (fun _ hω ↦ hω.1)
  refine finite_range_of_counting P x ρ good success (badVertex χ A) (fun z y ↦ G.dist z y ≤ 2)
    (by exact mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) hδ hp ?_ (card_le_of_dist_le_two hconn hd) ?_ ?_ ?_ ?_ ?_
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
    obtain ⟨n, -, hpos, hprev, hL⟩ := hh
    exact confinement_of_entryEvent (hG := hG) (ρ := ρ) hw hm hc hω h₂ hpos hprev hL
  · intro z _ N
    simp only [success, eventually_atTop, Set.ofPred_exists, Set.ofPred_forall]
    exact NullMeasurableSet.iUnion fun _ ↦ NullMeasurableSet.iInter fun n ↦
      NullMeasurableSet.iInter fun _ ↦
        nullMeasurableSet_skeleton_pos hG ρ hw hm hc hme hnn n {y | G.dist z y ≤ 1}
  · intro N
    exact ae_of_all P fun ω T hT ↦
      card_le_of_eventually_dist_le_one hconn hd (x ω) T fun z hz ↦ (hT z hz).2

/-- **Theorem 1.2(a)** (paper, lines 136–139). -/
theorem finite_range_ae [Infinite V] (hconn : G.Connected)
    (hdeg : BddAbove (Set.range fun v ↦ G.degree v))
    (ℓ : V → ℝ) (hℓ : ∀ v, 0 < ℓ v) (w : ℝ → ℝ) (hw : ∀ t, (⨅ v, ℓ v) ≤ t → 0 < w t)
    (_hℓ_inf : 0 < ⨅ v, ℓ v) (hℓ_sup : BddAbove (Set.range ℓ))
    (hw_int : IntegrableOn (fun t ↦ (w t)⁻¹) (Set.Ici (⨅ v, ℓ v)))
    (hw_mono : MonotoneOn w (Set.Ici (⨅ v, ℓ v)))
    (ρ : V) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : G.Dart → ℕ → Ω → ℝ) (hχ_indep : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
    (hχ_law : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, (Set.range fun n ↦
      (skeleton (neighborSet_nonempty_of_connected hconn) w ℓ ρ (fun e k ↦ χ e k ω) n).pos).Finite := by
  obtain ⟨d, hd⟩ := hdeg
  obtain ⟨I, hI⟩ := hℓ_sup
  have hb : BddBelow (Set.range ℓ) := ⟨0, by rintro _ ⟨z, rfl⟩; exact (hℓ z).le⟩
  exact finite_range_of_bounds (d := d) (I := I) hconn (neighborSet_nonempty_of_connected hconn)
    (fun z ↦ hd (Set.mem_range_self z)) hw hw_mono hw_int
    (fun z ↦ ciInf_le hb z) (fun z ↦ hI (Set.mem_range_self z)) ρ P χ hχ_indep hχ_law

end NonlinearVRJP.Provider
