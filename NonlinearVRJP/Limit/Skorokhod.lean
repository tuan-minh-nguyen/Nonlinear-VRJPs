/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# The Skorokhod J₁ topology on a compact time interval

For Theorem 1.3 (`paper/main.tex`, lines 161–167 and 2307), we describe the J₁
topology by increasing bijections of the time interval, as in P. Billingsley,
*Convergence of Probability Measures*, second edition (1999), Chapter 3, §12.
We control the distance of the time change from the identity and the distance
between the paths after the time change, both uniformly over the interval.
At the end we pass from convergence in law on continuous path space with
the uniform topology to convergence in law on the space of càdlàg paths.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace NonlinearVRJP

/-- The space D([0,T], E) of right-continuous paths with left limits. -/
structure SkorokhodPath (T : ℝ) (E : Type*) [MetricSpace E] where
  toFun : Icc (0 : ℝ) T → E
  cadlag : IsCadlag toFun

namespace SkorokhodPath

variable {T : ℝ} {E : Type*} [MetricSpace E] {ε δ : ℝ} {f g h : SkorokhodPath T E}

/-- An order isomorphism of the closed interval is an increasing homeomorphism.
We require both uniform errors for the same time change to be at most ε. -/
def Within (ε : ℝ) (f g : SkorokhodPath T E) : Prop :=
  ∃ a : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T,
    (∀ t, dist (a t) t ≤ ε) ∧ (∀ t, dist (g.toFun (a t)) (f.toFun t) ≤ ε)

private lemma Within.mono (hfg : Within δ f g) (hle : δ ≤ ε) : Within ε f g := by
  obtain ⟨a, ha, he⟩ := hfg
  exact ⟨a, fun t ↦ (ha t).trans hle, fun t ↦ (he t).trans hle⟩

private lemma Within.trans (hfg : Within ε f g) (hgh : Within δ g h) :
    Within (ε + δ) f h := by
  obtain ⟨a, ha, hf⟩ := hfg
  obtain ⟨b, hb, hg⟩ := hgh
  rw [add_comm]
  exact ⟨a.trans b, fun t ↦ (dist_triangle _ (a t) _).trans (add_le_add (hb (a t)) (ha t)),
    fun t ↦ (dist_triangle _ (g.toFun (a t)) _).trans (add_le_add (hg (a t)) (hf t))⟩

/-- We equip D([0,T], E) with the Skorokhod J₁ topology. -/
instance : TopologicalSpace (SkorokhodPath T E) where
  IsOpen U := ∀ f ∈ U, ∃ ε > (0 : ℝ), {g | Within ε f g} ⊆ U
  isOpen_univ := fun _ _ ↦ ⟨1, zero_lt_one, subset_univ _⟩
  isOpen_inter U V hU hV f hf := by
    obtain ⟨ε, hε, hu⟩ := hU f hf.1
    obtain ⟨δ, hδ, hv⟩ := hV f hf.2
    refine ⟨min ε δ, lt_min hε hδ, ?_⟩
    intro g hg
    exact ⟨hu (Within.mono hg (min_le_left _ _)), hv (Within.mono hg (min_le_right _ _))⟩
  isOpen_sUnion S hS f hf := by
    obtain ⟨U, hU, hu⟩ := mem_sUnion.mp hf
    obtain ⟨ε, hε, h⟩ := hS U hU f hu
    exact ⟨ε, hε, h.trans (subset_sUnion_of_mem hU)⟩

instance : MeasurableSpace (SkorokhodPath T E) := borel _
instance : BorelSpace (SkorokhodPath T E) := ⟨rfl⟩

/-- The sets of paths admitting a time change with both errors bounded by ε,
as ε ranges over the positive reals, form a neighbourhood basis. -/
theorem hasBasis_nhds (f : SkorokhodPath T E) :
    (𝓝 f).HasBasis (fun ε : ℝ ↦ 0 < ε) (fun ε ↦ {g | Within ε f g}) := by
  refine hasBasis_iff.mpr fun U ↦ ?_
  rw [mem_nhds_iff]
  constructor
  · rintro ⟨V, hv, hV, hf⟩
    obtain ⟨ε, hε, h⟩ := hV f hf
    exact ⟨ε, hε, h.trans hv⟩
  · rintro ⟨ε, hε, hU⟩
    let V := {g | ∃ δ < ε, Within δ f g}
    have hV : V ⊆ U := by
      rintro g ⟨δ, hδ, h⟩
      exact hU (h.mono hδ.le)
    refine ⟨V, hV, ?_, 0, hε, OrderIso.refl _, by simp, by simp⟩
    rintro g ⟨δ, hδ, hg⟩
    obtain ⟨r, hδr, hr⟩ := exists_between hδ
    refine ⟨r - δ, sub_pos.mpr hδr, ?_⟩
    intro h hh
    exact ⟨δ + (r - δ), by rwa [add_sub_cancel], hg.trans hh⟩

/-- We recognise J₁ convergence by making both errors arbitrarily small with
the same time change, which can depend on the path and on the tolerance. -/
theorem tendsto_iff {ι : Type*} {l : Filter ι} {X : ι → SkorokhodPath T E} :
    Tendsto X l (𝓝 f) ↔ ∀ ε > (0 : ℝ), ∀ᶠ i in l,
      ∃ a : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T,
        (∀ t, dist (a t) t < ε) ∧ (∀ t, dist ((X i).toFun (a t)) (f.toFun t) < ε) := by
  rw [(hasBasis_nhds f).tendsto_right_iff]
  constructor
  · intro h ε hε
    filter_upwards [h _ (half_pos hε)] with i hi
    obtain ⟨a, ha, hx⟩ := hi
    exact ⟨a, fun t ↦ (ha t).trans_lt (half_lt_self hε),
      fun t ↦ (hx t).trans_lt (half_lt_self hε)⟩
  · intro h ε hε
    filter_upwards [h ε hε] with i hi
    obtain ⟨a, ha, hx⟩ := hi
    exact ⟨a, fun t ↦ (ha t).le, fun t ↦ (hx t).le⟩

/-- The inclusion of the continuous paths in D([0,T], E). -/
def ofContinuous (x : C(Icc (0 : ℝ) T, E)) : SkorokhodPath T E :=
  ⟨x, x.continuous.isCadlag⟩

/-- We choose the identity time change for uniform convergence. -/
theorem continuous_ofContinuous :
    Continuous (ofContinuous : C(Icc (0 : ℝ) T, E) → SkorokhodPath T E) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  refine (Metric.nhds_basis_closedBall.tendsto_iff (hasBasis_nhds (ofContinuous x))).mpr ?_
  intro ε hε
  refine ⟨ε, hε, fun y hy ↦ ⟨OrderIso.refl _, ?_, ?_⟩⟩
  · intro t
    simpa using hε.le
  · exact (ContinuousMap.dist_le hε.le).mp hy

/-- We transfer convergence in law to D([0,T], E) by the continuous mapping theorem. -/
theorem tendstoInDistribution_ofContinuous {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {X : ℕ → Ω → C(Icc (0 : ℝ) T, E)} {Z : Ω' → C(Icc (0 : ℝ) T, E)}
    (h : TendstoInDistribution X atTop Z (fun _ ↦ P) Q) :
    TendstoInDistribution (fun n ↦ ofContinuous ∘ X n) atTop (ofContinuous ∘ Z)
      (fun _ ↦ P) Q :=
  h.continuous_comp continuous_ofContinuous

end SkorokhodPath

end NonlinearVRJP
