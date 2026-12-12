/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.LocalTime
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import NonlinearVRJP.Construction.EdgeClocks
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Differences of reciprocal weight integrals

We define the process R of paper/main.tex, lines 826–832. At each vertex
of infinite total local time we prove divergence of its local time as
real time tends to infinity. For two such vertices the common integral
in the definition of R cancels. We then pass to the limit in the two
remaining integrals.
-/

@[expose] public section

noncomputable section

open SimpleGraph Filter Topology MeasureTheory

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ v, (G.neighborSet v).Nonempty} {w : ℝ → ℝ} {ℓ : V → ℝ}
  {ρ : V} {χ : G.Dart → ℕ → ℝ} {c : ℝ}

/-- At a vertex with infinite total local time the local time tends to
infinity in real time. -/
theorem tendsto_localTime_atTop_of_eq_top (hw : ∀ u, c ≤ u → 0 < w u)
    (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e n, 0 ≤ χ e n) (i : V)
    (hi : totalLocalTime hG w ℓ ρ χ i = ⊤) :
    Tendsto (localTime hG w ℓ ρ χ i) atTop atTop := by
  have hm : Monotone (localTime hG w ℓ ρ χ i) :=
    fun _ _ h ↦ sub_nonneg.mp (localTime_sub_mem_Icc hw hc hχ i h).1
  refine tendsto_atTop_atTop_of_monotone' hm ?_
  rintro ⟨B, hB⟩
  refine (totalLocalTime_ne_top_iff i).mpr ⟨B, ?_⟩ hi
  rintro _ ⟨n, rfl⟩
  change (skeleton hG w ℓ ρ χ n).localTime i ≤ B
  rw [← localTime_skeleton_time hw hc hχ n i]
  exact hB (Set.mem_range_self _)

variable [Fintype V]

/-- The function Rᵢ(t) of paper/main.tex, line 828. -/
def reciprocalTime (hG : ∀ v, (G.neighborSet v).Nonempty) (w : ℝ → ℝ)
    (ℓ : V → ℝ) (ρ : V) (χ : G.Dart → ℕ → ℝ) (i : V) (t : ℝ) : ℝ :=
  (∫ u in ℓ i..localTime hG w ℓ ρ χ i t, (w u)⁻¹) -
    ∫ u in (0 : ℝ)..t, (∑ j, w (localTime hG w ℓ ρ χ j u))⁻¹

/-- The second integral is common to all vertices. -/
theorem reciprocalTime_sub (i j : V) (t : ℝ) :
    reciprocalTime hG w ℓ ρ χ i t - reciprocalTime hG w ℓ ρ χ j t =
      (∫ u in ℓ i..localTime hG w ℓ ρ χ i t, (w u)⁻¹) -
        ∫ u in ℓ j..localTime hG w ℓ ρ χ j t, (w u)⁻¹ :=
  sub_sub_sub_cancel_right _ _ _

/-- The limit in paper/main.tex, line 832, at vertices of infinite local time. -/
theorem tendsto_reciprocalTime_sub (hw : ∀ u, c ≤ u → 0 < w u)
    (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e n, 0 ≤ χ e n)
    (hint : IntegrableOn (fun u ↦ (w u)⁻¹) (Set.Ici c))
    (i j : V) (hi : totalLocalTime hG w ℓ ρ χ i = ⊤)
    (hj : totalLocalTime hG w ℓ ρ χ j = ⊤) :
    Tendsto (fun t ↦ reciprocalTime hG w ℓ ρ χ i t - reciprocalTime hG w ℓ ρ χ j t)
      atTop (𝓝 ((∫ u in Set.Ioi (ℓ i), (w u)⁻¹) - ∫ u in Set.Ioi (ℓ j), (w u)⁻¹)) := by
  have h (v : V) (hv : totalLocalTime hG w ℓ ρ χ v = ⊤) :=
    intervalIntegral_tendsto_integral_Ioi (ℓ v)
      (hint.mono_set (fun _ hu ↦ (hc v).trans (le_of_lt hu)))
      (tendsto_localTime_atTop_of_eq_top hw hc hχ v hv)
  simp_rw [reciprocalTime_sub]
  exact (h i hi).sub (h j hj)

end NonlinearVRJP
