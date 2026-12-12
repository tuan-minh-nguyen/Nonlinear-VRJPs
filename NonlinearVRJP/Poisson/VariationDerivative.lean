/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# From a finite difference estimate to a derivative bound

For Lemmas 5.4 and 5.6 (`paper/main.tex`, lines 996–1005 and 1291–1304),
we compare the slopes of two functions on the half-line of admissible
local times. We take limits from the right, including at the left endpoint.
-/

public section

open Filter Set Topology

namespace NonlinearVRJP.Poisson

/-- We bound the derivative of `f` on `Ici c` when the increments of `f` from
`x` are bounded by the absolute increments of `w` times a continuous factor. -/
theorem abs_derivWithin_le_of_variation {f w B : ℝ → ℝ} {c x w' : ℝ}
    (hx : c ≤ x) (hf : DifferentiableWithinAt ℝ f (Ici c) x)
    (hw : HasDerivWithinAt w w' (Ici c) x) (hB : ContinuousWithinAt B (Ici c) x)
    (h : ∀ t, c ≤ t → |f t - f x| ≤ |w t - w x| * B t) :
    |derivWithin f (Ici c) x| ≤ |w'| * B x := by
  have hs : Ioi x ⊆ Ici c := fun _ ht ↦ hx.trans (le_of_lt ht)
  have h₁ := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
    (hf.hasDerivWithinAt.mono hs)
  have h₂ := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (hw.mono hs)
  refine le_of_tendsto_of_tendsto h₁.abs (h₂.abs.mul (hB.mono hs).tendsto) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change |slope f x t| ≤ |slope w x t| * B t
  rw [slope_def_field, slope_def_field, abs_div, abs_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (h t (hs ht)) (abs_nonneg _)

end NonlinearVRJP.Poisson
