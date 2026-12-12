/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.ExitRate
import NonlinearVRJP.Poisson.ExitRateBound

/-!
# Linear growth of the integrated exit rate

In Proposition 5.7 (`paper/main.tex`, lines 1464–1506), we bound the sum
of the integrated exit rates. On each holding interval the exit rate is
constant. We therefore interpolate between the two endpoint estimates.
-/

public section

open Finset Filter Topology MeasureTheory Set
open scoped ENNReal

namespace NonlinearVRJP

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ v, (G.neighborSet v).Nonempty} {c : ℝ} {w : ℝ → ℝ}
  {ℓ : V → ℝ} {ρ : V} {χ : G.Dart → ℕ → ℝ}

local notation "S" => skeleton hG w ℓ ρ χ
local notation "R" => exitRate hG w ℓ ρ χ
local notation "L" => totalLocalTime hG w ℓ ρ χ

/-- Once the vertices of infinite local time are pairwise nonadjacent,
we bound the integrated exit rate at all sufficiently large real times. -/
theorem eventually_integral_exitRate_le (hw : ∀ t, c ≤ t → 0 < w t)
    (hm : MonotoneOn w (Ici c)) (hc : ∀ v, c ≤ ℓ v)
    (hpos : ∀ v, 0 < ℓ v) (hχ : ∀ e k, 0 ≤ χ e k)
    (hcont : ContinuousOn w (Ici c))
    (htend : Tendsto (fun n ↦ (S n).time) atTop atTop)
    (havg : ∀ e, Tendsto (fun m : ℕ ↦ (∑ k ∈ range m, χ e k) / m) atTop (𝓝 1))
    (hsep : ∀ i j, G.Adj i j → L i = ⊤ → L j ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, (∫ u in (0 : ℝ)..t, R u) ≤ C * (1 + t) := by
  obtain ⟨C, hC, h⟩ := eventually_sum_outgoingRate_le hw hm hc hpos hχ havg hsep
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  let F := fun t ↦ ∫ u in (0 : ℝ)..t, R u
  have hF (n) (hn : N ≤ n) : F (S n).time ≤ C * (1 + (S n).time) := by
    unfold F
    rw [integral_exitRate hw hc hχ hcont htend]
    exact hN n hn
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (S N).time] with t ht
  obtain ⟨n, hn, hl, hu⟩ := htend.exists_le_lt_succ ht
  let r := ∑ j : G.neighborSet (S n).pos, w ((S n).localTime j)
  have hmono := monotone_skeleton_time (hG := hG) (ρ := ρ) hw hc hχ
  have h0 : 0 ≤ (S n).time := hmono (Nat.zero_le _)
  have hbase := intervalIntegrable_exitRate hw hc hχ hcont htend h0
  have hstep (s : ℝ) (hs : (S n).time ≤ s) (hs' : s ≤ (S (n+1)).time) :
      F (S n).time + (s - (S n).time) * r = F s := by
    have hsInt := intervalIntegrable_exitRate hw hc hχ hcont htend (h0.trans hs)
    have heq := intervalIntegral.integral_add_adjacent_intervals hbase (hbase.symm.trans hsInt)
    rw [integral_exitRate_step hw hc hχ hs hs'] at heq
    exact heq
  change F t ≤ _
  rw [← hstep t hl hu.le]
  rcases le_total r C with hrc | hcr
  · linarith only [hF n hn, mul_le_mul_of_nonneg_left hrc (sub_nonneg.mpr hl)]
  · have hnext := hF (n+1) (hn.trans (Nat.le_succ _))
    rw [← hstep _ (hmono (Nat.le_succ n)) le_rfl] at hnext
    linarith only [hnext, mul_le_mul_of_nonneg_left hcr (sub_nonneg.mpr hu.le)]

end NonlinearVRJP
