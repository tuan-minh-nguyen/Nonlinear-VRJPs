/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.IntegratedRate
public import NonlinearVRJP.Poisson.WeightLimit

/-!
# Comparison of the total rate with the weight of the total local time

For Proposition 5.5 (`paper/main.tex`, lines 1116–1120), we choose a vertex
of maximal local time. The sum of all local times is the elapsed time plus
the sum of initial local times. At the maximum we apply monotonicity and
the lower scaling condition with the reciprocal of the number of vertices.
-/

public section

open SimpleGraph Finset Filter MeasureTheory

namespace NonlinearVRJP

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ v, (G.neighborSet v).Nonempty} {w : ℝ → ℝ} {ℓ : V → ℝ}
  {ρ : V} {χ : G.Dart → ℕ → ℝ} {c : ℝ}

local notation "L" => localTime hG w ℓ ρ χ
local notation "A" => (∑ i, ℓ i)
local notation "N" => (Fintype.card V : ℝ)

theorem eventually_sum_weight_ge (hw : ∀ t, c ≤ t → 0 < w t)
    (hm : MonotoneOn w (Set.Ici c)) (hc : ∀ v, c ≤ ℓ v)
    (hχ : ∀ e k, 0 ≤ χ e k)
    (htend : Tendsto (fun n ↦ (skeleton hG w ℓ ρ χ n).time) atTop atTop)
    {a : ℝ} (ha : ∀ᶠ s in atTop, a ≤ w (1 / N * s) / w s) :
    ∀ᶠ t in atTop, a * w (t + A) ≤ ∑ k, w (L k t) := by
  have : Nonempty V := ⟨ρ⟩
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have ht : Tendsto (fun t : ℝ ↦ t + A) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ (eventually_ge_atTop (b - A)).mono fun _ h ↦ sub_le_iff_le_add.mp h
  have hs := ht.const_mul_atTop (one_div_pos.mpr hn)
  filter_upwards [eventually_ge_atTop 0, ht.eventually ha, ht.eventually (eventually_ge_atTop c),
    hs.eventually (eventually_ge_atTop c)] with t ht0 hrate ht' hs'
  obtain ⟨i, _, hmax⟩ := univ.exists_max_image (fun k ↦ L k t) univ_nonempty
  have hsum : t + A ≤ N * L i t := by
    rw [add_comm, ← sum_localTime hw hc hχ htend ht0]
    exact (sum_le_sum (fun k hk ↦ hmax k hk)).trans_eq
      (by rw [sum_const, card_univ, nsmul_eq_mul])
  have hle : 1 / N * (t + A) ≤ L i t := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hn, mul_comm (L i t)]
    exact hsum
  exact ((le_div_iff₀ (hw _ ht')).mp hrate).trans
    ((hm hs' (hs'.trans hle) hle).trans
      (single_le_sum (f := fun k ↦ w (L k t)) (fun k _ ↦
        (hw _ ((hc k).trans (localTime_mem_Icc hw hc hχ k ht0).1)).le) (mem_univ i)))

end NonlinearVRJP
