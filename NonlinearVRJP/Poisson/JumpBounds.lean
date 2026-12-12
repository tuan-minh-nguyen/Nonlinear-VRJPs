/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.JumpPath

/-!
# Bounds on all future jumps

For Propositions 5.5 and 5.7 (`paper/main.tex`, lines 1247–1282 and
1566–1592) we estimate the absolute value of each jump after a given
time t by a function of the two local times at t. The potential estimate
at distance two holds on every path, so no additional stopping is needed
for this estimate.
-/

public section

open Filter Finset Set

namespace NonlinearVRJP

open Poisson

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [G.LocallyFinite] [DecidableRel G.Adj] {hG : ∀ v, (G.neighborSet v).Nonempty}
  {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ} {ρ : V} {χ : G.Dart → ℕ → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Ici c))
  (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e n, 0 ≤ χ e n) (hC : ContDiffOn ℝ 1 w (Ici c))
  (htend : Tendsto (fun n ↦ (skeleton hG w ℓ ρ χ n).time) atTop atTop)

local notation "S" => skeleton hG w ℓ ρ χ
local notation "X" => position hG w ℓ ρ χ
local notation "L" => localTime hG w ℓ ρ χ
local notation "R" => (fun t v ↦ w (L v t))
local notation "M" => compensatedPhi hG c w ℓ ρ χ

include hconn hw hc hχ hC htend

/-- The jump at a positive time s in terms of κ, including the zero jump
at every time strictly between successive jumps. -/
theorem jumpAt_compensatedPhi_eq_kappa (i j : V) {s : ℝ} {n : ℕ}
    (hl : (S n).time < s) (hu : s ≤ (S (n + 1)).time)
    (hr : ∀ v, 0 < R s v) :
    jumpAt (M i j) s = kappa hconn hr i j (S n).pos (X s) / ∑ v, R s v := by
  rw [jumpAt_compensatedPhi_eq hconn hw hc hχ hC htend i j hl hu,
    phiAt_eq_phi hconn hr, phiAt_eq_phi hconn hr, phi_sub_phi]

private lemma abs_jumpAt_le_potential_sub (i j : V) {s : ℝ} (hs : 0 ≤ s)
    (hr : ∀ v, 0 < R s v) :
    |jumpAt (M i j) s| ≤ potential hconn hr i j i - potential hconn hr i j j := by
  rcases hs.eq_or_lt with he | hs'
  · rw [jumpAt_eq_zero_of_nonpos _ he.ge, abs_zero]
    exact sub_nonneg.mpr (potential_le_left hconn hr i j j)
  obtain ⟨n, hl, hu⟩ := exists_holding_interval_left rfl htend hs'
  have := hconn.nonempty
  have hsum : 0 < ∑ v, R s v := sum_pos (fun v _ ↦ hr v) univ_nonempty
  rw [jumpAt_compensatedPhi_eq_kappa hconn hw hc hχ hC htend i j hl hu hr,
    kappa_eq_sum_mul_sub_potential, mul_div_cancel_left₀ _ hsum.ne']
  exact abs_sub_potential_le hconn hr i j _ _

include hm
variable {i j : V} {s t : ℝ}

/-- Proposition 5.5. The estimate holds at every future time s ≥ t. -/
theorem abs_jumpAt_le_of_adj (hij : G.Adj i j) (ht : 0 ≤ t) (hts : t ≤ s) :
    |jumpAt (M i j) s| ≤ 1 / (w (L i t) * w (L j t)) := by
  have hc' (v : V) : c ≤ L v t := (hc v).trans (localTime_mem_Icc hw hc hχ v ht).1
  have hL (v : V) : L v t ≤ L v s := sub_nonneg.mp (localTime_sub_mem_Icc hw hc hχ v hts).1
  have hr (v : V) : 0 < R s v := hw _ ((hc' v).trans (hL v))
  have hmono (v : V) : R t v ≤ R s v := hm (hc' v) ((hc' v).trans (hL v)) (hL v)
  exact (abs_jumpAt_le_potential_sub hconn hw hc hχ hC htend i j (ht.trans hts) hr).trans
    ((potential_sub_le_of_adj hconn hr hij).trans
      (one_div_le_one_div_of_le (mul_pos (hw _ (hc' i)) (hw _ (hc' j)))
        (mul_le_mul (hmono i) (hmono j) (hw _ (hc' j)).le (hr i).le)))

/-- Proposition 5.7. We can estimate all future jumps by the reciprocal
of the smaller current endpoint rate, even off the event of separation. -/
theorem abs_jumpAt_le_of_dist_eq_two (hij : G.dist i j = 2) (ht : 0 ≤ t) (hts : t ≤ s) :
    |jumpAt (M i j) s| ≤ 2 / (w c * min (w (L i t)) (w (L j t))) := by
  have hc' (v : V) : c ≤ L v t := (hc v).trans (localTime_mem_Icc hw hc hχ v ht).1
  have hL (v : V) : L v t ≤ L v s := sub_nonneg.mp (localTime_sub_mem_Icc hw hc hχ v hts).1
  have hr (v : V) : 0 < R s v := hw _ ((hc' v).trans (hL v))
  have hmono (v : V) : R t v ≤ R s v := hm (hc' v) ((hc' v).trans (hL v)) (hL v)
  have hlow (v : V) : w c ≤ R s v := (hm le_rfl (hc' v) (hc' v)).trans (hmono v)
  have h₀ := hw c le_rfl
  refine (abs_jumpAt_le_potential_sub hconn hw hc hχ hC htend i j (ht.trans hts) hr).trans
    ((potential_sub_le_of_dist_eq_two hconn hr hij h₀ hlow).trans ?_)
  exact div_le_div_of_nonneg_left (by norm_num)
    (mul_pos h₀ (lt_min (hw _ (hc' i)) (hw _ (hc' j))))
    (mul_le_mul_of_nonneg_left (min_le_min (hmono i) (hmono j)) h₀.le)

end NonlinearVRJP
