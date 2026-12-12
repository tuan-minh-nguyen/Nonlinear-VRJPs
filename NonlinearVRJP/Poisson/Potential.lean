/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.Basic

/-!
# A potential for the estimates on κ

For Lemmas 5.4 and 5.6 (`paper/main.tex`, lines 996–1005 and 1291–1304),
we divide the difference of the two solutions of the Dirichlet problem
by the sum of the jump rates. We identify its weighted generator and prove
that it attains its maximum at the first vertex and its minimum at the second.
The difference of its values at `k` and `h`, multiplied by the sum of the
rates, is κ from lines 877–878.
-/

@[expose] public section

noncomputable section

open Finset

namespace NonlinearVRJP.Poisson

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The potential for the ordered pair `i, j` with positive jump rates `r`. -/
def potential (hconn : G.Connected) {r : V → ℝ} (hr : ∀ v, 0 < r v) (i j k : V) : ℝ :=
  (hit hconn hr i k - hit hconn hr j k) / (∑ v, r v)

theorem potential_swap (hconn : G.Connected) {r : V → ℝ} (hr : ∀ v, 0 < r v) (i j k : V) :
    potential hconn hr j i k = -potential hconn hr i j k := by
  rw [potential, potential, ← neg_div, neg_sub]

/-- After weighting the generator by `r k`, the right side has mass one at
`j` and mass minus one at `i`. -/
theorem weighted_gen_potential (hconn : G.Connected) {r : V → ℝ} (hr : ∀ v, 0 < r v)
    (i j k : V) :
    r k * gen G r (potential hconn hr i j) k =
      (if k = j then 1 else 0) - (if k = i then 1 else 0) := by
  have hhit (a : V) : invariant r k * gen G r (hit hconn hr a) k =
      invariant r k - if k = a then 1 else 0 := by
    by_cases h : k = a
    · subst a
      rw [gen_hit_self hconn hr k, ite_eq_left rfl, neg_sub]
    · rw [gen_hit hconn hr a k h, ite_eq_right h, mul_one, sub_zero]
  calc
    _ = invariant r k * gen G r (hit hconn hr i) k -
        invariant r k * gen G r (hit hconn hr j) k := by
      simp only [gen, potential, invariant, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun h _ ↦ by ring
    _ = _ := by rw [hhit i, hhit j]; ring

omit [DecidableEq V] in
/-- Maximum principle with a single boundary vertex `k`. -/
theorem le_of_gen_nonneg (hconn : G.Connected) {r : V → ℝ} (hr : ∀ v, 0 < r v)
    {f : V → ℝ} {k : V} (h : ∀ z, z ≠ k → 0 ≤ gen G r f z) (z : V) : f z ≤ f k := by
  have : Nonempty V := ⟨k⟩
  obtain ⟨i, hi⟩ := Finite.exists_max f
  by_contra! hz
  have hk : f k < f i := hz.trans_le (hi z)
  have hstep (u w : V) (hu : f u = f i) (ha : G.Adj u w) : f w = f i := by
    have huk : u ≠ k := fun he ↦ hk.ne (he ▸ hu)
    have hterms : ∀ v ∈ G.neighborFinset u, r v * (f v - f u) ≤ 0 :=
      fun v _ ↦ mul_nonpos_of_nonneg_of_nonpos (hr v).le (sub_nonpos.mpr ((hi v).trans_eq hu.symm))
    have hsum : gen G r f u = 0 := le_antisymm (sum_nonpos hterms) (h u huk)
    have hw := (sum_eq_zero_iff_of_nonpos hterms).mp hsum w ((G.mem_neighborFinset u w).mpr ha)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hw).resolve_left (hr w).ne')).trans hu
  have hreach : G.Reachable i k := hconn.preconnected i k
  rw [SimpleGraph.reachable_eq_reflTransGen] at hreach
  have hall : ∀ w, Relation.ReflTransGen G.Adj i w → f w = f i := by
    intro w hw
    induction hw with
    | refl => rfl
    | tail _ hbc ih => exact hstep _ _ ih hbc
  exact hk.ne (hall k hreach)

theorem potential_le_left (hconn : G.Connected) {r : V → ℝ} (hr : ∀ v, 0 < r v)
    (i j k : V) : potential hconn hr i j k ≤ potential hconn hr i j i := by
  refine le_of_gen_nonneg hconn hr (fun z hz ↦ ?_) k
  apply nonneg_of_mul_nonneg_right _ (hr z)
  rw [weighted_gen_potential, ite_eq_right hz, sub_zero]
  split <;> simp

theorem right_le_potential (hconn : G.Connected) {r : V → ℝ} (hr : ∀ v, 0 < r v)
    (i j k : V) : potential hconn hr i j j ≤ potential hconn hr i j k := by
  have h := potential_le_left hconn hr j i k
  rwa [potential_swap hconn hr i j k, potential_swap hconn hr i j j, neg_le_neg_iff] at h

/-- We bound each potential difference by the difference between the two endpoints. -/
theorem abs_sub_potential_le (hconn : G.Connected) {r : V → ℝ} (hr : ∀ v, 0 < r v)
    (i j k h : V) :
    |potential hconn hr i j k - potential hconn hr i j h| ≤
      potential hconn hr i j i - potential hconn hr i j j := by
  rw [abs_le, neg_sub]
  exact ⟨sub_le_sub (right_le_potential hconn hr i j k) (potential_le_left hconn hr i j h),
    sub_le_sub (potential_le_left hconn hr i j k) (right_le_potential hconn hr i j h)⟩

end NonlinearVRJP.Poisson
