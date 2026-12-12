/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# The Poisson equation for the VRJP generator

Source: `paper/main.tex`, Section 4.2 (lines 664–814) and (def:H), (def:pi), (eq.Poisson),
(Qz) (lines 836–860, 913–916). Proof route: deviation D8.

For rates `r : V → (0, ∞)` on a finite connected graph (the paper's `r = w ∘ z`), the generator
of (def:H) acts on functions by `(H x)_i = Σ_{h ∼ i} r_h (x_h − x_i)`. Its invariant law is
`π_v = r_v / Σ_u r_u` (def:pi).

For each `j` let `m^{(j)}` be the unique function with `m^{(j)}_j = 0` and `(H m^{(j)})_k = 1` for
`k ≠ j`; on `V ∖ {j}` it is `(H^{(j)})^{-1} 1ᵀ`. We set
`Q_{ij} = π_j (Σ_l π_l m^{(j)}_l − m^{(j)}_i)`, which is the formula (Qz) of Proposition 4.2.
The main result is the Poisson equation `H Q = I − Π`, column by column (`gen_poissonQ`).
Downstream the paper uses only this form of (eq.Poisson).

Invertibility of `H^{(j)}` is the maximum principle of lines 782–786 (`eq_zero_of_gen_eq_zero`).
-/

@[expose] public section

noncomputable section

open Finset

namespace NonlinearVRJP.Poisson

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The generator of (def:H) acting on functions: `(H x)_i = Σ_{h ∼ i} r_h (x_h − x_i)`. -/
def gen (r : V → ℝ) (x : V → ℝ) (i : V) : ℝ :=
  ∑ h ∈ G.neighborFinset i, r h * (x h - x i)

/-- The invariant law `π_v = r_v / Σ_u r_u` of (def:pi). -/
def invariant (r : V → ℝ) (v : V) : ℝ := r v / ∑ u, r u

variable {G}

omit [DecidableEq V] in
theorem gen_add (r x y : V → ℝ) (i : V) : gen G r (x + y) i = gen G r x i + gen G r y i := by
  simp only [gen, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun h _ ↦ by ring

omit [DecidableEq V] in
theorem gen_smul (r : V → ℝ) (c : ℝ) (x : V → ℝ) (i : V) :
    gen G r (c • x) i = c * gen G r x i := by
  simp only [gen, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun h _ ↦ by ring

omit [DecidableEq V] in
theorem gen_const (r : V → ℝ) (c : ℝ) (i : V) : gen G r (fun _ ↦ c) i = 0 := by
  simp [gen]

omit [DecidableEq V] in
/-- `π H = 0`: the invariant law is stationary (by reversibility, `π_i r_h = π_h r_i`). -/
theorem sum_invariant_mul_gen (r x : V → ℝ) :
    ∑ i, invariant r i * gen G r x i = 0 := by
  simp only [invariant, gen, div_mul_eq_mul_div, ← sum_div, mul_sum]
  rw [div_eq_zero_iff]
  left
  have hsym : ∑ i, ∑ h ∈ G.neighborFinset i, r i * (r h * (x h - x i)) =
      ∑ i, ∑ h ∈ G.neighborFinset i, r h * (r i * (x i - x h)) := by
    simp only [SimpleGraph.neighborFinset_eq_filter (G := G), sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun h _ ↦ ?_
    by_cases hadj : G.Adj i h
    · rw [ite_eq_left hadj, ite_eq_left hadj.symm]
    · rw [ite_eq_right hadj, ite_eq_right fun h' ↦ hadj h'.symm]
  have hneg : ∑ i, ∑ h ∈ G.neighborFinset i, r h * (r i * (x i - x h)) =
      -∑ i, ∑ h ∈ G.neighborFinset i, r i * (r h * (x h - x i)) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun h _ ↦ by ring
  linarith

omit [DecidableEq V] in
/-- **Maximum principle** (paper, lines 782–786): on a connected graph with positive rates,
`x_j = 0` and `(H x)_k = 0` for every `k ≠ j` force `x = 0`. -/
theorem eq_zero_of_gen_eq_zero (hconn : G.Connected) {r : V → ℝ} (hr : ∀ v, 0 < r v)
    {j : V} {x : V → ℝ} (hxj : x j = 0) (hx : ∀ k, k ≠ j → gen G r x k = 0) : x = 0 := by
  -- one-sided statement, applied to `x` and `−x`
  have key : ∀ x : V → ℝ, x j = 0 → (∀ k, k ≠ j → gen G r x k = 0) → ∀ v, x v ≤ 0 := by
    intro x hxj hx
    have : Nonempty V := ⟨j⟩
    obtain ⟨i, hi⟩ := Finite.exists_max x
    by_contra hpos
    push Not at hpos
    obtain ⟨v, hv⟩ := hpos
    have hM : 0 < x i := hv.trans_le (hi v)
    set S : Set V := {u | x u = x i} with hS
    have hjS : j ∉ S := fun h ↦ by simp only [hS, Set.mem_ofPred_eq] at h; linarith
    -- `S` is closed under adjacency
    have hclosed : ∀ u w, u ∈ S → G.Adj u w → w ∈ S := by
      intro u w hu huw
      have hu' : x u = x i := hu
      have huj : u ≠ j := fun h ↦ hjS (h ▸ hu)
      have hsum := hx u huj
      simp only [gen] at hsum
      have hterms : ∀ h ∈ G.neighborFinset u, r h * (x h - x u) ≤ 0 := fun h _ ↦
        mul_nonpos_of_nonneg_of_nonpos (hr h).le (by linarith [hi h])
      have hzero := (sum_eq_zero_iff_of_nonpos hterms).mp hsum w
        ((G.mem_neighborFinset u w).mpr huw)
      rcases mul_eq_zero.mp hzero with h0 | h0
      · exact absurd h0 (hr w).ne'
      · show x w = x i; linarith
    have hreach : G.Reachable i j := hconn.preconnected i j
    rw [SimpleGraph.reachable_eq_reflTransGen] at hreach
    have hall : ∀ w, Relation.ReflTransGen G.Adj i w → w ∈ S := by
      intro w hw
      induction hw with
      | refl => simp [hS]
      | tail _ hbc ih => exact hclosed _ _ ih hbc
    exact hjS (hall j hreach)
  funext v
  have h1 := key x hxj hx v
  have h2 := key (-x) (by simp [hxj]) (fun k hk ↦ by
    have := gen_smul (G := G) r (-1) x k
    simp only [neg_smul, one_smul, hx k hk, mul_zero] at this
    exact this) v
  simp only [Pi.neg_apply, Left.neg_nonpos_iff] at h2
  exact le_antisymm h1 h2

/-- The linear map `x ↦ (x_j if k = j, (H x)_k otherwise)`. -/
def bvpMap (r : V → ℝ) (j : V) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun x k := if k = j then x j else gen G r x k
  map_add' x y := by
    funext k
    by_cases hk : k = j <;> simp [hk, gen_add]
  map_smul' c x := by
    funext k
    by_cases hk : k = j <;> simp [hk, gen_smul]

theorem exists_hit (hconn : G.Connected) {r : V → ℝ} (hr : ∀ v, 0 < r v) (j : V) :
    ∃ m : V → ℝ, m j = 0 ∧ ∀ k, k ≠ j → gen G r m k = 1 := by
  have hinj : Function.Injective (bvpMap (G := G) r j) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h := congrFun hx
    refine eq_zero_of_gen_eq_zero hconn hr (j := j) ?_ fun k hk ↦ ?_
    · simpa [bvpMap] using h j
    · simpa [bvpMap, hk] using h k
  obtain ⟨m, hm⟩ := (LinearMap.injective_iff_surjective.mp hinj)
    (fun k ↦ if k = j then 0 else 1)
  refine ⟨m, by simpa [bvpMap] using congrFun hm j, fun k hk ↦ ?_⟩
  simpa [bvpMap, hk] using congrFun hm k

/-- `m^{(j)}`: zero at `j`, `(H m^{(j)})_k = 1` for `k ≠ j`; on `V ∖ {j}` this is
`(H^{(j)})^{-1} 1ᵀ` (the reduced generator applied to the all-ones vector). It is unique by
`eq_zero_of_gen_eq_zero`. -/
def hit (hconn : G.Connected) {r : V → ℝ} (hr : ∀ v, 0 < r v) (j : V) : V → ℝ :=
  Classical.choose (exists_hit hconn hr j)

theorem hit_self (hconn : G.Connected) {r : V → ℝ} (hr : ∀ v, 0 < r v) (j : V) :
    hit hconn hr j j = 0 :=
  (Classical.choose_spec (exists_hit hconn hr j)).1

theorem gen_hit (hconn : G.Connected) {r : V → ℝ} (hr : ∀ v, 0 < r v) (j k : V) (hk : k ≠ j) :
    gen G r (hit hconn hr j) k = 1 :=
  (Classical.choose_spec (exists_hit hconn hr j)).2 k hk

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem sum_invariant (r : V → ℝ) (hr : ∀ v, 0 < r v) [Nonempty V] :
    ∑ v, invariant r v = 1 := by
  simp only [invariant, ← sum_div]
  exact div_self (sum_pos (fun v _ ↦ hr v) univ_nonempty).ne'

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem invariant_pos (r : V → ℝ) (hr : ∀ v, 0 < r v) [Nonempty V] (v : V) :
    0 < invariant r v :=
  div_pos (hr v) (sum_pos (fun v _ ↦ hr v) univ_nonempty)

/-- `(H m^{(j)})_j = −(1 − π_j)/π_j`, from `π H = 0`. -/
theorem gen_hit_self (hconn : G.Connected) {r : V → ℝ} (hr : ∀ v, 0 < r v) (j : V) :
    invariant r j * gen G r (hit hconn hr j) j = -(1 - invariant r j) := by
  have : Nonempty V := ⟨j⟩
  have h := sum_invariant_mul_gen (G := G) r (hit hconn hr j)
  rw [← add_sum_erase _ _ (mem_univ j)] at h
  have hrest : ∑ i ∈ univ.erase j, invariant r i * gen G r (hit hconn hr j) i =
      ∑ i ∈ univ.erase j, invariant r i :=
    sum_congr rfl fun i hi ↦ by rw [gen_hit hconn hr j i (ne_of_mem_erase hi), mul_one]
  have hsum := sum_invariant r hr
  rw [← add_sum_erase _ _ (mem_univ j)] at hsum
  linarith

/-- The solution `Q` of the Poisson equation, by the formula (Qz) of Proposition 4.2:
`Q_{ij} = π_j (Σ_l π_l m^{(j)}_l − m^{(j)}_i)`. -/
def poissonQ (hconn : G.Connected) {r : V → ℝ} (hr : ∀ v, 0 < r v) (i j : V) : ℝ :=
  invariant r j * (∑ l, invariant r l * hit hconn hr j l - hit hconn hr j i)

/-- **The Poisson equation** `H Q = I − Π` (paper (eq.Poisson), line 860), column `j`. -/
theorem gen_poissonQ (hconn : G.Connected) {r : V → ℝ} (hr : ∀ v, 0 < r v) (i j : V) :
    gen G r (fun k ↦ poissonQ hconn hr k j) i = (if i = j then 1 else 0) - invariant r j := by
  have hlin : gen G r (fun k ↦ poissonQ hconn hr k j) i =
      -(invariant r j * gen G r (hit hconn hr j) i) := by
    simp only [poissonQ, gen, mul_sum]
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun h _ ↦ by ring
  rw [hlin]
  by_cases hij : i = j
  · subst hij
    rw [gen_hit_self hconn hr i, ite_eq_left rfl]
    ring
  · rw [gen_hit hconn hr j i hij, ite_eq_right hij]
    ring

/-- `Q 1ᵀ = 0` is not needed downstream; we record instead that every column of `Q` has
`π`-mean zero, `Σ_i π_i Q_{ij} = 0`. -/
theorem sum_invariant_mul_poissonQ (hconn : G.Connected) {r : V → ℝ} (hr : ∀ v, 0 < r v)
    (j : V) : ∑ i, invariant r i * poissonQ hconn hr i j = 0 := by
  have : Nonempty V := ⟨j⟩
  simp only [poissonQ, mul_sub, mul_sum, sum_sub_distrib]
  have h1 := sum_invariant r hr
  have : ∑ i, invariant r i * (invariant r j * ∑ l, invariant r l * hit hconn hr j l) =
      invariant r j * ∑ l, invariant r l * hit hconn hr j l := by
    rw [← sum_mul, h1, one_mul]
  simp only [mul_sum] at this
  rw [this]
  rw [sub_eq_zero]
  refine sum_congr rfl fun l _ ↦ by ring

end NonlinearVRJP.Poisson
