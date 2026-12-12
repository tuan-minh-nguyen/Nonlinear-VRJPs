/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The strong construction of the vertex-reinforced jump process (FROZEN)

Source: `paper/main.tex`, Section 2, lines 225–266.

**Status: FROZEN.** The definitions in this file were approved by the author on
2026-12-12 (`lean-proposed-statements-v1`; rulings D1, D2, D4 in `docs/DEVIATIONS.md`).
They must not be edited; a change needs an author-approved versioned successor.
Registered in `frozen/manifest.json`.

Independent mean-one exponential clocks `χ e k` are attached to every directed edge `e`
(`χ e k` is the paper's `χ^e_{k+1}`). The skeleton `(τ_n, X_{τ_n}, L(·, τ_n), 𝔢_n, γ_n − 1)`
is defined by the paper's recursion: from `i = X_{τ_n}` the walk jumps after time
`min_{j ∼ i} 𝔢_n(i, j) / w(L(j, τ_n))` to the minimising neighbour; only `L(i, ·)` grows;
the residual of the used edge is refreshed with the next unused clock, the other
residuals at `i` lose the consumed hazard, and residuals elsewhere are unchanged.

## Main definitions

* `NonlinearVRJP.SkeletonState`: the state after `n` jumps.
* `NonlinearVRJP.SkeletonState.step`: one step of the recursion.
* `NonlinearVRJP.skeleton`: the whole skeleton.
* `NonlinearVRJP.localTime`: `L(v, t)` for real `t`.
* `NonlinearVRJP.totalLocalTime`: `L(v, ∞) ∈ [0, ∞]`.
-/

@[expose] public section

noncomputable section

open SimpleGraph Finset
open scoped ENNReal

namespace NonlinearVRJP

variable {V : Type*}

/-- The state of the skeleton of the VRJP after `n` jumps (paper, lines 229–266). -/
structure SkeletonState (G : SimpleGraph V) where
  /-- The jump time `τ_n`. -/
  time : ℝ
  /-- The position `X_{τ_n}`. -/
  pos : V
  /-- The local times `L(·, τ_n)`. -/
  localTime : V → ℝ
  /-- The residual clocks `𝔢_n(i, j)` on directed edges. -/
  residual : G.Dart → ℝ
  /-- The number of jumps made along each directed edge so far (the paper's `γ_n − 1`). -/
  jumps : G.Dart → ℕ

namespace SkeletonState

variable {G : SimpleGraph V} [G.LocallyFinite]

/-- The ratio `𝔢_n(i, j) / w(L(j, τ_n))` for the current vertex `i = X_{τ_n}` and a
neighbour `j` of `i` (paper, lines 253–257). -/
def ratio (w : ℝ → ℝ) (s : SkeletonState G) (j : G.neighborSet s.pos) : ℝ :=
  s.residual ⟨(s.pos, j), j.2⟩ / w (s.localTime j)

theorem exists_isMin_ratio (hG : ∀ v, (G.neighborSet v).Nonempty) (w : ℝ → ℝ)
    (s : SkeletonState G) :
    ∃ j : G.neighborSet s.pos, ∀ j' : G.neighborSet s.pos, s.ratio w j ≤ s.ratio w j' := by
  have := (hG s.pos).to_subtype
  obtain ⟨j, -, hj⟩ := Finset.univ.exists_min_image (s.ratio w) Finset.univ_nonempty
  exact ⟨j, fun j' ↦ hj j' (Finset.mem_univ _)⟩

/-- The next position `X_{τ_{n+1}} = argmin_{j ∼ i} 𝔢_n(i, j) / w(L(j, τ_n))`.
Ties form a null event; on it a fixed minimiser is chosen (deviation D2). -/
def next (hG : ∀ v, (G.neighborSet v).Nonempty) (w : ℝ → ℝ) (s : SkeletonState G) :
    G.neighborSet s.pos :=
  Classical.choose (s.exists_isMin_ratio hG w)

theorem ratio_next_le (hG : ∀ v, (G.neighborSet v).Nonempty) (w : ℝ → ℝ)
    (s : SkeletonState G) (j : G.neighborSet s.pos) :
    s.ratio w (s.next hG w) ≤ s.ratio w j :=
  Classical.choose_spec (s.exists_isMin_ratio hG w) j

/-- The holding time `τ_{n+1} − τ_n = min_{j ∼ i} 𝔢_n(i, j) / w(L(j, τ_n))`. -/
def holdingTime (hG : ∀ v, (G.neighborSet v).Nonempty) (w : ℝ → ℝ) (s : SkeletonState G) :
    ℝ :=
  s.ratio w (s.next hG w)

open Classical in
/-- One step of the recursion (paper, lines 251–265). -/
def step (hG : ∀ v, (G.neighborSet v).Nonempty) (w : ℝ → ℝ) (χ : G.Dart → ℕ → ℝ)
    (s : SkeletonState G) : SkeletonState G where
  time := s.time + s.holdingTime hG w
  pos := s.next hG w
  localTime := Function.update s.localTime s.pos (s.localTime s.pos + s.holdingTime hG w)
  residual e :=
    if e.fst = s.pos then
      if e.snd = (s.next hG w : V) then χ e (s.jumps e + 1)
      else s.residual e - w (s.localTime e.snd) * s.holdingTime hG w
    else s.residual e
  jumps e := if e.fst = s.pos ∧ e.snd = (s.next hG w : V) then s.jumps e + 1 else s.jumps e

/-- The initial state: `τ_0 = 0`, `X_0 = ρ`, `L(·, 0) = ℓ`, `𝔢_0 = χ_1`, `γ_0 = 1`. -/
def init (ℓ : V → ℝ) (ρ : V) (χ : G.Dart → ℕ → ℝ) : SkeletonState G where
  time := 0
  pos := ρ
  localTime := ℓ
  residual e := χ e 0
  jumps _ := 0

end SkeletonState

variable {G : SimpleGraph V} [G.LocallyFinite]

/-- The skeleton `n ↦ (τ_n, X_{τ_n}, L(·, τ_n), 𝔢_n, γ_n − 1)` of `VRJP(ℓ, w)` started at
`ρ` and driven by the clock array `χ` (`χ e k` is the paper's `χ^e_{k+1}`). -/
def skeleton (hG : ∀ v, (G.neighborSet v).Nonempty) (w : ℝ → ℝ) (ℓ : V → ℝ) (ρ : V)
    (χ : G.Dart → ℕ → ℝ) (n : ℕ) : SkeletonState G :=
  (SkeletonState.step hG w χ)^[n] (SkeletonState.init ℓ ρ χ)

open Classical in
/-- The local time `L(v, t) = ℓ_v + ∫_0^t 1{X_s = v} ds`, written through the skeleton:
`ℓ_v + Σ_n 1{X_{τ_n} = v} (τ_{n+1} ∧ t − τ_n ∧ t)` (deviation D4). -/
def localTime (hG : ∀ v, (G.neighborSet v).Nonempty) (w : ℝ → ℝ) (ℓ : V → ℝ) (ρ : V)
    (χ : G.Dart → ℕ → ℝ) (v : V) (t : ℝ) : ℝ :=
  ℓ v + ∑' n, if (skeleton hG w ℓ ρ χ n).pos = v then
    min (skeleton hG w ℓ ρ χ (n + 1)).time t - min (skeleton hG w ℓ ρ χ n).time t else 0

/-- The total local time `L(v, ∞) = sup_n L(v, τ_n) ∈ [0, ∞]` (deviation D4). -/
def totalLocalTime (hG : ∀ v, (G.neighborSet v).Nonempty) (w : ℝ → ℝ) (ℓ : V → ℝ) (ρ : V)
    (χ : G.Dart → ℕ → ℝ) (v : V) : ℝ≥0∞ :=
  ⨆ n, ENNReal.ofReal ((skeleton hG w ℓ ρ χ n).localTime v)

omit [G.LocallyFinite] in
/-- In a connected graph with at least two vertices every vertex has a neighbour. -/
theorem neighborSet_nonempty_of_connected [Nontrivial V] (h : G.Connected) (v : V) :
    (G.neighborSet v).Nonempty :=
  h.preconnected.exists_adj_of_nontrivial v

end NonlinearVRJP
