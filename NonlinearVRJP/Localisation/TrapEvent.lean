/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Localisation.TrapLaw

/-!
# Clock conditions for confinement to a ball of radius one

For the confinement estimate in `paper/main.tex`, lines 393–468, we specify the
clock conditions at a vertex and its neighbours. We impose no conditions on
the clocks with initial vertex outside this ball.
-/

@[expose] public section

open SimpleGraph

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V}

/-- At the centre `v`, we require the lower bound on the outgoing clock sums.
At each neighbour, we require the bound on the weighted return times and a
large first clock for each directed edge leading elsewhere. -/
def trapEvent (w : ℝ → ℝ) (c M : ℝ) (K : ℕ) (v : V) : Set (G.Dart → ℕ → ℝ) :=
  {χ | (∀ e : G.Dart, e.fst = v → χ e ∈ trapOut K) ∧
    (∀ e : G.Dart, e.snd = v → χ e ∈ trapBack w c M K) ∧
    (∀ e : G.Dart, G.Adj v e.fst → e.snd ≠ v → χ e ∈ trapAway w M)}

end NonlinearVRJP
