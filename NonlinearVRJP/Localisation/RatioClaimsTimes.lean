/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.LocalTime
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Times and events in the proof of Proposition 5.9

We follow `paper/main.tex`, lines 1630–1645 and 1690–1695. For a path of local
times `L`, we write `N` for the sum over the neighbours of `i`. We take infima
in the extended nonnegative reals, so that the infimum of an empty set is infinity.
When evaluating a real local time at an extended time we convert it to a real number.
We prove finiteness of all the times used on the exceptional event, where this
conversion agrees with evaluation at the first hitting time.

The probability estimates in `RatioClaims.lean` are corollaries of Theorem 5.8.
We do not formalise the stopping-time proof of Proposition 5.9 here.
-/

@[expose] public section

noncomputable section

open SimpleGraph Set Filter
open scoped ENNReal

namespace NonlinearVRJP.RatioClaims

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (i : V)
    (L : V → ℝ → ℝ) (ε : ℝ)

/-- The sum of the local times at all neighbours of `i`. -/
def N (t : ℝ) : ℝ := ∑ j : G.neighborSet i, L j t

/-- The event of line 1630. We express the inequality for the extended lower
limit by testing every strictly larger threshold at arbitrarily late times.
In particular, a ratio tending to positive infinity fails this test. -/
def exceptional : Prop :=
  Tendsto (L i) atTop atTop ∧
    ∀ a : ℝ, ε / 2 < a → ∀ b : ℝ, ∃ t ≥ b, L i t / N G i L t < a

/-- The times `Tₙ` of line 1634. The constraint involving `Tₙ₋₁` is redundant
because the threshold for `N` increases with `n`. -/
def T : ℕ → ℝ≥0∞
  | 0 => 0
  | n + 1 => sInf (ENNReal.ofReal '' {t : ℝ | 0 ≤ t ∧ L i t ≤ ε * N G i L t ∧
      ((n : ℝ) + 1) ^ 2 ≤ N G i L t})

/-- The square root of the neighbourhood local time at `Tₙ`. -/
def ν (n : ℕ) : ℝ := Real.sqrt (N G i L (T G i L ε n).toReal)

/-- The first time the neighbourhood local time reaches the level `(νₙ + k)²`. -/
def σ (n k : ℕ) : ℝ≥0∞ :=
  sInf (ENNReal.ofReal '' {t : ℝ | 0 ≤ t ∧ N G i L t = (ν G i L ε n + k) ^ 2})

/-- The local time at `i` divided by the neighbourhood local time at the level. -/
def γ (n k : ℕ) : ℝ :=
  L i (σ G i L ε n k).toReal / (ν G i L ε n + k) ^ 2

/-- The increase of the local time at `i` between successive levels. -/
def Δ (n k : ℕ) : ℝ :=
  L i (σ G i L ε n (k + 1)).toReal - L i (σ G i L ε n k).toReal

/-- The event of line 1637. -/
def A (n k : ℕ) : Prop := γ G i L ε n k ≤ ε

/-- The constant fixed in line 1638 in terms of the scaling constants `C` and `β`. -/
def q (C β : ℝ) : ℝ := 4 * C * (2 * (G.degree i : ℝ)) ^ β

/-- The event of line 1691. -/
def D (C β : ℝ) (n k : ℕ) : Prop :=
  γ G i L ε n (k + 1) ≤ γ G i L ε n k *
    (1 - 2 / (1 + ν G i L ε n + k) * (1 - q G i C β * γ G i L ε n k ^ (β - 1)) +
      1 / (1 + ν G i L ε n + k) ^ 2)

/-- The definition of `T` agrees with the recursive definition in the manuscript. -/
theorem T_succ (n : ℕ) :
    T G i L ε (n + 1) = sInf (ENNReal.ofReal '' {t : ℝ |
      0 ≤ t ∧ T G i L ε n ≤ ENNReal.ofReal t ∧ L i t ≤ ε * N G i L t ∧
        ((n : ℝ) + 1) ^ 2 ≤ N G i L t}) := by
  rw [T]
  congr 2
  ext t
  refine ⟨fun h ↦ ⟨h.1, ?_, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
  cases n with
  | zero => exact zero_le
  | succ n =>
    rw [T]
    apply sInf_le
    refine ⟨t, ⟨h.1, h.2.1, ?_⟩, rfl⟩
    refine le_trans ?_ h.2.2
    rw [Nat.cast_succ]
    gcongr
    exact le_add_of_nonneg_right zero_le_one

/-- For a nonempty closed set of nonnegative times, we attain the first time. -/
theorem hitting_time_mem {s : Set ℝ} (hc : IsClosed s) (hne : s.Nonempty)
    (hs : ∀ t ∈ s, 0 ≤ t) :
    sInf (ENNReal.ofReal '' s) ≠ ⊤ ∧ (sInf (ENNReal.ofReal '' s)).toReal ∈ s := by
  have hb : BddBelow s := ⟨0, fun t ht ↦ hs t ht⟩
  have h := hc.csInf_mem hne hb
  have he : sInf (ENNReal.ofReal '' s) = ENNReal.ofReal (sInf s) := by
    refine le_antisymm (sInf_le ⟨sInf s, h, rfl⟩) (le_sInf ?_)
    rintro _ ⟨t, ht, rfl⟩
    exact ENNReal.ofReal_le_ofReal (csInf_le hb ht)
  rw [he, ENNReal.toReal_ofReal (hs _ h)]
  exact ⟨ENNReal.ofReal_ne_top, h⟩

variable {G i L ε}

/-- On the exceptional event we can find a low ratio with arbitrarily large
neighbourhood local time. -/
theorem exists_low_ratio (he : 0 < ε) (h : exceptional G i L ε)
    (hp : ∀ t ≥ 0, 0 < N G i L t) (b : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ L i t ≤ ε * N G i L t ∧ b ≤ N G i L t := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp (h.1.eventually (eventually_ge_atTop (ε * b)))
  obtain ⟨t, ht, hlt⟩ := h.2 ε (by linarith) (max 0 a)
  obtain ⟨ht₀, hta⟩ := max_le_iff.mp ht
  have hle := (div_lt_iff₀ (hp t ht₀)).mp hlt
  exact ⟨t, ht₀, hle.le, (mul_le_mul_iff_right₀ he).mp ((ha t hta).trans hle.le)⟩

/-- We check that the times and levels in lines 1634–1635 are well defined
on the exceptional event for continuous, positive, nondecreasing local times. -/
theorem finite_levels (he : 0 < ε) (h : exceptional G i L ε)
    (hi : Continuous (L i)) (hc : Continuous (N G i L)) (hm : Monotone (N G i L))
    (hp : ∀ t ≥ 0, 0 < N G i L t) (n k : ℕ) :
    T G i L ε n ≠ ⊤ ∧ (n : ℝ) ≤ ν G i L ε n ∧ σ G i L ε n k ≠ ⊤ ∧
      N G i L (σ G i L ε n k).toReal = (ν G i L ε n + k) ^ 2 ∧
      γ G i L ε n k = L i (σ G i L ε n k).toReal / N G i L (σ G i L ε n k).toReal := by
  have ht : T G i L ε n ≠ ⊤ ∧ (n : ℝ) ^ 2 ≤ N G i L (T G i L ε n).toReal := by
    cases n with
    | zero => simpa [T] using (hp 0 le_rfl).le
    | succ n =>
      let b := ((n : ℝ) + 1) ^ 2
      have hs : IsClosed {t : ℝ | 0 ≤ t ∧ L i t ≤ ε * N G i L t ∧ b ≤ N G i L t} :=
        isClosed_Ici.inter ((isClosed_le hi (continuous_const.mul hc)).inter
          (isClosed_le continuous_const hc))
      obtain ⟨ht, hmem⟩ := hitting_time_mem hs (exists_low_ratio he h hp b) (fun _ ht ↦ ht.1)
      rw [Nat.cast_succ, T]
      exact ⟨ht, hmem.2.2⟩
  have hv : (n : ℝ) ≤ ν G i L ε n := by
    simpa only [Real.sqrt_sq (Nat.cast_nonneg n), ν] using Real.sqrt_le_sqrt ht.2
  let d := (ν G i L ε n + k) ^ 2
  have hd : N G i L 0 ≤ d := by
    refine (hm (ENNReal.toReal_nonneg (a := T G i L ε n))).trans ?_
    calc
      _ = ν G i L ε n ^ 2 := (Real.sq_sqrt (hp _ ENNReal.toReal_nonneg).le).symm
      _ ≤ d := by
        unfold d
        have hv₀ := (Nat.cast_nonneg n).trans hv
        gcongr
        exact le_add_of_nonneg_right (Nat.cast_nonneg k)
  obtain ⟨u, hu, -, hd'⟩ := exists_low_ratio he h hp d
  obtain ⟨s, hs, heq⟩ := intermediate_value_Icc hu hc.continuousOn ⟨hd, hd'⟩
  have hmem : {t : ℝ | 0 ≤ t ∧ N G i L t = d}.Nonempty := ⟨s, hs.1, heq⟩
  obtain ⟨hσ, hσ'⟩ := hitting_time_mem
    (isClosed_Ici.inter (isClosed_eq hc continuous_const)) hmem (fun _ ht ↦ ht.1)
  have hx : N G i L (σ G i L ε n k).toReal = d := hσ'.2
  exact ⟨ht.1, hv, hσ, hx, by rw [hx]; rfl⟩

end NonlinearVRJP.RatioClaims
