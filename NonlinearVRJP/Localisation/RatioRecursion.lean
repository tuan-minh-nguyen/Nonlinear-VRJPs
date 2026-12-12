/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Localisation.RatioClaimsTimes
public import Mathlib.MeasureTheory.Measure.Real
import NonlinearVRJP.Appendix.RecursiveDecay
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From Claim 1 to Claim 2 in the proof of Proposition 5.9

We follow `paper/main.tex`, lines 1690–1731. We first prove the recursion
on any event on which we have the initial ratio bound and the probability
estimate in Claim 1. We then verify the initial bound on the exceptional
event of line 1630 and apply Lemma B.4. We do not assume uniqueness of the
vertex with infinite local time.
-/

public section

open SimpleGraph Set Filter MeasureTheory
open scoped ENNReal

namespace NonlinearVRJP.RatioClaims

variable {V Ω : Type*} {G : SimpleGraph V} [G.LocallyFinite] {i : V}
  {ε C β : ℝ} {L : V → ℝ → ℝ} {n k : ℕ}

/-- For all sufficiently large `n`, almost surely none of the events indexed
by `k` occurs. We sum the geometric bounds and apply Borel–Cantelli. -/
theorem ae_eventually_forall_notMem_of_exp [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {E : ℕ → ℕ → Set Ω} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, P.real (E n k) ≤ Real.exp (-c * ((n : ℝ) + k))) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ k, ω ∉ E n k := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  let f (n : ℕ) := ENNReal.ofReal (Real.exp (-c * n))
  have hs : ∑' n, f n ≠ ⊤ :=
    (Real.summable_exp_nat_mul_of_ge (neg_lt_zero.mpr hc)
      (f := fun n ↦ (n : ℝ)) (fun _ ↦ le_rfl)).tsum_ofReal_ne_top
  let F (n : ℕ) := if N ≤ n then ⋃ k, E n k else ∅
  have hF (n : ℕ) : P (F n) ≤ f n * ∑' k, f k := by
    unfold F
    split_ifs with hn
    · rw [← ENNReal.tsum_mul_left]
      refine (measure_iUnion_le _).trans (tsum_le_tsum fun k ↦ ?_)
      have hb := ENNReal.ofReal_le_ofReal (hN n hn k)
      rw [ofReal_measureReal (measure_ne_top P _), mul_add, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le] at hb
      exact hb
    · simp
  have hsum : ∑' n, P (F n) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hF)
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top hs hs
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [eventually_ge_atTop N, hω] with n hn hωn
  intro k hk
  exact hωn (by rw [show F n = ⋃ k, E n k from ite_eq_left hn]; exact mem_iUnion.mpr ⟨k, hk⟩)

private theorem ratio_step {x y u v Q : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hβ : 1 < β) (hq : 0 < Q) (hu : y = u / x ^ 2)
    (hv : v - u ≤ 2 * Q * x * y ^ β) :
    v / (x + 1) ^ 2 ≤
      y * (1 - 2 / (x + 1) * (1 - Q * y ^ (β - 1)) + 1 / (x + 1) ^ 2) := by
  have hu' := (eq_div_iff (pow_ne_zero 2 hx.ne')).mp hu
  have hy' : y ^ β = y ^ (β - 1) * y := by
    simpa only [sub_add_cancel] using
      Real.rpow_add_one' (y := β - 1) hy (by linarith)
  rw [div_le_iff₀ (by positivity : 0 < (x + 1) ^ 2)]
  calc
    v ≤ y * x ^ 2 + 2 * Q * x * y ^ β := by linarith only [hv, hu']
    _ ≤ y * x ^ 2 + 2 * Q * (x + 1) * y ^ β := by
      gcongr
      exact le_add_of_nonneg_right zero_le_one
    _ = _ := by rw [hy']; field_simp; ring

/-- We divide the estimate on the increment by the square of the new level
as in lines 1697–1704. -/
theorem D_of_increment_le (hβ : 1 < β) (hq : 0 < q G i C β)
    (hν : 0 < ν G i L ε n) (hg : 0 ≤ γ G i L ε n k)
    (hd : Δ G i L ε n k ≤ 2 * q G i C β * (ν G i L ε n + k) * γ G i L ε n k ^ β) :
    D G i L ε C β n k := by
  have h := ratio_step (x := ν G i L ε n + k) (by positivity) hg hβ hq rfl hd
  simpa only [D, γ, Nat.cast_succ, add_assoc, add_comm, add_left_comm] using h

private theorem small_ratio {x Q : ℝ} (hβ : 1 < β) (hq : 0 < Q)
    (hx : 0 ≤ x) (he : x ≤ (2 * Q) ^ (-1 / (β - 1))) :
    Q * x ^ (β - 1) ≤ 1 / 2 := by
  have hβ' : 0 < β - 1 := by linarith
  have hp : 0 < 2 * Q := by positivity
  have h := Real.rpow_le_rpow hx he hβ'.le
  rw [← Real.rpow_mul hp.le, div_mul_cancel₀ _ hβ'.ne', Real.rpow_neg_one] at h
  have hh := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_inv_cancel₀ hp.ne'] at hh
  linarith only [hh]

private theorem correction_le {x Q y : ℝ} (hx : 1 ≤ x) (hy : Q * y ≤ 1 / 2) :
    1 / x ^ 2 ≤ 2 / x * (1 - Q * y) := by
  have hp : 0 < x := by linarith
  calc
    1 / x ^ 2 ≤ 1 / x := by gcongr; nlinarith
    _ = 2 / x * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- We prove the inclusion in lines 1709–1718. -/
theorem A_succ_of_D (hβ : 1 < β) (hq : 0 < q G i C β)
    (he : ε ≤ (2 * q G i C β) ^ (-1 / (β - 1))) (hg : 0 ≤ γ G i L ε n k)
    (ha : A G i L ε n k) (hd : D G i L ε C β n k) : A G i L ε n (k + 1) := by
  have hs := small_ratio hβ hq hg (le_trans ha he)
  have hx : 1 ≤ 1 + ν G i L ε n + k := by
    exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg k))
  have hb := correction_le hx hs
  exact le_trans hd ((mul_le_of_le_one_right hg (by linarith only [hb])).trans ha)

variable [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {B : Set Ω}
  {X : Ω → V → ℝ → ℝ}

/-- **Claim 2 from Claim 1** on an arbitrary event `B`. We assume the bound
from line 1644 on the intersection with `B` and the initial ratio bound
there. The conclusion is simultaneous in all levels `k`. -/
theorem ratio_claim_two_of_one (hβ : 1 < β) (hq : 0 < q G i C β)
    (he : ε ≤ (2 * q G i C β) ^ (-1 / (β - 1)))
    (hstart : ∀ᵐ ω ∂P, ω ∈ B → ∀ᶠ n : ℕ in atTop,
      0 < ν G i (X ω) ε n ∧ A G i (X ω) ε n 0 ∧ ∀ k, 0 ≤ γ G i (X ω) ε n k)
    (hclaim : ∃ c₁ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      P.real {ω | ω ∈ B ∧ A G i (X ω) ε n k ∧
        2 * q G i C β * (ν G i (X ω) ε n + k) * γ G i (X ω) ε n k ^ β ≤
          Δ G i (X ω) ε n k} ≤ Real.exp (-c₁ * ((n : ℝ) + k))) :
    ∀ᵐ ω ∂P, ω ∈ B → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, D G i (X ω) ε C β n k := by
  obtain ⟨c₁, hc, h⟩ := hclaim
  filter_upwards [hstart, ae_eventually_forall_notMem_of_exp hc h] with ω hs hω
  intro hB
  filter_upwards [hs hB, hω] with n hn he'
  have hd (k : ℕ) (ha : A G i (X ω) ε n k) : D G i (X ω) ε C β n k :=
    D_of_increment_le hβ hq hn.1 (hn.2.2 k) (le_of_not_ge fun hge ↦ he' k ⟨hB, ha, hge⟩)
  intro k
  apply hd
  induction k with
  | zero => exact hn.2.1
  | succ k ih => exact A_succ_of_D hβ hq he (hn.2.2 k) ih (hd k ih)

/-- On the event of line 1630 we verify the inclusion in line 1638 for
positive `n`. At the first visit to the neighbourhood level reached at `T n`,
the local time at `i` cannot exceed its value at `T n`. -/
theorem initial_ratio (he : 0 < ε) (h : exceptional G i L ε)
    (hi : Continuous (L i)) (hmi : Monotone (L i))
    (hc : Continuous (N G i L)) (hp : ∀ t ≥ 0, 0 < N G i L t) (hn : 0 < n) :
    A G i L ε n 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let b := ((m : ℝ) + 1) ^ 2
  have hs : IsClosed {t : ℝ | 0 ≤ t ∧ L i t ≤ ε * N G i L t ∧ b ≤ N G i L t} :=
    isClosed_Ici.inter ((isClosed_le hi (continuous_const.mul hc)).inter
      (isClosed_le continuous_const hc))
  have ht : T G i L ε (m + 1) ≠ ⊤ ∧
      L i (T G i L ε (m + 1)).toReal ≤ ε * N G i L (T G i L ε (m + 1)).toReal := by
    obtain ⟨hT, hT'⟩ := hitting_time_mem hs (exists_low_ratio he h hp b) (fun _ ht ↦ ht.1)
    exact ⟨hT, hT'.2.1⟩
  have hpos := hp (T G i L ε (m + 1)).toReal ENNReal.toReal_nonneg
  have hlevel : (ν G i L ε (m + 1) + (↑(0 : ℕ) : ℝ)) ^ 2 =
      N G i L (T G i L ε (m + 1)).toReal := by
    rw [Nat.cast_zero, add_zero, ν, Real.sq_sqrt hpos.le]
  have hσ : σ G i L ε (m + 1) 0 ≤ T G i L ε (m + 1) := by
    apply sInf_le
    exact ⟨_, ⟨ENNReal.toReal_nonneg, hlevel.symm⟩, ENNReal.ofReal_toReal ht.1⟩
  rw [A, γ, hlevel, div_le_iff₀ hpos]
  exact (hmi (ENNReal.toReal_mono ht.1 hσ)).trans ht.2

/-- We specialise the deduction of Claim 2 to the exceptional event of
line 1630, for positive, continuous and nondecreasing local times. -/
theorem ratio_claim_two_of_one_exceptional (hβ : 1 < β) (hq : 0 < q G i C β)
    (hε : 0 < ε) (he : ε ≤ (2 * q G i C β) ^ (-1 / (β - 1)))
    (hpath : ∀ᵐ ω ∂P, Continuous (X ω i) ∧ Monotone (X ω i) ∧
      Continuous (N G i (X ω)) ∧ Monotone (N G i (X ω)) ∧
      ∀ t ≥ 0, 0 < X ω i t ∧ 0 < N G i (X ω) t)
    (hclaim : ∃ c₁ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      P.real {ω | exceptional G i (X ω) ε ∧ A G i (X ω) ε n k ∧
        2 * q G i C β * (ν G i (X ω) ε n + k) * γ G i (X ω) ε n k ^ β ≤
          Δ G i (X ω) ε n k} ≤ Real.exp (-c₁ * ((n : ℝ) + k))) :
    ∀ᵐ ω ∂P, exceptional G i (X ω) ε →
      ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, D G i (X ω) ε C β n k := by
  refine ratio_claim_two_of_one (B := {ω | exceptional G i (X ω) ε}) hβ hq he ?_ hclaim
  filter_upwards [hpath] with ω hω
  obtain ⟨hi, hmi, hc, -, hp⟩ := hω
  intro h
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  refine ⟨Real.sqrt_pos.2 (hp _ ENNReal.toReal_nonneg).2,
    initial_ratio hε h hi hmi hc (fun t ht ↦ (hp t ht).2) hn, fun k ↦ ?_⟩
  exact div_nonneg (hp _ ENNReal.toReal_nonneg).1.le (sq_nonneg _)

/-- With `p = 2` and the shifted parameter `1 + ν n` in Lemma B.4, we bound
the local time at successive levels as in lines 1728–1729. -/
theorem isBoundedUnder_localTime_of_D (hβ : 1 < β) (hq : 0 < q G i C β)
    (he : ε ≤ (2 * q G i C β) ^ (-1 / (β - 1))) (hν : 0 < ν G i L ε n)
    (ha : A G i L ε n 0) (hg : ∀ k, 0 < γ G i L ε n k)
    (hd : ∀ k, D G i L ε C β n k) :
    IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ L i (σ G i L ε n k).toReal) := by
  let u := 1 + ν G i L ε n
  have hu : 0 < u := by unfold u; positivity
  let r (k : ℕ) := 1 / (u + k) ^ 2
  have hsum : Summable r := by
    refine ((Real.summable_one_div_nat_add_rpow u 2).mpr one_lt_two).congr fun k ↦ ?_
    rw [abs_of_pos (by positivity : 0 < (k : ℝ) + u), Real.rpow_two, add_comm]
  have ha' : γ G i L ε n 0 < (q G i C β) ^ (-1 / (β - 1)) := by
    refine lt_of_le_of_lt (le_trans ha he) (Real.rpow_lt_rpow_of_neg hq ?_ ?_)
    · linarith
    · exact div_neg_of_neg_of_pos neg_one_lt_zero (sub_pos.mpr hβ)
  have hr (k : ℕ) : r k ≤ 2 / (u + k) * (1 - q G i C β * γ G i L ε n 0 ^ (β - 1)) := by
    have hk : 1 ≤ u + k := (le_add_of_nonneg_right hν.le).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg k))
    exact correction_le hk (small_ratio hβ hq (hg 0).le (le_trans ha he))
  have hb := isBoundedUnder_rpow_mul_of_recursion hβ hu one_lt_two hq
    (γ G i L ε n) r hg ha' hd hsum hr
  apply hb.mono_le
  refine Eventually.of_forall fun k ↦ ?_
  have hpos : 0 < ν G i L ε n + k := by positivity
  simp only [Real.rpow_two]
  calc
    L i (σ G i L ε n k).toReal = (ν G i L ε n + k) ^ 2 * γ G i L ε n k :=
      (mul_div_cancel₀ _ (pow_ne_zero 2 hpos.ne')).symm
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (hg k).le
      exact pow_le_pow_left₀ hpos.le
        (add_le_add_left (le_add_of_nonneg_left zero_le_one) _) 2

/-- On a path in the exceptional event the levels are reached at arbitrarily
late times. We therefore contradict divergence of the local time at `i`
using the bound from Lemma B.4. -/
theorem not_exceptional_of_D (hβ : 1 < β) (hq : 0 < q G i C β)
    (hε : 0 < ε) (he : ε ≤ (2 * q G i C β) ^ (-1 / (β - 1)))
    (hi : Continuous (L i)) (hmi : Monotone (L i))
    (hc : Continuous (N G i L)) (hm : Monotone (N G i L))
    (hp : ∀ t ≥ 0, 0 < L i t ∧ 0 < N G i L t)
    (hn : 0 < n) (hd : ∀ k, D G i L ε C β n k) :
    ¬ exceptional G i L ε := by
  intro h
  have hp' (t : ℝ) (ht : 0 ≤ t) := (hp t ht).2
  have hν : 0 < ν G i L ε n := Real.sqrt_pos.2 (hp' _ ENNReal.toReal_nonneg)
  have hg (k : ℕ) : 0 < γ G i L ε n k :=
    div_pos (hp _ ENNReal.toReal_nonneg).1 (pow_pos (by positivity) 2)
  have ha := initial_ratio hε h hi hmi hc hp' hn
  obtain ⟨b, hb⟩ := isBoundedUnder_localTime_of_D hβ hq he hν ha hg hd
  have hx : Tendsto (fun k : ℕ ↦ ν G i L ε n + k) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ le_add_of_nonneg_left hν.le) tendsto_natCast_atTop_atTop
  have hσ : Tendsto (fun k : ℕ ↦ (σ G i L ε n k).toReal) atTop atTop := by
    refine tendsto_atTop.2 fun t ↦ ?_
    filter_upwards [((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hx).eventually
      (eventually_gt_atTop (N G i L t))] with k hk
    have heq := (finite_levels hε h hi hc hm hp' n k).2.2.2.1
    exact le_of_not_gt fun hlt ↦ hk.not_ge (heq.ge.trans (hm hlt.le))
  obtain ⟨k, h₁, h₂⟩ := ((eventually_map.mp hb).and
    ((h.1.comp hσ).eventually (eventually_gt_atTop b))).exists
  exact h₂.not_ge h₁

omit [IsFiniteMeasure P] in
/-- Given Claim 2, we prove the zero probability assertion in line 1731.
We need only one positive `n` for which the recursion holds at every level. -/
theorem measure_exceptional_zero_of_claim_two (hβ : 1 < β) (hq : 0 < q G i C β)
    (hε : 0 < ε) (he : ε ≤ (2 * q G i C β) ^ (-1 / (β - 1)))
    (hpath : ∀ᵐ ω ∂P, Continuous (X ω i) ∧ Monotone (X ω i) ∧
      Continuous (N G i (X ω)) ∧ Monotone (N G i (X ω)) ∧
      ∀ t ≥ 0, 0 < X ω i t ∧ 0 < N G i (X ω) t)
    (hclaim : ∀ᵐ ω ∂P, exceptional G i (X ω) ε →
      ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, D G i (X ω) ε C β n k) :
    P {ω | exceptional G i (X ω) ε} = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hpath, hclaim] with ω hp hd
  intro h
  obtain ⟨n, hn, hD⟩ := ((eventually_gt_atTop (0 : ℕ)).and (hd h)).exists
  exact not_exceptional_of_D hβ hq hε he hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hn hD h

/-- We complete the proof of the zero probability assertion of Proposition 5.9
from Claim 1, without any non-convergence or uniqueness hypothesis. -/
theorem measure_exceptional_zero_of_claim_one (hβ : 1 < β) (hq : 0 < q G i C β)
    (hε : 0 < ε) (he : ε ≤ (2 * q G i C β) ^ (-1 / (β - 1)))
    (hpath : ∀ᵐ ω ∂P, Continuous (X ω i) ∧ Monotone (X ω i) ∧
      Continuous (N G i (X ω)) ∧ Monotone (N G i (X ω)) ∧
      ∀ t ≥ 0, 0 < X ω i t ∧ 0 < N G i (X ω) t)
    (hclaim : ∃ c₁ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      P.real {ω | exceptional G i (X ω) ε ∧ A G i (X ω) ε n k ∧
        2 * q G i C β * (ν G i (X ω) ε n + k) * γ G i (X ω) ε n k ^ β ≤
          Δ G i (X ω) ε n k} ≤ Real.exp (-c₁ * ((n : ℝ) + k))) :
    P {ω | exceptional G i (X ω) ε} = 0 :=
  measure_exceptional_zero_of_claim_two hβ hq hε he hpath
    (ratio_claim_two_of_one_exceptional hβ hq hε he hpath hclaim)

end NonlinearVRJP.RatioClaims
