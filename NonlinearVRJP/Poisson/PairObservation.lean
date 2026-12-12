/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.PairValue
import NonlinearVRJP.Construction.PositionPath
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Recovering the two compensators from observations

In Proposition 5.1(a) (`paper/main.tex`, lines 874–888 and 897–924),
we need both the random variable at a fixed time and the increment at
a variable time in a holding interval. We construct one measurable
function of an observation and time, valid whenever the observation
records the path strictly before that time.
-/

public section

open Filter MeasureTheory Set SimpleGraph

namespace NonlinearVRJP

open Poisson

variable {Ω V : Type*} [MeasurableSpace Ω]

private lemma measurable_integral_Ioc {f : Ω × ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun p : Ω × ℝ ↦ ∫ u in Ioc (0 : ℝ) p.2, f (p.1, u)) := by
  let D := {x : (Ω × ℝ) × ℝ | x.2 ≤ x.1.2}
  have hD : MeasurableSet D := measurableSet_le measurable_snd measurable_fst.snd
  have hF := ((hf.comp (measurable_fst.fst.prodMk measurable_snd)).indicator hD).stronglyMeasurable
  convert (hF.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable using 1
  ext p
  change _ = ∫ u in Ioi (0 : ℝ), (Iic p.2).indicator (fun s ↦ f (p.1, s)) u
  rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]

/-- A path constant on a right neighbourhood of u visits v at u precisely
when it visits v throughout a sufficiently short rational interval to
the right of u. -/
private lemma exists_measurable_visits [DecidableEq V] (Z : Ω → ℝ → V)
    (hZ : ∀ u : ℝ, 0 ≤ u → ∀ v, MeasurableSet {ω | Z ω u = v}) :
    ∃ Y : V → Ω × ℝ → ℝ, (∀ v, Measurable (Y v)) ∧ ∀ ω u v, 0 ≤ u →
      (∃ a > u, ∀ r ∈ Ioo u a, Z ω r = Z ω u) →
      Y v (ω,u) = if Z ω u = v then 1 else 0 := by
  let D := fun v ↦ ⋃ q : ℚ, {p : Ω × ℝ | p.2 < (q : ℝ)} ∩
    ⋂ r : ℚ, ⋂ (_ : (r : ℝ) ∈ Ioo 0 (q : ℝ)),
      {p : Ω × ℝ | (r : ℝ) ≤ p.2} ∪ {p | Z p.1 r = v}
  have hD (v) : MeasurableSet (D v) := by
    refine MeasurableSet.iUnion fun q ↦ (measurableSet_lt measurable_snd measurable_const).inter
      (MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun hr ↦ ?_)
    exact (measurableSet_le measurable_const measurable_snd).union (measurable_fst (hZ _ hr.1.le v))
  refine ⟨fun v ↦ (D v).indicator (fun _ ↦ 1),
    fun v ↦ measurable_const.indicator (hD v), ?_⟩
  rintro ω u v hu ⟨a, ha, he⟩
  have h : (ω,u) ∈ D v ↔ Z ω u = v := by
    constructor
    · intro hx
      obtain ⟨q, hq, hr⟩ := mem_iUnion.mp hx
      obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (lt_min ha (show u < (q : ℝ) from hq))
      obtain ⟨hr₃, hr₄⟩ := lt_min_iff.mp hr₂
      exact (he _ ⟨hr₁, hr₃⟩).symm.trans
        ((mem_iInter₂.mp hr r ⟨hu.trans_lt hr₁, hr₄⟩).resolve_left hr₁.not_ge)
    intro hx
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn ha
    refine mem_iUnion.mpr ⟨q, hq, mem_iInter₂.mpr fun r hr ↦ ?_⟩
    rcases le_or_gt (r : ℝ) u with hr' | hr'
    · exact Or.inl hr'
    exact Or.inr ((he _ ⟨hr', hr.2.trans hq'⟩).trans hx)
  by_cases hx : Z ω u = v
  · exact (indicator_of_mem (h.mpr hx) _).trans (ite_eq_left hx).symm
  exact (indicator_of_notMem (mt h.mp hx) _).trans (ite_eq_right hx).symm

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [G.LocallyFinite] [DecidableRel G.Adj] {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ}
  (hconn : G.Connected) (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v)
  (hC : ContDiffOn ℝ 1 w (Ici c)) (ρ : V)

include hconn hw hc hC in
/-- We prescribe the terminal vertex separately. In particular we may
evaluate the function with either the departure or the arrival vertex at
a jump, even when the observation stops just before the jump. -/
theorem exists_measurable_pairAt (hG : ∀ v, (G.neighborSet v).Nonempty)
    (i j : V) (sq : Bool) (Z : Ω → ℝ → V)
    (hZ : ∀ u : ℝ, 0 ≤ u → ∀ v, MeasurableSet {ω | Z ω u = v}) :
    ∃ f : V → Ω × ℝ → ℝ, (∀ k, Measurable (f k)) ∧
      ∀ (ω : Ω) (χ : G.Dart → ℕ → ℝ), (∀ e n, 0 ≤ χ e n) →
        Tendsto (fun n ↦ (skeleton hG w ℓ ρ χ n).time) atTop atTop →
        ∀ t : ℝ, 0 ≤ t → (∀ u ∈ Ioo 0 t, Z ω u = position hG w ℓ ρ χ u) →
          ∀ k, f k (ω,t) = pairAt hG c w ℓ ρ χ i j sq k t := by
  obtain ⟨Y, hY, he⟩ := exists_measurable_visits Z hZ
  let J := fun (p : Ω × ℝ) v ↦ max c (ℓ v + ∫ u in Ioc (0 : ℝ) p.2, Y v (p.1, u))
  have hJ : Measurable J := Measurable.of_eval fun v ↦
    measurable_const.max (measurable_const.add (measurable_integral_Ioc (hY v)))
  have hF {F : (V → ℝ) → ℝ} (h : ContinuousOn F {z | ∀ v, c ≤ z v}) :
      Measurable (fun p ↦ F (J p)) := by
    let C := fun z : V → ℝ ↦ fun v ↦ max c (z v)
    have hC' : Continuous C := continuous_pi fun v ↦ continuous_const.max (continuous_apply v)
    have hCJ (p) : C (J p) = J p := funext fun v ↦ max_eq_right (le_max_left _ _)
    convert ((h.comp_continuous hC' (fun z v ↦ le_max_left _ _)).measurable.comp hJ) using 1
    exact funext fun p ↦ congrArg F (hCJ p).symm
  let A := fun (F : V → (V → ℝ) → ℝ) (p : Ω × ℝ) ↦
    ∫ u in Ioc (0 : ℝ) p.2, ∑ v, Y v (p.1, u) * F v (J (p.1, u))
  have hA {F : V → (V → ℝ) → ℝ} (h : ∀ k, ContinuousOn (F k) {z | ∀ v, c ≤ z v}) :
      Measurable (A F) :=
    measurable_integral_Ioc (f := fun p ↦ ∑ v, Y v p * F v (J p))
      (Finset.measurable_fun_sum _ fun v _ ↦ (hY v).mul (hF (h v)))
  let B := fun k p ↦ phiAt G (fun v ↦ w (J p v)) i j k - phiAt G (fun v ↦ w (ℓ v)) i j ρ -
    A (phiGenerator G c w i j) p
  have hB (k) : Measurable (B k) :=
    ((hF (contDiffOn_phiAt hconn hw hC i j k).continuousOn).sub measurable_const).sub
      (hA (continuousOn_phiGenerator hconn hw hC i j))
  refine ⟨fun k p ↦ if sq then (B k p) ^ 2 - A (bracketAtVertex G w i j) p else B k p, ?_, ?_⟩
  · intro k
    cases sq
    · exact hB k
    exact ((hB k).pow_const 2).sub (hA (continuousOn_bracketAtVertex hconn hw hC i j))
  intro ω χ hχ hd t ht hx k
  let X := position hG w ℓ ρ χ
  let L := fun u v ↦ localTime hG w ℓ ρ χ v u
  have hy (u) (hu : u ∈ Ioo 0 t) (v) : Y v (ω,u) = if X u = v then 1 else 0 := by
    obtain ⟨n, hl, hr⟩ := exists_holding_interval_right rfl hd hu.1.le
    rw [he ω u v hu.1.le, hx u hu]
    refine ⟨_, lt_min hu.2 hr, fun r h ↦ ?_⟩
    obtain ⟨hr₁, hr₂⟩ := lt_min_iff.mp h.2
    rw [hx r ⟨hu.1.trans h.1, hr₁⟩, hx u hu]
    exact (position_between_jumps hw hc hχ (hl.trans h.1.le) hr₂).trans
      (position_between_jumps hw hc hχ hl hr).symm
  have hj (u) (hu : u ∈ Icc 0 t) : J (ω,u) = L u := by
    ext v
    have hi : (∫ s in Ioc (0 : ℝ) u, Y v (ω,s)) = L u v - ℓ v := by
      rw [← intervalIntegral.integral_of_le hu.1]
      have hi := integral_occupation hw hc hχ hd v hu.1 (continuousOn_const (c := (1 : ℝ)))
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hi
      exact (intervalIntegral.integral_congr_Ioo_of_le hu.1
        (fun s hs ↦ hy s ⟨hs.1, hs.2.trans_le hu.2⟩ v)).trans hi
    change max c (ℓ v + ∫ s in Ioc (0 : ℝ) u, Y v (ω,s)) = _
    rw [hi, add_sub_cancel, max_eq_right ((hc v).trans (localTime_mem_Icc hw hc hχ v hu.1).1)]
  have ha (F : V → (V → ℝ) → ℝ) :
      A F (ω,t) = ∫ u in (0 : ℝ)..t, F (X u) (L u) := by
    change (∫ u in Ioc (0 : ℝ) t, ∑ v, Y v (ω,u) * F v (J (ω,u))) = _
    rw [← intervalIntegral.integral_of_le ht]
    refine intervalIntegral.integral_congr_Ioo_of_le ht ?_
    intro u hu
    simp [hy u hu, hj u ⟨hu.1.le, hu.2.le⟩]
  have hb : B k (ω,t) = phiAt G (fun v ↦ w (L t v)) i j k -
      phiAt G (fun v ↦ w (ℓ v)) i j ρ -
      (∫ u in (0 : ℝ)..t, phiGenerator G c w i j (X u) (L u)) := by
    unfold B
    rw [hj t ⟨ht, le_rfl⟩, ha]
  dsimp only
  rw [hb, ha]
  rfl

end NonlinearVRJP
