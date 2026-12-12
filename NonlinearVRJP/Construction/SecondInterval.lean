/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.SurvivalLaw
import NonlinearVRJP.Construction.LocalTime

/-!
# The next holding interval after a jump in (t, t+h]

For Proposition 2.1 (`paper/main.tex`, lines 296–310), we apply the
survival formula at jump n+1. A uniform bound on the exit rates up to
time t+1 controls the probability of a further jump before t+h.
-/

public section

open SimpleGraph Set MeasureTheory ProbabilityTheory

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {c : ℝ} {w : ℝ → ℝ} {ℓ : V → ℝ} {I t h : ℝ} {d : ℕ}

/-- We only require an upper bound on the weights of neighbours of v,
over the local times attainable up to time t+1. -/
theorem sum_neighbour_weight_le_of_bound {hG : ∀ v, (G.neighborSet v).Nonempty}
    {ρ : V} {χ : G.Dart → ℕ → ℝ} {r : ℝ}
    (hw : ∀ s, c ≤ s → 0 < w s) (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e n, 0 ≤ χ e n)
    (hdeg : ∀ u, G.degree u ≤ d) {m : ℕ}
    (ht : (skeleton hG w ℓ ρ χ m).time ∈ Icc 0 (t + 1)) (v : V)
    (hr : 0 ≤ r) (hbound : ∀ u ∈ G.neighborSet v, ∀ s ∈ Icc (ℓ u) (ℓ u + (t + 1)), w s ≤ r) :
    (∑ i : G.neighborSet v, w ((skeleton hG w ℓ ρ χ m).localTime i)) ≤ (d : ℝ) * r := by
  have he (i : G.neighborSet v) : w ((skeleton hG w ℓ ρ χ m).localTime i) ≤ r := by
    rw [← localTime_skeleton_time hw hc hχ m i]
    have hL := localTime_mem_Icc (hG := hG) (ρ := ρ) hw hc hχ i.val ht.1
    exact hbound i i.2 _ ⟨hL.1, hL.2.trans (add_le_add le_rfl ht.2)⟩
  refine (Finset.sum_le_sum fun i _ ↦ he i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, G.card_neighborSet_eq_degree, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hdeg v)) hr

/-- A uniform rate bound up to time t+1. -/
theorem sum_neighbour_weight_le {hG : ∀ v, (G.neighborSet v).Nonempty}
    {ρ : V} {χ : G.Dart → ℕ → ℝ}
    (hw : ∀ s, c ≤ s → 0 < w s) (hm : MonotoneOn w (Ici c)) (hc : ∀ v, c ≤ ℓ v)
    (hχ : ∀ e n, 0 ≤ χ e n) (hℓ : ∀ u, ℓ u ≤ I) (hdeg : ∀ u, G.degree u ≤ d)
    (ht : 0 ≤ t) {m : ℕ} (hm' : (skeleton hG w ℓ ρ χ m).time ≤ t + 1) (v : V) :
    (∑ i : G.neighborSet v, w ((skeleton hG w ℓ ρ χ m).localTime i)) ≤
      (d : ℝ) * w (I + (t + 1)) := by
  have hI : c ≤ I + (t + 1) :=
    ((hc v).trans (hℓ v)).trans (le_add_of_nonneg_right (by positivity))
  refine sum_neighbour_weight_le_of_bound (hG := hG) (ρ := ρ) (m := m) (t := t) hw hc hχ hdeg
    ⟨monotone_skeleton_time hw hc hχ (Nat.zero_le m), hm'⟩ v (hw _ hI).le ?_
  intro u _ s hs
  exact hm ((hc u).trans hs.1) hI (hs.2.trans (add_le_add (hℓ u) le_rfl))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Nontrivial V] [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
  (hconn : G.Connected) (hw : ∀ s, c ≤ s → 0 < w s) (hm : MonotoneOn w (Ici c))
  (hwm : Measurable (fun t ↦ w (max c t)))
  (hc : ∀ v, c ≤ ℓ v) (ρ : V) (χ : G.Dart → ℕ → Ω → ℝ)
  (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "S" => (fun ω ↦ skeleton g w ℓ ρ (fun e k ↦ χ e k ω))
local notation "H" => (fun ω ↦ jumpHistory g w ℓ ρ (fun e k ↦ χ e k ω))

include hw hc hind hlaw

include hwm in
open Classical in
/-- On the event of a first jump to j in (t, t+h], we bound the
probability of no further jump up to t+h, retaining a test event of the
history up to jump n. -/
theorem measure_second_interval_of_measurable {r : ℝ} (hdeg : ∀ u, G.degree u ≤ d)
    (ht : 0 ≤ t) (hh : 0 ≤ h) (hh1 : h ≤ 1) (n : ℕ) (v : V) (j : G.neighborSet v)
    (hr : 0 ≤ r) (hbound : ∀ u, G.dist v u ≤ 2 → ∀ s ∈ Icc (ℓ u) (ℓ u + (t + 1)), w s ≤ r)
    {A : Set (Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ))} (hA : MeasurableSet A) :
    let B := {ω | (S ω n).pos = v ∧ H ω n ∈ A ∧ (S ω n).time ≤ t ∧
      t < (S ω (n+1)).time ∧ (S ω (n+1)).time ≤ t+h ∧ (S ω (n+1)).pos = j.val}
    ENNReal.ofReal (Real.exp (-((d : ℝ) * r) * h)) * P B ≤
      P {ω | ω ∈ B ∧ t+h < (S ω (n+2)).time} := by
  intro B
  let Hist := Fin (n+2) → ℝ × V × (V → ℝ) × (G.Dart → ℕ)
  let D := {z : Hist | (z (Fin.last n).castSucc).2.1 = v ∧
    (fun i : Fin (n+1) ↦ z i.castSucc) ∈ A ∧ (z (Fin.last n).castSucc).1 ≤ t ∧
    t < (z (Fin.last (n+1))).1}
  have hD : MeasurableSet D := by
    have hprev : Measurable (fun z : Hist ↦ z (Fin.last n).castSucc) := measurable_pi_apply _
    have hread : Measurable (fun (z : Hist) (i : Fin (n+1)) ↦ z i.castSucc) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply _
    exact (hprev.snd.fst (measurableSet_singleton v)).inter ((hread hA).inter
      ((measurableSet_le hprev.fst measurable_const).inter
      (measurableSet_lt measurable_const (measurable_pi_apply (Fin.last (n+1))).fst)))
  have he (ω : Ω) : ω ∈ B ↔ (S ω (n+1)).pos = j.val ∧ H ω (n+1) ∈ D ∧
      (S ω (n+1)).time ≤ t+h := by
    change (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ↔ _ ∧
      ((S ω n).pos = v ∧ H ω n ∈ A ∧ (S ω n).time ≤ t ∧ t < (S ω (n+1)).time) ∧ _
    constructor
    · rintro ⟨hv, ha, hl, hu, htime, hj⟩
      exact ⟨hj, ⟨hv, ha, hl, hu⟩, htime⟩
    · rintro ⟨hj, ⟨hv, ha, hl, hu⟩, htime⟩
      exact ⟨hv, ha, hl, hu, htime, hj⟩
  have hset : {ω | ω ∈ B ∧ t+h < (S ω (n+2)).time} =
      {ω | (S ω (n+1)).pos = j.val ∧ H ω (n+1) ∈ D ∧
        (S ω (n+1)).time ≤ t+h ∧ t+h < (S ω (n+2)).time} := by
    ext ω
    simp only [mem_ofPred_eq, he, and_assoc]
  have hχ : ∀ e k, AEMeasurable (χ e k) P := fun e k ↦ (hlaw e k).aemeasurable
  have hn := (ae_clock_regular hconn P χ hind hlaw).mono fun _ h' ↦ h'.1
  have hB : NullMeasurableSet B P := by
    have hS := aemeasurable_skeleton_of_measurable g ρ hw hwm hc hχ hn (n+1)
    have hH := aemeasurable_jumpHistory_of_measurable g ρ hw hwm hc hχ hn (n+1)
    rw [show B = {ω | (S ω (n+1)).pos = j.val ∧ H ω (n+1) ∈ D ∧
      (S ω (n+1)).time ≤ t+h} from Set.ext he]
    exact ((hS.2.1.eq_const j.val).setOf).inter ((hH.nullMeasurableSet_preimage hD).inter
      (nullMeasurableSet_le hS.1 aemeasurable_const))
  rw [hset, measure_survival_of_measurable hconn hw hwm hc ρ χ hind hlaw (n+1) j.val (t+h) hD,
    ← lintegral_indicator_const₀ hB]
  refine lintegral_mono_ae ?_
  filter_upwards [hn] with ω hω
  by_cases hb : ω ∈ B
  · rw [indicator_of_mem hb, ite_eq_left ((he ω).mp hb)]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [neg_mul, neg_mul, neg_le_neg_iff]
    obtain ⟨_, _, _, hfirst, htime, _⟩ := hb
    have hb' (u : V) (hu : u ∈ G.neighborSet j.val) :
        ∀ s ∈ Icc (ℓ u) (ℓ u + (t + 1)), w s ≤ r := by
      apply hbound u
      exact (hconn.dist_triangle (v := j.val)).trans (Nat.add_le_add
        (dist_eq_one_iff_adj.mpr j.property).le (dist_eq_one_iff_adj.mpr hu).le)
    have hrate := sum_neighbour_weight_le_of_bound (hG := g) (ρ := ρ) (m := n + 1) (t := t)
      hw hc hω hdeg ⟨ht.trans hfirst.le, htime.trans (add_le_add_right hh1 t)⟩ j.val hr hb'
    have hs : 0 ≤ ∑ i : G.neighborSet j.val, w ((S ω (n+1)).localTime i) :=
      Finset.sum_nonneg fun i _ ↦ (hw _ ((hc i).trans ((admissible_skeleton hw hc hω _).2 i))).le
    exact (mul_le_mul_of_nonneg_left (by linarith [hfirst] :
      t + h - (S ω (n+1)).time ≤ h) hs).trans (mul_le_mul_of_nonneg_right hrate hh)
  · rw [indicator_of_notMem hb]
    exact bot_le

include hm in
open Classical in
/-- Survival after the next jump for nondecreasing reinforcement
and uniformly bounded initial local times. -/
theorem measure_second_interval (hℓ : ∀ u, ℓ u ≤ I) (hdeg : ∀ u, G.degree u ≤ d)
    (ht : 0 ≤ t) (hh : 0 ≤ h) (hh1 : h ≤ 1) (n : ℕ) (v : V) (j : G.neighborSet v)
    {A : Set (Fin (n+1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ))} (hA : MeasurableSet A) :
    let B := {ω | (S ω n).pos = v ∧ H ω n ∈ A ∧ (S ω n).time ≤ t ∧
      t < (S ω (n+1)).time ∧ (S ω (n+1)).time ≤ t+h ∧ (S ω (n+1)).pos = j.val}
    ENNReal.ofReal (Real.exp (-((d : ℝ) * w (I + (t + 1))) * h)) * P B ≤
      P {ω | ω ∈ B ∧ t+h < (S ω (n+2)).time} := by
  have hI : c ≤ I + (t + 1) :=
    ((hc v).trans (hℓ v)).trans (le_add_of_nonneg_right (by positivity))
  refine measure_second_interval_of_measurable hconn hw (measurable_weight_max_of_monotoneOn hm)
    hc ρ χ hind hlaw hdeg ht hh hh1 n v j (hw _ hI).le ?_ hA
  intro u _ s hs
  exact hm ((hc u).trans hs.1) hI (hs.2.trans (add_le_add (hℓ u) le_rfl))

end NonlinearVRJP
