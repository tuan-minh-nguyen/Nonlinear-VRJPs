/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Localisation.Visits
import NonlinearVRJP.Construction.ClockStrongLaw

/-!
# Crossings from a vertex of infinite local time

For the crossing estimates in Lemma 5.10(c) (`paper/main.tex`, lines 1744–1747
and 1774–1793), we first consider a directed edge from a vertex of infinite local
time to a vertex of finite local time. At jump times we identify the limit of the
number of crossings divided by the local time at the first vertex. We work on
all directed edges simultaneously, also for infinite locally finite graphs.
-/

public section

open SimpleGraph MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal

namespace NonlinearVRJP

private lemma eventually_lt_div_of_increments {x y u : ℕ → ℝ} {L a : ℝ}
    (hmono : Monotone x) (hx : Tendsto x atTop atTop) (hu : Tendsto u atTop (𝓝 L))
    (hstep : ∀ n, y (n+1) = y n + u n * (x (n+1) - x n)) (ha : a < L) :
    ∀ᶠ n in atTop, a < y n / x n := by
  obtain ⟨b, hab, hb⟩ := exists_between ha
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hu).1 _ hb)
  have lower : ∀ n, N ≤ n → y N - b * x N ≤ y n - b * x n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have aux := mul_le_mul_of_nonneg_right (hN n hn).le (sub_nonneg.mpr (hmono (Nat.le_succ n)))
      rw [hstep]
      linarith only [ih, aux]
  have hsm := hx.const_div_atTop (y N - b * x N)
  filter_upwards [eventually_ge_atTop N, hx.eventually (eventually_gt_atTop 0),
    (tendsto_order.mp hsm).1 (a-b) (sub_neg.mpr hab)] with n hn hp hs
  rw [lt_div_iff₀ hp] at hs ⊢
  linarith only [hs, lower n hn]

private lemma tendsto_div_of_increments {x y u : ℕ → ℝ} {L : ℝ}
    (hmono : Monotone x) (hx : Tendsto x atTop atTop) (hu : Tendsto u atTop (𝓝 L))
    (hstep : ∀ n, y (n+1) = y n + u n * (x (n+1) - x n)) :
    Tendsto (fun n ↦ y n / x n) atTop (𝓝 L) := by
  refine tendsto_order.mpr ⟨fun _ ha ↦ eventually_lt_div_of_increments hmono hx hu hstep ha,
    fun a ha ↦ ?_⟩
  have hneg (n : ℕ) : -y (n+1) = -y n + -u n * (x (n+1) - x n) := by
    rw [hstep, neg_add, neg_mul]
  have h := eventually_lt_div_of_increments (y := fun n ↦ -y n) hmono hx hu.neg hneg
    (neg_lt_neg ha)
  simpa only [neg_div, neg_lt_neg_iff] using h

private lemma tendsto_div_of_successive_sums {T S : ℕ → ℝ} {m : ℕ → ℕ}
    (hT : Tendsto (fun k ↦ T k / k) atTop (𝓝 1)) (hm : Tendsto m atTop atTop)
    (h : ∀ n, T (m n) ≤ S n ∧ S n ≤ T (m n + 1)) :
    Tendsto (fun n ↦ S n / m n) atTop (𝓝 1) := by
  have hmR : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hstep := (hmR.const_div_atTop 1).const_add 1
  have hu := (hT.comp ((tendsto_add_atTop_nat 1).comp hm)).mul hstep
  rw [add_zero, mul_one] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hT.comp hm) hu
    (Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right (h n).1 (Nat.cast_nonneg _)) ?_
  filter_upwards [hmR.eventually (eventually_gt_atTop 0)] with n hn
  change S n / (m n : ℝ) ≤ T (m n + 1) / ((m n + 1 : ℕ) : ℝ) * (1 + 1 / (m n : ℝ))
  have hp : (0 : ℝ) < m n := hn
  refine (div_le_div_of_nonneg_right (h n).2 hp.le).trans (le_of_eq ?_)
  rw [Nat.cast_add_one]
  field_simp

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ v, (G.neighborSet v).Nonempty} {w : ℝ → ℝ} {ℓ : V → ℝ}
  {ρ : V} {χ : G.Dart → ℕ → ℝ} {c : ℝ}

/-- For the directed edge `e`, we only require convergence of its own clock averages. -/
theorem tendsto_jumps_div_localTime (hw : ∀ t, c ≤ t → 0 < w t)
    (hm : MonotoneOn w (Set.Ici c)) (hcont : ContinuousOn w (Set.Ici c))
    (hc : ∀ v, c ≤ ℓ v) (hpos : ∀ v, 0 < ℓ v) (hχ : ∀ e k, 0 ≤ χ e k)
    (e : G.Dart) (havg : Tendsto (fun m : ℕ ↦ (∑ k ∈ range m, χ e k) / m) atTop (𝓝 1))
    (hi : totalLocalTime hG w ℓ ρ χ e.fst = ⊤) (hj : totalLocalTime hG w ℓ ρ χ e.snd ≠ ⊤) :
    Tendsto (fun n ↦ ((skeleton hG w ℓ ρ χ n).jumps e : ℝ) /
      (skeleton hG w ℓ ρ χ n).localTime e.fst)
      atTop (𝓝 (w (totalLocalTime hG w ℓ ρ χ e.snd).toReal)) := by
  let s := skeleton hG w ℓ ρ χ
  let L (v : V) (n : ℕ) := (s n).localTime v
  let J (n : ℕ) := (s n).jumps e
  let A (n : ℕ) := (s n).consumed χ e
  have hL (v : V) : Monotone (L v) := monotone_skeleton_localTime hw hc hχ v
  have hi' : Tendsto (L e.fst) atTop atTop := tendsto_atTop_atTop_of_monotone' (hL _)
    (fun hb ↦ (totalLocalTime_ne_top_iff _).mpr hb hi)
  have hJ : Tendsto J atTop atTop := tendsto_atTop_atTop_of_monotone' (monotone_skeleton_jumps e)
    (fun hb ↦ totalLocalTime_ne_top_of_bddAbove_jumps hw hm hc hχ e hb hi)
  have hbase (n : ℕ) : ℓ e.snd ≤ L e.snd n :=
    (admissible_skeleton (hG := hG) (ρ := ρ) hw hc hχ n).2 _
  have hh : Tendsto (fun n ↦ ENNReal.ofReal (L e.snd n)) atTop
      (𝓝 (totalLocalTime hG w ℓ ρ χ e.snd)) :=
    tendsto_atTop_iSup (fun _ _ h ↦ ENNReal.ofReal_le_ofReal (hL e.snd h))
  have hj' : Tendsto (L e.snd) atTop (𝓝 (totalLocalTime hG w ℓ ρ χ e.snd).toReal) := by
    exact ((ENNReal.tendsto_toReal hj).comp hh).congr fun n ↦
      ENNReal.toReal_ofReal ((hpos e.snd).le.trans (hbase n))
  have hge (n : ℕ) : c ≤ L e.snd n := (hc _).trans (hbase n)
  have hrate := (hcont _ (ge_of_tendsto' hj' hge)).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hj' (Eventually.of_forall hge))
  have hstep (n : ℕ) : A (n+1) = A n + w (L e.snd n) * (L e.fst (n+1) - L e.fst n) := by
    dsimp only [A, L, s]
    rw [skeleton_succ]
    exact SkeletonState.consumed_step hG χ hw hc (admissible_skeleton hw hc hχ n) e
  have h1 := tendsto_div_of_increments (hL _) hi' hrate hstep
  have h2 := tendsto_div_of_successive_sums (S := A)
    (T := fun m ↦ ∑ k ∈ range m, χ e k) havg hJ (fun n ↦ skeleton_consumed_bounds hw hc hχ e n)
  have hd := h1.div h2 one_ne_zero
  rw [div_one] at hd
  refine hd.congr' ?_
  filter_upwards [h2.eventually (eventually_ne_nhds one_ne_zero)] with n hn
  have hcA : A n ≠ 0 := fun h ↦ hn (by simp [h])
  change A n / L e.fst n / (A n / J n) = (J n : ℝ) / L e.fst n
  rw [div_div_div_comm, div_self hcA, one_div, inv_div]

/-- Almost surely the limiting crossing ratio is the terminal rate of the destination. -/
theorem ae_tendsto_jumps_div_localTime [Nontrivial V] (hconn : G.Connected)
    (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c))
    (hcont : ContinuousOn w (Set.Ici c)) (hc : ∀ v, c ≤ ℓ v) (hpos : ∀ v, 0 < ℓ v)
    (ρ : V) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : G.Dart → ℕ → Ω → ℝ) (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, ∀ e : G.Dart,
      let X := fun e k ↦ χ e k ω
      let g := neighborSet_nonempty_of_connected hconn
      totalLocalTime g w ℓ ρ X e.fst = ⊤ → totalLocalTime g w ℓ ρ X e.snd ≠ ⊤ →
        Tendsto (fun n ↦ ((skeleton g w ℓ ρ X n).jumps e : ℝ) /
          (skeleton g w ℓ ρ X n).localTime e.fst)
          atTop (𝓝 (w (totalLocalTime g w ℓ ρ X e.snd).toReal)) := by
  filter_upwards [ae_clock_regular hconn P χ hind hlaw,
    ae_tendsto_clock_average hconn P χ hind hlaw] with ω hω hω'
  exact fun e hi hj ↦ tendsto_jumps_div_localTime hw hm hcont hc hpos hω.1 e (hω' e) hi hj

private lemma tendsto_scaled_error {x y D : ℕ → ℝ} {r : ℝ}
    (hx : ∀ n, 0 < x n) (hle : ∀ n, x n ≤ D n)
    (ht : Tendsto (fun n ↦ y n / x n) atTop (𝓝 r)) :
    Tendsto (fun n ↦ (y n - r * x n) / D n) atTop (𝓝 0) := by
  have ha := (ht.sub_const r).abs
  rw [sub_self, abs_zero] at ha
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero (fun n ↦ abs_nonneg _) (fun n ↦ ?_) ha
  have hD := (hx n).trans_le (hle n)
  change |(y n - r * x n) / D n| ≤ |y n / x n - r|
  rw [abs_div, abs_of_pos hD]
  refine (div_le_div_of_nonneg_left (abs_nonneg _) (hx n) (hle n)).trans (le_of_eq ?_)
  rw [← abs_of_pos (hx n), ← abs_div, abs_of_pos (hx n), sub_div, mul_div_cancel_right₀ _ (hx n).ne']

open Classical in
/-- For any finite set `U`, we count jumps into `v` from all its neighbours in `U`.
We divide by the sum of their local times. It suffices that one of these neighbours
have infinite local time. -/
theorem ae_tendsto_incoming_div_localTime [Nontrivial V] (hconn : G.Connected)
    (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c))
    (hcont : ContinuousOn w (Set.Ici c)) (hc : ∀ v, c ≤ ℓ v) (hpos : ∀ v, 0 < ℓ v)
    (ρ : V) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : G.Dart → ℕ → Ω → ℝ) (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, ∀ (v : V) (U : Finset V),
      let g := neighborSet_nonempty_of_connected hconn
      let X := fun e k ↦ χ e k ω
      let s := skeleton g w ℓ ρ X
      let L := totalLocalTime g w ℓ ρ X
      let N := fun n ↦ ∑ u ∈ U, if h : G.Adj u v then ((s n).jumps ⟨(u,v), h⟩ : ℝ) else 0
      let D := fun n ↦ ∑ u ∈ U, if G.Adj u v then (s n).localTime u else 0
      L v ≠ ⊤ → (∃ u ∈ U, G.Adj u v ∧ L u = ⊤) →
        Tendsto (fun n ↦ N n / D n) atTop (𝓝 (w (L v).toReal)) := by
  filter_upwards [ae_clock_regular hconn P χ hind hlaw,
    ae_tendsto_jumps_div_localTime hconn hw hm hcont hc hpos ρ P χ hind hlaw] with ω hω ht
  intro v U g X s L N D hv hU
  obtain ⟨u₀, hu₀, ha₀, htop⟩ := hU
  let x (u : V) (n : ℕ) := if G.Adj u v then (s n).localTime u else 0
  let y (u : V) (n : ℕ) := if h : G.Adj u v then ((s n).jumps ⟨(u,v), h⟩ : ℝ) else 0
  let r := w (L v).toReal
  have hposL (u : V) (n : ℕ) : 0 < (s n).localTime u :=
    (hpos u).trans_le ((admissible_skeleton (hG := g) (ρ := ρ) hw hc hω.1 n).2 u)
  have hle (u : V) (hu : u ∈ U) (h : G.Adj u v) (n : ℕ) : (s n).localTime u ≤ D n := by
    have hn (i : V) (_ : i ∈ U) : 0 ≤ x i n := by
      unfold x
      split
      · exact (hposL i n).le
      · exact le_rfl
    simpa only [x, ite_eq_left h] using single_le_sum (f := fun i ↦ x i n) hn hu
  have hD : Tendsto D atTop atTop :=
    tendsto_atTop_mono (hle u₀ hu₀ ha₀) (tendsto_atTop_atTop_of_monotone'
      (monotone_skeleton_localTime hw hc hω.1 u₀)
      (fun hb ↦ (totalLocalTime_ne_top_iff _).mpr hb htop))
  have herror (u : V) (hu : u ∈ U) :
      Tendsto (fun n ↦ (y u n - r * x u n) / D n) atTop (𝓝 0) := by
    by_cases h : G.Adj u v
    · let e : G.Dart := ⟨(u,v), h⟩
      simp only [y, x, dite_eq_left h, ite_eq_left h]
      by_cases hi : L u = ⊤
      · exact tendsto_scaled_error (hposL u) (hle u hu h) (ht e hi hv)
      · obtain ⟨M, hM⟩ := bddAbove_jumps_of_totalLocalTime_ne_top hw hm hc hω.1 e
          (hω.2 e) hi hv
        have hmJ : Monotone fun n ↦ ((s n).jumps e : ℝ) :=
          fun _ _ h ↦ Nat.cast_le.mpr (monotone_skeleton_jumps e h)
        have hbJ : BddAbove (Set.range fun n ↦ ((s n).jumps e : ℝ)) := by
          refine ⟨M, ?_⟩
          rintro _ ⟨n, rfl⟩
          exact Nat.cast_le.mpr (hM (Set.mem_range_self n))
        have hl := tendsto_atTop_ciSup (monotone_skeleton_localTime hw hc hω.1 u)
          ((totalLocalTime_ne_top_iff _).mp hi)
        exact ((tendsto_atTop_ciSup hmJ hbJ).sub (hl.const_mul r)).div_atTop hD
    · simp [x, y, h]
  have hs := tendsto_finsetSum (f := fun u n ↦ (y u n - r * x u n) / D n)
    (a := fun _ ↦ (0 : ℝ)) U herror
  rw [sum_const_zero] at hs
  have ha := hs.add_const r
  rw [zero_add] at ha
  refine ha.congr fun n ↦ ?_
  have hp := (hposL u₀ n).trans_le (hle u₀ hu₀ ha₀ n)
  rw [← sum_div, sum_sub_distrib, ← mul_sum]
  change (N n - r * D n) / D n + r = N n / D n
  rw [sub_div, mul_div_cancel_right₀ _ hp.ne', sub_add_cancel]

open Classical in
/-- At sufficiently late jumps we bound the number of arrivals from `U` by
deterministic multiples of the local time accumulated on `U ∩ G.neighborSet v`.
For the upper bound we may also count all the local time on `U`. For the lower
bound in Lemma 5.10(c) we would still need the comparison in Lemma 5.10(b). -/
theorem ae_eventually_incoming_bounds [Nontrivial V] (hconn : G.Connected)
    (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c))
    (hcont : ContinuousOn w (Set.Ici c)) (hc : ∀ v, c ≤ ℓ v) (hpos : ∀ v, 0 < ℓ v)
    (ρ : V) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (χ : G.Dart → ℕ → Ω → ℝ) (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, ∀ (v : V) (U : Finset V) (m : ℝ),
      let g := neighborSet_nonempty_of_connected hconn
      let X := fun e k ↦ χ e k ω
      let s := skeleton g w ℓ ρ X
      let L := totalLocalTime g w ℓ ρ X
      let N := fun n ↦ ∑ u ∈ U, if h : G.Adj u v then ((s n).jumps ⟨(u,v), h⟩ : ℝ) else 0
      let D := fun n ↦ ∑ u ∈ U, if G.Adj u v then (s n).localTime u else 0
      0 < m → L v ≤ ENNReal.ofReal m → (∃ u ∈ U, G.Adj u v ∧ L u = ⊤) →
        0 < w c / 2 ∧ 0 < 2 * w m ∧
          ∀ᶠ n in atTop, w c / 2 * D n ≤ N n ∧ N n ≤ 2 * w m * D n ∧
            N n ≤ 2 * w m * (∑ u ∈ U, (s n).localTime u) := by
  filter_upwards [ae_clock_regular hconn P χ hind hlaw,
    ae_tendsto_incoming_div_localTime hconn hw hm hcont hc hpos ρ P χ hind hlaw] with ω hω ht
  intro v U m g X s L N D hm0 hv hU
  have hfin : L v ≠ ⊤ := (hv.trans_lt ENNReal.ofReal_lt_top).ne
  have hlow : c ≤ (L v).toReal := (hc v).trans <| (ENNReal.ofReal_le_iff_le_toReal hfin).mp
    (le_iSup (fun k ↦ ENNReal.ofReal ((s k).localTime v)) 0)
  have hupp : (L v).toReal ≤ m := by
    simpa only [ENNReal.toReal_ofReal hm0.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
  have hr := ht v U hfin hU
  have hcm := hlow.trans hupp
  have hleft : w c / 2 < w (L v).toReal :=
    (half_lt_self (hw c le_rfl)).trans_le (hm le_rfl hlow hlow)
  have hright : w (L v).toReal < 2 * w m :=
    (hm hlow hcm hupp).trans_lt (by linarith only [hw m hcm])
  have h2 := mul_pos (show (0 : ℝ) < 2 by norm_num) (hw m hcm)
  refine ⟨half_pos (hw _ le_rfl), h2, ?_⟩
  filter_upwards [(tendsto_order.mp hr).1 _ hleft,
    (tendsto_order.mp hr).2 _ hright] with n h1 h2'
  have hp (u : V) : 0 < (s n).localTime u :=
    (hpos u).trans_le ((admissible_skeleton (hG := g) (ρ := ρ) hw hc hω.1 n).2 u)
  have hD : 0 < D n := by
    obtain ⟨u, hu, ha, _⟩ := hU
    refine sum_pos' (fun i _ ↦ ?_) ⟨u, hu, ?_⟩
    · split
      · exact (hp i).le
      · exact le_rfl
    · simpa only [ite_eq_left ha] using hp u
  have hle : D n ≤ ∑ u ∈ U, (s n).localTime u := by
    refine sum_le_sum fun u _ ↦ ?_
    split
    · exact le_rfl
    · exact (hp u).le
  have hN := ((div_lt_iff₀ hD).mp h2').le
  exact ⟨((lt_div_iff₀ hD).mp h1).le, hN, hN.trans (mul_le_mul_of_nonneg_left hle h2.le)⟩

end NonlinearVRJP
