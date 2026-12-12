/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Localisation.TrapEvent
public import NonlinearVRJP.Localisation.ClockRows

/-!
# A uniform probability estimate for the confinement event

For Proposition 3.2 (`paper/main.tex`, lines 393–468), we work with the
sequences of clocks on the directed edges from the centre and its neighbours.
There are at most `(d + 1) * d` such sequences when the degrees are at most `d`.
We also prove independence from the events in the σ-algebra of the other clocks.
-/

public section

noncomputable section

open SimpleGraph MeasureTheory ProbabilityTheory Finset

namespace NonlinearVRJP

variable {V Ω : Type*} {G : SimpleGraph V} [G.LocallyFinite]

open Classical in
private def trapDarts (G : SimpleGraph V) [G.LocallyFinite] (v : V) : Finset G.Dart :=
  (insert v (G.neighborFinset v)).biUnion fun u ↦ univ.image (G.dartOfNeighborSet u)

private lemma mem_trapDarts (v : V) (e : G.Dart) :
    e ∈ trapDarts G v ↔ e.fst = v ∨ G.Adj v e.fst := by
  classical
  unfold trapDarts
  rw [mem_biUnion]
  constructor
  · rintro ⟨u, hu, he⟩
    obtain ⟨z, _, rfl⟩ := mem_image.mp he
    exact (mem_insert.mp hu).imp_right ((G.mem_neighborFinset v u).mp)
  · intro h
    refine ⟨e.fst, mem_insert.mpr (h.imp_right (G.mem_neighborFinset v e.fst).mpr), ?_⟩
    exact mem_image.mpr ⟨⟨e.snd, e.adj⟩, mem_univ _, rfl⟩

private lemma card_trapDarts_le {d : ℕ} (hd : ∀ v, G.degree v ≤ d) (v : V) :
    (trapDarts G v).card ≤ (d + 1) * d := by
  classical
  unfold trapDarts
  refine card_biUnion_le.trans ?_
  refine (sum_le_sum (g := fun _ ↦ d) (fun u _ ↦ ?_)).trans ?_
  · exact card_image_le.trans (by rw [card_univ, G.card_neighborSet_eq_degree]; exact hd u)
  · rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right d ((card_insert_le _ _).trans (by
      rw [G.card_neighborFinset_eq_degree]; exact Nat.succ_le_succ (hd v)))

section Events

/-- We impose three conditions on the clocks at a vertex and its neighbours.
The sets `O`, `R`, and `U` specify the allowed sequences on edges leaving the
centre, edges returning to the centre, and all other edges leaving a neighbour. -/
@[expose] def starEvent (O R U : Set (ℕ → ℝ)) (v : V) : Set (G.Dart → ℕ → ℝ) :=
  {χ | (∀ e : G.Dart, e.fst = v → χ e ∈ O) ∧
    (∀ e : G.Dart, e.snd = v → χ e ∈ R) ∧
    (∀ e : G.Dart, G.Adj v e.fst → e.snd ≠ v → χ e ∈ U)}

open Classical in
private def trapRule (O R U : Set (ℕ → ℝ)) (v : V) (e : G.Dart) : Set (ℕ → ℝ) :=
  if e.fst = v then O else if e.snd = v then R else U

variable (v : V) {O R U : Set (ℕ → ℝ)}
  (hO : MeasurableSet O) (hR : MeasurableSet R) (hU : MeasurableSet U)

include hO hR hU in
omit [G.LocallyFinite] in
private lemma measurableSet_trapRule (e : G.Dart) : MeasurableSet (trapRule O R U v e) := by
  unfold trapRule
  split
  · exact hO
  split
  · exact hR
  · exact hU

private lemma mem_starEvent_iff (X : G.Dart → ℕ → ℝ) :
    X ∈ starEvent O R U v ↔ ∀ e ∈ trapDarts G v, X e ∈ trapRule O R U v e := by
  classical
  constructor
  · rintro ⟨h₁, h₂, h₃⟩ e he
    unfold trapRule
    split
    · exact h₁ e ‹_›
    split
    · exact h₂ e ‹_›
    · exact h₃ e ((mem_trapDarts v e).mp he |>.resolve_left ‹_›) ‹_›
  · intro h
    refine ⟨fun e he ↦ ?_, fun e he ↦ ?_, fun e ha he ↦ ?_⟩
    · simpa only [trapRule, ite_eq_left he] using h e ((mem_trapDarts v e).mpr (Or.inl he))
    · have ha : G.Adj v e.fst := he ▸ e.adj.symm
      simpa only [trapRule, ite_eq_right ha.ne.symm, ite_eq_left he] using
        h e ((mem_trapDarts v e).mpr (Or.inr ha))
    · simpa only [trapRule, ite_eq_right ha.ne.symm, ite_eq_right he] using
        h e ((mem_trapDarts v e).mpr (Or.inr ha))

include hO hR hU in
/-- The clock conditions define a measurable event on the space of arrays. -/
theorem measurableSet_starEvent :
    MeasurableSet (starEvent (G := G) O R U v) := by
  have heq : starEvent (G := G) O R U v = ⋂ e ∈ trapDarts G v,
      {X | X e ∈ trapRule O R U v e} := by
    ext X
    rw [Set.mem_iInter₂]
    exact mem_starEvent_iff v X
  rw [heq]
  exact MeasurableSet.biInter (trapDarts G v).countable_toSet fun e _ ↦
    (measurable_pi_apply e) (measurableSet_trapRule v hO hR hU e)

variable [MeasurableSpace Ω] {P : Measure Ω} {χ : G.Dart → ℕ → Ω → ℝ}

include hO hR hU in
/-- The event is independent of the σ-algebra `𝒢ᵥ` in lines 394–397. -/
theorem prob_inter_starEvent [Countable V]
    (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
    (hm : ∀ e k, AEMeasurable (χ e k) P) {B : Set Ω}
    (hB : MeasurableSet[MeasurableSpace.comap
      (fun ω (e : {e : G.Dart // e.fst ≠ v ∧ ¬ G.Adj v e.fst}) k ↦ χ e k ω)
      inferInstance] B) :
    P.real (B ∩ (fun ω e k ↦ χ e k ω) ⁻¹' starEvent O R U v) =
      P.real B * P.real ((fun ω e k ↦ χ e k ω) ⁻¹' starEvent O R U v) := by
  have : Countable G.Dart := Dart.toProd_injective.countable
  let S := {e : G.Dart | e.fst ≠ v ∧ ¬ G.Adj v e.fst}
  let T := (trapDarts G v : Set G.Dart)
  have hd : Disjoint S T := by
    rw [Set.disjoint_left]
    intro e he ht
    exact he.2 (((mem_trapDarts v e).mp ht).resolve_left he.1)
  let A := ⋂ e : T, {x : T → ℕ → ℝ | x e ∈ trapRule O R U v e.val}
  have hmA : MeasurableSet A := MeasurableSet.iInter fun e ↦
    (measurable_pi_apply e) (measurableSet_trapRule v hO hR hU e.val)
  have heq : (fun ω e k ↦ χ e k ω) ⁻¹' starEvent O R U v =
      (fun ω (e : T) k ↦ χ e k ω) ⁻¹' A := by
    ext ω
    rw [Set.mem_preimage, mem_starEvent_iff, Set.mem_preimage, Set.mem_iInter]
    exact ⟨fun h e ↦ h e e.2, fun h e he ↦ h ⟨e, he⟩⟩
  obtain ⟨D, hD, rfl⟩ := hB
  rw [heq]
  exact (congrArg ENNReal.toReal
    ((indepFun_clockSequences hind hm hd).measure_inter_preimage_eq_mul D A hD hmA)).trans
      ENNReal.toReal_mul

include hO hR hU in
/-- A common lower bound `p` for each directed edge suffices for a uniform
bound depending only on `p` and the maximum degree. -/
theorem le_prob_starEvent [IsProbabilityMeasure P] {d : ℕ} (hd : ∀ u, G.degree u ≤ d)
    (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
    (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (h : ∀ e, p ≤ P.real ((fun ω k ↦ χ e k ω) ⁻¹' O) ∧
        p ≤ P.real ((fun ω k ↦ χ e k ω) ⁻¹' R) ∧
        p ≤ P.real ((fun ω k ↦ χ e k ω) ⁻¹' U)) :
    p ^ ((d + 1) * d) ≤ P.real ((fun ω e k ↦ χ e k ω) ⁻¹' starEvent O R U v) := by
  have hi := iIndepFun_clockSequences hind (fun e k ↦ (hlaw e k).aemeasurable)
  let X := fun e ω k ↦ χ e k ω
  have heq : (fun ω e k ↦ χ e k ω) ⁻¹' starEvent O R U v =
      ⋂ e ∈ trapDarts G v, X e ⁻¹' trapRule O R U v e := by
    ext ω
    rw [Set.mem_preimage, mem_starEvent_iff, Set.mem_iInter₂]
    rfl
  rw [heq, Measure.real, hi.measure_inter_preimage_eq_mul _ (sets := trapRule O R U v)
    (fun e _ ↦ measurableSet_trapRule v hO hR hU e), ENNReal.toReal_prod]
  refine (pow_le_pow_of_le_one hp.le hp1 (card_trapDarts_le hd v)).trans ?_
  rw [← prod_const]
  refine prod_le_prod₀ (fun _ _ ↦ hp.le) ?_
  intro e _
  obtain ⟨ho, hb, ha⟩ := h e
  unfold trapRule
  split
  · exact ho
  split
  · exact hb
  · exact ha

end Events

variable (w : ℝ → ℝ) (c M : ℝ) (K : ℕ) (v : V)

/-- The clock conditions for confinement define a measurable set. -/
theorem measurableSet_trapEvent :
    MeasurableSet (trapEvent (G := G) w c M K v) :=
  measurableSet_starEvent v (measurableSet_trapOut K)
    (measurableSet_trapBack w c M K) (measurableSet_trapAway w M)

variable [MeasurableSpace Ω] {P : Measure Ω} {χ : G.Dart → ℕ → Ω → ℝ}

/-- The event is independent of the σ-algebra `𝒢ᵥ` in lines 394–397. -/
theorem prob_inter_trapEvent [Countable V]
    (hind : iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P)
    (hm : ∀ e k, AEMeasurable (χ e k) P) {B : Set Ω}
    (hB : MeasurableSet[MeasurableSpace.comap
      (fun ω (e : {e : G.Dart // e.fst ≠ v ∧ ¬ G.Adj v e.fst}) k ↦ χ e k ω)
      inferInstance] B) :
    P.real (B ∩ (fun ω e k ↦ χ e k ω) ⁻¹' trapEvent w c M K v) =
      P.real B * P.real ((fun ω e k ↦ χ e k ω) ⁻¹' trapEvent w c M K v) :=
  prob_inter_starEvent v (measurableSet_trapOut K)
    (measurableSet_trapBack w c M K) (measurableSet_trapAway w M) hind hm hB

universe u

/-- A uniform lower bound for the probability of the clock conditions at an
arbitrary centre of a graph with maximum degree at most `d`. -/
theorem exists_trapEvent_probability {w : ℝ → ℝ} {c M : ℝ} (hw : ∀ t, c ≤ t → 0 < w t)
    (hm : MonotoneOn w (Set.Ici c)) (hint : IntegrableOn (fun t ↦ (w t)⁻¹) (Set.Ici c))
    (hM : c ≤ M) (d : ℕ) :
    ∃ K : ℕ, ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧
      ∀ {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] (_hd : ∀ v, G.degree v ≤ d)
        (v : V) {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (χ : G.Dart → ℕ → Ω → ℝ),
      iIndepFun (fun p : G.Dart × ℕ ↦ χ p.1 p.2) P →
      (∀ e k, HasLaw (χ e k) (expMeasure 1) P) →
      p ≤ P.real ((fun ω e k ↦ χ e k ω) ⁻¹' trapEvent w c M K v) := by
  obtain ⟨K, p, hp, hp1, h⟩ := exists_trap_probability.{u} hw hm hint hM
  refine ⟨K, p ^ ((d + 1) * d), pow_pos hp _, pow_le_one₀ hp.le hp1, ?_⟩
  intro V G _ hd v Ω _ P _ χ hind hlaw
  refine le_prob_starEvent v (measurableSet_trapOut K)
    (measurableSet_trapBack w c M K) (measurableSet_trapAway w M) hd hind hlaw hp hp1 ?_
  intro e
  exact h P (χ e) (hind.precomp (g := fun k ↦ (e, k)) (fun _ _ h ↦ congrArg Prod.snd h)) (hlaw e)

end NonlinearVRJP
