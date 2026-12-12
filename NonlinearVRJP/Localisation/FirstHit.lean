/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.Measurability
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Clocks used before the first visit

In the confinement argument of `paper/main.tex`, lines 393–397 and 537–576, we
separate the clocks used before first entry from the clocks used afterwards.
Until the first visit to a set, we can read the trajectory and its local times
from the clocks whose initial vertices are outside the set.
-/

public section

open SimpleGraph MeasureTheory Set

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ v, (G.neighborSet v).Nonempty} {ρ : V} {w : ℝ → ℝ} {ℓ : V → ℝ}
  {T : Set V} {X Y : G.Dart → ℕ → ℝ}

private def Agree (T : Set V) (s t : SkeletonState G) : Prop :=
  s.pos = t.pos ∧ s.localTime = t.localTime ∧ s.jumps = t.jumps ∧
    ∀ e : G.Dart, e.fst ∈ T → s.residual e = t.residual e

private lemma choose_min_congr {ι : Type*} {f g : ι → ℝ}
    (hf : ∃ i, ∀ j, f i ≤ f j) (hg : ∃ i, ∀ j, g i ≤ g j) (h : f = g) :
    Classical.choose hf = Classical.choose hg := by
  subst g
  rfl

private lemma agree_step {s t : SkeletonState G} (ha : Agree T s t)
    (hp : s.pos ∈ T) (hXY : ∀ e : G.Dart, e.fst ∈ T → X e = Y e) :
    Agree T (s.step hG w X) (t.step hG w Y) := by
  classical
  rcases s with ⟨a, v, L, r, j⟩
  rcases t with ⟨b, u, F, q, k⟩
  rcases ha with ⟨rfl, rfl, rfl, hres⟩
  let s : SkeletonState G := ⟨a, v, L, r, j⟩
  let t : SkeletonState G := ⟨b, v, L, q, j⟩
  have hrat : s.ratio w = t.ratio w := by
    funext i
    exact congrArg (fun x ↦ x / w (L i)) (hres ⟨(v, i), i.2⟩ hp)
  have hnext : s.next hG w = t.next hG w :=
    choose_min_congr (s.exists_isMin_ratio hG w) (t.exists_isMin_ratio hG w) hrat
  have hhold : s.holdingTime hG w = t.holdingTime hG w := by
    unfold SkeletonState.holdingTime
    rw [hrat, hnext]
  change Agree T (s.step hG w X) (t.step hG w Y)
  dsimp only [Agree, SkeletonState.step]
  rw [hnext, hhold]
  refine ⟨rfl, rfl, rfl, fun e he ↦ ?_⟩
  have hres' : s.residual e = t.residual e := hres e he
  rw [hXY e he, hres']

private lemma agree_until_exit (hXY : ∀ e : G.Dart, e.fst ∈ T → X e = Y e)
    (n : ℕ) (h : ∀ i < n, (skeleton hG w ℓ ρ X i).pos ∈ T) :
    Agree T (skeleton hG w ℓ ρ X n) (skeleton hG w ℓ ρ Y n) := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, fun e he ↦ congrFun (hXY e he) 0⟩
  | succ n ih =>
    rw [skeleton_succ, skeleton_succ]
    exact agree_step (ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n)) hXY

private lemma exit_event_mono {N : ℕ} {M : ℝ} {A : Set V}
    (hXY : ∀ e : G.Dart, e.fst ∈ T → X e = Y e)
    (h : ∃ n ≤ N, (skeleton hG w ℓ ρ X n).pos ∉ T ∧
      (∀ i < n, (skeleton hG w ℓ ρ X i).pos ∈ T) ∧
      ∀ z ∈ A, (skeleton hG w ℓ ρ X n).localTime z ≤ M) :
    ∃ n ≤ N, (skeleton hG w ℓ ρ Y n).pos ∉ T ∧
      (∀ i < n, (skeleton hG w ℓ ρ Y i).pos ∈ T) ∧
      ∀ z ∈ A, (skeleton hG w ℓ ρ Y n).localTime z ≤ M := by
  obtain ⟨n, hn, hp, hpre, hL⟩ := h
  have ha := agree_until_exit hXY n hpre
  refine ⟨n, hn, ha.1 ▸ hp, fun i hi ↦ ?_, ha.2.1 ▸ hL⟩
  exact (agree_until_exit hXY i fun j hj ↦ hpre j (hj.trans hi)).1 ▸ hpre i hi

variable [Countable V] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {χ : G.Dart → ℕ → Ω → ℝ} {c : ℝ}

private lemma nullMeasurableSet_exit (hG : ∀ v, (G.neighborSet v).Nonempty) (ρ : V)
    (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Ici c)) (hc : ∀ v, c ≤ ℓ v)
    (hχ : ∀ e k, AEMeasurable (χ e k) P) (hnn : ∀ᵐ ω ∂P, ∀ e k, 0 ≤ χ e k ω)
    (T A : Set V) (N : ℕ) (M : ℝ) :
    NullMeasurableSet {ω | ∃ n ≤ N, (skeleton hG w ℓ ρ (fun e k ↦ χ e k ω) n).pos ∉ T ∧
      (∀ i < n, (skeleton hG w ℓ ρ (fun e k ↦ χ e k ω) i).pos ∈ T) ∧
      ∀ z ∈ A, (skeleton hG w ℓ ρ (fun e k ↦ χ e k ω) n).localTime z ≤ M} P := by
  let : MeasurableSpace V := ⊤
  let : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  simp only [Set.ofPred_exists]
  refine NullMeasurableSet.iUnion fun n ↦ ?_
  by_cases hn : n ≤ N
  case neg => simp [hn]
  simp only [hn, true_and, Set.ofPred_and, Set.ofPred_forall]
  refine (nullMeasurableSet_skeleton_pos hG ρ hw hm hc hχ hnn n T).compl.inter ?_
  refine NullMeasurableSet.inter ?_ ?_
  · exact NullMeasurableSet.iInter fun i ↦ NullMeasurableSet.iInter fun _ ↦
      nullMeasurableSet_skeleton_pos hG ρ hw hm hc hχ hnn i T
  · refine NullMeasurableSet.iInter fun z ↦ NullMeasurableSet.iInter fun _ ↦ ?_
    exact nullMeasurableSet_le ((aemeasurable_skeleton hG ρ hw hm hc hχ hnn n).2.2.1 z)
      aemeasurable_const

/-- We may test the first exit from `T` together with a bound on the local times
on `A`, using only clocks with source in `T`, up to a null event. -/
theorem exists_measurable_first_exit (hG : ∀ v, (G.neighborSet v).Nonempty) (ρ : V)
    (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Ici c)) (hc : ∀ v, c ≤ ℓ v)
    (hχ : ∀ e k, AEMeasurable (χ e k) P) (hnn : ∀ᵐ ω ∂P, ∀ e k, 0 ≤ χ e k ω)
    (T A : Set V) (N : ℕ) (M : ℝ) :
    ∃ B, MeasurableSet[MeasurableSpace.comap
      (fun ω (e : {e : G.Dart // e.fst ∈ T}) k ↦ χ e k ω) inferInstance] B ∧
      B =ᵐ[P] {ω | ∃ n ≤ N, (skeleton hG w ℓ ρ (fun e k ↦ χ e k ω) n).pos ∉ T ∧
        (∀ i < n, (skeleton hG w ℓ ρ (fun e k ↦ χ e k ω) i).pos ∈ T) ∧
        ∀ z ∈ A, (skeleton hG w ℓ ρ (fun e k ↦ χ e k ω) n).localTime z ≤ M} := by
  classical
  have : Countable G.Dart := Dart.toProd_injective.countable
  let D := {e : G.Dart // e.fst ∈ T}
  let Y := fun ω (e : D) k ↦ χ e k ω
  have hY : AEMeasurable Y P :=
    aemeasurable_pi_iff.mpr fun e ↦ aemeasurable_pi_iff.mpr (hχ e)
  let ψ (e : G.Dart) (k : ℕ) (x : D → ℕ → ℝ) :=
    if h : e.fst ∈ T then x ⟨e, h⟩ k else 0
  have hψ (e : G.Dart) (k : ℕ) : Measurable (ψ e k) := by
    by_cases h : e.fst ∈ T
    · simpa only [ψ, dite_eq_left h, Function.comp_def] using
        (measurable_pi_apply k).comp (measurable_pi_apply (⟨e, h⟩ : D))
    · simp only [ψ, dite_eq_right h]
      exact measurable_const
  have hnn' : ∀ᵐ x ∂P.map Y, ∀ e k, 0 ≤ ψ e k x := by
    refine (ae_map_iff hY ?_).mpr ?_
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun e ↦ MeasurableSet.iInter fun k ↦
        measurableSet_le measurable_const (hψ e k)
    · filter_upwards [hnn] with ω hω e k
      unfold ψ
      split
      · exact hω e k
      · exact le_rfl
  obtain ⟨E, hE, heq⟩ := nullMeasurableSet_exit hG ρ hw hm hc
    (fun e k ↦ (hψ e k).aemeasurable) hnn' T A N M
  refine ⟨Y ⁻¹' E, ⟨E, hE, rfl⟩, ?_⟩
  filter_upwards [ae_of_ae_map hY heq.symm] with ω hω
  have he (e : G.Dart) (h : e.fst ∈ T) : (fun k ↦ ψ e k (Y ω)) = (fun k ↦ χ e k ω) := by
    funext k
    simp only [ψ, dite_eq_left h, Y]
  refine hω.trans ⟨exit_event_mono he, exit_event_mono fun e h ↦ (he e h).symm⟩

/-- Whether `y` has been visited through jump `N` does not require clocks from `y`. -/
theorem exists_measurable_visit (hG : ∀ v, (G.neighborSet v).Nonempty) (ρ : V)
    (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Ici c)) (hc : ∀ v, c ≤ ℓ v)
    (hχ : ∀ e k, AEMeasurable (χ e k) P) (hnn : ∀ᵐ ω ∂P, ∀ e k, 0 ≤ χ e k ω)
    (y : V) (N : ℕ) :
    ∃ B, MeasurableSet[MeasurableSpace.comap
      (fun ω (e : {e : G.Dart // e.fst ≠ y}) k ↦ χ e k ω) inferInstance] B ∧
      B =ᵐ[P] {ω | ∃ n ≤ N, (skeleton hG w ℓ ρ (fun e k ↦ χ e k ω) n).pos = y} := by
  classical
  obtain ⟨B, hB, he⟩ := exists_measurable_first_exit hG ρ hw hm hc hχ hnn {z | z ≠ y} ∅ N 0
  refine ⟨B, hB, he.trans ?_⟩
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  simp only [Set.mem_ofPred_eq, not_not, Set.notMem_empty, false_implies, implies_true, and_true]
  constructor
  · rintro ⟨n, hn, hp, _⟩
    exact ⟨n, hn, hp⟩
  · rintro ⟨n, hn, hp⟩
    have h : ∃ m, (skeleton hG w ℓ ρ (fun e k ↦ χ e k ω) m).pos = y := ⟨n, hp⟩
    exact ⟨Nat.find h, (Nat.find_min' h hp).trans hn, Nat.find_spec h,
      fun _ hi ↦ Nat.find_min h hi⟩

/-- At first entry into the star centred at `v`, the local times within distance
two can be tested without any clock based in the star. -/
theorem exists_measurable_first_star (hG : ∀ v, (G.neighborSet v).Nonempty) (ρ : V)
    (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Ici c)) (hc : ∀ v, c ≤ ℓ v)
    (hχ : ∀ e k, AEMeasurable (χ e k) P) (hnn : ∀ᵐ ω ∂P, ∀ e k, 0 ≤ χ e k ω)
    (v : V) (N : ℕ) (M : ℝ) :
    ∃ B, MeasurableSet[MeasurableSpace.comap
      (fun ω (e : {e : G.Dart // e.fst ≠ v ∧ ¬ G.Adj v e.fst}) k ↦ χ e k ω) inferInstance] B ∧
      B =ᵐ[P] {ω | ∃ n ≤ N, ((skeleton hG w ℓ ρ (fun e k ↦ χ e k ω) n).pos = v ∨
          G.Adj v (skeleton hG w ℓ ρ (fun e k ↦ χ e k ω) n).pos) ∧
        (∀ i < n, (skeleton hG w ℓ ρ (fun e k ↦ χ e k ω) i).pos ≠ v ∧
          ¬ G.Adj v (skeleton hG w ℓ ρ (fun e k ↦ χ e k ω) i).pos) ∧
        ∀ z, G.dist v z ≤ 2 → (skeleton hG w ℓ ρ (fun e k ↦ χ e k ω) n).localTime z ≤ M} := by
  obtain ⟨B, hB, he⟩ := exists_measurable_first_exit hG ρ hw hm hc hχ hnn
    {z | z ≠ v ∧ ¬ G.Adj v z} {z | G.dist v z ≤ 2} N M
  refine ⟨B, hB, he.trans ?_⟩
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  simp only [Set.mem_ofPred_eq, ne_eq, ← not_or, not_not]

end NonlinearVRJP
