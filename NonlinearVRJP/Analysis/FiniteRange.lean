/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.Measurability
public import NonlinearVRJP.Construction.FiniteBall
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Hitting probabilities and finite range

In `paper/main.tex`, lines 119–121 and 379–386, the outer boundary of the ball
of radius `k + 1` is at distance `k + 2`. At the time `T_k` the process visits a
vertex of this boundary with a neighbour at distance `k + 3`.

We prove the pathwise implications of the first visit and the geometric iteration
in lines 537–589. The conditional probability estimates for the cut-set, the
next jump and confinement to a ball of radius one are separate steps.
-/

@[expose] public section

noncomputable section

open SimpleGraph MeasureTheory Filter Topology Set

namespace NonlinearVRJP

variable {V Ω : Type*} {G : SimpleGraph V} {ρ : V} {k n : ℕ}

/-- Vertices at which the process can first realise `T_k` (lines 381–383). -/
def outwardBoundary (G : SimpleGraph V) (ρ : V) (k : ℕ) : Set V :=
  {v | G.dist ρ v = k + 2 ∧ ∃ u, G.Adj v u ∧ G.dist ρ u = k + 3}

/-- The set `V_k^{(1)}` in lines 540–541. -/
def outerRegion (G : SimpleGraph V) (ρ : V) (k : ℕ) : Set V :=
  outwardBoundary G ρ k ∪ {v | k + 3 ≤ G.dist ρ v}

/-- The cut-set separating the root from the outer region (lines 542–545). -/
def cutSet (G : SimpleGraph V) (ρ : V) (k : ℕ) : Set V :=
  {v | v ∉ outerRegion G ρ k ∧ ∃ u, G.Adj v u ∧ u ∈ outerRegion G ρ k}

section Geometry

variable {x : ℕ → V}

/-- Up to and including the first hit of the specified boundary, the distance
from the root is at most `k + 2`. -/
theorem dist_le_before_outwardBoundary (hx : x 0 = ρ)
    (hadj : ∀ i, G.Adj (x i) (x (i + 1)))
    (h : ∀ i < n, x i ∉ outwardBoundary G ρ k) : G.dist ρ (x n) ≤ k + 2 := by
  induction n with
  | zero => simp [hx]
  | succ n ih =>
    have hn := ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
    by_contra hgt
    have hstep := (hadj n).reachable.dist_triangle_right ρ
    rw [dist_eq_one_iff_adj.mpr (hadj n)] at hstep
    exact h n (Nat.lt_succ_self _) ⟨by omega, x (n + 1), hadj n, by omega⟩

theorem notMem_outerRegion_before_hit (hx : x 0 = ρ)
    (hadj : ∀ i, G.Adj (x i) (x (i + 1)))
    (h : ∀ i < n, x i ∉ outwardBoundary G ρ k) (i : ℕ) (hi : i < n) :
    x i ∉ outerRegion G ρ k := by
  rintro (ha | hb)
  · exact h i hi ha
  · have hd := dist_le_before_outwardBoundary hx hadj (n := i)
      fun j hj ↦ h j (hj.trans hi)
    exact (Nat.not_succ_le_self (k + 2)) (le_trans hb hd)

/-- The predecessor of the first hit belongs to the cut-set (line 553). -/
theorem mem_cutSet_before_hit (hx : x 0 = ρ) (hadj : ∀ i, G.Adj (x i) (x (i + 1)))
    (h : ∀ i < n + 1, x i ∉ outwardBoundary G ρ k)
    (hn : x (n + 1) ∈ outwardBoundary G ρ k) : x n ∈ cutSet G ρ k :=
  ⟨notMem_outerRegion_before_hit hx hadj h n (Nat.lt_succ_self _),
    x (n + 1), hadj n, Or.inl hn⟩

theorem finite_cutSet [G.LocallyFinite] (hconn : G.Connected) (ρ : V) (k : ℕ) :
    (cutSet G ρ k).Finite := by
  apply (finite_setOf_dist_le hconn ρ (k + 2)).subset
  intro v hv
  change G.dist ρ v ≤ k + 2
  exact Nat.le_of_not_gt fun h ↦ hv.1 (Or.inr h)

/-- The entire ball of radius two around a vertex at distance `k + 3` is contained
in the union of the outer region and the cut-set. -/
theorem mem_outerRegion_or_cutSet_of_dist_le_two (hconn : G.Connected)
    {v u : V} (hv : G.dist ρ v = k + 3) (hu : G.dist v u ≤ 2) :
    u ∈ outerRegion G ρ k ∨ u ∈ cutSet G ρ k := by
  have hnear : ∀ z, G.Adj v z → z ∈ outerRegion G ρ k := by
    intro z hz
    have htri := hz.symm.reachable.dist_triangle_right ρ
    rw [dist_eq_one_iff_adj.mpr hz.symm] at htri
    by_cases hfar : k + 3 ≤ G.dist ρ z
    · exact Or.inr hfar
    · exact Or.inl ⟨by omega, v, hz.symm, hv⟩
  by_cases hou : u ∈ outerRegion G ρ k
  · exact Or.inl hou
  right
  refine ⟨hou, ?_⟩
  have hne : v ≠ u := fun he ↦ hou (Or.inr (show k + 3 ≤ G.dist ρ u by rw [← he, hv]))
  have htwo : G.dist v u = 2 := by
    have hgt := hconn.one_lt_dist_of_ne_of_not_adj hne (fun h ↦ hou (hnear u h))
    omega
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v u
  rw [htwo] at hp
  cases p with
  | nil => simp at hp
  | @cons a b c hab p =>
    have hp' : p.length = 1 := by simpa [Walk.length_cons] using hp
    exact ⟨b, (Walk.exists_length_eq_one_iff.mp ⟨p, hp'⟩).symm, hnear b hab⟩

end Geometry

section LocalTimes

variable [G.LocallyFinite] {hG : ∀ v, (G.neighborSet v).Nonempty} {w : ℝ → ℝ}
  {ℓ : V → ℝ} {χ : G.Dart → ℕ → ℝ} {c M : ℝ}

open Classical in
/-- The local time bound at `T_k^+` on `A_k ∩ B_k` (lines 553–568).
The cut-set occupation is summed over the holding intervals before `T_k`. -/
theorem localTime_le_two_mul_after_hit (hconn : G.Connected)
    (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e j, 0 ≤ χ e j)
    (hℓ : ∀ v, ℓ v ≤ M)
    (hbefore : ∀ i < n, (skeleton hG w ℓ ρ χ i).pos ∉ outwardBoundary G ρ k)
    (hcut : (∑ i ∈ Finset.range n,
      if (skeleton hG w ℓ ρ χ i).pos ∈ cutSet G ρ k then holding hG w ℓ ρ χ i else 0) ≤ M)
    (hnext : G.dist ρ (skeleton hG w ℓ ρ χ (n + 1)).pos = k + 3)
    (hcurrent : (skeleton hG w ℓ ρ χ (n + 1)).localTime (skeleton hG w ℓ ρ χ n).pos ≤ 2 * M)
    (u : V) (hu : G.dist (skeleton hG w ℓ ρ χ (n + 1)).pos u ≤ 2) :
    (skeleton hG w ℓ ρ χ (n + 1)).localTime u ≤ 2 * M := by
  by_cases he : u = (skeleton hG w ℓ ρ χ n).pos
  · exact he.symm ▸ hcurrent
  rw [skeleton_succ_localTime, Function.update_of_ne he, skeleton_localTime_eq_sum]
  rw [two_mul]
  refine add_le_add (hℓ u) (le_trans (Finset.sum_le_sum ?_) hcut)
  intro i hi
  split_ifs with hiu hic hic
  · exact le_rfl
  · have hout := notMem_outerRegion_before_hit
      (skeleton_zero_pos hG w ℓ ρ χ) (adj_skeleton_pos_succ hG w ℓ ρ χ)
      hbefore i (Finset.mem_range.mp hi)
    rw [hiu] at hout hic
    exact False.elim (hic ((mem_outerRegion_or_cutSet_of_dist_le_two hconn hnext hu).resolve_left hout))
  · exact holding_nonneg hw hc hχ i
  · exact le_rfl

end LocalTimes

section Probability

variable {X : Ω → ℕ → V}

/-- Hitting event `{T_k < ∞}` written on paths of the jump chain. -/
def hitEvent (G : SimpleGraph V) (ρ : V) (X : Ω → ℕ → V) (k : ℕ) : Set Ω :=
  {ω | ∃ i, X ω i ∈ outwardBoundary G ρ k}

/-- At the first hit, the next jump is outward and the subsequent path stays
within distance one of the new vertex. -/
def confinementEvent (G : SimpleGraph V) (ρ : V) (X : Ω → ℕ → V) (k : ℕ) : Set Ω :=
  {ω | ∃ n, X ω n ∈ outwardBoundary G ρ k ∧ (∀ i < n, X ω i ∉ outwardBoundary G ρ k) ∧
    G.dist ρ (X ω (n + 1)) = k + 3 ∧ ∀ i ≥ n + 1, G.dist (X ω (n + 1)) (X ω i) ≤ 1}

theorem antitone_hitEvent (hx : ∀ ω, X ω 0 = ρ)
    (hadj : ∀ ω i, G.Adj (X ω i) (X ω (i + 1))) : Antitone (hitEvent G ρ X) := by
  intro i j hij ω hω
  obtain ⟨n, hn⟩ := hω
  rcases hij.eq_or_lt with rfl | hlt
  · exact ⟨n, hn⟩
  by_contra h
  have hd := dist_le_before_outwardBoundary (hx ω) (hadj ω) (k := i) (n := n)
    fun m _ hm ↦ h ⟨m, hm⟩
  rw [hn.1] at hd
  omega

/-- Confinement after `T_k^+` prevents the hit at level `k + 3` (lines 574–576). -/
theorem disjoint_hitEvent_confinementEvent (hconn : G.Connected) (hx : ∀ ω, X ω 0 = ρ)
    (hadj : ∀ ω i, G.Adj (X ω i) (X ω (i + 1))) (k : ℕ) :
    Disjoint (hitEvent G ρ X (k + 3)) (confinementEvent G ρ X k) := by
  rw [Set.disjoint_left]
  rintro ω ⟨m, hm⟩ ⟨n, _, hbefore, hnext, hstay⟩
  have heq := hm.1
  by_cases hmn : m ≤ n
  · have hd := dist_le_before_outwardBoundary (hx ω) (hadj ω) (n := m)
      fun i hi ↦ hbefore i (lt_of_lt_of_le hi hmn)
    omega
  · have hd := hconn.dist_triangle (u := ρ) (v := X ω (n + 1)) (w := X ω m)
    have hdist := hstay m (by omega)
    omega

variable [G.LocallyFinite] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- For finite range it suffices that the hitting probabilities tend to zero.
This implication only needs outer probabilities. -/
theorem finite_range_ae_of_tendsto_hitEvent (hconn : G.Connected) (hx : ∀ ω, X ω 0 = ρ)
    (hadj : ∀ ω i, G.Adj (X ω i) (X ω (i + 1)))
    (ht : Tendsto (fun k : ℕ ↦ P.real (hitEvent G ρ X (3 * k))) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, (Set.range (X ω)).Finite := by
  rw [ae_iff, ← measureReal_eq_zero_iff]
  refine le_antisymm (ge_of_tendsto' ht fun k ↦ measureReal_mono ?_) measureReal_nonneg
  intro ω hω
  by_contra hn
  apply hω
  apply (finite_setOf_dist_le hconn ρ (3 * k + 2)).subset
  rintro _ ⟨n, rfl⟩
  exact dist_le_before_outwardBoundary (hx ω) (hadj ω) (n := n)
    fun i _ hi ↦ hn ⟨i, hi⟩

omit [G.LocallyFinite] in
/-- The probability calculation in lines 558–584. The three lower bounds are
written after multiplication by the probability of the conditioning event,
so the estimates also apply when a conditioning event has probability zero. -/
theorem prob_hitEvent_le_pow_of_confinement (hconn : G.Connected) (hx : ∀ ω, X ω 0 = ρ)
    (hadj : ∀ ω i, G.Adj (X ω i) (X ω (i + 1)))
    (hm : ∀ k, NullMeasurableSet (hitEvent G ρ X (3 * (k + 1))) P)
    (A B : ℕ → Set Ω) {a b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p)
    (hle : a * b * p ≤ 1)
    (hA : ∀ k, a * P.real (hitEvent G ρ X (3 * k)) ≤ P.real (A k))
    (hB : ∀ k, b * P.real (A k) ≤ P.real (B k))
    (hstay : ∀ k, p * P.real (B k) ≤ P.real (confinementEvent G ρ X (3 * k))) (k : ℕ) :
    P.real (hitEvent G ρ X (3 * k)) ≤ (1 - a * b * p) ^ k := by
  induction k with
  | zero => simpa only [Nat.mul_zero, pow_zero] using
      (measureReal_le_one (μ := P) (s := hitEvent G ρ X 0))
  | succ k ih =>
    have hdis := disjoint_hitEvent_confinementEvent hconn hx hadj (3 * k)
    rw [← Nat.mul_succ] at hdis
    have hsub : hitEvent G ρ X (3 * (k + 1)) ∪ confinementEvent G ρ X (3 * k) ⊆
        hitEvent G ρ X (3 * k) := by
      rintro ω (h | ⟨i, hi, _⟩)
      · exact antitone_hitEvent hx hadj (Nat.mul_le_mul_left 3 (Nat.le_succ k)) h
      · exact ⟨i, hi⟩
    have hsum := measureReal_mono (μ := P) hsub
    rw [measureReal_union₀' (hm k) hdis.aedisjoint] at hsum
    have hlower : a * b * p * P.real (hitEvent G ρ X (3 * k)) ≤
        P.real (confinementEvent G ρ X (3 * k)) := by
      rw [show a * b * p * P.real (hitEvent G ρ X (3 * k)) =
          p * (b * (a * P.real (hitEvent G ρ X (3 * k)))) by ring]
      exact le_trans (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (hA k) hb).trans (hB k)) hp) (hstay k)
    rw [pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hle))
    linarith only [hsum, hlower]

/-- Reduction of Theorem 1.2(a) to the exponential estimate of Theorem 3.1
for the actual skeleton of Section 2. -/
theorem finite_range_ae_of_geometric_bound (hconn : G.Connected)
    (hG : ∀ v, (G.neighborSet v).Nonempty) (w : ℝ → ℝ) (ℓ : V → ℝ) (ρ : V)
    (χ : G.Dart → ℕ → Ω → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (hlt : γ < 1)
    (h : ∀ k : ℕ, P.real (hitEvent G ρ
      (fun ω n ↦ (skeleton hG w ℓ ρ (fun e i ↦ χ e i ω) n).pos) (3 * k)) ≤ γ ^ k) :
    ∀ᵐ ω ∂P, (Set.range fun n ↦ (skeleton hG w ℓ ρ (fun e i ↦ χ e i ω) n).pos).Finite := by
  apply finite_range_ae_of_tendsto_hitEvent (X := fun ω n ↦
    (skeleton hG w ℓ ρ (fun e i ↦ χ e i ω) n).pos) (ρ := ρ) hconn (fun _ ↦ rfl)
    (fun _ ↦ adj_skeleton_pos_succ _ _ _ _ _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one hγ hlt) (fun _ ↦ measureReal_nonneg) h

omit [IsProbabilityMeasure P] in
/-- The hitting event is null measurable for the actual strong construction.
This holds without independence and without any assertion on ties. -/
theorem nullMeasurableSet_hitEvent (hconn : G.Connected)
    (hG : ∀ v, (G.neighborSet v).Nonempty) (ρ : V) {w : ℝ → ℝ} {ℓ : V → ℝ}
    {χ : G.Dart → ℕ → Ω → ℝ} {c : ℝ} (hw : ∀ t, c ≤ t → 0 < w t)
    (hmono : MonotoneOn w (Ici c)) (hc : ∀ v, c ≤ ℓ v)
    (hχ : ∀ e i, AEMeasurable (χ e i) P) (hnn : ∀ᵐ ω ∂P, ∀ e i, 0 ≤ χ e i ω)
    (k : ℕ) : NullMeasurableSet (hitEvent G ρ
      (fun ω n ↦ (skeleton hG w ℓ ρ (fun e i ↦ χ e i ω) n).pos) k) P := by
  have := countable_of_connected hconn
  rw [hitEvent, Set.ofPred_exists]
  exact NullMeasurableSet.iUnion fun n ↦
    nullMeasurableSet_skeleton_pos hG ρ hw hmono hc hχ hnn n (outwardBoundary G ρ k)

/-- The three probability estimates of lines 558–572 suffice for finite range.
Here `A k` denotes the intersection of `{T_{3k} < ∞}` with the cut-set event and
`B k` its further intersection with the outward jump event. -/
theorem finite_range_ae_of_confinement (hconn : G.Connected)
    (hG : ∀ v, (G.neighborSet v).Nonempty) (ρ : V) {w : ℝ → ℝ} {ℓ : V → ℝ}
    {χ : G.Dart → ℕ → Ω → ℝ} {c : ℝ} (hw : ∀ t, c ≤ t → 0 < w t)
    (hmono : MonotoneOn w (Ici c)) (hc : ∀ v, c ≤ ℓ v)
    (hχ : ∀ e i, AEMeasurable (χ e i) P) (hnn : ∀ᵐ ω ∂P, ∀ e i, 0 ≤ χ e i ω)
    (A B : ℕ → Set Ω) {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 < p)
    (hle : a * b * p ≤ 1)
    (hA : ∀ k, a * P.real (hitEvent G ρ
      (fun ω n ↦ (skeleton hG w ℓ ρ (fun e i ↦ χ e i ω) n).pos) (3 * k)) ≤ P.real (A k))
    (hB : ∀ k, b * P.real (A k) ≤ P.real (B k))
    (hstay : ∀ k, p * P.real (B k) ≤ P.real (confinementEvent G ρ
      (fun ω n ↦ (skeleton hG w ℓ ρ (fun e i ↦ χ e i ω) n).pos) (3 * k))) :
    ∀ᵐ ω ∂P, (Set.range fun n ↦ (skeleton hG w ℓ ρ (fun e i ↦ χ e i ω) n).pos).Finite := by
  refine finite_range_ae_of_geometric_bound hconn hG w ℓ ρ χ
    (sub_nonneg.mpr hle) (sub_lt_self _ (mul_pos (mul_pos ha hb) hp)) ?_
  exact prob_hitEvent_le_pow_of_confinement hconn (fun _ ↦ rfl)
    (fun _ ↦ adj_skeleton_pos_succ _ _ _ _ _)
    (fun _ ↦ nullMeasurableSet_hitEvent hconn hG ρ hw hmono hc hχ hnn _)
    A B hb.le hp.le hle hA hB hstay

end Probability

end NonlinearVRJP
