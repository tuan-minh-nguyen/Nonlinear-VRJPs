/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.Skeleton

/-!
# Coupling with an induced subgraph

For Theorem 1.2(b) (`paper/main.tex`, lines 2172–2182) we restrict the
clocks to the directed edges in a vertex set U. If the original path
stays in U and all its residual clocks are strictly positive, each
minimising neighbour is still available and unique. Thus the two paths
and their local times agree on U.
-/

@[expose] public section

open SimpleGraph
open scoped ENNReal

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V}

/-- A directed edge in the induced subgraph as a directed edge of G. -/
def inducedDart (U : Set V) (e : (G.induce U).Dart) : G.Dart :=
  ⟨(e.fst.val, e.snd.val), e.adj⟩

theorem inducedDart_injective (G : SimpleGraph V) (U : Set V) :
    Function.Injective (inducedDart (G := G) U) := by
  intro e f h
  exact Dart.ext e f (Prod.ext (Subtype.ext (congrArg (fun d : G.Dart ↦ d.fst) h))
    (Subtype.ext (congrArg (fun d : G.Dart ↦ d.snd) h)))

variable [G.LocallyFinite] {U : Set V} [(G.induce U).LocallyFinite]
  {hG : ∀ v, (G.neighborSet v).Nonempty}
  {hU : ∀ v, ((G.induce U).neighborSet v).Nonempty}
  {w : ℝ → ℝ} {ℓ : V → ℝ} {ρ : V} {χ : G.Dart → ℕ → ℝ} {c : ℝ}

omit [G.LocallyFinite] [(G.induce U).LocallyFinite] in
private theorem ratio_induce {s : SkeletonState G} {r : SkeletonState (G.induce U)}
    (hp : r.pos.val = s.pos) (hL : ∀ v : U, r.localTime v = s.localTime v)
    (hR : ∀ e, r.residual e = s.residual (inducedDart U e))
    (u : (G.induce U).neighborSet r.pos) (v : G.neighborSet s.pos)
    (hu : u.val.val = v.val) : r.ratio w u = s.ratio w v := by
  have he : inducedDart U ⟨(r.pos, u.val), u.property⟩ = (⟨(s.pos, v.val), v.property⟩ : G.Dart) :=
    Dart.ext _ _ (Prod.ext hp hu)
  unfold SkeletonState.ratio
  rw [hL, hR, he, hu]

/-- The original minimiser is available inside U. A tie with any other
minimiser would make its residual zero after that jump. -/
private theorem next_induce {s : SkeletonState G} {r : SkeletonState (G.induce U)}
    (hp : r.pos.val = s.pos) (hL : ∀ v : U, r.localTime v = s.localTime v)
    (hR : ∀ e, r.residual e = s.residual (inducedDart U e))
    (hw : ∀ v, 0 < w (s.localTime v))
    (hstrict : ∀ e, 0 < (s.step hG w χ).residual e)
    (hstay : (s.next hG w).val ∈ U) :
    (r.next hU w).val.val = (s.next hG w).val ∧
      r.holdingTime hU w = s.holdingTime hG w := by
  let u := r.next hU w
  let v := s.next hG w
  have hadj : G.Adj s.pos u.val.val := by rw [← hp]; exact u.property
  have hadj' : G.Adj r.pos.val v.val := by rw [hp]; exact v.property
  let x : G.neighborSet s.pos := ⟨u.val.val, hadj⟩
  let y : (G.induce U).neighborSet r.pos := ⟨⟨v.val, hstay⟩, hadj'⟩
  have h₁ : r.holdingTime hU w = s.ratio w x := ratio_induce hp hL hR u x rfl
  have h₂ : r.ratio w y = s.holdingTime hG w := ratio_induce hp hL hR y v rfl
  have heq : r.holdingTime hU w = s.holdingTime hG w := le_antisymm
    ((r.ratio_next_le hU w y).trans_eq h₂) ((s.ratio_next_le hG w x).trans_eq h₁.symm)
  refine ⟨?_, heq⟩
  by_contra hne
  have h := hstrict ⟨(s.pos, u.val.val), hadj⟩
  simp only [SkeletonState.step, ite_true, ite_eq_right hne, u] at h
  exact (ne_of_lt ((lt_div_iff₀' (hw u.val.val)).mpr (sub_pos.mp h))) (heq.symm.trans h₁)

open Classical in
private theorem step_induce {s : SkeletonState G} {r : SkeletonState (G.induce U)}
    (hp : r.pos.val = s.pos) (hL : ∀ v : U, r.localTime v = s.localTime v)
    (hR : ∀ e, r.residual e = s.residual (inducedDart U e))
    (hJ : ∀ e, r.jumps e = s.jumps (inducedDart U e))
    (hn : (r.next hU w).val.val = (s.next hG w).val)
    (ht : r.holdingTime hU w = s.holdingTime hG w)
    (χ : G.Dart → ℕ → ℝ) :
    let r' := r.step hU w (fun e ↦ χ (inducedDart U e))
    let s' := s.step hG w χ
    (∀ v : U, r'.localTime v = s'.localTime v) ∧
    (∀ e, r'.residual e = s'.residual (inducedDart U e)) ∧
    (∀ e, r'.jumps e = s'.jumps (inducedDart U e)) := by
  have hf (e : (G.induce U).Dart) : e.fst = r.pos ↔ (inducedDart U e).fst = s.pos :=
    ⟨fun h ↦ (congrArg Subtype.val h).trans hp, fun h ↦ Subtype.ext (h.trans hp.symm)⟩
  have hs (e : (G.induce U).Dart) :
      e.snd = (r.next hU w).val ↔ (inducedDart U e).snd = (s.next hG w).val :=
    ⟨fun h ↦ (congrArg Subtype.val h).trans hn, fun h ↦ Subtype.ext (h.trans hn.symm)⟩
  refine ⟨?_, ?_, ?_⟩
  · intro v
    by_cases hv : v = r.pos
    · subst v
      simp only [SkeletonState.step, Function.update_self, hL, hp, ht]
    · have hv' : v.val ≠ s.pos := fun h ↦ hv (Subtype.ext (h.trans hp.symm))
      simp only [SkeletonState.step, Function.update, dite_eq_right hv, dite_eq_right hv', hL]
  · intro e
    simp only [SkeletonState.step, hf, hs, hR, hJ, hL, ht]
    rfl
  · intro e
    simp only [SkeletonState.step, hf, hs, hJ]

variable (hU : ∀ v, ((G.induce U).neighborSet v).Nonempty) (hρ : ρ ∈ U)
  (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v)
  (hχ : ∀ e n, 0 ≤ χ e n)
  (hstrict : ∀ n e, 0 < (skeleton hG w ℓ ρ χ n).residual e)
  (hstay : ∀ n, (skeleton hG w ℓ ρ χ n).pos ∈ U)

local notation "S" => skeleton hG w ℓ ρ χ
local notation "R" => skeleton hU w (fun z ↦ ℓ z) (Subtype.mk ρ hρ) (fun e ↦ χ (inducedDart U e))

include hw hc hχ hstrict hstay

/-- Coupling at all jump times with the same clocks on the induced edges. -/
theorem skeleton_induce (n : ℕ) :
    (R n).time = (S n).time ∧ (R n).pos.val = (S n).pos ∧
    (∀ v : U, (R n).localTime v = (S n).localTime v) ∧
    (∀ e, (R n).residual e = (S n).residual (inducedDart U e)) ∧
    (∀ e, (R n).jumps e = (S n).jumps (inducedDart U e)) := by
  induction n with
  | zero => exact ⟨rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  | succ n ih =>
    obtain ⟨ht, hp, hL, hR, hJ⟩ := ih
    have hp' (v : V) : 0 < w ((S n).localTime v) :=
      hw _ ((hc v).trans ((admissible_skeleton hw hc hχ n).2 v))
    have hnext := hstay (n+1)
    rw [skeleton_succ_pos] at hnext
    have hr := hstrict (n+1)
    rw [skeleton_succ] at hr
    obtain ⟨hn, hd⟩ := next_induce (hU := hU) hp hL hR hp' hr hnext
    rw [skeleton_succ, skeleton_succ]
    exact ⟨congrArg₂ (· + ·) ht hd, hn, step_induce hp hL hR hJ hn hd χ⟩

/-- The original and restricted processes have the same total local
time at every vertex of U whenever the original path stays in U. -/
theorem totalLocalTime_induce (v : U) :
    totalLocalTime hU w (fun z ↦ ℓ z) (Subtype.mk ρ hρ) (fun e ↦ χ (inducedDart U e)) v =
      totalLocalTime hG w ℓ ρ χ v := by
  unfold totalLocalTime
  exact iSup_congr fun n ↦ congrArg ENNReal.ofReal
    ((skeleton_induce hU hρ hw hc hχ hstrict hstay n).2.2.1 v)

end NonlinearVRJP
