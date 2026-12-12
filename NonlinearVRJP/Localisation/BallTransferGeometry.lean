/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.ClockLaw
public import NonlinearVRJP.Localisation.InducedPath

/-!
# Finite balls and their clocks

In the transfer in Theorem 1.2(b) (`paper/main.tex`, lines 2172–2183),
we take the closed balls of positive integer radius centred at the
initial vertex. We check connectivity by following a shortest path
towards the centre. We restrict the same clocks to each induced graph.
-/

public section

open SimpleGraph MeasureTheory ProbabilityTheory Filter

namespace NonlinearVRJP

variable {V Ω : Type*} {G : SimpleGraph V}

private lemma reachable_center_of_walk {ρ x : V} (n : ℕ) (p : G.Walk x ρ)
    (hp : p.length ≤ n) :
    let U := {v | G.dist ρ v ≤ n}
    ∀ hx : x ∈ U, ∀ hρ : ρ ∈ U, (G.induce U).Reachable ⟨x, hx⟩ ⟨ρ, hρ⟩ := by
  induction p with
  | nil => exact fun _ _ ↦ Reachable.refl _
  | @cons x y z h p ih =>
    intro U hx hρ
    have hlen : p.length ≤ n := (Nat.le_succ _).trans hp
    have hy : y ∈ U := (dist_comm (G := G) (u := z) (v := y)).le.trans ((dist_le p).trans hlen)
    have ha : (G.induce U).Adj ⟨x, hx⟩ ⟨y, hy⟩ := h
    exact ha.reachable.trans (ih hlen hy hρ)

/-- The induced graph on every closed ball is connected. -/
theorem connected_induce_dist_le (hconn : G.Connected) (ρ : V) (n : ℕ) :
    (G.induce {v | G.dist ρ v ≤ n}).Connected := by
  let U := {v | G.dist ρ v ≤ n}
  have hρ : ρ ∈ U := by simp [U]
  have : Nonempty U := ⟨⟨ρ, hρ⟩⟩
  have hr (x : U) : (G.induce U).Reachable x ⟨ρ, hρ⟩ := by
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x.val ρ
    rw [dist_comm] at hp
    exact reachable_center_of_walk n p (hp.le.trans x.property) x.property hρ
  exact ⟨fun x y ↦ (hr x).trans (hr y).symm⟩

/-- A ball of radius at least one contains a neighbour of its centre. -/
theorem nontrivial_dist_le_succ [Nontrivial V] (hconn : G.Connected) (ρ : V) (n : ℕ) :
    Nontrivial {v | G.dist ρ v ≤ n + 1} := by
  obtain ⟨v, hv⟩ := neighborSet_nonempty_of_connected hconn ρ
  have h : G.Adj ρ v := hv
  exact ⟨⟨⟨ρ, by simp⟩, ⟨v, (dist_eq_one_iff_adj.mpr h).le.trans (Nat.succ_pos n)⟩,
    fun he ↦ h.ne (congrArg Subtype.val he)⟩⟩

/-- Every sufficiently large ball contains the entire range of a path
of finite range. -/
theorem eventually_dist_le_succ_of_finite_range (G : SimpleGraph V) (ρ : V)
    {X : ℕ → V} (h : (Set.range X).Finite) :
    ∀ᶠ n : ℕ in atTop, ∀ k, G.dist ρ (X k) ≤ n + 1 := by
  obtain ⟨N, hN⟩ := (h.image (G.dist ρ)).bddAbove
  filter_upwards [eventually_ge_atTop N] with n hn
  intro k
  exact (hN (Set.mem_image_of_mem _ (Set.mem_range_self k))).trans (hn.trans (Nat.le_succ n))

/-- Clocks restricted to any induced graph remain independent. -/
theorem iIndepFun_inducedDart [MeasurableSpace Ω] {P : Measure Ω}
    {χ : G.Dart → ℕ → Ω → ℝ} (hind : iIndepFun (fun q : G.Dart × ℕ ↦ χ q.1 q.2) P)
    (U : Set V) :
    iIndepFun (fun q : (G.induce U).Dart × ℕ ↦ χ (inducedDart U q.1) q.2) P := by
  refine hind.precomp (g := fun q : (G.induce U).Dart × ℕ ↦ (inducedDart U q.1, q.2)) ?_
  exact fun _ _ h ↦ Prod.ext (inducedDart_injective G U (congrArg Prod.fst h)) (congrArg (@Prod.snd G.Dart ℕ) h)

end NonlinearVRJP
