/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Localisation.BallTransferGeometry
public import NonlinearVRJP.Localisation.PairAlternatives
import NonlinearVRJP.Localisation.Star
import NonlinearVRJP.Construction.ResidualPos
import NonlinearVRJP.Provider.FiniteRange

/-!
# Transfer of localisation from finite graphs

For Theorem 1.2(b) (`paper/main.tex`, lines 2172–2183), we restrict the
clocks to balls centred at the starting vertex. By Theorem 1.2(a) the
path stays in every sufficiently large ball. On this event we transfer
uniqueness from the restricted process to the original one.

We verify the reduction to the probability estimates in Propositions
5.5 and 5.7 on finite graphs. Almost surely, either all three conclusions
of Theorem 1.2(b) hold or one of the two pair events occurs in every
sufficiently large finite ball.
-/

@[expose] public section

open Filter SimpleGraph MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NonlinearVRJP

variable {V Ω : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {w : ℝ → ℝ} {ℓ : V → ℝ} {c β C r : ℝ}

/-- On each path confined to U, uniqueness in the induced graph suffices.
Every vertex of infinite local time has been visited, so it belongs to U. -/
theorem existsUnique_totalLocalTime_of_induce {U : Set V} [(G.induce U).LocallyFinite]
    {hG : ∀ v, (G.neighborSet v).Nonempty} {ρ : V} {χ : G.Dart → ℕ → ℝ}
    (hU : ∀ v, ((G.induce U).neighborSet v).Nonempty) (hρ : ρ ∈ U)
    (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c))
    (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e n, 0 ≤ χ e n)
    (hstrict : ∀ n e, 0 < (skeleton hG w ℓ ρ χ n).residual e)
    (hstay : ∀ n, (skeleton hG w ℓ ρ χ n).pos ∈ U)
    (hunique : ∃! v : U, totalLocalTime hU w (fun z ↦ ℓ z) ⟨ρ, hρ⟩
      (fun e ↦ χ (inducedDart U e)) v = ⊤) :
    ∃! v, totalLocalTime hG w ℓ ρ χ v = ⊤ := by
  have he := totalLocalTime_induce hU hρ hw hc hχ hstrict hstay
  obtain ⟨v, hv, hv'⟩ := hunique
  refine ⟨v.val, (he v).symm.trans hv, ?_⟩
  intro u hu
  obtain ⟨n, hn⟩ := (infinite_visits_of_totalLocalTime_eq_top hw hm hc hχ hu).nonempty
  have hu' : u ∈ U := (show (skeleton hG w ℓ ρ χ n).pos = u from hn) ▸ hstay n
  exact congrArg Subtype.val (hv' ⟨u, hu'⟩ ((he ⟨u, hu'⟩).trans hu))

/-- The union of the events in Propositions 5.5 and 5.7 over all eligible
pairs in a finite graph. -/
def pairEvent [Fintype V] (hG : ∀ v, (G.neighborSet v).Nonempty) (w : ℝ → ℝ)
    (ℓ : V → ℝ) (ρ : V) (χ : G.Dart → ℕ → ℝ) : Prop :=
  let I := {i | totalLocalTime hG w ℓ ρ χ i = ⊤}
  let T := localTime hG w ℓ ρ χ
  (∃ i j, G.Adj i j ∧
    0 < liminf (fun t ↦ min (w (T i t)) (w (T j t)) / (∑ k, w (T k t))) atTop) ∨
  ((∀ u ∈ I, ∀ v ∈ I, u ≠ v → 2 ≤ G.dist u v) ∧
    ∃ i j, G.dist i j = 2 ∧ 0 < liminf (fun t ↦ min (T i t) (T j t) / t) atTop)

variable [Nontrivial V] (hconn : G.Connected)

/-- We take the induced graph on the ball of radius n + 1 and the
original clocks on its directed edges. -/
def ballPairEvent (w : ℝ → ℝ) (ℓ : V → ℝ) (ρ : V) (χ : G.Dart → ℕ → ℝ) (n : ℕ) : Prop :=
  let U := {v | G.dist ρ v ≤ n + 1}
  letI : Fintype U := (finite_setOf_dist_le hconn ρ (n + 1)).fintype
  letI : Nontrivial U := nontrivial_dist_le_succ hconn ρ n
  letI : (G.induce U).LocallyFinite := fun v ↦ ((G.induce U).neighborSet v).toFinite.fintype
  let g := neighborSet_nonempty_of_connected (connected_induce_dist_le hconn ρ (n + 1))
  pairEvent g w (fun v ↦ ℓ v) ⟨ρ, by simp⟩ (fun e ↦ χ (inducedDart U e))

variable (hw : ∀ t, c ≤ t → 0 < w t) (hm : MonotoneOn w (Set.Ici c))
  (hcont : ContinuousOn w (Set.Ici c)) (hc : ∀ v, c ≤ ℓ v) (hpos : ∀ v, 0 < ℓ v)
  (hint : IntegrableOn (fun t ↦ (w t)⁻¹) (Set.Ici c))
  (hβ : 1 < β) (hC : 0 < C) (hr : 0 < r)
  (hscale : ∀ t, c ≤ t → ∀ q : ℝ, 0 < q → q ≤ r → c ≤ q * t → w (q * t) ≤ C * q ^ β * w t)
  (hlower : ∀ q > 0, ∃ ε > 0, ∀ᶠ t in atTop, ε ≤ w (q * t) / w t)
  (ρ : V) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (χ : G.Dart → ℕ → Ω → ℝ) (hind : iIndepFun (fun q : G.Dart × ℕ ↦ χ q.1 q.2) P)
  (hlaw : ∀ e k, HasLaw (χ e k) (expMeasure 1) P)

local notation "g" => neighborSet_nonempty_of_connected hconn
local notation "Y" => (fun ω e k ↦ χ e k ω)

include hw hm hcont hc hpos hint hβ hC hr hscale hlower hind hlaw

/-- The finite-graph alternative in every fixed ball, on the event that
the original path stays in that ball. -/
theorem ae_unique_or_pair_on_ball (n : ℕ) :
    ∀ᵐ ω ∂P, (∀ k, G.dist ρ (skeleton g w ℓ ρ (Y ω) k).pos ≤ n + 1) →
      (∃! v, totalLocalTime g w ℓ ρ (Y ω) v = ⊤) ∨ ballPairEvent hconn w ℓ ρ (Y ω) n := by
  let U := {v | G.dist ρ v ≤ n + 1}
  let : Fintype U := (finite_setOf_dist_le hconn ρ (n + 1)).fintype
  let : Nontrivial U := nontrivial_dist_le_succ hconn ρ n
  let : (G.induce U).LocallyFinite := fun v ↦ ((G.induce U).neighborSet v).toFinite.fintype
  have hρ : ρ ∈ U := by simp [U]
  have hU : (G.induce U).Connected := connected_induce_dist_le hconn ρ (n + 1)
  have hpair := ae_unique_or_pair (ℓ := fun v : U ↦ ℓ v) hU hw hm hcont
    (fun v ↦ hc v) (fun v ↦ hpos v) hint hβ hC hr hscale hlower ⟨ρ, hρ⟩ P
    (fun e ↦ χ (inducedDart U e)) (iIndepFun_inducedDart hind U)
    (fun e k ↦ hlaw (inducedDart U e) k)
  filter_upwards [hpair, ae_clock_regular hconn P χ hind hlaw,
    ae_residual_pos hconn hw hm hc ρ P χ hind hlaw] with ω halt hω hstrict
  intro hstay
  rcases halt with hunique | he
  · exact Or.inl (existsUnique_totalLocalTime_of_induce (neighborSet_nonempty_of_connected hU)
      hρ hw hm hc hω.1 hstrict hstay hunique)
  exact Or.inr he

/-- Almost surely either localisation holds on the original graph, with
the visit assertions of Theorem 1.2(b), or a pair event occurs for the
restricted clocks in every sufficiently large finite ball. -/
theorem ae_star_or_ball_pair (hdeg : BddAbove (Set.range fun v ↦ G.degree v))
    (hℓ : BddAbove (Set.range ℓ)) :
    ∀ᵐ ω ∂P,
      let X := fun n ↦ (skeleton g w ℓ ρ (Y ω) n).pos
      let L := totalLocalTime g w ℓ ρ (Y ω)
      (∃ v, (L v = ⊤ ∧ ∀ u, L u = ⊤ → u = v) ∧
        (∀ u, G.Adj v u → {n | X n = u}.Infinite) ∧
        (∀ u, 2 ≤ G.dist v u → {n | X n = u}.Finite)) ∨
      ∀ᶠ n : ℕ in atTop, ballPairEvent hconn w ℓ ρ (Y ω) n := by
  obtain ⟨d, hd⟩ := hdeg
  obtain ⟨A, hA⟩ := hℓ
  have hfin := Provider.finite_range_of_bounds (d := d) (I := A) hconn g
    (fun v ↦ hd (Set.mem_range_self v)) hw hm hint hc
    (fun v ↦ hA (Set.mem_range_self v)) ρ P χ hind hlaw
  have hall := ae_all_iff.mpr (ae_unique_or_pair_on_ball hconn hw hm hcont hc hpos hint
    hβ hC hr hscale hlower ρ P χ hind hlaw)
  filter_upwards [hfin, hall, ae_star_of_local_exclusion hconn hw hm hc ρ P χ hind hlaw]
    with ω hf halt hstar
  intro X L
  by_cases h : ∃! v, L v = ⊤
  · obtain ⟨v, -, hu⟩ := h
    have he (i j : V) (hi : L i = ⊤) (hj : L j = ⊤) : i = j := (hu i hi).trans (hu j hj).symm
    refine Or.inl (hstar hf (fun i j ha hi hj ↦ ha.ne (he i j hi hj)) ?_)
    intro i j hd hi hj
    rw [he i j hi hj, dist_self] at hd
    exact (by decide : (0 : ℕ) ≠ 2) hd
  right
  filter_upwards [eventually_dist_le_succ_of_finite_range G ρ hf] with n hn
  exact (halt n hn).resolve_left h

end NonlinearVRJP
