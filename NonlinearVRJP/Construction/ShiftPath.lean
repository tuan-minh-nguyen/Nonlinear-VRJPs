/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Construction.EnlargeClock

/-!
# Changing the unused part of one exponential clock

For Proposition 2.1 (`paper/main.tex`, lines 275–298), we vary the clock
active at jump n without changing the history up to n. We may decrease
the clock by less than its residual at n, or increase it by any amount.
-/

@[expose] public section

open SimpleGraph

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {hG : ∀ v, (G.neighborSet v).Nonempty} {w : ℝ → ℝ} {ℓ : V → ℝ} {ρ : V}
  {χ ψ : G.Dart → ℕ → ℝ} {c : ℝ}

/-- At times up to n we record the jump times, visited vertices, local
times and numbers of traversals. We omit the unused parts of clocks. -/
noncomputable def jumpHistory (hG : ∀ v, (G.neighborSet v).Nonempty) (w : ℝ → ℝ)
    (ℓ : V → ℝ) (ρ : V) (χ : G.Dart → ℕ → ℝ) (n : ℕ) :
    Fin (n + 1) → ℝ × V × (V → ℝ) × (G.Dart → ℕ) :=
  fun k ↦ let s := skeleton hG w ℓ ρ χ k.val
          (s.time, s.pos, s.localTime, s.jumps)

local notation "S" => skeleton hG w ℓ ρ χ
local notation "U" => skeleton hG w ℓ ρ ψ

variable (hw : ∀ t, c ≤ t → 0 < w t) (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ d i, 0 ≤ χ d i)
  (e : G.Dart) (m n : ℕ)

include hw hc hχ

private lemma residual_antitone_of_jumps_eq {k : ℕ} (hkn : k ≤ n)
    (hj : (S k).jumps e = (S n).jumps e) : (S n).residual e ≤ (S k).residual e := by
  have hmono : Monotone (fun i ↦ (S i).consumed χ e) := by
    refine monotone_nat_of_le_succ fun i ↦ ?_
    have hs := admissible_skeleton (hG := hG) (ρ := ρ) hw hc hχ i
    rw [skeleton_succ, SkeletonState.consumed_step hG χ hw hc hs]
    refine le_add_of_nonneg_right (mul_nonneg (hw _ ((hc _).trans (hs.2 _))).le ?_)
    rw [← skeleton_succ]
    exact sub_nonneg.mpr (monotone_skeleton_localTime hw hc hχ e.fst (Nat.le_succ i))
  have h := hmono hkn
  simp only [SkeletonState.consumed, hj, sub_le_sub_iff_left] at h
  exact h

variable (hoff : ∀ d j, (d,j) ≠ (e,m) → ψ d j = χ d j)
  (hstrict : ∀ k, ∀ d, 0 < (skeleton hG w ℓ ρ χ k).residual d)
  (hj : (skeleton hG w ℓ ρ χ n).jumps e = m)
  (hpos : 0 < (skeleton hG w ℓ ρ χ n).residual e + (ψ e m - χ e m))

include hoff hstrict hj hpos

/-- We may change the active clock at e as long as the remaining time
stays strictly positive. Only its own residual changes at jump n. -/
theorem jumpHistory_eq_of_active_clock :
    jumpHistory hG w ℓ ρ ψ n = jumpHistory hG w ℓ ρ χ n ∧
    (U n).jumps = (S n).jumps ∧
    (U n).residual e = (S n).residual e + (ψ e m - χ e m) ∧
    ∀ d, d ≠ e → (U n).residual d = (S n).residual d := by
  classical
  have hpos' (k : ℕ) (hk : k ≤ n) (d : G.Dart) :
      0 < (S k).residual d + (ψ d ((S k).jumps d) - χ d ((S k).jumps d)) := by
    by_cases hd : (d,(S k).jumps d) = (e,m)
    · obtain ⟨rfl, he⟩ := Prod.mk.inj hd
      rw [he]
      exact hpos.trans_le (add_le_add_left
        (residual_antitone_of_jumps_eq hw hc hχ _ n hk (he.trans hj.symm)) _)
    · rw [hoff _ _ hd, sub_self, add_zero]
      exact hstrict k d
  have hag (k : ℕ) (hk : k ≤ n) :
      (U k).time = (S k).time ∧ (U k).pos = (S k).pos ∧
      (U k).localTime = (S k).localTime ∧ (U k).jumps = (S k).jumps ∧
      ∀ d, (U k).residual d = (S k).residual d +
        (ψ d ((S k).jumps d) - χ d ((S k).jumps d)) := by
    induction k with
    | zero =>
      refine ⟨rfl, rfl, rfl, rfl, fun d ↦ ?_⟩
      change ψ d 0 = χ d 0 + (ψ d 0 - χ d 0)
      rw [add_sub_cancel]
    | succ k ih =>
      obtain ⟨ht, hp, hl, hjk, he⟩ := ih (Nat.le_of_succ_le hk)
      have hs := admissible_skeleton (hG := hG) (ρ := ρ) hw hc hχ k
      have hw' (v) : 0 < w ((S k).localTime v) := hw _ ((hc v).trans (hs.2 v))
      have hu' (v) : 0 < w ((U k).localTime v) := by rw [hl]; exact hw' v
      have hwinner (d : G.Dart) (hf : d.fst = (S k).pos)
          (hd : d.snd = ((S k).next hG w : V)) :
          (U k).residual d = w ((S k).localTime d.snd) * (S k).holdingTime hG w := by
        have hne : (d, (S k).jumps d) ≠ (e,m) := by
          intro h
          obtain ⟨hde, hm⟩ := Prod.mk.inj h
          have hm' : (S (k+1)).jumps d ≤ m := by
            rw [hde, ← hj]
            exact monotone_skeleton_jumps _ hk
          rw [skeleton_jumps_succ, ite_eq_left ⟨hf, by rw [skeleton_succ_pos]; exact hd⟩,
            hm] at hm'
          exact Nat.not_succ_le_self _ hm'
        rw [he, hoff _ _ hne, sub_self, add_zero, edge_time_eq hw' d hf hd]
      have hle : (U k).holdingTime hG w ≤ (S k).holdingTime hG w := by
        let d : G.Dart := ⟨((S k).pos, (S k).next hG w), ((S k).next hG w).2⟩
        have h := edge_time_le (hG := hG) hu' d hp.symm
        rw [hl, hwinner d rfl rfl] at h
        exact le_of_mul_le_mul_left h (hw' _)
      let d : G.Dart := ⟨((U k).pos, (U k).next hG w), ((U k).next hG w).2⟩
      have heq := edge_time_eq (hG := hG) hu' d rfl rfl
      rw [hl] at heq
      have hn : (↑((U k).next hG w) : V) = (↑((S k).next hG w) : V) := by
        by_contra hne
        have h := hpos' (k+1) hk d
        have hf : d.fst = (S k).pos := hp
        have hd : d.snd ≠ ((S k).next hG w : V) := hne
        rw [skeleton_succ] at h
        simp only [SkeletonState.step, ite_eq_left hf, ite_eq_right hd,
          ite_eq_right (not_and_of_not_right _ hd)] at h
        have hm := mul_le_mul_of_nonneg_left hle (hw' d.snd).le
        rw [heq, he] at hm
        linarith
      have hh : (U k).holdingTime hG w = (S k).holdingTime hG w := by
        rw [hwinner d hp hn] at heq
        exact mul_left_cancel₀ (hw' _).ne' heq
      rw [skeleton_succ, skeleton_succ]
      simp only [SkeletonState.step, ht, hp, hl, hjk, hh, hn, true_and]
      intro f
      by_cases hd : f.fst = (S k).pos
      · by_cases hd' : f.snd = ((S k).next hG w : V)
        · simp only [ite_eq_left hd, ite_eq_left hd', ite_eq_left (And.intro hd hd')]
          ring
        · simp only [ite_eq_left hd, ite_eq_right hd', ite_eq_right (not_and_of_not_right _ hd'), he]
          ring
      · simp only [ite_eq_right hd, ite_eq_right (not_and_of_not_left _ hd), he]
  obtain ⟨_, _, _, he, hr⟩ := hag n le_rfl
  refine ⟨?_, he, ?_, ?_⟩
  · funext k
    obtain ⟨ht, hp, hl, hj', _⟩ := hag k.val (Nat.le_of_lt_succ k.isLt)
    simp only [jumpHistory, ht, hp, hl, hj']
  · rw [hr, hj]
  · intro d hd
    rw [hr, hoff _ _ (fun h ↦ hd (Prod.mk.inj h).1), sub_self, add_zero]

end NonlinearVRJP
