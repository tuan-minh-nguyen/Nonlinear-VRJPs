/-
Copyright (c) 2026 Andrea Collevecchio and Tuan-Minh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NonlinearVRJP.Poisson.OccupationTail
public import NonlinearVRJP.Poisson.ReciprocalTail

/-!
# Integrated lower bounds from visits to one vertex

For Propositions 5.5 and 5.7 (`paper/main.tex`, lines 1130–1146 and 1445–1451),
we integrate a lower bound valid during visits to a vertex of infinite local
time. We first retain the local time at that vertex as the lower endpoint.
On a finite graph we then replace it by elapsed time plus the sum of the
initial local times. The exponents in the two applications are 3 and 2.
-/

public section

open SimpleGraph MeasureTheory Set Finset

namespace NonlinearVRJP

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] [DecidableEq V]
  {hG : ∀ v, (G.neighborSet v).Nonempty} {w : ℝ → ℝ} {ℓ : V → ℝ}
  {ρ : V} {χ : G.Dart → ℕ → ℝ} {c t B : ℝ} {p : ℕ} {f : ℝ → ℝ}

local notation "L" => localTime hG w ℓ ρ χ
local notation "X" => position hG w ℓ ρ χ

/-- We bound the integral on `Ioi t` using the reciprocal tail starting at
the local time of `i` at time `t`. -/
theorem mul_reciprocalTail_localTime_le_integral_of_occupation
    (hw : ∀ u, c ≤ u → 0 < w u) (hm : MonotoneOn w (Ici c))
    (hc : ∀ v, c ≤ ℓ v) (hχ : ∀ e k, 0 ≤ χ e k)
    (hcont : ContinuousOn w (Ici c)) (hint : IntegrableOn (fun u ↦ (w u)⁻¹) (Ici c))
    (i : V) (hi : totalLocalTime hG w ℓ ρ χ i = ⊤) (hp : 0 < p) (ht : 0 ≤ t)
    (hintf : IntegrableOn f (Ioi t))
    (hl : ∀ u, t < u → (if X u = i then B / w (L i u) ^ p else 0) ≤ f u) :
    B * reciprocalTail w p (L i t) ≤ ∫ u in Ioi t, f u := by
  have hg : ContinuousOn (fun v ↦ B * (w v ^ p)⁻¹) (Ici c) :=
    continuousOn_const.mul ((hcont.pow p).inv₀ fun v hv ↦ (pow_pos (hw v hv) p).ne')
  have hgi : IntegrableOn (fun v ↦ B * (w v ^ p)⁻¹) (Ici c) :=
    Integrable.const_mul (integrableOn_inv_weight_pow hw hm hcont hint hp) B
  have h := setIntegral_mono_on (integrableOn_occupation_Ioi hw hc hχ i hi ht hg hgi)
    hintf measurableSet_Ioi (fun u hu ↦ by simpa only [div_eq_mul_inv] using hl u hu)
  rw [integral_occupation_Ioi hw hc hχ i hi ht hg hgi, integral_const_mul] at h
  exact h

/-- On a finite graph we can take the same lower endpoint for all vertices. -/
theorem mul_reciprocalTail_le_integral_of_occupation [Fintype V]
    (hw : ∀ u, c ≤ u → 0 < w u) (hm : MonotoneOn w (Ici c))
    (hc : ∀ v, c ≤ ℓ v) (hpos : ∀ v, 0 < ℓ v) (hχ : ∀ e k, 0 ≤ χ e k)
    (hcont : ContinuousOn w (Ici c)) (hint : IntegrableOn (fun u ↦ (w u)⁻¹) (Ici c))
    (i : V) (hi : totalLocalTime hG w ℓ ρ χ i = ⊤) (hp : 0 < p) (ht : 0 ≤ t)
    (hB : 0 < B) (hintf : IntegrableOn f (Ioi t))
    (hl : ∀ u, t < u → (if X u = i then B / w (L i u) ^ p else 0) ≤ f u) :
    B * reciprocalTail w p (t + ∑ v, ℓ v) ≤ ∫ u in Ioi t, f u := by
  have hL := localTime_mem_Icc (hG := hG) (ρ := ρ) hw hc hχ i ht
  have hci := (hc i).trans hL.1
  have hsum : ℓ i ≤ ∑ v, ℓ v := single_le_sum (fun v _ ↦ (hpos v).le) (mem_univ i)
  have hle : L i t ≤ t + ∑ v, ℓ v :=
    hL.2.trans ((add_le_add_left hsum t).trans_eq (add_comm _ _))
  have htail := (strictAntiOn_reciprocalTail hw hm hcont hint hp).antitoneOn
    hci (hci.trans hle) hle
  exact (mul_le_mul_of_nonneg_left htail hB.le).trans
    (mul_reciprocalTail_localTime_le_integral_of_occupation hw hm hc hχ hcont hint
      i hi hp ht hintf hl)

end NonlinearVRJP
