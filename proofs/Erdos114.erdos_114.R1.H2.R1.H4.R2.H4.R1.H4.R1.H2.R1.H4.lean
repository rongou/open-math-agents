import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H4_R1_H2_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H4_R1_H2_R1.H4 states the same proposition as OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3,
-- solved in proofs/Erdos114.erdos_114.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H3.lean (LTS b8d53f3). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b8d53f31c5dbe2b5e8a3663e58b2261549ee310a/proofs/Erdos114.erdos_114.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H3.lean (via LTS Wiki)

/-!
Proof of `OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H4_R1_H2_R1.H3`
(Steps 2 and 3 of `lem:sampled-derivative`: Fourier cosine expansion of `P_k`,
circular rearrangement on `|z| ≤ 2 R`, and contour-shift bound on `2 R < |z| ≤ T`).
-/

open Polynomial MeasureTheory Real
open scoped ENNReal

namespace Erdos114H3

/- Module 1: `Pk` properties and Fourier cosine series -/

noncomputable def Pk (k : ℕ) (v : ℝ) : ℝ :=
  1 / (k : ℝ) * ∑ j : Fin k, |Real.sin ((v + ((j : ℕ) : ℝ) * π) / (k : ℝ))|

lemma Pk_periodic (k : ℕ) (hk : 1 ≤ k) : Function.Periodic (Pk k) π := by
  intro v
  unfold Pk
  congr 1
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let e : Fin k ≃ Fin k :=
    { toFun := fun j => ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
      invFun := fun j => ⟨(j.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩
      left_inv := fun j => by
        ext
        dsimp only
        by_cases hj : j.1 + 1 < k
        · rw [Nat.mod_eq_of_lt hj, show j.1 + 1 + k - 1 = j.1 + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
        · have hj1 : j.1 + 1 = k := by omega
          rw [hj1, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
      right_inv := fun j => by
        ext
        dsimp only
        by_cases hj : j.1 = 0
        · rw [hj, Nat.zero_add]
          have hmod : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod, show k - 1 + 1 = k by omega, Nat.mod_self]
        · have hsub : j.1 + k - 1 = (j.1 - 1) + k := by omega
          have hmod : (j.1 - 1) % k = j.1 - 1 := Nat.mod_eq_of_lt (by omega)
          rw [hsub, Nat.add_mod_right, hmod, show j.1 - 1 + 1 = j.1 by omega,
            Nat.mod_eq_of_lt j.2] }
  refine Fintype.sum_equiv e _ _ (fun j => ?_)
  dsimp [e]
  by_cases hj : j.1 + 1 < k
  · rw [Nat.mod_eq_of_lt hj]
    congr 2
    push_cast
    ring
  · have hj1 : j.1 + 1 = k := by omega
    rw [hj1, Nat.mod_self]
    have harg : (v + π + (j.1 : ℝ) * π) / (k : ℝ) = (v + ((0 : ℕ) : ℝ) * π) / (k : ℝ) + π := by
      have hjr : (j.1 : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hj1
      simp only [Nat.cast_zero, zero_mul, add_zero]
      field_simp [hk0]
      linear_combination π * hjr
    rw [harg, Real.sin_add_pi, abs_neg]

lemma Pk_continuous (k : ℕ) : Continuous (Pk k) := by
  unfold Pk
  fun_prop

lemma Pk_nonneg (k : ℕ) (v : ℝ) : 0 ≤ Pk k v := by
  unfold Pk
  positivity

lemma sin_pi_div_two_k_pos (k : ℕ) (hk : 1 ≤ k) : 0 < Real.sin (π / (2 * (k : ℝ))) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h2k : (2 : ℝ) ≤ 2 * (k : ℝ) := by linarith
    calc π / (2 * (k : ℝ)) ≤ π / 2 := div_le_div_of_nonneg_left pi_pos.le (by positivity) h2k
      _ < π := by linarith [pi_pos]

lemma Pk_eq_cos_div (k : ℕ) (hk : 1 ≤ k) {v : ℝ} (hv0 : 0 ≤ v) (hvπ : v ≤ π) :
    Pk k v = Real.cos ((v - π / 2) / (k : ℝ)) / ((k : ℝ) * Real.sin (π / (2 * (k : ℝ)))) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsin_pos : 0 < Real.sin (π / (2 * (k : ℝ))) := sin_pi_div_two_k_pos k hk
  have hden : (k : ℝ) * Real.sin (π / (2 * (k : ℝ))) ≠ 0 := by positivity
  rw [eq_div_iff hden]
  unfold Pk
  have habs : ∀ j : Fin k, |Real.sin ((v + ((j : ℕ) : ℝ) * π) / (k : ℝ))| =
      Real.sin ((v + ((j : ℕ) : ℝ) * π) / (k : ℝ)) := by
    intro j
    apply abs_of_nonneg
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · positivity
    · rw [div_le_iff₀ (by positivity : (0 : ℝ) < k)]
      have hj : ((j : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast j.2
      nlinarith [pi_pos]
  simp_rw [habs]
  have htel : 2 * Real.sin (π / (2 * (k : ℝ))) *
      ∑ j : Fin k, Real.sin ((v + ((j : ℕ) : ℝ) * π) / (k : ℝ)) =
      2 * Real.cos ((v - π / 2) / (k : ℝ)) := by
    rw [Finset.mul_sum]
    have hterm : ∀ j : ℕ, 2 * Real.sin (π / (2 * (k : ℝ))) *
        Real.sin ((v + (j : ℝ) * π) / (k : ℝ)) =
        Real.cos ((v + ((j : ℝ) - 1 / 2) * π) / (k : ℝ)) -
        Real.cos ((v + (((j + 1 : ℕ) : ℝ) - 1 / 2) * π) / (k : ℝ)) := by
      intro j
      have h1 : (v + ((j : ℝ) - 1 / 2) * π) / (k : ℝ) =
          (v + (j : ℝ) * π) / (k : ℝ) - π / (2 * (k : ℝ)) := by
        field_simp [hk0]; ring
      have h2 : (v + (((j + 1 : ℕ) : ℝ) - 1 / 2) * π) / (k : ℝ) =
          (v + (j : ℝ) * π) / (k : ℝ) + π / (2 * (k : ℝ)) := by
        push_cast; field_simp [hk0]; ring
      rw [h1, h2, Real.cos_sub, Real.cos_add]
      ring
    rw [Fin.sum_univ_eq_sum_range (fun j => 2 * Real.sin (π / (2 * (k : ℝ))) *
        Real.sin ((v + (j : ℝ) * π) / (k : ℝ)))]
    simp_rw [hterm]
    rw [Finset.sum_range_sub' (fun j => Real.cos ((v + ((j : ℝ) - 1 / 2) * π) / (k : ℝ))) k]
    have hlast : (v + ((k : ℝ) - 1 / 2) * π) / (k : ℝ) = (v - π / 2) / (k : ℝ) + π := by
      field_simp [hk0]; ring
    have hfirst : (v + (((0 : ℕ) : ℝ) - 1 / 2) * π) / (k : ℝ) = (v - π / 2) / (k : ℝ) := by
      simp only [Nat.cast_zero]; ring
    rw [hlast, hfirst, Real.cos_add_pi]
    ring
  calc 1 / (k : ℝ) * (∑ j : Fin k, Real.sin ((v + ((j : ℕ) : ℝ) * π) / (k : ℝ))) *
        ((k : ℝ) * Real.sin (π / (2 * (k : ℝ))))
      = (2 * Real.sin (π / (2 * (k : ℝ))) *
          ∑ j : Fin k, Real.sin ((v + ((j : ℕ) : ℝ) * π) / (k : ℝ))) / 2 := by
        have : (1 / (k : ℝ)) * (k : ℝ) = 1 := one_div_mul_cancel hk0
        linear_combination (∑ j : Fin k, Real.sin ((v + ((j : ℕ) : ℝ) * π) / (k : ℝ))) *
          Real.sin (π / (2 * (k : ℝ))) * this
    _ = (2 * Real.cos ((v - π / 2) / (k : ℝ))) / 2 := by rw [htel]
    _ = Real.cos ((v - π / 2) / (k : ℝ)) := by ring

lemma Pk_le_max (k : ℕ) (hk : 1 ≤ k) (v : ℝ) :
    Pk k v ≤ 1 / ((k : ℝ) * Real.sin (π / (2 * (k : ℝ)))) := by
  obtain ⟨n, hn0, hnπ⟩ : ∃ n : ℤ, 0 ≤ v - n * π ∧ v - n * π < π := by
    refine ⟨⌊v / π⌋, ?_, ?_⟩
    · have := Int.floor_le (v / π)
      have := (le_div_iff₀ pi_pos).mp this
      linarith
    · have := Int.lt_floor_add_one (v / π)
      have := (div_lt_iff₀ pi_pos).mp this
      linarith
  have hper : Pk k v = Pk k (v - n * π) := by
    have := (Pk_periodic k hk).int_mul (-n) v
    simpa [sub_eq_add_neg, neg_mul] using this.symm
  rw [hper, Pk_eq_cos_div k hk hn0 hnπ.le]
  have hden : 0 < (k : ℝ) * Real.sin (π / (2 * (k : ℝ))) := by
    have := sin_pi_div_two_k_pos k hk
    positivity
  exact div_le_div_of_nonneg_right (Real.cos_le_one _) hden.le

lemma Pk_zero (k : ℕ) (hk : 1 ≤ k) :
    Pk k 0 = 1 / ((k : ℝ) * Real.tan (π / (2 * (k : ℝ)))) := by
  rw [Pk_eq_cos_div k hk le_rfl pi_pos.le]
  have h1 : (0 - π / 2) / (k : ℝ) = -(π / (2 * (k : ℝ))) := by ring
  rw [h1, Real.cos_neg, Real.tan_eq_sin_div_cos]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsin : Real.sin (π / (2 * (k : ℝ))) ≠ 0 := (sin_pi_div_two_k_pos k hk).ne'
  field_simp [hk0, hsin]

lemma alpha_nonneg (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ 1 / ((k : ℝ) * Real.sin (π / (2 * (k : ℝ)))) - 2 / π := by
  have hkpos : (0 : ℝ) < k := by positivity
  have hsin_pos : 0 < Real.sin (π / (2 * (k : ℝ))) := sin_pi_div_two_k_pos k hk
  have hsin_le : Real.sin (π / (2 * (k : ℝ))) ≤ π / (2 * (k : ℝ)) :=
    Real.sin_le (by positivity)
  have hmul : (k : ℝ) * Real.sin (π / (2 * (k : ℝ))) ≤ π / 2 := by
    calc (k : ℝ) * Real.sin (π / (2 * (k : ℝ)))
        ≤ (k : ℝ) * (π / (2 * (k : ℝ))) := by gcongr
      _ = π / 2 := by field_simp [hkpos.ne']
  have hdiv : 2 / π ≤ 1 / ((k : ℝ) * Real.sin (π / (2 * (k : ℝ)))) := by
    rw [div_le_div_iff₀ pi_pos (by positivity)]
    linarith
  linarith

lemma integral_cos_mul_cos_Icc (k : ℕ) (hk : 1 ≤ k) (m : ℤ) :
    ∫ v in (0 : ℝ)..π, Real.cos ((v - π / 2) / (k : ℝ)) * Real.cos (2 * (m : ℝ) * v) =
      -(2 * (k : ℝ) * Real.sin (π / (2 * (k : ℝ)))) /
        (4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : 4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1 ≠ 0 := by
    by_cases hm : m = 0
    · simp [hm]
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ m ^ 2 := by rcases lt_or_gt_of_ne hm with h | h <;> nlinarith
        exact_mod_cast this
      have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : (1 : ℕ) ≤ k ^ 2 := by nlinarith
        exact_mod_cast this
      nlinarith
  have ha : 2 * (m : ℝ) + 1 / (k : ℝ) ≠ 0 := by
    intro h
    have h1 : 2 * (k : ℝ) * (m : ℝ) = -1 := by
      have := congr_arg (fun x => x * (k : ℝ)) h
      field_simp [hk0] at this
      linarith
    have h2 : (2 * ((k : ℤ) * m) : ℤ) = -1 := by
      have : ((2 * ((k : ℤ) * m) : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
      exact Int.cast_injective this
    omega
  have hb : 2 * (m : ℝ) - 1 / (k : ℝ) ≠ 0 := by
    intro h
    have h1 : 2 * (k : ℝ) * (m : ℝ) = 1 := by
      have := congr_arg (fun x => x * (k : ℝ)) h
      field_simp [hk0] at this
      linarith
    have h2 : (2 * ((k : ℤ) * m) : ℤ) = 1 := by
      have : ((2 * ((k : ℤ) * m) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
      exact Int.cast_injective this
    omega
  let F : ℝ → ℝ := fun v =>
    (1 / 2) * (Real.sin ((2 * (m : ℝ) + 1 / (k : ℝ)) * v - π / (2 * (k : ℝ))) /
        (2 * (m : ℝ) + 1 / (k : ℝ)) +
      Real.sin ((2 * (m : ℝ) - 1 / (k : ℝ)) * v + π / (2 * (k : ℝ))) /
        (2 * (m : ℝ) - 1 / (k : ℝ)))
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) π,
      HasDerivAt F (Real.cos ((v - π / 2) / (k : ℝ)) * Real.cos (2 * (m : ℝ) * v)) v := by
    intro v _
    have h1 : HasDerivAt (fun v => (2 * (m : ℝ) + 1 / (k : ℝ)) * v - π / (2 * (k : ℝ)))
        (2 * (m : ℝ) + 1 / (k : ℝ)) v := by
      simpa using ((hasDerivAt_id v).const_mul (2 * (m : ℝ) + 1 / (k : ℝ))).sub_const
        (π / (2 * (k : ℝ)))
    have h2 : HasDerivAt (fun v => (2 * (m : ℝ) - 1 / (k : ℝ)) * v + π / (2 * (k : ℝ)))
        (2 * (m : ℝ) - 1 / (k : ℝ)) v := by
      simpa using ((hasDerivAt_id v).const_mul (2 * (m : ℝ) - 1 / (k : ℝ))).add_const
        (π / (2 * (k : ℝ)))
    have hs1 := (Real.hasDerivAt_sin _).comp v h1
    have hs2 := (Real.hasDerivAt_sin _).comp v h2
    have hd1 : HasDerivAt
        (fun v => Real.sin ((2 * (m : ℝ) + 1 / (k : ℝ)) * v - π / (2 * (k : ℝ))) /
          (2 * (m : ℝ) + 1 / (k : ℝ)))
        (Real.cos ((2 * (m : ℝ) + 1 / (k : ℝ)) * v - π / (2 * (k : ℝ)))) v := by
      have h := hs1.div_const (2 * (m : ℝ) + 1 / (k : ℝ))
      rwa [mul_div_cancel_right₀ _ ha] at h
    have hd2 : HasDerivAt
        (fun v => Real.sin ((2 * (m : ℝ) - 1 / (k : ℝ)) * v + π / (2 * (k : ℝ))) /
          (2 * (m : ℝ) - 1 / (k : ℝ)))
        (Real.cos ((2 * (m : ℝ) - 1 / (k : ℝ)) * v + π / (2 * (k : ℝ)))) v := by
      have h := hs2.div_const (2 * (m : ℝ) - 1 / (k : ℝ))
      rwa [mul_div_cancel_right₀ _ hb] at h
    have hsum := (hd1.add hd2).const_mul (1 / 2)
    have hval : 1 / 2 * (Real.cos ((2 * (m : ℝ) + 1 / (k : ℝ)) * v - π / (2 * (k : ℝ))) +
        Real.cos ((2 * (m : ℝ) - 1 / (k : ℝ)) * v + π / (2 * (k : ℝ)))) =
        Real.cos ((v - π / 2) / (k : ℝ)) * Real.cos (2 * (m : ℝ) * v) := by
      have heq1 : (2 * (m : ℝ) + 1 / (k : ℝ)) * v - π / (2 * (k : ℝ)) =
          2 * (m : ℝ) * v + (v - π / 2) / (k : ℝ) := by field_simp [hk0]; ring
      have heq2 : (2 * (m : ℝ) - 1 / (k : ℝ)) * v + π / (2 * (k : ℝ)) =
          2 * (m : ℝ) * v - (v - π / 2) / (k : ℝ) := by field_simp [hk0]; ring
      rw [heq1, heq2, Real.cos_add, Real.cos_sub]
      ring
    rw [hval] at hsum
    exact hsum
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [F]
  have hs1 : Real.sin ((2 * (m : ℝ) + 1 / (k : ℝ)) * π - π / (2 * (k : ℝ))) =
      Real.sin (π / (2 * (k : ℝ))) := by
    have : (2 * (m : ℝ) + 1 / (k : ℝ)) * π - π / (2 * (k : ℝ)) =
        π / (2 * (k : ℝ)) + (m : ℝ) * (2 * π) := by field_simp [hk0]; ring
    rw [this, Real.sin_add_int_mul_two_pi]
  have hs2 : Real.sin ((2 * (m : ℝ) - 1 / (k : ℝ)) * π + π / (2 * (k : ℝ))) =
      -Real.sin (π / (2 * (k : ℝ))) := by
    have : (2 * (m : ℝ) - 1 / (k : ℝ)) * π + π / (2 * (k : ℝ)) =
        -(π / (2 * (k : ℝ))) + (m : ℝ) * (2 * π) := by field_simp [hk0]; ring
    rw [this, Real.sin_add_int_mul_two_pi, Real.sin_neg]
  rw [hs1, hs2]
  simp only [mul_zero, zero_sub, zero_add, Real.sin_neg]
  have ha1 : 2 * (k : ℝ) * (m : ℝ) + 1 ≠ 0 := by
    intro h; apply ha; field_simp [hk0]; linarith
  have hb1 : 2 * (k : ℝ) * (m : ℝ) - 1 ≠ 0 := by
    intro h; apply hb; field_simp [hk0]; linarith
  have h1 : 1 / (2 * (m : ℝ) + 1 / (k : ℝ)) - 1 / (2 * (m : ℝ) - 1 / (k : ℝ)) =
      -(2 * (k : ℝ)) / (4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1) := by
    have hfa : 2 * (m : ℝ) + 1 / (k : ℝ) = (2 * (k : ℝ) * (m : ℝ) + 1) / (k : ℝ) := by
      field_simp [hk0]
    have hfb : 2 * (m : ℝ) - 1 / (k : ℝ) = (2 * (k : ℝ) * (m : ℝ) - 1) / (k : ℝ) := by
      field_simp [hk0]
    have hfac : 4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1 =
        (2 * (k : ℝ) * (m : ℝ) + 1) * (2 * (k : ℝ) * (m : ℝ) - 1) := by ring
    rw [hfa, hfb, hfac]
    field_simp [hk0, ha1, hb1]
    ring
  calc 1 / 2 * (Real.sin (π / (2 * (k : ℝ))) / (2 * (m : ℝ) + 1 / (k : ℝ)) +
          -Real.sin (π / (2 * (k : ℝ))) / (2 * (m : ℝ) - 1 / (k : ℝ))) -
        1 / 2 * (-Real.sin (π / (2 * (k : ℝ))) / (2 * (m : ℝ) + 1 / (k : ℝ)) +
          Real.sin (π / (2 * (k : ℝ))) / (2 * (m : ℝ) - 1 / (k : ℝ)))
      = Real.sin (π / (2 * (k : ℝ))) *
          (1 / (2 * (m : ℝ) + 1 / (k : ℝ)) - 1 / (2 * (m : ℝ) - 1 / (k : ℝ))) := by ring
    _ = Real.sin (π / (2 * (k : ℝ))) * (-(2 * (k : ℝ)) / (4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1)) := by
        rw [h1]
    _ = -(2 * (k : ℝ) * Real.sin (π / (2 * (k : ℝ)))) / (4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1) := by
        ring

lemma integral_cos_mul_sin_Icc (k : ℕ) (m : ℤ) :
    ∫ v in (0 : ℝ)..π, Real.cos ((v - π / 2) / (k : ℝ)) * Real.sin (2 * (m : ℝ) * v) = 0 := by
  have hsym : ∫ v in (0 : ℝ)..π, Real.cos ((v - π / 2) / (k : ℝ)) * Real.sin (2 * (m : ℝ) * v) =
      ∫ v in (0 : ℝ)..π, Real.cos (((π - v) - π / 2) / (k : ℝ)) *
        Real.sin (2 * (m : ℝ) * (π - v)) := by
    have := intervalIntegral.integral_comp_sub_left
      (fun v => Real.cos ((v - π / 2) / (k : ℝ)) * Real.sin (2 * (m : ℝ) * v)) π (a := 0) (b := π)
    simpa using this.symm
  have hneg : ∀ v : ℝ, Real.cos (((π - v) - π / 2) / (k : ℝ)) * Real.sin (2 * (m : ℝ) * (π - v)) =
      -(Real.cos ((v - π / 2) / (k : ℝ)) * Real.sin (2 * (m : ℝ) * v)) := by
    intro v
    have h1 : ((π - v) - π / 2) / (k : ℝ) = -((v - π / 2) / (k : ℝ)) := by ring
    have h2 : 2 * (m : ℝ) * (π - v) = -(2 * (m : ℝ) * v) + (m : ℝ) * (2 * π) := by ring
    rw [h1, h2, Real.cos_neg, Real.sin_add_int_mul_two_pi, Real.sin_neg]
    ring
  simp_rw [hneg, intervalIntegral.integral_neg] at hsym
  linarith

lemma integral_Pk_zero_pi (k : ℕ) (hk : 1 ≤ k) :
    ∫ v in (0 : ℝ)..π, Pk k v = 2 := by
  have hEq : Set.EqOn (Pk k)
      (fun v => Real.cos ((v - π / 2) / (k : ℝ)) / ((k : ℝ) * Real.sin (π / (2 * (k : ℝ)))))
      (Set.uIcc 0 π) := by
    intro v hv
    rw [Set.uIcc_of_le pi_pos.le] at hv
    exact Pk_eq_cos_div k hk hv.1 hv.2
  rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_div]
  have h0 := integral_cos_mul_cos_Icc k hk 0
  simp only [Int.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one, zero_pow two_ne_zero,
    zero_sub, div_neg, div_one, neg_neg] at h0
  rw [h0]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsin : Real.sin (π / (2 * (k : ℝ))) ≠ 0 := (sin_pi_div_two_k_pos k hk).ne'
  field_simp [hk0, hsin]

lemma hasSum_int_even {f : ℤ → ℝ} {s : ℝ} (hs : HasSum f s) (heven : ∀ m : ℤ, f (-m) = f m) :
    HasSum (fun q : ℕ => 2 * f (q + 1 : ℕ)) (s - f 0) := by
  have hpos : Summable (fun q : ℕ => f (q + 1 : ℕ)) :=
    hs.summable.comp_injective (fun a b h => by omega)
  have hneg : Summable (fun q : ℕ => f (-(q + 1 : ℕ))) :=
    hs.summable.comp_injective (fun a b h => by omega)
  have htsum : s = f 0 + (∑' q : ℕ, f (q + 1 : ℕ)) + (∑' q : ℕ, f (-(q + 1 : ℕ))) := by
    have hpart : HasSum f (f 0 + (∑' q : ℕ, f (q + 1 : ℕ)) + (∑' q : ℕ, f (-(q + 1 : ℕ)))) := by
      have h1 : HasSum (fun n : ℕ => f (n : ℤ)) (f 0 + ∑' q : ℕ, f (q + 1 : ℕ)) := by
        rw [← hasSum_nat_add_iff' 1]
        simpa using hpos.hasSum
      have h2 : HasSum (fun n : ℕ => f (Int.negSucc n)) (∑' q : ℕ, f (-(q + 1 : ℕ))) := by
        simpa [Int.negSucc_eq] using hneg.hasSum
      have hsum_sum : HasSum (Sum.elim (fun n : ℕ => f (n : ℤ)) (fun n : ℕ => f (Int.negSucc n)))
          ((f 0 + ∑' q : ℕ, f (q + 1 : ℕ)) + ∑' q : ℕ, f (-(q + 1 : ℕ))) :=
        h1.sum h2
      let e : ℕ ⊕ ℕ ≃ ℤ :=
        { toFun := Sum.elim Int.ofNat Int.negSucc
          invFun := fun z => match z with
            | Int.ofNat n => Sum.inl n
            | Int.negSucc n => Sum.inr n
          left_inv := fun x => by cases x <;> rfl
          right_inv := fun z => by cases z <;> rfl }
      rw [← e.hasSum_iff]
      convert hsum_sum using 1
      ext x
      cases x <;> rfl
    exact hs.unique hpart
  have heq : (∑' q : ℕ, f (-(q + 1 : ℕ))) = ∑' q : ℕ, f (q + 1 : ℕ) := by
    congr 1; ext q; exact heven (q + 1 : ℕ)
  have h2 : HasSum (fun q : ℕ => 2 * f (q + 1 : ℕ)) (2 * ∑' q : ℕ, f (q + 1 : ℕ)) :=
    hpos.hasSum.mul_left 2
  convert h2 using 1
  linarith

lemma Pk_hasSum_fourier (k : ℕ) (hk : 1 ≤ k) (v : ℝ) :
    HasSum (fun q : ℕ => -(4 / π) *
      (Real.cos (2 * ((q + 1 : ℕ) : ℝ) * v) /
        (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)))
      (Pk k v - 2 / π) := by
  have : Fact (0 < π) := ⟨pi_pos⟩
  let g : C(AddCircle π, ℂ) :=
    ⟨((Pk_periodic k hk).comp (Complex.ofReal : ℝ → ℂ)).lift,
      continuous_quot_lift _ (Complex.continuous_ofReal.comp (Pk_continuous k))⟩
  have hg_apply : ∀ x : ℝ, g (x : AddCircle π) = (Pk k x : ℂ) := fun _ => rfl
  have hfc : ∀ m : ℤ, fourierCoeff g m =
      ((-2 / (π * (4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1)) : ℝ) : ℂ) := by
    intro m
    rw [fourierCoeff_eq_intervalIntegral g m 0, zero_add]
    have hEq : Set.EqOn (fun x : ℝ => (fourier (-m)) (x : AddCircle π) • g (x : AddCircle π))
        (fun x : ℝ => ((Pk k x * Real.cos (2 * (m : ℝ) * x) : ℝ) : ℂ) -
          ((Pk k x * Real.sin (2 * (m : ℝ) * x) : ℝ) : ℂ) * Complex.I)
        (Set.uIcc 0 π) := by
      intro x _
      dsimp only
      rw [hg_apply, fourier_coe_apply]
      have harg : 2 * (π : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * (x : ℂ) / (π : ℂ) =
          (-(2 * (m : ℝ) * x) : ℝ) * Complex.I := by
        have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
        push_cast
        field_simp [hpi]
      rw [harg, Complex.exp_mul_I]
      simp only [smul_eq_mul, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
        Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_mul]
      ring
    rw [intervalIntegral.integral_congr hEq]
    have hEq2 : Set.EqOn
        (fun x : ℝ => ((Pk k x * Real.cos (2 * (m : ℝ) * x) : ℝ) : ℂ) -
          ((Pk k x * Real.sin (2 * (m : ℝ) * x) : ℝ) : ℂ) * Complex.I)
        (fun x : ℝ => (((Real.cos ((x - π / 2) / (k : ℝ)) * Real.cos (2 * (m : ℝ) * x)) /
            ((k : ℝ) * Real.sin (π / (2 * (k : ℝ)))) : ℝ) : ℂ) -
          (((Real.cos ((x - π / 2) / (k : ℝ)) * Real.sin (2 * (m : ℝ) * x)) /
            ((k : ℝ) * Real.sin (π / (2 * (k : ℝ)))) : ℝ) : ℂ) * Complex.I)
        (Set.uIcc 0 π) := by
      intro x hx
      dsimp only
      rw [Set.uIcc_of_le pi_pos.le] at hx
      rw [Pk_eq_cos_div k hk hx.1 hx.2]
      simp only [div_mul_eq_mul_div]
    rw [intervalIntegral.integral_congr hEq2]
    rw [intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_div]
    rw [integral_cos_mul_cos_Icc k hk m, integral_cos_mul_sin_Icc k m]
    simp only [zero_div, Complex.ofReal_zero, zero_mul, sub_zero]
    rw [Complex.real_smul, ← Complex.ofReal_mul]
    congr 1
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsin : Real.sin (π / (2 * (k : ℝ))) ≠ 0 := (sin_pi_div_two_k_pos k hk).ne'
    have hpi : π ≠ 0 := pi_pos.ne'
    field_simp [hk0, hsin, hpi]
  have hsumm : Summable (fourierCoeff g) := by
    have hnorm : Summable (fun m : ℤ => ‖fourierCoeff g m‖) := by
      have h1 : Summable (fun m : ℤ => (2 / π) / ((m : ℝ) ^ 2)) := by
        have := Real.summable_one_div_int_pow.mpr (show 1 < (2 : ℕ) by norm_num)
        simpa [div_eq_mul_inv] using this.mul_left (2 / π)
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
        (h1.add (summable_of_ne_finset_zero (s := {0})
          (f := fun m : ℤ => if m = 0 then 2 / π else 0)
          (fun m hm => by simp at hm; simp [hm])))
      intro m
      rw [hfc m, Complex.norm_real, Real.norm_eq_abs]
      by_cases hm : m = 0
      · subst hm
        simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, zero_sub, mul_neg, mul_one, div_neg, neg_div, neg_neg, div_zero, ↓reduceIte,
          zero_add]
        rw [abs_of_pos (by positivity)]
      · simp only [hm, ↓reduceIte, add_zero]
        have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
          have : (1 : ℤ) ≤ m ^ 2 := by rcases lt_or_gt_of_ne hm with h | h <;> nlinarith
          exact_mod_cast this
        have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
          have : (1 : ℕ) ≤ k ^ 2 := by nlinarith
          exact_mod_cast this
        have hpos : 0 < 4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1 := by nlinarith
        have hle : (m : ℝ) ^ 2 ≤ 4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1 := by nlinarith
        rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2),
          abs_of_pos (mul_pos pi_pos hpos)]
        rw [div_div, div_le_div_iff₀ (mul_pos pi_pos hpos) (mul_pos pi_pos (by positivity))]
        have hmul_le : π * (m : ℝ) ^ 2 ≤ π * (4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1) := by
          nlinarith [pi_pos]
        linarith
    exact hnorm.of_norm
  have hsumC : HasSum (fun m : ℤ => fourierCoeff g m • fourier m (v : AddCircle π))
      (g (v : AddCircle π)) := by
    have := hasSum_fourier_series_of_summable hsumm
    exact (ContinuousMap.evalCLM ℂ (v : AddCircle π)).hasSum this
  have hsumR : HasSum (fun m : ℤ => (fourierCoeff g m • fourier m (v : AddCircle π)).re)
      (Pk k v) := by
    simpa [hg_apply] using Complex.reCLM.hasSum hsumC
  have htermR : ∀ m : ℤ, (fourierCoeff g m • fourier m (v : AddCircle π)).re =
      (-2 / (π * (4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1))) * Real.cos (2 * (m : ℝ) * v) := by
    intro m
    rw [hfc m, fourier_coe_apply]
    have harg : 2 * (π : ℂ) * Complex.I * (m : ℂ) * (v : ℂ) / (π : ℂ) =
        ((2 * (m : ℝ) * v : ℝ) : ℂ) * Complex.I := by
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
      push_cast; field_simp [hpi]
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [smul_eq_mul, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, sub_zero, mul_one]
  simp_rw [htermR] at hsumR
  have heven : ∀ m : ℤ,
      (-2 / (π * (4 * (k : ℝ) ^ 2 * ((-m : ℤ) : ℝ) ^ 2 - 1))) * Real.cos (2 * ((-m : ℤ) : ℝ) * v) =
      (-2 / (π * (4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1))) * Real.cos (2 * (m : ℝ) * v) := by
    intro m
    push_cast
    rw [neg_sq, show 2 * -(m : ℝ) * v = -(2 * (m : ℝ) * v) by ring, Real.cos_neg]
  have hnat := hasSum_int_even hsumR heven
  have h0 : (-2 / (π * (4 * (k : ℝ) ^ 2 * ((0 : ℤ) : ℝ) ^ 2 - 1))) *
      Real.cos (2 * ((0 : ℤ) : ℝ) * v) = 2 / π := by
    simp [neg_div, div_neg]
  rw [h0] at hnat
  refine hnat.congr_fun fun q => ?_
  have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : (1 : ℕ) ≤ k ^ 2 := by nlinarith
    exact_mod_cast this
  have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℕ) ≤ (q + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos q)
    exact_mod_cast this
  have hden : 4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hpi : π ≠ 0 := pi_pos.ne'
  simp only [Int.cast_natCast]
  field_simp [hden, hpi]
  ring

lemma beta_hasSum (k : ℕ) (hk : 1 ≤ k) :
    HasSum (fun q : ℕ => (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1))
      (2 / π - 1 / ((k : ℝ) * Real.tan (π / (2 * (k : ℝ))))) := by
  have h := (Pk_hasSum_fourier k hk 0).neg
  rw [Pk_zero k hk] at h
  have hsum : -(1 / ((k : ℝ) * Real.tan (π / (2 * (k : ℝ)))) - 2 / π) =
      2 / π - 1 / ((k : ℝ) * Real.tan (π / (2 * (k : ℝ)))) := by ring
  rw [hsum] at h
  refine h.congr_fun fun q => ?_
  simp only [mul_zero, Real.cos_zero, neg_mul, neg_neg, one_div]
  ring

lemma beta_nonneg (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ 2 / π - 1 / ((k : ℝ) * Real.tan (π / (2 * (k : ℝ)))) := by
  rw [← (beta_hasSum k hk).tsum_eq]
  apply tsum_nonneg
  intro q
  have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : (1 : ℕ) ≤ k ^ 2 := by nlinarith
    exact_mod_cast this
  have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℕ) ≤ (q + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos q)
    exact_mod_cast this
  have hden : 0 < 4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
  positivity

/- Module 2: Polar coordinates on ℂ and Circular Rearrangement -/

lemma polar_symm_eq_exp (p : ℝ × ℝ) :
    Complex.measurableEquivRealProd.symm (polarCoord.symm p) =
      (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := by
  apply Complex.ext
  · simp [polarCoord_symm_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  · simp [polarCoord_symm_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma integral_complex_polar (f : ℂ → ℝ) :
    ∫ z : ℂ, f z =
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π,
        p.1 * f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) := by
  have h1 : ∫ z : ℂ, f z = ∫ p : ℝ × ℝ, f (Complex.measurableEquivRealProd.symm p) := by
    have hmp := Complex.volume_preserving_equiv_real_prod.symm
    exact (hmp.integral_comp Complex.measurableEquivRealProd.symm.measurableEmbedding f).symm
  rw [h1, ← integral_comp_polarCoord_symm]
  simp_rw [polarCoord_target, smul_eq_mul, polar_symm_eq_exp]

lemma hasFiniteIntegral_complex_polar (f : ℂ → ℝ) :
    HasFiniteIntegral f volume ↔
      HasFiniteIntegral (fun p : ℝ × ℝ => p.1 * f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
        (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π)) := by
  have h1 : ∫⁻ z : ℂ, ‖f z‖ₑ =
      ∫⁻ p : ℝ × ℝ, ‖f (Complex.measurableEquivRealProd.symm p)‖ₑ := by
    have hmp := Complex.volume_preserving_equiv_real_prod.symm
    exact (hmp.lintegral_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding
      (fun z => ‖f z‖ₑ)).symm
  have h2 := lintegral_comp_polarCoord_symm (fun p : ℝ × ℝ => ‖f (Complex.measurableEquivRealProd.symm p)‖ₑ)
  rw [HasFiniteIntegral, HasFiniteIntegral, h1, ← h2, polarCoord_target]
  have heq : ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π,
        ENNReal.ofReal p.1 • ‖f (Complex.measurableEquivRealProd.symm (polarCoord.symm p))‖ₑ =
      ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π,
        ‖p.1 * f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))‖ₑ := by
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) (fun p hp => ?_)
    rw [polar_symm_eq_exp, enorm_mul, Real.enorm_eq_ofReal hp.1.le, smul_eq_mul]
  rw [heq]

lemma setIntegral_annulus_polar (f : ℂ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hfm : Measurable f)
    (hf : IntegrableOn f {z : ℂ | a < ‖z‖ ∧ ‖z‖ ≤ b} volume) :
    ∫ z in {z : ℂ | a < ‖z‖ ∧ ‖z‖ ≤ b}, f z =
      ∫ r in a..b, r * ∫ θ in (-π)..π, f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  let S : Set ℂ := {z : ℂ | a < ‖z‖ ∧ ‖z‖ ≤ b}
  have hSm : MeasurableSet S :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  rw [← integral_indicator hSm, integral_complex_polar]
  have hind : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π,
      p.1 * S.indicator f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) =
        (Set.Ioc a b ×ˢ Set.Ioo (-π) π).indicator
          (fun p : ℝ × ℝ => p.1 * f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))) p := by
    intro p hp
    have hr : 0 < p.1 := hp.1
    have hnorm : ‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)‖ = p.1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I,
        mul_one]
    by_cases hmem : p ∈ Set.Ioc a b ×ˢ Set.Ioo (-π) π
    · have hS : (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) ∈ S := by
        change a < ‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)‖ ∧
          ‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)‖ ≤ b
        rw [hnorm]; exact hmem.1
      rw [Set.indicator_of_mem hS, Set.indicator_of_mem hmem]
    · have hS : (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) ∉ S := by
        intro h
        apply hmem
        change a < ‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)‖ ∧
          ‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)‖ ≤ b at h
        rw [hnorm] at h
        exact ⟨h, hp.2⟩
      rw [Set.indicator_of_notMem hS, Set.indicator_of_notMem hmem, mul_zero]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hind]
  rw [setIntegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo)]
  have hinter : (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π) ∩ (Set.Ioc a b ×ˢ Set.Ioo (-π) π) =
      Set.Ioc a b ×ˢ Set.Ioo (-π) π := by
    ext ⟨r, θ⟩
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo, Set.mem_Ioc]
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨⟨lt_of_le_of_lt ha h.1.1, h.2⟩, h⟩
  rw [hinter]
  have hint_prod : IntegrableOn
      (fun p : ℝ × ℝ => p.1 * f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
      (Set.Ioc a b ×ˢ Set.Ioo (-π) π) volume := by
    have hfin1 : HasFiniteIntegral (S.indicator f) volume :=
      (hf.integrable_indicator hSm).2
    have hfin2 : HasFiniteIntegral
        (fun p : ℝ × ℝ => p.1 * S.indicator f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
        (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π)) :=
      (hasFiniteIntegral_complex_polar (S.indicator f)).mp hfin1
    have hfin3 : HasFiniteIntegral
        (fun p : ℝ × ℝ => p.1 * f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
        (volume.restrict (Set.Ioc a b ×ˢ Set.Ioo (-π) π)) := by
      have hmono : HasFiniteIntegral
          (fun p : ℝ × ℝ => p.1 * S.indicator f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
          (volume.restrict (Set.Ioc a b ×ˢ Set.Ioo (-π) π)) :=
        hfin2.mono_measure (Measure.restrict_mono (fun ⟨r, θ⟩ h => ⟨lt_of_le_of_lt ha h.1.1, h.2⟩) le_rfl)
      refine hmono.congr ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioo)] with p hp
      have hr : 0 < p.1 := lt_of_le_of_lt ha hp.1.1
      have hnorm : ‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)‖ = p.1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I,
          mul_one]
      have hS : (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) ∈ S := by
        change a < ‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)‖ ∧
          ‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)‖ ≤ b
        rw [hnorm]; exact hp.1
      rw [Set.indicator_of_mem hS]
    refine ⟨?_, hfin3⟩
    have hmeas : Measurable (fun p : ℝ × ℝ => p.1 * f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))) :=
      measurable_fst.mul (hfm.comp (by fun_prop))
    exact hmeas.aestronglyMeasurable
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint_prod]
  rw [← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r _ => ?_)
  dsimp only
  rw [MeasureTheory.integral_const_mul]
  congr 1
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]

lemma integrableOn_inv_norm_closedBall {S : ℝ} (_hS : 0 ≤ S) :
    IntegrableOn (fun z : ℂ => ‖z‖⁻¹) (Metric.closedBall (0 : ℂ) S) volume := by
  have hmeas : Measurable ((Metric.closedBall (0 : ℂ) S).indicator (fun z : ℂ => ‖z‖⁻¹)) :=
    (continuous_norm.measurable.inv).indicator measurableSet_closedBall
  rw [← integrable_indicator_iff measurableSet_closedBall]
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_complex_polar]
  have h1 : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) (Set.Ioc 0 S ×ˢ Set.Ioo (-π) π) volume := by
    refine integrableOn_const (hs := ?_)
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
  have hfin : HasFiniteIntegral
      ((Set.Ioc 0 S ×ˢ Set.Ioo (-π) π).indicator (fun _ : ℝ × ℝ => (1 : ℝ)))
      (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π)) :=
    (h1.integrable_indicator (measurableSet_Ioc.prod measurableSet_Ioo)).integrableOn.2
  refine hfin.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
  have hr : 0 < p.1 := hp.1
  have hnorm : ‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)‖ = p.1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  by_cases hle : p.1 ≤ S
  · have hm1 : p ∈ Set.Ioc 0 S ×ˢ Set.Ioo (-π) π := ⟨⟨hr, hle⟩, hp.2⟩
    have hm2 : (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) S := by
      rw [Metric.mem_closedBall, dist_zero_right, hnorm]; exact hle
    rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, hnorm, mul_inv_cancel₀ hr.ne']
  · have hm1 : p ∉ Set.Ioc 0 S ×ˢ Set.Ioo (-π) π := fun h => hle h.1.2
    have hm2 : (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) ∉ Metric.closedBall (0 : ℂ) S := by
      rw [Metric.mem_closedBall, dist_zero_right, hnorm]; exact hle
    rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2, mul_zero]

lemma integral_inv_norm_closedBall {S : ℝ} (hS : 0 ≤ S) :
    ∫ z in Metric.closedBall (0 : ℂ) S, ‖z‖⁻¹ = 2 * π * S := by
  have hae : (Metric.closedBall (0 : ℂ) S : Set ℂ) =ᵐ[volume] {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ ≤ S} := by
    have hdiff : (Metric.closedBall (0 : ℂ) S \ {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ ≤ S}) ⊆ {(0 : ℂ)} := by
      intro z hz
      rw [Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right] at hz
      have h0 : ‖z‖ = 0 := by
        by_contra hne
        have hpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hne)
        exact hz.2 ⟨hpos, hz.1⟩
      exact Set.mem_singleton_iff.mpr (norm_eq_zero.mp h0)
    have hsub : {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ ≤ S} ⊆ Metric.closedBall (0 : ℂ) S := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hz.2
    rw [MeasureTheory.ae_eq_set]
    exact ⟨measure_mono_null hdiff (measure_singleton (0 : ℂ)),
      by rw [Set.sdiff_eq_empty.mpr hsub]; simp⟩
  rw [setIntegral_congr_set hae]
  have hint : IntegrableOn (fun z : ℂ => ‖z‖⁻¹) {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ ≤ S} volume :=
    (integrableOn_inv_norm_closedBall hS).congr_set_ae hae.symm
  rw [setIntegral_annulus_polar (fun z : ℂ => ‖z‖⁻¹) le_rfl hS continuous_norm.measurable.inv hint]
  have hinner : ∀ r ∈ Set.uIoc (0 : ℝ) S,
      r * ∫ θ in (-π)..π, ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖⁻¹ = 2 * π := by
    intro r hr
    rw [Set.uIoc_of_le hS] at hr
    have hrpos : 0 < r := hr.1
    have hnorm : ∀ θ : ℝ, ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖⁻¹ = r⁻¹ := by
      intro θ
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    simp_rw [hnorm, intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hrpos.ne']
    ring
  rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => hinner r hr)]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

lemma integrableOn_inv_norm_sub_closedBall (ξ : ℂ) {S : ℝ} (hS : 0 ≤ S) :
    IntegrableOn (fun z : ℂ => ‖z - ξ‖⁻¹) (Metric.closedBall (0 : ℂ) S) volume := by
  have h1 : IntegrableOn (fun z : ℂ => ‖z‖⁻¹) (Metric.closedBall (0 : ℂ) (S + ‖ξ‖)) volume :=
    integrableOn_inv_norm_closedBall (by positivity)
  have h2 : IntegrableOn (fun z : ℂ => ‖z - ξ‖⁻¹) (Metric.closedBall ξ (S + ‖ξ‖)) volume := by
    have hpre : (fun z : ℂ => z - ξ) ⁻¹' Metric.closedBall (0 : ℂ) (S + ‖ξ‖) =
        Metric.closedBall ξ (S + ‖ξ‖) := by
      ext z; simp [Metric.mem_closedBall, dist_eq_norm]
    rw [← hpre]
    have hmp : MeasurePreserving (fun z : ℂ => z - ξ) volume volume :=
      measurePreserving_sub_right volume ξ
    exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.subRight ξ).measurableEmbedding).mpr h1
  refine h2.mono_set (fun z hz => ?_)
  simp only [Metric.mem_closedBall, dist_eq_norm, sub_zero] at hz ⊢
  calc ‖z - ξ‖ ≤ ‖z‖ + ‖ξ‖ := norm_sub_le z ξ
    _ ≤ S + ‖ξ‖ := by linarith

lemma integral_inv_norm_sub_le (ξ : ℂ) {S : ℝ} (hS : 0 ≤ S) :
    ∫ z in Metric.closedBall (0 : ℂ) S, ‖z - ξ‖⁻¹ ≤ 2 * π * S := by
  by_cases hS0 : S = 0
  · subst hS0
    simp only [Metric.closedBall_zero, mul_zero]
    rw [MeasureTheory.setIntegral_measure_zero _ (measure_singleton (0 : ℂ))]
  have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
  let B : Set ℂ := Metric.closedBall (0 : ℂ) S
  let Bξ : Set ℂ := Metric.closedBall ξ S
  have hBm : MeasurableSet B := measurableSet_closedBall
  have hBξm : MeasurableSet Bξ := measurableSet_closedBall
  have hintB : IntegrableOn (fun z : ℂ => ‖z - ξ‖⁻¹) B volume :=
    integrableOn_inv_norm_sub_closedBall ξ hS
  have hintBξ : IntegrableOn (fun z : ℂ => ‖z - ξ‖⁻¹) Bξ volume := by
    have hpre : (fun z : ℂ => z - ξ) ⁻¹' B = Bξ := by
      ext z; simp [B, Bξ, Metric.mem_closedBall, dist_eq_norm]
    rw [← hpre]
    exact ((measurePreserving_sub_right volume ξ).integrableOn_comp_preimage
      (MeasurableEquiv.subRight ξ).measurableEmbedding).mpr (integrableOn_inv_norm_closedBall hS)
  have hvol_eq : volume B = volume Bξ := by
    have hpre : (fun z : ℂ => z - ξ) ⁻¹' B = Bξ := by
      ext z; simp [B, Bξ, Metric.mem_closedBall, dist_eq_norm]
    rw [← hpre, (measurePreserving_sub_right volume ξ).measure_preimage hBm.nullMeasurableSet]
  have hvol_lt : volume B < ⊤ := by
    rw [Complex.volume_closedBall]; exact ENNReal.mul_lt_top (by simp) (by simp)
  have hdisj1 : Disjoint (B \ Bξ) (B ∩ Bξ) :=
    disjoint_sdiff_self_left.mono_right Set.inter_subset_right
  have hdisj2 : Disjoint (Bξ \ B) (Bξ ∩ B) :=
    disjoint_sdiff_self_left.mono_right Set.inter_subset_right
  have hvol_diff : volume (B \ Bξ) = volume (Bξ \ B) := by
    have h1 : volume (B ∩ Bξ) + volume (B \ Bξ) = volume B := by
      rw [add_comm, ← measure_union hdisj1 (hBm.inter hBξm), Set.sdiff_union_inter]
    have h2 : volume (B ∩ Bξ) + volume (Bξ \ B) = volume Bξ := by
      rw [add_comm, Set.inter_comm B Bξ, ← measure_union hdisj2 (hBξm.inter hBm), Set.sdiff_union_inter]
    have hfin : volume (B ∩ Bξ) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hvol_lt).ne
    exact (ENNReal.add_right_inj hfin).mp (h1.trans (hvol_eq.trans h2.symm))
  have hvol_diff_lt : volume (B \ Bξ) < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.sdiff_subset) hvol_lt
  have hle1 : ∫ z in B \ Bξ, ‖z - ξ‖⁻¹ ≤ S⁻¹ * (volume (B \ Bξ)).toReal := by
    have hbd : ∀ z ∈ B \ Bξ, ‖z - ξ‖⁻¹ ≤ S⁻¹ := by
      intro z hz
      have hznot : ¬‖z - ξ‖ ≤ S := by simpa [Bξ, Metric.mem_closedBall, dist_eq_norm] using hz.2
      exact inv_anti₀ hSpos (le_of_not_ge hznot)
    calc ∫ z in B \ Bξ, ‖z - ξ‖⁻¹
        ≤ ∫ _ in B \ Bξ, S⁻¹ :=
          setIntegral_mono_on (hintB.mono_set Set.sdiff_subset)
            (integrableOn_const hvol_diff_lt.ne) (hBm.diff hBξm) hbd
      _ = S⁻¹ * (volume (B \ Bξ)).toReal := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
  have hle2 : S⁻¹ * (volume (Bξ \ B)).toReal ≤ ∫ z in Bξ \ B, ‖z - ξ‖⁻¹ := by
    have hbd : ∀ᵐ z ∂(volume.restrict (Bξ \ B)), S⁻¹ ≤ ‖z - ξ‖⁻¹ := by
      have hae_ne : ∀ᵐ z ∂(volume.restrict (Bξ \ B)), z ≠ ξ := by
        rw [ae_iff]
        have : {z : ℂ | ¬z ≠ ξ} = {ξ} := by ext z; simp
        rw [this, Measure.restrict_apply (measurableSet_singleton ξ)]
        exact measure_mono_null Set.inter_subset_left (measure_singleton ξ)
      filter_upwards [ae_restrict_mem (hBξm.diff hBm), hae_ne] with z hz hne
      have hle : ‖z - ξ‖ ≤ S := by simpa [Bξ, Metric.mem_closedBall, dist_eq_norm] using hz.1
      have hpos : 0 < ‖z - ξ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      exact inv_anti₀ hpos hle
    calc S⁻¹ * (volume (Bξ \ B)).toReal
        = ∫ _ in Bξ \ B, S⁻¹ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
      _ ≤ ∫ z in Bξ \ B, ‖z - ξ‖⁻¹ :=
          integral_mono_ae (integrableOn_const (by rw [← hvol_diff]; exact hvol_diff_lt.ne))
            (hintBξ.mono_set Set.sdiff_subset) hbd
  have hsplitB : ∫ z in B, ‖z - ξ‖⁻¹ = (∫ z in B \ Bξ, ‖z - ξ‖⁻¹) + ∫ z in B ∩ Bξ, ‖z - ξ‖⁻¹ := by
    rw [← setIntegral_union hdisj1 (hBm.inter hBξm)
      (hintB.mono_set Set.sdiff_subset) (hintB.mono_set Set.inter_subset_left), Set.sdiff_union_inter]
  have hsplitBξ : ∫ z in Bξ, ‖z - ξ‖⁻¹ = (∫ z in Bξ \ B, ‖z - ξ‖⁻¹) + ∫ z in B ∩ Bξ, ‖z - ξ‖⁻¹ := by
    rw [Set.inter_comm B Bξ, ← setIntegral_union hdisj2 (hBξm.inter hBm)
      (hintBξ.mono_set Set.sdiff_subset) (hintBξ.mono_set Set.inter_subset_left),
      Set.sdiff_union_inter]
  have htrans : ∫ z in Bξ, ‖z - ξ‖⁻¹ = 2 * π * S := by
    have hpre : (fun z : ℂ => z - ξ) ⁻¹' B = Bξ := by
      ext z; simp [B, Bξ, Metric.mem_closedBall, dist_eq_norm]
    rw [← hpre, (measurePreserving_sub_right volume ξ).setIntegral_preimage_emb
      (MeasurableEquiv.subRight ξ).measurableEmbedding (fun z : ℂ => ‖z‖⁻¹) B]
    exact integral_inv_norm_closedBall hS
  rw [hsplitB, ← htrans, hsplitBξ]
  rw [hvol_diff] at hle1
  linarith

/- Module 3: Integrability of V and the R = 0 case -/

lemma integrableOn_V_norm {m : ℕ} (ξ : Fin m → ℂ) {S : ℝ} (hS : 0 ≤ S) :
    IntegrableOn (fun z : ℂ => ‖∑ j : Fin m, (z - ξ j)⁻¹‖) (Metric.closedBall (0 : ℂ) S) volume := by
  have hsum : IntegrableOn (fun z : ℂ => ∑ j : Fin m, ‖z - ξ j‖⁻¹)
      (Metric.closedBall (0 : ℂ) S) volume :=
    integrable_finsetSum _ (fun j _ => integrableOn_inv_norm_sub_closedBall (ξ j) hS)
  refine hsum.mono' ?_ ?_
  · have hm : Measurable (fun z : ℂ => ‖∑ j : Fin m, (z - ξ j)⁻¹‖) := by fun_prop
    exact hm.aestronglyMeasurable
  · refine ae_of_all _ fun z => ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖∑ j : Fin m, (z - ξ j)⁻¹‖ ≤ ∑ j : Fin m, ‖(z - ξ j)⁻¹‖ := norm_sum_le _ _
      _ = ∑ j : Fin m, ‖z - ξ j‖⁻¹ := by simp_rw [norm_inv]

lemma measurable_phase {m : ℕ} (k : ℕ) (ξ : Fin m → ℂ) :
    Measurable (fun z : ℂ =>
      (k : ℝ) * Complex.arg (∑ i : Fin m, (z - ξ i)⁻¹) - Complex.arg (∏ i : Fin m, (z - ξ i))) := by
  have h1 : Measurable (fun z : ℂ => ∑ i : Fin m, (z - ξ i)⁻¹) := by fun_prop
  have h2 : Measurable (fun z : ℂ => ∏ i : Fin m, (z - ξ i)) := by fun_prop
  exact (measurable_const.mul (Complex.measurable_arg.comp h1)).sub (Complex.measurable_arg.comp h2)

lemma integrableOn_V_mul_Pk {m : ℕ} (k : ℕ) (hk : 1 ≤ k) (ξ : Fin m → ℂ) {S : ℝ} (hS : 0 ≤ S) :
    IntegrableOn (fun z : ℂ => ‖∑ j : Fin m, (z - ξ j)⁻¹‖ *
        Pk k ((k : ℝ) * Complex.arg (∑ i : Fin m, (z - ξ i)⁻¹) -
          Complex.arg (∏ i : Fin m, (z - ξ i))))
      (Metric.closedBall (0 : ℂ) S) volume := by
  let M : ℝ := 1 / ((k : ℝ) * Real.sin (π / (2 * (k : ℝ))))
  have hM : 0 ≤ M := by have := sin_pi_div_two_k_pos k hk; positivity
  refine ((integrableOn_V_norm ξ hS).const_mul M).mono' ?_ ?_
  · have hm : Measurable (fun z : ℂ => ‖∑ j : Fin m, (z - ξ j)⁻¹‖ *
        Pk k ((k : ℝ) * Complex.arg (∑ i : Fin m, (z - ξ i)⁻¹) -
          Complex.arg (∏ i : Fin m, (z - ξ i)))) :=
      (by fun_prop : Measurable (fun z : ℂ => ‖∑ j : Fin m, (z - ξ j)⁻¹‖)).mul
        ((Pk_continuous k).measurable.comp (measurable_phase k ξ))
    exact hm.aestronglyMeasurable
  · refine ae_of_all _ fun z => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Pk_nonneg k _)), mul_comm M]
    exact mul_le_mul_of_nonneg_left (Pk_le_max k hk _) (norm_nonneg _)

lemma integral_Pk_mul_neg_int (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∫ θ in (-π)..π, Pk k (-(n : ℝ) * θ) = 4 := by
  have hn0 : -(n : ℝ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  have h1 := intervalIntegral.integral_comp_mul_left (f := Pk k) (a := -π) (b := π) hn0
  have hsub : ∫ θ in (-π)..π, Pk k (-(n : ℝ) * θ) =
      (n : ℝ)⁻¹ * ∫ u in (-(n : ℝ) * π)..((n : ℝ) * π), Pk k u := by
    have h2 : -(n : ℝ) * -π = (n : ℝ) * π := by ring
    rw [h2, intervalIntegral.integral_symm (-(n : ℝ) * π) ((n : ℝ) * π), smul_eq_mul] at h1
    have h3 : (-(n : ℝ))⁻¹ * -(∫ u in (-(n : ℝ) * π)..((n : ℝ) * π), Pk k u) =
        (n : ℝ)⁻¹ * ∫ u in (-(n : ℝ) * π)..((n : ℝ) * π), Pk k u := by ring
    linarith
  rw [hsub]
  have hper : ∀ N : ℕ, ∫ u in (-(n : ℝ) * π)..(-(n : ℝ) * π + (N : ℝ) * π), Pk k u =
      (N : ℝ) * 2 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((Pk_continuous k).intervalIntegrable (-(n : ℝ) * π) (-(n : ℝ) * π + (N : ℝ) * π))
        ((Pk_continuous k).intervalIntegrable (-(n : ℝ) * π + (N : ℝ) * π)
          (-(n : ℝ) * π + ((N + 1 : ℕ) : ℝ) * π))).symm
      rw [hsplit, ih]
      have hshift : -(n : ℝ) * π + ((N + 1 : ℕ) : ℝ) * π =
          (-(n : ℝ) * π + (N : ℝ) * π) + π := by push_cast; ring
      rw [hshift, (Pk_periodic k hk).intervalIntegral_add_eq (-(n : ℝ) * π + (N : ℝ) * π) 0,
        zero_add, integral_Pk_zero_pi k hk]
      push_cast; ring
  have h2n := hper (2 * n)
  have hend : -(n : ℝ) * π + ((2 * n : ℕ) : ℝ) * π = (n : ℝ) * π := by push_cast; ring
  rw [hend] at h2n
  rw [h2n]
  have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hnpos]
  ring

lemma H3_zero_case {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ n)
    {ξ : Fin (n - k) → ℂ} (hξ : ∀ i, ‖ξ i‖ ≤ 0) {T : ℝ} (hT : 0 ≤ T) :
    ∫ z in Metric.closedBall (0 : ℂ) T,
      ‖∑ j, (z - ξ j)⁻¹‖ *
        (Pk k ((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) -
          Complex.arg (∏ i, (z - ξ i))) - 2 / π) = 0 := by
  have hξ0 : ∀ i, ξ i = 0 := fun i => norm_eq_zero.mp (le_antisymm (hξ i) (norm_nonneg _))
  have hm_ge : 2 ≤ n - k := by omega
  have hae : (Metric.closedBall (0 : ℂ) T : Set ℂ) =ᵐ[volume] {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ ≤ T} := by
    have hdiff : (Metric.closedBall (0 : ℂ) T \ {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ ≤ T}) ⊆ {(0 : ℂ)} := by
      intro z hz
      rw [Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right] at hz
      have h0 : ‖z‖ = 0 := by
        by_contra hne
        exact hz.2 ⟨lt_of_le_of_ne (norm_nonneg z) (Ne.symm hne), hz.1⟩
      exact Set.mem_singleton_iff.mpr (norm_eq_zero.mp h0)
    have hsub : {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ ≤ T} ⊆ Metric.closedBall (0 : ℂ) T := fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hz.2
    rw [MeasureTheory.ae_eq_set]
    exact ⟨measure_mono_null hdiff (measure_singleton (0 : ℂ)),
      by rw [Set.sdiff_eq_empty.mpr hsub]; simp⟩
  let f : ℂ → ℝ := fun z =>
    ‖∑ j, (z - ξ j)⁻¹‖ *
      (Pk k ((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) - Complex.arg (∏ i, (z - ξ i))) - 2 / π)
  have hf_int : IntegrableOn f (Metric.closedBall (0 : ℂ) T) volume := by
    have h1 := integrableOn_V_mul_Pk k hk ξ hT
    have h2 := (integrableOn_V_norm ξ hT).mul_const (2 / π)
    refine (h1.sub h2).congr_fun (fun z _ => ?_) measurableSet_closedBall
    dsimp [f]; ring
  have hf_meas : Measurable f := by
    have h1 : Measurable (fun z : ℂ => ‖∑ j, (z - ξ j)⁻¹‖) := by fun_prop
    have h2 : Measurable (fun z : ℂ => Pk k ((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) -
        Complex.arg (∏ i, (z - ξ i))) - 2 / π) :=
      ((Pk_continuous k).measurable.comp (measurable_phase k ξ)).sub measurable_const
    exact h1.mul h2
  change ∫ z in Metric.closedBall (0 : ℂ) T, f z = 0
  rw [setIntegral_congr_set hae,
    setIntegral_annulus_polar f le_rfl hT hf_meas (hf_int.congr_set_ae hae.symm)]
  have hinner : ∀ r ∈ Set.uIoc (0 : ℝ) T,
      r * ∫ θ in (-π)..π, f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 := by
    intro r hr
    rw [Set.uIoc_of_le hT] at hr
    have hrpos : 0 < r := hr.1
    have hfeq : ∀ θ : ℝ, f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        (((n - k : ℕ) : ℝ) / r) * (Pk k (-(n : ℝ) * θ) - 2 / π) := by
      intro θ
      let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hz_ne : z ≠ 0 := by
        simp only [z, ne_eq, mul_eq_zero, Complex.ofReal_eq_zero, Complex.exp_ne_zero, or_false]
        exact hrpos.ne'
      have hV : ∑ j : Fin (n - k), (z - ξ j)⁻¹ = ((n - k : ℕ) : ℂ) * z⁻¹ := by
        simp_rw [hξ0, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hP : ∏ j : Fin (n - k), (z - ξ j) = z ^ (n - k) := by
        simp_rw [hξ0, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hnormV : ‖∑ j : Fin (n - k), (z - ξ j)⁻¹‖ = ((n - k : ℕ) : ℝ) / r := by
        rw [hV, norm_mul, Complex.norm_natCast, norm_inv, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hrpos.le, Complex.norm_exp_ofReal_mul_I, mul_one, div_eq_mul_inv]
      have harg_eq : Pk k ((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) -
          Complex.arg (∏ i, (z - ξ i))) = Pk k (-(n : ℝ) * θ) := by
        rw [hV, hP]
        have hexpV : Complex.exp ((Complex.arg (((n - k : ℕ) : ℂ) * z⁻¹) : ℂ) * Complex.I) =
            Complex.exp ((-(θ : ℂ)) * Complex.I) := by
          have h1 := Complex.norm_mul_exp_arg_mul_I (((n - k : ℕ) : ℂ) * z⁻¹)
          have h2 : (‖((n - k : ℕ) : ℂ) * z⁻¹‖ : ℂ) = ((n - k : ℕ) : ℂ) * (r : ℂ)⁻¹ := by
            rw [norm_mul, Complex.norm_natCast, norm_inv, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hrpos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
            push_cast; rfl
          have h3 : ((n - k : ℕ) : ℂ) * z⁻¹ =
              ((n - k : ℕ) : ℂ) * (r : ℂ)⁻¹ * Complex.exp ((-(θ : ℂ)) * Complex.I) := by
            simp only [z, mul_inv, ← Complex.exp_neg, neg_mul]
            ring
          rw [h2] at h1
          have hc : ((n - k : ℕ) : ℂ) * (r : ℂ)⁻¹ ≠ 0 :=
            mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
              (inv_ne_zero (Complex.ofReal_ne_zero.mpr hrpos.ne'))
          exact mul_left_cancel₀ hc (h1.trans h3)
        have hexpP : Complex.exp ((Complex.arg (z ^ (n - k)) : ℂ) * Complex.I) =
            Complex.exp ((((n - k : ℕ) : ℂ) * (θ : ℂ)) * Complex.I) := by
          have h1 := Complex.norm_mul_exp_arg_mul_I (z ^ (n - k))
          have h2 : (‖z ^ (n - k)‖ : ℂ) = (r : ℂ) ^ (n - k) := by
            rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]
            push_cast; rfl
          have h3 : z ^ (n - k) =
              (r : ℂ) ^ (n - k) * Complex.exp ((((n - k : ℕ) : ℂ) * (θ : ℂ)) * Complex.I) := by
            simp only [z, mul_pow, ← Complex.exp_nat_mul]
            congr 2; ring
          rw [h2] at h1
          have hc : (r : ℂ) ^ (n - k) ≠ 0 :=
            pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hrpos.ne')
          exact mul_left_cancel₀ hc (h1.trans h3)
        have hexp_comb : Complex.exp
            ((((k : ℝ) * Complex.arg (((n - k : ℕ) : ℂ) * z⁻¹) -
              Complex.arg (z ^ (n - k)) : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((-(n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
          have hL : Complex.exp
              ((((k : ℝ) * Complex.arg (((n - k : ℕ) : ℂ) * z⁻¹) -
                Complex.arg (z ^ (n - k)) : ℝ) : ℂ) * Complex.I) =
              (Complex.exp ((Complex.arg (((n - k : ℕ) : ℂ) * z⁻¹) : ℂ) * Complex.I)) ^ k *
                (Complex.exp ((Complex.arg (z ^ (n - k)) : ℂ) * Complex.I))⁻¹ := by
            rw [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
            congr 1; push_cast; ring
          rw [hL, hexpV, hexpP, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
          congr 1
          have hn_eq : (k : ℂ) + ((n - k : ℕ) : ℂ) = (n : ℂ) := by
            exact_mod_cast Nat.add_sub_of_le (by omega : k ≤ n)
          push_cast
          linear_combination -θ * Complex.I * hn_eq
        rw [Complex.exp_eq_exp_iff_exists_int] at hexp_comb
        obtain ⟨l, hl⟩ := hexp_comb
        have hlR : (k : ℝ) * Complex.arg (((n - k : ℕ) : ℂ) * z⁻¹) - Complex.arg (z ^ (n - k)) =
            -(n : ℝ) * θ + (2 * l : ℤ) * π := by
          have hI : Complex.I ≠ 0 := Complex.I_ne_zero
          have hl2 : (((k : ℝ) * Complex.arg (((n - k : ℕ) : ℂ) * z⁻¹) -
              Complex.arg (z ^ (n - k)) : ℝ) : ℂ) =
              ((-(n : ℝ) * θ + (2 * l : ℤ) * π : ℝ) : ℂ) := by
            apply mul_right_cancel₀ hI
            rw [hl]
            push_cast
            ring
          exact Complex.ofReal_injective hl2
        rw [hlR]
        exact (Pk_periodic k hk).int_mul (2 * l) (-(n : ℝ) * θ)
      dsimp only [f]
      rw [hnormV, harg_eq]
    simp_rw [hfeq, intervalIntegral.integral_const_mul]
    have hPk_int : IntervalIntegrable (fun θ : ℝ => Pk k (-(n : ℝ) * θ)) volume (-π) π :=
      ((Pk_continuous k).comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hPk_int intervalIntegrable_const]
    rw [integral_Pk_mul_neg_int k n hk (by omega), intervalIntegral.integral_const, smul_eq_mul]
    have h4 : (π - -π) * (2 / π) = 4 := by
      have hpi : π ≠ 0 := pi_pos.ne'
      field_simp [hpi]; ring
    rw [h4, sub_self, mul_zero, mul_zero]
  rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => hinner r hr)]
  simp

/- Module 4: Holomorphic disk bounds and Contour Shift -/

noncomputable def Bfun {m : ℕ} (ξ : Fin m → ℂ) (t : ℂ) : ℂ :=
  ∏ i : Fin m, (1 - ξ i * t)

noncomputable def Afun {m : ℕ} (ξ : Fin m → ℂ) (t : ℂ) : ℂ :=
  (m : ℂ)⁻¹ * ∑ i : Fin m, (1 - ξ i * t)⁻¹

noncomputable def Sfun {m : ℕ} (ξ : Fin m → ℂ) (t : ℂ) : ℂ :=
  Complex.exp (Complex.log (Afun ξ t) / 2)

def schwarz (f : ℂ → ℂ) (t : ℂ) : ℂ :=
  starRingEnd ℂ (f (starRingEnd ℂ t))

lemma hasDerivAt_schwarz {f : ℂ → ℂ} {d t : ℂ}
    (hf : HasDerivAt f d (starRingEnd ℂ t)) :
    HasDerivAt (schwarz f) (starRingEnd ℂ d) t := by
  rw [hasDerivAt_iff_tendsto] at hf ⊢
  have hcont : Filter.Tendsto (fun w : ℂ => starRingEnd ℂ w) (nhds t) (nhds (starRingEnd ℂ t)) :=
    Complex.continuous_conj.continuousAt.tendsto
  have hcomp := hf.comp hcont
  refine hcomp.congr fun w => ?_
  dsimp only [Function.comp_def, schwarz]
  rw [← map_sub, Complex.norm_conj]
  congr 1
  simp only [smul_eq_mul]
  have h1 : starRingEnd ℂ (f (starRingEnd ℂ w)) - starRingEnd ℂ (f (starRingEnd ℂ t)) -
      (w - t) * starRingEnd ℂ d =
      starRingEnd ℂ (f (starRingEnd ℂ w) - f (starRingEnd ℂ t) -
        (starRingEnd ℂ w - starRingEnd ℂ t) * d) := by
    simp [map_sub, map_mul]
  rw [h1, Complex.norm_conj, map_sub]

lemma inv_sub_disk_bound {v : ℂ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hv : ‖v‖ ≤ p) :
    ‖(1 - v)⁻¹ - ((1 - p ^ 2 : ℝ) : ℂ)⁻¹‖ ≤ p / (1 - p ^ 2) := by
  have h1p2 : 0 < 1 - p ^ 2 := by nlinarith
  have h1v_ne : 1 - v ≠ 0 := by
    intro h
    have hv1 : v = 1 := by linear_combination -h
    rw [hv1, norm_one] at hv
    linarith
  have h1p2_ne : ((1 - p ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1p2.ne'
  have hdiff : (1 - v)⁻¹ - ((1 - p ^ 2 : ℝ) : ℂ)⁻¹ =
      (v - ((p ^ 2 : ℝ) : ℂ)) / ((1 - v) * ((1 - p ^ 2 : ℝ) : ℂ)) := by
    field_simp [h1v_ne, h1p2_ne]
    push_cast
    ring
  rw [hdiff, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1p2.le]
  rw [div_le_div_iff₀ (mul_pos (norm_pos_iff.mpr h1v_ne) h1p2) h1p2]
  have hnum : ‖v - ((p ^ 2 : ℝ) : ℂ)‖ ≤ p * ‖1 - v‖ := by
    have hsq : ‖v - ((p ^ 2 : ℝ) : ℂ)‖ ^ 2 ≤ (p * ‖1 - v‖) ^ 2 := by
      have hL : ‖v - ((p ^ 2 : ℝ) : ℂ)‖ ^ 2 = ‖v‖ ^ 2 - 2 * p ^ 2 * v.re + p ^ 4 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hvn : ‖v‖ ^ 2 = v.re * v.re + v.im * v.im := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
        nlinarith [hvn]
      have hR : (p * ‖1 - v‖) ^ 2 = p ^ 2 * (1 - 2 * v.re + ‖v‖ ^ 2) := by
        rw [mul_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hvn : ‖v‖ ^ 2 = v.re * v.re + v.im * v.im := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
        nlinarith [hvn]
      rw [hL, hR]
      have hvp : ‖v‖ ^ 2 ≤ p ^ 2 := by nlinarith [norm_nonneg v]
      nlinarith
    exact le_of_sq_le_sq hsq (mul_nonneg hp0 (norm_nonneg _))
  nlinarith

lemma Afun_disk_bound {m : ℕ} (hm : 1 ≤ m) {ξ : Fin m → ℂ} (hξ : ∀ i, ‖ξ i‖ ≤ 1)
    {t : ℂ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (ht : ‖t‖ ≤ p) :
    ‖Afun ξ t - ((1 - p ^ 2 : ℝ) : ℂ)⁻¹‖ ≤ p / (1 - p ^ 2) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrew : Afun ξ t - ((1 - p ^ 2 : ℝ) : ℂ)⁻¹ =
      (m : ℂ)⁻¹ * ∑ i : Fin m, ((1 - ξ i * t)⁻¹ - ((1 - p ^ 2 : ℝ) : ℂ)⁻¹) := by
    unfold Afun
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_sub, inv_mul_cancel_left₀ hmC]
  rw [hrew, norm_mul, norm_inv, Complex.norm_natCast]
  calc (m : ℝ)⁻¹ * ‖∑ i : Fin m, ((1 - ξ i * t)⁻¹ - ((1 - p ^ 2 : ℝ) : ℂ)⁻¹)‖
      ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖(1 - ξ i * t)⁻¹ - ((1 - p ^ 2 : ℝ) : ℂ)⁻¹‖ := by
        gcongr; exact norm_sum_le _ _
    _ ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, (p / (1 - p ^ 2)) := by
        gcongr with i
        refine inv_sub_disk_bound hp0 hp1 ?_
        calc ‖ξ i * t‖ = ‖ξ i‖ * ‖t‖ := norm_mul _ _
          _ ≤ 1 * p := mul_le_mul (hξ i) ht (norm_nonneg t) zero_le_one
          _ = p := one_mul p
    _ = p / (1 - p ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hm0]

lemma Afun_bounds {m : ℕ} (hm : 1 ≤ m) {ξ : Fin m → ℂ} (hξ : ∀ i, ‖ξ i‖ ≤ 1)
    {t : ℂ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (ht : ‖t‖ ≤ p) :
    (1 + p)⁻¹ ≤ (Afun ξ t).re ∧ (1 + p)⁻¹ ≤ ‖Afun ξ t‖ ∧ ‖Afun ξ t‖ ≤ (1 - p)⁻¹ := by
  have hdisk := Afun_disk_bound hm hξ hp0 hp1 ht
  have h1p2 : 0 < 1 - p ^ 2 := by nlinarith
  have h1mp : 0 < 1 - p := by linarith
  have h1pp : 0 < 1 + p := by linarith
  have hre : (1 + p)⁻¹ ≤ (Afun ξ t).re := by
    have h1 : |(Afun ξ t).re - (1 - p ^ 2)⁻¹| ≤ p / (1 - p ^ 2) := by
      have hsub : (Afun ξ t - ((1 - p ^ 2 : ℝ) : ℂ)⁻¹).re = (Afun ξ t).re - (1 - p ^ 2)⁻¹ := by
        rw [← Complex.ofReal_inv, Complex.sub_re, Complex.ofReal_re]
      rw [← hsub]
      exact (Complex.abs_re_le_norm _).trans hdisk
    have h2 := (abs_le.mp h1).1
    have h3 : (1 - p ^ 2)⁻¹ - p / (1 - p ^ 2) = (1 + p)⁻¹ := by
      have hfac : 1 - p ^ 2 = (1 - p) * (1 + p) := by ring
      rw [hfac]; field_simp [h1mp.ne', h1pp.ne']
    linarith
  have hlow : (1 + p)⁻¹ ≤ ‖Afun ξ t‖ := hre.trans (Complex.re_le_norm _)
  have hup : ‖Afun ξ t‖ ≤ (1 - p)⁻¹ := by
    have htri : ‖Afun ξ t‖ ≤ ‖Afun ξ t - ((1 - p ^ 2 : ℝ) : ℂ)⁻¹‖ + ‖((1 - p ^ 2 : ℝ) : ℂ)⁻¹‖ := by
      have := norm_add_le (Afun ξ t - ((1 - p ^ 2 : ℝ) : ℂ)⁻¹) ((1 - p ^ 2 : ℝ) : ℂ)⁻¹
      rwa [sub_add_cancel] at this
    have hnormc : ‖((1 - p ^ 2 : ℝ) : ℂ)⁻¹‖ = (1 - p ^ 2)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg h1p2.le]
    have h3 : p / (1 - p ^ 2) + (1 - p ^ 2)⁻¹ = (1 - p)⁻¹ := by
      have hfac : 1 - p ^ 2 = (1 - p) * (1 + p) := by ring
      rw [hfac]; field_simp [h1mp.ne', h1pp.ne']; ring
    linarith
  exact ⟨hre, hlow, hup⟩

lemma Bfun_bounds {m : ℕ} {ξ : Fin m → ℂ} (hξ : ∀ i, ‖ξ i‖ ≤ 1)
    {t : ℂ} {p : ℝ} (hp1 : p < 1) (ht : ‖t‖ ≤ p) :
    (1 - p) ^ m ≤ ‖Bfun ξ t‖ ∧ ‖Bfun ξ t‖ ≤ (1 + p) ^ m := by
  unfold Bfun
  rw [norm_prod]
  constructor
  · calc (1 - p) ^ m = ∏ _i : Fin m, (1 - p) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ i : Fin m, ‖1 - ξ i * t‖ := by
          refine Finset.prod_le_prod (fun _ _ => by linarith) (fun i _ => ?_)
          have h1 : ‖ξ i * t‖ ≤ p := by
            calc ‖ξ i * t‖ = ‖ξ i‖ * ‖t‖ := norm_mul _ _
              _ ≤ 1 * p := mul_le_mul (hξ i) ht (norm_nonneg t) zero_le_one
              _ = p := one_mul p
          have h2 := norm_sub_norm_le (1 : ℂ) (ξ i * t)
          rw [norm_one] at h2
          linarith
  · calc ∏ i : Fin m, ‖1 - ξ i * t‖
        ≤ ∏ _i : Fin m, (1 + p) := by
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => ?_)
          have h1 : ‖ξ i * t‖ ≤ p := by
            calc ‖ξ i * t‖ = ‖ξ i‖ * ‖t‖ := norm_mul _ _
              _ ≤ 1 * p := mul_le_mul (hξ i) ht (norm_nonneg t) zero_le_one
              _ = p := one_mul p
          calc ‖1 - ξ i * t‖ ≤ ‖(1 : ℂ)‖ + ‖ξ i * t‖ := norm_sub_le _ _
            _ = 1 + ‖ξ i * t‖ := by rw [norm_one]
            _ ≤ 1 + p := by linarith
      _ = (1 + p) ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma Sfun_norm {m : ℕ} (hm : 1 ≤ m) {ξ : Fin m → ℂ} (hξ : ∀ i, ‖ξ i‖ ≤ 1)
    {t : ℂ} (ht : ‖t‖ < 1) :
    ‖Sfun ξ t‖ = Real.sqrt ‖Afun ξ t‖ := by
  have hre := (Afun_bounds hm hξ (norm_nonneg t) ht le_rfl).2.1
  have hpos : 0 < ‖Afun ξ t‖ := lt_of_lt_of_le (by positivity) hre
  unfold Sfun
  rw [Complex.norm_exp]
  have hre_log : (Complex.log (Afun ξ t) / 2).re = Real.log ‖Afun ξ t‖ / 2 := by
    simp [Complex.log_re]
  rw [hre_log, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]
  ring_nf

lemma Sfun_mul_conj {m : ℕ} (hm : 1 ≤ m) {ξ : Fin m → ℂ} (hξ : ∀ i, ‖ξ i‖ ≤ 1)
    {t : ℂ} (ht : ‖t‖ < 1) :
    Sfun ξ t * starRingEnd ℂ (Sfun ξ t) = (‖Afun ξ t‖ : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Sfun_norm hm hξ ht,
    Real.sq_sqrt (norm_nonneg _)]

lemma differentiableOn_Bfun {m : ℕ} (ξ : Fin m → ℂ) :
    DifferentiableOn ℂ (Bfun ξ) (Metric.ball 0 1) := by
  unfold Bfun
  fun_prop

lemma differentiableOn_Afun {m : ℕ} {ξ : Fin m → ℂ} (hξ : ∀ i, ‖ξ i‖ ≤ 1) :
    DifferentiableOn ℂ (Afun ξ) (Metric.ball 0 1) := by
  intro t ht
  rw [Metric.mem_ball, dist_zero_right] at ht
  unfold Afun
  refine (DifferentiableAt.const_mul ?_ _).differentiableWithinAt
  refine DifferentiableAt.fun_sum (fun i _ => ?_)
  have hne : 1 - ξ i * t ≠ 0 := by
    intro h
    have h1 : ‖ξ i * t‖ = 1 := by
      have : ξ i * t = 1 := by linear_combination -h
      rw [this, norm_one]
    have h2 : ‖ξ i * t‖ < 1 := by
      calc ‖ξ i * t‖ = ‖ξ i‖ * ‖t‖ := norm_mul _ _
        _ ≤ 1 * ‖t‖ := mul_le_mul_of_nonneg_right (hξ i) (norm_nonneg t)
        _ = ‖t‖ := one_mul _
        _ < 1 := ht
    linarith
  exact ((differentiableAt_const 1).sub ((differentiableAt_const (ξ i)).mul differentiableAt_id)).inv hne

lemma differentiableOn_Sfun {m : ℕ} (hm : 1 ≤ m) {ξ : Fin m → ℂ} (hξ : ∀ i, ‖ξ i‖ ≤ 1) :
    DifferentiableOn ℂ (Sfun ξ) (Metric.ball 0 1) := by
  intro t ht
  have ht' : ‖t‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using ht
  have hslit : Afun ξ t ∈ Complex.slitPlane := by
    left
    have hre := (Afun_bounds hm hξ (norm_nonneg t) ht' le_rfl).1
    exact lt_of_lt_of_le (by positivity) hre
  have hA : DifferentiableAt ℂ (Afun ξ) t :=
    (differentiableOn_Afun hξ).differentiableAt (Metric.isOpen_ball.mem_nhds ht)
  have hlog : DifferentiableAt ℂ (fun w => Complex.log (Afun ξ w)) t :=
    (Complex.hasDerivAt_log hslit).differentiableAt.comp t hA
  exact ((hlog.div_const 2).cexp).differentiableWithinAt

lemma differentiableOn_schwarz {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    DifferentiableOn ℂ (schwarz f) (Metric.ball 0 1) := by
  intro t ht
  have hct : starRingEnd ℂ t ∈ Metric.ball 0 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using ht
  have hd : DifferentiableAt ℂ f (starRingEnd ℂ t) :=
    hf.differentiableAt (Metric.isOpen_ball.mem_nhds hct)
  exact (hasDerivAt_schwarz hd.hasDerivAt).differentiableAt.differentiableWithinAt

lemma circle_mean_eq_of_differentiableOn_annulus {F : ℂ → ℂ} {a b : ℝ}
    (ha : 0 < a)
    (hF : DifferentiableOn ℂ F {ω : ℂ | a < ‖ω‖ ∧ ‖ω‖ < b})
    {R₁ R₂ : ℝ} (hR₁ : R₁ ∈ Set.Ioo a b) (hR₂ : R₂ ∈ Set.Ioo a b) :
    ∫ θ in (0 : ℝ)..(2 * π), F ((R₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      ∫ θ in (0 : ℝ)..(2 * π), F ((R₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  let U : Set ℂ := {ω : ℂ | a < ‖ω‖ ∧ ‖ω‖ < b}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hderivF_cont : ContinuousOn (deriv F) U :=
    (hF.deriv hU_open).continuousOn
  let g : ℝ → ℂ := fun R =>
    ∫ θ in Set.Ioc (0 : ℝ) (2 * π), F ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hg_deriv : ∀ R₀ ∈ Set.Ioo a b, HasDerivAt g 0 R₀ := by
    intro R₀ hR₀
    let δ : ℝ := min (R₀ - a) (b - R₀) / 2
    have hδ : 0 < δ := by
      have : 0 < min (R₀ - a) (b - R₀) := lt_min (by linarith [hR₀.1]) (by linarith [hR₀.2])
      dsimp [δ]; linarith
    let K : Set ℂ := {ω : ℂ | R₀ - δ ≤ ‖ω‖ ∧ ‖ω‖ ≤ R₀ + δ}
    have hKU : K ⊆ U := by
      intro ω hω
      have h1 : δ ≤ (R₀ - a) / 2 := by dsimp [δ]; linarith [min_le_left (R₀ - a) (b - R₀)]
      have h2 : δ ≤ (b - R₀) / 2 := by dsimp [δ]; linarith [min_le_right (R₀ - a) (b - R₀)]
      exact ⟨by linarith [hω.1, hR₀.1], by linarith [hω.2, hR₀.2]⟩
    have hK_compact : IsCompact K := by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) (R₀ + δ)) ?_ ?_
      · exact (isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)
      · intro ω hω; rw [Metric.mem_closedBall, dist_zero_right]; exact hω.2
    obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn (hderivF_cont.mono hKU)
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * π))
    have hmemK : ∀ x ∈ Metric.ball R₀ δ, ∀ θ : ℝ,
        (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ K := by
      intro x hx θ
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      have hxpos : 0 < x := by
        have h1 : δ ≤ (R₀ - a) / 2 := by dsimp [δ]; linarith [min_le_left (R₀ - a) (b - R₀)]
        linarith [hR₀.1]
      have hnorm : ‖(x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = x := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hxpos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ⟨by rw [hnorm]; linarith, by rw [hnorm]; linarith⟩
    have hhasDeriv : ∀ x ∈ Metric.ball R₀ δ, ∀ θ : ℝ,
        HasDerivAt (fun r : ℝ => F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (Complex.exp ((θ : ℂ) * Complex.I) *
            deriv F ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) x := by
      intro x hx θ
      have hUmem : (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ U := hKU (hmemK x hx θ)
      have hFd : HasDerivAt F (deriv F ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
        (hF.differentiableAt (hU_open.mem_nhds hUmem)).hasDerivAt
      have hlin : HasDerivAt (fun r : ℝ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          (Complex.exp ((θ : ℂ) * Complex.I)) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const (Complex.exp ((θ : ℂ) * Complex.I))
      have hcomp2 := (hFd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x hlin
      exact hcomp2.congr_deriv (by
        change (ContinuousLinearMap.toSpanSingleton ℂ
          (deriv F ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) (Complex.exp ((θ : ℂ) * Complex.I)) = _
        simp [ContinuousLinearMap.toSpanSingleton_apply])
    have hball_nhds : Metric.ball R₀ δ ∈ nhds R₀ := Metric.ball_mem_nhds R₀ hδ
    have hF_meas : ∀ᶠ (x : ℝ) in nhds R₀,
        AEStronglyMeasurable (fun θ : ℝ => F ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) μ := by
      filter_upwards [hball_nhds] with x hx
      have hcont : Continuous (fun θ : ℝ => F ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
        hF.continuousOn.comp_continuous (by fun_prop) (fun θ => hKU (hmemK x hx θ))
      exact hcont.aestronglyMeasurable
    have hF_int : Integrable (fun θ : ℝ => F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) μ := by
      have hcont : Continuous (fun θ : ℝ => F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
        hF.continuousOn.comp_continuous (by fun_prop)
          (fun θ => hKU (hmemK R₀ (Metric.mem_ball_self hδ) θ))
      exact hcont.integrableOn_Ioc
    have hF'_meas : AEStronglyMeasurable
        (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I) *
          deriv F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) μ := by
      have hcont : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I) *
          deriv F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
        (by fun_prop : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I))).mul
          (hderivF_cont.comp_continuous (by fun_prop)
            (fun θ => hKU (hmemK R₀ (Metric.mem_ball_self hδ) θ)))
      exact hcont.aestronglyMeasurable
    have h_bound : ∀ᵐ (θ : ℝ) ∂μ, ∀ x ∈ Metric.ball R₀ δ,
        ‖Complex.exp ((θ : ℂ) * Complex.I) *
          deriv F ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M := by
      refine ae_of_all _ fun θ x hx => ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hM _ (hmemK x hx θ)
    have hbound_int : Integrable (fun _ : ℝ => M) μ :=
      continuous_const.integrableOn_Ioc
    have hdiff_ae : ∀ᵐ (θ : ℝ) ∂μ, ∀ x ∈ Metric.ball R₀ δ,
        HasDerivAt (fun r : ℝ => F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (Complex.exp ((θ : ℂ) * Complex.I) *
            deriv F ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) x :=
      ae_of_all _ fun θ x hx => hhasDeriv x hx θ
    have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball_nhds hF_meas hF_int
      hF'_meas h_bound hbound_int hdiff_ae).2
    have hzero : ∫ θ in Set.Ioc (0 : ℝ) (2 * π),
        Complex.exp ((θ : ℂ) * Complex.I) *
          deriv F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 := by
      rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
      have hR0_pos : 0 < R₀ := lt_trans ha hR₀.1
      have hR0_ne : (R₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR0_pos.ne'
      let G : ℝ → ℂ := fun θ =>
        (Complex.I * (R₀ : ℂ))⁻¹ * F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      have hGd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * π),
          HasDerivAt G (Complex.exp ((θ : ℂ) * Complex.I) *
            deriv F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) θ := by
        intro θ _
        have hUmem : (R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ U :=
          hKU (hmemK R₀ (Metric.mem_ball_self hδ) θ)
        have hFd : HasDerivAt F (deriv F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
            ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
          (hF.differentiableAt (hU_open.mem_nhds hUmem)).hasDerivAt
        have hexp : HasDerivAt (fun t : ℝ => (R₀ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
            ((R₀ : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)) θ := by
          have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I θ := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
          have h2 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
              (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ := by
            have hc := ((Complex.hasDerivAt_exp ((θ : ℂ) * Complex.I)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ h1
            exact hc.congr_deriv (by
              change (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp ((θ : ℂ) * Complex.I))) Complex.I = _
              simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm])
          exact h2.const_mul (R₀ : ℂ)
        have hcomp := ((hFd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ hexp).const_mul (Complex.I * (R₀ : ℂ))⁻¹
        exact hcomp.congr_deriv (by
          change (Complex.I * (R₀ : ℂ))⁻¹ *
            ((ContinuousLinearMap.toSpanSingleton ℂ
              (deriv F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))
              ((R₀ : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I))) = _
          simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
          have hI : Complex.I ≠ 0 := Complex.I_ne_zero
          field_simp [hI, hR0_ne])
      have hcont_int : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I) *
          deriv F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
        (by fun_prop : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I))).mul
          (hderivF_cont.comp_continuous (by fun_prop)
            (fun θ => hKU (hmemK R₀ (Metric.mem_ball_self hδ) θ)))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGd
        (hcont_int.intervalIntegrable _ _)]
      simp only [G, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero]
      have hexp2pi : Complex.exp (2 * (π : ℂ) * Complex.I) = 1 := Complex.exp_two_pi_mul_I
      rw [show (2 : ℂ) * (π : ℂ) * Complex.I = 2 * (π : ℂ) * Complex.I from rfl, hexp2pi, sub_self]
    rw [hzero] at hmain
    exact hmain
  have hconst : g R₁ = g R₂ := by
    have hftc : ∫ _x in R₁..R₂, (0 : ℂ) = g R₂ - g R₁ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => ?_) intervalIntegrable_const
      have hx_in : x ∈ Set.Ioo a b := by
        rw [Set.uIcc] at hx
        exact ⟨lt_of_lt_of_le (lt_min hR₁.1 hR₂.1) hx.1, lt_of_le_of_lt hx.2 (max_lt hR₁.2 hR₂.2)⟩
      exact hg_deriv x hx_in
    simp only [intervalIntegral.integral_zero] at hftc
    exact (sub_eq_zero.mp hftc.symm).symm
  simpa only [g, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)] using hconst

lemma exp_two_arg_eq_div_conj {w : ℂ} (hw : w ≠ 0) :
    Complex.exp (2 * (Complex.arg w : ℂ) * Complex.I) = w / starRingEnd ℂ w := by
  have h1 := Complex.norm_mul_exp_arg_mul_I w
  have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
  have hexp : Complex.exp ((Complex.arg w : ℂ) * Complex.I) = w / (‖w‖ : ℂ) := by
    rw [eq_div_iff hn, mul_comm]; exact h1
  have hsq : Complex.exp (2 * (Complex.arg w : ℂ) * Complex.I) =
      (Complex.exp ((Complex.arg w : ℂ) * Complex.I)) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hsq, hexp, div_pow]
  have hmul : w * starRingEnd ℂ w = (‖w‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [← hmul, sq, mul_div_mul_left _ _ hw]

lemma Cq_bound {n k q : ℕ} (_hk : 1 ≤ k) (hkn : k + 2 ≤ n) (_hq : 1 ≤ q)
    {ξ : Fin (n - k) → ℂ} (hξ : ∀ i, ‖ξ i‖ ≤ 1) {r : ℝ} (hr : 2 ≤ r) :
    ‖∫ θ in (-π)..π,
      (‖∑ j, ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ j)⁻¹‖ : ℂ) *
        Complex.exp (2 * (q : ℂ) *
          (((k : ℝ) * Complex.arg (∑ i, ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ i)⁻¹) -
            Complex.arg (∏ i, ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ i)) : ℝ) : ℂ) *
          Complex.I)‖ ≤
      2 * π * (4 * ((n - k : ℕ) : ℝ) / r * ((95 / 117 : ℝ) * (2 / r) ^ 2) ^ (n * q)) := by
  let m := n - k
  have hm1 : 1 ≤ m := by omega
  have hnm : k + m = n := by omega
  have hrpos : 0 < r := by linarith
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let Hplus : ℂ → ℂ := fun t => (Afun ξ t) ^ (k * q) * Sfun ξ t * (Bfun ξ t)⁻¹ ^ q
  let HminusS : ℂ → ℂ := fun t =>
    (schwarz (Afun ξ) t)⁻¹ ^ (k * q) * schwarz (Sfun ξ) t * (schwarz (Bfun ξ) t) ^ q
  let F : ℂ → ℂ := fun ω =>
    ω⁻¹ ^ (2 * n * q) * Hplus (1 / ((r : ℂ) * ω)) * HminusS (ω / (r : ℂ))
  have hF_diff : DifferentiableOn ℂ F {ω : ℂ | r⁻¹ < ‖ω‖ ∧ ‖ω‖ < r} := by
    intro ω hω
    have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_trans (inv_pos.mpr hrpos) hω.1))
    have ht1 : 1 / ((r : ℂ) * ω) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, one_div, norm_inv, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hrpos.le]
      rw [inv_lt_one_iff₀]; right
      have := (inv_lt_iff_one_lt_mul₀ hrpos).mp hω.1
      linarith
    have ht2 : ω / (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hrpos.le, div_lt_one hrpos]
      exact hω.2
    have hB_ne : Bfun ξ (1 / ((r : ℂ) * ω)) ≠ 0 := by
      have ht1' : ‖1 / ((r : ℂ) * ω)‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using ht1
      have hbl := (Bfun_bounds hξ ht1' le_rfl).1
      have hpos : 0 < (1 - ‖1 / ((r : ℂ) * ω)‖) ^ m := pow_pos (by linarith) m
      exact norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hpos hbl))
    have hAs_ne : schwarz (Afun ξ) (ω / (r : ℂ)) ≠ 0 := by
      have ht2' : ‖starRingEnd ℂ (ω / (r : ℂ))‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using ht2
      have hal := (Afun_bounds hm1 hξ (norm_nonneg _) ht2' le_rfl).2.1
      have hpos : 0 < (1 + ‖starRingEnd ℂ (ω / (r : ℂ))‖)⁻¹ := by positivity
      have hne : Afun ξ (starRingEnd ℂ (ω / (r : ℂ))) ≠ 0 :=
        norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hpos hal))
      dsimp only [schwarz]
      exact (map_ne_zero (starRingEnd ℂ)).mpr hne
    have hHplus_at : DifferentiableAt ℂ Hplus (1 / ((r : ℂ) * ω)) := by
      have hA := (differentiableOn_Afun hξ).differentiableAt (Metric.isOpen_ball.mem_nhds ht1)
      have hS := (differentiableOn_Sfun hm1 hξ).differentiableAt (Metric.isOpen_ball.mem_nhds ht1)
      have hB := (differentiableOn_Bfun ξ).differentiableAt (Metric.isOpen_ball.mem_nhds ht1)
      exact ((hA.pow _).mul hS).mul ((hB.inv hB_ne).pow _)
    have hHminus_at : DifferentiableAt ℂ HminusS (ω / (r : ℂ)) := by
      have hA := (differentiableOn_schwarz (differentiableOn_Afun hξ)).differentiableAt
        (Metric.isOpen_ball.mem_nhds ht2)
      have hS := (differentiableOn_schwarz (differentiableOn_Sfun hm1 hξ)).differentiableAt
        (Metric.isOpen_ball.mem_nhds ht2)
      have hB := (differentiableOn_schwarz (differentiableOn_Bfun ξ)).differentiableAt
        (Metric.isOpen_ball.mem_nhds ht2)
      exact (((hA.inv hAs_ne).pow _).mul hS).mul (hB.pow _)
    have h1 : DifferentiableAt ℂ (fun w : ℂ => w⁻¹ ^ (2 * n * q)) ω :=
      (differentiableAt_id.inv hω_ne).pow _
    have h2 : DifferentiableAt ℂ (fun w : ℂ => 1 / ((r : ℂ) * w)) ω := by
      have : (r : ℂ) * ω ≠ 0 := mul_ne_zero hrC hω_ne
      exact (differentiableAt_const 1).div ((differentiableAt_const (r : ℂ)).mul differentiableAt_id) this
    have h3 : DifferentiableAt ℂ (fun w : ℂ => w / (r : ℂ)) ω :=
      differentiableAt_id.div_const (r : ℂ)
    exact ((h1.mul (hHplus_at.comp ω h2)).mul (hHminus_at.comp ω h3)).differentiableWithinAt
  have hEq_circle : ∀ θ : ℝ,
      (‖∑ j, ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ j)⁻¹‖ : ℂ) *
        Complex.exp (2 * (q : ℂ) *
          (((k : ℝ) * Complex.arg (∑ i, ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ i)⁻¹) -
            Complex.arg (∏ i, ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ i)) : ℝ) : ℂ) *
          Complex.I) =
      ((m : ℂ) / (r : ℂ)) * F ((1 : ℝ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    intro θ
    set ω : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hω_norm : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hω_ne : ω ≠ 0 := Complex.exp_ne_zero _
    have hω_conj : starRingEnd ℂ ω = ω⁻¹ := by
      have hmul : ω * starRingEnd ℂ ω = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm]; norm_num
      exact eq_inv_of_mul_eq_one_right hmul
    set z : ℂ := (r : ℂ) * ω
    have hz_ne : z ≠ 0 := mul_ne_zero hrC hω_ne
    have ht_norm : ‖1 / z‖ < 1 := by
      rw [one_div, norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le,
        hω_norm, mul_one, inv_lt_one_iff₀]
      right; linarith
    have ht_conj : starRingEnd ℂ (1 / z) = ω / (r : ℂ) := by
      simp only [z, one_div, map_inv₀, map_mul, Complex.conj_ofReal, hω_conj]
      field_simp [hrC, hω_ne]
    have hV_eq : ∑ j : Fin m, (z - ξ j)⁻¹ = ((m : ℂ) / z) * Afun ξ (1 / z) := by
      unfold Afun
      have hterm : ∀ j : Fin m, (z - ξ j)⁻¹ = z⁻¹ * (1 - ξ j * (1 / z))⁻¹ := by
        intro j
        have : z - ξ j = z * (1 - ξ j * (1 / z)) := by field_simp [hz_ne]
        rw [this, mul_inv]
      simp_rw [hterm, ← Finset.mul_sum]
      dsimp only [m] at hmC ⊢
      field_simp [hmC, hz_ne]
    have hP_eq : ∏ j : Fin m, (z - ξ j) = z ^ m * Bfun ξ (1 / z) := by
      unfold Bfun
      have hterm : ∀ j : Fin m, z - ξ j = z * (1 - ξ j * (1 / z)) := by
        intro j; field_simp [hz_ne]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rfl
    have hA_ne : Afun ξ (1 / z) ≠ 0 := by
      have hal := (Afun_bounds hm1 hξ (norm_nonneg _) ht_norm le_rfl).2.1
      exact norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (by positivity) hal))
    have hB_ne : Bfun ξ (1 / z) ≠ 0 := by
      have hbl := (Bfun_bounds hξ ht_norm le_rfl).1
      exact norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (pow_pos (by linarith) m) hbl))
    have hV_ne : ∑ j : Fin m, (z - ξ j)⁻¹ ≠ 0 := by
      rw [hV_eq]; exact mul_ne_zero (div_ne_zero hmC hz_ne) hA_ne
    have hP_ne : ∏ j : Fin m, (z - ξ j) ≠ 0 := by
      rw [hP_eq]; exact mul_ne_zero (pow_ne_zero m hz_ne) hB_ne
    have hexp_split : Complex.exp (2 * (q : ℂ) *
        (((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) - Complex.arg (∏ i, (z - ξ i)) : ℝ) : ℂ) *
        Complex.I) =
        ((∑ i, (z - ξ i)⁻¹) / starRingEnd ℂ (∑ i, (z - ξ i)⁻¹)) ^ (k * q) *
          ((∏ i, (z - ξ i)) / starRingEnd ℂ (∏ i, (z - ξ i)))⁻¹ ^ q := by
      have h1 : Complex.exp (2 * (q : ℂ) *
          (((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) - Complex.arg (∏ i, (z - ξ i)) : ℝ) : ℂ) *
          Complex.I) =
          (Complex.exp (2 * (Complex.arg (∑ i, (z - ξ i)⁻¹) : ℂ) * Complex.I)) ^ (k * q) *
            ((Complex.exp (2 * (Complex.arg (∏ i, (z - ξ i)) : ℂ) * Complex.I))⁻¹) ^ q := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [h1, exp_two_arg_eq_div_conj hV_ne, exp_two_arg_eq_div_conj hP_ne]
    rw [hexp_split]
    have hnormV : (‖∑ j : Fin m, (z - ξ j)⁻¹‖ : ℂ) =
        ((m : ℂ) / (r : ℂ)) * (Sfun ξ (1 / z) * schwarz (Sfun ξ) (ω / (r : ℂ))) := by
      rw [hV_eq, norm_mul, norm_div, Complex.norm_natCast, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hrpos.le, hω_norm, mul_one]
      push_cast
      rw [← Sfun_mul_conj hm1 hξ ht_norm]
      have hSconj : starRingEnd ℂ (Sfun ξ (1 / z)) = schwarz (Sfun ξ) (ω / (r : ℂ)) := by
        dsimp only [schwarz]
        rw [← ht_conj, RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [hSconj]
    have hVdiv : (∑ j : Fin m, (z - ξ j)⁻¹) / starRingEnd ℂ (∑ j : Fin m, (z - ξ j)⁻¹) =
        ω⁻¹ ^ 2 * (Afun ξ (1 / z) * (schwarz (Afun ξ) (ω / (r : ℂ)))⁻¹) := by
      rw [hV_eq]
      have hAconj : starRingEnd ℂ (Afun ξ (1 / z)) = schwarz (Afun ξ) (ω / (r : ℂ)) := by
        dsimp only [schwarz]; rw [← ht_conj, RingHomCompTriple.comp_apply, RingHom.id_apply]
      simp only [z, map_mul, map_div₀, map_natCast, Complex.conj_ofReal, hω_conj, hAconj]
      field_simp [hmC, hrC, hω_ne]
    have hPdiv : ((∏ j : Fin m, (z - ξ j)) / starRingEnd ℂ (∏ j : Fin m, (z - ξ j)))⁻¹ =
        (ω⁻¹ ^ (2 * m)) * ((Bfun ξ (1 / z))⁻¹ * schwarz (Bfun ξ) (ω / (r : ℂ))) := by
      rw [hP_eq]
      have hBconj : starRingEnd ℂ (Bfun ξ (1 / z)) = schwarz (Bfun ξ) (ω / (r : ℂ)) := by
        dsimp only [schwarz]; rw [← ht_conj, RingHomCompTriple.comp_apply, RingHom.id_apply]
      simp only [z, map_mul, map_pow, Complex.conj_ofReal, hω_conj, hBconj]
      have h1 : ((r : ℂ) * ω) ^ m = (r : ℂ) ^ m * ω ^ m := mul_pow _ _ _
      have h2 : ((r : ℂ) * ω⁻¹) ^ m = (r : ℂ) ^ m * ω⁻¹ ^ m := mul_pow _ _ _
      rw [h1, h2, pow_mul, sq]
      field_simp [hrC, hω_ne, hB_ne]
      simp only [div_pow, one_pow, ← pow_mul]
      field_simp [hω_ne]
      rw [← pow_mul, mul_comm m 2]
      ring
    rw [hnormV, hVdiv, hPdiv]
    simp only [F, Hplus, HminusS, Complex.ofReal_one, one_mul, z]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    have hexp_ω : ω⁻¹ ^ (2 * (k * q)) * ω⁻¹ ^ (2 * m * q) = ω⁻¹ ^ (2 * n * q) := by
      rw [← pow_add]
      congr 1
      have : 2 * (k * q) + 2 * m * q = 2 * (k + m) * q := by ring
      rw [this, hnm]
    calc ((m : ℂ) / (r : ℂ)) * (Sfun ξ (1 / ((r : ℂ) * ω)) * schwarz (Sfun ξ) (ω / (r : ℂ))) *
          (ω⁻¹ ^ (2 * (k * q)) * (Afun ξ (1 / ((r : ℂ) * ω)) ^ (k * q) *
              (schwarz (Afun ξ) (ω / (r : ℂ)))⁻¹ ^ (k * q)) *
            (ω⁻¹ ^ (2 * m * q) * ((Bfun ξ (1 / ((r : ℂ) * ω)))⁻¹ ^ q *
              schwarz (Bfun ξ) (ω / (r : ℂ)) ^ q)))
        = ((m : ℂ) / (r : ℂ)) *
            ((ω⁻¹ ^ (2 * (k * q)) * ω⁻¹ ^ (2 * m * q)) *
              (Afun ξ (1 / ((r : ℂ) * ω)) ^ (k * q) * Sfun ξ (1 / ((r : ℂ) * ω)) *
                (Bfun ξ (1 / ((r : ℂ) * ω)))⁻¹ ^ q) *
              ((schwarz (Afun ξ) (ω / (r : ℂ)))⁻¹ ^ (k * q) * schwarz (Sfun ξ) (ω / (r : ℂ)) *
                schwarz (Bfun ξ) (ω / (r : ℂ)) ^ q)) := by ring
      _ = ((m : ℂ) / (r : ℂ)) *
            (ω⁻¹ ^ (2 * n * q) *
              (Afun ξ (1 / ((r : ℂ) * ω)) ^ (k * q) * Sfun ξ (1 / ((r : ℂ) * ω)) *
                (Bfun ξ (1 / ((r : ℂ) * ω)))⁻¹ ^ q) *
              ((schwarz (Afun ξ) (ω / (r : ℂ)))⁻¹ ^ (k * q) * schwarz (Sfun ξ) (ω / (r : ℂ)) *
                schwarz (Bfun ξ) (ω / (r : ℂ)) ^ q)) := by rw [hexp_ω]
  simp_rw [hEq_circle, intervalIntegral.integral_const_mul]
  have hper : Function.Periodic (fun θ : ℝ => F ((1 : ℝ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (2 * π) := by
    intro θ
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, add_mul,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hshift_int : ∫ θ in (-π)..π, F ((1 : ℝ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      ∫ θ in (0 : ℝ)..(2 * π), F ((1 : ℝ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    have := hper.intervalIntegral_add_eq (-π) 0
    have h1 : -π + 2 * π = π := by ring
    have h2 : (0 : ℝ) + 2 * π = 2 * π := by ring
    rw [h1, h2] at this
    exact this
  rw [hshift_int]
  set c : ℝ := 9 / 10
  have hR1 : (1 : ℝ) ∈ Set.Ioo r⁻¹ r := by
    refine ⟨?_, by linarith⟩
    rw [inv_lt_one_iff₀]; right; linarith
  have hR2 : c * r ∈ Set.Ioo r⁻¹ r := by
    refine ⟨?_, by dsimp [c]; linarith⟩
    have : r⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
    have : 1 < c * r := by dsimp [c]; linarith
    linarith
  rw [circle_mean_eq_of_differentiableOn_annulus (inv_pos.mpr hrpos) hF_diff hR1 hR2]
  rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hrpos.le]
  have hF_bd : ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * π),
      ‖F (((c * r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
        4 * ((95 / 117 : ℝ) * (2 / r) ^ 2) ^ (n * q) := by
    intro θ _
    set ω : ℂ := ((c * r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hcr_pos : 0 < c * r := by dsimp [c]; linarith
    have hω_norm : ‖ω‖ = c * r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hcr_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    set p1 : ℝ := (c * r ^ 2)⁻¹
    have hp1_nonneg : 0 ≤ p1 := by dsimp [p1, c]; positivity
    have hp1_le : p1 ≤ 5 / 18 := by
      dsimp [p1, c]
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith
    have hp1_lt1 : p1 < 1 := by linarith
    have ht1_norm : ‖1 / ((r : ℂ) * ω)‖ = p1 := by
      rw [one_div, norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le, hω_norm]
      dsimp [p1]; ring_nf
    have ht2_norm : ‖starRingEnd ℂ (ω / (r : ℂ))‖ = c := by
      rw [Complex.norm_conj, norm_div, hω_norm, Complex.norm_real, Real.norm_of_nonneg hrpos.le]
      field_simp [hrpos.ne']
    have hA1 := (Afun_bounds hm1 hξ hp1_nonneg hp1_lt1 ht1_norm.le).2.2
    have hB1 := (Bfun_bounds hξ hp1_lt1 ht1_norm.le).1
    have hS1 : ‖Sfun ξ (1 / ((r : ℂ) * ω))‖ ≤ (Real.sqrt (1 - p1))⁻¹ := by
      rw [Sfun_norm hm1 hξ (by rw [ht1_norm]; exact hp1_lt1), ← Real.sqrt_inv]
      exact Real.sqrt_le_sqrt hA1
    have hA2_low := (Afun_bounds hm1 hξ (by dsimp [c]; norm_num) (by dsimp [c]; norm_num) ht2_norm.le).2.1
    have hA2_up := (Afun_bounds hm1 hξ (by dsimp [c]; norm_num) (by dsimp [c]; norm_num) ht2_norm.le).2.2
    have hB2 := (Bfun_bounds hξ (by dsimp [c]; norm_num) ht2_norm.le).2
    have hS2 : ‖schwarz (Sfun ξ) (ω / (r : ℂ))‖ ≤ (Real.sqrt (1 - c))⁻¹ := by
      dsimp only [schwarz]
      rw [Complex.norm_conj, Sfun_norm hm1 hξ (by rw [ht2_norm]; dsimp [c]; norm_num), ← Real.sqrt_inv]
      exact Real.sqrt_le_sqrt hA2_up
    have hHp_bd : ‖Hplus (1 / ((r : ℂ) * ω))‖ ≤
        (Real.sqrt (1 - p1))⁻¹ * ((1 - p1)⁻¹) ^ (n * q) := by
      dsimp only [Hplus]
      rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_inv]
      have h1 : ‖Afun ξ (1 / ((r : ℂ) * ω))‖ ^ (k * q) ≤ ((1 - p1)⁻¹) ^ (k * q) :=
        pow_le_pow_left₀ (norm_nonneg _) hA1 _
      have h2 : ‖Bfun ξ (1 / ((r : ℂ) * ω))‖⁻¹ ^ q ≤ ((1 - p1)⁻¹) ^ (m * q) := by
        have hinv : ‖Bfun ξ (1 / ((r : ℂ) * ω))‖⁻¹ ≤ ((1 - p1) ^ m)⁻¹ :=
          inv_anti₀ (pow_pos (by linarith) m) hB1
        calc ‖Bfun ξ (1 / ((r : ℂ) * ω))‖⁻¹ ^ q
            ≤ (((1 - p1) ^ m)⁻¹) ^ q := pow_le_pow_left₀ (by positivity) hinv _
          _ = ((1 - p1)⁻¹) ^ (m * q) := by rw [← inv_pow, ← pow_mul, inv_pow]
      calc ‖Afun ξ (1 / ((r : ℂ) * ω))‖ ^ (k * q) * ‖Sfun ξ (1 / ((r : ℂ) * ω))‖ *
            ‖Bfun ξ (1 / ((r : ℂ) * ω))‖⁻¹ ^ q
          ≤ ((1 - p1)⁻¹) ^ (k * q) * (Real.sqrt (1 - p1))⁻¹ * ((1 - p1)⁻¹) ^ (m * q) := by
            gcongr
        _ = (Real.sqrt (1 - p1))⁻¹ * (((1 - p1)⁻¹) ^ (k * q) * ((1 - p1)⁻¹) ^ (m * q)) := by ring
        _ = (Real.sqrt (1 - p1))⁻¹ * ((1 - p1)⁻¹) ^ (n * q) := by
            rw [← pow_add, ← add_mul, hnm]
    have hHm_bd : ‖HminusS (ω / (r : ℂ))‖ ≤
        (Real.sqrt (1 - c))⁻¹ * (1 + c) ^ (n * q) := by
      dsimp only [HminusS, schwarz]
      rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, Complex.norm_conj,
        Complex.norm_conj, Complex.norm_conj]
      have h1 : ‖Afun ξ (starRingEnd ℂ (ω / (r : ℂ)))‖⁻¹ ^ (k * q) ≤ (1 + c) ^ (k * q) := by
        have hinv : ‖Afun ξ (starRingEnd ℂ (ω / (r : ℂ)))‖⁻¹ ≤ 1 + c := by
          have := inv_anti₀ (by dsimp [c]; positivity : (0 : ℝ) < (1 + c)⁻¹) hA2_low
          rwa [inv_inv] at this
        exact pow_le_pow_left₀ (by positivity) hinv _
      have h2 : ‖Bfun ξ (starRingEnd ℂ (ω / (r : ℂ)))‖ ^ q ≤ (1 + c) ^ (m * q) := by
        calc ‖Bfun ξ (starRingEnd ℂ (ω / (r : ℂ)))‖ ^ q
            ≤ ((1 + c) ^ m) ^ q := pow_le_pow_left₀ (norm_nonneg _) hB2 _
          _ = (1 + c) ^ (m * q) := by rw [← pow_mul]
      have hS2' : ‖Sfun ξ (starRingEnd ℂ (ω / (r : ℂ)))‖ ≤ (Real.sqrt (1 - c))⁻¹ := by
        simpa [schwarz, Complex.norm_conj] using hS2
      calc ‖Afun ξ (starRingEnd ℂ (ω / (r : ℂ)))‖⁻¹ ^ (k * q) *
            ‖Sfun ξ (starRingEnd ℂ (ω / (r : ℂ)))‖ *
            ‖Bfun ξ (starRingEnd ℂ (ω / (r : ℂ)))‖ ^ q
          ≤ (1 + c) ^ (k * q) * (Real.sqrt (1 - c))⁻¹ * (1 + c) ^ (m * q) := by gcongr
        _ = (Real.sqrt (1 - c))⁻¹ * ((1 + c) ^ (k * q) * (1 + c) ^ (m * q)) := by ring
        _ = (Real.sqrt (1 - c))⁻¹ * (1 + c) ^ (n * q) := by rw [← pow_add, ← add_mul, hnm]
    have hsqrt_le : (Real.sqrt (1 - p1))⁻¹ * (Real.sqrt (1 - c))⁻¹ ≤ 4 := by
      rw [← mul_inv, ← Real.sqrt_mul (by linarith)]
      have hprod : (1 / 16 : ℝ) ≤ (1 - p1) * (1 - c) := by
        have : 13 / 18 ≤ 1 - p1 := by linarith
        dsimp [c]; nlinarith
      have hsq : (1 / 4 : ℝ) ≤ Real.sqrt ((1 - p1) * (1 - c)) := by
        calc (1 / 4 : ℝ) = Real.sqrt (1 / 16) := by norm_num
          _ ≤ Real.sqrt ((1 - p1) * (1 - c)) := Real.sqrt_le_sqrt hprod
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hsq
      have h4 : ((1 / 4 : ℝ))⁻¹ = 4 := by norm_num
      linarith [hinv, h4]
    have hbase_le : (c * r)⁻¹ ^ 2 * (1 - p1)⁻¹ * (1 + c) ≤ (95 / 117 : ℝ) * (2 / r) ^ 2 := by
      have hden : 0 < c ^ 2 * r ^ 2 - c := by dsimp [c]; nlinarith
      have heq : (c * r)⁻¹ ^ 2 * (1 - p1)⁻¹ * (1 + c) = (1 + c) / (c ^ 2 * r ^ 2 - c) := by
        dsimp [p1]
        have hc0 : c ≠ 0 := by dsimp [c]; norm_num
        have h1mp1 : 1 - (c * r ^ 2)⁻¹ ≠ 0 := by linarith
        field_simp [hc0, hrpos.ne', h1mp1, hden.ne']
      rw [heq]
      have hR : (95 / 117 : ℝ) * (2 / r) ^ 2 = 380 / (117 * r ^ 2) := by ring
      rw [hR, div_le_div_iff₀ hden (by positivity)]
      dsimp [c]
      nlinarith
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_pow, norm_inv, hω_norm]
    calc (c * r)⁻¹ ^ (2 * n * q) * ‖Hplus (1 / ((r : ℂ) * ω))‖ * ‖HminusS (ω / (r : ℂ))‖
        ≤ (c * r)⁻¹ ^ (2 * n * q) * ((Real.sqrt (1 - p1))⁻¹ * ((1 - p1)⁻¹) ^ (n * q)) *
            ((Real.sqrt (1 - c))⁻¹ * (1 + c) ^ (n * q)) := by gcongr
      _ = ((Real.sqrt (1 - p1))⁻¹ * (Real.sqrt (1 - c))⁻¹) *
            (((c * r)⁻¹ ^ 2 * (1 - p1)⁻¹ * (1 + c)) ^ (n * q)) := by
          rw [mul_pow, mul_pow, ← pow_mul, show 2 * (n * q) = 2 * n * q by ring]
          ring
      _ ≤ 4 * ((95 / 117 : ℝ) * (2 / r) ^ 2) ^ (n * q) := by
          gcongr
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π)
    (f := fun θ : ℝ => F (((c * r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
    (C := 4 * ((95 / 117 : ℝ) * (2 / r) ^ 2) ^ (n * q)) hF_bd
  rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hint_norm
  calc (m : ℝ) / r * ‖∫ θ in (0 : ℝ)..(2 * π), F (((c * r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖
      ≤ (m : ℝ) / r * (4 * ((95 / 117 : ℝ) * (2 / r) ^ 2) ^ (n * q) * (2 * π)) := by gcongr
    _ = 2 * π * (4 * (m : ℝ) / r * ((95 / 117 : ℝ) * (2 / r) ^ 2) ^ (n * q)) := by ring

/- Module 5: Putting Step 2 + Step 3 together -/

lemma outer_circle_bound {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ n)
    {ξ : Fin (n - k) → ℂ} {R : ℝ} (hR : 0 < R) (hξ : ∀ i, ‖ξ i‖ ≤ R)
    {r : ℝ} (hr : 2 * R < r) :
    ∫ θ in (-π)..π,
      ‖∑ j, ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ j)⁻¹‖ *
        (Pk k ((k : ℝ) * Complex.arg (∑ i, ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ i)⁻¹) -
          Complex.arg (∏ i, ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ i))) - 2 / π) ≤
      ∑' q : ℕ, (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
        (2 * π * (4 * ((n - k : ℕ) : ℝ) / r * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1)))) := by
  let ξ' : Fin (n - k) → ℂ := fun i => ξ i / (R : ℂ)
  have hξ' : ∀ i, ‖ξ' i‖ ≤ 1 := by
    intro i
    dsimp [ξ']
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_le_one hR]
    exact hξ i
  set r' : ℝ := r / R
  have hr' : 2 ≤ r' := by
    dsimp [r']
    rw [le_div_iff₀ hR]
    linarith
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  let m := n - k
  have hscale : ∀ θ : ℝ,
      ‖∑ j, ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ j)⁻¹‖ *
        (Pk k ((k : ℝ) * Complex.arg (∑ i, ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ i)⁻¹) -
          Complex.arg (∏ i, ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ i))) - 2 / π) =
      R⁻¹ * (‖∑ j, ((r' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ' j)⁻¹‖ *
        (Pk k ((k : ℝ) * Complex.arg (∑ i, ((r' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ' i)⁻¹) -
          Complex.arg (∏ i, ((r' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ' i))) - 2 / π)) := by
    intro θ
    set w : ℂ := (r' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hRw : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = (R : ℂ) * w := by
      simp only [w, r', Complex.ofReal_div]
      field_simp [hR_ne]
    have hV : ∑ j : Fin m, ((R : ℂ) * w - ξ j)⁻¹ = (R : ℂ)⁻¹ * ∑ j : Fin m, (w - ξ' j)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [ξ']
      have : (R : ℂ) * w - ξ j = (R : ℂ) * (w - ξ j / (R : ℂ)) := by field_simp [hR_ne]
      rw [this, mul_inv]
    have hP : ∏ j : Fin m, ((R : ℂ) * w - ξ j) = ((R ^ m : ℝ) : ℂ) * ∏ j : Fin m, (w - ξ' j) := by
      have hterm : ∀ j : Fin m, (R : ℂ) * w - ξ j = (R : ℂ) * (w - ξ' j) := by
        intro j; dsimp [ξ']; field_simp [hR_ne]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      push_cast; rfl
    rw [hRw, hV, hP]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le]
    rw [show (R : ℂ)⁻¹ = ((R⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    rw [Complex.arg_real_mul _ (inv_pos.mpr hR), Complex.arg_real_mul _ (pow_pos hR m)]
    ring
  simp_rw [hscale, intervalIntegral.integral_const_mul]
  let V' : ℝ → ℂ := fun θ => ∑ j : Fin m, ((r' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ' j)⁻¹
  let P' : ℝ → ℂ := fun θ => ∏ j : Fin m, ((r' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ' j)
  let v' : ℝ → ℝ := fun θ => (k : ℝ) * Complex.arg (V' θ) - Complex.arg (P' θ)
  have hV'_bd : ∀ θ : ℝ, ‖V' θ‖ ≤ (m : ℝ) := by
    intro θ
    calc ‖V' θ‖ ≤ ∑ j : Fin m, ‖((r' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ' j)⁻¹‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j : Fin m, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_inv]
          have h1 : 1 ≤ ‖(r' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ' j‖ := by
            have hnorm : ‖(r' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r' := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
                Complex.norm_exp_ofReal_mul_I, mul_one]
            have htri := norm_sub_norm_le ((r' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (ξ' j)
            rw [hnorm] at htri
            linarith [hξ' j]
          exact inv_le_one_of_one_le₀ h1
      _ = (m : ℝ) := by simp
  let term : ℕ → ℝ → ℝ := fun q θ =>
    ‖V' θ‖ * (-(4 / π) * (Real.cos (2 * ((q + 1 : ℕ) : ℝ) * v' θ) /
      (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)))
  have htsum_pt : ∀ θ : ℝ, ‖V' θ‖ * (Pk k (v' θ) - 2 / π) = ∑' q : ℕ, term q θ := by
    intro θ
    exact ((Pk_hasSum_fourier k hk (v' θ)).mul_left ‖V' θ‖).tsum_eq.symm
  have hterm_meas : ∀ q : ℕ, Measurable (term q) := by
    intro q
    have hV'm : Measurable V' := by unfold V'; fun_prop
    have hP'm : Measurable P' := by unfold P'; fun_prop
    have hv'm : Measurable v' :=
      (measurable_const.mul (Complex.measurable_arg.comp hV'm)).sub (Complex.measurable_arg.comp hP'm)
    have hcos : Measurable (fun θ => Real.cos (2 * ((q + 1 : ℕ) : ℝ) * v' θ)) :=
      Real.continuous_cos.measurable.comp (measurable_const.mul hv'm)
    exact (continuous_norm.measurable.comp hV'm).mul
      (measurable_const.mul (hcos.div measurable_const))
  have hterm_bound : ∀ q : ℕ, ∀ θ : ℝ, ‖term q θ‖ ≤
      (m : ℝ) * ((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)) := by
    intro q θ
    have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (1 : ℕ) ≤ k ^ 2 := by nlinarith
      exact_mod_cast this
    have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℕ) ≤ (q + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos q)
      exact_mod_cast this
    have hden : 0 < 4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
    dsimp only [term]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (norm_nonneg _), abs_of_pos (by positivity : (0 : ℝ) < 4 / π),
      abs_div, abs_of_pos hden]
    calc ‖V' θ‖ * (4 / π * (|Real.cos (2 * ((q + 1 : ℕ) : ℝ) * v' θ)| /
          (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)))
        ≤ (m : ℝ) * (4 / π * (1 / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1))) := by
          gcongr
          · exact hV'_bd θ
          · exact Real.abs_cos_le_one _
      _ = (m : ℝ) * ((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)) := by ring
  have hterm_int : ∀ q : ℕ, IntervalIntegrable (term q) volume (-π) π := by
    intro q
    refine IntervalIntegrable.mono_fun' (g := fun _ =>
        (m : ℝ) * ((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)))
      intervalIntegrable_const (hterm_meas q).aestronglyMeasurable
      (ae_of_all _ fun θ => hterm_bound q θ)
  have hsum_int : Summable (fun q : ℕ => ∫ θ in Set.Ioc (-π) π, ‖term q θ‖) := by
    have hbd_sum : Summable (fun q : ℕ =>
        (2 * π) * ((m : ℝ) * ((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)))) :=
      ((beta_hasSum k hk).summable.mul_left (m : ℝ)).mul_left (2 * π)
    refine Summable.of_nonneg_of_le (fun q => integral_nonneg (fun _ => norm_nonneg _)) ?_ hbd_sum
    intro q
    calc ∫ θ in Set.Ioc (-π) π, ‖term q θ‖
        ≤ ∫ _ in Set.Ioc (-π) π,
            (m : ℝ) * ((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)) := by
          refine setIntegral_mono_on (hterm_int q).norm.1 (continuous_const.integrableOn_Ioc)
            measurableSet_Ioc (fun θ _ => hterm_bound q θ)
      _ = (2 * π) * ((m : ℝ) * ((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1))) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith [pi_pos])]
          ring
  have hswap : ∫ θ in (-π)..π, ‖V' θ‖ * (Pk k (v' θ) - 2 / π) =
      ∑' q : ℕ, ∫ θ in (-π)..π, term q θ := by
    simp_rw [htsum_pt, intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]
    exact integral_tsum (fun q => (hterm_meas q).aestronglyMeasurable)
      (by
        have : ∑' q : ℕ, ∫⁻ θ in Set.Ioc (-π) π, ‖term q θ‖ₑ =
            ∑' q : ℕ, ENNReal.ofReal (∫ θ in Set.Ioc (-π) π, ‖term q θ‖) := by
          congr 1; ext q
          exact (ofReal_integral_norm_eq_lintegral_enorm (hterm_int q).1).symm
        rw [this, ← ENNReal.ofReal_tsum_of_nonneg (fun q => integral_nonneg (fun _ => norm_nonneg _)) hsum_int]
        exact ENNReal.ofReal_ne_top)
  change R⁻¹ * (∫ θ in (-π)..π, ‖V' θ‖ * (Pk k (v' θ) - 2 / π)) ≤ _
  rw [hswap, ← tsum_mul_left]
  have hq_le : ∀ q : ℕ,
      R⁻¹ * (∫ θ in (-π)..π, term q θ) ≤
        (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
          (2 * π * (4 * (m : ℝ) / r * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1)))) := by
    intro q
    have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (1 : ℕ) ≤ k ^ 2 := by nlinarith
      exact_mod_cast this
    have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℕ) ≤ (q + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos q)
      exact_mod_cast this
    have hden : 0 < 4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
    have hpull : ∫ θ in (-π)..π, term q θ =
        -((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)) *
          ∫ θ in (-π)..π, ‖V' θ‖ * Real.cos (2 * ((q + 1 : ℕ) : ℝ) * v' θ) := by
      have hterm_eq : ∀ θ : ℝ, term q θ =
          -((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)) *
            (‖V' θ‖ * Real.cos (2 * ((q + 1 : ℕ) : ℝ) * v' θ)) := by
        intro θ; dsimp only [term]; ring
      simp_rw [hterm_eq, intervalIntegral.integral_const_mul]
    rw [hpull]
    have hcos_le : |∫ θ in (-π)..π, ‖V' θ‖ * Real.cos (2 * ((q + 1 : ℕ) : ℝ) * v' θ)| ≤
        2 * π * (4 * (m : ℝ) / r' * ((95 / 117 : ℝ) * (2 / r') ^ 2) ^ (n * (q + 1))) := by
      have hre : (∫ θ in (-π)..π, (‖V' θ‖ : ℂ) *
          Complex.exp (2 * ((q + 1 : ℕ) : ℂ) * (v' θ : ℂ) * Complex.I)).re =
          ∫ θ in (-π)..π, ‖V' θ‖ * Real.cos (2 * ((q + 1 : ℕ) : ℝ) * v' θ) := by
        have hintC : IntervalIntegrable
            (fun θ : ℝ => (‖V' θ‖ : ℂ) * Complex.exp (2 * ((q + 1 : ℕ) : ℂ) * (v' θ : ℂ) * Complex.I))
            volume (-π) π := by
          have hV'm : Measurable V' := by unfold V'; fun_prop
          have hP'm : Measurable P' := by unfold P'; fun_prop
          have hv'm : Measurable v' :=
            (measurable_const.mul (Complex.measurable_arg.comp hV'm)).sub
              (Complex.measurable_arg.comp hP'm)
          have hmeasC : Measurable (fun θ : ℝ =>
              (‖V' θ‖ : ℂ) * Complex.exp (2 * ((q + 1 : ℕ) : ℂ) * (v' θ : ℂ) * Complex.I)) :=
            (Complex.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp hV'm)).mul
              (Complex.continuous_exp.measurable.comp
                ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp hv'm)).mul
                  measurable_const))
          refine IntervalIntegrable.mono_fun' (g := fun _ => (m : ℝ)) intervalIntegrable_const
            hmeasC.aestronglyMeasurable (ae_of_all _ fun θ => ?_)
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            show 2 * ((q + 1 : ℕ) : ℂ) * (v' θ : ℂ) * Complex.I =
              ((2 * ((q + 1 : ℕ) : ℝ) * v' θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hV'_bd θ
        rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hintC]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        rw [Complex.reCLM_apply,
          show 2 * ((q + 1 : ℕ) : ℂ) * (v' θ : ℂ) * Complex.I =
            ((2 * ((q + 1 : ℕ) : ℝ) * v' θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, sub_zero, mul_one]
      rw [← hre]
      exact (Complex.abs_re_le_norm _).trans (Cq_bound hk hkn (Nat.succ_pos q) hξ' hr')
    have hcoeff_pos : 0 ≤ (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) := by positivity
    have hneg_le : -((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)) *
        (∫ θ in (-π)..π, ‖V' θ‖ * Real.cos (2 * ((q + 1 : ℕ) : ℝ) * v' θ)) ≤
        (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
          (2 * π * (4 * (m : ℝ) / r' * ((95 / 117 : ℝ) * (2 / r') ^ 2) ^ (n * (q + 1)))) := by
      have h1 : -(∫ θ in (-π)..π, ‖V' θ‖ * Real.cos (2 * ((q + 1 : ℕ) : ℝ) * v' θ)) ≤
          |∫ θ in (-π)..π, ‖V' θ‖ * Real.cos (2 * ((q + 1 : ℕ) : ℝ) * v' θ)| := neg_le_abs _
      calc -((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)) *
            (∫ θ in (-π)..π, ‖V' θ‖ * Real.cos (2 * ((q + 1 : ℕ) : ℝ) * v' θ))
          = (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
              (-(∫ θ in (-π)..π, ‖V' θ‖ * Real.cos (2 * ((q + 1 : ℕ) : ℝ) * v' θ))) := by ring
        _ ≤ (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
              (2 * π * (4 * (m : ℝ) / r' * ((95 / 117 : ℝ) * (2 / r') ^ 2) ^ (n * (q + 1)))) := by
            gcongr; exact h1.trans hcos_le
    calc R⁻¹ * (-((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)) *
            (∫ θ in (-π)..π, ‖V' θ‖ * Real.cos (2 * ((q + 1 : ℕ) : ℝ) * v' θ)))
        ≤ R⁻¹ * ((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
            (2 * π * (4 * (m : ℝ) / r' * ((95 / 117 : ℝ) * (2 / r') ^ 2) ^ (n * (q + 1))))) := by
          gcongr
      _ = (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
            (2 * π * (4 * (m : ℝ) / r * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1)))) := by
          have h2r : 2 / r' = 2 * R / r := by dsimp [r']; field_simp [hR.ne', (by linarith : r ≠ 0)]
          have hmr : R⁻¹ * (4 * (m : ℝ) / r') = 4 * (m : ℝ) / r := by
            dsimp [r']; field_simp [hR.ne', (by linarith : r ≠ 0)]
          rw [h2r]
          linear_combination ((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)) *
            (2 * π) * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1)) * hmr
  have hsumL : Summable (fun q : ℕ => R⁻¹ * ∫ θ in (-π)..π, term q θ) := by
    have h1 : Summable (fun q : ℕ => ∫ θ in (-π)..π, term q θ) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hsum_int
      intro q
      rw [intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]
      exact norm_integral_le_integral_norm _
    exact h1.mul_left R⁻¹
  have hsumR : Summable (fun q : ℕ =>
      (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
        (2 * π * (4 * (m : ℝ) / r * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1))))) := by
    have hconst : Summable (fun q : ℕ =>
        (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
          (2 * π * (4 * (m : ℝ) / r))) :=
      (beta_hasSum k hk).summable.mul_right _
    refine Summable.of_nonneg_of_le (fun q => ?_) (fun q => ?_) hconst
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : (1 : ℕ) ≤ k ^ 2 := by nlinarith
        exact_mod_cast this
      have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℕ) ≤ (q + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos q)
        exact_mod_cast this
      have hden : 0 < 4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
      have hrpos : 0 < r := by linarith
      positivity
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : (1 : ℕ) ≤ k ^ 2 := by nlinarith
        exact_mod_cast this
      have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℕ) ≤ (q + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos q)
        exact_mod_cast this
      have hden : 0 < 4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
      have hrpos : 0 < r := by linarith
      have hpow_le : ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1)) ≤ 1 := by
        refine pow_le_one₀ (by positivity) ?_
        have h2Rr : 2 * R / r ≤ 1 := (div_le_one hrpos).mpr hr.le
        have hsq : (2 * R / r) ^ 2 ≤ 1 := by nlinarith [div_nonneg (by linarith : 0 ≤ 2 * R) hrpos.le]
        nlinarith
      calc (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
            (2 * π * (4 * (m : ℝ) / r * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1))))
          ≤ (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
            (2 * π * (4 * (m : ℝ) / r * 1)) := by gcongr
        _ = (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
            (2 * π * (4 * (m : ℝ) / r)) := by ring
  exact Summable.tsum_le_tsum hq_le hsumL hsumR

lemma H3_outer_annulus {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ n)
    {ξ : Fin (n - k) → ℂ} {R : ℝ} (hR : 0 < R) (hξ : ∀ i, ‖ξ i‖ ≤ R)
    {T : ℝ} (hT : 2 * R < T) :
    1 / 2 * (∫ z in {z : ℂ | 2 * R < ‖z‖ ∧ ‖z‖ ≤ T},
      ‖∑ j, (z - ξ j)⁻¹‖ *
        (Pk k ((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) -
          Complex.arg (∏ i, (z - ξ i))) - 2 / π)) ≤
      R * (2 * π * ((n - k : ℕ) : ℝ) *
        (4 * (2 / π - 1 / ((k : ℝ) * Real.tan (π / (2 * (k : ℝ))))) /
          (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n)) := by
  let m := n - k
  let f : ℂ → ℝ := fun z =>
    ‖∑ j, (z - ξ j)⁻¹‖ *
      (Pk k ((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) - Complex.arg (∏ i, (z - ξ i))) - 2 / π)
  have hfm : Measurable f := by
    have h1 : Measurable (fun z : ℂ => ‖∑ j, (z - ξ j)⁻¹‖) := by fun_prop
    have h2 : Measurable (fun z : ℂ => Pk k ((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) -
        Complex.arg (∏ i, (z - ξ i))) - 2 / π) :=
      ((Pk_continuous k).measurable.comp (measurable_phase k ξ)).sub measurable_const
    exact h1.mul h2
  have hf_int_ball : IntegrableOn f (Metric.closedBall (0 : ℂ) T) volume := by
    have h1 := integrableOn_V_mul_Pk k hk ξ (by linarith)
    have h2 := (integrableOn_V_norm ξ (by linarith)).mul_const (2 / π)
    refine (h1.sub h2).congr_fun (fun z _ => ?_) measurableSet_closedBall
    dsimp [f]; ring
  have hf_int : IntegrableOn f {z : ℂ | 2 * R < ‖z‖ ∧ ‖z‖ ≤ T} volume :=
    hf_int_ball.mono_set (fun z hz => by rw [Metric.mem_closedBall, dist_zero_right]; exact hz.2)
  change 1 / 2 * (∫ z in {z : ℂ | 2 * R < ‖z‖ ∧ ‖z‖ ≤ T}, f z) ≤ _
  rw [setIntegral_annulus_polar f (by linarith) hT.le hfm hf_int]
  let c_q : ℕ → ℝ := fun q => (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)
  let G : ℕ → ℝ → ℝ := fun q r =>
    c_q q * (8 * π * (m : ℝ) * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1)))
  have hc_pos : ∀ q : ℕ, 0 < c_q q := by
    intro q
    dsimp [c_q]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (1 : ℕ) ≤ k ^ 2 := by nlinarith
      exact_mod_cast this
    have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℕ) ≤ (q + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos q)
      exact_mod_cast this
    have hden : 0 < 4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
    positivity
  have hpt : ∀ r ∈ Set.Ioc (2 * R) T,
      r * (∫ θ in (-π)..π, f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ≤ ∑' q : ℕ, G q r := by
    intro r hr
    have hrpos : 0 < r := lt_trans (by linarith) hr.1
    calc r * (∫ θ in (-π)..π, f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        ≤ r * ∑' q : ℕ, c_q q *
            (2 * π * (4 * (m : ℝ) / r * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1)))) := by
          gcongr
          exact outer_circle_bound hk hkn hR hξ hr.1
      _ = ∑' q : ℕ, r * (c_q q *
            (2 * π * (4 * (m : ℝ) / r * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1))))) :=
          tsum_mul_left.symm
      _ = ∑' q : ℕ, G q r := by
          congr 1; ext q; dsimp [G]; field_simp [hrpos.ne']; ring
  have hG_int_bound : ∀ q : ℕ,
      ∫ r in (2 * R)..T, G q r ≤
        c_q q * (16 * π * (m : ℝ) * R / (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n) := by
    intro q
    let N : ℕ := 2 * (n * (q + 1))
    have hN_cast : (N : ℝ) = 2 * (n : ℝ) * ((q + 1 : ℕ) : ℝ) := by
      dsimp [N]; push_cast; ring
    have hpow_int : ∫ r in (2 * R)..T, (r : ℝ) ^ (-(N : ℤ)) ≤
        (2 * R) ^ (1 - (N : ℤ)) / ((N : ℝ) - 1) := by
      have hne : -(N : ℤ) ≠ -1 := by dsimp [N]; omega
      have h0 : (0 : ℝ) ∉ Set.uIcc (2 * R) T := by
        rw [Set.uIcc_of_le hT.le, Set.mem_Icc]
        intro h; linarith
      rw [integral_zpow (Or.inr ⟨hne, h0⟩)]
      have hexp_eq : -(N : ℤ) + 1 = 1 - (N : ℤ) := by omega
      rw [hexp_eq, Int.cast_neg, Int.cast_natCast, show -(N : ℝ) + 1 = -((N : ℝ) - 1) by ring]
      have hden_pos : 0 < (N : ℝ) - 1 := by
        rw [hN_cast]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos q
        nlinarith
      have hTpow : 0 ≤ T ^ (1 - (N : ℤ)) := zpow_nonneg (by linarith) _
      rw [div_neg, neg_le_iff_add_nonneg]
      have : (T ^ (1 - (N : ℤ)) - (2 * R) ^ (1 - (N : ℤ))) / ((N : ℝ) - 1) +
          (2 * R) ^ (1 - (N : ℤ)) / ((N : ℝ) - 1) =
          T ^ (1 - (N : ℤ)) / ((N : ℝ) - 1) := by
        rw [← add_div, sub_add_cancel]
      rw [add_comm, this]
      exact div_nonneg hTpow hden_pos.le
    have hG_eq : ∀ r ∈ Set.uIcc (2 * R) T, G q r =
        (c_q q * 8 * π * (m : ℝ) * (95 / 117 : ℝ) ^ (n * (q + 1)) * (2 * R) ^ N) *
          r ^ (-(N : ℤ)) := by
      intro r hr
      rw [Set.uIcc_of_le hT.le] at hr
      dsimp only [G, N]
      rw [mul_pow, ← pow_mul, div_pow, zpow_neg, zpow_natCast]
      ring
    rw [intervalIntegral.integral_congr hG_eq, intervalIntegral.integral_const_mul]
    have hpow_cancel : (2 * R) ^ N * (2 * R) ^ (1 - (N : ℤ)) = 2 * R := by
      rw [← zpow_natCast (2 * R), ← zpow_add₀ (by linarith : 2 * R ≠ 0)]
      have : (N : ℤ) + (1 - (N : ℤ)) = 1 := by omega
      rw [this, zpow_one]
    have hden_le : 2 * (n : ℝ) - 1 ≤ (N : ℝ) - 1 := by
      rw [hN_cast]
      have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos q
      nlinarith
    have hden_pos : 0 < 2 * (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      linarith
    have hfrac_le : (95 / 117 : ℝ) ^ (n * (q + 1)) ≤ (95 / 117 : ℝ) ^ n := by
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_right n (Nat.succ_pos q))
    calc (c_q q * 8 * π * (m : ℝ) * (95 / 117 : ℝ) ^ (n * (q + 1)) * (2 * R) ^ N) *
          ∫ r in (2 * R)..T, r ^ (-(N : ℤ))
        ≤ (c_q q * 8 * π * (m : ℝ) * (95 / 117 : ℝ) ^ (n * (q + 1)) * (2 * R) ^ N) *
          ((2 * R) ^ (1 - (N : ℤ)) / ((N : ℝ) - 1)) := by
          gcongr
          have := hc_pos q
          positivity
      _ = c_q q * 8 * π * (m : ℝ) * (95 / 117 : ℝ) ^ (n * (q + 1)) *
          ((2 * R) ^ N * (2 * R) ^ (1 - (N : ℤ))) / ((N : ℝ) - 1) := by ring
      _ = c_q q * (16 * π * (m : ℝ) * R / ((N : ℝ) - 1) *
          (95 / 117 : ℝ) ^ (n * (q + 1))) := by rw [hpow_cancel]; ring
      _ ≤ c_q q * (16 * π * (m : ℝ) * R / (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n) := by
          have := hc_pos q
          gcongr
  have hG_int_sum : Summable (fun q : ℕ => ∫ r in Set.Ioc (2 * R) T, ‖G q r‖) := by
    have hRsum : Summable (fun q : ℕ =>
        c_q q * (16 * π * (m : ℝ) * R / (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n)) :=
      (beta_hasSum k hk).summable.mul_right _
    refine Summable.of_nonneg_of_le (fun q => integral_nonneg (fun _ => norm_nonneg _)) ?_ hRsum
    intro q
    have hG_nn : ∀ r ∈ Set.Ioc (2 * R) T, ‖G q r‖ = G q r := by
      intro r hr
      rw [Real.norm_of_nonneg]
      have := hc_pos q
      dsimp [G]; positivity
    rw [setIntegral_congr_fun measurableSet_Ioc hG_nn,
      ← intervalIntegral.integral_of_le hT.le]
    exact hG_int_bound q
  have hG_meas : ∀ q : ℕ, AEStronglyMeasurable (G q) (volume.restrict (Set.Ioc (2 * R) T)) := by
    intro q
    have hcont : ContinuousOn (G q) (Set.Ioc (2 * R) T) := by
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.pow ?_ _
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.pow ?_ _
      refine ContinuousOn.div continuousOn_const continuousOn_id (fun r hr => ?_)
      linarith [hr.1]
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  have hG_int : ∀ q : ℕ, IntegrableOn (G q) (Set.Ioc (2 * R) T) volume := by
    intro q
    have hcont : ContinuousOn (G q) (Set.Icc (2 * R) T) := by
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.pow ?_ _
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.pow ?_ _
      refine ContinuousOn.div continuousOn_const continuousOn_id (fun r hr => ?_)
      linarith [hr.1]
    exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hswapG : ∫ r in (2 * R)..T, ∑' q : ℕ, G q r = ∑' q : ℕ, ∫ r in (2 * R)..T, G q r := by
    simp_rw [intervalIntegral.integral_of_le hT.le]
    exact integral_tsum hG_meas (by
      have : ∑' q : ℕ, ∫⁻ r in Set.Ioc (2 * R) T, ‖G q r‖ₑ =
          ∑' q : ℕ, ENNReal.ofReal (∫ r in Set.Ioc (2 * R) T, ‖G q r‖) := by
        congr 1; ext q
        exact (ofReal_integral_norm_eq_lintegral_enorm (hG_int q)).symm
      rw [this, ← ENNReal.ofReal_tsum_of_nonneg (fun q => integral_nonneg (fun _ => norm_nonneg _)) hG_int_sum]
      exact ENNReal.ofReal_ne_top)
  have hrad_int : IntegrableOn
      (fun (r : ℝ) => r * ∫ θ in (-π)..π, f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (Set.Ioc (2 * R) T) volume := by
    have hfin1 : HasFiniteIntegral ({z : ℂ | 2 * R < ‖z‖ ∧ ‖z‖ ≤ T}.indicator f) volume := by
      have hSm : MeasurableSet {z : ℂ | 2 * R < ‖z‖ ∧ ‖z‖ ≤ T} :=
        (measurableSet_lt measurable_const continuous_norm.measurable).inter
          (measurableSet_le continuous_norm.measurable measurable_const)
      exact (hf_int.integrable_indicator hSm).2
    have hfin2 := (hasFiniteIntegral_complex_polar _).mp hfin1
    have hint_prod : IntegrableOn
        (fun p : ℝ × ℝ => p.1 * f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
        (Set.Ioc (2 * R) T ×ˢ Set.Ioo (-π) π) volume := by
      have hsub_set : Set.Ioc (2 * R) T ×ˢ Set.Ioo (-π) π ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π :=
        fun p h => ⟨lt_trans (by linarith) h.1.1, h.2⟩
      have hmono := hfin2.mono_measure (Measure.restrict_mono hsub_set le_rfl)
      have hfin3 : HasFiniteIntegral
          (fun p : ℝ × ℝ => p.1 * f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
          (volume.restrict (Set.Ioc (2 * R) T ×ˢ Set.Ioo (-π) π)) := by
        refine hmono.congr ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioo)] with p hp
        have hr : 0 < p.1 := lt_trans (by linarith) hp.1.1
        have hnorm : ‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)‖ = p.1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I,
            mul_one]
        have hS : (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) ∈
            {z : ℂ | 2 * R < ‖z‖ ∧ ‖z‖ ≤ T} := by
          change 2 * R < ‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)‖ ∧
            ‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)‖ ≤ T
          rw [hnorm]; exact hp.1
        rw [Set.indicator_of_mem hS]
      exact ⟨(measurable_fst.mul (hfm.comp (by fun_prop))).aestronglyMeasurable, hfin3⟩
    have hint_prod' : Integrable
        (fun p : ℝ × ℝ => p.1 * f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
        ((volume.restrict (Set.Ioc (2 * R) T)).prod (volume.restrict (Set.Ioo (-π) π))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hint_prod
    have hprod_int : IntegrableOn
        (fun x : ℝ => ∫ y in Set.Ioo (-π) π,
          (x, y).1 * f (((x, y).1 : ℂ) * Complex.exp (((x, y).2 : ℂ) * Complex.I)))
        (Set.Ioc (2 * R) T) volume :=
      hint_prod'.integral_prod_left
    refine hprod_int.congr_fun (fun r _ => ?_) measurableSet_Ioc
    dsimp only
    rw [MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]
  have htsumG_int : IntegrableOn (fun r => ∑' q : ℕ, G q r) (Set.Ioc (2 * R) T) volume := by
    have hbd_const : ∀ r ∈ Set.Ioc (2 * R) T, ∀ q : ℕ, G q r ≤ c_q q * (8 * π * (m : ℝ)) := by
      intro r hr q
      have hrpos : 0 < r := lt_trans (by linarith) hr.1
      have hpow_le : ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1)) ≤ 1 := by
        refine pow_le_one₀ (by positivity) ?_
        have h2Rr : 2 * R / r ≤ 1 := (div_le_one hrpos).mpr hr.1.le
        have hsq : (2 * R / r) ^ 2 ≤ 1 := by nlinarith [div_nonneg (by linarith : 0 ≤ 2 * R) hrpos.le]
        nlinarith
      have hcq := hc_pos q
      dsimp only [G]
      calc c_q q * (8 * π * (m : ℝ) * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1)))
          ≤ c_q q * (8 * π * (m : ℝ) * 1) := by gcongr
        _ = c_q q * (8 * π * (m : ℝ)) := by ring
    have hG_summ : ∀ r ∈ Set.Ioc (2 * R) T, Summable (fun q : ℕ => G q r) := fun r hr =>
      Summable.of_nonneg_of_le (fun q => by have := hc_pos q; dsimp [G]; positivity)
        (hbd_const r hr) ((beta_hasSum k hk).summable.mul_right _)
    have hmeas_tsum : AEStronglyMeasurable (fun r => ∑' q : ℕ, G q r)
        (volume.restrict (Set.Ioc (2 * R) T)) := by
      refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
        (f := fun N r => ∑ q ∈ Finset.range N, G q r)
        (fun N => Finset.aestronglyMeasurable_fun_sum _ (fun q _ => hG_meas q)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact (hG_summ r hr).hasSum.tendsto_sum_nat
    refine (continuous_const (y := (∑' q : ℕ, c_q q) * (8 * π * (m : ℝ)))).integrableOn_Ioc.mono'
      hmeas_tsum ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_of_nonneg (tsum_nonneg fun q => by have := hc_pos q; dsimp [G]; positivity),
      ← tsum_mul_right]
    exact Summable.tsum_le_tsum (hbd_const r hr) (hG_summ r hr)
      ((beta_hasSum k hk).summable.mul_right _)
  have hle_int : ∫ r in (2 * R)..T,
        r * ∫ θ in (-π)..π, f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤
      ∫ r in (2 * R)..T, ∑' q : ℕ, G q r := by
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    exact setIntegral_mono_on hrad_int htsumG_int measurableSet_Ioc hpt
  have hsum_le : ∑' q : ℕ, ∫ r in (2 * R)..T, G q r ≤
      ∑' q : ℕ, c_q q * (16 * π * (m : ℝ) * R / (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n) := by
    refine Summable.tsum_le_tsum hG_int_bound ?_ ((beta_hasSum k hk).summable.mul_right _)
    have : Summable (fun q : ℕ => ∫ r in Set.Ioc (2 * R) T, G q r) := by
      refine Summable.of_nonneg_of_le (fun q => integral_nonneg (fun r => ?_)) ?_ hG_int_sum
      · have := hc_pos q
        dsimp [G]; positivity
      · intro q
        exact setIntegral_mono_on (hG_int q) (hG_int q).norm measurableSet_Ioc
          (fun r _ => le_abs_self _)
    simpa only [intervalIntegral.integral_of_le hT.le] using this
  have hbeta := (beta_hasSum k hk).tsum_eq
  calc 1 / 2 * (∫ r in (2 * R)..T,
          r * ∫ θ in (-π)..π, f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      ≤ 1 / 2 * (∫ r in (2 * R)..T, ∑' q : ℕ, G q r) := by gcongr
    _ = 1 / 2 * (∑' q : ℕ, ∫ r in (2 * R)..T, G q r) := by rw [hswapG]
    _ ≤ 1 / 2 * (∑' q : ℕ, c_q q *
          (16 * π * (m : ℝ) * R / (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n)) := by gcongr
    _ = 1 / 2 * ((∑' q : ℕ, c_q q) *
          (16 * π * (m : ℝ) * R / (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n)) := by
        rw [tsum_mul_right]
    _ = R * (2 * π * (m : ℝ) *
          (4 * (2 / π - 1 / ((k : ℝ) * Real.tan (π / (2 * (k : ℝ))))) /
            (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n)) := by
        rw [show (∑' q : ℕ, c_q q) = 2 / π - 1 / ((k : ℝ) * Real.tan (π / (2 * (k : ℝ)))) from hbeta]
        ring

theorem H3_main :
    ∀ n k : ℕ, 1 ≤ k → k + 2 ≤ n →
      ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
        ∀ ξ : Fin (n - k) → ℂ,
          (List.ofFn ξ : Multiset ℂ) =
            (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots →
        ∀ R : ℝ, (∀ i, ‖ξ i‖ ≤ R) → ∀ T : ℝ, 0 ≤ T →
          1 / 2 * (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ *
              (1 / (k : ℝ) * ∑ j : Fin k, |Real.sin (((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) -
                Complex.arg (∏ i, (z - ξ i)) + ((j : ℕ) : ℝ) * π) / (k : ℝ))|)) ≤
            1 / π * (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖) +
              R * (2 * π * ((n - k : ℕ) : ℝ) *
                (1 / ((k : ℝ) * Real.sin (π / (2 * (k : ℝ)))) - 2 / π +
                  4 * (2 / π - 1 / ((k : ℝ) * Real.tan (π / (2 * (k : ℝ))))) /
                    (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n)) := by
  intro n k hk hkn _G _hmon _hdeg _hcoef ξ _hξ R hR T hT
  have hm_pos : 0 < n - k := by omega
  have hR_nonneg : 0 ≤ R := le_trans (norm_nonneg (ξ ⟨0, hm_pos⟩)) (hR ⟨0, hm_pos⟩)
  let f : ℂ → ℝ := fun z =>
    ‖∑ j, (z - ξ j)⁻¹‖ *
      (Pk k ((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) - Complex.arg (∏ i, (z - ξ i))) - 2 / π)
  have hsub : 1 / 2 * (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ *
        Pk k ((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) - Complex.arg (∏ i, (z - ξ i)))) -
      1 / π * (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖) =
      1 / 2 * (∫ z in Metric.closedBall (0 : ℂ) T, f z) := by
    have h1 := integrableOn_V_mul_Pk k hk ξ hT
    have h2 := (integrableOn_V_norm ξ hT).mul_const (2 / π)
    have hdiff : ∫ z in Metric.closedBall (0 : ℂ) T, f z =
        (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ *
          Pk k ((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) - Complex.arg (∏ i, (z - ξ i)))) -
        (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖) * (2 / π) := by
      rw [← integral_mul_const, ← integral_sub h1 h2]
      refine setIntegral_congr_fun measurableSet_closedBall fun z _ => ?_
      dsimp [f]; ring
    rw [hdiff]; ring
  suffices hgoal : 1 / 2 * (∫ z in Metric.closedBall (0 : ℂ) T, f z) ≤
      R * (2 * π * ((n - k : ℕ) : ℝ) *
        (1 / ((k : ℝ) * Real.sin (π / (2 * (k : ℝ)))) - 2 / π +
          4 * (2 / π - 1 / ((k : ℝ) * Real.tan (π / (2 * (k : ℝ))))) /
            (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n)) by
    have hPk_eq : ∀ z : ℂ,
        1 / (k : ℝ) * ∑ j : Fin k, |Real.sin (((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) -
          Complex.arg (∏ i, (z - ξ i)) + ((j : ℕ) : ℝ) * π) / (k : ℝ))| =
        Pk k ((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) - Complex.arg (∏ i, (z - ξ i))) :=
      fun _ => rfl
    simp_rw [hPk_eq]
    linarith
  by_cases hR0 : R = 0
  · subst hR0
    rw [H3_zero_case hk hkn hR hT]
    simp
  have hR_pos : 0 < R := lt_of_le_of_ne hR_nonneg (Ne.symm hR0)
  have hf_int : ∀ S : ℝ, 0 ≤ S → IntegrableOn f (Metric.closedBall (0 : ℂ) S) volume := by
    intro S hS
    have h1 := integrableOn_V_mul_Pk k hk ξ hS
    have h2 := (integrableOn_V_norm ξ hS).mul_const (2 / π)
    refine (h1.sub h2).congr_fun (fun z _ => ?_) measurableSet_closedBall
    dsimp [f]; ring
  have hinner_bd : ∀ S : ℝ, 0 ≤ S → S ≤ 2 * R →
      1 / 2 * (∫ z in Metric.closedBall (0 : ℂ) S, f z) ≤
        R * (2 * π * ((n - k : ℕ) : ℝ) *
          (1 / ((k : ℝ) * Real.sin (π / (2 * (k : ℝ)))) - 2 / π)) := by
    intro S hS hS2R
    set α : ℝ := 1 / ((k : ℝ) * Real.sin (π / (2 * (k : ℝ)))) - 2 / π
    have hα : 0 ≤ α := alpha_nonneg k hk
    have h1 : ∫ z in Metric.closedBall (0 : ℂ) S, f z ≤
        α * ∫ z in Metric.closedBall (0 : ℂ) (2 * R), ‖∑ j, (z - ξ j)⁻¹‖ := by
      calc ∫ z in Metric.closedBall (0 : ℂ) S, f z
          ≤ ∫ z in Metric.closedBall (0 : ℂ) S, α * ‖∑ j, (z - ξ j)⁻¹‖ := by
            refine setIntegral_mono_on (hf_int S hS) ((integrableOn_V_norm ξ hS).const_mul α)
              measurableSet_closedBall (fun z _ => ?_)
            dsimp only [f]
            rw [mul_comm α]
            have hpk := Pk_le_max k hk
              ((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) - Complex.arg (∏ i, (z - ξ i)))
            exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ = α * ∫ z in Metric.closedBall (0 : ℂ) S, ‖∑ j, (z - ξ j)⁻¹‖ :=
            integral_const_mul α _
        _ ≤ α * ∫ z in Metric.closedBall (0 : ℂ) (2 * R), ‖∑ j, (z - ξ j)⁻¹‖ :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_set (integrableOn_V_norm ξ (by linarith))
                (ae_of_all _ fun _ => norm_nonneg _)
                (Filter.Eventually.of_forall (Metric.closedBall_subset_closedBall hS2R))) hα
    have h2 : ∫ z in Metric.closedBall (0 : ℂ) (2 * R), ‖∑ j, (z - ξ j)⁻¹‖ ≤
        ((n - k : ℕ) : ℝ) * (4 * π * R) := by
      calc ∫ z in Metric.closedBall (0 : ℂ) (2 * R), ‖∑ j, (z - ξ j)⁻¹‖
          ≤ ∫ z in Metric.closedBall (0 : ℂ) (2 * R), ∑ j, ‖z - ξ j‖⁻¹ := by
            refine setIntegral_mono_on (integrableOn_V_norm ξ (by linarith))
              (integrable_finsetSum _ (fun j _ => integrableOn_inv_norm_sub_closedBall (ξ j) (by linarith)))
              measurableSet_closedBall (fun z _ => ?_)
            calc ‖∑ j, (z - ξ j)⁻¹‖ ≤ ∑ j, ‖(z - ξ j)⁻¹‖ := norm_sum_le _ _
              _ = ∑ j, ‖z - ξ j‖⁻¹ := by simp_rw [norm_inv]
        _ = ∑ j, ∫ z in Metric.closedBall (0 : ℂ) (2 * R), ‖z - ξ j‖⁻¹ :=
            integral_finsetSum _ (fun j _ => integrableOn_inv_norm_sub_closedBall (ξ j) (by linarith))
        _ ≤ ∑ _j : Fin (n - k), (2 * π * (2 * R)) :=
            Finset.sum_le_sum (fun j _ => integral_inv_norm_sub_le (ξ j) (by linarith))
        _ = ((n - k : ℕ) : ℝ) * (4 * π * R) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have h3 : α * ∫ z in Metric.closedBall (0 : ℂ) (2 * R), ‖∑ j, (z - ξ j)⁻¹‖ ≤
        α * (((n - k : ℕ) : ℝ) * (4 * π * R)) := by gcongr
    linarith
  by_cases hTle : T ≤ 2 * R
  · have hbeta_nn : 0 ≤ 4 * (2 / π - 1 / ((k : ℝ) * Real.tan (π / (2 * (k : ℝ))))) /
        (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n := by
      have hb := beta_nonneg k hk
      have hden : 0 < 2 * (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        linarith
      positivity
    have h1 := hinner_bd T hT hTle
    have h2 : 0 ≤ R * (2 * π * ((n - k : ℕ) : ℝ) *
        (4 * (2 / π - 1 / ((k : ℝ) * Real.tan (π / (2 * (k : ℝ))))) /
          (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n)) := by positivity
    linarith
  · push Not at hTle
    have hdisj : Disjoint (Metric.closedBall (0 : ℂ) (2 * R)) {z : ℂ | 2 * R < ‖z‖ ∧ ‖z‖ ≤ T} := by
      rw [Set.disjoint_left]
      intro z hz1 hz2
      rw [Metric.mem_closedBall, dist_zero_right] at hz1
      linarith [hz2.1]
    have hunion : Metric.closedBall (0 : ℂ) (2 * R) ∪ {z : ℂ | 2 * R < ‖z‖ ∧ ‖z‖ ≤ T} =
        Metric.closedBall (0 : ℂ) T := by
      ext z
      simp only [Set.mem_union, Metric.mem_closedBall, dist_zero_right]
      constructor
      · rintro (h | h)
        · linarith
        · exact h.2
      · intro h
        by_cases hle : ‖z‖ ≤ 2 * R
        · exact Or.inl hle
        · exact Or.inr ⟨lt_of_not_ge hle, h⟩
    have hSm : MeasurableSet {z : ℂ | 2 * R < ‖z‖ ∧ ‖z‖ ≤ T} :=
      (measurableSet_lt measurable_const continuous_norm.measurable).inter
        (measurableSet_le continuous_norm.measurable measurable_const)
    have hsplit : ∫ z in Metric.closedBall (0 : ℂ) T, f z =
        (∫ z in Metric.closedBall (0 : ℂ) (2 * R), f z) +
        (∫ z in {z : ℂ | 2 * R < ‖z‖ ∧ ‖z‖ ≤ T}, f z) := by
      rw [← hunion, setIntegral_union hdisj hSm (hf_int (2 * R) (by linarith))
        ((hf_int T hT).mono_set (fun z hz => by rw [Metric.mem_closedBall, dist_zero_right]; exact hz.2))]
    rw [hsplit, mul_add]
    have h1 := hinner_bd (2 * R) (by linarith) le_rfl
    have h2 := H3_outer_annulus hk hkn hR_pos hR hTle
    linarith

end Erdos114H3

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H4_R1_H2_R1.H4 :=
  Erdos114H3.H3_main
