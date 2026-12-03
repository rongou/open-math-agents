import OMAStatements.S_oeis_a238977
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

namespace OMA.P_oeis_a238977

open Polynomial OMA.S_oeis_a238977

private def matching : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | k + 2 => (k + 1) * matching k

private noncomputable def moment : ℕ[X] →ₗ[ℕ] ℕ :=
  Polynomial.lsum fun j => matching j • (LinearMap.id : ℕ →ₗ[ℕ] ℕ)

private lemma on_monomial (k b : ℕ) : moment (monomial k b) = matching k * b := by
  simp [moment, Polynomial.lsum_apply, Polynomial.sum_monomial_index]

private lemma binomial_moment (n : ℕ) : moment ((X + 1) ^ n) = involutions n := by
  have ibp : ∀ P : ℕ[X], moment (X * P) = moment P.derivative := fun P => by
    induction P using Polynomial.induction_on' with
    | add P Q hp hq => simp [mul_add, hp, hq]
    | monomial k b =>
      rw [X_mul_monomial]
      cases k with
      | zero => simp [on_monomial, matching]
      | succ k => rw [derivative_monomial_succ, on_monomial, on_monomial, matching]; simp only [Nat.cast_id]; ring
  induction n using Nat.twoStepInduction with
  | zero => rw [pow_zero, ← monomial_zero_one, on_monomial]; rfl
  | one => rw [pow_one, map_add, ← monomial_zero_one, ← monomial_one_one_eq_X, on_monomial, on_monomial]; rfl
  | more n h h' =>
    rw [pow_succ' (X + 1 : ℕ[X]) (n + 1), add_mul, one_mul, map_add, h', ibp,
      show ((X + 1 : ℕ[X]) ^ (n + 1)).derivative = (n + 1) • (X + 1 : ℕ[X]) ^ n by
        simp [derivative_pow, nsmul_eq_mul], map_nsmul, h, involutions, Nat.add_comm]
    rfl

private lemma odd_congruence (n : ℕ) (hn : Odd n) : ∃ z : ℕ, involutions n = 1 + n * z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by rintro rfl; simp at hn)
  have hm_odd : ∀ k, Odd k → matching k = 0 := fun k => by
    induction k using Nat.twoStepInduction with
    | zero => intro h; simp at h
    | one => intro _; rfl
    | more k ih _ => intro h; simp [matching, ih (Nat.odd_iff.mpr (by have := Nat.odd_iff.mp h; omega))]
  have hof : ∀ d, Odd d → ∀ k, Even k → d < k → d ∣ matching k := fun d hd k => by
    induction k using Nat.twoStepInduction with
    | zero => intro _ h; omega
    | one => intro h; simp at h
    | more k ih _ =>
      intro he hlt; rw [matching]
      have he' : Even k := Nat.even_iff.mpr (by have := Nat.even_iff.mp he; omega)
      by_cases h : d < k
      · exact dvd_mul_of_dvd_right (ih he' h) _
      · have := Nat.odd_iff.mp hd; have := Nat.even_iff.mp he'
        exact dvd_mul_of_dvd_left (dvd_of_eq (by omega)) _
  let P := (X + 1 : ℕ[X]) ^ (m + 1)
  have hc : ∀ k, P.coeff k = (m + 1).choose k := fun k => by simp [P, coeff_X_add_one_pow]
  have hd : m + 1 ∣ ∑ k ∈ P.support.erase 0, matching k * P.coeff k :=
    Finset.dvd_sum fun k hk => by
      rw [hc]
      have hkpos : 0 < k := Nat.pos_of_ne_zero (Finset.mem_erase.mp hk).1
      by_cases he : Even k
      · set g := (m + 1).gcd k
        have hgo : Odd g := Nat.odd_iff.mpr (by
          have : ¬ 2 ∣ g := fun h => (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr (h.trans (Nat.gcd_dvd_left _ _)))
          omega)
        have hgs : g < k := by
          have := Nat.le_of_dvd hkpos (Nat.gcd_dvd_right (m + 1) k)
          have := Nat.odd_iff.mp hgo; have := Nat.even_iff.mp he; omega
        have hdi : m + 1 ∣ k * (m + 1).choose k := by
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
          exact ⟨m.choose j, by simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq m j).symm⟩
        exact (dvd_gcd_mul_of_dvd_mul hdi).trans (mul_dvd_mul (hof g hgo k he hgs) dvd_rfl)
      · simp [hm_odd k (Nat.not_even_iff_odd.mp he)]
  obtain ⟨z, hz⟩ := hd
  refine ⟨z, ?_⟩
  rw [← binomial_moment]
  change ∑ k ∈ P.support, matching k * P.coeff k = _
  rw [← Finset.sum_erase_add _ _ (show 0 ∈ P.support by simp [mem_support_iff, hc]), hz, hc, Nat.choose_zero_right]
  simp [matching, Nat.add_comm]

private lemma ballot_id (n : ℕ) : 3 * (a (n + 3) : ℤ) = (involutions (n + 3) : ℤ) - involutions n := by
  have hper : ∀ k, involutions (k + 3) ≡ involutions k [MOD 3] := fun k => by
    induction k using Nat.twoStepInduction with
    | zero => decide
    | one => decide
    | more k h h' =>
      change involutions (k + 4) + (k + 4) * involutions (k + 3) ≡ involutions (k + 1) + (k + 1) * involutions k [MOD 3]
      exact h'.add ((show k + 4 ≡ k + 1 [MOD 3] by unfold Nat.ModEq; omega).mul h)
  have hsl : ∀ k, involutions k ≤ involutions (k + 1) := fun k => by
    cases k with | zero => decide | succ k => change _ ≤ involutions (k + 1) + _; omega
  have hle := (hsl n).trans ((hsl (n + 1)).trans (hsl (n + 2)))
  have hdv := (Nat.modEq_iff_dvd' hle).mp (hper n).symm
  have heq : 3 * a (n + 3) = involutions (n + 3) - involutions n := by rw [a, Nat.mul_div_cancel' hdv]
  simpa [Nat.cast_sub hle] using congrArg (Nat.cast (R := ℤ)) heq

theorem result (n : ℕ) (hn : 0 < n) : a (n + 3) ≡ 1 [MOD n] ↔ n.Coprime 6 := by
  have hcop6 : n.Coprime 6 ↔ ¬ 2 ∣ n ∧ ¬ 3 ∣ n := by
    rw [show (6 : ℕ) = 2 * 3 by decide, Nat.coprime_mul_iff_right,
      Nat.coprime_comm (m := 2), Nat.coprime_comm (m := 3),
      Nat.prime_two.coprime_iff_not_dvd, Nat.prime_three.coprime_iff_not_dvd]
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd, hcop6, Nat.cast_one]
  by_cases he : 2 ∣ n
  · have hev : ∀ k, 2 ∣ involutions (k + 2) := fun k => by
      induction k using Nat.twoStepInduction with
      | zero => decide
      | one => decide
      | more k h h' => rw [involutions]; exact dvd_add h' (dvd_mul_of_dvd_right h _)
    obtain ⟨b, hb⟩ := hev (n - 2); rw [show n - 2 + 2 = n by omega] at hb
    obtain ⟨c, hc⟩ := hev (n + 1)
    have hbal := ballot_id n
    have : (involutions n : ℤ) = 2 * b := by exact_mod_cast hb
    have : (involutions (n + 3) : ℤ) = 2 * c := by exact_mod_cast hc
    exact ⟨fun h => by have := (show (2 : ℤ) ∣ n by exact_mod_cast he).trans h; omega, fun h => (h.1 he).elim⟩
  · obtain ⟨z, hz⟩ := odd_congruence n (Nat.odd_iff.mpr (by omega))
    have hz' : (involutions n : ℤ) = 1 + n * z := by exact_mod_cast hz
    have hbal := ballot_id n
    have hst : involutions (n + 1) = involutions n + n * involutions (n - 1) := by
      cases n with | zero => omega | succ j => rfl
    have ht : involutions (n + 3) = (n + 3) * involutions (n + 1) + (n + 1) * involutions n := by
      change involutions (n + 2) + (n + 2) * involutions (n + 1) = _
      change (involutions (n + 1) + (n + 1) * involutions n) + _ = _; ring
    have hti : (involutions (n + 3) : ℤ) = (n + 3) * involutions (n + 1) + (n + 1) * involutions n := by exact_mod_cast ht
    have hsi : (involutions (n + 1) : ℤ) = involutions n + n * involutions (n - 1) := by exact_mod_cast hst
    let K : ℤ := 3 * z + 2 * involutions n + (n + 3) * involutions (n - 1)
    have heqn : 3 * ((a (n + 3) : ℤ) - 1) = n * K := by
      rw [hti, hsi] at hbal; dsimp only [K]; rw [hz'] at hbal ⊢; nlinarith only [hbal]
    have h3K : 3 ∣ n → ¬ (3 : ℤ) ∣ K := fun d ⟨j, hj⟩ => by
      obtain ⟨m, hm⟩ : (3 : ℤ) ∣ n := by exact_mod_cast d
      dsimp only [K] at hj; rw [hz', hm] at hj; ring_nf at hj; omega
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨he, fun h3 => h3K h3 ⟨w, mul_left_cancel₀ (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0) ?_⟩⟩
      rw [← heqn, hw]; ring
    · rintro ⟨_, h3⟩
      have h3K' : (3 : ℤ) ∣ K := by
        have hm : (n * K) % 3 = 0 := by omega
        rw [Int.mul_emod] at hm
        have hnm : (n : ℤ) % 3 = 1 ∨ (n : ℤ) % 3 = 2 := by omega
        refine ⟨K / 3, ?_⟩
        rcases hnm with h | h <;> (rw [h] at hm; omega)
      obtain ⟨w, hw⟩ := h3K'
      exact ⟨w, by rw [hw] at heqn; nlinarith only [heqn]⟩

end OMA.P_oeis_a238977

theorem OMA.solution : type_of% @OMA.S_oeis_a238977.main := OMA.P_oeis_a238977.result
