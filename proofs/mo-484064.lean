import OMAStatements.S_mo_484064
import Mathlib

-- Every prime q dividing 2^p - 1 has 2 of multiplicative order exactly p mod q, so
-- p divides q - 1 and q >= p + 1. Hence (p+1)^Omega <= 2^p - 1 < 2^p; taking logs,
-- Omega * log p <= p * log 2 <= p.

theorem OMA.solution : type_of% @OMA.S_mo_484064.main := by
  intro p hp
  have hp2 : 2 ≤ p := hp.two_le
  have hpos : 0 < 2 ^ p - 1 := by
    have : 2 ^ 1 < 2 ^ p := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hA : ∀ q ∈ (2 ^ p - 1).primeFactorsList, p + 1 ≤ q := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList hq
    have hqd : q ∣ 2 ^ p - 1 := Nat.dvd_of_mem_primeFactorsList hq
    haveI : Fact q.Prime := ⟨hqp⟩
    have h1 : ((2 : ZMod q)) ^ p = 1 := by
      have h0 : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqd
      rw [Nat.cast_sub (by omega)] at h0
      push_cast at h0
      exact sub_eq_zero.mp h0
    have h2 : orderOf (2 : ZMod q) ∣ p := orderOf_dvd_of_pow_eq_one h1
    have h3 : orderOf (2 : ZMod q) ≠ 1 := by
      intro h
      rw [orderOf_eq_one_iff] at h
      have h4 : ((1 : ℕ) : ZMod q) = 0 := by
        push_cast
        linear_combination h
      rw [ZMod.natCast_eq_zero_iff] at h4
      exact hqp.one_lt.ne' (Nat.dvd_one.mp h4)
    have h5 : orderOf (2 : ZMod q) = p := by
      rcases (Nat.dvd_prime hp).mp h2 with h | h
      · exact absurd h h3
      · exact h
    have h6 : (2 : ZMod q) ≠ 0 := by
      intro h
      rw [h, zero_pow hp.ne_zero] at h1
      exact zero_ne_one h1
    have h7 := ZMod.orderOf_dvd_card_sub_one h6
    rw [h5] at h7
    have := Nat.le_of_dvd (by have := hqp.two_le; omega) h7
    have := hqp.two_le
    omega
  have hB : (p + 1) ^ (ArithmeticFunction.cardFactors (2 ^ p - 1)) ≤ 2 ^ p := by
    have h := List.pow_card_le_prod (2 ^ p - 1).primeFactorsList (p + 1) hA
    rw [Nat.prod_primeFactorsList hpos.ne'] at h
    rw [ArithmeticFunction.cardFactors_apply]
    omega
  set k := ArithmeticFunction.cardFactors (2 ^ p - 1) with hk
  have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  rw [le_div_iff₀ hlogp]
  have hBr : ((p : ℝ) + 1) ^ k ≤ 2 ^ p := by exact_mod_cast hB
  have h8 : Real.log (((p : ℝ) + 1) ^ k) ≤ Real.log (2 ^ p) :=
    Real.log_le_log (by positivity) hBr
  rw [Real.log_pow, Real.log_pow] at h8
  have h9 : Real.log p ≤ Real.log ((p : ℝ) + 1) :=
    Real.log_le_log (by exact_mod_cast hp.pos) (by linarith)
  have h10 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  nlinarith [mul_le_mul_of_nonneg_left h9 hk0, mul_le_mul_of_nonneg_left h10 hp0]
