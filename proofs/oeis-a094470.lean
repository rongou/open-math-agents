import OMAStatements.S_oeis_a094470

namespace TotientCounterexample
open OMA.S_oeis_a094470 ArithmeticFunction Finset
def k : ℕ := 2^2 * 5^7 * 7^1 * 443^1 * 50344799^1
theorem c₁ : (2^2).Coprime (5^7) := by decide
theorem c₂ : (2^2*5^7).Coprime (7^1) := by decide
theorem c₃ : (2^2*5^7*7^1).Coprime (443^1) := by decide
theorem c₄ : (2^2*5^7*7^1*443^1).Coprime (50344799^1) := by decide
theorem totient_value : k.totient = 16689300537000000 := by
  rw [k, Nat.totient_mul c₄, Nat.totient_mul c₃, Nat.totient_mul c₂, Nat.totient_mul c₁,
    Nat.totient_prime_pow Nat.prime_two (by decide), Nat.totient_prime_pow Nat.prime_five (by decide),
    Nat.totient_prime_pow (by decide : Nat.Prime 7) (by decide),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 443) (by decide), Nat.totient_prime_pow (by norm_num : Nat.Prime 50344799) (by decide)]
  decide
def geometric (q e : ℕ) : ℕ := ∑ i ∈ range (e+1), q^i
theorem power_sum (m : ℕ) : sigmaPow m k =
    geometric (2^m) 2 * geometric (5^m) 7 * geometric (7^m) 1 *
    geometric (443^m) 1 * geometric (50344799^m) 1 := by
  change sigma m k = _
  rw [k, isMultiplicative_sigma.map_mul_of_coprime c₄,
    isMultiplicative_sigma.map_mul_of_coprime c₃, isMultiplicative_sigma.map_mul_of_coprime c₂,
    isMultiplicative_sigma.map_mul_of_coprime c₁, sigma_apply_prime_pow Nat.prime_two,
    sigma_apply_prime_pow Nat.prime_five, sigma_apply_prime_pow (by decide : Nat.Prime 7),
    sigma_apply_prime_pow (by norm_num : Nat.Prime 443), sigma_apply_prime_pow (by norm_num : Nat.Prime 50344799)]
  simp only [geometric, ← pow_mul, Nat.mul_comm m]
end TotientCounterexample
open OMA.S_oeis_a094470 TotientCounterexample
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a094470.main) := fun h => by
  have := h 1 k (by decide) (by rw [totient_value, power_sum]; decide)
  rw [totient_value, power_sum] at this; revert this; decide
