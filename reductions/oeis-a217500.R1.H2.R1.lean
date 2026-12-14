import OMAReductions.R_oeis_a217500_R1
import Mathlib

/-!
# A discriminant condition on Lucas–Lehmer zeros

For p = f(n), completing the square gives 2p + 1299 = (2n + 37)².
Handle the initial values explicitly and restrict the remaining
Lucas–Lehmer obstruction to exponents with this discriminant.
-/

namespace OMA.R_oeis_a217500_R1_H2_R1

open OMA.S_oeis_a217500

/-- The necessity direction of the Lucas–Lehmer criterion. -/
def H1 : Prop :=
  ∀ p : ℕ, 2 < p → p.Prime → (2 ^ p - 1).Prime →
    ((fun x : ℕ => (x ^ 2 + (2 ^ p - 1) - 2) % (2 ^ p - 1))^[p - 2]) 4 = 0

/-- Nonvanishing for the remaining arithmetic family. -/
def H2 : Prop :=
  ∀ p : ℕ, 2015 ≤ p → p.Prime → p % 3 = 2 → ¬ (2 * p + 1).Prime →
    (∃ y : ℕ, y ^ 2 = 2 * p + 1299) →
    ((fun x : ℕ => (x ^ 2 + (2 ^ p - 1) - 2) % (2 ^ p - 1))^[p - 2]) 4 ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a217500_R1.H2 := by
  intro necessity tail n hp hr hq hM
  by_cases small : n ≤ 17
  · interval_cases n
    · exact (by norm_num [f] : ¬ (f 0).Prime) hp
    · exact (by decide : f 1 % 3 ≠ 2) hr
    · exact hq (by norm_num [f])
    · exact (by norm_num [f] : ¬ (f 3).Prime) hp
    · exact (by decide : f 4 % 3 ≠ 2) hr
    · exact (by norm_num [f] : ¬ (f 5).Prime) hp
    · exact (by norm_num [f] : ¬ (f 6).Prime) hp
    · exact (by decide : f 7 % 3 ≠ 2) hr
    · exact (by norm_num [f] : ¬ (f 8).Prime) hp
    · have div : 8258911 ∣ 2 ^ f 9 - 1 := by decide +kernel
      exact (by decide +kernel : ¬ (8258911 = 1 ∨ 8258911 = 2 ^ f 9 - 1)) (hM.eq_one_or_self_of_dvd _ div)
    · exact (by decide : f 10 % 3 ≠ 2) hr
    · have div : 87281 ∣ 2 ^ f 11 - 1 := by decide +kernel
      exact (by decide +kernel : ¬ (87281 = 1 ∨ 87281 = 2 ^ f 11 - 1)) (hM.eq_one_or_self_of_dvd _ div)
    · exact (by norm_num [f] : ¬ (f 12).Prime) hp
    · exact (by decide : f 13 % 3 ≠ 2) hr
    · exact (by norm_num [f] : ¬ (f 14).Prime) hp
    · exact (by norm_num [f] : ¬ (f 15).Prime) hp
    · exact (by decide : f 16 % 3 ≠ 2) hr
    · have div : 14969 ∣ 2 ^ f 17 - 1 := by decide +kernel
      exact (by decide +kernel : ¬ (14969 = 1 ∨ 14969 = 2 ^ f 17 - 1)) (hM.eq_one_or_self_of_dvd _ div)
  have large : 2015 ≤ f n := by
    have hn : 18 ≤ n := by omega
    unfold f
    nlinarith [Nat.mul_self_le_mul_self hn]
  have discr : (37 + 2 * n) ^ 2 = 2 * f n + 1299 := by unfold f; ring
  exact tail (f n) large hp hr hq ⟨_, discr⟩
    (necessity (f n) (by omega) hp hM)

end OMA.R_oeis_a217500_R1_H2_R1
