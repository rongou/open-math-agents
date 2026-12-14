import OMAReductions.R_oeis_a217494_R1
import Mathlib

/-!
# A discriminant condition on Lucas–Lehmer zeros

For p = f(n), completing the square gives 2p + 259 = (2n + 17)².
Handle the initial values explicitly and restrict the remaining
Lucas–Lehmer obstruction to exponents with this discriminant.
-/

namespace OMA.R_oeis_a217494_R1_H1_R1

open OMA.S_oeis_a217494

/-- The necessity direction of the Lucas–Lehmer criterion. -/
def H1 : Prop :=
  ∀ p : ℕ, 2 < p → p.Prime → (2 ^ p - 1).Prime →
    ((fun x : ℕ => (x ^ 2 + (2 ^ p - 1) - 2) % (2 ^ p - 1))^[p - 2]) 4 = 0

/-- Nonvanishing for the remaining arithmetic family. -/
def H2 : Prop :=
  ∀ p : ℕ, 975 ≤ p → p.Prime → p % 3 = 1 →
    (∃ y : ℕ, y ^ 2 = 2 * p + 259) →
    ((fun x : ℕ => (x ^ 2 + (2 ^ p - 1) - 2) % (2 ^ p - 1))^[p - 2]) 4 ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a217494_R1.H1 := by
  intro necessity tail n hp hr hM
  by_cases small : n ≤ 14
  · interval_cases n
    · exact (by decide : f 0 % 3 ≠ 1) hr
    · exact (by decide : f 1 % 3 ≠ 1) hr
    · exact (by norm_num [f] : ¬ (f 2).Prime) hp
    · exact (by decide : f 3 % 3 ≠ 1) hr
    · exact (by decide : f 4 % 3 ≠ 1) hr
    · exact (by norm_num [f] : ¬ (f 5).Prime) hp
    · exact (by decide : f 6 % 3 ≠ 1) hr
    · exact (by decide : f 7 % 3 ≠ 1) hr
    · exact (by norm_num [f] : ¬ (f 8).Prime) hp
    · exact (by decide : f 9 % 3 ≠ 1) hr
    · exact (by decide : f 10 % 3 ≠ 1) hr
    · have nz : ((fun x : ℕ => (x ^ 2 + (2 ^ f 11 - 1) - 2) % (2 ^ f 11 - 1))^[f 11 - 2]) 4 ≠ 0 := by decide +kernel
      exact nz (necessity (f 11) (by decide) hp hM)
    · exact (by decide : f 12 % 3 ≠ 1) hr
    · exact (by decide : f 13 % 3 ≠ 1) hr
    · have div : 8831 ∣ 2 ^ f 14 - 1 := by decide +kernel
      exact (by decide +kernel : ¬ (8831 = 1 ∨ 8831 = 2 ^ f 14 - 1)) (hM.eq_one_or_self_of_dvd _ div)
  have large : 975 ≤ f n := by
    have hn : 15 ≤ n := by omega
    unfold f
    nlinarith [Nat.mul_self_le_mul_self hn]
  have discr : (17 + 2 * n) ^ 2 = 2 * f n + 259 := by unfold f; ring
  exact tail (f n) large hp hr ⟨_, discr⟩
    (necessity (f n) (by omega) hp hM)

end OMA.R_oeis_a217494_R1_H1_R1
