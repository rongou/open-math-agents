import OMAReductions.R_oeis_a217621_R1
import Mathlib

/-!
# A discriminant condition on Lucas–Lehmer zeros

For p = f(n), completing the square gives 2p + 1939 = (2n + 45)².
Handle the initial values explicitly and restrict the remaining
Lucas–Lehmer obstruction to exponents with this discriminant.
-/

namespace OMA.R_oeis_a217621_R1_H1_R1

open OMA.S_oeis_a217621

/-- The necessity direction of the Lucas–Lehmer criterion. -/
def H1 : Prop :=
  ∀ p : ℕ, 2 < p → p.Prime → (2 ^ p - 1).Prime →
    ((fun x : ℕ => (x ^ 2 + (2 ^ p - 1) - 2) % (2 ^ p - 1))^[p - 2]) 4 = 0

/-- Nonvanishing for the remaining arithmetic family. -/
def H2 : Prop :=
  ∀ p : ℕ, 435 ≤ p → p.Prime → p % 3 = 1 →
    (∃ y : ℕ, y ^ 2 = 2 * p + 1939) →
    ((fun x : ℕ => (x ^ 2 + (2 ^ p - 1) - 2) % (2 ^ p - 1))^[p - 2]) 4 ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a217621_R1.H1 := by
  intro necessity tail n hp hr hM
  by_cases small : n ≤ 3
  · interval_cases n
    · have div : 431 ∣ 2 ^ f 0 - 1 := by decide
      exact (by decide : ¬ (431 = 1 ∨ 431 = 2 ^ f 0 - 1)) (hM.eq_one_or_self_of_dvd _ div)
    · exact (by decide : f 1 % 3 ≠ 1) hr
    · exact (by decide : f 2 % 3 ≠ 1) hr
    · have nz : ((fun x : ℕ => (x ^ 2 + (2 ^ 331 - 1) - 2) % (2 ^ 331 - 1))^[331 - 2]) 4 ≠ 0 := by decide +kernel
      exact nz (necessity 331 (by decide) hp hM)
  have large : 435 ≤ f n := by
    have hn : 4 ≤ n := by omega
    unfold f
    nlinarith [Nat.mul_self_le_mul_self hn]
  have discr : (45 + 2 * n) ^ 2 = 2 * f n + 1939 := by unfold f; ring
  exact tail (f n) large hp hr ⟨_, discr⟩
    (necessity (f n) (by omega) hp hM)

end OMA.R_oeis_a217621_R1_H1_R1
