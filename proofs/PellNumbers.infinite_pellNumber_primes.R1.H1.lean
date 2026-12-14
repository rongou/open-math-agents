import OMAReductions.R_PellNumbers_infinite_pellNumber_primes_R1
import Mathlib

-- Descent: (x, y) goes to the smaller solution (3x - 4y, 3y - 2x); by strong induction y = P(2k+1) and x = P(2k) + P(2k+1).

namespace OMA.P_PellR1H1

theorem pell_succ_succ (n : ℕ) :
    PellNumbers.pellNumber (n + 2) = 2 * PellNumbers.pellNumber (n + 1) + PellNumbers.pellNumber n :=
  rfl

theorem key : ∀ y x : ℕ, x ^ 2 + 1 = 2 * y ^ 2 →
    ∃ k : ℕ, y = PellNumbers.pellNumber (2 * k + 1) ∧
      x = PellNumbers.pellNumber (2 * k) + PellNumbers.pellNumber (2 * k + 1) := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
  intro x h
  rcases Nat.lt_or_ge y 3 with hy | hy
  · interval_cases y
    · omega
    · refine ⟨0, rfl, ?_⟩
      have hx : x ≤ 1 := by nlinarith
      interval_cases x <;> simp_all [PellNumbers.pellNumber]
    · exfalso
      have hx : x ≤ 3 := by nlinarith
      interval_cases x <;> omega
  · have h1 : 4 * y ≤ 3 * x := by nlinarith
    have h2 : 2 * x < 3 * y := by nlinarith
    have h3 : y < x := by nlinarith
    have hlt : 3 * y - 2 * x < y := by omega
    have hsol : (3 * x - 4 * y) ^ 2 + 1 = 2 * (3 * y - 2 * x) ^ 2 := by
      have hz : ((x : ℤ)) ^ 2 + 1 = 2 * (y : ℤ) ^ 2 := by exact_mod_cast h
      have : (((3 * x - 4 * y : ℕ) : ℤ)) ^ 2 + 1 = 2 * (((3 * y - 2 * x : ℕ) : ℤ)) ^ 2 := by
        push_cast [Nat.cast_sub h1, Nat.cast_sub h2.le]
        linear_combination hz
      exact_mod_cast this
    obtain ⟨k, hk1, hk2⟩ := ih _ hlt _ hsol
    have p2 : PellNumbers.pellNumber (2 * k + 2) =
        2 * PellNumbers.pellNumber (2 * k + 1) + PellNumbers.pellNumber (2 * k) := pell_succ_succ _
    have p3 : PellNumbers.pellNumber (2 * k + 3) =
        2 * PellNumbers.pellNumber (2 * k + 2) + PellNumbers.pellNumber (2 * k + 1) := pell_succ_succ _
    refine ⟨k + 1, ?_, ?_⟩
    · show y = PellNumbers.pellNumber (2 * k + 3)
      rw [p3, p2]
      omega
    · show x = PellNumbers.pellNumber (2 * k + 2) + PellNumbers.pellNumber (2 * k + 3)
      rw [p3, p2]
      omega

theorem h1 : OMA.R_PellNumbers_infinite_pellNumber_primes_R1.H1 := by
  intro x y h
  obtain ⟨k, hk, _⟩ := key y x h
  exact ⟨2 * k + 1, hk.symm⟩

end OMA.P_PellR1H1

theorem OMA.solution : OMA.R_PellNumbers_infinite_pellNumber_primes_R1.H1 := OMA.P_PellR1H1.h1
