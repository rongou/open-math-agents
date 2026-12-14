-- oeis-a133710.R1: unfolding T gives a(m) = C(m+6,6) - 6 C(m+2,2) + 11, a degree-6 polynomial in m; the order-7
-- recurrence / (1-x)^7 g.f. follow (7th difference vanishes).
import OMAReductions.R_oeis_a133710_R1
import Mathlib

open OMA.S_oeis_a133710

namespace OMA.P_a133710

theorem T1 (m : ℕ) : T m 1 = 1 := by
  rw [T]; simp

theorem T2 (m : ℕ) : T m 2 = ((m + 2).choose 2 : ℤ) - 3 := by
  rw [T]
  simp [Finset.sum_range_succ, Fin.sum_univ_two, T1, Nat.stirlingSecond]
  rw [show 4 + m - 2 = m + 2 by omega, Nat.choose_symm_add]
  ring

theorem T3 (m : ℕ) : T m 3 = ((m + 6).choose 6 : ℤ) - 6 * ((m + 2).choose 2 : ℤ) + 11 := by
  rw [T]
  simp [Finset.sum_range_succ, Fin.sum_univ_three, T1, T2, Nat.stirlingSecond]
  rw [show 8 + m - 2 = m + 6 by omega, show 4 + m - 2 = m + 2 by omega, Nat.choose_symm_add,
    Nat.choose_symm_add]
  ring

theorem c6 (m : ℕ) : 720 * ((m + 6).choose 6 : ℤ) = (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (m + 6) 6
  simp [Nat.descFactorial_succ, Nat.factorial] at h
  have h' := congrArg (fun x : ℕ => (x : ℤ)) h
  push_cast at h'
  linarith

theorem c2 (m : ℕ) : 2 * ((m + 2).choose 2 : ℤ) = (m + 1) * (m + 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (m + 2) 2
  simp [Nat.descFactorial_succ, Nat.factorial] at h
  have h' := congrArg (fun x : ℕ => (x : ℤ)) h
  push_cast at h'
  linarith

theorem ac (m : ℕ) : 720 * a m = (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) -
    2160 * ((m : ℤ) + 1) * (m + 2) + 7920 := by
  unfold a; rw [T3]; linear_combination c6 m - 2160 * c2 m

end OMA.P_a133710

theorem OMA.solution : OMA.R_oeis_a133710_R1.H1 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
  rw [show k + 8 - 1 = k + 7 by omega, show k + 8 - 2 = k + 6 by omega, show k + 8 - 3 = k + 5 by omega,
    show k + 8 - 4 = k + 4 by omega, show k + 8 - 5 = k + 3 by omega, show k + 8 - 6 = k + 2 by omega,
    show k + 8 - 7 = k + 1 by omega]
  have e0 := OMA.P_a133710.ac (k + 8)
  have e1 := OMA.P_a133710.ac (k + 7)
  have e2 := OMA.P_a133710.ac (k + 6)
  have e3 := OMA.P_a133710.ac (k + 5)
  have e4 := OMA.P_a133710.ac (k + 4)
  have e5 := OMA.P_a133710.ac (k + 3)
  have e6 := OMA.P_a133710.ac (k + 2)
  have e7 := OMA.P_a133710.ac (k + 1)
  push_cast at e0 e1 e2 e3 e4 e5 e6 e7
  have : 720 * a (k + 8) = 720 * (7 * a (k + 7) - 21 * a (k + 6) + 35 * a (k + 5) - 35 * a (k + 4) +
      21 * a (k + 3) - 7 * a (k + 2) + a (k + 1)) := by
    linear_combination e0 - 7 * e1 + 21 * e2 - 35 * e3 + 35 * e4 - 21 * e5 + 7 * e6 - e7
  linarith
