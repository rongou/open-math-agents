import OMAStatements.S_oeis_a193229
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

open Finset OMA.S_oeis_a193229

private theorem R1 (n : ℕ) : a193229 (n + 1) 0 = a193229 (n + 1) 1 := by
  simp [a193229]

private theorem R2 (n k : ℕ) (hk : k ≤ n) :
    a193229 (n + 1) (k + 1) = a193229 (n + 1) (k + 2) + (k + 1) * a193229 n k := by
  have h : ∀ i, (if k + 1 ≤ i + 1 then (i + 1) * a193229 n i else 0) =
      (if k + 2 ≤ i + 1 then (i + 1) * a193229 n i else 0) +
        (if i = k then (i + 1) * a193229 n i else 0) := by
    intro i
    split_ifs <;> simp_all <;> omega
  rw [a193229, a193229, sum_congr rfl fun i _ => h i, sum_add_distrib, sum_ite_eq',
    if_pos (mem_range.2 (by omega))]

private theorem R3 (n : ℕ) : a193229 (n + 1) (n + 2) = 0 := by
  rw [a193229]
  exact sum_eq_zero fun i hi => if_neg (by simp at hi; omega)

private theorem L : ∀ n j k : ℕ, k + j = n →
    2 ^ j * j.factorial * a193229 n k = (n + j).factorial := by
  intro n
  induction n with
  | zero =>
    intro j k hk
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ j = 0 := by omega
    rfl
  | succ n ih =>
    intro j
    induction j with
    | zero =>
      intro k hk
      obtain rfl : k = n + 1 := by omega
      simpa [R2 n n le_rfl, R3, Nat.factorial_succ] using ih 0 n (by omega)
    | succ j ihj =>
      intro k hk
      cases k with
      | zero =>
        rw [R1, show n + 1 + (j + 1) = n + 1 + j + 1 by omega, Nat.factorial_succ (n + 1 + j),
          ← ihj 1 (by omega), show n + 1 + j + 1 = 2 * (j + 1) by omega, pow_succ,
          Nat.factorial_succ]
        ring
      | succ k =>
        rw [R2 n k (by omega), show n + 1 + (j + 1) = n + 1 + j + 1 by omega,
          Nat.factorial_succ (n + 1 + j), show n + 1 + j + 1 = 2 * (j + 1) + (k + 1) by omega,
          add_mul (2 * (j + 1))]
        nth_rw 1 [← ihj (k + 2) (by omega)]
        rw [show n + 1 + j = n + (j + 1) by omega, ← ih (j + 1) k (by omega), pow_succ,
          Nat.factorial_succ]
        ring

theorem OMA.solution : type_of% @OMA.S_oeis_a193229.main := fun n k hk => by
  rw [L n (n - k) k (by omega), show 2 * n - k = n + (n - k) by omega]
