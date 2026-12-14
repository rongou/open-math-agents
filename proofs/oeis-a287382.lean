import OMAStatements.S_oeis_a287382
import Mathlib

open OMA.S_oeis_a287382

namespace OMA.P_oeis_a287382

/-- The six words every iterate is built from. Each ends with `00`, so the mapping never reads
across the end of one of them. -/
def W : Fin 6 → List Bool
  | 0 => [false, false]
  | 1 => [true, false, false, false]
  | 2 => [true, true, false, false, false]
  | 3 => [true, false, false, true, true, false, false, false]
  | 4 => [true, false, true, false, false, true, true, false, false, false]
  | 5 => [true, false, false, true, false, true, false, false, true, true, false, false, false]

/-- The mapping sends each of the six words to a product of them. -/
def φ : Fin 6 → List (Fin 6)
  | 0 => [1]
  | 1 => [0, 2]
  | 2 => [3]
  | 3 => [0, 4]
  | 4 => [0, 5]
  | 5 => [0, 1, 5]

def R : List (Fin 6) → List Bool
  | [] => []
  | k :: r => W k ++ R r

theorem step_R (bs : List (Fin 6)) : step (R bs) = R (bs.flatMap φ) := by
  induction bs with
  | nil => simp [R, step]
  | cons k r ih => fin_cases k <;> simp [R, W, φ, step, ih]

set_option maxRecDepth 8000 in
/-- The lengths of the six words satisfy the recurrence under the substitution. -/
theorem len_rec (bs : List (Fin 6)) :
    (R ((((((bs.flatMap φ).flatMap φ).flatMap φ).flatMap φ).flatMap φ).flatMap φ)).length +
        (R (((bs.flatMap φ).flatMap φ).flatMap φ)).length =
      (R (((((bs.flatMap φ).flatMap φ).flatMap φ).flatMap φ).flatMap φ)).length +
        (R ((((bs.flatMap φ).flatMap φ).flatMap φ).flatMap φ)).length +
        (R ((bs.flatMap φ).flatMap φ)).length + (R (bs.flatMap φ)).length := by
  induction bs with
  | nil => simp [R]
  | cons k r ih => fin_cases k <;> simp [R, W, φ] <;> omega

def B : ℕ → List (Fin 6)
  | 0 => [0]
  | n + 1 => (B n).flatMap φ

theorem w_eq : ∀ n, w n = R (B n)
  | 0 => by simp [w, B, R, W]
  | n + 1 => by rw [w, w_eq n, step_R, B]

theorem L : ∀ n, ((w n).length : ℤ) = A287525 n
  | 0 | 1 | 2 | 3 | 4 | 5 => by simp [w_eq, B, R, W, φ, A287525]
  | n + 6 => by
    have h := len_rec (B n)
    rw [A287525, ← L (n + 5), ← L (n + 4), ← L (n + 3), ← L (n + 2), ← L (n + 1)]
    simp only [w_eq, B] at *
    omega

end OMA.P_oeis_a287382

theorem OMA.solution : type_of% @OMA.S_oeis_a287382.main := OMA.P_oeis_a287382.L
