import OMAStatements.S_oeis_a192744
import Mathlib

def OMA.u : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n+1 => ((u n).1 + (u n).2, (u n).1 + (n+1).factorial)

open Polynomial OMA OMA.S_oeis_a192744 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192744.main := by
  have A n : a n = (u n).2 := by
    have ⟨s, hs⟩ : ∃ s, p n = (X^2-X-1)*s + (C (u n).2 + C (u n).1 * X) := by
      induction n with
      | zero => exact ⟨0, by simp [p, u]⟩
      | succ n ih =>
        obtain ⟨s, hs⟩ := ih
        exact ⟨X*s + C (u n).1, by simp [p, u, hs]; ring⟩
    have hmod : p n %ₘ (X^2-X-1) = C (u n).2 + C (u n).1 * X :=
      (div_modByMonic_unique s _ (by monicity!) ⟨by rw [hs]; ring, by
        rw [show (X^2-X-1 : ℤ[X]).degree = 2 by compute_degree!]; compute_degree!⟩).2
    rw [a, hmod]
    simp
  constructor <;> intro n hn <;> obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn <;>
    simp [A, u, Nat.factorial_succ] <;> ring
