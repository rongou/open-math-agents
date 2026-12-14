import OMAStatements.S_oeis_a192747

def OMA.u : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n+1 => ((u n).1 + (u n).2, (u n).1 + 3*n+5)

open Polynomial OMA OMA.S_oeis_a192747 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192747.main := by
  have A (n : ℕ) : a (n+1) = (u n).1 ∧ (p n %ₘ (X ^ 2 - X - 1)).coeff 0 = (u n).2 := by
    have ⟨s, hs⟩ : ∃ s, p n = C (u n).1 * X + C (u n).2 + (X^2-X-1)*s := by
      induction n with
      | zero => exact ⟨0, by simp [p, u]⟩
      | succ n ih =>
        obtain ⟨s, hs⟩ := ih
        exact ⟨X*s + C (u n).1, by simp [p, u, hs]; ring⟩
    rw [a, Nat.add_sub_cancel,
      (div_modByMonic_unique s _ (by monicity!) ⟨hs.symm,
        degree_linear_lt.trans_eq (Eq.symm (by compute_degree!))⟩).2]
    simp [-eq_intCast, coeff_C]
  constructor
  · let X : PowerSeries ℚ := PowerSeries.X
    rw [mul_comm X, mul_assoc, show (X * ((X ^ 2 +
      X - 1) * (X - 1) ^ 2)) = X^5 -
      X^4 - 2*X^3 + 3*X^2 - X by ring]
    ext (_ | _ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, ← mul_assoc, X, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_X, PowerSeries.coeff_mul_C, ← map_ofNat (PowerSeries.C : ℚ →+* _),
      (A _).1, u] <;> ring
  · intro n
    simp [(A _).1, (A _).2, u]

