-- oeis-a122047.R1.H1: a(n+5) - a(n) = (n+4)(n+5)/2 exactly (30 divides f(n+5) - f(n) = 15(n+4)(n+5)),
-- so the order-8 recurrence (1-x)^3 (1-x^5) is a third difference of a quadratic.
import OMAReductions.R_oeis_a122047_R1
import Mathlib

open OMA.S_oeis_a122047

namespace OMA.P_a122047

theorem step5 (n : ℕ) : ∃ k : ℤ, a (n + 5) = a n + k ∧ 2 * k = ((n : ℤ) + 4) * ((n : ℤ) + 5) := by
  obtain ⟨k, hk⟩ : Even ((n + 4) * (n + 4 + 1)) := Nat.even_mul_succ_self (n + 4)
  refine ⟨(k : ℤ), ?_, ?_⟩
  · have hk' : ((n : ℤ) + 4) * ((n : ℤ) + 5) = 2 * (k : ℤ) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) hk
      push_cast at this; linarith
    unfold a
    have hF : ((n + 5 : ℕ) : ℤ) ^ 3 + 6 * ((n + 5 : ℕ) : ℤ) ^ 2 + 5 * ((n + 5 : ℕ) : ℤ) =
        ((n : ℤ) ^ 3 + 6 * (n : ℤ) ^ 2 + 5 * (n : ℤ)) + 30 * (k : ℤ) := by
      push_cast; linear_combination 15 * hk'
    rw [hF, Int.add_mul_ediv_left _ _ (by norm_num)]
  · have := congrArg (fun x : ℕ => (x : ℤ)) hk
    push_cast at this; linarith

theorem rec8 (n : ℕ) (hn : 8 ≤ n) : a n = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) + a (n - 5) - 3 * a (n - 6) +
    3 * a (n - 7) - a (n - 8) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  simp only [show m + 8 - 1 = m + 2 + 5 by omega, show m + 8 - 2 = m + 1 + 5 by omega,
    show m + 8 - 3 = m + 5 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega,
    show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega, show m + 8 = m + 3 + 5 by omega]
  obtain ⟨k3, e3, h3⟩ := step5 (m + 3)
  obtain ⟨k2, e2, h2⟩ := step5 (m + 2)
  obtain ⟨k1, e1, h1⟩ := step5 (m + 1)
  obtain ⟨k0, e0, h0⟩ := step5 m
  rw [show m + 5 = m + 0 + 5 by omega, Nat.add_zero] at e0
  rw [e3, e2, e1, e0]
  push_cast at h3 h2 h1 h0
  have : 2 * (k3 - 3 * k2 + 3 * k1 - k0) = 0 := by linear_combination h3 - 3 * h2 + 3 * h1 - h0
  linarith

end OMA.P_a122047

theorem OMA.solution : OMA.R_oeis_a122047_R1.H1 := OMA.P_a122047.rec8
