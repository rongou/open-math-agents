-- oeis-a330715.R1.H1: the recurrence for n > 9 follows from the closed form for n > 5,
-- proved here by strong induction (for n >= 10 the mod step is a subtraction).
import OMAReductions.R_oeis_a330715_R1

open OMA.S_oeis_a330715

namespace OMA.P_a330715

theorem closed : ∀ n : ℕ, 5 < n →
    8 * (a n : ℤ) = 99 - 3 * (-1 : ℤ) ^ n - 24 * (n : ℤ) + 2 * (n : ℤ) ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases (show n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ 10 ≤ n by omega) with h | h | h | h | h
    · subst h; decide
    · subst h; decide
    · subst h; decide
    · subst h; decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have h1 := ih (m + 1) (by omega) (by omega)
      have h2 := ih (m + 2) (by omega) (by omega)
      have h3 := ih (m + 3) (by omega) (by omega)
      have hm : (6 : ℤ) ≤ m := by exact_mod_cast (show 6 ≤ m by omega)
      have hx : (a (m + 3) : ℤ) = a (m + 1) + ((m : ℤ) - 4) := by
        have h8 : (8 : ℤ) * a (m + 3) = 8 * (a (m + 1) + ((m : ℤ) - 4)) := by
          push_cast at h1 h3
          linear_combination h3 - h1
        linarith
      have hs : (-1 : ℤ) ^ (m + 1) ≤ 1 := by
        rcases neg_one_pow_eq_or ℤ (m + 1) with e | e <;> rw [e] <;> norm_num
      have hy : (m : ℤ) - 4 < a (m + 1) := by
        push_cast at h1
        nlinarith [sq_nonneg ((m : ℤ) - 7)]
      have hxN : a (m + 3) = a (m + 1) + (m - 4) := by omega
      have hyN : m - 4 < a (m + 1) := by omega
      have hmod : a (m + 3) % a (m + 1) = m - 4 := by
        rw [hxN, Nat.add_mod_left, Nat.mod_eq_of_lt hyN]
      have hrec : a (m + 4) = a (m + 3) % a (m + 1) + a (m + 2) + 1 := rfl
      rw [hrec, hmod]
      have : ((m - 4 : ℕ) : ℤ) = (m : ℤ) - 4 := by omega
      push_cast [this]
      push_cast at h2
      linear_combination h2

end OMA.P_a330715

theorem OMA.solution : OMA.R_oeis_a330715_R1.H1 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have e0 := OMA.P_a330715.closed (k + 4) (by omega)
  have e1 := OMA.P_a330715.closed (k + 3) (by omega)
  have e3 := OMA.P_a330715.closed (k + 1) (by omega)
  have e4 := OMA.P_a330715.closed k (by omega)
  simp only [show k + 4 - 1 = k + 3 by omega, show k + 4 - 3 = k + 1 by omega,
    show k + 4 - 4 = k by omega]
  push_cast at e0 e1 e3 e4
  have h8 : (8 : ℤ) * a (k + 4) = 8 * (2 * (a (k + 3) : ℤ) - 2 * a (k + 1) + a k) := by
    linear_combination e0 - 2 * e1 + 2 * e3 - e4
  linarith
