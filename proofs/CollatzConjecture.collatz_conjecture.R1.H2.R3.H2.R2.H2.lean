import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R2

-- Step CollatzConjecture.collatz_conjecture.R1.H2.R3.H2.R2.H2
-- Credit: @shingokmg
-- Method: a fuelled Boolean orbit walker, proved sound, evaluated by the kernel for 1 < n < 18000.

open CollatzConjecture

namespace OMA.P_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R2_H2

def desc (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | x, f + 1 => decide (x < n) || desc n (collatzStep x) f

lemma desc_sound (n : ℕ) : ∀ f x, desc n x f = true → ∃ i, collatzStep^[i] x < n
  | 0, x, h => by simp [desc] at h
  | f + 1, x, h => by
    simp only [desc, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨i, hi⟩ := desc_sound n f _ h
      exact ⟨i + 1, by rw [Function.iterate_succ_apply]; exact hi⟩

def goFrom : ℕ → ℕ → Bool
  | _, 0 => true
  | a, k + 1 => desc a a 300 && goFrom (a + 1) k

lemma goFrom_sound : ∀ k a, goFrom a k = true → ∀ r, a ≤ r → r < a + k → desc r r 300 = true
  | 0, a, _, r, h1, h2 => by omega
  | k + 1, a, h, r, h1, h2 => by
    simp only [goFrom, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact h.1
    · exact goFrom_sound k (a + 1) h.2 r (by omega) (by omega)

set_option maxRecDepth 100000 in
lemma c0 : goFrom 2 9000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c1 : goFrom 9002 8998 = true := by decide +kernel

end OMA.P_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R2_H2

open OMA.P_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R2_H2 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R2.H2 := by
  intro n h1 h2
  have h : desc n n 300 = true := by
    rcases (show n < 9002 ∨ 9002 ≤ n by omega) with h | h
    · exact goFrom_sound _ _ c0 n (by omega) (by omega)
    · exact goFrom_sound _ _ c1 n (by omega) (by omega)
  exact desc_sound n _ _ h
