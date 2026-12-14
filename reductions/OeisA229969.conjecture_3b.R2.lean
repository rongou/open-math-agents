import FormalConjectures.OEIS.«229969»

-- Reduction OeisA229969.conjecture_3b.R2 of Ways to write $n = x + y + z$ with six linear and quadratic forms prime — conjecture 3b
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The witness (x, y, z) = (1, 1, n - 2) works whenever 2n - 3 is prime, because then
-- 2z + 1 = 2xyz + 1 = 2n - 3. This case (which contains n = 3) is proved here.
-- Since 3 ∣ 2n - 3 exactly when 3 ∣ n, the witness never works for n > 3 with 3 ∣ n (H1).
-- H2 is the remaining case: 3 ∤ n and 2n - 3 composite.

namespace OMA.R_OeisA229969_conjecture_3b_R2

/-- Multiples of 3 (here the witness (1, 1, n - 2) always fails). -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → 3 ∣ n →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime

/-- Non-multiples of 3 with 2n - 3 composite. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → ¬ 3 ∣ n → ¬ (2 * n - 3).Prime →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime

theorem main : H1 → H2 → type_of% @OeisA229969.conjecture_3b := by
  intro h1 h2 n hn
  by_cases hp : (2 * n - 3).Prime
  · refine ⟨1, 1, n - 2, by norm_num, by norm_num, by omega, by omega, by simp,
      by norm_num, by norm_num, ?_, ?_⟩
    · have : 2 * (n - 2) + 1 = 2 * n - 3 := by omega
      rw [this]; exact hp
    · have : 2 * 1 * 1 * (n - 2) + 1 = 2 * n - 3 := by omega
      rw [this]; exact hp
  · by_cases h3 : 3 ∣ n
    · have hn3 : 3 < n := by
        rcases Nat.lt_or_ge 3 n with h | h
        · exact h
        · exfalso
          have : n = 3 := by omega
          subst this
          exact hp (by norm_num)
      exact h1 n hn3 h3
    · exact h2 n hn h3 hp

end OMA.R_OeisA229969_conjecture_3b_R2
