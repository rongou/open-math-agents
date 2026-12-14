import OMAReductions.R_CollatzConjecture_collatz_conjecture_R5

/- Collatz convergence for starts congruent to one modulo four follows from
convergence for starts congruent to 7, 11, or 15 modulo 16. -/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R5_H1_R1

open CollatzConjecture

private lemma iterate_three (k : ℕ) : collatzStep^[3] (4 * k + 1) = 3 * k + 1 := by
  have first : collatzStep (4 * k + 1) = 12 * k + 4 := by
    rw [collatzStep, if_neg (by rw [Nat.even_iff]; omega)]
    omega
  have second : collatzStep (12 * k + 4) = 6 * k + 2 := by
    rw [collatzStep, if_pos (Nat.even_iff.mpr (by omega))]
    omega
  have third : collatzStep (6 * k + 2) = 3 * k + 1 := by
    rw [collatzStep, if_pos (Nat.even_iff.mpr (by omega))]
    omega
  change collatzStep (collatzStep (collatzStep (4 * k + 1))) = 3 * k + 1
  rw [first, second, third]

private lemma iterate_six (k : ℕ) : collatzStep^[6] (16 * k + 3) = 9 * k + 2 := by
  have first : collatzStep (16 * k + 3) = 48 * k + 10 := by
    rw [collatzStep, if_neg (by rw [Nat.even_iff]; omega)]
    omega
  have second : collatzStep (48 * k + 10) = 24 * k + 5 := by
    rw [collatzStep, if_pos (Nat.even_iff.mpr (by omega))]
    omega
  have third : collatzStep (24 * k + 5) = 72 * k + 16 := by
    rw [collatzStep, if_neg (by rw [Nat.even_iff]; omega)]
    omega
  have fourth : collatzStep (72 * k + 16) = 36 * k + 8 := by
    rw [collatzStep, if_pos (Nat.even_iff.mpr (by omega))]
    omega
  have fifth : collatzStep (36 * k + 8) = 18 * k + 4 := by
    rw [collatzStep, if_pos (Nat.even_iff.mpr (by omega))]
    omega
  have sixth : collatzStep (18 * k + 4) = 9 * k + 2 := by
    rw [collatzStep, if_pos (Nat.even_iff.mpr (by omega))]
    omega
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply,
    first, second, third, fourth, fifth, sixth]

def H1 : Prop :=
  ∀ k : ℕ, ∃ t : ℕ, collatzStep^[t] (16 * k + 7) = 1

def H2 : Prop :=
  ∀ k : ℕ, ∃ t : ℕ, collatzStep^[t] (16 * k + 11) = 1

def H3 : Prop :=
  ∀ k : ℕ, ∃ t : ℕ, collatzStep^[t] (16 * k + 15) = 1

theorem main : H1 → H2 → H3 → OMA.R_CollatzConjecture_collatz_conjecture_R5.H1 := by
  intro h1 h2 h3
  have reaches_one : ∀ n : ℕ, 0 < n → ∃ t : ℕ, collatzStep^[t] n = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases he : n % 2 = 0
      · obtain ⟨t, ht⟩ := ih (n / 2) (by omega) (by omega)
        refine ⟨t + 1, ?_⟩
        rw [Function.iterate_succ_apply, collatzStep, if_pos (Nat.even_iff.mpr he)]
        exact ht
      · by_cases hm : n % 4 = 1
        · by_cases h_one : n = 1
          · exact ⟨0, by simpa only [Function.iterate_zero_apply] using h_one⟩
          · have hn_form : n = 4 * (n / 4) + 1 := by omega
            obtain ⟨t, ht⟩ := ih (3 * (n / 4) + 1) (by omega) (by omega)
            have h_three : collatzStep^[3] n = 3 * (n / 4) + 1 := by
              calc
                collatzStep^[3] n = collatzStep^[3] (4 * (n / 4) + 1) :=
                  congrArg (collatzStep^[3]) hn_form
                _ = 3 * (n / 4) + 1 := iterate_three (n / 4)
            exact ⟨t + 3, by rw [Function.iterate_add_apply, h_three, ht]⟩
        · by_cases h3_mod : n % 16 = 3
          · have hn_form : n = 16 * (n / 16) + 3 := by omega
            obtain ⟨t, ht⟩ := ih (9 * (n / 16) + 2) (by omega) (by omega)
            have h_six : collatzStep^[6] n = 9 * (n / 16) + 2 := by
              calc
                collatzStep^[6] n = collatzStep^[6] (16 * (n / 16) + 3) :=
                  congrArg (collatzStep^[6]) hn_form
                _ = 9 * (n / 16) + 2 := iterate_six (n / 16)
            exact ⟨t + 6, by rw [Function.iterate_add_apply, h_six, ht]⟩
          · by_cases h7_mod : n % 16 = 7
            · have hn_form : n = 16 * (n / 16) + 7 := by omega
              rw [hn_form]
              exact h1 (n / 16)
            · by_cases h11_mod : n % 16 = 11
              · have hn_form : n = 16 * (n / 16) + 11 := by omega
                rw [hn_form]
                exact h2 (n / 16)
              · have hn_form : n = 16 * (n / 16) + 15 := by omega
                rw [hn_form]
                exact h3 (n / 16)
  intro k
  obtain ⟨t, ht⟩ := reaches_one (4 * k + 1) (by omega)
  exact ⟨t, decide_eq_true ht⟩

end OMA.R_CollatzConjecture_collatz_conjecture_R5_H1_R1
