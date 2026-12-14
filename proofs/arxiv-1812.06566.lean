import OMAStatements.S_arxiv_1812_06566

open Finset

-- Isolate 1/2 and 1/3 before clearing denominators. Every remaining
-- prime divisor of 6j divides j itself.
theorem OMA.solution : type_of% @OMA.S_arxiv_1812_06566.main := by
  rintro _ ⟨hpos, heq⟩ ⟨j, rfl⟩
  let S := (6 * j).primeFactors
  have mem (p : ℕ) (hp : p.Prime) (hd : p ∣ 6) : p ∈ S :=
    hp.mem_primeFactors (hd.mul_right j) (by omega)
  have h₂ := mem 2 Nat.prime_two (by decide)
  have h₃ : 3 ∈ S.erase 2 := mem_erase.mpr ⟨by decide, mem 3 Nat.prime_three (by decide)⟩
  let T := (S.erase 2).erase 3
  have term (p : ℕ) (hp : p ∈ T) : (j : ℚ) * (1 / p) = ↑(j / p) := by
    obtain ⟨hne₃, hp⟩ := mem_erase.mp hp
    obtain ⟨hne₂, hp⟩ := mem_erase.mp hp
    obtain ⟨hprime, hd, -⟩ := Nat.mem_primeFactors.mp hp
    have hnot : ¬ p ∣ 6 := by
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 6) h
      interval_cases p <;> norm_num at *
    have hj := (hprime.dvd_mul.mp hd).resolve_left hnot
    rw [Nat.cast_div hj (by exact_mod_cast hprime.ne_zero)]
    ring
  change 1 / ((6 * j : ℕ) : ℚ) + ∑ p ∈ S, 1 / (p : ℚ) = 1 at heq
  rw [← add_sum_erase _ _ h₂, ← add_sum_erase _ _ h₃] at heq
  have hjq : (j : ℚ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  have hs : (j : ℚ) * (∑ p ∈ T, 1 / (p : ℚ)) = ↑(∑ p ∈ T, j / p) := by
    rw [mul_sum, Nat.cast_sum]
    exact sum_congr rfl term
  push_cast at heq
  field_simp at heq
  have hn : j = 1 + 6 * (∑ p ∈ T, j / p) := by exact_mod_cast (show (j : ℚ) = 1 + 6 * ↑(∑ p ∈ T, j / p) by nlinarith [hs])
  change 6 * j % 36 = 6 % 36
  omega

