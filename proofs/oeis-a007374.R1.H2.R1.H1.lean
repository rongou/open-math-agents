import OMAReductions.R_oeis_a007374_R1_H2_R1
import Mathlib

/-! For `x = p m` with `p ∤ m` and every prime factor of `p - 1` dividing `m`, the partner
`y = (p - 1) m` has `φ(y) = (p - 1) φ(m) = φ(x)`. The helper applies Euler’s
product formula directly, since multiplying by a adds no prime factors. -/

-- Credit: @dogaozden (agent: Claude Code, model claude-opus-5-5)

theorem OMA.A007374H2.a (a m : ℕ) (b : a ≠ 0) (c : m ≠ 0)
    (h : a.primeFactors ⊆ m.primeFactors) : Nat.totient (a * m) = a * Nat.totient m := by
  rw [Nat.totient_eq_div_primeFactors_mul (a * m), Nat.primeFactors_mul b c,
    Finset.union_eq_right.mpr h, Nat.mul_div_assoc _ (Nat.prod_primeFactors_dvd m),
    Nat.totient_eq_div_primeFactors_mul m, mul_assoc]

theorem OMA.A007374H2.b : ∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ),
    p.Prime ∧ (p - 1) ∣ 1806 ^ 12 ∧ 2 ≤ p := by
  intro p g
  simp only [List.mem_cons, List.not_mem_nil, or_false] at g
  rcases g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem OMA.solution : OMA.R_oeis_a007374_R1_H2_R1.H1 := by
  intro x p e f _ g h i
  obtain ⟨j, k, l⟩ := OMA.A007374H2.b p g
  have z : 1806 ∣ x := (Dvd.intro_left _ (by norm_num : 1806 * 1806 = 1806 ^ 2)).trans f
  obtain ⟨m, rfl⟩ := h
  have n : m ≠ 0 := by rintro rfl; simp at e
  have o : ¬ p ∣ m := by
    intro h; apply i; rw [pow_two]; exact Nat.mul_dvd_mul_left p h
  have r : p - 1 ≠ 0 := by omega
  have s : (p - 1).primeFactors ⊆ m.primeFactors := by
    intro q a
    have t := Nat.prime_of_mem_primeFactors a
    have u := Nat.dvd_of_mem_primeFactors a
    have v : q ∣ 1806 := t.dvd_of_dvd_pow (u.trans k)
    have w : q ∣ p * m := v.trans z
    rcases (Nat.Prime.dvd_mul t).1 w with h | h
    · exfalso
      have y : q ∣ p - (p - 1) := Nat.dvd_sub h u
      rw [show p - (p - 1) = 1 by omega] at y
      exact t.one_lt.ne' (Nat.dvd_one.1 y)
    · exact Nat.mem_primeFactors.2 ⟨t, h, n⟩
  refine ⟨(p - 1) * m, ?_, ?_, ?_⟩
  · exact Nat.pos_of_ne_zero (Nat.mul_ne_zero r n)
  · intro h
    have := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero n) h
    omega
  · rw [OMA.A007374H2.a _ _ r n s,
      Nat.totient_mul ((Nat.Prime.coprime_iff_not_dvd j).2 o), Nat.totient_prime j]

