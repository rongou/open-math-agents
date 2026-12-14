import OMAReductions.R_Green59_green_59_R1

/-! Strip admissible prime divisors until only a rough input remains. -/

namespace OMA.R_Green59_green_59_R1_H2_R1

open Filter

/-- Scaling either summand by an admissible prime preserves smoothness. -/
def H1 : Prop :=
  ∀ j N p a : ℕ, p.Prime → p ^ j ≤ N → 0 < a →
    (∀ q ∈ a.primeFactors, q ^ j ≤ N) → ∀ q ∈ (p * a).primeFactors, q ^ j ≤ N

/-- Only inputs with no admissible prime divisor need representations. -/
def H2 : Prop :=
  ∀ j : ℕ, 0 < j → ∀ᶠ N : ℕ in atTop, ∀ n ∈ Finset.Icc 2 N,
    (∀ p ∈ n.primeFactors, N < p ^ j) → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧
      (∀ p ∈ a.primeFactors, p ^ j ≤ N) ∧ (∀ p ∈ b.primeFactors, p ^ j ≤ N)

theorem main : H1 → H2 → OMA.R_Green59_green_59_R1.H2 := by
  intro lift rough j hj
  filter_upwards [rough j hj] with N hN
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hr : ∀ p ∈ n.primeFactors, N < p ^ j
    · exact hN n hn hr
    push Not at hr
    obtain ⟨p, hp, bound⟩ := hr
    obtain ⟨prime, dvd, nz⟩ := Nat.mem_primeFactors.mp hp
    have two := prime.two_le
    by_cases eq : n = p
    · subst n
      refine ⟨1, p - 1, by decide, by omega, by omega, by simp, ?_⟩
      intro q hq
      exact le_trans (Nat.pow_le_pow_left ((Nat.le_of_dvd (by omega : 0 < p - 1)
        (Nat.mem_primeFactors.mp hq).2.1).trans (Nat.sub_le p 1)) j) bound
    have prod := Nat.mul_div_cancel' dvd
    have lt := Nat.div_lt_self (Nat.pos_of_ne_zero nz) prime.one_lt
    have lo : 2 ≤ n / p := by
      by_contra! small
      interval_cases n / p <;> simp only [Nat.mul_zero, Nat.mul_one] at prod <;> omega
    obtain ⟨a, b, ha, hb, sum, sa, sb⟩ := ih (n / p) lt
      (Finset.mem_Icc.mpr ⟨lo, lt.le.trans (Finset.mem_Icc.mp hn).2⟩)
    exact ⟨p * a, p * b, Nat.mul_pos prime.pos ha, Nat.mul_pos prime.pos hb,
      by rw [← Nat.mul_add, sum, prod], lift j N p a prime bound ha sa,
      lift j N p b prime bound hb sb⟩

end OMA.R_Green59_green_59_R1_H2_R1
