import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1

/-! Bound successor factor counts by counting support primes with power-of-two successors. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1_H2_R1

open scoped BigOperators Classical

-- Count odd prime occurrences in the product of the successors. Apart from
-- the e copies of q, each support prime is available at most once.
def H1 : Prop :=
  ∀ (S : Finset ℕ) (q e k : ℕ), q.Prime →
    (∀ p ∈ S, p.Prime) →
    (∏ p ∈ S, (1 + p)) ∣ 2 ^ k * q ^ e * ∏ p ∈ S, p →
    ∀ r ∈ S, (r + 1).primeFactors.card ≤
      (S.filter (fun p => ∃ m : ℕ, p + 1 = 2 ^ m)).card + e + 2

-- Bound the terminal primes whose successors are powers of two.
def H2 : Prop :=
  ∀ q e : ℕ, q.Prime → 5 ≤ q → 2 ≤ e → q < 29 * e →
    ¬ (q % 3 = 2 ∧ Odd e) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    ∃ M2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * q ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Odd a → 3 ∈ S → ¬ 3 ∣ a →
      (∀ p ∈ S, p % 3 ≠ 2) →
      4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p => ∃ m : ℕ, p + 1 = 2 ^ m)).card ≤ M2

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1.H2 := by
  intro hcount hterminal q e hq h5 he hqe hmod hsq
  obtain ⟨M, hM⟩ := hterminal q e hq h5 he hqe hmod hsq
  refine ⟨M + e + 2, ?_⟩
  intro a S
  dsimp only
  intro ha ho h3 h3a hres hc hsub hprime hbal r hr
  have hdiv : (∏ p ∈ S, (1 + p)) ∣ 2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p := by
    rw [pow_succ, show 2 ^ a * 2 * q ^ e = 2 * (2 ^ a * q ^ e) by ring, ← hbal]
    exact dvd_mul_left _ _
  have h := hcount S q e (a + 1) hq (fun p hp => (hprime p hp).1) hdiv r hr
  exact h.trans (by
    have hm := hM a S ha ho h3 h3a hres hc hsub hprime hbal
    omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1_H2_R1
