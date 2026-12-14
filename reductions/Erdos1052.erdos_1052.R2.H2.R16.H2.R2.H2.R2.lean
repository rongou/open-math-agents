import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R2_H2_R2

-- Select one successor at each nonterminal prime. The product divisibility
-- ensures two distinct primes cannot select the same successor.
def H1 : Prop :=
  ∀ (P : Finset ℕ) (b c L : ℕ), (∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) →
    (∏ q ∈ P, (q+1)) ∣ 2^b * 3^c * (∏ q ∈ P, q) →
    (∀ (n : ℕ) (f : ℕ → ℕ), (∀ i ≤ n, f i ∈ P) →
      (∀ i < n, f (i+1) ∣ f i + 1) → n ≤ L) →
    P.card ≤ (P.filter fun q => ∀ r ∈ P, ¬ r ∣ q + 1).card * (L+1)

def H2 : Prop :=
  ∃ T : ℕ, ∀ (a : ℕ) (P : Finset ℕ), (Even a ∨ a.Prime) → 5 ≤ a →
    (∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23,137,547} : Finset ℕ)) →
    (2^a+1)*2^8*(∏ q ∈ P,(q+1)) = 2^(a+1)*243*(∏ q ∈ P,q) →
    (P.filter fun q => ∀ r ∈ P, ¬ r ∣ q + 1).card ≤ T

def H3 : Prop :=
  ∃ L : ℕ, ∀ (a : ℕ) (P : Finset ℕ), (Even a ∨ a.Prime) → 5 ≤ a →
    (∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23,137,547} : Finset ℕ)) →
    (2^a+1)*2^8*(∏ q ∈ P,(q+1)) = 2^(a+1)*243*(∏ q ∈ P,q) →
    ∀ (n : ℕ) (f : ℕ → ℕ), (∀ i ≤ n, f i ∈ P) →
      (∀ i < n, f (i+1) ∣ f i + 1) → n ≤ L

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R2.H2 := by
  intro cover ⟨T, terminals⟩ ⟨L, depth⟩
  refine ⟨T*(L+1), ?_⟩
  intro a P kind lower primes balance
  have div : (∏ q ∈ P, (q+1)) ∣ 2^(a+1) * 3^5 * (∏ q ∈ P, q) := by
    change (∏ q ∈ P, (q+1)) ∣ 2^(a+1) * 243 * (∏ q ∈ P, q)
    rw [← balance]
    exact dvd_mul_left _ _
  exact (cover P (a+1) 5 L (fun q h => ⟨(primes q h).1,
    (primes q h).2.1, (primes q h).2.2.1⟩) div (depth a P kind lower primes balance)).trans
    (Nat.mul_le_mul_right _ (terminals a P kind lower primes balance))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R2_H2_R2
