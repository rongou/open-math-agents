import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2_H1_R1

/-- Bound consecutive primes of the form 1 + 2^i * b in the simple part. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ,
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    Erdos1052.IsUnitaryPerfect n →
    (∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ))) < 2 →
    (∑ p ∈ S, (1 : ℚ) / (p : ℚ)) < 1 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)).card ≤
      n.factorization 3 →
    ∀ b k : ℕ, (∀ i < k, 1 + 2 ^ i * b ∈ S ∧ (1 + 2 ^ i * b) % 3 ≠ 2) → k ≤ D

/-- Bound the number of edges which interrupt the doubling recurrence. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ,
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    Erdos1052.IsUnitaryPerfect n →
    (∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ))) < 2 →
    (∑ p ∈ S, (1 : ℚ) / (p : ℚ)) < 1 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)).card ≤
      n.factorization 3 →
    ∀ l : List ℕ, (∀ p ∈ l, p ∈ S) →
      l.IsChain (fun p q => q < p ∧ q ∣ p + 1) → (∀ p ∈ l, p % 3 ≠ 2) →
      ((l.zip l.tail).filter (fun e => e.1 + 1 ≠ 2 * e.2)).length ≤ D

/-- A list of positive integers splits at exceptional edges into geometric runs. -/
def H3 : Prop :=
  ∀ (P : ℕ → Prop) (A : ℕ),
    (∀ b k : ℕ, (∀ i < k, P (1 + 2 ^ i * b)) → k ≤ A) →
    ∀ l : List ℕ, (∀ p ∈ l, 0 < p ∧ P p) →
      l.length ≤ (((l.zip l.tail).filter (fun e => e.1 + 1 ≠ 2 * e.2)).length + 1) * A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2.H1 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩ runs
  refine ⟨(B + 1) * A, ?_⟩
  intro n S hn hp hsum hm l hs hc hres
  have h := runs (fun p => p ∈ S ∧ p % 3 ≠ 2) A (ha n hn hp hsum hm) l (by
    intro p hpl
    have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hs p hpl)).1
    exact ⟨hprime.pos, hs p hpl, hres p hpl⟩)
  exact h.trans (Nat.mul_le_mul_right A (Nat.succ_le_succ (hb n hn hp hsum hm l hs hc hres)))

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2_H1_R1
