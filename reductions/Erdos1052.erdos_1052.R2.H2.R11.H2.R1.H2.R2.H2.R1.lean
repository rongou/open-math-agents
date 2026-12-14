import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1_H2_R2

/-! Bounds for the shifted predecessors of a support prime. -/

open scoped Classical

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^13 →
    let K := ∏ p ∈ c.primeFactors, (1 + p^c.factorization p)
    (∀ p : ℕ, p.Prime → ¬ p ∣ 2*c → ¬ p^2 ∣ K) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 ((2^a+1)*K) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c) →
      (2^a+1)*K*(∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q) →
        ∀ q ∈ S, (S.filter (fun p => p ∣ 1+q ∧ ∃ e : ℕ, 1+p = 2^e)).card ≤ B

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^13 →
    let K := ∏ p ∈ c.primeFactors, (1 + p^c.factorization p)
    (∀ p : ℕ, p.Prime → ¬ p ∣ 2*c → ¬ p^2 ∣ K) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 ((2^a+1)*K) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c) →
      (2^a+1)*K*(∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q) →
        ∀ q ∈ S, ∃ T : Finset ℕ, T.card ≤ B ∧ (∀ r ∈ T, r.Prime ∧ r ≠ 2) ∧
          ∀ p ∈ S, p ∣ 1+q → (¬ ∃ e : ℕ, 1+p = 2^e) → ∃ r ∈ T, r ∣ 1+p
 
/-- Each shift divisible by r consumes one copy from the product. -/
def H3 : Prop :=
  ∀ (c a : ℕ) (S : Finset ℕ) (r : ℕ), 0 < c → r.Prime → r ≠ 2 →
    (∀ p ∈ S, p.Prime) →
    (∏ p ∈ S, (1+p)) ∣ 2*(2^a*c)*(∏ p ∈ S, p) →
    (S.filter (fun p => r ∣ 1+p)).card ≤ c + 1

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1_H2_R2.H2 := by
  classical
  intro powers cover capacity c odd powerful exc K sieve
  obtain ⟨A, hA⟩ := powers c odd powerful exc sieve
  obtain ⟨B, hB⟩ := cover c odd powerful exc sieve
  refine ⟨A+B*(c+1), ?_⟩
  intro a S ha size sub primes bal q hq
  obtain ⟨T, ht, hprime, hit⟩ := hB a S ha size sub primes bal q hq
  let P := S.filter (fun p => p ∣ 1+q ∧ ∃ e : ℕ, 1+p = 2^e)
  let F := fun r => S.filter (fun p => r ∣ 1+p)
  have incl : S.filter (fun p => p ∣ 1+q) ⊆ P ∪ T.biUnion F := by
    intro p hp
    obtain ⟨hs, hd⟩ := Finset.mem_filter.mp hp
    by_cases he : ∃ e : ℕ, 1+p = 2^e
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, hd, he⟩)
    · obtain ⟨r, hr, hdiv⟩ := hit p hs hd he
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨r, hr, Finset.mem_filter.mpr ⟨hs, hdiv⟩⟩)
  have hc : 0 < c := by obtain ⟨k, hk⟩ := odd; omega
  have bound (r) (hr : r ∈ T) : (F r).card ≤ c+1 := by
    exact capacity c a S r hc (hprime r hr).1 (hprime r hr).2
      (fun p hp => (primes p hp).1) (bal ▸ dvd_mul_left _ _)
  calc
    _ ≤ _ := Finset.card_le_card incl
    _ ≤ P.card + (T.biUnion F).card := Finset.card_union_le _ _
    _ ≤ A + ∑ r ∈ T, (F r).card := Nat.add_le_add (hA a S ha size sub primes bal q hq)
      Finset.card_biUnion_le
    _ ≤ A + ∑ _r ∈ T, (c+1) := Nat.add_le_add_left (Finset.sum_le_sum bound) _
    _ ≤ A+B*(c+1) := by simpa using Nat.add_le_add_left (Nat.mul_le_mul_right (c+1) ht) A

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1_H2_R2_H2_R1
