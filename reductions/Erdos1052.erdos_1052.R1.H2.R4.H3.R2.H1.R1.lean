import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2

/-! A cover by unitary divisor-sum factors bounds the width of a valuation level. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R1

open scoped BigOperators

/-- At a fixed level, a bounded number of unitary divisor-sum factors
suffice to supply every repeated prime of odd exponent at that level. -/
def H1 : Prop :=
  ∀ j : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∃ P ⊆ n.primeFactors, P.card ≤ A ∧
      ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q →
        Odd (n.factorization q) → (1 + q).factorization 2 = j →
        q ∣ ∏ p ∈ P, (1 + p ^ n.factorization p)

/-- A single unitary divisor-sum factor has boundedly many prime
divisors of the prescribed level and multiplicity in n. -/
def H2 : Prop :=
  ∀ j : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → ∀ p ∈ n.primeFactors,
    ((1 + p ^ n.factorization p).primeFactors.filter (fun q =>
      q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
      (1 + q).factorization 2 = j)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2.H1 := by
  classical
  intro hcover hfactor j
  obtain ⟨A, hA⟩ := hcover j
  obtain ⟨B, hB⟩ := hfactor j
  refine ⟨A * B, fun n hn hns => ?_⟩
  obtain ⟨P, hP, hsize, hdvd⟩ := hA n hn hns
  let F := fun p : ℕ => (1 + p ^ n.factorization p).primeFactors.filter (fun q =>
    q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
    (1 + q).factorization 2 = j)
  apply le_trans (Finset.card_le_card (t := P.biUnion F) ?_)
  · calc
      (P.biUnion F).card ≤ ∑ p ∈ P, (F p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ P, B := Finset.sum_le_sum fun p hp => hB n hn hns p (hP hp)
      _ = P.card * B := by simp
      _ ≤ A * B := Nat.mul_le_mul_right _ hsize
  · intro q hq
    obtain ⟨hs, hj⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq, hne, he, ho⟩ := Finset.mem_filter.mp hs
    have hprime := Nat.prime_of_mem_primeFactors hq
    obtain ⟨p, hp, hd⟩ := (hprime.prime.dvd_finsetProd_iff _).mp
      (hdvd q hq hne he ho hj)
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hprime, hd, by positivity⟩, hne, he, ho, hj⟩⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R1
