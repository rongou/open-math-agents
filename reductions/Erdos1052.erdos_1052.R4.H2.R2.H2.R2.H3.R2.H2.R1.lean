import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R2_H2_R1

/-- Bound families of distinct bases paired with distinct exceptional primes. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, S ⊆ n.primeFactors → ∀ f : ℕ → ℕ, Set.InjOn f ↑S →
      (∀ q ∈ S, f q ∈ n.primeFactors ∧ f q ≠ 2 ∧
        ∃ d ∈ (n.factorization q).divisors, Odd (n.factorization q / d) ∧
          2 * d ∣ f q - 1 ∧ f q ^ 2 ∣ q ^ d + 1) → S.card ≤ A

/-- Bound the exceptional primes supported by a single prime-power component. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q ∈ n.primeFactors,
    (n.primeFactors.filter (fun p => p ≠ 2 ∧
      ∃ d ∈ (n.factorization q).divisors, Odd (n.factorization q / d) ∧
        2 * d ∣ p - 1 ∧ p ^ 2 ∣ q ^ d + 1)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R2.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A * B, fun n hn => ?_⟩
  let T := n.primeFactors.filter (fun p => p ≠ 2 ∧
    ∃ q ∈ n.primeFactors, ∃ d ∈ (n.factorization q).divisors,
      Odd (n.factorization q / d) ∧ 2 * d ∣ p - 1 ∧ p ^ 2 ∣ q ^ d + 1)
  let N := fun q : ℕ => n.primeFactors.filter (fun p => p ≠ 2 ∧
    ∃ d ∈ (n.factorization q).divisors, Odd (n.factorization q / d) ∧
      2 * d ∣ p - 1 ∧ p ^ 2 ∣ q ^ d + 1)
  have witness (p : ℕ) (hp : p ∈ T) : ∃ q ∈ n.primeFactors, p ∈ N q := by
    obtain ⟨hpn, hp2, q, hq, hd⟩ := Finset.mem_filter.mp hp
    exact ⟨q, hq, Finset.mem_filter.mpr ⟨hpn, hp2, hd⟩⟩
  choose! g hg hedge using witness
  let S := T.image g
  have rep (q : ℕ) (hq : q ∈ S) : ∃ p ∈ T, g p = q := Finset.mem_image.mp hq
  choose! f hf hgf using rep
  have hS : S ⊆ n.primeFactors := by
    intro q hq
    rw [← hgf q hq]
    exact hg _ (hf q hq)
  have hcard := hA n hn S hS f (fun q hq r hr he =>
    (hgf q hq).symm.trans ((congrArg g he).trans (hgf r hr))) (by
      intro q hq
      have h := hedge _ (hf q hq)
      rw [hgf q hq] at h
      exact Finset.mem_filter.mp h)
  change T.card ≤ A * B
  calc
    T.card ≤ (S.biUnion N).card := Finset.card_le_card fun p hp =>
      Finset.mem_biUnion.mpr ⟨g p, Finset.mem_image_of_mem g hp, hedge p hp⟩
    _ ≤ S.card * B := Finset.card_biUnion_le_card_mul S N B fun q hq => hB n hn q (hS hq)
    _ ≤ A * B := Nat.mul_le_mul_right B hcard

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R2_H2_R1
