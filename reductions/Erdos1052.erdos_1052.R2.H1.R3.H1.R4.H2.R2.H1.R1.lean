import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H2_R2

/-! Split repeated target primes by their multiplicity in the source factor. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H2_R2_H1_R1

open Finset
open scoped Classical

def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, p ^ n.factorization p + 1 ∣ 2 * n

def H2 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p ≠ 1 →
    let A := p ^ n.factorization p + 1
    (A.primeFactors.filter (fun r => orderOf (p : ZMod r) = 2 * n.factorization p ∧
      r ^ 2 ∣ A)).card ≤ K

def H3 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p ≠ 1 →
    let A := p ^ n.factorization p + 1
    (A.primeFactors.filter (fun r => orderOf (p : ZMod r) = 2 * n.factorization p ∧
      r ∣ Nat.gcd A (2 * n / A))).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H2_R2.H1 := by
  classical
  rintro divis ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨B + C, ?_⟩
  intro n hn S R edge four p hp
  obtain ⟨hp', oddp, expP⟩ := mem_filter.mp hp
  let A := p ^ n.factorization p + 1
  have hA : A ∣ 2 * n := divis n hn p hp'
  have eqA := Nat.mul_div_cancel' hA
  apply le_trans _ (Nat.add_le_add (hB n hn four p hp' oddp expP) (hC n hn four p hp' oddp expP))
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro r hr
  obtain ⟨hrR, hd, hord⟩ := mem_filter.mp hr
  obtain ⟨hrN, _, hexp⟩ := mem_filter.mp hrR
  obtain ⟨prime, rdn, nz⟩ := Nat.mem_primeFactors.mp hrN
  have leOne : 1 ≤ n.factorization r :=
    (prime.pow_dvd_iff_le_factorization nz).mp (by simpa using rdn)
  have sq : r ^ 2 ∣ n := (prime.pow_dvd_iff_le_factorization nz).mpr (by omega)
  have memA : r ∈ A.primeFactors := Nat.mem_primeFactors.mpr ⟨prime, hd, by simp [A]⟩
  apply mem_union.mpr
  by_cases h : r ^ 2 ∣ A
  · exact Or.inl (mem_filter.mpr ⟨memA, hord, h⟩)
  apply Or.inr
  refine mem_filter.mpr ⟨memA, hord, Nat.dvd_gcd hd ?_⟩
  obtain ⟨k, hk⟩ : r ∣ A := hd
  have twice : r * r ∣ A * (2 * n / A) := by
    rw [eqA, ← pow_two]
    exact dvd_mul_of_dvd_right sq 2
  rw [hk, Nat.mul_assoc] at twice
  have split := prime.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left prime.pos twice)
  rw [← hk] at split
  apply split.resolve_left
  intro hk'
  apply h
  rw [hk, pow_two]
  exact Nat.mul_dvd_mul_left r hk'

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H2_R2_H1_R1
