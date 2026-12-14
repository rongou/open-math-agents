import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H1_R1_H1_R1

open scoped Classical

/-- Bound the odd-exponent sources linked to a simple prime through their successor. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let s := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p
    (n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧
      Odd (n.factorization q) ∧ 1 < Nat.gcd s (1 + q))).card ≤ B

/-- Bound the even-exponent sources whose full factor receives a simple-part
prime congruent to one modulo four. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let s := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p
    (n.primeFactors.filter (fun q => q ≠ 2 ∧ Even (n.factorization q) ∧
      ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ p ∣ s ∧ p ∣ 1 + q ^ n.factorization q)).card ≤ B

/-- A common divisor with the odd simple part in a sum of two squares
yields a prime congruent to one modulo four. -/
def H3 : Prop :=
  ∀ n x : ℕ,
    let s := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p
    1 < Nat.gcd s (1 + x ^ 2) →
      ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ p ∣ s ∧ p ∣ 1 + x ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H1_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ h
  refine ⟨A + B, fun n hn => ?_⟩
  have ha := hA n hn
  have hb := hB n hn
  dsimp only at ha hb ⊢
  apply le_trans _ (Nat.add_le_add ha hb)
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hq, htwo, he, k, t, ht, het, hg⟩ := Finset.mem_filter.mp hq
  cases k with
  | zero =>
    simp only [pow_zero, one_mul, pow_one] at het hg
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, htwo, he, het ▸ ht, hg⟩)
  | succ k =>
    rw [pow_succ, pow_mul] at hg
    obtain ⟨p, hp, hm, hs, hd⟩ := h n (q ^ (2 ^ k)) hg
    have hd' : p ∣ 1 + q ^ (2 ^ (k + 1)) := by simpa only [pow_succ 2 k, pow_mul] using hd
    have hdvd : 1 + q ^ (2 ^ (k + 1)) ∣ 1 + q ^ n.factorization q := by
      rw [het, pow_mul]
      simpa using ht.nat_add_dvd_pow_add_pow (x := 1) (y := q ^ (2 ^ (k + 1)))
    have hev : Even (n.factorization q) := by
      refine ⟨2 ^ k * t, ?_⟩
      rw [het, pow_succ]
      ring
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨hq, htwo, hev, p, hp, hm, hs, hd'.trans hdvd⟩)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H1_R1_H1_R1
