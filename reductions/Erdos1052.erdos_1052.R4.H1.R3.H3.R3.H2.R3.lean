import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R3

/-! Count the simple prime divisors by the prime-power components supplying them. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R3_H2_R3

/-- Bound the number of source components whose cyclotomic quotient supplies
at least one simple prime other than three. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let quotient := fun q : ℕ =>
      (q ^ n.factorization q + 1) / (q ^ (ordCompl[3] (n.factorization q)) + 1)
    (n.primeFactors.filter (fun q => ((quotient q).primeFactors.filter
      (fun p => n.factorization p = 1 ∧ p ≠ 3)).Nonempty)).card ≤ A

/-- Bound the number of simple primes other than three supplied by a single
source component, uniformly in its base and exponent. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q ∈ n.primeFactors,
    let e := n.factorization q
    let quotient := (q ^ e + 1) / (q ^ (ordCompl[3] e) + 1)
    (quotient.primeFactors.filter (fun p => n.factorization p = 1 ∧ p ≠ 3)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R3.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A * B, fun n hn => ?_⟩
  let L := fun q : ℕ => ∏ j ∈ Finset.range ((n.factorization q).factorization 3),
    let x := (q ^ (ordCompl[3] (n.factorization q))) ^ (3 ^ j)
    x ^ 2 - x + 1
  let Q := fun q : ℕ =>
    (q ^ n.factorization q + 1) / (q ^ (ordCompl[3] (n.factorization q)) + 1)
  have hQ (q : ℕ) : Q q = L q := by
    unfold Q
    rw [R_Erdos1052_erdos_1052_R4_H1_R3_H3_R3.factor_component q (n.factorization q)]
    exact Nat.mul_div_cancel_left _ (by positivity)
  let S := fun q => (Q q).primeFactors.filter (fun p => n.factorization p = 1 ∧ p ≠ 3)
  let active := n.primeFactors.filter (fun q => (S q).Nonempty)
  refine (Finset.card_le_card (t := active.biUnion S) ?_).trans ?_
  · intro p hp
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hm
    obtain ⟨q, hq, hdiv⟩ := (hprime.prime.dvd_finsetProd_iff L).mp hd
    have hpos : L q ≠ 0 := by
      unfold L
      exact Finset.prod_ne_zero_iff.mpr fun j _ => Nat.succ_ne_zero _
    have hs : p ∈ S q := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hprime, hQ q ▸ hdiv, hQ q ▸ hpos⟩, he⟩
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, ⟨p, hs⟩⟩, hs⟩
  · exact (Finset.card_biUnion_le_card_mul active S B fun q hq =>
      hB n hn q (Finset.mem_filter.mp hq).1).trans (Nat.mul_le_mul_right B (hA n hn))

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R3_H2_R3
