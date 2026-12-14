import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R3_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R3_H2_R2_H2_R1

/-- Bound the number of cyclotomic layers that supply a simple prime away from three. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q ∈ n.primeFactors,
    let e := n.factorization q
    let b := q ^ (ordCompl[3] e)
    ((Finset.range (e.factorization 3)).filter (fun j =>
      let x := b ^ (3 ^ j)
      ((x ^ 2 - x + 1).primeFactors.filter
        (fun p => n.factorization p = 1 ∧ p ≠ 3)).Nonempty)).card ≤ A

/-- Bound the number of simple primes away from three supplied at one layer. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q ∈ n.primeFactors,
    let e := n.factorization q
    ∀ j < e.factorization 3,
      let x := (q ^ (ordCompl[3] e)) ^ (3 ^ j)
      ((x ^ 2 - x + 1).primeFactors.filter
        (fun p => n.factorization p = 1 ∧ p ≠ 3)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R3_H2_R2.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A * B, fun n hn q hq => ?_⟩
  let e := n.factorization q
  let b := q ^ (ordCompl[3] e)
  let layer := fun j : ℕ =>
    let x := b ^ (3 ^ j)
    x ^ 2 - x + 1
  let J := Finset.range (e.factorization 3)
  let S := fun j => (layer j).primeFactors.filter (fun p => n.factorization p = 1 ∧ p ≠ 3)
  let active := J.filter (fun j => (S j).Nonempty)
  have hprod : (q ^ e + 1) / (b + 1) = ∏ j ∈ J, layer j := by
    rw [R_Erdos1052_erdos_1052_R4_H1_R3_H3_R3.factor_component q e]
    exact Nat.mul_div_cancel_left _ (by positivity)
  change (((q ^ e + 1) / (b + 1)).primeFactors.filter _).card ≤ A * B
  rw [hprod]
  refine (Finset.card_le_card (t := active.biUnion S) ?_).trans ?_
  · intro p hp
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hm
    obtain ⟨j, hj, hdiv⟩ := (hprime.prime.dvd_finsetProd_iff layer).mp hd
    have hs : p ∈ S j := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hprime, hdiv, Nat.succ_ne_zero _⟩, he⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, ⟨p, hs⟩⟩, hs⟩
  · exact (Finset.card_biUnion_le_card_mul active S B fun j hj =>
      hB n hn q hq j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)).trans
        (Nat.mul_le_mul_right B (hA n hn q hq))

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R3_H2_R2_H2_R1
