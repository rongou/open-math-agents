import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H2_R2_H3_R1

-- Count the occupied dyadic intervals.
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q →
    let e := n.factorization q
    let s := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p
    let P := (Nat.gcd s (1 + q ^ e)).primeFactors
    ∀ d ∈ (2 * e).divisors,
      let F := P.filter (fun p => orderOf (q : ZMod p) = d)
      (F.image (Nat.log 2)).card ≤ B

-- Bound the local density in each multiplicative interval.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q →
    let e := n.factorization q
    let s := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p
    let P := (Nat.gcd s (1 + q ^ e)).primeFactors
    ∀ d ∈ (2 * e).divisors,
      let F := P.filter (fun p => orderOf (q : ZMod p) = d)
      ∀ x : ℕ, (F.filter (fun p => x ≤ p ∧ p < 2 * x)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H2_R2.H3 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A * B, fun n hn q hq hodd he d hd => ?_⟩
  let s := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p
  let P := (Nat.gcd s (1 + q ^ n.factorization q)).primeFactors
  let F := P.filter (fun p => orderOf (q : ZMod p) = d)
  let D := F.image (Nat.log 2)
  let interval := fun k : ℕ => F.filter (fun p => 2 ^ k ≤ p ∧ p < 2 * 2 ^ k)
  change F.card ≤ A * B
  calc
    F.card ≤ (D.biUnion interval).card := by
      apply Finset.card_le_card
      intro p hp
      have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
      have hp0 := (Nat.prime_of_mem_primeFactors hpP).ne_zero
      refine Finset.mem_biUnion.mpr ⟨Nat.log 2 p, Finset.mem_image_of_mem _ hp, ?_⟩
      exact Finset.mem_filter.mpr ⟨hp, Nat.pow_log_le_self 2 hp0, by
        simpa [pow_succ, Nat.mul_comm] using Nat.lt_pow_succ_log_self (b := 2) (by decide) p⟩
    _ ≤ D.card * B := Finset.card_biUnion_le_card_mul _ _ B
      (fun k _ => hB n hn q hq hodd he d hd (2 ^ k))
    _ ≤ A * B := Nat.mul_le_mul_right B (hA n hn q hq hodd he d hd)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H2_R2_H3_R1
