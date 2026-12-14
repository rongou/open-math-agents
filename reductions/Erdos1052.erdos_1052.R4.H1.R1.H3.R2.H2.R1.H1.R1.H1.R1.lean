import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R1_H1_R1

/-! Detect odd prime divisors of component exponents by multiplicative orders. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R1_H1_R1_H1_R1

open Classical

/-- For each odd prime divisor p of e, the order
2 ^ (v₂(e) + 1) * p gives a distinct primitive prime divisor of q ^ e + 1.
Only the prime 2 in the doubled exponent needs an allowance. -/
def H1 : Prop :=
  ∀ q e : ℕ, q.Prime → q ≠ 2 → 2 ≤ e →
    (2 * e).primeFactors.card ≤ ((q ^ e + 1).primeFactors.filter (fun r =>
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ orderOf (q : ZMod r) = 2 ^ (e.factorization 2 + 1) * p)).card + 1

/-- Uniform bound on the prime divisors of one component successor whose
order has odd part prime and maximal possible binary part. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q →
      let e := n.factorization q
      ((q ^ e + 1).primeFactors.filter (fun r =>
        ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ orderOf (q : ZMod r) = 2 ^ (e.factorization 2 + 1) * p)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R1_H1_R1.H1 := by
  rintro h ⟨C, hc⟩
  refine ⟨C + 1, fun n hn q hq ho he => ?_⟩
  exact (h q _ (Nat.mem_primeFactors.mp hq).1 ho he).trans
    (Nat.add_le_add_right (hc n hn q hq ho he) 1)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R1_H1_R1_H1_R1
