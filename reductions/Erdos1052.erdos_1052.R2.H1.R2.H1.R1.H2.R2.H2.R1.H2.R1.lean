import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2_H2_R1
import Mathlib

-- Source: reductions/Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H2.R2.H2.R1.lean
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2_H2_R1_H2_R1

private lemma feeds {n q p : ℕ} (hp : p.Prime)
    (div : orderOf (q : ZMod p) ∣ 2 * n.factorization q)
    (miss : ¬ orderOf (q : ZMod p) ∣ n.factorization q) :
    p ∣ 1 + q ^ n.factorization q := by
  letI : Fact p.Prime := ⟨hp⟩
  have pow : ((q : ZMod p) ^ n.factorization q)^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm]
    exact orderOf_dvd_iff_pow_eq_one.mp div
  have neg := (sq_eq_one_iff.mp pow).resolve_left (fun h => miss (orderOf_dvd_iff_pow_eq_one.mpr h))
  apply (ZMod.natCast_eq_zero_iff _ p).mp
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, neg, add_neg_cancel]

private def Bound (C : ℕ → ℕ → Prop) : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors,
      q ≠ r →
      orderOf (q : ZMod p) ≠ 0 →
      orderOf (q : ZMod p) ∣ 2 * n.factorization q →
      ¬ orderOf (q : ZMod p) ∣ n.factorization q →
      orderOf (r : ZMod p) ≠ 0 →
      orderOf (r : ZMod p) ∣ 2 * n.factorization r →
      ¬ orderOf (r : ZMod p) ∣ n.factorization r →
      2 ∣ orderOf (q : ZMod p) →
      padicValNat 2 (orderOf (q : ZMod p)) = padicValNat 2 (n.factorization q) + 1 →
      2 ∣ orderOf (r : ZMod p) →
      padicValNat 2 (orderOf (r : ZMod p)) = padicValNat 2 (n.factorization r) + 1 →
      p^2 ∣ n → C (n.factorization q) (n.factorization r) → p ≤ B

def H1 : Prop := Bound (fun a b => a = 1 ∧ b = 1)

def H2 : Prop := Bound (fun a b => 2 ≤ a ∨ 2 ≤ b)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2_H2_R1.H2 := by
  rintro ⟨A,first⟩ ⟨B,rest⟩
  refine ⟨max A B, ?_⟩
  intro n hn size p hp odd q hq r hr diff q0 qd qn r0 rd rn q2 qv r2 rv
  let f := fun a : ℕ => 1 + a ^ n.factorization a
  have mem : r ∈ n.primeFactors.erase q := Finset.mem_erase.mpr ⟨Ne.symm diff, hr⟩
  have both : p^2 ∣ 2*n := by
    obtain ⟨positive,prod⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
    rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod positive.ne'] at prod
    rw [← prod, sq,
      ← Finset.mul_prod_erase n.primeFactors f hq]
    exact mul_dvd_mul (feeds hp qd qn) ((feeds hp rd rn).trans (Finset.dvd_prod_of_mem f mem))
  have sqn : p^2 ∣ n := ((hp.odd_of_ne_two odd).coprime_two_right.pow_left 2).dvd_of_dvd_mul_left both
  by_cases pair : n.factorization q = 1 ∧ n.factorization r = 1
  · exact (first n hn size p hp odd q hq r hr diff q0 qd qn r0 rd rn q2 qv r2 rv sqn pair).trans
      (Nat.le_max_left _ _)
  · have a := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hn.2.ne'
      (Nat.dvd_of_mem_primeFactors hq)
    have b := (Nat.prime_of_mem_primeFactors hr).factorization_pos_of_dvd hn.2.ne'
      (Nat.dvd_of_mem_primeFactors hr)
    exact (rest n hn size p hp odd q hq r hr diff q0 qd qn r0 rd rn q2 qv r2 rv sqn (by omega)).trans
      (Nat.le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2_H2_R1_H2_R1
