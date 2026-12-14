import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R3_H2_R2

/-! Group the odd prime divisors of a source sum by the multiplicative order of its base. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R3_H2_R2_H2_R1

/-- Bound the number of divisors introduced by doubling a source exponent. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q ∈ n.primeFactors,
    let a := n.factorization q
    ((2 * a).divisors.filter fun d => ¬ d ∣ a).card ≤ A

/-- Bound the number of odd primes at which the source has one specified order. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q ∈ n.primeFactors,
    ∀ d : ℕ, d ∣ 2 * n.factorization q → ¬ d ∣ n.factorization q →
      ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ orderOf (q : ZMod p) = d) →
        S.card ≤ C

lemma order_constraints {p q a : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hd : p ∣ 1 + q ^ a) :
    orderOf (q : ZMod p) ∣ 2 * a ∧ ¬ orderOf (q : ZMod p) ∣ a := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at hz
  have hm : (q : ZMod p) ^ a = -1 := by linear_combination hz
  constructor
  · apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm, pow_mul, hm]
    ring
  · intro h
    have he := orderOf_dvd_iff_pow_eq_one.mp h
    have htwo : ((2 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination hm - he
    exact ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp htwo))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R3_H2_R2.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨C, hC⟩
  refine ⟨A * C, fun n hn q hq => ?_⟩
  let a := n.factorization q
  let D := (2 * a).divisors.filter fun d => ¬ d ∣ a
  let P := (1 + q ^ a).primeFactors.erase 2
  let F := fun d : ℕ => P.filter fun p => orderOf (q : ZMod p) = d
  have ha : a ≠ 0 := Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hq)
  have hcover : P ⊆ D.biUnion F := by
    intro p hp
    obtain ⟨ho, hf⟩ := Finset.mem_erase.mp hp
    obtain ⟨hd, hnd⟩ := order_constraints (Nat.prime_of_mem_primeFactors hf) ho
      (Nat.dvd_of_mem_primeFactors hf)
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hd, by positivity⟩, hnd⟩, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  have hcount (d : ℕ) (hd : d ∈ D) : (F d).card ≤ C := by
    obtain ⟨hdiv, hnd⟩ := Finset.mem_filter.mp hd
    apply hC n hn q hq d (Nat.mem_divisors.mp hdiv).1 hnd
    intro p hp
    obtain ⟨hpP, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨ho, hf⟩ := Finset.mem_erase.mp hpP
    exact ⟨Nat.prime_of_mem_primeFactors hf, ho, he⟩
  calc
    P.card ≤ (D.biUnion F).card := Finset.card_le_card hcover
    _ ≤ ∑ d ∈ D, (F d).card := Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ D, C := Finset.sum_le_sum hcount
    _ = D.card * C := by simp
    _ ≤ A * C := Nat.mul_le_mul_right C (hA n hn q hq)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R3_H2_R2_H2_R1
