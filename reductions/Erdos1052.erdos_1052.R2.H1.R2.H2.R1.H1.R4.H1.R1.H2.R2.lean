import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1

/-! Count contributing primes by their multiplicative orders modulo the receiving prime. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R2

-- Bound the number of distinct multiplicative orders attained by contributors.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → A < n.factorization p →
      ((n.primeFactors.filter (fun q => q ≠ p ∧ p ∣ 1 + q ^ n.factorization q)).image
        (fun q : ℕ => orderOf (q : ZMod p))).card ≤ A

-- Bound the multiplicity of one order at the exponents where it divides twice
-- the exponent but does not divide the exponent itself.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
    ∀ d : ℕ, (n.primeFactors.filter (fun q => q ≠ p ∧ orderOf (q : ZMod p) = d ∧
      d ∣ n.factorization q + n.factorization q ∧ ¬ d ∣ n.factorization q)).card ≤ B

lemma order_constraints {p q e : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hd : p ∣ 1 + q ^ e) :
    orderOf (q : ZMod p) ∣ e + e ∧ ¬ orderOf (q : ZMod p) ∣ e := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at hz
  have hneg : (q : ZMod p) ^ e = -1 := by linear_combination hz
  constructor
  · apply orderOf_dvd_iff_pow_eq_one.mpr
    simp [pow_add, hneg]
  · intro h
    rw [orderOf_dvd_iff_pow_eq_one.mp h] at hz
    have htwo : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by norm_num at hz ⊢ <;> exact hz)
    exact ho ((Nat.le_of_dvd (by decide) htwo).antisymm hp.two_le)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B + B * A, ?_⟩
  intro n hn hc p hp ho hm he
  specialize hA n hn hc p hp ho hm (by omega)
  specialize hB n hn hc p hp ho hm (by omega)
  let s := n.primeFactors.filter (fun q => q ≠ p ∧ p ∣ 1 + q ^ n.factorization q)
  let ord := fun q : ℕ => orderOf (q : ZMod p)
  have hf : ∀ d ∈ s.image ord, (s.filter (fun q => ord q = d)).card ≤ B := by
    intro d _
    apply le_trans _ (hB d)
    apply Finset.card_le_card
    intro q hq
    obtain ⟨hs, heq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq', hne, hd⟩ := Finset.mem_filter.mp hs
    subst d
    exact Finset.mem_filter.mpr ⟨hq', hne, rfl, order_constraints hp ho hd⟩
  calc
    s.card ≤ B * (s.image ord).card := Finset.card_le_mul_card_image s B hf
    _ ≤ B * A := Nat.mul_le_mul_left B hA
    _ ≤ A + B + B * A := by omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R2
