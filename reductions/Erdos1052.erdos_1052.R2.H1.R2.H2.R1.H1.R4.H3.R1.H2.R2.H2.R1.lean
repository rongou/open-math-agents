import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H2_R2

/-! Count odd-exponent contributors by the multiplicative order of the negative residue. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H2_R2_H2_R1

private lemma compatible {p q e : ℕ} (ho : e % 2 = 1) (hl : ¬ p ∣ q + 1)
    (hd : p ∣ (q ^ e + 1) / (q + 1)) :
    orderOf (-(q : ZMod p)) ≠ 1 ∧ orderOf (-(q : ZMod p)) ∣ e := by
  have oddE := Nat.odd_iff.mpr ho
  have hlin : q + 1 ∣ q ^ e + 1 := by
    simpa only [one_pow] using oddE.nat_add_dvd_pow_add_pow q 1
  have hall : p ∣ q ^ e + 1 := by
    simpa only [Nat.div_mul_cancel hlin] using dvd_mul_of_dvd_left hd (q + 1)
  constructor
  · intro h
    apply hl
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -(orderOf_eq_one_iff.mp h)
  · apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [oddE.neg_pow]
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hall
    push_cast at hz
    linear_combination -hz

-- Count the distinct nontrivial orders realized at compatible exponents.
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p % 8 = 5 →
      ((n.primeFactors.filter (fun q => n.factorization q % 2 = 1 ∧
          orderOf (-(q : ZMod p)) ≠ 1 ∧ orderOf (-(q : ZMod p)) ∣ n.factorization q)).image (fun q : ℕ => orderOf (-(q : ZMod p)))).card ≤ K

-- Bound the multiplicity of one prescribed order.
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p % 8 = 5 →
      ∀ d : ℕ, d ≠ 1 →
        (n.primeFactors.filter (fun q => n.factorization q % 2 = 1 ∧
          d ∣ n.factorization q ∧ orderOf (-(q : ZMod p)) = d)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H2_R2.H2 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨B * A, ?_⟩
  intro n hn hc p hp hm
  classical
  let f := fun q : ℕ => orderOf (-(q : ZMod p))
  let s := n.primeFactors.filter (fun q => n.factorization q % 2 = 1 ∧
    f q ≠ 1 ∧ f q ∣ n.factorization q)
  apply le_trans (b := s.card)
  · apply Finset.card_le_card
    intro q hq
    obtain ⟨hq, ho, hl, hd⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hq, ho, compatible ho hl hd⟩
  apply le_trans (Finset.card_le_mul_card_image (f := f) s B ?_)
    (Nat.mul_le_mul_left B (ha n hn hc p hp hm))
  intro d hd
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hd
  have hne := (Finset.mem_filter.mp hr).2.2.1
  apply le_trans _ (hb n hn hc p hp hm (f r) hne)
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hs, heq⟩ := Finset.mem_filter.mp hq
  obtain ⟨hq, ho, _, hdvd⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨hq, ho, heq ▸ hdvd, heq⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H2_R2_H2_R1
