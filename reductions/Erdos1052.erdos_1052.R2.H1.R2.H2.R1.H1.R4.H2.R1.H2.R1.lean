import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H2_R1
import Mathlib

/-! An even source exponent would make minus one a square modulo a prime
congruent to three modulo four. Split the remaining sources by multiplicity. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H2_R1_H2_R1

/-- Bound the simple prime factors in the residue class of minus one. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p % 8 = 3 → 2 ≤ n.factorization p →
      (n.primeFactors.filter (fun q => n.factorization q = 1 ∧ p ∣ 1 + q)).card ≤ A

/-- Bound the number of prime factors occurring to odd multiplicity at least three. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
      (n.primeFactors.filter (fun q =>
        3 ≤ n.factorization q ∧ n.factorization q % 2 = 1)).card ≤ B

private lemma source_odd {p q e : ℕ} (hp : p.Prime) (hm : p % 8 = 3)
    (hd : p ∣ 1 + q ^ (e % (p - 1))) : e % 2 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let r := e % (p - 1)
  have h0 := (ZMod.natCast_eq_zero_iff (1 + q ^ r) p).mpr hd
  push_cast at h0
  have hr : r % 2 = 1 := by
    by_contra h
    have he : r = r / 2 * 2 := by omega
    have hs : ((q : ZMod p) ^ (r / 2)) ^ 2 = -1 := by
      rw [← pow_mul, ← he]
      linear_combination h0
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one hs (by omega)
  have hd2 : 2 ∣ p - 1 := by omega
  exact (Nat.mod_mod_of_dvd e hd2).symm.trans hr

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H2_R1.H2 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨A + B, ?_⟩
  intro n hn hfour p hp _ hm he
  have hA := ha n hn hfour p hp hm he
  have hB := hb n hn hfour
  apply le_trans (Finset.card_le_card ?_) ((Finset.card_union_le _ _).trans (Nat.add_le_add hA hB))
  intro q hq
  obtain ⟨hmem, _, hd⟩ := Finset.mem_filter.mp hq
  by_cases h : n.factorization q = 1
  · apply Finset.mem_union_left
    refine Finset.mem_filter.mpr ⟨hmem, h, ?_⟩
    simpa only [h, Nat.mod_eq_of_lt (show 1 < p - 1 by omega), pow_one] using hd
  · have ho := source_odd hp hm hd
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem, by omega, ho⟩)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H2_R1_H2_R1
