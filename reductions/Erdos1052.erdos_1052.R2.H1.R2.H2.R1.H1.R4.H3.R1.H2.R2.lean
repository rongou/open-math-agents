import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Ring.GeomSum

/-! Split the odd-exponent count using the linear factor of each odd power plus one. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H2_R2

private lemma lift_dvd {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p)
    (hd : p ∣ 1 + q ^ (e % (p - 1))) : p ∣ q ^ e + 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hn : (q : ZMod p) ≠ 0 := by
    intro hz
    exact ((Nat.dvd_prime hq).mp ((ZMod.natCast_eq_zero_iff q p).mp hz)).elim
      hp.ne_one hne.symm
  have he : (q : ZMod p) ^ (e % (p - 1)) = (q : ZMod p) ^ e := by
    calc
      _ = (q : ZMod p) ^ ((e % (p - 1)) % orderOf (q : ZMod p)) :=
        (pow_mod_orderOf _ _).symm
      _ = _ := by rw [Nat.mod_mod_of_dvd _ (ZMod.orderOf_dvd_card_sub_one hn), pow_mod_orderOf]
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, he, add_comm] using hz

-- Odd-exponent prime factors in the single residue class minus one.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p % 8 = 5 →
      (n.primeFactors.filter (fun q => n.factorization q % 2 = 1 ∧ p ∣ q + 1)).card ≤ A

-- Outside that class, only the cofactor after removing q + 1 can supply p.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p % 8 = 5 →
      (n.primeFactors.filter (fun q => n.factorization q % 2 = 1 ∧ ¬ p ∣ q + 1 ∧
        p ∣ (q ^ n.factorization q + 1) / (q + 1))).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1.H2 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨A + B, ?_⟩
  intro n hn hc p hp _ hm _
  apply le_trans _ (Nat.add_le_add (ha n hn hc p hp hm) (hb n hn hc p hp hm))
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hq, ho, hne, hd⟩ := Finset.mem_filter.mp hq
  apply Finset.mem_union.mpr
  by_cases hl : p ∣ q + 1
  · exact Or.inl (Finset.mem_filter.mpr ⟨hq, ho, hl⟩)
  · refine Or.inr (Finset.mem_filter.mpr ⟨hq, ho, hl, ?_⟩)
    have hodd : Odd (n.factorization q) := Nat.odd_iff.mpr ho
    have hlin : q + 1 ∣ q ^ n.factorization q + 1 := by
      simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow q 1
    have hfull := lift_dvd hp (Nat.prime_of_mem_primeFactors hq) hne hd
    rw [← Nat.div_mul_cancel hlin] at hfull
    exact (hp.dvd_mul.mp hfull).resolve_right hl

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H2_R2
