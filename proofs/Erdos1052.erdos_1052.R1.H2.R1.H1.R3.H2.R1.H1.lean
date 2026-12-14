import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R1
open Finset

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

private lemma even_up {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 1 ≤ padicValNat 2 n := by
  have hpos := hn.2
  by_contra h0
  have h2 : ¬ 2 ∣ n := fun hd => by
    have := (Nat.prime_two.dvd_iff_one_le_factorization hpos.ne').mp hd
    rw [Nat.factorization_def n Nat.prime_two] at this; omega
  have hflt : n.primeFactors.filter (· ≠ 2) = n.primeFactors :=
    filter_eq_self.mpr fun p hp hp2 => absurd (hp2 ▸ Nat.dvd_of_mem_primeFactors hp) h2
  have hc := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
  rw [hflt, Nat.eq_zero_of_not_pos h0] at hc
  have hne1 : n ≠ 1 := by
    rintro rfl; simp [Erdos1052.IsUnitaryPerfect, Erdos1052.properUnitaryDivisors] at hn
  have hc1 : n.primeFactors.card = 1 :=
    le_antisymm hc (card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega)))
  obtain ⟨q, hq⟩ := card_eq_one.mp hc1
  have hbal := prod_eq_two_mul hn
  have hself := prod_primeFactors_pow_self hpos.ne'
  rw [hq, prod_singleton] at hbal hself; omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R1.H1 := by
  intro n hn S hS P
  set a := padicValNat 2 n
  have ha1 : 1 ≤ a := even_up hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have haeq : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have h2m : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hS_eq : S = n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) := by
    ext p; rw [hS, mem_filter, Nat.mem_primeFactors]
    refine ⟨fun ⟨hp, hp2, hsq⟩ => ?_, fun ⟨⟨hp, hpn, _⟩, hp2, hne1⟩ => ?_⟩
    · have := (hp.pow_dvd_iff_le_factorization hn0).mp hsq
      exact ⟨⟨hp, (dvd_pow_self p (by decide)).trans hsq, hn0⟩, hp2, by omega⟩
    · have := hp.factorization_pos_of_dvd hn0 hpn
      exact ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩
  have hodd : n.primeFactors.erase 2 = S ∪ P := by
    rw [hS_eq]; ext p
    simp only [P, mem_erase, mem_union, mem_filter]; tauto
  have hdisj : Disjoint S P := by
    rw [hS_eq]; exact disjoint_left.mpr fun p hpS hpP =>
      (mem_filter.mp hpS).2.2 (mem_filter.mp hpP).2.2
  have hlhs : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
      (1 + 2 ^ a) * (∏ q ∈ S, (1 + q ^ n.factorization q)) * ∏ p ∈ P, (1 + p) := by
    rw [← mul_prod_erase _ _ h2m, haeq, hodd, prod_union hdisj, ← mul_assoc]
    congr 1
    exact prod_congr rfl fun p hp => by rw [(mem_filter.mp hp).2.2, pow_one]
  have hrhs : 2 * n = 2 ^ (a + 1) * (∏ q ∈ S, q ^ n.factorization q) * ∏ p ∈ P, p := by
    conv_lhs => rw [← prod_primeFactors_pow_self hn0]
    rw [← mul_prod_erase _ _ h2m, haeq, hodd, prod_union hdisj]
    have hP1 : ∏ p ∈ P, p ^ n.factorization p = ∏ p ∈ P, p :=
      prod_congr rfl fun p hp => by rw [(mem_filter.mp hp).2.2, pow_one]
    rw [hP1, pow_succ]; ring
  have hsub : S ∪ P ⊆ n.primeFactors.filter (· ≠ 2) := by
    rw [← hodd]; exact fun p hp =>
      mem_filter.mpr ⟨mem_of_mem_erase hp, ne_of_mem_erase hp⟩
  refine ⟨ha1, hlhs.symm.trans ((prod_eq_two_mul hn).trans hrhs), ?_⟩
  rw [← card_union_of_disjoint hdisj]
  exact (card_le_card hsub).trans (OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn)
