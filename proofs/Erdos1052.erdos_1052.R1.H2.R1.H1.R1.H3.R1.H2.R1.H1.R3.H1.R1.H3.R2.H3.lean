import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H3_R2
import Mathlib

lemma OMA_pud_pow_two_subset (v : ℕ) : Erdos1052.properUnitaryDivisors (2 ^ v) ⊆ {1} := by
  intro d hd
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico] at hd
  obtain ⟨⟨_, hlt⟩, hdvd, hcop⟩ := hd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  have hiv : i < v := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hlt
  rw [Finset.mem_singleton]
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0
    simp
  · exfalso
    rw [Nat.pow_div hi (by norm_num)] at hcop
    have h2a : 2 ∣ 2 ^ i := dvd_pow_self 2 hpos.ne'
    have h2b : 2 ∣ 2 ^ (v - i) := dvd_pow_self 2 (by omega)
    exact Nat.not_coprime_of_dvd_of_dvd (by norm_num) h2a h2b hcop

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H3_R2.H3 := by
  intro n hn
  obtain ⟨hsum, hpos⟩ := hn
  obtain ⟨m, hm⟩ : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  have hodd : Odd m := by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | h
    · exfalso
      apply pow_succ_padicValNat_not_dvd (p := 2) hpos.ne'
      have hk2 : n = 2 ^ (padicValNat 2 n + 1) * k := by
        calc n = 2 ^ padicValNat 2 n * m := hm
          _ = 2 ^ (padicValNat 2 n + 1) * k := by rw [hk]; ring
      exact Dvd.intro k hk2.symm
    · exact h
  have hm1 : m ≠ 1 := by
    rintro rfl
    rw [mul_one] at hm
    have hsub := OMA_pud_pow_two_subset (padicValNat 2 n)
    rw [← hm] at hsub
    have hle : ∑ i ∈ Erdos1052.properUnitaryDivisors n, i ≤ ∑ i ∈ ({1} : Finset ℕ), i :=
      Finset.sum_le_sum_of_subset hsub
    rw [hsum, Finset.sum_singleton] at hle
    have hn1 : n = 1 := by omega
    subst hn1
    simp [Erdos1052.properUnitaryDivisors] at hsum
  refine ⟨m, hodd, ?_, hm⟩
  obtain ⟨k, rfl⟩ := hodd
  omega
