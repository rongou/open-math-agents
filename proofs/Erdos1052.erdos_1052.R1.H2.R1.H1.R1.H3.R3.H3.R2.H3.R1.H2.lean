import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R2_H3_R1
import Mathlib

/-! Divisibility consequences of the unitary-divisor product formula. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R2_H3_R1.H2 := by
  intro n hn S _ _ _ _ _ ha _ hsum _ _ _
  let a := padicValNat 2 n
  have hn0 : n ≠ 0 := hn.2.ne'
  have ha0 : a ≠ 0 := by
    change 4 ≤ a at ha
    omega
  have hfac : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have hpow : 2 ^ a ∣ n := by
    rw [← hfac]
    exact Nat.ordProj_dvd n 2
  have heven : 2 ∣ 2 ^ a := dvd_pow_self 2 ha0
  have htwo : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven.trans hpow, hn0⟩
  have hterm (q : ℕ) (hq : q ∈ n.primeFactors) : 1 + q ^ n.factorization q ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3.prod_eq_two_mul_up hn]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hq
  refine ⟨?_, ?_, ?_⟩
  · have hodd : (1 + 2 ^ a).Coprime 2 := by
      rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
      intro hd
      exact Nat.prime_two.not_dvd_one (by simpa using Nat.dvd_sub hd heven)
    have hd := hterm 2 htwo
    rw [hfac] at hd
    have hn_split : 2 ^ a * (n / 2 ^ a) = n := Nat.mul_div_cancel' hpow
    apply (hodd.pow_right a).dvd_of_dvd_mul_left
    rw [hn_split]
    exact hodd.dvd_of_dvd_mul_left hd
  · simpa only [Nat.factorization_def _ Nat.prime_two] using hsum
  · intro q hq r hr hr2 hd
    have hrn : r ∣ n :=
      ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).dvd_of_dvd_mul_left
        (hd.trans (hterm q (Finset.mem_erase.mp hq).2))
    refine ⟨Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩⟩, ?_⟩
    rintro rfl
    have he : n.factorization r ≠ 0 := (hr.factorization_pos_of_dvd hn0 hrn).ne'
    exact hr.not_dvd_one (by simpa using Nat.dvd_sub hd (dvd_pow_self r he))
