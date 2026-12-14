import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R1_H3_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R2.H3.R1.H3.R2.H1
-- Credit: @mjsechrest2

open scoped BigOperators

namespace OMA.P_Erdos1052_R2_H1

private lemma prod_pow_primeFactors_eq {n : ℕ} (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p).primeFactors = T := by
  ext q
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hq, hdvd, _⟩
    have hex : ∃ p ∈ T, q ∣ p ^ n.factorization p :=
      hq.prime.exists_mem_finset_dvd hdvd
    obtain ⟨p, hpT, hqp⟩ := hex
    have hp := Nat.prime_of_mem_primeFactors (hT hpT)
    have hq_eq_p : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp)
    rwa [hq_eq_p]
  · intro hqT
    have hq := Nat.prime_of_mem_primeFactors (hT hqT)
    have hpos : 0 < n.factorization q :=
      hq.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors (hT hqT))
    refine ⟨hq, ?_, ?_⟩
    · exact dvd_trans (dvd_pow_self q hpos.ne') (Finset.dvd_prod_of_mem _ hqT)
    · exact (Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hT hp)).pos _).ne'

private lemma prod_pow_eq_of_unitary {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (hcop : d.Coprime (n / d)) :
    ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd) hd_pos
  have hfac : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd_d : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hnot_dvd : ¬ p ∣ n / d := by
      intro hp_nd
      have hp_gcd : p ∣ Nat.gcd d (n / d) := Nat.dvd_gcd hp_dvd_d hp_nd
      rw [hcop.gcd_eq_one] at hp_gcd
      exact hp_prime.not_dvd_one hp_gcd
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd
    rw [← hmul, Nat.factorization_mul hd_pos.ne' hnd_pos.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnot_dvd, add_zero]
  rw [Finset.prod_congr rfl fun p hp => by rw [hfac p hp]]
  exact (Nat.prod_primeFactors_pow_factorization hd_pos.ne').symm

private lemma unitary_sum_eq_prod {n : ℕ} (hn : 0 < n) :
    ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) =
      n + ∑ i ∈ Erdos1052.properUnitaryDivisors n, i := by
  have h1 : ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) =
      ∑ T ∈ n.primeFactors.powerset, ∏ p ∈ T, p ^ n.factorization p := by
    conv_lhs =>
      arg 2; ext p
      rw [add_comm]
    rw [Finset.prod_one_add]
  rw [h1]
  have hn_not_mem : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have hsum : n + ∑ i ∈ Erdos1052.properUnitaryDivisors n, i =
      ∑ i ∈ insert n (Erdos1052.properUnitaryDivisors n), i :=
    (Finset.sum_insert (f := fun i => i) hn_not_mem).symm
  rw [hsum]
  symm
  apply Finset.sum_bij' (fun d _ => d.primeFactors) (fun T _ => ∏ p ∈ T, p ^ n.factorization p)
  · intro d hd
    rw [Finset.mem_powerset]
    have hd_dvd : d ∣ n := by
      simp only [Finset.mem_insert, Erdos1052.properUnitaryDivisors, Finset.mem_filter,
        Finset.mem_Ico] at hd
      rcases hd with hd_eq | ⟨_, hdvd, _⟩
      · rw [hd_eq]
      · exact hdvd
    exact Nat.primeFactors_mono hd_dvd hn.ne'
  · intro T hT
    rw [Finset.mem_powerset] at hT
    set d := ∏ p ∈ T, p ^ n.factorization p
    set e := ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p
    have hde : d * e = n := by
      dsimp [d, e]
      rw [mul_comm, Finset.prod_sdiff hT]
      exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
    have hd_pos : 0 < d :=
      Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hT hp)).pos _
    have hd_dvd : d ∣ n := ⟨e, hde.symm⟩
    have hdiv : n / d = e := by
      rw [← hde, Nat.mul_div_cancel_left e hd_pos]
    have hcop : d.Coprime e := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨q, hq, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
      have hqd : q ∣ d := dvd_trans hq_dvd (Nat.gcd_dvd_left d e)
      have hqe : q ∣ e := dvd_trans hq_dvd (Nat.gcd_dvd_right d e)
      have hqT : q ∈ T := by
        rw [← prod_pow_primeFactors_eq hn T hT]
        exact Nat.mem_primeFactors.mpr ⟨hq, hqd, hd_pos.ne'⟩
      have he_pos : 0 < e :=
        Finset.prod_pos fun p hp =>
          pow_pos (Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp)).pos _
      have hqsdiff : q ∈ n.primeFactors \ T := by
        rw [← prod_pow_primeFactors_eq hn (n.primeFactors \ T) Finset.sdiff_subset]
        exact Nat.mem_primeFactors.mpr ⟨hq, hqe, he_pos.ne'⟩
      exact (Finset.mem_sdiff.mp hqsdiff).2 hqT
    have hd_le : d ≤ n := Nat.le_of_dvd hn hd_dvd
    rw [Finset.mem_insert]
    rcases eq_or_lt_of_le hd_le with hd_eq | hd_lt
    · left; exact hd_eq
    · right
      simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨hd_pos, hd_lt⟩, hd_dvd, hdiv ▸ hcop⟩
  · intro d hd
    simp only [Finset.mem_insert, Erdos1052.properUnitaryDivisors, Finset.mem_filter,
      Finset.mem_Ico] at hd
    rcases hd with hd_eq | ⟨_, hdvd, hcop⟩
    · rw [hd_eq]; exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
    · exact prod_pow_eq_of_unitary hn hdvd hcop
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact prod_pow_primeFactors_eq hn T hT
  · intro d hd
    simp only [Finset.mem_insert, Erdos1052.properUnitaryDivisors, Finset.mem_filter,
      Finset.mem_Ico] at hd
    rcases hd with hd_eq | ⟨_, hdvd, hcop⟩
    · rw [hd_eq]; exact Nat.prod_primeFactors_pow_factorization hn.ne'
    · exact (prod_pow_eq_of_unitary hn hdvd hcop).symm

end OMA.P_Erdos1052_R2_H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R1_H3_R2.H1 := by
  intro n hup hv2 S hS
  have hn : 0 < n := hup.2
  have hS_sub : S ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨hp_prime, hp2, hp2_dvd⟩ := (hS p).mp hp
    rw [Finset.mem_erase, Nat.mem_primeFactors]
    exact ⟨hp2, hp_prime, dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hp2_dvd, hn.ne'⟩
  have hS_fac : ∀ z ∈ S, 2 ≤ n.factorization z := by
    intro z hz
    obtain ⟨hz_prime, _, hz2_dvd⟩ := (hS z).mp hz
    have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hz_prime.ne_zero) hn.ne').mpr hz2_dvd z
    rw [hz_prime.factorization_pow, Finsupp.single_eq_same] at hle
    exact hle
  have h2_fac : 1 ≤ n.factorization 2 := by
    rwa [Nat.factorization_def n Nat.prime_two]
  have h2_mem : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨Nat.prime_two, ?_, hn.ne'⟩
    exact (Nat.prime_two.dvd_iff_one_le_factorization hn.ne').mpr h2_fac
  have hprod_nat : ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n := by
    rw [OMA.P_Erdos1052_R2_H1.unitary_sum_eq_prod hn, hup.1]
    omega
  have hprod_rat : ∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) = 2 := by
    have h1 : ∀ p ∈ n.primeFactors,
        (1 + ((p : ℚ) ^ n.factorization p)⁻¹) =
          (((p ^ n.factorization p + 1 : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ)) := by
      intro p hp
      have hp_pos : (0 : ℚ) < ((p ^ n.factorization p : ℕ) : ℚ) := by
        exact_mod_cast pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
      push_cast
      field_simp [hp_pos.ne']
    rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib]
    have hnum : (∏ p ∈ n.primeFactors, ((p ^ n.factorization p + 1 : ℕ) : ℚ)) = (2 * n : ℚ) := by
      exact_mod_cast hprod_nat
    have hden : (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) = (n : ℚ) := by
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.ne').symm
    rw [hnum, hden]
    have hn_q : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp [hn_q]
  have hsplit : (1 + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) = 2 := by
    have := Finset.mul_prod_erase n.primeFactors (fun p => (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) h2_mem
    simpa [hprod_rat] using this
  set P := ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)
  have h2pow_ge : (2 : ℚ) ≤ (2 : ℚ) ^ n.factorization 2 := by
    have : 2 ≤ 2 ^ n.factorization 2 := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) h2_fac
    exact_mod_cast this
  have h2pow_pos : (0 : ℚ) < (2 : ℚ) ^ n.factorization 2 := by positivity
  have hinv_pos : (0 : ℚ) < ((2 : ℚ) ^ n.factorization 2)⁻¹ := inv_pos.mpr h2pow_pos
  have hinv_le : ((2 : ℚ) ^ n.factorization 2)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) h2pow_ge
  have hP_pos : 0 < P := by
    apply Finset.prod_pos
    intro p hp
    have hp_pos : (0 : ℚ) < ((p : ℚ) ^ n.factorization p)⁻¹ := by
      have : (0 : ℚ) < (p : ℚ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).pos
      positivity
    linarith
  refine ⟨hS_sub, hS_fac, ?_, ?_⟩
  · nlinarith
  · nlinarith
