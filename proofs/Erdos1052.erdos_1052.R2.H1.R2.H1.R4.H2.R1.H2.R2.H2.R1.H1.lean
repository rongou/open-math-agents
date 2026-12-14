import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H2_R1_H2_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R2.H1.R4.H2.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R4.H2.R1.H2.R2.H2.R1
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- H1 has the same text as hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R4.H2.R1.H2.R1.H2.R1, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R2.H1.R2.H1.R4.H2.R1.H2.R1.H2.R1.H1.lean

-- Step Erdos1052.erdos_1052.R2.H1.R2.H1.R4.H2.R1.H2.R1.H2.R1.H1
-- Credit: @mjsechrest2

open scoped BigOperators

namespace OMA.P_Erdos1052_H1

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
  have hsum : n + ∑ i ∈ Erdos1052.properUnitaryDivisors n, i = ∑ i ∈ insert n (Erdos1052.properUnitaryDivisors n), i := (Finset.sum_insert (f := fun i => i) hn_not_mem).symm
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

end OMA.P_Erdos1052_H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H2_R1_H2_R2_H2_R1.H1 := by
  intro n hup hn
  let a : List ℕ := n.primeFactors.toList.map (fun p => p ^ n.factorization p)
  have ha_len : a.length = n.primeFactors.card := by
    simp [a]
  have ha_prod : a.prod = n := by
    dsimp [a]
    rw [Finset.prod_map_toList]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have ha_succ : (a.map Nat.succ).prod = 2 * a.prod := by
    rw [ha_prod]
    dsimp [a]
    rw [List.map_map, Finset.prod_map_toList]
    have hcomp : (Nat.succ ∘ fun p => p ^ n.factorization p) =
        (fun p => p ^ n.factorization p + 1) := rfl
    rw [hcomp, OMA.P_Erdos1052_H1.unitary_sum_eq_prod hn, hup.1]
    omega
  exact ⟨a, ha_len, ha_prod, ha_succ⟩
