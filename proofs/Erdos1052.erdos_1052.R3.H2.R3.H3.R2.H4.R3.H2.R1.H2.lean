import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R3_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R3.H2.R3.H3.R2.H4.R3.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R3.H2.R3.H3.R2.H4.R3.H2.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Finset
open scoped BigOperators


namespace OMA.AuxStep

lemma growth (a : ℕ) (ha : 4 ≤ a) : a ^ 2 ≤ 2 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a ha ih =>
    rw [pow_succ 2]
    nlinarith

lemma seed_dvd (B a : ℕ) (ha : 0 < a)
    (h : ∀ p ∈ (2 ^ a + 1).primeFactors, p ≤ B) :
    2 ^ a + 1 ∣ (2 ^ (2 * B.factorial) - 1) * a := by
  let m := 2 * B.factorial
  have hm : 0 < m := Nat.mul_pos (by decide) (Nat.factorial_pos B)
  have ht : 1 < 2 ^ m := one_lt_pow₀ (by decide) hm.ne'
  have hc : 0 < 2 ^ m - 1 := by omega
  have hs : 2 ^ a + 1 ∣ (2 ^ m) ^ a - 1 := by
    rw [← pow_mul, Nat.mul_comm m a, pow_mul]
    apply dvd_trans _ (Nat.pow_sub_one_dvd_pow_sub_one (2 ^ a) (show 2 ∣ m from dvd_mul_right _ _))
    refine ⟨2 ^ a - 1, ?_⟩
    rw [Nat.mul_sub, mul_one]
    have he : (2 ^ a + 1) * 2 ^ a = (2 ^ a) ^ 2 + 2 ^ a := by ring
    rw [he]
    omega
  apply (Nat.factorization_le_iff_dvd (by positivity) (Nat.mul_pos hc ha).ne').mp
  intro p
  by_cases hp : p ∈ (2 ^ a + 1).primeFactors
  · have prime := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨prime⟩
    have hn : ¬ p ∣ 2 := by
      intro hd
      have hd' := Nat.dvd_sub (Nat.dvd_of_mem_primeFactors hp) (dvd_pow hd ha.ne')
      simp [prime.ne_one] at hd'
    have ho := prime.odd_of_ne_two (fun he => hn (dvd_of_eq he))
    have hf := Nat.ModEq.pow_card_sub_one_eq_one prime (prime.coprime_iff_not_dvd.mpr hn).symm
    have hd : p ∣ 2 ^ m - 1 := by
      have hp2 := prime.two_le
      have hb := h p hp
      exact dvd_trans ((Nat.modEq_iff_dvd' (show 0 < (2 : ℕ) ^ (p - 1) by positivity)).mp hf.symm)
        (Nat.pow_sub_one_dvd_pow_sub_one 2
          (dvd_mul_of_dvd_right (Nat.dvd_factorial (by omega) (by omega)) 2))
    have hl := padicValNat.pow_sub_pow ho ht hd (fun he => hn (prime.dvd_of_dvd_pow he)) ha.ne'
    rw [one_pow] at hl
    have hz : (2 ^ m) ^ a - 1 ≠ 0 := by
      have := one_lt_pow₀ ht ha.ne'
      omega
    apply ((Nat.factorization_le_iff_dvd (by positivity) hz).mpr hs p).trans
    change _ ≤ ((2 ^ m - 1) * a).factorization p
    rw [Nat.factorization_mul hc.ne' ha.ne', Finsupp.add_apply,
      Nat.factorization_def _ prime, Nat.factorization_def _ prime, Nat.factorization_def _ prime, hl]
  · have he : (2 ^ a + 1).factorization p = 0 := by
      exact of_not_not fun hne => hp (Finsupp.mem_support_iff.mpr hne)
    rw [he]
    exact Nat.zero_le _

end OMA.AuxStep

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R3_H2_R1.H2 := by
  intro B
  let C := 2 ^ (2 * B.factorial) - 1
  refine (Set.finite_Iic (max 4 C)).subset ?_
  intro a ha
  change a ≤ max 4 C
  by_contra! h
  obtain ⟨h4, hC⟩ := max_lt_iff.mp h
  have ht : 1 < (2 : ℕ) ^ (2 * B.factorial) :=
    one_lt_pow₀ (by decide) (Nat.mul_pos (by decide) (Nat.factorial_pos B)).ne'
  have hc : 0 < C := Nat.sub_pos_of_lt ht
  have hdiv := OMA.AuxStep.seed_dvd B a (by omega) ha
  have hu : 2 ^ a + 1 ≤ C * a := Nat.le_of_dvd (Nat.mul_pos hc (by omega)) hdiv
  have hg := OMA.AuxStep.growth a h4.le
  nlinarith
