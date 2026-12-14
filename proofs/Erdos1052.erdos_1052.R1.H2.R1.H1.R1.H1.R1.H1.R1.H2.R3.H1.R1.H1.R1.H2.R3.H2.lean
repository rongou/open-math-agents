import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R1_H1_R1_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H1.R1.H1.R1.H2.R3.H2: the class a % (2 * 508) = 508 is empty, so A = 0 works.
-- Credit: @tugayabdulla

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R1_H1_R1_H2_R3.H2 := by
  refine ⟨0, fun n h hiff h37 _ _ _ _ _ _ _ _ hc => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  rw [h37] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hD : n.factorization 2 % (2 * 508) = 508 := by rw [ha]; exact hc
  have hd := two_pow_add_one_dvd_of_odd_mul (d := 508) hD
  rw [show (2 : ℕ) ^ 508 = (2 ^ 200) ^ 2 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 108 + 1 → x ∣ 2 ^ n.factorization 2 + 1 := fun x hx => hx.trans hd
  have g1 := S2 3108961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3108961 (by norm_num))
  have g2 := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 3108961 g1 (by norm_num)
  have g3 := S1 42013 (by norm_num) (by norm_num) (hnz (by norm_num)) 3108961 g1 (by norm_num)
  have g4 := S1 3001 (by norm_num) (by norm_num) (hnz (by norm_num)) 42013 g3 (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g2 3001 g4 (by norm_num) (by norm_num))
    (by norm_num)
