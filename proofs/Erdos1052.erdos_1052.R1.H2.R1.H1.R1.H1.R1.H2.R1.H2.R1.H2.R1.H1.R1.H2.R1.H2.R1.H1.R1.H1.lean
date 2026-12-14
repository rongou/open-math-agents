import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)

theorem L (p a : ℕ) (f : List ℕ)
    (h : ∀ x ∈ f, x.Prime := by intro x hx; fin_cases hx <;> first | assumption | norm_num)
    (e : p - 1 = f.prod := by norm_num)
    (u : (a : ZMod p) ^ (p - 1) = 1 := by norm_num; reduce_mod_char)
    (v : ∀ x ∈ f, (a : ZMod p) ^ ((p - 1) / x) ≠ 1 := by
      intro x hx; fin_cases hx <;> norm_num <;> reduce_mod_char <;> decide) : p.Prime := by
  refine lucas_primality p a u fun q hq hd => ?_
  obtain ⟨x, hx, d⟩ := (Prime.dvd_prod_iff hq.prime).1 (e ▸ hd)
  rw [(Nat.prime_dvd_prime_iff_eq hq (h x hx)).1 d]
  exact v x hx

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  refine ⟨0, fun n h hiff _ _ _ _ hcls => ?_⟩
  have hn0 : n ≠ 0 := h.2.ne'
  obtain ⟨hP, E⟩ := kernel_balance_one h (Nat.mem_primeFactors.2 ⟨Nat.prime_three,
    (dvd_pow_self 3 two_ne_zero).trans ((hiff 3).2 rfl).2.2, hn0⟩) (by norm_num) fun r hr h2 h3 =>
    have ⟨hp, hd, _⟩ := Nat.mem_primeFactors.1 hr
    le_antisymm (not_lt.1 fun h => h3 ((hiff r).1 ⟨hp, h2, (hp.pow_dvd_iff_le_factorization hn0).2 h⟩))
      (hp.factorization_pos_of_dvd hn0 hd)
  obtain ⟨-, S2, -, -, -, S6, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  exact (S6 5 (by norm_num) (by norm_num) (by simp) _ (S2 80377573236449
    (have := L 1861971211 2 [2, 3, 3, 5, 11, 23, 81773]; L _ 3 [2, 2, 2, 2, 2, 19, 71, 1861971211])
    (by norm_num) (by simp) ((by decide +kernel : 80377573236449 ∣ 2 ^ 568 + 1).trans
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul
        (by simpa [Nat.factorization_def n Nat.prime_two] using hcls)))) (by norm_num)).elim
