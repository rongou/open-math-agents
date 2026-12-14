import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1
-- The class is empty, so A = 0 suffices: since padicValNat 2 n % 1136 = 568,
-- 2^568 + 1 divides 2^(padicValNat 2 n) + 1. The 14-digit prime p = 80377573236449
-- divides 2^568 + 1, forcing p into the simple odd prime set P. Then 5^2 = 25 divides
-- p + 1 = 80377573236450, contradicting S6.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem lcert {p : ℕ} (a : ZMod p) (L : List ℕ) (h : p - 1 = L.prod) (h1 : a ^ (p - 1) = 1)
    (hL : ∀ q ∈ L, q.Prime) (h2 : ∀ q ∈ L, a ^ ((p - 1) / q) ≠ 1) : p.Prime := by
  refine lucas_primality p a h1 fun q hq hd => ?_
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp (h ▸ hd)
  rw [(Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx]
  exact h2 x hx

private theorem prime_1861971211 : Nat.Prime 1861971211 :=
  lcert 2 [2, 3, 3, 5, 11, 23, 81773] (by norm_num) (by reduce_mod_char) (by norm_num) (by simp; reduce_mod_char; decide)

private theorem prime_80377573236449 : Nat.Prime 80377573236449 :=
  lcert 3 [2, 2, 2, 2, 2, 19, 71, 1861971211] (by norm_num) (by reduce_mod_char) (by simp [prime_1861971211] <;> norm_num) (by simp; reduce_mod_char; decide)

private theorem k_d568 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 568 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨_, S2, _, _, _, S6, _, _⟩ := facts hP hK E
  have hdiv : 80377573236449 ∣ 2 ^ 568 + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    reduce_mod_char
  have gp : 80377573236449 ∈ P :=
    S2 80377573236449 prime_80377573236449 (by norm_num) (hnz (by norm_num)) (hdiv.trans hd)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 80377573236449 gp (by norm_num)

private theorem absurd_d568 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hcls : padicValNat 2 n % 1136 = 568) : False := by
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
  have hD : n.factorization 2 % (2 * 568) = 568 := by
    rw [ha]
    exact hcls
  exact k_d568 hP E (two_pow_add_one_dvd_of_odd_mul (d := 568) hD)

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  refine ⟨0, fun n h hiff => ?_⟩
  intro _ _ _ _ _ _ hcls
  intros
  exact (OMA.Helpers.absurd_d568 h hiff hcls).elim
