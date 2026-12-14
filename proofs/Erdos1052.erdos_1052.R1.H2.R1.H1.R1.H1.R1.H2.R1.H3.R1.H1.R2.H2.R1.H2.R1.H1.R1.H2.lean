import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1
-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R2.H2.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R2.H2.R1.H2.R1.H1.R1
-- Credit: @muhuuh

/-!
The hypotheses are contradictory. Since `a mod 818 = 409`, `2 ^ 409 + 1` divides `2 ^ a + 1`.
The prime `Q = 18791937710720575305760721588966789412396307` divides `2 ^ 409 + 1` (Lucas certificates below),
so `Q` is a simple prime of `n`. Then `29 ∣ Q + 1` makes `29` a simple prime, so `29 ∣ n`,
but the hypotheses allow no prime below 150 outside an explicit list that does not contain 29.
-/

namespace OMA.P_Erdos1052_409_q44_e19

theorem L (p a : ℕ) (l : List ℕ) (h : p - 1 = l.prod ∧ (∀ x ∈ l, x.Prime) ∧ (a : ZMod p) ^ (p - 1) = 1 ∧ ∀ x ∈ l, (a : ZMod p) ^ ((p - 1) / x) ≠ 1 := by simp; norm_num; reduce_mod_char; decide) : p.Prime :=
  lucas_primality p a h.2.2.1 fun q hq hd => by
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 (h.1 ▸ hd)
    exact (Nat.prime_dvd_prime_iff_eq hq (h.2.1 x hx)).1 hqx ▸ h.2.2.2 x hx

@[simp] theorem c4 : Nat.Prime 2216611 := L _ 2 [2, 3, 3, 5, 11, 2239]
@[simp] theorem c5 : Nat.Prime 4643593 := L _ 5 [2, 2, 2, 3, 191, 1013]
@[simp] theorem c3 : Nat.Prime 2215559895519021440219 := L _ 2 [2, 1129, 95327, 2216611, 4643593]
@[simp] theorem c2 : Nat.Prime 15693914088789197333748406063 := L _ 3 [2, 3, 983, 1201, 2215559895519021440219]
@[simp] theorem c1 : Nat.Prime 62775656355156789334993624253 := L _ 2 [2, 2, 15693914088789197333748406063]
@[simp] theorem c6 : Nat.Prime 76097821 := L _ 2 [2, 2, 3, 5, 613, 2069]
@[simp] theorem prime_Q : Nat.Prime 18791937710720575305760721588966789412396307 := L _ 3 [2, 3, 7, 229, 409, 76097821, 62775656355156789334993624253]

end OMA.P_Erdos1052_409_q44_e19

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one) in
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul) in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1_H2_R1_H1_R1.H2 := by
  refine ⟨0, fun n h hiff he _ _ _ _ _ _ _ b409 _ _ _ _ hlt _ _ _ _ => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.not_le.mp this)) hpos
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by simp [he])
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  rw [he] at E
  have hK3 : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, -, -, -, S7, -⟩ := facts hP hK3 E
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hd : 2 ^ 409 + 1 ∣ 2 ^ n.factorization 2 + 1 := by
    apply two_pow_add_one_dvd_of_odd_mul
    rw [Nat.factorization_def n Nat.prime_two]
    simpa using b409
  have hQd : 18791937710720575305760721588966789412396307 ∣ 2 ^ n.factorization 2 + 1 := by
    refine dvd_trans ?_ hd
    rw [show (2:ℕ) ^ 409 = (2 ^ 200) ^ 2 * 2 ^ 9 by rw [← pow_mul, ← pow_add]]
    norm_num
  have gQ := S2 18791937710720575305760721588966789412396307 OMA.P_Erdos1052_409_q44_e19.prime_Q (by norm_num) (hnz (by norm_num)) hQd
  have g29 := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 18791937710720575305760721588966789412396307 gQ (by norm_num)
  have h29 : 29 ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp g29).1).2
  have := hlt 29 (by norm_num) (by norm_num) h29
  simp at this
