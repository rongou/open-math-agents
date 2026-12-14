import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R2
import Mathlib

/-!
With 17 the only repeated odd prime, the condition that its exponent has
2-adic valuation 19 forces `796870574081 ∣ n` and hence `9 ∣ n` via the
unitary divisor product.

The divisor of `17 ^ 524288 + 1` is the level-19 certificate from @Vioano's
reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R1.H1.R1`.
-/

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem seed_dvd : 796870574081 ∣ 1 + (17 : ℕ) ^ 524288 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
  reduce_mod_char

-- Modulo every odd prime divisor of 1 + 17^524288, the order of 17 is 2^20.
private theorem prime_divisor_lower_bound {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 1 + (17 : ℕ) ^ 524288) : 1048577 ≤ q := by
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hzero : (1 : ZMod q) + 17 ^ 524288 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
      (ZMod.natCast_eq_zero_iff _ q).mpr hd
  have hhalf : (17 : ZMod q) ^ 524288 ≠ 1 := by
    intro h
    have htwo : (2 : ZMod q) = 0 := by simpa only [h, one_add_one_eq_two] using hzero
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp htwo))
  have hfull : (17 : ZMod q) ^ 1048576 = 1 := by
    have hneg : (17 : ZMod q) ^ 524288 = -1 := eq_neg_of_add_eq_zero_right hzero
    rw [show (1048576 : ℕ) = 524288 * 2 by decide, pow_mul, hneg]
    simp
  have h19 : (2 ^ 19 : ℕ) = 524288 := by decide
  have h20 : (2 ^ (19 + 1) : ℕ) = 1048576 := by decide
  have horder : orderOf (17 : ZMod q) = 1048576 := by
    rw [← h20]
    apply orderOf_eq_prime_pow (p := 2) (n := 19)
    · simpa only [h19] using hhalf
    · simpa only [h20] using hfull
  have hnonzero : (17 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : (1048576 : ℕ) ≠ 0)] at hfull
    exact zero_ne_one hfull
  have hdiv := ZMod.orderOf_dvd_card_sub_one hnonzero
  rw [horder] at hdiv
  have hq1 := hq.one_lt
  have hle : 1048576 ≤ q - 1 := Nat.le_of_dvd (by omega) hdiv
  omega

-- Every prime divisor of a candidate in this range exceeds its square root.
private theorem prime_of_divisor {p : ℕ} (hp : 1 < p) (hodd : ¬ 2 ∣ p)
    (hsize : p < 1048577 ^ 2) (hd : p ∣ 1 + (17 : ℕ) ^ 524288) : p.Prime := by
  by_contra hcomposite
  have hmin := Nat.minFac_dvd p
  have hq2 : p.minFac ≠ 2 := fun h => hodd (h ▸ hmin)
  have hq_le := prime_divisor_lower_bound (Nat.minFac_prime hp.ne') hq2 (hmin.trans hd)
  exact (not_le_of_gt hsize)
    ((Nat.pow_le_pow_left hq_le 2).trans (Nat.minFac_sq_le_self (by omega) hcomposite))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R2.H2 := by
  refine ⟨0, ?_⟩
  intro n hn hs _ _ _ _ _ h19 _
  exfalso
  obtain ⟨hd17, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have h17 : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hd17, hn.2.ne'⟩
  have supplier (p : ℕ) (hp : p ∈ n.primeFactors) :
      1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ hp
  have hseed : 796870574081 ∣ 2 * n :=
    seed_dvd.trans ((one_add_pow_dvd_of_odd_mul (z := 17) h19).trans (supplier 17 h17))
  have hmem : 796870574081 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨prime_of_divisor (by decide) (by decide) (by decide) seed_dvd,
      (by decide : Nat.Coprime 796870574081 2).dvd_of_dvd_mul_left hseed, hn.2.ne'⟩
  have hnext := supplier _ hmem
  rw [hsimple _ hmem (by decide) (by decide), pow_one] at hnext
  have hsq : 3 ^ 2 ∣ n := (by decide : Nat.Coprime (3 ^ 2) 2).dvd_of_dvd_mul_left
    ((by decide : 3 ^ 2 ∣ 1 + 796870574081).trans hnext)
  exact (by decide : (3 : ℕ) ≠ 17) ((hs 3).mp ⟨by norm_num, by decide, hsq⟩)
