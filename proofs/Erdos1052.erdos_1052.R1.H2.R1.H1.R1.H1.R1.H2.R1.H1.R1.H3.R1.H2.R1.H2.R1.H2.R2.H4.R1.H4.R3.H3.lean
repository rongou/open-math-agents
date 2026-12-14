import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1_H4_R3
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar
/- References:
M. V. Subbarao and L. J. Warren, Unitary Perfect Numbers (1966), https://doi.org/10.4153/CMB-1966-018-4.
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R4.H1.R1.H3.R2.lean (2026), term_dvd, simple_exponent, and separate_sources.
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R4.H1.R1.H3.R2.lean
-/

/-! Each of the four residue classes forces a repeated odd prime greater than three. -/

namespace OMA.UnitaryPerfectResidues571To641

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

private abbrev OnlyThreeRepeated (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3

private theorem term_dvd {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) : 1 + p ^ n.factorization p ∣ 2 * n := by
  rw [← prod_eq_two_mul hn]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hd, hn.2.ne'⟩)

private theorem simple_exponent {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : OnlyThreeRepeated n) (hp : p.Prime) (hgt : 3 < p) (hd : p ∣ n) :
    n.factorization p = 1 := by
  have hpos := hp.factorization_pos_of_dvd hn.2.ne' hd
  have hlt : ¬ 2 ≤ n.factorization p := fun h =>
    (by omega : p ≠ 3) ((hrep p).mp
      ⟨hp, by omega, (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
  omega

private theorem coprime_two {p : ℕ} (hp : p.Prime) (hgt : 3 < p) :
    p.Coprime 2 :=
  (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)

private theorem seed_dvd {n d p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hd : 0 < d)
    (ha : padicValNat 2 n % (2 * d) = d)
    (hp : p.Prime) (hgt : 3 < p) (hseed : p ∣ 2 ^ d + 1) : p ∣ n := by
  have hpos := (Nat.mod_le (padicValNat 2 n) (2 * d))
  rw [ha, ← Nat.factorization_def n Nat.prime_two] at hpos
  have htwo : 2 ∣ n := by
    simpa only [pow_one] using
      (Nat.prime_two.pow_dvd_iff_le_factorization hn.2.ne').mpr
        (show 1 ≤ n.factorization 2 by omega)
  have hterm := term_dvd hn Nat.prime_two htwo
  rw [Nat.factorization_def n Nat.prime_two, Nat.add_comm 1] at hterm
  exact (coprime_two hp hgt).dvd_of_dvd_mul_left ((hseed.trans ((two_pow_add_one_dvd_of_odd_mul ha).trans hterm)))

private theorem succ_dvd {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : OnlyThreeRepeated n) (hp : p.Prime) (hgt : 3 < p) (hd : p ∣ n) :
    p + 1 ∣ 2 * n := by
  simpa only [simple_exponent hn hrep hp hgt hd, pow_one, Nat.add_comm 1] using term_dvd hn hp hd

private theorem forbid_square {n r : ℕ} (hrep : OnlyThreeRepeated n)
    (hr : r.Prime) (hgt : 3 < r) (hd : r ^ 2 ∣ 2 * n) : False :=
  (by omega : r ≠ 3) ((hrep r).mp
    ⟨hr, by omega, ((coprime_two hr hgt).pow_left 2).dvd_of_dvd_mul_left hd⟩)

private theorem forbid_two_sources {n p q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : OnlyThreeRepeated n) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpgt : 3 < p) (hqgt : 3 < q) (hpn : p ∣ n) (hqn : q ∣ n)
    (hr : r.Prime) (hrgt : 3 < r) (hrp : r ∣ p + 1) (hrq : r ∣ q + 1) : False := by
  have hpair : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩
  have hprod := Finset.prod_dvd_prod_of_subset {p, q} n.primeFactors
    (fun x => 1 + x ^ n.factorization x) hpair
  rw [Finset.prod_pair hpq, prod_eq_two_mul hn,
    simple_exponent hn hrep hp hpgt hpn, simple_exponent hn hrep hq hqgt hqn, pow_one, pow_one,
    Nat.add_comm 1 p, Nat.add_comm 1 q] at hprod
  have hsq : r ^ 2 ∣ (p + 1) * (q + 1) := by
    simpa only [pow_two] using Nat.mul_dvd_mul hrp hrq
  exact forbid_square hrep hr hrgt (hsq.trans hprod)

end OMA.UnitaryPerfectResidues571To641

open OMA.UnitaryPerfectResidues571To641

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1_H4_R3.H3 := by
  refine ⟨0, ?_⟩
  intro n hn hrep
  rintro ⟨k, hk, ha⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  exfalso
  rcases hk with rfl | rfl | rfl | rfl
  · have hseed : 164449 ∣ (2 : ℕ) ^ 4568 + 1 := by
      apply (ZMod.natCast_eq_zero_iff _ 164449).mp
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      reduce_mod_char
    have hp : Nat.Prime 164449 := by norm_num
    have hpn := seed_dvd hn (by decide : 0 < 4568) ha hp (by decide) hseed
    exact forbid_square hrep Nat.prime_five (by decide)
      ((by decide : 5 ^ 2 ∣ 164449 + 1).trans (succ_dvd hn hrep hp (by decide) hpn))
  · have hseed : 16180193 ∣ (2 : ℕ) ^ 4856 + 1 := by
      apply (ZMod.natCast_eq_zero_iff _ 16180193).mp
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      reduce_mod_char
    have hp : Nat.Prime 16180193 := by norm_num
    have hq : Nat.Prime 2696699 := by norm_num
    have hpn := seed_dvd hn (by decide : 0 < 4856) ha hp (by decide) hseed
    have hqn := (coprime_two hq (by decide)).dvd_of_dvd_mul_left
      ((by decide : 2696699 ∣ 16180193 + 1).trans (succ_dvd hn hrep hp (by decide) hpn))
    exact forbid_square hrep Nat.prime_five (by decide)
      ((by decide : 5 ^ 2 ∣ 2696699 + 1).trans (succ_dvd hn hrep hq (by decide) hqn))
  · have hseed : 39233 ∣ (2 : ℕ) ^ 4904 + 1 := by
      apply (ZMod.natCast_eq_zero_iff _ 39233).mp
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      reduce_mod_char
    have hp : Nat.Prime 39233 := by norm_num
    have hpn := seed_dvd hn (by decide : 0 < 4904) ha hp (by decide) hseed
    have hsucc := succ_dvd hn hrep hp (by decide) hpn
    have hp₁ : Nat.Prime 13 := by norm_num
    have hp₂ : Nat.Prime 503 := by norm_num
    have hn₁ := (coprime_two hp₁ (by decide)).dvd_of_dvd_mul_left
      ((by decide : 13 ∣ 39233 + 1).trans hsucc)
    have hn₂ := (coprime_two hp₂ (by decide)).dvd_of_dvd_mul_left
      ((by decide : 503 ∣ 39233 + 1).trans hsucc)
    exact forbid_two_sources hn hrep hp₁ hp₂ (by decide) (by decide) (by decide) hn₁ hn₂
      (show Nat.Prime 7 by norm_num) (by decide) (by decide) (by decide)
  · have hseed : 2522977 ∣ (2 : ℕ) ^ 5128 + 1 := by
      apply (ZMod.natCast_eq_zero_iff _ 2522977).mp
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      reduce_mod_char
    have hp : Nat.Prime 2522977 := by norm_num
    have hq : Nat.Prime 1261489 := by norm_num
    have hr : Nat.Prime 1249 := by norm_num
    have hpn := seed_dvd hn (by decide : 0 < 5128) ha hp (by decide) hseed
    have hqn := (coprime_two hq (by decide)).dvd_of_dvd_mul_left
      ((by decide : 1261489 ∣ 2522977 + 1).trans (succ_dvd hn hrep hp (by decide) hpn))
    have hrn := (coprime_two hr (by decide)).dvd_of_dvd_mul_left
      ((by decide : 1249 ∣ 1261489 + 1).trans (succ_dvd hn hrep hq (by decide) hqn))
    exact forbid_square hrep Nat.prime_five (by decide)
      ((by decide : 5 ^ 2 ∣ 1249 + 1).trans (succ_dvd hn hrep hr (by decide) hrn))

