import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H1_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H1.R1
-- Credit: @Carson1903

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H1_R1
  (odd_multiple_factor component_divisor)

theorem L (p a : ℕ) (l : List ℕ) (h : p - 1 = l.prod ∧ (∀ x ∈ l, x.Prime) ∧ (a : ZMod p) ^ (p - 1) = 1 ∧ ∀ x ∈ l, (a : ZMod p) ^ ((p - 1) / x) ≠ 1 := by simp; norm_num; reduce_mod_char; decide) : p.Prime :=
  lucas_primality p a h.2.2.1 fun q hq hd => by
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 (h.1 ▸ hd)
    exact (Nat.prime_dvd_prime_iff_eq hq (h.2.1 x hx)).1 hqx ▸ h.2.2.2 x hx

@[simp] theorem c2 : Nat.Prime 131032285291 := L _ 2 [2, 3, 3, 5, 32363, 44987]
@[simp] theorem prime_6813678835133 : Nat.Prime 6813678835133 := L _ 2 [2, 2, 13, 131032285291]
@[simp] theorem c3 : Nat.Prime 31618624099079 := L _ 17 [2, 1789, 10079, 876769]
@[simp] theorem c8 : Nat.Prime 1604753 := L _ 3 [2, 2, 2, 2, 100297]
@[simp] theorem c7 : Nat.Prime 41723579 := L _ 2 [2, 13, 1604753]
@[simp] theorem c6 : Nat.Prime 83447159 := L _ 11 [2, 41723579]
@[simp] theorem c5 : Nat.Prime 25353082741699 := L _ 2 [2, 3, 3, 16879, 83447159]
@[simp] theorem c9 : Nat.Prime 10608557 := L _ 2 [2, 2, 7, 223, 1699]
@[simp] theorem c13 : Nat.Prime 10948139 := L _ 2 [2, 23, 29, 29, 283]
@[simp] theorem c12 : Nat.Prime 6130957841 := L _ 3 [2, 2, 2, 2, 5, 7, 10948139]
@[simp] theorem c11 : Nat.Prime 220714482277 := L _ 5 [2, 2, 3, 3, 6130957841]
@[simp] theorem c10 : Nat.Prime 9243081088796207 := L _ 5 [2, 20939, 220714482277]
@[simp] theorem c4 : Nat.Prime 1057372046781162536274034354686893329625329 := L _ 11 [2, 2, 2, 2, 3, 8861, 10608557, 25353082741699, 9243081088796207]
@[simp] theorem prime_93461639715357977769163558199606896584051237541638188580280321 : Nat.Prime 93461639715357977769163558199606896584051237541638188580280321 := L _ 43 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 13, 31618624099079, 1057372046781162536274034354686893329625329]

private lemma solve_f8 {n w : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hmin : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (h5 : 5 ∣ n)
    (h48 : 48 ≤ padicValNat 2 n)
    (ha : padicValNat 2 n % 512 = 256)
    (hSw : S = {1238926361552897, w}) (hwhi : w ≤ 25000) : False := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hs
  let P : ℕ := 93461639715357977769163558199606896584051237541638188580280321
  let R : ℕ := 6813678835133
  have hPprime : P.Prime := prime_93461639715357977769163558199606896584051237541638188580280321
  have hRprime : R.Prime := prime_6813678835133
  have hP_f8 : P ∣ 2 ^ 256 + 1 := by
    refine ⟨1238926361552897, ?_⟩
    have h256 : (2 : ℕ) ^ 256 = ((2 : ℕ) ^ 128) ^ 2 := by rw [← pow_mul]
    rw [h256]
    decide
  have hP_a : P ∣ 2 ^ padicValNat 2 n + 1 :=
    hP_f8.trans (odd_multiple_factor (b := 2) (d := 256) (m := padicValNat 2 n) (by simpa using ha))
  clear hP_f8
  have h2fac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2n : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hPcop : P.Coprime 2 :=
    hPprime.coprime_iff_not_dvd.mpr fun hd =>
      (by decide : P ≠ 2) ((Nat.prime_dvd_prime_iff_eq hPprime Nat.prime_two).mp hd)
  have hPn : P ∣ n := component_divisor hn Nat.prime_two h2n hPcop (by rwa [h2fac])
  have hPnotS : P ∉ S := by
    intro hPS
    rw [hSw] at hPS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hPS
    rcases hPS with h1 | h2
    · exact (by decide : P ≠ 1238926361552897) h1
    · have hgt : 25000 < P := by decide
      omega
  have hPfac : n.factorization P = 1 := by
    have h1 : 1 ≤ n.factorization P := hPprime.factorization_pos_of_dvd hpos.ne' hPn
    have hlt2 : n.factorization P < 2 := by
      by_contra hge2
      have hsq : P ^ 2 ∣ n := (Nat.pow_dvd_pow P (by omega)).trans (Nat.ordProj_dvd n P)
      exact hPnotS ((hS P).mpr ⟨hPprime, by decide, hsq⟩)
    omega
  have hR_dvd_P1 : R ∣ P ^ n.factorization P + 1 := by
    rw [hPfac, pow_one]
    exact ⟨13716766225236039887578171255933432883472866382634, by decide⟩
  have hRcop : R.Coprime 2 :=
    hRprime.coprime_iff_not_dvd.mpr fun hd =>
      (by decide : R ≠ 2) ((Nat.prime_dvd_prime_iff_eq hRprime Nat.prime_two).mp hd)
  have hRn : R ∣ n := component_divisor hn hPprime hPn hRcop hR_dvd_P1
  have hRnotS : R ∉ S := by
    intro hRS
    rw [hSw] at hRS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hRS
    rcases hRS with h1 | h2
    · exact (by decide : R ≠ 1238926361552897) h1
    · have hgt : 25000 < R := by decide
      omega
  have hRfac : n.factorization R = 1 := by
    have h1 : 1 ≤ n.factorization R := hRprime.factorization_pos_of_dvd hpos.ne' hRn
    have hlt2 : n.factorization R < 2 := by
      by_contra hge2
      have hsq : R ^ 2 ∣ n := (Nat.pow_dvd_pow R (by omega)).trans (Nat.ordProj_dvd n R)
      exact hRnotS ((hS R).mpr ⟨hRprime, by decide, hsq⟩)
    omega
  have h5prime : Nat.Prime 5 := by decide
  have h5notS : 5 ∉ S := fun h5S => by have := (hmin 5 h5S).1; omega
  have h5fac : n.factorization 5 = 1 := by
    have h1 : 1 ≤ n.factorization 5 := h5prime.factorization_pos_of_dvd hpos.ne' h5
    have hlt2 : n.factorization 5 < 2 := by
      by_contra hge2
      have hsq : 5 ^ 2 ∣ n := (Nat.pow_dvd_pow 5 (by omega)).trans (Nat.ordProj_dvd n 5)
      exact h5notS ((hS 5).mpr ⟨h5prime, by decide, hsq⟩)
    omega
  have hRne5 : R ≠ 5 := by decide
  have hsub : ({R, 5} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hRprime, hRn, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨h5prime, h5, hpos.ne'⟩
  have hprod_dvd : (1 + R ^ n.factorization R) * (1 + 5 ^ n.factorization 5) ∣ 2 * n := by
    have h1 := Finset.prod_dvd_prod_of_subset ({R, 5} : Finset ℕ) n.primeFactors
      (fun x => 1 + x ^ n.factorization x) hsub
    rw [Finset.prod_pair hRne5, hs] at h1
    exact h1
  have h3R : 3 ∣ 1 + R ^ n.factorization R := by
    rw [hRfac, pow_one]
    decide
  have h35 : 3 ∣ 1 + 5 ^ n.factorization 5 := by
    rw [h5fac, pow_one]
    decide
  have h9_2n : 3 ^ 2 ∣ 2 * n := by
    rw [sq]
    exact (mul_dvd_mul h3R h35).trans hprod_dvd
  have h9n : 3 ^ 2 ∣ n := (by decide : Nat.Coprime (3 ^ 2) 2).dvd_of_dvd_mul_left h9_2n
  have h3S : 3 ∈ S := (hS 3).mpr ⟨by decide, by decide, h9n⟩
  have := (hmin 3 h3S).1
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn _ S hS hmin _ _ h5 _ _ _ _ _ _ _ h48 ha _ w hSw _ hwhi _ _ _
  exact False.elim (solve_f8 hn hS hmin h5 h48 ha hSw hwhi)
