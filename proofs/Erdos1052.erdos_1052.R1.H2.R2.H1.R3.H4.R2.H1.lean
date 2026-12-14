import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R2.H1.R3.H4.R2.H1

Split the rational abundancy equation over `2`, `R`, `S` and use `1 ≤ a` (`1 + 2^(-a) ≤ 3 / 2`)
to bound `prod_R * prod_S` below by `4 / 3`.

Credit: @DPS0340
-/

open OMA.R_Erdos1052_erdos_1052_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R2.H1 := by
  intro n hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  have ha1 : 1 ≤ padicValNat 2 n := OMA.R_Erdos1052_erdos_1052_R1_H2_R2.two_dvd_of_isUnitaryPerfect hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have haeq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hodd_part : n.primeFactors.erase 2 = R ∪ S := by
    ext p
    simp only [R, S, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint R S := Finset.disjoint_left.mpr fun p hpR hpS =>
    (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have hnum : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * (n : ℚ) := by
    exact_mod_cast prod_eq_two_mul hn
  have hden : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = (n : ℚ) := by
    exact_mod_cast prod_primeFactors_pow_self hn0
  have hquot : ∀ p ∈ n.primeFactors, 1 + ((p : ℚ) ^ n.factorization p)⁻¹ =
      (1 + (p : ℚ) ^ n.factorization p) / ((p : ℚ) ^ n.factorization p) := by
    intro p hp
    have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    field_simp
    ring
  have hratio : (∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
    rw [Finset.prod_congr rfl hquot, Finset.prod_div_distrib, hnum, hden]
    have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
    field_simp
  rw [← Finset.mul_prod_erase _ _ h2mem, haeq, hodd_part, Finset.prod_union hdisj, ← mul_assoc] at hratio
  have hS1 : ∏ p ∈ S, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) = ∏ p ∈ S, (1 + (p : ℚ)⁻¹) :=
    Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  rw [hS1] at hratio
  have h2le : (1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹ ≤ 3 / 2 := by
    have hinv := inv_anti₀ (by norm_num : (0 : ℚ) < 2 ^ 1)
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha1)
    norm_num at hinv
    linarith
  have hrest_nn : (0 : ℚ) ≤
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
      (Finset.prod_nonneg fun _ _ => by positivity)
  have hratio' : ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹))) = 2 := by
    simpa [mul_assoc] using hratio
  exact ⟨ha1, hratio, by nlinarith only [hratio', h2le, hrest_nn]⟩
