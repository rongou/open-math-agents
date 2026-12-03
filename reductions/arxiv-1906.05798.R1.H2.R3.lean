import OMAReductions.R_arxiv_1906_05798_R1
import Mathlib

/-!
If an odd strong alpha number has reduced ratio a/b, then b divides n.
Writing n = c*b, the scaled divisors of b together with the extra divisor 1
give sigma(n) > c*sigma(b), so a > sigma(b). The Euler product gives the
reciprocal-prime bound. Each odd prime-power exponent contributes the full
2-primary part of p+1 to the numerator. We separate integer ratios from
the constrained nonintegral ratios.

The Euler-product estimate and the squarefree parity obstruction are
related to Theorems 3.8 and 3.3 of Adeyemi, arXiv:1906.05798v4.
-/

namespace OMA.R_arxiv_1906_05798_R1_H2_R3
open ArithmeticFunction OMA.S_arxiv_1906_05798

theorem omega_eq_card (n : ℕ) : cardDistinctFactors n = n.primeFactors.card := by
  rw [cardDistinctFactors_apply, ← Nat.toFinset_factors, List.card_toFinset]

theorem sigma_gt {n : ℕ} (hn : 1 < n) : n < sigma 1 n := by
  rw [sigma_apply]
  simp only [pow_one]
  have hine : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have hsub := Finset.sum_le_sum_of_subset hine
    (f := fun d : ℕ => d)
  simp [show 1 ≠ n by omega] at hsub
  omega

theorem prod_ge_one_sub_sum {s : Finset ℕ} {u : ℕ → ℝ}
    (hu : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1) :
    1 - (∑ i ∈ s, u i) ≤ ∏ i ∈ s, (1 - u i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hua := hu a (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hprod : 0 ≤ u a * (∑ i ∈ s, u i) :=
      mul_nonneg hua.1 (Finset.sum_nonneg fun i hi => (hs i hi).1)
    calc
      _ ≤ (1 - u a) * (1 - ∑ i ∈ s, u i) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hs) (by linarith)

theorem sigma_euler_lt {n : ℕ} (hn : 1 < n) :
    (sigma 1 n : ℝ) * (∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)) < n := by
  have hs : n.primeFactors.Nonempty :=
    Finset.card_pos.mp ((omega_eq_card n) ▸ cardDistinctFactors_pos.mpr hn)
  have hfac : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization (show n ≠ 0 by omega)
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (show n ≠ 0 by omega)]
  push_cast
  simp only [mul_one]
  rw [← Finset.prod_mul_distrib, hfac]
  apply Finset.prod_lt_prod_of_nonempty _ _ hs
  · intro p hp
    have hpR : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    apply mul_pos
    · apply Finset.sum_pos'
      · intros; positivity
      · exact ⟨0, by simp, by simp⟩
    · exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hpR)
  · intro p hp
    have hpR : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    have hg := geom_sum_mul (p : ℝ) (n.factorization p + 1)
    have hrewrite : (1 - (p : ℝ)⁻¹) = ((p : ℝ) - 1) / p := by field_simp
    rw [hrewrite, ← mul_div_assoc, hg, div_lt_iff₀ hpR, pow_succ]
    linarith

theorem normalized_alpha {n : ℕ} (h : IsStrongAlpha n) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧
      max a b ≤ cardDistinctFactors n ∧ b * sigma 1 n = a * n := by
  rcases h with ⟨hn, a, b, ha, hb, hab, heq⟩
  let g := a.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hag : a / g * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hbg : b / g * g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hpa : 0 < a / g := Nat.pos_of_ne_zero (fun hz => by rw [hz, zero_mul] at hag; omega)
  have hpb : 0 < b / g := Nat.pos_of_ne_zero (fun hz => by rw [hz, zero_mul] at hbg; omega)
  refine ⟨a / g, b / g, hpa, hpb, Nat.coprime_div_gcd_div_gcd hg,
    max_le (le_trans (Nat.div_le_self _ _) (le_trans (le_max_left _ _) hab))
      (le_trans (Nat.div_le_self _ _) (le_trans (le_max_right _ _) hab)), ?_⟩
  apply Nat.eq_of_mul_eq_mul_right hg
  calc
    _ = (b / g * g) * sigma 1 n := by ring
    _ = (a / g * g) * n := by rw [hbg, hag, heq]
    _ = _ := by ring

theorem omega_le_self (n : ℕ) : cardDistinctFactors n ≤ n := by
  rw [omega_eq_card]
  refine (Finset.card_le_card (t := n.divisors) ?_).trans (Nat.card_divisors_le_self n)
  intro p hp
  exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp,
    (Nat.mem_primeFactors.mp hp).2.2⟩

theorem denominator_strict {n a b : ℕ} (hn : 1 < n) (ha : a ≤ cardDistinctFactors n)
    (hb : 0 < b) (hc : a.Coprime b) (h : b * sigma 1 n = a * n) :
    b ∣ n ∧ sigma 1 b < a := by
  have hσ := sigma_gt hn
  have hba : b < a := by
    apply lt_of_not_ge
    intro hab
    have hlt := Nat.mul_lt_mul_of_pos_left hσ hb
    have hle := Nat.mul_le_mul_right n hab
    omega
  have hbd : b ∣ n := hc.symm.dvd_of_dvd_mul_left (h ▸ dvd_mul_right b (sigma 1 n))
  refine ⟨hbd, ?_⟩
  have hbN : b < n := hba.trans_le (ha.trans (omega_le_self n))
  let c := n / b
  have hcn : c * b = n := Nat.div_mul_cancel hbd
  have hc1 : 1 < c := by
    by_contra! hsmall
    interval_cases c
    · simp at hcn
      omega
    · simp at hcn
      omega
  let scale : ℕ ↪ ℕ := ⟨fun x => c * x, fun _ _ hx => Nat.eq_of_mul_eq_mul_left (by omega) hx⟩
  let S := b.divisors.map scale
  have hs : ∀ x ∈ S, x ∣ n := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    change c * y ∣ n
    rw [← hcn]
    exact Nat.mul_dvd_mul_left c (Nat.dvd_of_mem_divisors hy)
  have h1 : 1 ∉ S := by
    intro h1
    obtain ⟨y, hy, he⟩ := Finset.mem_map.mp h1
    change c * y = 1 at he
    have hy' := Nat.pos_of_mem_divisors hy
    nlinarith
  have hin : insert 1 S ⊆ n.divisors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨hs x hx, by omega⟩
  have hsum := Finset.sum_le_sum_of_subset hin (f := fun d : ℕ => d)
  rw [Finset.sum_insert h1, ← show sigma 1 n = (∑ i ∈ n.divisors, i) by simp [sigma_apply]] at hsum
  have hS : (∑ i ∈ S, i) = c * sigma 1 b := by
    rw [show S = b.divisors.map scale by rfl, Finset.sum_map, sigma_apply]
    simp only [pow_one]
    change (∑ i ∈ b.divisors, c * i) = _
    rw [Finset.mul_sum]
  rw [hS] at hsum
  have heq : sigma 1 n = a * c := by
    apply Nat.eq_of_mul_eq_mul_left hb
    rw [h, ← hcn]
    ring
  rw [heq] at hsum
  by_contra! hnle
  have hmul := Nat.mul_le_mul_left c hnle
  nlinarith

theorem reciprocal_support {n a b : ℕ} (hn : 1 < n) (ha : 0 < a) (hb : 0 < b)
    (heq : b * sigma 1 n = a * n) :
    (1 : ℝ) - (b : ℝ) / a < ∑ p ∈ n.primeFactors, (p : ℝ)⁻¹ := by
  have hrewrite : (b : ℝ) * sigma 1 n = (a : ℝ) * n := by exact_mod_cast heq
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hmul := mul_lt_mul_of_pos_left (sigma_euler_lt hn) hbR
  rw [← mul_assoc, hrewrite] at hmul
  have hprod : (∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)) < (b : ℝ) / a := by
    apply (lt_div_iff₀ haR).2
    apply lt_of_mul_lt_mul_right _ hnR.le
    calc
      _ = ((a : ℝ) * n) * (∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)) := by ring
      _ < _ := hmul
  have hgap := prod_ge_one_sub_sum (s := n.primeFactors) (u := fun p => (p : ℝ)⁻¹) (by
    intro p hp
    have hpR : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    exact ⟨by positivity, (inv_lt_one_of_one_lt₀ hpR).le⟩)
  linarith

private theorem even_length_geom (p t : ℕ) :
    p + 1 ∣ ∑ i ∈ Finset.range (2 * t), p ^ i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    have h : (∑ i ∈ Finset.range (2 * t), p ^ i) + p ^ (2 * t) + p ^ (2 * t + 1) =
        (∑ i ∈ Finset.range (2 * t), p ^ i) + (p + 1) * p ^ (2 * t) := by
      rw [pow_succ]; ring
    rw [h]
    exact dvd_add ih (dvd_mul_right _ _)

theorem sigma_parity_product {n : ℕ} (hn : 0 < n) :
    2 ^ (∑ p ∈ n.primeFactors, if Odd (n.factorization p) then (p + 1).factorization 2 else 0)
      ∣ sigma 1 n := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.ne']
  simp only [mul_one]
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  by_cases h : Odd (n.factorization p)
  · rw [if_pos h]
    have hs : n.factorization p + 1 = 2 * ((n.factorization p + 1) / 2) := by
      have := Nat.odd_iff.mp h
      omega
    apply (Nat.ordProj_dvd (p + 1) 2).trans
    conv_rhs => rw [hs]
    exact even_length_geom p ((n.factorization p + 1) / 2)
  · rw [if_neg h, pow_zero]
    exact one_dvd _

theorem alpha_parity {n a b : ℕ} (hn : 0 < n) (hodd : Odd n)
    (heq : b * sigma 1 n = a * n) :
    2 ^ (∑ p ∈ n.primeFactors, if Odd (n.factorization p) then (p + 1).factorization 2 else 0)
      ∣ a := by
  have hdiv := dvd_mul_of_dvd_right (sigma_parity_product hn) b
  rw [heq] at hdiv
  exact (hodd.coprime_two_left.pow_left _).dvd_of_dvd_mul_right hdiv

/-- Integral divisor-sum ratios, with the necessary prime-support and parity conditions. -/
def H1 : Prop :=
  ∀ n a : ℕ, Odd n → 2 ≤ a → a ≤ cardDistinctFactors n →
    (1 : ℝ) - 1 / (a : ℝ) < ∑ p ∈ n.primeFactors, (p : ℝ)⁻¹ →
    2 ^ (∑ p ∈ n.primeFactors, if Odd (n.factorization p) then (p + 1).factorization 2 else 0) ∣ a →
    sigma 1 n ≠ a * n

/-- Nonintegral reduced ratios. The denominator divides the input,
and its divisor sum is strictly smaller than the numerator. -/
def H2 : Prop :=
  ∀ n a b : ℕ, Odd n → 1 < b → Odd b → b ∣ n → a.Coprime b →
    sigma 1 b < a → a ≤ cardDistinctFactors n →
    (1 : ℝ) - (b : ℝ) / a < ∑ p ∈ n.primeFactors, (p : ℝ)⁻¹ →
    2 ^ (∑ p ∈ n.primeFactors, if Odd (n.factorization p) then (p + 1).factorization 2 else 0) ∣ a →
    b * sigma 1 n ≠ a * n

theorem main : H1 → H2 → OMA.R_arxiv_1906_05798_R1.H2 := by
  intro h1 h2 n hodd hω hs
  have hn : 1 < n := cardDistinctFactors_pos.mp (by omega)
  obtain ⟨a, b, ha, hb, hcop, hmax, heq⟩ := normalized_alpha hs
  have haω := (le_max_left a b).trans hmax
  obtain ⟨hbd, hσb⟩ := denominator_strict hn haω hb hcop heq
  have hrecip := reciprocal_support hn ha hb heq
  have hpar := alpha_parity (by omega) hodd heq
  by_cases hb1 : b = 1
  · subst b
    simp only [Nat.cast_one, one_mul] at heq hrecip
    have ha2 : 2 ≤ a := by
      have hc : sigma 1 1 = 1 := by simp
      omega
    exact h1 n a hodd ha2 haω hrecip hpar heq
  · have hbo : Odd b := (Nat.coprime_two_left.mp
      (Nat.Coprime.coprime_dvd_right hbd hodd.coprime_two_left))
    exact h2 n a b hodd (by omega) hbo hbd hcop hσb haω hrecip hpar heq

end OMA.R_arxiv_1906_05798_R1_H2_R3
