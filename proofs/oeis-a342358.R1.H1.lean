import OMAReductions.R_oeis_a342358_R1
import Mathlib

namespace OMA.R_oeis_a342358_R1

open ArithmeticFunction Finset
open scoped sigma

/-- The strict upper bound for the ratio at a positive power of `p`. -/
private def upper (p : ℕ) : ℚ := ((p : ℚ) / ((p : ℚ) - 1)) ^ 2

private def ratio (p a : ℕ) : ℚ := upper p * (1 - 1 / (p : ℚ) ^ (a + 1))

/-- The divisor sum divided by the totient of a positive prime power. -/
private lemma sigma_div_totient_prime_pow {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    (σ 1 (p ^ a) : ℚ) / (Nat.totient (p ^ a) : ℚ) = ratio p a := by
  obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
  rw [sigma_one_apply_prime_pow hp, Nat.totient_prime_pow_succ hp]
  push_cast [Nat.cast_sub hp.one_lt.le]
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℚ) ≠ 0 := (zero_lt_one.trans hpq).ne'
  have hp1 : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr hpq.ne'
  have hsum : (∑ i ∈ range (j + 1 + 1), (p : ℚ) ^ i) =
      ((p : ℚ) ^ (j + 1 + 1) - 1) / ((p : ℚ) - 1) :=
    (eq_div_iff hp1).2 (geom_sum_mul _ _)
  rw [hsum]
  unfold ratio upper
  rw [pow_succ (p : ℚ) (j + 1), pow_succ (p : ℚ) j]
  field_simp

private lemma upper_pos {p : ℕ} (hp : 1 < p) : 0 < upper p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact pow_pos (div_pos (zero_lt_one.trans hp') (sub_pos.mpr hp')) _

private lemma upper_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) : upper q ≤ upper p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  have hq' := hp'.trans_le hpq'
  unfold upper
  apply pow_le_pow_left₀ (div_pos (zero_lt_one.trans hq') (sub_pos.mpr hq')).le _ 2
  apply (div_le_div_iff₀ (sub_pos.mpr hq') (sub_pos.mpr hp')).2
  linarith

private lemma ratio_lt_upper {p : ℕ} (hp : 1 < p) (a : ℕ) : ratio p a < upper p := by
  have hp' : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have h : (0 : ℚ) < 1 / (p : ℚ) ^ (a + 1) := one_div_pos.mpr (pow_pos hp' _)
  unfold ratio
  simpa only [mul_one] using mul_lt_mul_of_pos_left (sub_lt_self 1 h) (upper_pos hp)

private lemma ratio_strictMono {p : ℕ} (hp : 1 < p) : StrictMono (ratio p) := by
  intro a b hab
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (p : ℚ) ^ (a + 1) < (p : ℚ) ^ (b + 1) :=
    pow_lt_pow_right₀ hp' (Nat.add_lt_add_right hab 1)
  have hrecip := one_div_lt_one_div_of_lt (pow_pos (zero_lt_one.trans hp') _) hpow
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left hrecip 1) (upper_pos hp)

private lemma ratio_one {p : ℕ} (hp : 1 < p) : ratio p 1 = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hp0 : (p : ℚ) ≠ 0 := (zero_lt_one.trans hp').ne'
  have hp1 : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr hp'.ne'
  norm_num only [ratio, upper, Nat.reduceAdd]
  field_simp
  ring

private lemma one_lt_ratio {p a : ℕ} (hp : 1 < p) (ha : 1 ≤ a) : 1 < ratio p a := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  calc
    1 < ((p : ℚ) + 1) / ((p : ℚ) - 1) := (lt_div_iff₀ (sub_pos.mpr hp')).2 (by linarith)
    _ = ratio p 1 := (ratio_one hp).symm
    _ ≤ ratio p a := (ratio_strictMono hp).monotone ha

private lemma exponents_of_min_ratio {p q a b : ℕ} (hp : 1 < p) (hq : 1 < q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (h : ratio p a * ratio q b = ratio p 1 * ratio q 1) :
    a = 1 ∧ b = 1 := by
  have hpa := (ratio_strictMono hp).monotone ha
  have hqb := (ratio_strictMono hq).monotone hb
  have hp1 := zero_lt_one.trans (one_lt_ratio hp le_rfl)
  have hq1 := zero_lt_one.trans (one_lt_ratio hq le_rfl)
  constructor
  · by_contra hne
    have hlt := (ratio_strictMono hp) (show 1 < a by omega)
    exact (ne_of_lt (mul_lt_mul hlt hqb hq1 (hp1.trans_le hpa).le)) h.symm
  · by_contra hne
    have hlt := (ratio_strictMono hq) (show 1 < b by omega)
    exact (ne_of_lt (mul_lt_mul_of_pos_of_nonneg hpa hlt hp1 (hq1.trans_le hqb).le)) h.symm

/-- A product of three would require `a ≥ 3` and `b ≥ 2`, where the product exceeds three. -/
private lemma ratio_three_seven_ne_three {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ratio 3 a * ratio 7 b ≠ 3 := by
  intro h
  have ha_pos := zero_lt_one.trans (one_lt_ratio (by decide : 1 < 3) ha)
  have hb_pos := zero_lt_one.trans (one_lt_ratio (by decide : 1 < 7) hb)
  have ha3 : 3 ≤ a := by
    by_contra! hsmall
    have hle := (ratio_strictMono (by decide : 1 < 3)).monotone (show a ≤ 2 by omega)
    have hlt : ratio 3 a * ratio 7 b < ratio 3 2 * upper 7 :=
      mul_lt_mul' hle (ratio_lt_upper (by decide) b) hb_pos.le (by norm_num [ratio, upper])
    rw [h] at hlt
    norm_num [ratio, upper] at hlt
  have hb2 : 2 ≤ b := by
    by_contra! hsmall
    have hb1 : b = 1 := by omega
    subst b
    have hlt : ratio 3 a * ratio 7 1 < upper 3 * ratio 7 1 :=
      mul_lt_mul_of_pos_right (ratio_lt_upper (by decide) a) hb_pos
    rw [h] at hlt
    norm_num [ratio, upper] at hlt
  have hle : ratio 3 3 * ratio 7 2 ≤ ratio 3 a * ratio 7 b :=
    mul_le_mul ((ratio_strictMono (by decide)).monotone ha3)
      ((ratio_strictMono (by decide)).monotone hb2) (by norm_num [ratio, upper]) ha_pos.le
  rw [h] at hle
  norm_num [ratio, upper] at hle

/-- An integer ratio at two distinct odd primes forces both exponents to be one. -/
private lemma balanced_exponents {p q a b k : ℕ} (hp : 1 < p) (hpq : p < q)
    (hpo : Odd p) (hqo : Odd q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : ratio p a * ratio q b = (k : ℚ)) : a = 1 ∧ b = 1 := by
  have hq := hp.trans hpq
  have hpmod := Nat.odd_iff.mp hpo
  have hqmod := Nat.odd_iff.mp hqo
  have hp3 : 3 ≤ p := by omega
  have hq5 : 5 ≤ q := by omega
  have hpa := one_lt_ratio hp ha
  have hqb := one_lt_ratio hq hb
  have hk2 : 2 ≤ k := by
    have hk : (1 : ℚ) < (k : ℚ) := by
      rw [← h]
      simpa only [one_mul] using mul_lt_mul_of_pos hpa hqb zero_lt_one (zero_lt_one.trans hqb)
    exact Nat.succ_le_of_lt (by exact_mod_cast hk)
  have hupper : (k : ℚ) < upper p * upper q := by
    rw [← h]
    exact mul_lt_mul (ratio_lt_upper hp a) (ratio_lt_upper hq b).le
      (zero_lt_one.trans hqb) (upper_pos hp).le
  have k_lt (r s n : ℕ) (hr : 1 < r) (hs : 1 < s) (hrp : r ≤ p) (hsq : s ≤ q)
      (hn : upper r * upper s ≤ (n : ℚ)) : k < n := by
    have hle := mul_le_mul (upper_antitone hr hrp) (upper_antitone hs hsq)
      (upper_pos hq).le (upper_pos hr).le
    exact_mod_cast hupper.trans_le (hle.trans hn)
  have hp7 : p < 7 := by
    by_contra! h7
    exact (not_lt_of_ge hk2) (k_lt 7 7 2 (by decide) (by decide) h7 (by omega)
      (by norm_num [upper]))
  rcases (show p = 3 ∨ p = 5 by omega) with rfl | rfl
  · have hk3 : 3 ≤ k := by
      have hle : (2 : ℚ) ≤ ratio 3 a := by
        calc
          (2 : ℚ) = ratio 3 1 := by norm_num [ratio, upper]
          _ ≤ ratio 3 a := (ratio_strictMono (by decide)).monotone ha
      have hlt : (2 : ℚ) < (k : ℚ) := by
        rw [← h]
        simpa only [mul_one] using mul_lt_mul_of_pos_of_nonneg hle hqb
          (by norm_num : (0 : ℚ) < 2) (zero_lt_one.trans hqb).le
      exact Nat.succ_le_of_lt (by exact_mod_cast hlt)
    have hk4 := k_lt 3 5 4 (by decide) (by decide) le_rfl hq5 (by norm_num [upper])
    have hq9 : q < 9 := by
      by_contra! h9
      exact (not_lt_of_ge hk3) (k_lt 3 9 3 (by decide) (by decide) le_rfl h9
        (by norm_num [upper]))
    have hk : k = 3 := by omega
    subst k
    rcases (show q = 5 ∨ q = 7 by omega) with rfl | rfl
    · have hmin : ratio 3 1 * ratio 5 1 = (3 : ℚ) := by norm_num [ratio, upper]
      exact exponents_of_min_ratio (by decide) (by decide) ha hb (h.trans hmin.symm)
    · exact (ratio_three_seven_ne_three ha hb h).elim
  · have hq7 : 7 ≤ q := by omega
    have hk3 := k_lt 5 7 3 (by decide) (by decide) le_rfl hq7 (by norm_num [upper])
    have hq9 : q < 9 := by
      by_contra! h9
      exact (not_lt_of_ge hk2) (k_lt 5 9 2 (by decide) (by decide) le_rfl h9
        (by norm_num [upper]))
    have hk : k = 2 := by omega
    have hq' : q = 7 := by omega
    subst k q
    have hmin : ratio 5 1 * ratio 7 1 = (2 : ℚ) := by norm_num [ratio, upper]
    exact exponents_of_min_ratio (by decide) (by decide) ha hb (h.trans hmin.symm)

private lemma two_prime_factors {m : ℕ} (hm : m ≠ 0) (hc : m.primeFactors.card = 2) :
    ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ 0 < a ∧ 0 < b ∧ m = p ^ a * q ^ b := by
  obtain ⟨r, s, hrs, hpf⟩ := Finset.card_eq_two.mp hc
  have hordered : ∃ p q, p < q ∧ m.primeFactors = {p, q} := by
    rcases lt_or_gt_of_ne hrs with hlt | hgt
    · exact ⟨r, s, hlt, hpf⟩
    · exact ⟨s, r, hgt, hpf.trans (Finset.pair_comm _ _)⟩
  obtain ⟨p, q, hpq, hpf⟩ := hordered
  have hpm : p ∈ m.primeFactors := by simp [hpf]
  have hqm : q ∈ m.primeFactors := by simp [hpf]
  have hp := Nat.prime_of_mem_primeFactors hpm
  have hq := Nat.prime_of_mem_primeFactors hqm
  refine ⟨p, q, m.factorization p, m.factorization q, hp, hq, hpq,
    hp.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hpm),
    hq.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hqm), ?_⟩
  simpa [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_insert, hpq.ne] using
    (Nat.prod_factorization_pow_eq_self hm).symm

end OMA.R_oeis_a342358_R1

open OMA.R_oeis_a342358_R1 ArithmeticFunction
open scoped sigma

theorem OMA.solution : OMA.R_oeis_a342358_R1.H1 := by
  intro m hm ho hc hsf _
  obtain ⟨hm1, hbal, -, -⟩ := hm
  obtain ⟨p, q, a, b, hp, hq, hpq, ha, hb, rfl⟩ := two_prime_factors (by omega) hc
  have hpo := ho.of_dvd_nat (dvd_mul_of_dvd_left (dvd_pow_self p ha.ne') (q ^ b))
  have hqo := ho.of_dvd_nat (dvd_mul_of_dvd_right (dvd_pow_self q hb.ne') (p ^ a))
  have hcop := hp.coprime_iff_not_dvd.mpr (fun h => hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
  have hpowcop := hcop.pow a b
  obtain ⟨k, hk⟩ := hbal
  rw [sigma_eq, isMultiplicative_sigma.map_mul_of_coprime hpowcop, Nat.totient_mul hpowcop] at hk
  have hratio : ratio p a * ratio q b = (k : ℚ) := by
    rw [← sigma_div_totient_prime_pow hp ha, ← sigma_div_totient_prime_pow hq hb, div_mul_div_comm]
    have htp : 0 < (Nat.totient (p ^ a) : ℚ) := by
      exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos a)
    have htq : 0 < (Nat.totient (q ^ b) : ℚ) := by
      exact_mod_cast Nat.totient_pos.mpr (pow_pos hq.pos b)
    apply (div_eq_iff (mul_pos htp htq).ne').2
    exact_mod_cast hk.trans (mul_comm _ _)
  obtain ⟨rfl, rfl⟩ := balanced_exponents hp.one_lt hpq hpo hqo ha hb hratio
  simp only [pow_one] at hsf
  exact hsf ((Nat.squarefree_mul hcop).2 ⟨hp.prime.squarefree, hq.prime.squarefree⟩)
