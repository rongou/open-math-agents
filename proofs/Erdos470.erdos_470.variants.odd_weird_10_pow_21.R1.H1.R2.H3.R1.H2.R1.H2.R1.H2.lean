import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

-- Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R1.H2.R1.H2

/-!
# Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R1.H2.R1.H2`

Every odd primitive abundant number `n < 10^21` with `n.primeFactors.sort = [3, 7, 13, 17, r, s, t]`,
`n.factorization 3 = 1`, `(r, s, t)` in the 21 bounded prime triples, and
`(n.factorization 7 = 1 → r = 19 ∧ s = 23 ∧ t ≤ 31)` is pseudoperfect.

Outline:
1. Primitive abundance at `u = n / 3` gives `sigma 1 n - 2 * n < sigma 1 u`.
2. Subset-sum interval coverage with threshold `C = 100` on the four 6-prime base products
   `m6 = 3 * 7 * 13 * 17 * r * s` (`(r, s) ∈ {(19,23), (19,29), (19,31), (23,29)}`), verified via
   computable bitmask DP on small prefixes plus greedy interval extension and lifted multiplicatively
   through arbitrary powers of `7, 13, 17, r, s, t`, yields a proper-divisor set `E ⊆ n.properDivisors`
   covering `[100, sigma 1 u]`.
3. Pure-`ℕ` branch-and-bound certificates across all 21 prime triples prove `100 ≤ sigma 1 n - 2 * n`.
4. Hence `sigma 1 n - 2 * n` is a subset sum of `E ⊆ n.properDivisors`, so `n` is pseudoperfect.
-/

namespace OMA.OddWeird7H2

open Finset ArithmeticFunction

def LIMIT : ℕ := 10 ^ 21

def C_COV : ℕ := 100

/- ### Section 1: Divisor-sum identities and excess bounds -/

def powSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powSum p e * p + 1

lemma powSum_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) : powSum p e = sigma 1 (p ^ e) := by
  induction e with
  | zero => simp [powSum, isMultiplicative_sigma.map_one]
  | succ e ih =>
    rw [powSum, ih, sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp]
    rw [Finset.sum_range_succ' (fun k => p ^ k) (e + 1), pow_zero, Finset.sum_mul]
    simp_rw [pow_succ]

lemma powSum_mul_pred_add_one {p : ℕ} (hp : 1 < p) (e : ℕ) :
    powSum p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero =>
    simp only [powSum, zero_add, pow_one, one_mul]
    omega
  | succ e ih =>
    rw [powSum, add_mul, one_mul, mul_right_comm, pow_succ]
    have h1 : powSum p e * (p - 1) * p + p = p ^ (e + 1) * p := by
      have := congrArg (· * p) ih
      linarith
    omega

lemma powSum_mul_pred_lt {p : ℕ} (hp : 1 < p) (e : ℕ) :
    powSum p e * (p - 1) < p ^ e * p := by
  have h := powSum_mul_pred_add_one hp e
  rw [pow_succ] at h
  omega

lemma sigma_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    sigma 1 (a * b) = sigma 1 a * sigma 1 b :=
  isMultiplicative_sigma.map_mul_of_coprime h

lemma coprime_pow_of_lt {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    Nat.Coprime (p ^ a) (q ^ b) :=
  ((Nat.coprime_primes hp hq).mpr (Nat.ne_of_lt hlt)).pow a b

lemma sigma_prod7 {p0 p1 p2 p3 p4 p5 p6 e0 e1 e2 e3 e4 e5 e6 : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6) :
    sigma 1 (p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) =
      powSum p0 e0 * powSum p1 e1 * powSum p2 e2 * powSum p3 e3 *
        powSum p4 e4 * powSum p5 e5 * powSum p6 e6 := by
  have c56 : Nat.Coprime (p5 ^ e5) (p6 ^ e6) := coprime_pow_of_lt hp5 hp6 h56
  have c46 : Nat.Coprime (p4 ^ e4) (p6 ^ e6) := coprime_pow_of_lt hp4 hp6 (by omega)
  have c36 : Nat.Coprime (p3 ^ e3) (p6 ^ e6) := coprime_pow_of_lt hp3 hp6 (by omega)
  have c26 : Nat.Coprime (p2 ^ e2) (p6 ^ e6) := coprime_pow_of_lt hp2 hp6 (by omega)
  have c16 : Nat.Coprime (p1 ^ e1) (p6 ^ e6) := coprime_pow_of_lt hp1 hp6 (by omega)
  have c06 : Nat.Coprime (p0 ^ e0) (p6 ^ e6) := coprime_pow_of_lt hp0 hp6 (by omega)
  have c45 : Nat.Coprime (p4 ^ e4) (p5 ^ e5) := coprime_pow_of_lt hp4 hp5 h45
  have c35 : Nat.Coprime (p3 ^ e3) (p5 ^ e5) := coprime_pow_of_lt hp3 hp5 (by omega)
  have c25 : Nat.Coprime (p2 ^ e2) (p5 ^ e5) := coprime_pow_of_lt hp2 hp5 (by omega)
  have c15 : Nat.Coprime (p1 ^ e1) (p5 ^ e5) := coprime_pow_of_lt hp1 hp5 (by omega)
  have c05 : Nat.Coprime (p0 ^ e0) (p5 ^ e5) := coprime_pow_of_lt hp0 hp5 (by omega)
  have c34 : Nat.Coprime (p3 ^ e3) (p4 ^ e4) := coprime_pow_of_lt hp3 hp4 h34
  have c24 : Nat.Coprime (p2 ^ e2) (p4 ^ e4) := coprime_pow_of_lt hp2 hp4 (by omega)
  have c14 : Nat.Coprime (p1 ^ e1) (p4 ^ e4) := coprime_pow_of_lt hp1 hp4 (by omega)
  have c04 : Nat.Coprime (p0 ^ e0) (p4 ^ e4) := coprime_pow_of_lt hp0 hp4 (by omega)
  have c23 : Nat.Coprime (p2 ^ e2) (p3 ^ e3) := coprime_pow_of_lt hp2 hp3 h23
  have c13 : Nat.Coprime (p1 ^ e1) (p3 ^ e3) := coprime_pow_of_lt hp1 hp3 (by omega)
  have c03 : Nat.Coprime (p0 ^ e0) (p3 ^ e3) := coprime_pow_of_lt hp0 hp3 (by omega)
  have c12 : Nat.Coprime (p1 ^ e1) (p2 ^ e2) := coprime_pow_of_lt hp1 hp2 h12
  have c02 : Nat.Coprime (p0 ^ e0) (p2 ^ e2) := coprime_pow_of_lt hp0 hp2 (by omega)
  have c01 : Nat.Coprime (p0 ^ e0) (p1 ^ e1) := coprime_pow_of_lt hp0 hp1 h01
  have h6 : Nat.Coprime (p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) (p6 ^ e6) :=
    ((((c06.mul_left c16).mul_left c26).mul_left c36).mul_left c46).mul_left c56
  have h5 : Nat.Coprime (p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) (p5 ^ e5) :=
    (((c05.mul_left c15).mul_left c25).mul_left c35).mul_left c45
  have h4 : Nat.Coprime (p0 ^ e0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) (p4 ^ e4) :=
    ((c04.mul_left c14).mul_left c24).mul_left c34
  have h3 : Nat.Coprime (p0 ^ e0 * p1 ^ e1 * p2 ^ e2) (p3 ^ e3) :=
    (c03.mul_left c13).mul_left c23
  have h2 : Nat.Coprime (p0 ^ e0 * p1 ^ e1) (p2 ^ e2) := c02.mul_left c12
  rw [sigma_mul_of_coprime h6, sigma_mul_of_coprime h5, sigma_mul_of_coprime h4,
    sigma_mul_of_coprime h3, sigma_mul_of_coprime h2, sigma_mul_of_coprime c01,
    powSum_eq_sigma hp0, powSum_eq_sigma hp1, powSum_eq_sigma hp2, powSum_eq_sigma hp3,
    powSum_eq_sigma hp4, powSum_eq_sigma hp5, powSum_eq_sigma hp6]

lemma sigma_prod6 {p1 p2 p3 p4 p5 p6 e1 e2 e3 e4 e5 e6 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h21 : 2 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6) :
    sigma 1 (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) =
      powSum p1 e1 * powSum p2 e2 * powSum p3 e3 *
        powSum p4 e4 * powSum p5 e5 * powSum p6 e6 := by
  have h := sigma_prod7 (e0 := 0) (e1 := e1) (e2 := e2) (e3 := e3) (e4 := e4) (e5 := e5) (e6 := e6)
    Nat.prime_two hp1 hp2 hp3 hp4 hp5 hp6 h21 h12 h23 h34 h45 h56
  simpa [powSum] using h

lemma excess_mono_of_dvd {m n : ℕ} (hmn : m ∣ n) (hn : 0 < n) (hm_ab : 2 * m ≤ sigma 1 m) :
    sigma 1 m - 2 * m ≤ sigma 1 n - 2 * n := by
  obtain ⟨k, rfl⟩ := hmn
  have hk : 1 ≤ k := Nat.pos_of_mul_pos_left hn
  have hsub : m.divisors.image (· * k) ⊆ (m * k).divisors := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_right (Nat.dvd_of_mem_divisors hd) k, hn.ne'⟩
  have hinj : Function.Injective (· * k) := fun a b h => Nat.eq_of_mul_eq_mul_right hk h
  have hsum_img : ∑ x ∈ m.divisors.image (· * k), x = sigma 1 m * k := by
    rw [Finset.sum_image (fun a _ b _ h => hinj h), ← Finset.sum_mul, ← sigma_one_apply]
  have hle : sigma 1 m * k ≤ sigma 1 (m * k) := by
    rw [← hsum_img, sigma_one_apply]
    exact Finset.sum_le_sum_of_subset hsub
  have hsub_mul : (sigma 1 m - 2 * m) * k ≤ sigma 1 (m * k) - 2 * (m * k) := by
    zify [hm_ab, show 2 * (m * k) ≤ sigma 1 (m * k) by nlinarith]
    nlinarith
  have hk1 : sigma 1 m - 2 * m ≤ (sigma 1 m - 2 * m) * k := Nat.le_mul_of_pos_right _ hk
  exact hk1.trans hsub_mul

lemma excess_lt_sigma_div3 {n u : ℕ} (hu : 0 < u) (hn_eq : n = 3 * u) (hcop : Nat.Coprime 3 u)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    sigma 1 n - 2 * n < sigma 1 u := by
  have hu_pdiv : u ∈ n.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨⟨3, by omega⟩, by omega⟩
  have hu_def : sigma 1 u < 2 * u := by
    have hd := hprim u hu_pdiv
    unfold Nat.Deficient at hd
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hsu_pos : 0 < sigma 1 u := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun d hd => Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hu)
      ⟨1, Nat.one_mem_divisors.mpr hu.ne'⟩
  have hsig : sigma 1 n = 4 * sigma 1 u := by
    rw [hn_eq, sigma_mul_of_coprime hcop]
    have h3 : sigma 1 3 = 4 := by
      have := (powSum_eq_sigma Nat.prime_three 1).symm
      simpa [powSum] using this
    rw [h3]
  omega

lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [sigma_one_apply] at hsum
  omega

/- ### Section 2: Subset-sum coverage and multiplicative lifting -/

def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

lemma covered_insert {D : Finset ℕ} {v a b : ℕ}
    (hv : v ∉ D) (hcover : Covered D a b) (hstep : a + v ≤ b + 1) :
    Covered (insert v D) a (b + v) := by
  intro x hlo hhi
  by_cases hxb : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x hlo hxb
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    have hvt : v ∉ t := fun hmem => hv (ht hmem)
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert hvt, hs]
    omega

lemma covered_mul_add {D E : Finset ℕ} {p C S T : ℕ}
    (hp_pos : 0 < p) (hC : 1 ≤ C) (hdisj : Disjoint D (E.image (p * ·)))
    (hS : ∑ d ∈ D, d = S) (hT : ∑ e ∈ E, e = T)
    (hcovD : Covered D C (S - C)) (hcovE : Covered E C (T - C))
    (hS_ge : 2 * C ≤ S) (hT_ge : 2 * C ≤ T) (hstep : (p + 2) * C ≤ S + 1) :
    Covered (D ∪ E.image (p * ·)) C (S + p * T - C) := by
  have hmul_inj : Function.Injective (p * ·) :=
    fun a b h => Nat.eq_of_mul_eq_mul_left hp_pos h
  have hsum_img : ∀ s : Finset ℕ, ∑ x ∈ s.image (p * ·), x = p * ∑ x ∈ s, x := by
    intro s
    rw [Finset.sum_image (fun a _ b _ h => hmul_inj h), Finset.mul_sum]
  have hstep' : p * C + 2 * C ≤ S + 1 := by linarith
  intro x hxlo hxhi
  by_cases h1 : x ≤ S - C
  · obtain ⟨t, ht, hts⟩ := hcovD x hxlo h1
    exact ⟨t, ht.trans Finset.subset_union_left, hts⟩
  by_cases h2 : p * T + C ≤ x
  · obtain ⟨t, ht, hts⟩ := hcovD (x - p * T) (by omega) (by omega)
    have hdisj' : Disjoint t (E.image (p * ·)) := Disjoint.mono_left ht hdisj
    refine ⟨t ∪ E.image (p * ·), Finset.union_subset_union_left ht, ?_⟩
    rw [Finset.sum_union hdisj', hts, hsum_img, hT]
    omega
  · have hx_ge : p * C + C ≤ x := by omega
    have hx_le : x ≤ p * (T - C) + (S - C) := by
      have h1' : p * T + C ≤ p * (T - C) + (S - C) + 1 := by
        zify [show C ≤ T by omega, show C ≤ S by omega]
        nlinarith
      omega
    set y := min (T - C) ((x - C) / p)
    have hy_lo : C ≤ y := by
      apply le_min (by omega)
      have hcp : C * p ≤ x - C := by rw [mul_comm]; omega
      exact (Nat.le_div_iff_mul_le hp_pos).mpr hcp
    have hy_hi : y ≤ T - C := min_le_left _ _
    have hpy_le : p * y ≤ x - C :=
      (Nat.mul_le_mul_left p (min_le_right _ _)).trans (Nat.mul_div_le (x - C) p)
    set z := x - p * y
    have hz_hi : z ≤ S - C := by
      by_cases hmin : (x - C) / p ≤ T - C
      · have hy_eq : y = (x - C) / p := min_eq_right hmin
        have hmod : (x - C) - p * ((x - C) / p) < p := by
          have := Nat.div_add_mod (x - C) p
          have := Nat.mod_lt (x - C) hp_pos
          omega
        have hp_le : p ≤ S - 2 * C + 1 := by
          have : p ≤ p * C := Nat.le_mul_of_pos_right p hC
          omega
        change x - p * y ≤ S - C
        rw [hy_eq]; omega
      · have hy_eq : y = T - C := min_eq_left (by omega)
        change x - p * y ≤ S - C
        rw [hy_eq]; omega
    obtain ⟨t1, ht1, hts1⟩ := hcovD z (by omega) hz_hi
    obtain ⟨t2, ht2, hts2⟩ := hcovE y hy_lo hy_hi
    have hdisj' : Disjoint t1 (t2.image (p * ·)) :=
      Disjoint.mono ht1 (Finset.image_subset_image ht2) hdisj
    refine ⟨t1 ∪ t2.image (p * ·),
      Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
    rw [Finset.sum_union hdisj', hts1, hsum_img, hts2]
    omega

lemma covered_mul_extend {D A : Finset ℕ} {m p C S SA : ℕ}
    (hp : p.Prime) (hC : 1 ≤ C)
    (hD_dvd : ∀ d ∈ D, d ∣ m ∧ d < m) (hS : ∑ d ∈ D, d = S)
    (hcovD : Covered D C (S - C)) (hS_ge : 2 * C ≤ S)
    (hA_dvd : ∀ a ∈ A, a ∣ m ∧ a < m ∧ ¬ p ∣ a) (hSA : ∑ a ∈ A, a = SA)
    (hcovA : Covered A C (SA - C)) (hSA_ge : 2 * C ≤ SA) (hstepA : (p + 2) * C ≤ SA + 1) :
    ∀ k : ℕ, ∃ E : Finset ℕ, ∃ SE : ℕ,
      (∀ d ∈ E, d ∣ m * p ^ k ∧ d < m * p ^ k) ∧
      ∑ d ∈ E, d = SE ∧
      p ^ k * S ≤ SE ∧
      Covered E C (SE - C) := by
  intro k
  induction k with
  | zero =>
    exact ⟨D, S, by simpa using hD_dvd, hS, by simp, hcovD⟩
  | succ k ih =>
    obtain ⟨E, SE, hE_dvd, hSE, hSE_ge, hcovE⟩ := ih
    have hdisj : Disjoint A (E.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx hxi
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hxi
      exact (hA_dvd _ hx).2.2 (dvd_mul_right p d)
    have hmul_inj : Function.Injective (p * ·) :=
      fun a b h => Nat.eq_of_mul_eq_mul_left hp.pos h
    have hsum : ∑ d ∈ A ∪ E.image (p * ·), d = SA + p * SE := by
      rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => hmul_inj h),
        ← Finset.mul_sum, hSA, hSE]
    have hSE_ge2C : 2 * C ≤ SE := by
      have hp1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      nlinarith
    refine ⟨A ∪ E.image (p * ·), SA + p * SE, ?_, hsum, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨hd1, hd2, _⟩ := hA_dvd x hx
        refine ⟨dvd_mul_of_dvd_left hd1 _, ?_⟩
        exact lt_of_lt_of_le hd2 (Nat.le_mul_of_pos_right m (pow_pos hp.pos _))
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hd1, hd2⟩ := hE_dvd d hd
        refine ⟨?_, ?_⟩
        · rw [pow_succ, ← mul_assoc, mul_comm p d]
          exact mul_dvd_mul hd1 dvd_rfl
        · rw [pow_succ, ← mul_assoc, mul_comm p d]
          exact Nat.mul_lt_mul_of_pos_right hd2 hp.pos
    · rw [pow_succ, mul_comm (p ^ k) p, mul_assoc]
      have : p * (p ^ k * S) ≤ p * SE := Nat.mul_le_mul_left p hSE_ge
      omega
    · exact covered_mul_add hp.pos hC hdisj hSA hSE hcovA hcovE hSA_ge hSE_ge2C hstepA

/- ### Section 2b: O(1) bitmask & linear-time sorted interval verifier -/

def isStrictSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && isStrictSorted (b :: t)

lemma pairwise_lt_of_isStrictSorted : ∀ L : List ℕ, isStrictSorted L = true → L.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    simp only [isStrictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_lt_of_isStrictSorted (b :: t) h.2
    refine List.pairwise_cons.mpr ⟨?_, ih⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp ih).1 x hxt)

lemma nodup_of_isStrictSorted {L : List ℕ} (h : isStrictSorted L = true) : L.Nodup :=
  (pairwise_lt_of_isStrictSorted L h).imp (fun hlt => Nat.ne_of_lt hlt)

def reachMask : List ℕ → ℕ
  | [] => 1
  | d :: ds => let m := reachMask ds; m ||| (m <<< d)

lemma subset_of_testBit_reachMask {L : List ℕ} (hnd : L.Nodup) :
    ∀ {x : ℕ}, (reachMask L).testBit x = true → ∃ t ⊆ L.toFinset, ∑ d ∈ t, d = x := by
  induction L with
  | nil =>
    intro x hx
    simp only [reachMask] at hx
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_succ] at hx
    subst hx0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | cons d ds ih =>
    obtain ⟨hd_not, hds_nd⟩ := List.nodup_cons.mp hnd
    intro x hx
    simp only [reachMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hx
    rcases hx with h1 | ⟨hdx, h2⟩
    · obtain ⟨t, ht, hsum⟩ := ih hds_nd h1
      exact ⟨t, ht.trans (by simp), hsum⟩
    · obtain ⟨t, ht, hsum⟩ := ih hds_nd h2
      have hdt : d ∉ t := fun h => hd_not (List.mem_toFinset.mp (ht h))
      refine ⟨insert d t, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · simp
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp (ht hy)))
      · rw [Finset.sum_insert hdt, hsum]
        omega

lemma testBit_of_allOnes_mask {mask C len i : ℕ}
    (h : ((mask >>> C) &&& ((1 <<< len) - 1)) = (1 <<< len) - 1) (hi : i < len) :
    mask.testBit (C + i) = true := by
  have htb := congrArg (fun z => z.testBit i) h
  have hpow : (1 <<< len : ℕ) = 2 ^ len := by simp [Nat.shiftLeft_eq]
  rw [hpow, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one] at htb
  simpa [hi] using htb

def checkStepList (C U : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (C + d ≤ U + 1) && checkStepList C (U + d) ds

lemma covered_of_checkStepList {C : ℕ} :
    ∀ (rest : List ℕ) (D : Finset ℕ) (U : ℕ),
      rest.Nodup → (∀ d ∈ rest, d ∉ D) →
      Covered D C U → checkStepList C U rest = true →
      Covered (D ∪ rest.toFinset) C (U + rest.sum) := by
  intro rest
  induction rest with
  | nil =>
    intro D U _ _ hcov _
    simpa using hcov
  | cons d ds ih =>
    intro D U hnd hdisj hcov hchk
    obtain ⟨hd_not, hds_nd⟩ := List.nodup_cons.mp hnd
    simp only [checkStepList, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hdD : d ∉ D := hdisj d (by simp)
    have hcov1 : Covered (insert d D) C (U + d) := covered_insert hdD hcov hchk.1
    have hdisj1 : ∀ x ∈ ds, x ∉ insert d D := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hD
      · exact hd_not hx
      · exact hdisj x (List.mem_cons_of_mem d hx) hD
    have hres := ih (insert d D) (U + d) hds_nd hdisj1 hcov1 hchk.2
    have hset : insert d D ∪ ds.toFinset = D ∪ (d :: ds).toFinset := by
      ext x
      simp
    rw [hset] at hres
    simpa [List.sum_cons, add_assoc] using hres

def checkCovSpec (C m p targetS : ℕ) (base rest : List ℕ) : Bool :=
  let all := base ++ rest
  let S0 := base.sum
  let S := S0 + rest.sum
  let len := S0 + 1 - 2 * C
  let allOnes := (1 <<< len) - 1
  isStrictSorted all &&
  all.all (fun d => decide (d ∣ m ∧ d < m ∧ (p = 0 ∨ ¬ p ∣ d))) &&
  decide (2 * C ≤ S0) &&
  decide (((reachMask base >>> C) &&& allOnes) = allOnes) &&
  checkStepList C (S0 - C) rest &&
  decide (targetS ≤ S)

lemma checkCovSpec_sound {C m p targetS : ℕ} {base rest : List ℕ}
    (h : checkCovSpec C m p targetS base rest = true) :
    ∃ D : Finset ℕ, ∃ S : ℕ,
      (∀ d ∈ D, d ∣ m ∧ d < m ∧ (p = 0 ∨ ¬ p ∣ d)) ∧
      ∑ d ∈ D, d = S ∧
      targetS ≤ S ∧
      2 * C ≤ S ∧
      Covered D C (S - C) := by
  simp only [checkCovSpec, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hsort, hall⟩, h2C⟩, hmask⟩, hstep⟩, htgt⟩ := h
  have hnd : (base ++ rest).Nodup := nodup_of_isStrictSorted hsort
  have hbase_nd : base.Nodup := (List.nodup_append.mp hnd).1
  have hrest_nd : rest.Nodup := (List.nodup_append.mp hnd).2.1
  have hdisj : ∀ d ∈ rest, d ∉ base.toFinset := by
    intro d hd hmem
    exact (List.nodup_append.mp hnd).2.2 d (List.mem_toFinset.mp hmem) d hd rfl
  have hcov0 : Covered base.toFinset C (base.sum - C) := by
    intro x hlo hhi
    have hbit := testBit_of_allOnes_mask hmask (i := x - C) (by omega)
    have hadd : C + (x - C) = x := by omega
    rw [hadd] at hbit
    exact subset_of_testBit_reachMask hbase_nd hbit
  have hcov1 := covered_of_checkStepList rest base.toFinset (base.sum - C) hrest_nd hdisj hcov0 hstep
  have hunion : base.toFinset ∪ rest.toFinset = (base ++ rest).toFinset := by
    ext x; simp
  rw [hunion] at hcov1
  have hsum : ∑ d ∈ (base ++ rest).toFinset, d = base.sum + rest.sum := by
    rw [List.sum_toFinset _ hnd]
    simp [List.sum_append]
  refine ⟨(base ++ rest).toFinset, base.sum + rest.sum, ?_, hsum, htgt, by omega, ?_⟩
  · intro d hd
    exact hall d (List.mem_toFinset.mp hd)
  · have heq : base.sum - C + rest.sum = base.sum + rest.sum - C := by omega
    rwa [heq] at hcov1

/- ### Section 2c: Four 6-prime base coverage specifications (`C = 100`) -/

def baseD_19_23 : List ℕ := [1, 3, 7, 13, 17, 19, 21, 23, 39, 51, 57, 69]
def restD_19_23 : List ℕ := [91, 119, 133, 161, 221, 247, 273, 299, 323, 357, 391, 399, 437, 483, 663, 741, 897, 969, 1173, 1311, 1547, 1729, 2093, 2261, 2737, 3059, 4199, 4641, 5083, 5187, 5681, 6279, 6783, 7429, 8211, 9177, 12597, 15249, 17043, 22287, 29393, 35581, 39767, 52003, 88179, 96577, 106743, 119301, 156009, 289731, 676039]
def baseA_19_23_7 : List ℕ := [1, 3, 13, 17, 19, 23, 39, 51, 57, 69, 221]
def restA_19_23_7 : List ℕ := [247, 299]
def baseA_19_23_13 : List ℕ := [1, 3, 7, 17, 19, 21, 23, 51, 57, 69, 119]
def restA_19_23_13 : List ℕ := [133, 161, 323, 357, 391]
def baseA_19_23_17 : List ℕ := [1, 3, 7, 13, 19, 21, 23, 39, 57, 69, 91]
def restA_19_23_17 : List ℕ := [133, 161, 247, 273, 299, 399, 437]
def baseA_19_23_r : List ℕ := [1, 3, 7, 13, 17, 21, 23, 39, 51, 69, 91]
def restA_19_23_r : List ℕ := [119, 161, 221, 273, 299, 357, 391]
def baseA_19_23_s : List ℕ := [1, 3, 7, 13, 17, 19, 21, 39, 51, 57, 91]
def restA_19_23_s : List ℕ := [119, 133, 221, 247, 273, 323, 357, 399, 663]
def baseD_19_29 : List ℕ := [1, 3, 7, 13, 17, 19, 21, 29, 39, 51, 57, 87]
def restD_19_29 : List ℕ := [91, 119, 133, 203, 221, 247, 273, 323, 357, 377, 399, 493, 551, 609, 663, 741, 969, 1131, 1479, 1547, 1653, 1729, 2261, 2639, 3451, 3857, 4199, 4641, 5187, 6409, 6783, 7163, 7917, 9367, 10353, 11571, 12597, 19227, 21489, 28101, 29393, 44863, 50141, 65569, 88179, 121771, 134589, 150423, 196707, 365313, 852397]
def baseA_19_29_7 : List ℕ := [1, 3, 13, 17, 19, 29, 39, 51, 57, 87, 221]
def restA_19_29_7 : List ℕ := [247, 323]
def baseA_19_29_13 : List ℕ := [1, 3, 7, 17, 19, 21, 29, 51, 57, 87, 119]
def restA_19_29_13 : List ℕ := [133, 203, 323, 357, 399]
def baseA_19_29_17 : List ℕ := [1, 3, 7, 13, 19, 21, 29, 39, 57, 87, 91]
def restA_19_29_17 : List ℕ := [133, 203, 247, 273, 377, 399]
def baseA_19_29_r : List ℕ := [1, 3, 7, 13, 17, 21, 29, 39, 51, 87, 91]
def restA_19_29_r : List ℕ := [119, 203, 221, 273, 357, 377, 493]
def baseA_19_29_s : List ℕ := [1, 3, 7, 13, 17, 19, 21, 39, 51, 57, 91]
def restA_19_29_s : List ℕ := [119, 133, 221, 247, 273, 323, 357, 399, 663, 741]
def baseD_19_31 : List ℕ := [1, 3, 7, 13, 17, 19, 21, 31, 39, 51, 57, 91]
def restD_19_31 : List ℕ := [93, 119, 133, 217, 221, 247, 273, 323, 357, 399, 403, 527, 589, 651, 663, 741, 969, 1209, 1547, 1581, 1729, 1767, 2261, 2821, 3689, 4123, 4199, 4641, 5187, 6783, 6851, 7657, 8463, 10013, 11067, 12369, 12597, 20553, 22971, 29393, 30039, 47957, 53599, 70091, 88179, 130169, 143871, 160797, 210273, 390507, 911183]
def baseA_19_31_7 : List ℕ := [1, 3, 13, 17, 19, 31, 39, 51, 57, 93, 221]
def restA_19_31_7 : List ℕ := [247, 323]
def baseA_19_31_13 : List ℕ := [1, 3, 7, 17, 19, 21, 31, 51, 57, 93, 119]
def restA_19_31_13 : List ℕ := [133, 217, 323, 357, 399]
def baseA_19_31_17 : List ℕ := [1, 3, 7, 13, 19, 21, 31, 39, 57, 91, 93]
def restA_19_31_17 : List ℕ := [133, 217, 247, 273, 399, 403]
def baseA_19_31_r : List ℕ := [1, 3, 7, 13, 17, 21, 31, 39, 51, 91, 93]
def restA_19_31_r : List ℕ := [119, 217, 221, 273, 357, 403, 527]
def baseA_19_31_s : List ℕ := [1, 3, 7, 13, 17, 19, 21, 39, 51, 57, 91]
def restA_19_31_s : List ℕ := [119, 133, 221, 247, 273, 323, 357, 399, 663, 741]
def baseD_23_29 : List ℕ := [1, 3, 7, 13, 17, 21, 23, 29, 39, 51, 69, 87]
def restD_23_29 : List ℕ := [91, 119, 161, 203, 221, 273, 299, 357, 377, 391, 483, 493, 609, 663, 667, 897, 1131, 1173, 1479, 1547, 2001, 2093, 2639, 2737, 3451, 4641, 4669, 5083, 6279, 6409, 7917, 8211, 8671, 10353, 11339, 14007, 15249, 19227, 26013, 34017, 35581, 44863, 60697, 79373, 106743, 134589, 147407, 182091, 238119, 442221, 1031849]
def baseA_23_29_7 : List ℕ := [1, 3, 13, 17, 23, 29, 39, 51, 69, 87, 221]
def restA_23_29_7 : List ℕ := [299, 377]
def baseA_23_29_13 : List ℕ := [1, 3, 7, 17, 21, 23, 29, 51, 69, 87, 119]
def restA_23_29_13 : List ℕ := [161, 203, 357, 391]
def baseA_23_29_17 : List ℕ := [1, 3, 7, 13, 21, 23, 29, 39, 69, 87]
def restA_23_29_17 : List ℕ := [91, 161, 203, 273, 299, 377, 483]
def baseA_23_29_r : List ℕ := [1, 3, 7, 13, 17, 21, 29, 39, 51, 87, 91]
def restA_23_29_r : List ℕ := [119, 203, 221, 273, 357, 377, 493, 609]
def baseA_23_29_s : List ℕ := [1, 3, 7, 13, 17, 21, 23, 39, 51, 69, 91]
def restA_23_29_s : List ℕ := [119, 161, 221, 273, 299, 357, 391, 483, 663]

lemma lift_step_spec {D : Finset ℕ} {m6 K p C SD : ℕ} {bA rA : List ℕ}
    (hp : p.Prime) (hC : 1 ≤ C) (hK : 0 < K)
    (hD_dvd : ∀ d ∈ D, d ∣ m6 * K ∧ d < m6 * K) (hSD : ∑ d ∈ D, d = SD)
    (hcovD : Covered D C (SD - C)) (hSD_2C : 2 * C ≤ SD)
    (hA : checkCovSpec C m6 p ((p + 2) * C - 1) bA rA = true) (k : ℕ) :
    ∃ E : Finset ℕ, ∃ SE : ℕ,
      (∀ d ∈ E, d ∣ m6 * (K * p ^ k) ∧ d < m6 * (K * p ^ k)) ∧
      ∑ d ∈ E, d = SE ∧
      p ^ k * SD ≤ SE ∧
      2 * C ≤ SE ∧
      Covered E C (SE - C) := by
  obtain ⟨A, SA, hA_dvd, hSA, htgt, hSA_2C, hcovA⟩ := checkCovSpec_sound hA
  have hA_clean : ∀ a ∈ A, a ∣ m6 * K ∧ a < m6 * K ∧ ¬ p ∣ a := by
    intro a ha
    obtain ⟨h1, h2, h3⟩ := hA_dvd a ha
    refine ⟨dvd_mul_of_dvd_left h1 K, lt_of_lt_of_le h2 (Nat.le_mul_of_pos_right m6 hK), ?_⟩
    rcases h3 with h0 | hnd
    · have := hp.pos; omega
    · exact hnd
  obtain ⟨E, SE, hE_dvd, hSE, hSE_ge, hcovE⟩ :=
    covered_mul_extend hp hC hD_dvd hSD hcovD hSD_2C hA_clean hSA hcovA hSA_2C (by omega) k
  have hSE_2C : 2 * C ≤ SE := by
    have : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
    nlinarith
  refine ⟨E, SE, ?_, hSE, hSE_ge, hSE_2C, hcovE⟩
  simpa [mul_assoc] using hE_dvd

lemma pair_cov_step {r s t e1 e2 e3 e4 e5 e6 m6 : ℕ}
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (h17r : 17 < r) (hrs : r < s) (hst : s < t)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (_he6 : 1 ≤ e6)
    (hm6 : m6 = 3 * 7 * 13 * 17 * r * s)
    {bD rD b7 r7 b13 r13 b17 r17 br rr bs rs : List ℕ} {targetD : ℕ}
    (hD : checkCovSpec C_COV m6 0 targetD bD rD = true)
    (h7 : checkCovSpec C_COV m6 7 (9 * C_COV - 1) b7 r7 = true)
    (h13 : checkCovSpec C_COV m6 13 (15 * C_COV - 1) b13 r13 = true)
    (h17 : checkCovSpec C_COV m6 17 (19 * C_COV - 1) b17 r17 = true)
    (hAr : checkCovSpec C_COV m6 r ((r + 2) * C_COV - 1) br rr = true)
    (hAs : checkCovSpec C_COV m6 s ((s + 2) * C_COV - 1) bs rs = true)
    (h87 : 7 * m6 ≤ 8 * targetD) (htD : (t + 2) * C_COV ≤ targetD + 1) :
    let n := 3 * 7 ^ e1 * 13 ^ e2 * 17 ^ e3 * r ^ e4 * s ^ e5 * t ^ e6
    ∃ E : Finset ℕ, E ⊆ n.properDivisors ∧
      ∃ SE : ℕ, 7 * n ≤ 8 * SE ∧ Covered E C_COV (SE - C_COV) := by
  intro n
  have hp7 : Nat.Prime 7 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp17 : Nat.Prime 17 := by decide
  have hC1 : 1 ≤ C_COV := by decide
  obtain ⟨D0, SD0, hD0_dvd, hSD0, htgtD, hSD0_2C, hcovD0⟩ := checkCovSpec_sound hD
  have hD0_clean : ∀ d ∈ D0, d ∣ m6 * 1 ∧ d < m6 * 1 := fun d hd => by
    simpa using And.intro (hD0_dvd d hd).1 (hD0_dvd d hd).2.1
  obtain ⟨E1, SE1, hE1_dvd, hSE1, hSE1_ge, hSE1_2C, hcovE1⟩ :=
    lift_step_spec hp7 hC1 Nat.one_pos hD0_clean hSD0 hcovD0 hSD0_2C h7 (e1 - 1)
  have hK1 : 0 < 1 * 7 ^ (e1 - 1) := by positivity
  obtain ⟨E2, SE2, hE2_dvd, hSE2, hSE2_ge, hSE2_2C, hcovE2⟩ :=
    lift_step_spec hp13 hC1 hK1 hE1_dvd hSE1 hcovE1 hSE1_2C h13 (e2 - 1)
  have hK2 : 0 < 1 * 7 ^ (e1 - 1) * 13 ^ (e2 - 1) := by positivity
  obtain ⟨E3, SE3, hE3_dvd, hSE3, hSE3_ge, hSE3_2C, hcovE3⟩ :=
    lift_step_spec hp17 hC1 hK2 hE2_dvd hSE2 hcovE2 hSE2_2C h17 (e3 - 1)
  have hK3 : 0 < 1 * 7 ^ (e1 - 1) * 13 ^ (e2 - 1) * 17 ^ (e3 - 1) := by positivity
  obtain ⟨E4, SE4, hE4_dvd, hSE4, hSE4_ge, hSE4_2C, hcovE4⟩ :=
    lift_step_spec hr hC1 hK3 hE3_dvd hSE3 hcovE3 hSE3_2C hAr (e4 - 1)
  have hK4 : 0 < 1 * 7 ^ (e1 - 1) * 13 ^ (e2 - 1) * 17 ^ (e3 - 1) * r ^ (e4 - 1) := by
    have := hr.pos; positivity
  obtain ⟨E5, SE5, hE5_dvd, hSE5, hSE5_ge, hSE5_2C, hcovE5⟩ :=
    lift_step_spec hs hC1 hK4 hE4_dvd hSE4 hcovE4 hSE4_2C hAs (e5 - 1)
  set K5 := 1 * 7 ^ (e1 - 1) * 13 ^ (e2 - 1) * 17 ^ (e3 - 1) * r ^ (e4 - 1) * s ^ (e5 - 1)
  have hK5 : 0 < K5 := by dsimp [K5]; have := hr.pos; have := hs.pos; positivity
  have ht_ndvd_m6 : ¬ t ∣ m6 := by
    rw [hm6]
    intro hdiv
    have hnot : ∀ q : ℕ, q.Prime → q < t → ¬ t ∣ q := fun q hq hlt hd => by
      have := (hq.dvd_iff_eq ht.ne_one).mp hd; omega
    rcases ht.dvd_mul.mp hdiv with h1 | hs_div
    · rcases ht.dvd_mul.mp h1 with h2 | hr_div
      · rcases ht.dvd_mul.mp h2 with h3 | h17_div
        · rcases ht.dvd_mul.mp h3 with h4 | h13_div
          · rcases ht.dvd_mul.mp h4 with h3_div | h7_div
            · exact hnot 3 Nat.prime_three (by omega) h3_div
            · exact hnot 7 hp7 (by omega) h7_div
          · exact hnot 13 hp13 (by omega) h13_div
        · exact hnot 17 hp17 (by omega) h17_div
      · exact hnot r hr (by omega) hr_div
    · exact hnot s hs hst hs_div
  have hD0_tfree : ∀ a ∈ D0, a ∣ m6 * K5 ∧ a < m6 * K5 ∧ ¬ t ∣ a := by
    intro a ha
    have h1 := (hD0_dvd a ha).1
    have h2 := (hD0_dvd a ha).2.1
    exact ⟨dvd_mul_of_dvd_left h1 K5, lt_of_lt_of_le h2 (Nat.le_mul_of_pos_right m6 hK5),
      fun hta => ht_ndvd_m6 (hta.trans h1)⟩
  obtain ⟨E6, SE6, hE6_dvd, hSE6, hSE6_ge, hcovE6⟩ :=
    covered_mul_extend ht hC1 hE5_dvd hSE5 hcovE5 hSE5_2C hD0_tfree hSD0 hcovD0 hSD0_2C (by omega) e6
  have hn_eq : m6 * K5 * t ^ e6 = n := by
    dsimp only [n, K5]
    rw [hm6]
    have p1 : 7 * 7 ^ (e1 - 1) = 7 ^ e1 := by rw [← pow_succ', Nat.sub_add_cancel he1]
    have p2 : 13 * 13 ^ (e2 - 1) = 13 ^ e2 := by rw [← pow_succ', Nat.sub_add_cancel he2]
    have p3 : 17 * 17 ^ (e3 - 1) = 17 ^ e3 := by rw [← pow_succ', Nat.sub_add_cancel he3]
    have p4 : r * r ^ (e4 - 1) = r ^ e4 := by rw [← pow_succ', Nat.sub_add_cancel he4]
    have p5 : s * s ^ (e5 - 1) = s ^ e5 := by rw [← pow_succ', Nat.sub_add_cancel he5]
    calc 3 * 7 * 13 * 17 * r * s *
          (1 * 7 ^ (e1 - 1) * 13 ^ (e2 - 1) * 17 ^ (e3 - 1) * r ^ (e4 - 1) * s ^ (e5 - 1)) * t ^ e6
        = 3 * (7 * 7 ^ (e1 - 1)) * (13 * 13 ^ (e2 - 1)) * (17 * 17 ^ (e3 - 1)) *
          (r * r ^ (e4 - 1)) * (s * s ^ (e5 - 1)) * t ^ e6 := by ring
      _ = 3 * 7 ^ e1 * 13 ^ e2 * 17 ^ e3 * r ^ e4 * s ^ e5 * t ^ e6 := by
          rw [p1, p2, p3, p4, p5]
  rw [hn_eq] at hE6_dvd
  have hK_mul : K5 * t ^ e6 * SD0 ≤ SE6 := by
    have h1 := Nat.mul_le_mul_left (t ^ e6) hSE5_ge
    have h2 := Nat.mul_le_mul_left (t ^ e6 * s ^ (e5 - 1)) hSE4_ge
    have h3 := Nat.mul_le_mul_left (t ^ e6 * s ^ (e5 - 1) * r ^ (e4 - 1)) hSE3_ge
    have h4 := Nat.mul_le_mul_left (t ^ e6 * s ^ (e5 - 1) * r ^ (e4 - 1) * 17 ^ (e3 - 1)) hSE2_ge
    have h5 := Nat.mul_le_mul_left (t ^ e6 * s ^ (e5 - 1) * r ^ (e4 - 1) * 17 ^ (e3 - 1) * 13 ^ (e2 - 1)) hSE1_ge
    dsimp only [K5]
    calc 1 * 7 ^ (e1 - 1) * 13 ^ (e2 - 1) * 17 ^ (e3 - 1) * r ^ (e4 - 1) * s ^ (e5 - 1) * t ^ e6 * SD0
        = t ^ e6 * s ^ (e5 - 1) * r ^ (e4 - 1) * 17 ^ (e3 - 1) * 13 ^ (e2 - 1) * (7 ^ (e1 - 1) * SD0) := by ring
      _ ≤ t ^ e6 * s ^ (e5 - 1) * r ^ (e4 - 1) * 17 ^ (e3 - 1) * 13 ^ (e2 - 1) * SE1 := h5
      _ = t ^ e6 * s ^ (e5 - 1) * r ^ (e4 - 1) * 17 ^ (e3 - 1) * (13 ^ (e2 - 1) * SE1) := by ring
      _ ≤ t ^ e6 * s ^ (e5 - 1) * r ^ (e4 - 1) * 17 ^ (e3 - 1) * SE2 := h4
      _ = t ^ e6 * s ^ (e5 - 1) * r ^ (e4 - 1) * (17 ^ (e3 - 1) * SE2) := by ring
      _ ≤ t ^ e6 * s ^ (e5 - 1) * r ^ (e4 - 1) * SE3 := h3
      _ = t ^ e6 * s ^ (e5 - 1) * (r ^ (e4 - 1) * SE3) := by ring
      _ ≤ t ^ e6 * s ^ (e5 - 1) * SE4 := h2
      _ = t ^ e6 * (s ^ (e5 - 1) * SE4) := by ring
      _ ≤ t ^ e6 * SE5 := h1
      _ ≤ SE6 := hSE6_ge
  have h78 : 7 * n ≤ 8 * SE6 := by
    have hm6_pos : 0 < m6 := by rw [hm6]; have := hr.pos; have := hs.pos; positivity
    have hmul : 7 * n * m6 ≤ 8 * SE6 * m6 := by
      have hnK : n = m6 * (K5 * t ^ e6) := by rw [← hn_eq]; ring
      calc 7 * n * m6 = (7 * m6) * (m6 * (K5 * t ^ e6)) := by rw [hnK]; ring
        _ ≤ (8 * targetD) * (m6 * (K5 * t ^ e6)) := Nat.mul_le_mul_right _ h87
        _ ≤ (8 * SD0) * (m6 * (K5 * t ^ e6)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 htgtD)
        _ = 8 * (K5 * t ^ e6 * SD0) * m6 := by ring
        _ ≤ 8 * SE6 * m6 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hK_mul)
    exact Nat.le_of_mul_le_mul_right hmul hm6_pos
  refine ⟨E6, ?_, SE6, h78, hcovE6⟩
  intro d hd
  exact Nat.mem_properDivisors.mpr (hE6_dvd d hd)

lemma ok_cov_19_23 :
    checkCovSpec C_COV (3*7*13*17*19*23) 0 1842603 baseD_19_23 restD_19_23 = true ∧
    checkCovSpec C_COV (3*7*13*17*19*23) 7 (9*C_COV-1) baseA_19_23_7 restA_19_23_7 = true ∧
    checkCovSpec C_COV (3*7*13*17*19*23) 13 (15*C_COV-1) baseA_19_23_13 restA_19_23_13 = true ∧
    checkCovSpec C_COV (3*7*13*17*19*23) 17 (19*C_COV-1) baseA_19_23_17 restA_19_23_17 = true ∧
    checkCovSpec C_COV (3*7*13*17*19*23) 19 (21*C_COV-1) baseA_19_23_r restA_19_23_r = true ∧
    checkCovSpec C_COV (3*7*13*17*19*23) 23 (25*C_COV-1) baseA_19_23_s restA_19_23_s = true := by
  decide

lemma ok_cov_19_29 :
    checkCovSpec C_COV (3*7*13*17*19*29) 0 2281209 baseD_19_29 restD_19_29 = true ∧
    checkCovSpec C_COV (3*7*13*17*19*29) 7 (9*C_COV-1) baseA_19_29_7 restA_19_29_7 = true ∧
    checkCovSpec C_COV (3*7*13*17*19*29) 13 (15*C_COV-1) baseA_19_29_13 restA_19_29_13 = true ∧
    checkCovSpec C_COV (3*7*13*17*19*29) 17 (19*C_COV-1) baseA_19_29_17 restA_19_29_17 = true ∧
    checkCovSpec C_COV (3*7*13*17*19*29) 19 (21*C_COV-1) baseA_19_29_r restA_19_29_r = true ∧
    checkCovSpec C_COV (3*7*13*17*19*29) 29 (31*C_COV-1) baseA_19_29_s restA_19_29_s = true := by
  decide

lemma ok_cov_19_31 :
    checkCovSpec C_COV (3*7*13*17*19*31) 0 2427411 baseD_19_31 restD_19_31 = true ∧
    checkCovSpec C_COV (3*7*13*17*19*31) 7 (9*C_COV-1) baseA_19_31_7 restA_19_31_7 = true ∧
    checkCovSpec C_COV (3*7*13*17*19*31) 13 (15*C_COV-1) baseA_19_31_13 restA_19_31_13 = true ∧
    checkCovSpec C_COV (3*7*13*17*19*31) 17 (19*C_COV-1) baseA_19_31_17 restA_19_31_17 = true ∧
    checkCovSpec C_COV (3*7*13*17*19*31) 19 (21*C_COV-1) baseA_19_31_r restA_19_31_r = true ∧
    checkCovSpec C_COV (3*7*13*17*19*31) 31 (33*C_COV-1) baseA_19_31_s restA_19_31_s = true := by
  decide

lemma ok_cov_23_29 :
    checkCovSpec C_COV (3*7*13*17*23*29) 0 2710533 baseD_23_29 restD_23_29 = true ∧
    checkCovSpec C_COV (3*7*13*17*23*29) 7 (9*C_COV-1) baseA_23_29_7 restA_23_29_7 = true ∧
    checkCovSpec C_COV (3*7*13*17*23*29) 13 (15*C_COV-1) baseA_23_29_13 restA_23_29_13 = true ∧
    checkCovSpec C_COV (3*7*13*17*23*29) 17 (19*C_COV-1) baseA_23_29_17 restA_23_29_17 = true ∧
    checkCovSpec C_COV (3*7*13*17*23*29) 23 (25*C_COV-1) baseA_23_29_r restA_23_29_r = true ∧
    checkCovSpec C_COV (3*7*13*17*23*29) 29 (31*C_COV-1) baseA_23_29_s restA_23_29_s = true := by
  decide

/- ### Section 3: Branch-and-bound certificate proving `100 ≤ sigma 1 n - 2 * n` -/

structure Box where
  e1 : ℕ
  e2 : ℕ
  e3 : ℕ
  e4 : ℕ
  e5 : ℕ
  e6 : ℕ
  f1 : Bool
  f2 : Bool
  f3 : Bool
  f4 : Bool
  f5 : Bool
  f6 : Bool

def initBox (e7min : ℕ) : Box :=
  ⟨e7min, 1, 1, 1, 1, 1, false, false, false, false, false, false⟩

def Box.Fits (b : Box) (a1 a2 a3 a4 a5 a6 : ℕ) : Prop :=
  (b.e1 ≤ a1 ∧ (b.f1 = true → a1 = b.e1)) ∧
  (b.e2 ≤ a2 ∧ (b.f2 = true → a2 = b.e2)) ∧
  (b.e3 ≤ a3 ∧ (b.f3 = true → a3 = b.e3)) ∧
  (b.e4 ≤ a4 ∧ (b.f4 = true → a4 = b.e4)) ∧
  (b.e5 ≤ a5 ∧ (b.f5 = true → a5 = b.e5)) ∧
  (b.e6 ≤ a6 ∧ (b.f6 = true → a6 = b.e6))

inductive Cert
  | limit
  | notAbund
  | notPrim (j : Fin 7)
  | excessOk
  | split (i : Fin 6) (eqC geC : Cert)

def evalCert (r s t : ℕ) (b : Box) : Cert → Bool
  | .limit =>
      decide (LIMIT ≤ 3 * 7 ^ b.e1 * 13 ^ b.e2 * 17 ^ b.e3 * r ^ b.e4 * s ^ b.e5 * t ^ b.e6)
  | .notAbund =>
      let n1 := if b.f1 then powSum 7 b.e1 else 7
      let d1 := if b.f1 then 7 ^ b.e1 else 6
      let n2 := if b.f2 then powSum 13 b.e2 else 13
      let d2 := if b.f2 then 13 ^ b.e2 else 12
      let n3 := if b.f3 then powSum 17 b.e3 else 17
      let d3 := if b.f3 then 17 ^ b.e3 else 16
      let n4 := if b.f4 then powSum r b.e4 else r
      let d4 := if b.f4 then r ^ b.e4 else r - 1
      let n5 := if b.f5 then powSum s b.e5 else s
      let d5 := if b.f5 then s ^ b.e5 else s - 1
      let n6 := if b.f6 then powSum t b.e6 else t
      let d6 := if b.f6 then t ^ b.e6 else t - 1
      decide (4 * n1 * n2 * n3 * n4 * n5 * n6 ≤ 2 * (3 * d1 * d2 * d3 * d4 * d5 * d6))
  | .notPrim j =>
      match j with
      | ⟨0, _⟩ =>
          let m := 7 ^ b.e1 * 13 ^ b.e2 * 17 ^ b.e3 * r ^ b.e4 * s ^ b.e5 * t ^ b.e6
          let sg := powSum 7 b.e1 * powSum 13 b.e2 * powSum 17 b.e3 *
            powSum r b.e4 * powSum s b.e5 * powSum t b.e6
          decide (2 * m ≤ sg)
      | ⟨1, _⟩ =>
          let m := 3 * 7 ^ (b.e1 - 1) * 13 ^ b.e2 * 17 ^ b.e3 * r ^ b.e4 * s ^ b.e5 * t ^ b.e6
          let sg := 4 * powSum 7 (b.e1 - 1) * powSum 13 b.e2 * powSum 17 b.e3 *
            powSum r b.e4 * powSum s b.e5 * powSum t b.e6
          decide (1 ≤ b.e1 ∧ 2 * m ≤ sg)
      | ⟨2, _⟩ =>
          let m := 3 * 7 ^ b.e1 * 13 ^ (b.e2 - 1) * 17 ^ b.e3 * r ^ b.e4 * s ^ b.e5 * t ^ b.e6
          let sg := 4 * powSum 7 b.e1 * powSum 13 (b.e2 - 1) * powSum 17 b.e3 *
            powSum r b.e4 * powSum s b.e5 * powSum t b.e6
          decide (1 ≤ b.e2 ∧ 2 * m ≤ sg)
      | ⟨3, _⟩ =>
          let m := 3 * 7 ^ b.e1 * 13 ^ b.e2 * 17 ^ (b.e3 - 1) * r ^ b.e4 * s ^ b.e5 * t ^ b.e6
          let sg := 4 * powSum 7 b.e1 * powSum 13 b.e2 * powSum 17 (b.e3 - 1) *
            powSum r b.e4 * powSum s b.e5 * powSum t b.e6
          decide (1 ≤ b.e3 ∧ 2 * m ≤ sg)
      | ⟨4, _⟩ =>
          let m := 3 * 7 ^ b.e1 * 13 ^ b.e2 * 17 ^ b.e3 * r ^ (b.e4 - 1) * s ^ b.e5 * t ^ b.e6
          let sg := 4 * powSum 7 b.e1 * powSum 13 b.e2 * powSum 17 b.e3 *
            powSum r (b.e4 - 1) * powSum s b.e5 * powSum t b.e6
          decide (1 ≤ b.e4 ∧ 2 * m ≤ sg)
      | ⟨5, _⟩ =>
          let m := 3 * 7 ^ b.e1 * 13 ^ b.e2 * 17 ^ b.e3 * r ^ b.e4 * s ^ (b.e5 - 1) * t ^ b.e6
          let sg := 4 * powSum 7 b.e1 * powSum 13 b.e2 * powSum 17 b.e3 *
            powSum r b.e4 * powSum s (b.e5 - 1) * powSum t b.e6
          decide (1 ≤ b.e5 ∧ 2 * m ≤ sg)
      | ⟨6, _⟩ =>
          let m := 3 * 7 ^ b.e1 * 13 ^ b.e2 * 17 ^ b.e3 * r ^ b.e4 * s ^ b.e5 * t ^ (b.e6 - 1)
          let sg := 4 * powSum 7 b.e1 * powSum 13 b.e2 * powSum 17 b.e3 *
            powSum r b.e4 * powSum s b.e5 * powSum t (b.e6 - 1)
          decide (1 ≤ b.e6 ∧ 2 * m ≤ sg)
  | .excessOk =>
      let m := 3 * 7 ^ b.e1 * 13 ^ b.e2 * 17 ^ b.e3 * r ^ b.e4 * s ^ b.e5 * t ^ b.e6
      let sg := 4 * powSum 7 b.e1 * powSum 13 b.e2 * powSum 17 b.e3 *
        powSum r b.e4 * powSum s b.e5 * powSum t b.e6
      decide (2 * m + C_COV ≤ sg)
  | .split i eqC geC =>
      match i with
      | ⟨0, _⟩ => evalCert r s t { b with f1 := true } eqC && evalCert r s t { b with e1 := b.e1 + 1 } geC
      | ⟨1, _⟩ => evalCert r s t { b with f2 := true } eqC && evalCert r s t { b with e2 := b.e2 + 1 } geC
      | ⟨2, _⟩ => evalCert r s t { b with f3 := true } eqC && evalCert r s t { b with e3 := b.e3 + 1 } geC
      | ⟨3, _⟩ => evalCert r s t { b with f4 := true } eqC && evalCert r s t { b with e4 := b.e4 + 1 } geC
      | ⟨4, _⟩ => evalCert r s t { b with f5 := true } eqC && evalCert r s t { b with e5 := b.e5 + 1 } geC
      | ⟨5, _⟩ => evalCert r s t { b with f6 := true } eqC && evalCert r s t { b with e6 := b.e6 + 1 } geC

lemma coord_bound {p e a : ℕ} {f : Bool} (hp : 1 < p) (hfit : e ≤ a ∧ (f = true → a = e)) :
    powSum p a * (if f then p ^ e else p - 1) ≤ p ^ a * (if f then powSum p e else p) ∧
    0 < (if f then p ^ e else p - 1) := by
  cases f with
  | true =>
    have hae : a = e := hfit.2 rfl
    subst hae
    exact ⟨le_of_eq (mul_comm _ _), pow_pos (by omega) _⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact ⟨(powSum_mul_pred_lt hp a).le, by omega⟩

lemma mul_le_mul_six {x1 x2 x3 x4 x5 x6 y1 y2 y3 y4 y5 y6 : ℕ}
    (h1 : x1 ≤ y1) (h2 : x2 ≤ y2) (h3 : x3 ≤ y3) (h4 : x4 ≤ y4) (h5 : x5 ≤ y5) (h6 : x6 ≤ y6) :
    x1 * x2 * x3 * x4 * x5 * x6 ≤ y1 * y2 * y3 * y4 * y5 * y6 :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6

lemma prod7_dvd {p0 p1 p2 p3 p4 p5 p6 a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : ℕ}
    (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3)
    (h4 : a4 ≤ b4) (h5 : a5 ≤ b5) (h6 : a6 ≤ b6) :
    p0 ^ a0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6 ∣
      p0 ^ b0 * p1 ^ b1 * p2 ^ b2 * p3 ^ b3 * p4 ^ b4 * p5 ^ b5 * p6 ^ b6 :=
  mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
    (Nat.pow_dvd_pow p0 h0) (Nat.pow_dvd_pow p1 h1)) (Nat.pow_dvd_pow p2 h2))
    (Nat.pow_dvd_pow p3 h3)) (Nat.pow_dvd_pow p4 h4)) (Nat.pow_dvd_pow p5 h5))
    (Nat.pow_dvd_pow p6 h6)

lemma mul_lt_mul_of_pos_le_lt {a b c d : ℕ} (ha : 0 < a) (h1 : a ≤ c) (h2 : b < d) :
    a * b < c * d :=
  lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h2 ha) (Nat.mul_le_mul_right d h1)

lemma mul_lt_mul_of_lt_le_pos {a b c d : ℕ} (hd : 0 < d) (h1 : a < c) (h2 : b ≤ d) :
    a * b < c * d :=
  lt_of_le_of_lt (Nat.mul_le_mul_left a h2) (Nat.mul_lt_mul_of_pos_right h1 hd)

lemma prod6_lt_of_le_lt {x1 x2 x3 x4 x5 x6 y1 y2 y3 y4 y5 y6 : ℕ}
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4) (hx5 : 0 < x5) (hx6 : 0 < x6)
    (h1 : x1 ≤ y1) (h2 : x2 ≤ y2) (h3 : x3 ≤ y3) (h4 : x4 ≤ y4) (h5 : x5 ≤ y5) (h6 : x6 ≤ y6)
    (hlt : x1 < y1 ∨ x2 < y2 ∨ x3 < y3 ∨ x4 < y4 ∨ x5 < y5 ∨ x6 < y6) :
    x1 * x2 * x3 * x4 * x5 * x6 < y1 * y2 * y3 * y4 * y5 * y6 := by
  have hy2 : 0 < y2 := lt_of_lt_of_le hx2 h2
  have hy3 : 0 < y3 := lt_of_lt_of_le hx3 h3
  have hy4 : 0 < y4 := lt_of_lt_of_le hx4 h4
  have hy5 : 0 < y5 := lt_of_lt_of_le hx5 h5
  have hy6 : 0 < y6 := lt_of_lt_of_le hx6 h6
  have hx12 : 0 < x1 * x2 := Nat.mul_pos hx1 hx2
  have hx123 : 0 < x1 * x2 * x3 := Nat.mul_pos hx12 hx3
  have hx1234 : 0 < x1 * x2 * x3 * x4 := Nat.mul_pos hx123 hx4
  have hx12345 : 0 < x1 * x2 * x3 * x4 * x5 := Nat.mul_pos hx1234 hx5
  have h12 : x1 * x2 ≤ y1 * y2 := Nat.mul_le_mul h1 h2
  have h123 : x1 * x2 * x3 ≤ y1 * y2 * y3 := Nat.mul_le_mul h12 h3
  have h1234 : x1 * x2 * x3 * x4 ≤ y1 * y2 * y3 * y4 := Nat.mul_le_mul h123 h4
  have h12345 : x1 * x2 * x3 * x4 * x5 ≤ y1 * y2 * y3 * y4 * y5 := Nat.mul_le_mul h1234 h5
  rcases hlt with h | h | h | h | h | h
  · exact mul_lt_mul_of_lt_le_pos hy6 (mul_lt_mul_of_lt_le_pos hy5 (mul_lt_mul_of_lt_le_pos hy4 (mul_lt_mul_of_lt_le_pos hy3 (mul_lt_mul_of_lt_le_pos hy2 h h2) h3) h4) h5) h6
  · exact mul_lt_mul_of_lt_le_pos hy6 (mul_lt_mul_of_lt_le_pos hy5 (mul_lt_mul_of_lt_le_pos hy4 (mul_lt_mul_of_lt_le_pos hy3 (mul_lt_mul_of_pos_le_lt hx1 h1 h) h3) h4) h5) h6
  · exact mul_lt_mul_of_lt_le_pos hy6 (mul_lt_mul_of_lt_le_pos hy5 (mul_lt_mul_of_lt_le_pos hy4 (mul_lt_mul_of_pos_le_lt hx12 h12 h) h4) h5) h6
  · exact mul_lt_mul_of_lt_le_pos hy6 (mul_lt_mul_of_lt_le_pos hy5 (mul_lt_mul_of_pos_le_lt hx123 h123 h) h5) h6
  · exact mul_lt_mul_of_lt_le_pos hy6 (mul_lt_mul_of_pos_le_lt hx1234 h1234 h) h6
  · exact mul_lt_mul_of_pos_le_lt hx12345 h12345 h

lemma notPrim_contra_of_dvd_lt {n m : ℕ} (hdvd : m ∣ n) (hlt : m < n)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) (hab : 2 * m ≤ sigma 1 m) : False := by
  have hd' := hprim m (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩)
  unfold Nat.Deficient at hd'
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hab
  omega

lemma notPrim_prod7_contra {n r s t a1 a2 a3 a4 a5 a6 c1 c2 c3 c4 c5 c6 : ℕ}
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (h17r : 17 < r) (hrs : r < s) (hst : s < t)
    (hn_eq : n = 3 * 7 ^ a1 * 13 ^ a2 * 17 ^ a3 * r ^ a4 * s ^ a5 * t ^ a6)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (h1 : c1 ≤ a1) (h2 : c2 ≤ a2) (h3 : c3 ≤ a3) (h4 : c4 ≤ a4) (h5 : c5 ≤ a5) (h6 : c6 ≤ a6)
    (hstrict : c1 < a1 ∨ c2 < a2 ∨ c3 < a3 ∨ c4 < a4 ∨ c5 < a5 ∨ c6 < a6)
    (hab : 2 * (3 * 7 ^ c1 * 13 ^ c2 * 17 ^ c3 * r ^ c4 * s ^ c5 * t ^ c6) ≤
      4 * powSum 7 c1 * powSum 13 c2 * powSum 17 c3 * powSum r c4 * powSum s c5 * powSum t c6) :
    False := by
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hp7 : Nat.Prime 7 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp17 : Nat.Prime 17 := by decide
  set m := 3 * 7 ^ c1 * 13 ^ c2 * 17 ^ c3 * r ^ c4 * s ^ c5 * t ^ c6
  have hdvd : m ∣ n := by
    rw [hn_eq]
    simpa [m, pow_one] using prod7_dvd (p0 := 3) (p1 := 7) (p2 := 13) (p3 := 17) (p4 := r) (p5 := s) (p6 := t)
      (a0 := 1) (b0 := 1) le_rfl h1 h2 h3 h4 h5 h6
  have hlt6 : 7 ^ c1 * 13 ^ c2 * 17 ^ c3 * r ^ c4 * s ^ c5 * t ^ c6 <
      7 ^ a1 * 13 ^ a2 * 17 ^ a3 * r ^ a4 * s ^ a5 * t ^ a6 := by
    refine prod6_lt_of_le_lt (pow_pos (by omega) _) (pow_pos (by omega) _) (pow_pos (by omega) _)
      (pow_pos hr.pos _) (pow_pos hs.pos _) (pow_pos ht.pos _)
      (Nat.pow_le_pow_right (by omega) h1) (Nat.pow_le_pow_right (by omega) h2)
      (Nat.pow_le_pow_right (by omega) h3) (Nat.pow_le_pow_right hr.pos h4)
      (Nat.pow_le_pow_right hs.pos h5) (Nat.pow_le_pow_right ht.pos h6) ?_
    rcases hstrict with h | h | h | h | h | h
    · exact Or.inl (Nat.pow_lt_pow_right (by omega) h)
    · exact Or.inr (Or.inl (Nat.pow_lt_pow_right (by omega) h))
    · exact Or.inr (Or.inr (Or.inl (Nat.pow_lt_pow_right (by omega) h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Nat.pow_lt_pow_right hr.one_lt h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Nat.pow_lt_pow_right hs.one_lt h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Nat.pow_lt_pow_right ht.one_lt h)))))
  have hlt : m < n := by
    have h3 : 3 * (7 ^ c1 * 13 ^ c2 * 17 ^ c3 * r ^ c4 * s ^ c5 * t ^ c6) <
        3 * (7 ^ a1 * 13 ^ a2 * 17 ^ a3 * r ^ a4 * s ^ a5 * t ^ a6) :=
      Nat.mul_lt_mul_of_pos_left hlt6 (by omega)
    rw [hn_eq]
    simpa [m, mul_assoc] using h3
  have hsig_m : sigma 1 m = 4 * powSum 7 c1 * powSum 13 c2 * powSum 17 c3 *
      powSum r c4 * powSum s c5 * powSum t c6 := by
    have h := sigma_prod7 (e0 := 1) (e1 := c1) (e2 := c2) (e3 := c3) (e4 := c4) (e5 := c5) (e6 := c6)
      hp3 hp7 hp13 hp17 hr hs ht (by norm_num) (by norm_num) (by norm_num) h17r hrs hst
    simpa [m, pow_one, powSum] using h
  exact notPrim_contra_of_dvd_lt hdvd hlt hprim (hsig_m ▸ hab)

lemma evalCert_notAbund_sound {n r s t a1 a2 a3 a4 a5 a6 : ℕ}
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hn_eq : n = 3 * 7 ^ a1 * 13 ^ a2 * 17 ^ a3 * r ^ a4 * s ^ a5 * t ^ a6)
    (hsig_n : sigma 1 n =
      4 * powSum 7 a1 * powSum 13 a2 * powSum 17 a3 * powSum r a4 * powSum s a5 * powSum t a6)
    (hab_sig : 2 * n < sigma 1 n) (b : Box)
    (hfit : b.Fits a1 a2 a3 a4 a5 a6) (hev : evalCert r s t b .notAbund = true) : False := by
  simp only [evalCert, decide_eq_true_eq] at hev
  obtain ⟨hf1, hf2, hf3, hf4, hf5, hf6⟩ := hfit
  obtain ⟨c1, hd1⟩ := coord_bound (p := 7) (by norm_num) hf1
  obtain ⟨c2, hd2⟩ := coord_bound (p := 13) (by norm_num) hf2
  obtain ⟨c3, hd3⟩ := coord_bound (p := 17) (by norm_num) hf3
  obtain ⟨c4, hd4⟩ := coord_bound (p := r) hr.one_lt hf4
  obtain ⟨c5, hd5⟩ := coord_bound (p := s) hs.one_lt hf5
  obtain ⟨c6, hd6⟩ := coord_bound (p := t) ht.one_lt hf6
  set n1 := if b.f1 then powSum 7 b.e1 else 7
  set d1 := if b.f1 then 7 ^ b.e1 else 6
  set n2 := if b.f2 then powSum 13 b.e2 else 13
  set d2 := if b.f2 then 13 ^ b.e2 else 12
  set n3 := if b.f3 then powSum 17 b.e3 else 17
  set d3 := if b.f3 then 17 ^ b.e3 else 16
  set n4 := if b.f4 then powSum r b.e4 else r
  set d4 := if b.f4 then r ^ b.e4 else r - 1
  set n5 := if b.f5 then powSum s b.e5 else s
  set d5 := if b.f5 then s ^ b.e5 else s - 1
  set n6 := if b.f6 then powSum t b.e6 else t
  set d6 := if b.f6 then t ^ b.e6 else t - 1
  have hmul := mul_le_mul_six c1 c2 c3 c4 c5 c6
  have hden_pos : 0 < 3 * d1 * d2 * d3 * d4 * d5 * d6 := by positivity
  have hstep1 : sigma 1 n * (3 * d1 * d2 * d3 * d4 * d5 * d6) ≤
      n * (4 * n1 * n2 * n3 * n4 * n5 * n6) := by
    rw [hsig_n, hn_eq]
    calc 4 * powSum 7 a1 * powSum 13 a2 * powSum 17 a3 * powSum r a4 * powSum s a5 * powSum t a6 *
          (3 * d1 * d2 * d3 * d4 * d5 * d6)
        = 12 * ((powSum 7 a1 * d1) * (powSum 13 a2 * d2) * (powSum 17 a3 * d3) *
            (powSum r a4 * d4) * (powSum s a5 * d5) * (powSum t a6 * d6)) := by ring
      _ ≤ 12 * ((7 ^ a1 * n1) * (13 ^ a2 * n2) * (17 ^ a3 * n3) *
            (r ^ a4 * n4) * (s ^ a5 * n5) * (t ^ a6 * n6)) := Nat.mul_le_mul_left 12 hmul
      _ = 3 * 7 ^ a1 * 13 ^ a2 * 17 ^ a3 * r ^ a4 * s ^ a5 * t ^ a6 *
            (4 * n1 * n2 * n3 * n4 * n5 * n6) := by ring
  have hstep2 : n * (4 * n1 * n2 * n3 * n4 * n5 * n6) ≤
      n * (2 * (3 * d1 * d2 * d3 * d4 * d5 * d6)) := Nat.mul_le_mul_left n hev
  have hstep3 : sigma 1 n * (3 * d1 * d2 * d3 * d4 * d5 * d6) ≤
      (2 * n) * (3 * d1 * d2 * d3 * d4 * d5 * d6) := by
    have := hstep1.trans hstep2
    linarith
  have hle := Nat.le_of_mul_le_mul_right hstep3 hden_pos
  omega

lemma evalCert_notPrim_sound {n r s t a1 a2 a3 a4 a5 a6 : ℕ}
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (h17r : 17 < r) (hrs : r < s) (hst : s < t)
    (hn_eq : n = 3 * 7 ^ a1 * 13 ^ a2 * 17 ^ a3 * r ^ a4 * s ^ a5 * t ^ a6)
    (hn_pos : 0 < n) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (j : Fin 7) (b : Box) (hfit : b.Fits a1 a2 a3 a4 a5 a6)
    (hev : evalCert r s t b (.notPrim j) = true) : False := by
  have hp7 : Nat.Prime 7 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp17 : Nat.Prime 17 := by decide
  obtain ⟨⟨h1, _⟩, ⟨h2, _⟩, ⟨h3, _⟩, ⟨h4, _⟩, ⟨h5, _⟩, ⟨h6, _⟩⟩ := hfit
  fin_cases j
  · simp only [evalCert, decide_eq_true_eq] at hev
    set m := 7 ^ b.e1 * 13 ^ b.e2 * 17 ^ b.e3 * r ^ b.e4 * s ^ b.e5 * t ^ b.e6
    have hdvd : m * 3 ∣ n := by
      rw [hn_eq]
      have := prod7_dvd (p0 := 3) (p1 := 7) (p2 := 13) (p3 := 17) (p4 := r) (p5 := s) (p6 := t)
        (a0 := 1) (b0 := 1) le_rfl h1 h2 h3 h4 h5 h6
      simpa [m, pow_one, mul_comm, mul_left_comm, mul_assoc] using this
    have hm_pos : 0 < m := by dsimp [m]; have := hr.pos; have := hs.pos; have := ht.pos; positivity
    have hlt : m < n := lt_of_lt_of_le (by omega : m < m * 3) (Nat.le_of_dvd hn_pos hdvd)
    have hsig_m : sigma 1 m = powSum 7 b.e1 * powSum 13 b.e2 * powSum 17 b.e3 *
        powSum r b.e4 * powSum s b.e5 * powSum t b.e6 :=
      sigma_prod6 hp7 hp13 hp17 hr hs ht (by norm_num) (by norm_num) (by norm_num) h17r hrs hst
    exact notPrim_contra_of_dvd_lt (dvd_of_mul_right_dvd hdvd) hlt hprim (hsig_m ▸ hev)
  · simp only [evalCert, decide_eq_true_eq] at hev
    exact notPrim_prod7_contra hr hs ht h17r hrs hst hn_eq hprim
      (by omega) h2 h3 h4 h5 h6 (Or.inl (by omega)) hev.2
  · simp only [evalCert, decide_eq_true_eq] at hev
    exact notPrim_prod7_contra hr hs ht h17r hrs hst hn_eq hprim
      h1 (by omega) h3 h4 h5 h6 (Or.inr (Or.inl (by omega))) hev.2
  · simp only [evalCert, decide_eq_true_eq] at hev
    exact notPrim_prod7_contra hr hs ht h17r hrs hst hn_eq hprim
      h1 h2 (by omega) h4 h5 h6 (Or.inr (Or.inr (Or.inl (by omega)))) hev.2
  · simp only [evalCert, decide_eq_true_eq] at hev
    exact notPrim_prod7_contra hr hs ht h17r hrs hst hn_eq hprim
      h1 h2 h3 (by omega) h5 h6 (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))) hev.2
  · simp only [evalCert, decide_eq_true_eq] at hev
    exact notPrim_prod7_contra hr hs ht h17r hrs hst hn_eq hprim
      h1 h2 h3 h4 (by omega) h6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))) hev.2
  · simp only [evalCert, decide_eq_true_eq] at hev
    exact notPrim_prod7_contra hr hs ht h17r hrs hst hn_eq hprim
      h1 h2 h3 h4 h5 (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))) hev.2

lemma evalCert_excessOk_sound {n r s t a1 a2 a3 a4 a5 a6 : ℕ}
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (h17r : 17 < r) (hrs : r < s) (hst : s < t)
    (hn_eq : n = 3 * 7 ^ a1 * 13 ^ a2 * 17 ^ a3 * r ^ a4 * s ^ a5 * t ^ a6)
    (hn_pos : 0 < n) (b : Box) (hfit : b.Fits a1 a2 a3 a4 a5 a6)
    (hev : evalCert r s t b .excessOk = true) : C_COV ≤ sigma 1 n - 2 * n := by
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hp7 : Nat.Prime 7 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp17 : Nat.Prime 17 := by decide
  simp only [evalCert, decide_eq_true_eq] at hev
  obtain ⟨⟨h1, _⟩, ⟨h2, _⟩, ⟨h3, _⟩, ⟨h4, _⟩, ⟨h5, _⟩, ⟨h6, _⟩⟩ := hfit
  set m := 3 * 7 ^ b.e1 * 13 ^ b.e2 * 17 ^ b.e3 * r ^ b.e4 * s ^ b.e5 * t ^ b.e6
  have hdvd : m ∣ n := by
    rw [hn_eq]
    simpa [m, pow_one] using prod7_dvd (p0 := 3) (p1 := 7) (p2 := 13) (p3 := 17) (p4 := r) (p5 := s) (p6 := t)
      (a0 := 1) (b0 := 1) le_rfl h1 h2 h3 h4 h5 h6
  have hsig_m : sigma 1 m = 4 * powSum 7 b.e1 * powSum 13 b.e2 * powSum 17 b.e3 *
      powSum r b.e4 * powSum s b.e5 * powSum t b.e6 := by
    have h := sigma_prod7 (e0 := 1) (e1 := b.e1) (e2 := b.e2) (e3 := b.e3) (e4 := b.e4) (e5 := b.e5) (e6 := b.e6)
      hp3 hp7 hp13 hp17 hr hs ht (by norm_num) (by norm_num) (by norm_num) h17r hrs hst
    simpa [m, pow_one, powSum] using h
  have hmono := excess_mono_of_dvd hdvd hn_pos (by omega : 2 * m ≤ sigma 1 m)
  omega

lemma evalCert_sound {n r s t a1 a2 a3 a4 a5 a6 : ℕ}
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (h17r : 17 < r) (hrs : r < s) (hst : s < t)
    (hn_eq : n = 3 * 7 ^ a1 * 13 ^ a2 * 17 ^ a3 * r ^ a4 * s ^ a5 * t ^ a6)
    (hsize : n < LIMIT) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    ∀ (c : Cert) (b : Box), b.Fits a1 a2 a3 a4 a5 a6 → evalCert r s t b c = true →
      C_COV ≤ sigma 1 n - 2 * n := by
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hp7 : Nat.Prime 7 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp17 : Nat.Prime 17 := by decide
  have hn_pos : 0 < n := by rw [hn_eq]; have := hr.pos; have := hs.pos; have := ht.pos; positivity
  have hsig_n : sigma 1 n =
      4 * powSum 7 a1 * powSum 13 a2 * powSum 17 a3 * powSum r a4 * powSum s a5 * powSum t a6 := by
    have h := sigma_prod7 (e0 := 1) (e1 := a1) (e2 := a2) (e3 := a3) (e4 := a4) (e5 := a5) (e6 := a6)
      hp3 hp7 hp13 hp17 hr hs ht (by norm_num) (by norm_num) (by norm_num) h17r hrs hst
    simpa [← hn_eq, pow_one, powSum] using h
  have hab_sig : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp ha
  intro c
  induction c with
  | limit =>
    intro b hfit hev
    simp only [evalCert, decide_eq_true_eq] at hev
    obtain ⟨⟨h1, _⟩, ⟨h2, _⟩, ⟨h3, _⟩, ⟨h4, _⟩, ⟨h5, _⟩, ⟨h6, _⟩⟩ := hfit
    have hdvd : 3 * 7 ^ b.e1 * 13 ^ b.e2 * 17 ^ b.e3 * r ^ b.e4 * s ^ b.e5 * t ^ b.e6 ∣ n := by
      rw [hn_eq]
      simpa [pow_one] using prod7_dvd (p0 := 3) (p1 := 7) (p2 := 13) (p3 := 17) (p4 := r) (p5 := s) (p6 := t)
        (a0 := 1) (b0 := 1) le_rfl h1 h2 h3 h4 h5 h6
    have hle := Nat.le_of_dvd hn_pos hdvd
    omega
  | notAbund =>
    intro b hfit hev
    exact False.elim (evalCert_notAbund_sound hr hs ht hn_eq hsig_n hab_sig b hfit hev)
  | notPrim j =>
    intro b hfit hev
    exact False.elim (evalCert_notPrim_sound hr hs ht h17r hrs hst hn_eq hn_pos hprim j b hfit hev)
  | excessOk =>
    intro b hfit hev
    exact evalCert_excessOk_sound hr hs ht h17r hrs hst hn_eq hn_pos b hfit hev
  | split i eqC geC ihEq ihGe =>
    intro b hfit hev
    obtain ⟨hf1, hf2, hf3, hf4, hf5, hf6⟩ := hfit
    fin_cases i
    · simp only [evalCert, Bool.and_eq_true] at hev
      by_cases h : a1 = b.e1
      · exact ihEq { b with f1 := true } ⟨⟨hf1.1, fun _ => h⟩, hf2, hf3, hf4, hf5, hf6⟩ hev.1
      · exact ihGe { b with e1 := b.e1 + 1 } ⟨⟨by dsimp; omega, fun hf => absurd (hf1.2 hf) h⟩, hf2, hf3, hf4, hf5, hf6⟩ hev.2
    · simp only [evalCert, Bool.and_eq_true] at hev
      by_cases h : a2 = b.e2
      · exact ihEq { b with f2 := true } ⟨hf1, ⟨hf2.1, fun _ => h⟩, hf3, hf4, hf5, hf6⟩ hev.1
      · exact ihGe { b with e2 := b.e2 + 1 } ⟨hf1, ⟨by dsimp; omega, fun hf => absurd (hf2.2 hf) h⟩, hf3, hf4, hf5, hf6⟩ hev.2
    · simp only [evalCert, Bool.and_eq_true] at hev
      by_cases h : a3 = b.e3
      · exact ihEq { b with f3 := true } ⟨hf1, hf2, ⟨hf3.1, fun _ => h⟩, hf4, hf5, hf6⟩ hev.1
      · exact ihGe { b with e3 := b.e3 + 1 } ⟨hf1, hf2, ⟨by dsimp; omega, fun hf => absurd (hf3.2 hf) h⟩, hf4, hf5, hf6⟩ hev.2
    · simp only [evalCert, Bool.and_eq_true] at hev
      by_cases h : a4 = b.e4
      · exact ihEq { b with f4 := true } ⟨hf1, hf2, hf3, ⟨hf4.1, fun _ => h⟩, hf5, hf6⟩ hev.1
      · exact ihGe { b with e4 := b.e4 + 1 } ⟨hf1, hf2, hf3, ⟨by dsimp; omega, fun hf => absurd (hf4.2 hf) h⟩, hf5, hf6⟩ hev.2
    · simp only [evalCert, Bool.and_eq_true] at hev
      by_cases h : a5 = b.e5
      · exact ihEq { b with f5 := true } ⟨hf1, hf2, hf3, hf4, ⟨hf5.1, fun _ => h⟩, hf6⟩ hev.1
      · exact ihGe { b with e5 := b.e5 + 1 } ⟨hf1, hf2, hf3, hf4, ⟨by dsimp; omega, fun hf => absurd (hf5.2 hf) h⟩, hf6⟩ hev.2
    · simp only [evalCert, Bool.and_eq_true] at hev
      by_cases h : a6 = b.e6
      · exact ihEq { b with f6 := true } ⟨hf1, hf2, hf3, hf4, hf5, ⟨hf6.1, fun _ => h⟩⟩ hev.1
      · exact ihGe { b with e6 := b.e6 + 1 } ⟨hf1, hf2, hf3, hf4, hf5, ⟨by dsimp; omega, fun hf => absurd (hf6.2 hf) h⟩⟩ hev.2

/- ### Section 3b: The 21 certified branch-and-bound trees -/

def cert_19_23_29 : Cert := (.split 0 (.split 1 .notAbund (.split 2 .notAbund (.split 3 .notAbund (.split 4 (.split 5 .notAbund (.split 1 .notAbund .excessOk)) .excessOk)))) .excessOk)
lemma ok_19_23_29 : evalCert 19 23 29 (initBox 1) cert_19_23_29 = true := by decide
def cert_19_23_31 : Cert := (.split 0 (.split 1 .notAbund (.split 1 .notAbund (.split 2 .notAbund (.split 3 .notAbund (.split 4 .notAbund (.split 5 .notAbund (.split 2 .notAbund (.split 3 .notAbund (.split 4 .notAbund (.split 1 (.split 5 .notAbund (.split 2 .notAbund .limit)) (.split 5 (.split 2 .notAbund .limit) .limit))))))))))) .excessOk)
lemma ok_19_23_31 : evalCert 19 23 31 (initBox 1) cert_19_23_31 = true := by decide
def cert_19_23_37 : Cert := (.split 0 (.split 1 (.split 2 (.split 3 (.split 4 .notAbund (.split 5 .notAbund .excessOk)) .excessOk) .excessOk) .excessOk) .excessOk)
lemma ok_19_23_37 : evalCert 19 23 37 (initBox 2) cert_19_23_37 = true := by decide
def cert_19_23_41 : Cert := (.split 1 (.split 0 (.split 2 (.split 3 .notAbund (.split 4 .notAbund (.split 5 .notAbund .excessOk))) (.split 3 (.split 4 .notAbund .excessOk) .excessOk)) (.split 2 (.split 3 (.split 4 .notAbund (.split 5 .notAbund (.split 0 .notAbund .excessOk))) .excessOk) .excessOk)) .excessOk)
lemma ok_19_23_41 : evalCert 19 23 41 (initBox 2) cert_19_23_41 = true := by decide
def cert_19_23_43 : Cert := (.split 0 (.split 1 (.split 2 .notAbund (.split 3 .notAbund (.split 4 (.split 5 (.split 2 .notAbund (.split 3 .notAbund .excessOk)) .excessOk) .excessOk))) (.split 2 (.split 3 (.split 4 (.split 5 .notAbund (.split 1 .notAbund .excessOk)) .excessOk) .excessOk) .excessOk)) (.split 1 (.split 2 (.split 3 .notAbund (.split 4 (.split 5 .notAbund (.split 0 .notAbund (.split 3 .notAbund .excessOk))) .excessOk)) (.split 3 (.split 4 (.split 5 (.split 0 .notAbund (.split 2 (.split 0 .notAbund .excessOk) .excessOk)) .excessOk) .excessOk) .excessOk)) .excessOk))
lemma ok_19_23_43 : evalCert 19 23 43 (initBox 2) cert_19_23_43 = true := by decide
def cert_19_23_47 : Cert := (.split 1 (.split 2 .notAbund (.split 0 (.split 3 .notAbund (.split 4 .notAbund (.split 5 (.split 2 .notAbund (.split 3 .notAbund (.split 4 .notAbund .excessOk))) .excessOk))) (.split 3 (.split 4 .notAbund (.split 5 (.split 0 .notAbund (.split 2 (.split 4 .notAbund (.split 0 .notAbund .excessOk)) .excessOk)) (.split 0 (.split 2 (.split 4 .notAbund .excessOk) .excessOk) .excessOk))) .excessOk))) (.split 2 (.split 3 (.split 0 (.split 4 .notAbund (.split 1 .notAbund (.split 5 .notAbund .excessOk))) (.split 4 (.split 1 (.split 5 (.split 0 .notAbund .excessOk) .excessOk) .excessOk) .excessOk)) .excessOk) .excessOk))
lemma ok_19_23_47 : evalCert 19 23 47 (initBox 2) cert_19_23_47 = true := by decide
def cert_19_23_53 : Cert := (.split 0 (.split 1 .notAbund (.split 2 (.split 3 .notAbund (.split 4 .notAbund (.split 1 (.split 5 .notAbund (.split 3 .notAbund (.split 4 .notAbund .excessOk))) (.split 5 (.split 3 (.split 4 .notAbund (.split 1 .notAbund .excessOk)) .excessOk) .excessOk)))) (.split 3 (.split 4 .notAbund .excessOk) .excessOk))) (.split 1 (.split 2 .notAbund (.split 3 .notAbund (.split 4 .notAbund (.split 0 (.split 5 (.split 2 (.split 3 .notAbund (.split 4 .notAbund (.split 3 (.split 4 .notAbund .excessOk) .excessOk))) (.split 3 (.split 4 .notAbund .excessOk) .excessOk)) .excessOk) .excessOk)))) (.split 2 (.split 3 (.split 4 .notAbund (.split 1 (.split 0 .notAbund (.split 5 .notAbund .excessOk)) (.split 0 (.split 5 .notAbund .excessOk) .excessOk))) .excessOk) .excessOk)))
lemma ok_19_23_53 : evalCert 19 23 53 (initBox 2) cert_19_23_53 = true := by decide
def cert_19_23_59 : Cert := (.split 1 .notAbund (.split 0 (.split 2 .notAbund (.split 3 .notAbund (.split 4 (.split 1 .notAbund (.split 5 .notAbund (.split 2 .notAbund (.split 3 (.split 1 .notAbund (.split 2 .notAbund .excessOk)) .excessOk)))) .excessOk))) (.split 2 (.split 3 .notAbund (.split 4 .notAbund .excessOk)) (.split 3 (.split 4 (.split 1 .notAbund (.split 0 .notAbund (.split 5 (.split 2 .notAbund (.split 0 .notAbund (.split 1 .notAbund (.split 2 (.split 0 .notAbund (.split 1 .notAbund (.split 0 .notAbund .excessOk))) .excessOk)))) (.split 2 (.split 0 (.split 1 (.split 5 .notAbund .excessOk) .excessOk) .excessOk) .excessOk)))) .excessOk) .excessOk))))
lemma ok_19_23_59 : evalCert 19 23 59 (initBox 2) cert_19_23_59 = true := by decide
def cert_19_23_61 : Cert := (.split 1 .notAbund (.split 0 (.split 2 .notAbund (.split 3 .notAbund (.split 4 .notAbund .excessOk))) (.split 2 (.split 3 .notAbund (.split 4 .notAbund (.split 1 (.split 0 (.split 5 .notAbund (.split 3 .notAbund (.split 4 .notAbund .excessOk))) (.split 5 (.split 3 (.split 4 .notAbund .excessOk) .excessOk) .excessOk)) (.split 0 (.split 5 (.split 3 (.split 4 (.split 1 .notAbund .excessOk) .excessOk) .excessOk) .excessOk) .excessOk)))) (.split 3 (.split 4 .notAbund .excessOk) .excessOk))))
lemma ok_19_23_61 : evalCert 19 23 61 (initBox 2) cert_19_23_61 = true := by decide
def cert_19_23_67 : Cert := (.split 0 .notAbund (.split 1 .notAbund (.split 2 .notAbund (.split 3 (.split 4 .notAbund (.split 1 .notAbund (.split 0 .notAbund (.split 5 .notAbund (.split 2 .notAbund (.split 4 (.split 0 .notAbund (.split 1 (.split 2 (.split 0 .notAbund .excessOk) .excessOk) .excessOk)) .excessOk)))))) (.split 4 (.split 1 (.split 0 (.split 5 .notAbund (.split 2 .notAbund (.split 3 .notAbund .excessOk))) (.split 5 (.split 2 (.split 3 .notAbund .excessOk) .excessOk) .excessOk)) (.split 0 (.split 5 (.split 2 (.split 3 (.split 1 .notAbund .excessOk) .excessOk) .excessOk) .excessOk) .excessOk)) .excessOk)))))
lemma ok_19_23_67 : evalCert 19 23 67 (initBox 2) cert_19_23_67 = true := by decide
def cert_19_23_71 : Cert := (.split 0 .notAbund (.split 1 .notAbund (.split 2 .notAbund (.split 3 .notAbund (.split 4 (.split 1 .notAbund (.split 0 .notAbund (.split 2 .notAbund (.split 5 .notAbund (.split 3 (.split 0 .notAbund (.split 1 .notAbund (.split 2 (.split 0 .notAbund .limit) .limit))) .excessOk))))) .excessOk)))))
lemma ok_19_23_71 : evalCert 19 23 71 (initBox 2) cert_19_23_71 = true := by decide
def cert_19_23_73 : Cert := (.split 0 .notAbund (.split 1 .notAbund (.split 2 .notAbund (.split 3 .notAbund (.split 4 .notAbund .excessOk)))))
lemma ok_19_23_73 : evalCert 19 23 73 (initBox 2) cert_19_23_73 = true := by decide
def cert_19_23_79 : Cert := (.split 0 .notAbund (.split 1 .notAbund (.split 2 .notAbund (.split 3 .notAbund (.split 4 .notAbund (.split 1 (.split 0 .notAbund (.split 2 .notAbund (.split 5 .notAbund (.split 3 (.split 4 .notAbund (.split 0 .notAbund .limit)) (.split 4 (.split 0 (.split 2 (.split 3 .notAbund .limit) .limit) .excessOk) .limit))))) (.split 0 (.split 2 .notAbund (.split 5 (.split 3 .notAbund (.split 4 .notAbund (.split 1 .notAbund .excessOk))) (.split 3 (.split 4 .notAbund (.split 1 (.split 2 (.split 4 .notAbund .limit) .limit) .limit)) .excessOk))) (.split 2 (.split 5 (.split 3 (.split 4 (.split 0 .notAbund (.split 1 .notAbund .excessOk)) .excessOk) .excessOk) .excessOk) .excessOk))))))))
lemma ok_19_23_79 : evalCert 19 23 79 (initBox 2) cert_19_23_79 = true := by decide
def cert_19_29_31 : Cert := (.split 0 (.split 1 (.split 2 .notAbund (.split 3 .notAbund (.split 4 (.split 5 (.split 2 (.split 3 .notAbund .excessOk) .excessOk) .excessOk) .excessOk))) (.split 2 (.split 3 (.split 4 (.split 5 .notAbund .excessOk) .excessOk) .excessOk) .excessOk)) (.split 1 (.split 2 (.split 3 .notAbund (.split 4 (.split 5 .notAbund .excessOk) .excessOk)) (.split 0 (.split 3 (.split 4 (.split 5 .notAbund .excessOk) .excessOk) .excessOk) .excessOk)) .excessOk))
lemma ok_19_29_31 : evalCert 19 29 31 (initBox 2) cert_19_29_31 = true := by decide
def cert_19_29_37 : Cert := (.split 1 .notAbund (.split 0 (.split 2 .notAbund (.split 3 (.split 4 .notAbund (.split 5 .notAbund (.split 1 .notAbund (.split 2 (.split 4 .notAbund (.split 1 .notAbund (.split 5 .notAbund .excessOk))) .excessOk)))) .excessOk)) (.split 2 (.split 3 .notAbund (.split 4 (.split 5 (.split 1 (.split 0 .notAbund (.split 3 .notAbund .excessOk)) (.split 0 (.split 3 .notAbund .excessOk) .excessOk)) .excessOk) .excessOk)) .excessOk)))
lemma ok_19_29_37 : evalCert 19 29 37 (initBox 2) cert_19_29_37 = true := by decide
def cert_19_29_41 : Cert := (.split 1 .notAbund (.split 2 .notAbund (.split 0 (.split 1 .notAbund (.split 3 .notAbund (.split 4 .notAbund (.split 5 .notAbund (.split 2 (.split 3 .notAbund (.split 4 (.split 1 (.split 5 .notAbund (.split 3 .notAbund .excessOk)) .excessOk) .excessOk)) .excessOk))))) (.split 3 (.split 4 .notAbund (.split 5 .notAbund (.split 1 .notAbund (.split 0 (.split 2 .notAbund (.split 4 .notAbund (.split 1 .notAbund (.split 5 .notAbund .limit)))) .excessOk)))) .excessOk))))
lemma ok_19_29_41 : evalCert 19 29 41 (initBox 2) cert_19_29_41 = true := by decide
def cert_19_29_43 : Cert := (.split 0 .notAbund (.split 1 .notAbund (.split 2 .notAbund (.split 3 .notAbund (.split 4 (.split 5 (.split 1 .notAbund (.split 0 .notAbund (.split 2 (.split 3 .notAbund .excessOk) .excessOk))) (.split 1 (.split 0 .notAbund (.split 2 (.split 3 (.split 0 .notAbund .excessOk) .excessOk) .excessOk)) .excessOk)) .excessOk)))))
lemma ok_19_29_43 : evalCert 19 29 43 (initBox 2) cert_19_29_43 = true := by decide
def cert_19_29_47 : Cert := (.split 0 .notAbund (.split 0 .notAbund (.split 4 .notAbund (.split 4 .notAbund (.split 1 .notAbund (.split 2 .notAbund (.split 3 .notAbund (.split 1 .notAbund (.split 5 .notAbund (.split 2 .notAbund .limit))))))))))
lemma ok_19_29_47 : evalCert 19 29 47 (initBox 2) cert_19_29_47 = true := by decide
def cert_19_31_37 : Cert := (.split 1 .notAbund (.split 0 (.split 2 .notAbund (.split 3 .notAbund (.split 4 .notAbund (.split 5 .notAbund (.split 1 (.split 2 (.split 3 .notAbund (.split 4 .notAbund .excessOk)) .excessOk) .excessOk))))) (.split 2 (.split 0 .notAbund (.split 3 .notAbund (.split 4 .notAbund (.split 5 .notAbund (.split 1 .notAbund (.split 3 .notAbund (.split 0 (.split 1 (.split 4 (.split 5 .notAbund .excessOk) .excessOk) .excessOk) .excessOk))))))) (.split 3 (.split 4 .notAbund (.split 5 (.split 1 .notAbund (.split 0 .notAbund (.split 2 .notAbund (.split 0 (.split 1 (.split 4 .notAbund (.split 2 .notAbund .excessOk)) (.split 4 (.split 2 .notAbund .excessOk) .excessOk)) .excessOk)))) (.split 1 (.split 0 .notAbund .excessOk) .excessOk))) .excessOk))))
lemma ok_19_31_37 : evalCert 19 31 37 (initBox 2) cert_19_31_37 = true := by decide
def cert_19_31_41 : Cert := (.split 0 .notAbund (.split 1 .notAbund (.split 2 .notAbund (.split 3 .notAbund (.split 4 .notAbund (.split 5 (.split 1 .notAbund (.split 0 .notAbund (.split 2 (.split 3 .notAbund (.split 0 (.split 1 (.split 4 .notAbund .excessOk) .excessOk) .excessOk)) .excessOk))) (.split 1 (.split 0 (.split 2 .notAbund (.split 3 .notAbund (.split 4 .notAbund (.split 5 (.split 2 (.split 3 .notAbund .limit) .limit) .limit)))) (.split 2 (.split 3 (.split 0 (.split 4 (.split 5 .notAbund .excessOk) .excessOk) .excessOk) .excessOk) .excessOk)) .excessOk)))))))
lemma ok_19_31_41 : evalCert 19 31 41 (initBox 2) cert_19_31_41 = true := by decide
def cert_23_29_31 : Cert := (.split 0 .notAbund (.split 1 .notAbund (.split 2 .notAbund (.split 3 .notAbund (.split 4 (.split 5 .notAbund (.split 1 (.split 0 .notAbund (.split 2 .notAbund (.split 3 .notAbund (.split 0 .notAbund (.split 5 (.split 2 .notAbund (.split 0 .notAbund .limit)) .excessOk))))) (.split 0 (.split 2 .notAbund (.split 3 .notAbund (.split 1 (.split 5 (.split 2 .notAbund .excessOk) .excessOk) .excessOk))) .excessOk))) (.split 5 (.split 1 (.split 0 .notAbund (.split 2 .notAbund (.split 3 (.split 0 (.split 4 (.split 2 .notAbund .excessOk) .excessOk) .excessOk) .excessOk))) (.split 0 (.split 2 (.split 3 .notAbund (.split 4 .notAbund (.split 1 .notAbund .excessOk))) .excessOk) .excessOk)) .excessOk))))))
lemma ok_23_29_31 : evalCert 23 29 31 (initBox 2) cert_23_29_31 = true := by decide

/- ### Section 4: Putting everything together -/

lemma ratio_mono_prime {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) : q * (p - 1) ≤ p * (q - 1) := by
  zify [show 1 ≤ p by omega, show 1 ≤ q by omega]
  nlinarith

lemma sigma_div3_bound {n r s t a1 a2 a3 a4 a5 a6 : ℕ}
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (h19r : 19 ≤ r) (h23s : 23 ≤ s) (h29t : 29 ≤ t)
    (hrs : r < s) (hst : s < t)
    (hn_eq : n = 3 * 7 ^ a1 * 13 ^ a2 * 17 ^ a3 * r ^ a4 * s ^ a5 * t ^ a6) :
    let u := 7 ^ a1 * 13 ^ a2 * 17 ^ a3 * r ^ a4 * s ^ a5 * t ^ a6
    10 * sigma 1 u < 6 * n := by
  intro u
  have hp7 : Nat.Prime 7 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp17 : Nat.Prime 17 := by decide
  have hsig_u : sigma 1 u = powSum 7 a1 * powSum 13 a2 * powSum 17 a3 *
      powSum r a4 * powSum s a5 * powSum t a6 :=
    sigma_prod6 hp7 hp13 hp17 hr hs ht (by norm_num) (by norm_num) (by norm_num) (by omega) hrs hst
  have c1 : powSum 7 a1 * 6 ≤ 7 ^ a1 * 7 := (powSum_mul_pred_lt (by norm_num : 1 < 7) a1).le
  have c2 : powSum 13 a2 * 12 ≤ 13 ^ a2 * 13 := (powSum_mul_pred_lt (by norm_num : 1 < 13) a2).le
  have c3 : powSum 17 a3 * 16 ≤ 17 ^ a3 * 17 := (powSum_mul_pred_lt (by norm_num : 1 < 17) a3).le
  have c4 : powSum r a4 * 18 ≤ r ^ a4 * 19 := by
    have h1 := (powSum_mul_pred_lt hr.one_lt a4).le
    have h2 := ratio_mono_prime (by norm_num : 1 < 19) h19r
    have hmul : powSum r a4 * 18 * (r - 1) ≤ r ^ a4 * 19 * (r - 1) := by
      calc powSum r a4 * 18 * (r - 1) = (powSum r a4 * (r - 1)) * 18 := by ring
        _ ≤ (r ^ a4 * r) * 18 := Nat.mul_le_mul_right 18 h1
        _ = r ^ a4 * (r * 18) := by ring
        _ ≤ r ^ a4 * (19 * (r - 1)) := Nat.mul_le_mul_left _ h2
        _ = r ^ a4 * 19 * (r - 1) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  have c5 : powSum s a5 * 22 ≤ s ^ a5 * 23 := by
    have h1 := (powSum_mul_pred_lt hs.one_lt a5).le
    have h2 := ratio_mono_prime (by norm_num : 1 < 23) h23s
    have hmul : powSum s a5 * 22 * (s - 1) ≤ s ^ a5 * 23 * (s - 1) := by
      calc powSum s a5 * 22 * (s - 1) = (powSum s a5 * (s - 1)) * 22 := by ring
        _ ≤ (s ^ a5 * s) * 22 := Nat.mul_le_mul_right 22 h1
        _ = s ^ a5 * (s * 22) := by ring
        _ ≤ s ^ a5 * (23 * (s - 1)) := Nat.mul_le_mul_left _ h2
        _ = s ^ a5 * 23 * (s - 1) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  have c6 : powSum t a6 * 28 ≤ t ^ a6 * 29 := by
    have h1 := (powSum_mul_pred_lt ht.one_lt a6).le
    have h2 := ratio_mono_prime (by norm_num : 1 < 29) h29t
    have hmul : powSum t a6 * 28 * (t - 1) ≤ t ^ a6 * 29 * (t - 1) := by
      calc powSum t a6 * 28 * (t - 1) = (powSum t a6 * (t - 1)) * 28 := by ring
        _ ≤ (t ^ a6 * t) * 28 := Nat.mul_le_mul_right 28 h1
        _ = t ^ a6 * (t * 28) := by ring
        _ ≤ t ^ a6 * (29 * (t - 1)) := Nat.mul_le_mul_left _ h2
        _ = t ^ a6 * 29 * (t - 1) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  have hmul := mul_le_mul_six c1 c2 c3 c4 c5 c6
  have hbound : sigma 1 u * (6 * 12 * 16 * 18 * 22 * 28) ≤ u * (7 * 13 * 17 * 19 * 23 * 29) := by
    rw [hsig_u]
    dsimp only [u]
    linarith [hmul]
  have hu_pos : 0 < u := by dsimp [u]; have := hr.pos; have := hs.pos; have := ht.pos; positivity
  have hn3u : n = 3 * u := by rw [hn_eq]; dsimp [u]; ring
  rw [hn3u]
  omega

lemma factorization_of_sort7 {n r s t : ℕ} (hn0 : n ≠ 0)
    (hsort : n.primeFactors.sort = [3, 7, 13, 17, r, s, t]) (hv3 : n.factorization 3 = 1) :
    r.Prime ∧ s.Prime ∧ t.Prime ∧ 17 < r ∧ r < s ∧ s < t ∧
    1 ≤ n.factorization 7 ∧ 1 ≤ n.factorization 13 ∧ 1 ≤ n.factorization 17 ∧
    1 ≤ n.factorization r ∧ 1 ≤ n.factorization s ∧ 1 ≤ n.factorization t ∧
    n = 3 * 7 ^ n.factorization 7 * 13 ^ n.factorization 13 * 17 ^ n.factorization 17 *
        r ^ n.factorization r * s ^ n.factorization s * t ^ n.factorization t := by
  have hpw := n.primeFactors.sortedLT_sort.pairwise
  rw [hsort] at hpw
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hpw
  obtain ⟨_, _, _, h17r, hrs, hst⟩ := hpw
  have hmem : ∀ p, p ∈ n.primeFactors ↔ p ∈ ([3, 7, 13, 17, r, s, t] : List ℕ) := by
    intro p
    rw [← Finset.mem_sort (r := (· ≤ ·)), hsort]
  have hp_of : ∀ p ∈ ([3, 7, 13, 17, r, s, t] : List ℕ), p.Prime ∧ 1 ≤ n.factorization p := by
    intro p hp
    have hpf := (hmem p).mpr hp
    have hpr := Nat.prime_of_mem_primeFactors hpf
    exact ⟨hpr, hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hpf)⟩
  obtain ⟨hr, hfr⟩ := hp_of r (by simp)
  obtain ⟨hs, hfs⟩ := hp_of s (by simp)
  obtain ⟨ht, hft⟩ := hp_of t (by simp)
  obtain ⟨_, hf7⟩ := hp_of 7 (by simp)
  obtain ⟨_, hf13⟩ := hp_of 13 (by simp)
  obtain ⟨_, hf17⟩ := hp_of 17 (by simp)
  have hpf_eq : n.primeFactors = ({3, 7, 13, 17, r, s, t} : Finset ℕ) := by
    ext p
    simp [hmem]
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have := Nat.prod_factorization_pow_eq_self hn0
    rwa [Finsupp.prod, Nat.support_factorization] at this
  rw [hpf_eq] at hprod
  have hne3 : (3 : ℕ) ∉ ({7, 13, 17, r, s, t} : Finset ℕ) := by simp; omega
  have hne7 : (7 : ℕ) ∉ ({13, 17, r, s, t} : Finset ℕ) := by simp; omega
  have hne13 : (13 : ℕ) ∉ ({17, r, s, t} : Finset ℕ) := by simp; omega
  have hne17 : (17 : ℕ) ∉ ({r, s, t} : Finset ℕ) := by simp; omega
  have hner : r ∉ ({s, t} : Finset ℕ) := by simp; omega
  have hnes : s ∉ ({t} : Finset ℕ) := by simp; omega
  rw [Finset.prod_insert hne3, Finset.prod_insert hne7, Finset.prod_insert hne13,
    Finset.prod_insert hne17, Finset.prod_insert hner, Finset.prod_insert hnes,
    Finset.prod_singleton, hv3, pow_one] at hprod
  exact ⟨hr, hs, ht, h17r.1, hrs.1, hst.1, hf7, hf13, hf17, hfr, hfs, hft,
    hprod.symm.trans (by ring)⟩

lemma finish_tuple {n r s t e7min targetD : ℕ}
    {bD rD b7 r7 b13 r13 b17 r17 br rr bs rs : List ℕ} {c : Cert}
    (hsize : n < LIMIT) (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hsort : n.primeFactors.sort = [3, 7, 13, 17, r, s, t]) (hv3 : n.factorization 3 = 1)
    (he7 : e7min ≤ n.factorization 7)
    (h19r : 19 ≤ r) (h23s : 23 ≤ s) (h29t : 29 ≤ t)
    (hD : checkCovSpec C_COV (3*7*13*17*r*s) 0 targetD bD rD = true)
    (h7 : checkCovSpec C_COV (3*7*13*17*r*s) 7 (9*C_COV-1) b7 r7 = true)
    (h13 : checkCovSpec C_COV (3*7*13*17*r*s) 13 (15*C_COV-1) b13 r13 = true)
    (h17 : checkCovSpec C_COV (3*7*13*17*r*s) 17 (19*C_COV-1) b17 r17 = true)
    (hAr : checkCovSpec C_COV (3*7*13*17*r*s) r ((r+2)*C_COV-1) br rr = true)
    (hAs : checkCovSpec C_COV (3*7*13*17*r*s) s ((s+2)*C_COV-1) bs rs = true)
    (h87 : 7 * (3*7*13*17*r*s) ≤ 8 * targetD) (htD : (t + 2) * C_COV ≤ targetD + 1)
    (hok : evalCert r s t (initBox e7min) c = true) :
    n.Pseudoperfect := by
  have hn0 : n ≠ 0 := by
    intro h0; subst h0
    have := Nat.abundant_iff_sum_divisors.mp ha
    simp at this
  obtain ⟨hr, hs, ht, h17r, hrs, hst, hf7, hf13, hf17, hfr, hfs, hft, hn_eq⟩ :=
    factorization_of_sort7 hn0 hsort hv3
  have hfit : (initBox e7min).Fits (n.factorization 7) (n.factorization 13) (n.factorization 17)
      (n.factorization r) (n.factorization s) (n.factorization t) :=
    ⟨⟨he7, by simp [initBox]⟩, ⟨hf13, by simp [initBox]⟩, ⟨hf17, by simp [initBox]⟩,
     ⟨hfr, by simp [initBox]⟩, ⟨hfs, by simp [initBox]⟩, ⟨hft, by simp [initBox]⟩⟩
  have hex_lo : C_COV ≤ sigma 1 n - 2 * n :=
    evalCert_sound hr hs ht h17r hrs hst hn_eq hsize ha hprim c (initBox e7min) hfit hok
  obtain ⟨E, hE_sub, SE, h78, hcovE⟩ :=
    pair_cov_step hr hs ht h17r hrs hst hf7 hf13 hf17 hfr hfs hft rfl
      hD h7 h13 h17 hAr hAs h87 htD
  rw [← hn_eq] at hE_sub h78
  set u := 7 ^ n.factorization 7 * 13 ^ n.factorization 13 * 17 ^ n.factorization 17 *
      r ^ n.factorization r * s ^ n.factorization s * t ^ n.factorization t
  have hu_pos : 0 < u := by dsimp [u]; have := hr.pos; have := hs.pos; have := ht.pos; positivity
  have hn3u : n = 3 * u := by rw [hn_eq]; dsimp [u]; ring
  have hcop3u : Nat.Coprime 3 u := by
    have hp7 : Nat.Prime 7 := by decide
    have hp13 : Nat.Prime 13 := by decide
    have hp17 : Nat.Prime 17 := by decide
    have c1 := coprime_pow_of_lt (a := 1) (b := n.factorization 7) Nat.prime_three hp7 (by norm_num)
    have c2 := coprime_pow_of_lt (a := 1) (b := n.factorization 13) Nat.prime_three hp13 (by norm_num)
    have c3 := coprime_pow_of_lt (a := 1) (b := n.factorization 17) Nat.prime_three hp17 (by norm_num)
    have c4 := coprime_pow_of_lt (a := 1) (b := n.factorization r) Nat.prime_three hr (by omega)
    have c5 := coprime_pow_of_lt (a := 1) (b := n.factorization s) Nat.prime_three hs (by omega)
    have c6 := coprime_pow_of_lt (a := 1) (b := n.factorization t) Nat.prime_three ht (by omega)
    simpa [u, pow_one] using ((((c1.mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6
  have hex_hi : sigma 1 n - 2 * n < sigma 1 u := excess_lt_sigma_div3 hu_pos hn3u hcop3u hprim
  have hsu_bound : 10 * sigma 1 u < 6 * n := sigma_div3_bound hr hs ht h19r h23s h29t hrs hst hn_eq
  have hn_big : 1000 ≤ n := by
    have hd : 3 * 7 * 13 * 17 ∣ n := by
      rw [hn_eq]
      have h := prod7_dvd (p0 := 3) (p1 := 7) (p2 := 13) (p3 := 17) (p4 := r) (p5 := s) (p6 := t)
        (a0 := 1) (a1 := 1) (a2 := 1) (a3 := 1) (a4 := 0) (a5 := 0) (a6 := 0)
        (b0 := 1) (b1 := n.factorization 7) (b2 := n.factorization 13) (b3 := n.factorization 17)
        (b4 := n.factorization r) (b5 := n.factorization s) (b6 := n.factorization t)
        le_rfl hf7 hf13 hf17 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      simpa [pow_one, pow_zero] using h
    have := Nat.le_of_dvd (by rw [hn3u]; omega) hd
    omega
  have hex_le_SE : sigma 1 n - 2 * n ≤ SE - C_COV := by
    dsimp [C_COV]
    omega
  obtain ⟨sub, hsubE, hsub_sum⟩ := hcovE (sigma 1 n - 2 * n) hex_lo hex_le_SE
  exact pseudoperfect_of_excess_subset ha (hsubE.trans hE_sub) hsub_sum

lemma prime_in_range_list {t lo hi : ℕ} {L : List ℕ} (ht : t.Prime) (hlo : lo < t) (hhi : t ≤ hi)
    (hchk : ∀ x ∈ Finset.Ioc lo hi, x ∉ L → ∃ d ∈ ([2, 3, 5, 7] : List ℕ), d ∣ x ∧ d < x) : t ∈ L := by
  by_contra hnot
  obtain ⟨d, hdmem, hddvd, hdlt⟩ := hchk t (Finset.mem_Ioc.mpr ⟨hlo, hhi⟩) hnot
  have hd1 : 1 < d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdmem
    rcases hdmem with rfl | rfl | rfl | rfl <;> omega
  rcases ht.eq_one_or_self_of_dvd d hddvd with rfl | rfl <;> omega

end OMA.OddWeird7H2

open OMA.OddWeird7H2 in
theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H2_R1.H2 := by
  intro n r s t hsize _ ha hprim hsort hv3 hcases hv7
  have hn0 : n ≠ 0 := by
    intro h0; subst h0
    have := Nat.abundant_iff_sum_divisors.mp ha
    simp at this
  obtain ⟨_, _, ht, _, _, hst, hf7, _, _, _, _, _, _⟩ := factorization_of_sort7 hn0 hsort hv3
  rcases hcases with ⟨rfl, rfl, ht79⟩ | ⟨rfl, rfl, ht47⟩ | ⟨rfl, rfl, ht41⟩ | ⟨rfl, rfl, rfl⟩
  · have ht_mem : t ∈ ([29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79] : List ℕ) :=
      prime_in_range_list ht hst ht79 (by decide)
    have hcov := ok_cov_19_23
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_mem
    rcases ht_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact finish_tuple hsize ha hprim hsort hv3 hf7 (by decide) (by decide) (by decide)
        hcov.1 hcov.2.1 hcov.2.2.1 hcov.2.2.2.1 hcov.2.2.2.2.1 hcov.2.2.2.2.2 (by decide) (by decide) ok_19_23_29
    · exact finish_tuple hsize ha hprim hsort hv3 hf7 (by decide) (by decide) (by decide)
        hcov.1 hcov.2.1 hcov.2.2.1 hcov.2.2.2.1 hcov.2.2.2.2.1 hcov.2.2.2.2.2 (by decide) (by decide) ok_19_23_31
    · have hf7_2 : 2 ≤ n.factorization 7 := by by_contra hlt; have := hv7 (by omega); omega
      exact finish_tuple hsize ha hprim hsort hv3 hf7_2 (by decide) (by decide) (by decide)
        hcov.1 hcov.2.1 hcov.2.2.1 hcov.2.2.2.1 hcov.2.2.2.2.1 hcov.2.2.2.2.2 (by decide) (by decide) ok_19_23_37
    · have hf7_2 : 2 ≤ n.factorization 7 := by by_contra hlt; have := hv7 (by omega); omega
      exact finish_tuple hsize ha hprim hsort hv3 hf7_2 (by decide) (by decide) (by decide)
        hcov.1 hcov.2.1 hcov.2.2.1 hcov.2.2.2.1 hcov.2.2.2.2.1 hcov.2.2.2.2.2 (by decide) (by decide) ok_19_23_41
    · have hf7_2 : 2 ≤ n.factorization 7 := by by_contra hlt; have := hv7 (by omega); omega
      exact finish_tuple hsize ha hprim hsort hv3 hf7_2 (by decide) (by decide) (by decide)
        hcov.1 hcov.2.1 hcov.2.2.1 hcov.2.2.2.1 hcov.2.2.2.2.1 hcov.2.2.2.2.2 (by decide) (by decide) ok_19_23_43
    · have hf7_2 : 2 ≤ n.factorization 7 := by by_contra hlt; have := hv7 (by omega); omega
      exact finish_tuple hsize ha hprim hsort hv3 hf7_2 (by decide) (by decide) (by decide)
        hcov.1 hcov.2.1 hcov.2.2.1 hcov.2.2.2.1 hcov.2.2.2.2.1 hcov.2.2.2.2.2 (by decide) (by decide) ok_19_23_47
    · have hf7_2 : 2 ≤ n.factorization 7 := by by_contra hlt; have := hv7 (by omega); omega
      exact finish_tuple hsize ha hprim hsort hv3 hf7_2 (by decide) (by decide) (by decide)
        hcov.1 hcov.2.1 hcov.2.2.1 hcov.2.2.2.1 hcov.2.2.2.2.1 hcov.2.2.2.2.2 (by decide) (by decide) ok_19_23_53
    · have hf7_2 : 2 ≤ n.factorization 7 := by by_contra hlt; have := hv7 (by omega); omega
      exact finish_tuple hsize ha hprim hsort hv3 hf7_2 (by decide) (by decide) (by decide)
        hcov.1 hcov.2.1 hcov.2.2.1 hcov.2.2.2.1 hcov.2.2.2.2.1 hcov.2.2.2.2.2 (by decide) (by decide) ok_19_23_59
    · have hf7_2 : 2 ≤ n.factorization 7 := by by_contra hlt; have := hv7 (by omega); omega
      exact finish_tuple hsize ha hprim hsort hv3 hf7_2 (by decide) (by decide) (by decide)
        hcov.1 hcov.2.1 hcov.2.2.1 hcov.2.2.2.1 hcov.2.2.2.2.1 hcov.2.2.2.2.2 (by decide) (by decide) ok_19_23_61
    · have hf7_2 : 2 ≤ n.factorization 7 := by by_contra hlt; have := hv7 (by omega); omega
      exact finish_tuple hsize ha hprim hsort hv3 hf7_2 (by decide) (by decide) (by decide)
        hcov.1 hcov.2.1 hcov.2.2.1 hcov.2.2.2.1 hcov.2.2.2.2.1 hcov.2.2.2.2.2 (by decide) (by decide) ok_19_23_67
    · have hf7_2 : 2 ≤ n.factorization 7 := by by_contra hlt; have := hv7 (by omega); omega
      exact finish_tuple hsize ha hprim hsort hv3 hf7_2 (by decide) (by decide) (by decide)
        hcov.1 hcov.2.1 hcov.2.2.1 hcov.2.2.2.1 hcov.2.2.2.2.1 hcov.2.2.2.2.2 (by decide) (by decide) ok_19_23_71
    · have hf7_2 : 2 ≤ n.factorization 7 := by by_contra hlt; have := hv7 (by omega); omega
      exact finish_tuple hsize ha hprim hsort hv3 hf7_2 (by decide) (by decide) (by decide)
        hcov.1 hcov.2.1 hcov.2.2.1 hcov.2.2.2.1 hcov.2.2.2.2.1 hcov.2.2.2.2.2 (by decide) (by decide) ok_19_23_73
    · have hf7_2 : 2 ≤ n.factorization 7 := by by_contra hlt; have := hv7 (by omega); omega
      exact finish_tuple hsize ha hprim hsort hv3 hf7_2 (by decide) (by decide) (by decide)
        hcov.1 hcov.2.1 hcov.2.2.1 hcov.2.2.2.1 hcov.2.2.2.2.1 hcov.2.2.2.2.2 (by decide) (by decide) ok_19_23_79
  · have ht_mem : t ∈ ([31, 37, 41, 43, 47] : List ℕ) :=
      prime_in_range_list ht hst ht47 (by decide)
    have hf7_2 : 2 ≤ n.factorization 7 := by by_contra hlt; have := hv7 (by omega); omega
    have hcov := ok_cov_19_29
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_mem
    rcases ht_mem with rfl | rfl | rfl | rfl | rfl
    · exact finish_tuple hsize ha hprim hsort hv3 hf7_2 (by decide) (by decide) (by decide)
        hcov.1 hcov.2.1 hcov.2.2.1 hcov.2.2.2.1 hcov.2.2.2.2.1 hcov.2.2.2.2.2 (by decide) (by decide) ok_19_29_31
    · exact finish_tuple hsize ha hprim hsort hv3 hf7_2 (by decide) (by decide) (by decide)
        hcov.1 hcov.2.1 hcov.2.2.1 hcov.2.2.2.1 hcov.2.2.2.2.1 hcov.2.2.2.2.2 (by decide) (by decide) ok_19_29_37
    · exact finish_tuple hsize ha hprim hsort hv3 hf7_2 (by decide) (by decide) (by decide)
        hcov.1 hcov.2.1 hcov.2.2.1 hcov.2.2.2.1 hcov.2.2.2.2.1 hcov.2.2.2.2.2 (by decide) (by decide) ok_19_29_41
    · exact finish_tuple hsize ha hprim hsort hv3 hf7_2 (by decide) (by decide) (by decide)
        hcov.1 hcov.2.1 hcov.2.2.1 hcov.2.2.2.1 hcov.2.2.2.2.1 hcov.2.2.2.2.2 (by decide) (by decide) ok_19_29_43
    · exact finish_tuple hsize ha hprim hsort hv3 hf7_2 (by decide) (by decide) (by decide)
        hcov.1 hcov.2.1 hcov.2.2.1 hcov.2.2.2.1 hcov.2.2.2.2.1 hcov.2.2.2.2.2 (by decide) (by decide) ok_19_29_47
  · have ht_mem : t ∈ ([37, 41] : List ℕ) :=
      prime_in_range_list ht hst ht41 (by decide)
    have hf7_2 : 2 ≤ n.factorization 7 := by by_contra hlt; have := hv7 (by omega); omega
    have hcov := ok_cov_19_31
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_mem
    rcases ht_mem with rfl | rfl
    · exact finish_tuple hsize ha hprim hsort hv3 hf7_2 (by decide) (by decide) (by decide)
        hcov.1 hcov.2.1 hcov.2.2.1 hcov.2.2.2.1 hcov.2.2.2.2.1 hcov.2.2.2.2.2 (by decide) (by decide) ok_19_31_37
    · exact finish_tuple hsize ha hprim hsort hv3 hf7_2 (by decide) (by decide) (by decide)
        hcov.1 hcov.2.1 hcov.2.2.1 hcov.2.2.2.1 hcov.2.2.2.2.1 hcov.2.2.2.2.2 (by decide) (by decide) ok_19_31_41
  · have hf7_2 : 2 ≤ n.factorization 7 := by by_contra hlt; have := hv7 (by omega); omega
    have hcov := ok_cov_23_29
    exact finish_tuple hsize ha hprim hsort hv3 hf7_2 (by decide) (by decide) (by decide)
      hcov.1 hcov.2.1 hcov.2.2.1 hcov.2.2.2.1 hcov.2.2.2.2.1 hcov.2.2.2.2.2 (by decide) (by decide) ok_23_29_31
