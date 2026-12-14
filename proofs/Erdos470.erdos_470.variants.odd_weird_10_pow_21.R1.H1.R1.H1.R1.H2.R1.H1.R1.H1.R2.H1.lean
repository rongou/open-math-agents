import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2
import Mathlib

/-!
# Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H1`

We prove `H1` by deriving a contradiction from the hypotheses. Since `3, 5, 7, 11 ∣ b` with
`v_3(b) ≤ 1`, `v_5(b) ≤ 1`, and every proper divisor of `n = b * q` is deficient, we obtain
`b = 1155 * m` with `Nat.Coprime 1155 m` and every prime factor of `m` at least `389`.
We then split on `m`:
1. `m = 1`: `E ∈ [30, 2226]` with `E % 12 = 6` is already a subset sum of `1155.divisors`.
2. `m > 1` with smallest prime `p₁ ≤ 1143`: `S_prop(1155 * p₁^k)` covers `[3, P - 3]` with
   gap `≤ 2`, and every subsequent prime factor lifts this coverage to `b`, contradicting `30 ≤ E`
   via the certificate with `L = 30, g = 2`.
3. `m > 1` with smallest prime `p₁ ≥ 1144`: `n < 10^21` and `n.Abundant` force `4 ≤ ω(m * q) ≤ Ω(m * q) ≤ 5`,
   so `m` has at least three distinct primes `1144 ≤ p₁ < p₂ < p₃` with `p₁ ≤ 1922`, `p₂ ≤ 2311`,
   `p₃ ≤ 3474`. Subset-sum lifting yields `E < 33000`, and an explicit covering argument shows every
   `E ∈ [30, 33000)` with `E % 12 = 6` is a subset sum of `b.divisors`, except for 17 close prime
   triples ruled out by `G ∣ E` and the exact excess equation.
-/

namespace Erdos470H1Proof

open Finset ArithmeticFunction

/- ### Section 1: Subset-sum toolkit -/

private def SubSum (S : Finset ℕ) (x : ℤ) : Prop :=
  ∃ s ⊆ S, (∑ d ∈ s, (d : ℤ)) = x

private lemma subSum_zero (S : Finset ℕ) : SubSum S 0 :=
  ⟨∅, empty_subset S, by simp⟩

private lemma subSum_mem {S : Finset ℕ} {a : ℕ} (ha : a ∈ S) : SubSum S (a : ℤ) :=
  ⟨{a}, singleton_subset_iff.mpr ha, by simp⟩

private lemma subSum_self (S : Finset ℕ) : SubSum S (∑ d ∈ S, (d : ℤ)) :=
  ⟨S, Subset.rfl, rfl⟩

private lemma subSum_mono {S T : Finset ℕ} (hST : S ⊆ T) {x : ℤ} (hx : SubSum S x) :
    SubSum T x :=
  let ⟨s, hs, hsum⟩ := hx; ⟨s, hs.trans hST, hsum⟩

private lemma subSum_compl {S : Finset ℕ} {x : ℤ} (hx : SubSum S x) :
    SubSum S ((∑ d ∈ S, (d : ℤ)) - x) := by
  rcases hx with ⟨s, hs, rfl⟩
  refine ⟨S \ s, sdiff_subset, ?_⟩
  have h := sum_sdiff (f := fun d : ℕ => (d : ℤ)) hs
  linarith

private lemma subSum_union_disjoint {S T : Finset ℕ} (hdisj : Disjoint S T) {x y : ℤ}
    (hx : SubSum S x) (hy : SubSum T y) : SubSum (S ∪ T) (x + y) := by
  rcases hx with ⟨s, hs, rfl⟩
  rcases hy with ⟨t, ht, rfl⟩
  refine ⟨s ∪ t, union_subset_union hs ht, ?_⟩
  rw [sum_union (Disjoint.mono hs ht hdisj)]

private lemma subSum_image_mul {S : Finset ℕ} {k : ℕ} (hk : 0 < k) {x : ℤ}
    (hx : SubSum S x) : SubSum (S.image (· * k)) (x * (k : ℤ)) := by
  rcases hx with ⟨s, hs, rfl⟩
  refine ⟨s.image (· * k), image_subset_image hs, ?_⟩
  rw [sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hk h)]
  simp only [Nat.cast_mul, sum_mul]

/-- One-element interval lifting: if `S` covers `[L, M - L]` and `a ≤ M - 2 * L + 1`, then
`insert a S` covers `[L, M + a - L]`. -/
private lemma subSum_insert_interval {S : Finset ℕ} {L : ℤ}
    (hcov : ∀ y : ℤ, L ≤ y → y ≤ (∑ d ∈ S, (d : ℤ)) - L → SubSum S y)
    (a : ℕ) (ha : a ∉ S)
    (hle : (a : ℤ) ≤ (∑ d ∈ S, (d : ℤ)) - 2 * L + 1) :
    ∀ y : ℤ, L ≤ y → y ≤ (∑ d ∈ insert a S, (d : ℤ)) - L → SubSum (insert a S) y := by
  intro y hyL hyU
  rw [sum_insert ha] at hyU
  by_cases h : y ≤ (∑ d ∈ S, (d : ℤ)) - L
  · exact subSum_mono (subset_insert a S) (hcov y hyL h)
  · have h1 : L ≤ y - (a : ℤ) := by linarith
    have h2 : y - (a : ℤ) ≤ (∑ d ∈ S, (d : ℤ)) - L := by linarith
    rcases hcov (y - (a : ℤ)) h1 h2 with ⟨s, hs, hsum⟩
    refine ⟨insert a s, insert_subset_insert a hs, ?_⟩
    rw [sum_insert (fun hmem => ha (hs hmem)), hsum]
    ring

/-- One-element gap lifting: preserves gap `g ≥ 1` when inserting `a ≤ M - 2 * L + 1` with `1 ≤ L`. -/
private lemma subSum_insert_gap {S : Finset ℕ} {L g : ℤ}
    (hL : 1 ≤ L) (hg : 1 ≤ g)
    (hcov : ∀ y : ℤ, L ≤ y → y ≤ (∑ d ∈ S, (d : ℤ)) - L → SubSum S y)
    (hgap : ∀ k : ℤ, 0 ≤ k → k < ∑ d ∈ S, (d : ℤ) → ∃ i : ℤ, SubSum S i ∧ k - g < i ∧ i ≤ k)
    (a : ℕ) (ha : a ∉ S)
    (hle : (a : ℤ) ≤ (∑ d ∈ S, (d : ℤ)) - 2 * L + 1) :
    ∀ k : ℤ, 0 ≤ k → k < ∑ d ∈ insert a S, (d : ℤ) →
      ∃ i : ℤ, SubSum (insert a S) i ∧ k - g < i ∧ i ≤ k := by
  have hcov' := subSum_insert_interval hcov a ha hle
  intro k hk0 hkU
  by_cases h1 : k < ∑ d ∈ S, (d : ℤ)
  · rcases hgap k hk0 h1 with ⟨i, hi, hlt, hle'⟩
    exact ⟨i, subSum_mono (subset_insert a S) hi, hlt, hle'⟩
  · by_cases h2 : k ≤ (∑ d ∈ insert a S, (d : ℤ)) - L
    · have hLk : L ≤ k := by linarith
      exact ⟨k, hcov' k hLk h2, by linarith, le_rfl⟩
    · rw [sum_insert ha] at hkU h2
      have hka0 : 0 ≤ k - (a : ℤ) := by linarith
      have hkaU : k - (a : ℤ) < ∑ d ∈ S, (d : ℤ) := by linarith
      rcases hgap (k - (a : ℤ)) hka0 hkaU with ⟨i, ⟨s, hs, hsum⟩, hlt, hle'⟩
      refine ⟨i + (a : ℤ), ⟨insert a s, insert_subset_insert a hs, ?_⟩, by linarith, by linarith⟩
      rw [sum_insert (fun hmem => ha (hs hmem)), hsum]
      ring

/-- If `S` covers `[3, M - 3]` and contains `1` (with `M ≥ 6`), then `S` has gap `≤ 2`. -/
private lemma subSum_gap_two_of_interval_three {S : Finset ℕ}
    (h1 : 1 ∈ S) (hM : 6 ≤ ∑ d ∈ S, (d : ℤ))
    (hcov : ∀ y : ℤ, 3 ≤ y → y ≤ (∑ d ∈ S, (d : ℤ)) - 3 → SubSum S y) :
    ∀ k : ℤ, 0 ≤ k → k < ∑ d ∈ S, (d : ℤ) → ∃ i : ℤ, SubSum S i ∧ k - 2 < i ∧ i ≤ k := by
  intro k hk0 hkU
  by_cases hk3 : k < 3
  · by_cases hk0' : k = 0
    · exact ⟨0, subSum_zero S, by omega, by omega⟩
    · exact ⟨1, subSum_mem h1, by omega, by omega⟩
  · by_cases hkhi : k ≤ (∑ d ∈ S, (d : ℤ)) - 3
    · exact ⟨k, hcov k (by omega) hkhi, by omega, le_rfl⟩
    · by_cases hkhi1 : k ≤ (∑ d ∈ S, (d : ℤ)) - 2
      · exact ⟨(∑ d ∈ S, (d : ℤ)) - 3, hcov _ (by omega) (by omega), by omega, by omega⟩
      · have hcompl := subSum_compl (subSum_mem h1)
        exact ⟨(∑ d ∈ S, (d : ℤ)) - 1, hcompl, by omega, by omega⟩

/- ### Section 2: Base facts for `1155` -/

private lemma sigma_prime_val {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_pair hp.ne_one.symm]
  omega

private lemma sigma_prime_sq {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ 2) = 1 + p + p ^ 2 := by
  rw [sigma_one_apply, Nat.divisors_prime_pow hp]
  simp [Finset.sum_range_succ]

private lemma sigma_1155 : sigma 1 1155 = 2304 := by
  have h1 : (1155 : ℕ) = 3 * 5 * 7 * 11 := by norm_num
  rw [h1]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by norm_num : Nat.Coprime (3 * 5 * 7) 11)]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by norm_num : Nat.Coprime (3 * 5) 7)]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by norm_num : Nat.Coprime 3 5)]
  rw [sigma_prime_val (by norm_num), sigma_prime_val (by norm_num),
      sigma_prime_val (by norm_num), sigma_prime_val (by norm_num)]
  norm_num

private lemma sum_divisors_eq_sigma (n : ℕ) :
    (∑ d ∈ n.divisors, (d : ℤ)) = (sigma 1 n : ℤ) := by
  rw [sigma_one_apply]; simp

private lemma sum_properDivisors_add_self {n : ℕ} (hn : 0 < n) :
    (∑ d ∈ n.properDivisors, (d : ℤ)) + (n : ℤ) = (sigma 1 n : ℤ) := by
  rw [← sum_divisors_eq_sigma]
  have hcons := Nat.cons_self_properDivisors hn.ne'
  rw [← hcons, sum_cons]
  ring

private lemma sum_properDivisors_1155 :
    (∑ d ∈ (1155 : ℕ).properDivisors, (d : ℤ)) = 1149 := by
  have h := sum_properDivisors_add_self (n := 1155) (by norm_num)
  rw [sigma_1155] at h
  norm_num at h ⊢
  linarith

private lemma properDivisors_1155_superset :
    ({385, 231, 165, 105, 77, 55, 35, 33, 21, 15, 11, 1, 3, 5, 7} : Finset ℕ) ⊆
      (1155 : ℕ).properDivisors := by
  intro d hd
  rw [Nat.mem_properDivisors]
  simp only [mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by norm_num⟩

private lemma subSum_1155_proper_interval :
    ∀ y : ℤ, 3 ≤ y → y ≤ 1146 → SubSum (1155 : ℕ).properDivisors y := by
  have hbase : ∀ y : ℤ, 3 ≤ y → y ≤ (∑ d ∈ ({1, 3, 5, 7} : Finset ℕ), (d : ℤ)) - 3 →
      SubSum ({1, 3, 5, 7} : Finset ℕ) y := by
    intro y hy1 hy2
    have hs : (∑ d ∈ ({1, 3, 5, 7} : Finset ℕ), (d : ℤ)) = 16 := by decide
    rw [hs] at hy2
    interval_cases y
    · exact ⟨{3}, by decide, by decide⟩
    · exact ⟨{1, 3}, by decide, by decide⟩
    · exact ⟨{5}, by decide, by decide⟩
    · exact ⟨{1, 5}, by decide, by decide⟩
    · exact ⟨{7}, by decide, by decide⟩
    · exact ⟨{1, 7}, by decide, by decide⟩
    · exact ⟨{1, 3, 5}, by decide, by decide⟩
    · exact ⟨{3, 7}, by decide, by decide⟩
    · exact ⟨{1, 3, 7}, by decide, by decide⟩
    · exact ⟨{5, 7}, by decide, by decide⟩
    · exact ⟨{1, 5, 7}, by decide, by decide⟩
  have h1 := subSum_insert_interval hbase 11 (by decide) (by decide)
  have h2 := subSum_insert_interval h1 15 (by decide) (by decide)
  have h3 := subSum_insert_interval h2 21 (by decide) (by decide)
  have h4 := subSum_insert_interval h3 33 (by decide) (by decide)
  have h5 := subSum_insert_interval h4 35 (by decide) (by decide)
  have h6 := subSum_insert_interval h5 55 (by decide) (by decide)
  have h7 := subSum_insert_interval h6 77 (by decide) (by decide)
  have h8 := subSum_insert_interval h7 105 (by decide) (by decide)
  have h9 := subSum_insert_interval h8 165 (by decide) (by decide)
  have h10 := subSum_insert_interval h9 231 (by decide) (by decide)
  have h11 := subSum_insert_interval h10 385 (by decide) (by decide)
  have hsum : (∑ d ∈ ({385, 231, 165, 105, 77, 55, 35, 33, 21, 15, 11, 1, 3, 5, 7} : Finset ℕ),
      (d : ℤ)) = 1149 := by decide
  intro y hy1 hy2
  exact subSum_mono properDivisors_1155_superset (h11 y hy1 (by rw [hsum]; omega))

private lemma subSum_1155_div_low {y : ℤ} (h1 : 3 ≤ y) (h2 : y ≤ 1146) :
    SubSum (1155 : ℕ).divisors y :=
  subSum_mono Nat.properDivisors_subset_divisors (subSum_1155_proper_interval y h1 h2)

private lemma subSum_1155_div_high {y : ℤ} (h1 : 1158 ≤ y) (h2 : y ≤ 2301) :
    SubSum (1155 : ℕ).divisors y := by
  have hmem : (1155 : ℕ) ∉ (1155 : ℕ).properDivisors := by
    rw [Nat.mem_properDivisors]; omega
  have hsub : insert 1155 (1155 : ℕ).properDivisors ⊆ (1155 : ℕ).divisors := by
    intro d hd
    simp only [mem_insert] at hd
    rcases hd with rfl | hd
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _, by norm_num⟩
    · exact Nat.properDivisors_subset_divisors hd
  rcases subSum_1155_proper_interval (y - 1155) (by omega) (by omega) with ⟨s, hs, hsum⟩
  refine ⟨insert 1155 s, (insert_subset_insert 1155 hs).trans hsub, ?_⟩
  rw [sum_insert (fun hm => hmem (hs hm)), hsum]
  ring

private lemma subSum_1155_div_special (y : ℤ)
    (hy : y = 0 ∨ y = 1 ∨ y = 1148 ∨ y = 1149 ∨ y = 1155 ∨ y = 1156 ∨ y = 2303 ∨ y = 2304) :
    SubSum (1155 : ℕ).divisors y := by
  have h1p : (1 : ℕ) ∈ (1155 : ℕ).properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, by norm_num⟩
  have h1d : (1 : ℕ) ∈ (1155 : ℕ).divisors := Nat.properDivisors_subset_divisors h1p
  have h1155d : (1155 : ℕ) ∈ (1155 : ℕ).divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, by norm_num⟩
  have hsum : (∑ d ∈ (1155 : ℕ).divisors, (d : ℤ)) = 2304 := by
    rw [sum_divisors_eq_sigma, sigma_1155]; norm_num
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact subSum_zero _
  · exact subSum_mem h1d
  · have h := subSum_compl (S := (1155 : ℕ).properDivisors) (subSum_mem h1p)
    rw [sum_properDivisors_1155] at h
    exact subSum_mono Nat.properDivisors_subset_divisors h
  · rw [← sum_properDivisors_1155]
    exact subSum_mono Nat.properDivisors_subset_divisors (subSum_self _)
  · exact subSum_mem h1155d
  · refine ⟨{1, 1155}, ?_, by norm_num⟩
    intro d hd; simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl <;> assumption
  · have h := subSum_compl (S := (1155 : ℕ).divisors) (subSum_mem h1d)
    rw [hsum] at h; exact h
  · rw [← hsum]; exact subSum_self _

private lemma subSum_1155_div_mod12 {t : ℤ} (h1 : 30 ≤ t) (h2 : t ≤ 2301) (hm : t % 12 = 6) :
    SubSum (1155 : ℕ).divisors t := by
  by_cases hlow : t ≤ 1146
  · exact subSum_1155_div_low (by omega) hlow
  · by_cases hhi : 1158 ≤ t
    · exact subSum_1155_div_high hhi h2
    · omega

/- ### Section 3: Exact structure `b = 1155 * m` and deficiency bounds -/

private lemma deficient_iff_sigma_lt {d : ℕ} (hd : 0 < d) :
    d.Deficient ↔ sigma 1 d < 2 * d := by
  rw [Nat.Deficient, sigma_one_apply]
  have hcons := Nat.cons_self_properDivisors hd.ne'
  rw [← hcons, sum_cons]
  omega

private lemma abundant_iff_two_mul_lt_sigma {n : ℕ} (hn : 0 < n) :
    n.Abundant ↔ 2 * n < sigma 1 n := by
  rw [Nat.Abundant, sigma_one_apply]
  have hcons := Nat.cons_self_properDivisors hn.ne'
  rw [← hcons, sum_cons]
  omega

private lemma exact_1155_dvd {b q : ℕ}
    (hv3 : b.factorization 3 ≤ 1) (h5 : 5 ∣ b) (hv5 : b.factorization 5 ≤ 1)
    (h7 : 7 ∣ b) (h11 : 11 ∣ b) (hb1 : 1 < b) (hq : q.Prime)
    (hltq : ∀ p ∈ b.primeFactors, p < q)
    (hdef : ∀ d ∈ (b * q).properDivisors, d.Deficient)
    (h3n : 3 ∣ b * q) :
    ∃ m : ℕ, b = 1155 * m ∧ Nat.Coprime 1155 m ∧ 0 < m := by
  have hb0 : b ≠ 0 := by omega
  have h5ltq : 5 < q := hltq 5 (Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hb0⟩)
  have h3b : 3 ∣ b := by
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 3)).mp h3n with h | h
    · exact h
    · exfalso
      have h3eq := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp h
      omega
  have h1155b : 1155 ∣ b := by
    have h15 : 15 ∣ b := (by norm_num : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3b h5
    have h105 : 105 ∣ b := (by norm_num : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15 h7
    exact (by norm_num : Nat.Coprime 105 11).mul_dvd_of_dvd_of_dvd h105 h11
  rcases h1155b with ⟨m, rfl⟩
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · omega
    · exact hm
  have hnot3 : ¬ 3 ∣ m := by
    intro h3m
    have h9 : 3 ^ 2 ∣ 1155 * m := by
      rcases h3m with ⟨k, rfl⟩; exact ⟨385 * k, by ring⟩
    have hv : 2 ≤ (1155 * m).factorization 3 :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hb0).mp h9
    omega
  have hnot5 : ¬ 5 ∣ m := by
    intro h5m
    have h25 : 5 ^ 2 ∣ 1155 * m := by
      rcases h5m with ⟨k, rfl⟩; exact ⟨231 * k, by ring⟩
    have hv : 2 ≤ (1155 * m).factorization 5 :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hb0).mp h25
    omega
  have hnot7 : ¬ 7 ∣ m := by
    intro h7m
    have h8085 : 8085 ∣ 1155 * m * q := by
      rcases h7m with ⟨k, rfl⟩; exact ⟨k * q, by ring⟩
    have h8085_lt : 8085 < 1155 * m * q := by
      rcases h7m with ⟨k, rfl⟩
      have hk : 1 ≤ k := by omega
      have hq2 : 2 ≤ q := hq.two_le
      nlinarith
    have hd := hdef 8085 (Nat.mem_properDivisors.mpr ⟨h8085, h8085_lt⟩)
    rw [deficient_iff_sigma_lt (by norm_num)] at hd
    have hs : sigma 1 8085 = 16416 := by
      have heq : (8085 : ℕ) = 3 * 5 * 7 ^ 2 * 11 := by norm_num
      rw [heq]
      rw [isMultiplicative_sigma.map_mul_of_coprime (by norm_num : Nat.Coprime (3 * 5 * 7 ^ 2) 11)]
      rw [isMultiplicative_sigma.map_mul_of_coprime (by norm_num : Nat.Coprime (3 * 5) (7 ^ 2))]
      rw [isMultiplicative_sigma.map_mul_of_coprime (by norm_num : Nat.Coprime 3 5)]
      rw [sigma_prime_val (by norm_num), sigma_prime_val (by norm_num),
          sigma_prime_sq (by norm_num), sigma_prime_val (by norm_num)]
      norm_num
    omega
  have hnot11 : ¬ 11 ∣ m := by
    intro h11m
    have h12705 : 12705 ∣ 1155 * m * q := by
      rcases h11m with ⟨k, rfl⟩; exact ⟨k * q, by ring⟩
    have h12705_lt : 12705 < 1155 * m * q := by
      rcases h11m with ⟨k, rfl⟩
      have hk : 1 ≤ k := by omega
      have hq2 : 2 ≤ q := hq.two_le
      nlinarith
    have hd := hdef 12705 (Nat.mem_properDivisors.mpr ⟨h12705, h12705_lt⟩)
    rw [deficient_iff_sigma_lt (by norm_num)] at hd
    have hs : sigma 1 12705 = 25536 := by
      have heq : (12705 : ℕ) = 3 * 5 * 7 * 11 ^ 2 := by norm_num
      rw [heq]
      rw [isMultiplicative_sigma.map_mul_of_coprime (by norm_num : Nat.Coprime (3 * 5 * 7) (11 ^ 2))]
      rw [isMultiplicative_sigma.map_mul_of_coprime (by norm_num : Nat.Coprime (3 * 5) 7)]
      rw [isMultiplicative_sigma.map_mul_of_coprime (by norm_num : Nat.Coprime 3 5)]
      rw [sigma_prime_val (by norm_num), sigma_prime_val (by norm_num),
          sigma_prime_val (by norm_num), sigma_prime_sq (by norm_num)]
      norm_num
    omega
  refine ⟨m, rfl, ?_, hm0⟩
  have h1155_eq : (1155 : ℕ) = 3 * 5 * 7 * 11 := by norm_num
  rw [h1155_eq]
  refine Nat.Coprime.mul_left ?_ ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hnot11)
  refine Nat.Coprime.mul_left ?_ ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hnot7)
  exact Nat.Coprime.mul_left ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hnot3)
    ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hnot5)

private lemma prime_ge_385_of_1155_deficient {m p : ℕ}
    (hcop : Nat.Coprime 1155 m) (hm0 : 0 < m)
    (hdef : (1155 * m).Deficient) (hp : p.Prime) (hpm : p ∣ m) :
    385 ≤ p := by
  have hsig : sigma 1 (1155 * m) < 2 * (1155 * m) :=
    (deficient_iff_sigma_lt (by positivity)).mp hdef
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_1155] at hsig
  rcases hpm with ⟨k, rfl⟩
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at hm0
    · exact hk
  have hpk_mem : p * k ∈ (p * k).divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, by positivity⟩
  have hk_mem : k ∈ (p * k).divisors := Nat.mem_divisors.mpr ⟨dvd_mul_left k p, by positivity⟩
  have hne : k ≠ p * k := by
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  have hpair : ({k, p * k} : Finset ℕ) ⊆ (p * k).divisors := by
    intro d hd; simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl <;> assumption
  have hsigm : k + p * k ≤ sigma 1 (p * k) := by
    rw [sigma_one_apply]
    calc k + p * k = ∑ d ∈ ({k, p * k} : Finset ℕ), d := by rw [sum_pair hne]
      _ ≤ ∑ d ∈ (p * k).divisors, d := sum_le_sum_of_subset hpair
  nlinarith

private lemma two_mul_sub_sigma_ge_six_cop {m : ℕ}
    (hcop : Nat.Coprime 1155 m) (hm0 : 0 < m) (hdef : (1155 * m).Deficient) :
    (6 : ℤ) ≤ 2 * ((1155 * m : ℕ) : ℤ) - (sigma 1 (1155 * m) : ℤ) := by
  have hsig : sigma 1 (1155 * m) < 2 * (1155 * m) :=
    (deficient_iff_sigma_lt (by positivity)).mp hdef
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_1155] at hsig ⊢
  omega

private lemma excess_eq {b q : ℕ} (hq : q.Prime) (hcop : b.Coprime q) :
    ((sigma 1 (b * q) : ℤ) - 2 * ((b * q : ℕ) : ℤ)) =
      (sigma 1 b : ℤ) - (2 * (b : ℤ) - (sigma 1 b : ℤ)) * (q : ℤ) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_prime_val hq]
  push_cast
  ring

private lemma sigma_ge_mul {a b : ℕ} (_ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    sigma 1 a * b ≤ sigma 1 (a * b) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hb_le : b ≤ sigma 1 b := by
    rw [sigma_one_apply]
    exact single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl _, hb.ne'⟩)
  exact Nat.mul_le_mul_left _ hb_le

private lemma sum_properDivisors_ge_mul {a b : ℕ} (_ha : 0 < a) (hb : 0 < b) :
    (∑ d ∈ a.properDivisors, (d : ℤ)) * (b : ℤ) ≤ ∑ d ∈ (a * b).properDivisors, (d : ℤ) := by
  have hsub : a.properDivisors.image (· * b) ⊆ (a * b).properDivisors := by
    intro x hx
    rcases mem_image.mp hx with ⟨d, hd, rfl⟩
    rw [Nat.mem_properDivisors] at hd ⊢
    exact ⟨mul_dvd_mul_right hd.1 b, Nat.mul_lt_mul_of_pos_right hd.2 hb⟩
  calc (∑ d ∈ a.properDivisors, (d : ℤ)) * (b : ℤ)
      = ∑ d ∈ a.properDivisors.image (· * b), (d : ℤ) := by
        rw [sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right hb h)]
        simp only [Nat.cast_mul, sum_mul]
    _ ≤ ∑ d ∈ (a * b).properDivisors, (d : ℤ) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)

/- ### Section 4: Lifting `S_prop(1155 * p₁^k)` and Case `385 ≤ p₁ ≤ 1143` -/

/-- Decomposition of `(X * p).properDivisors` when `X = X₀ * p^k` and `p ∤ X₀`. -/
private lemma properDivisors_mul_prime_decomp {X X₀ p k : ℕ}
    (hX : X = X₀ * p ^ k) (hX₀ : 0 < X₀) (hp : p.Prime) (hcop : Nat.Coprime X₀ p) :
    Disjoint X.divisors (X₀.properDivisors.image (· * p ^ (k + 1))) ∧
    X.divisors ∪ X₀.properDivisors.image (· * p ^ (k + 1)) = (X * p).properDivisors := by
  have hp0 : 0 < p := hp.pos
  have hX0 : 0 < X := by rw [hX]; positivity
  have hpk1 : 0 < p ^ (k + 1) := by positivity
  constructor
  · rw [Finset.disjoint_left]
    intro d hd1 hd2
    rw [Nat.mem_divisors] at hd1
    rcases mem_image.mp hd2 with ⟨c, _, rfl⟩
    have hdvd : p ^ (k + 1) ∣ X := dvd_trans (dvd_mul_left _ _) hd1.1
    rw [hX] at hdvd
    have hcop' : Nat.Coprime X₀ (p ^ (k + 1)) := hcop.pow_right _
    have hpk_dvd : p ^ (k + 1) ∣ p ^ k := hcop'.symm.dvd_of_dvd_mul_left hdvd
    have hle_pow := Nat.le_of_dvd (by positivity) hpk_dvd
    have hlt_pow : p ^ k < p ^ (k + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self k)
    omega
  · ext d
    simp only [mem_union, Nat.mem_divisors, mem_image, Nat.mem_properDivisors]
    constructor
    · rintro (⟨hdX, _⟩ | ⟨c, ⟨hcX₀, hclt⟩, rfl⟩)
      · refine ⟨dvd_mul_of_dvd_left hdX p, ?_⟩
        have hdle : d ≤ X := Nat.le_of_dvd hX0 hdX
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      · refine ⟨?_, ?_⟩
        · rw [hX, mul_assoc, ← pow_succ]
          exact mul_dvd_mul_right hcX₀ _
        · rw [hX, mul_assoc, ← pow_succ]
          exact Nat.mul_lt_mul_of_pos_right hclt hpk1
    · rintro ⟨hdXp, hdlt⟩
      by_cases hpkd : p ^ (k + 1) ∣ d
      · right
        rcases hpkd with ⟨c, rfl⟩
        refine ⟨c, ⟨?_, ?_⟩, mul_comm _ _⟩
        · rw [hX, mul_assoc, ← pow_succ] at hdXp
          rw [mul_comm (p ^ (k + 1)) c] at hdXp
          exact (mul_dvd_mul_iff_right hpk1.ne').mp hdXp
        · rw [hX, mul_assoc, ← pow_succ] at hdlt
          rw [mul_comm (p ^ (k + 1)) c] at hdlt
          exact Nat.lt_of_mul_lt_mul_right hdlt
      · left
        refine ⟨?_, hX0.ne'⟩
        rw [hX, mul_assoc, ← pow_succ] at hdXp
        rw [hX]
        rcases Nat.dvd_mul.mp hdXp with ⟨a, c, ha, hc, rfl⟩
        rcases (Nat.dvd_prime_pow hp).mp hc with ⟨j, hjle, rfl⟩
        have hjlt : j ≤ k := by
          by_contra h
          have hjeq : j = k + 1 := by omega
          subst hjeq
          exact hpkd (dvd_mul_left _ _)
        exact mul_dvd_mul ha (Nat.pow_dvd_pow p hjlt)

/-- Lifting `[3, P - 3]` coverage from `X = X₀ * p^k` to `X * p`. -/
private lemma subSum_proper_mul_prime_step {X X₀ p k : ℕ}
    (hX : X = X₀ * p ^ k) (hX₀ : 0 < X₀) (hp : p.Prime) (hcop : Nat.Coprime X₀ p)
    (h1X₀ : 1 ∈ X₀.properDivisors)
    (hcovX : ∀ y : ℤ, 3 ≤ y → y ≤ (∑ d ∈ X.properDivisors, (d : ℤ)) - 3 →
      SubSum X.properDivisors y)
    (hcovX₀ : ∀ y : ℤ, 3 ≤ y → y ≤ (∑ d ∈ X₀.properDivisors, (d : ℤ)) - 3 →
      SubSum X₀.properDivisors y)
    (hPX₀ : 10 ≤ ∑ d ∈ X₀.properDivisors, (d : ℤ))
    (hPX : 6 ≤ ∑ d ∈ X.properDivisors, (d : ℤ))
    (hP_lt_X : (∑ d ∈ X.properDivisors, (d : ℤ)) < (X : ℤ))
    (hle1 : ((p ^ (k + 1) : ℕ) : ℤ) ≤ (∑ d ∈ X.properDivisors, (d : ℤ)) - 6)
    (hle2 : 2 * ((p ^ (k + 1) : ℕ) : ℤ) ≤ (sigma 1 X : ℤ) - 6)
    (hgapX : (X : ℤ) - (∑ d ∈ X.properDivisors, (d : ℤ)) + 6 ≤ ((p ^ (k + 1) : ℕ) : ℤ) ∨
      2 * ((p ^ (k + 1) : ℕ) : ℤ) ≤ (∑ d ∈ X.properDivisors, (d : ℤ)) - 6)
    (hsym : (X : ℤ) - (∑ d ∈ X.properDivisors, (d : ℤ)) + 6 ≤
      ((∑ d ∈ X₀.properDivisors, (d : ℤ)) - 6) * ((p ^ (k + 1) : ℕ) : ℤ)) :
    ∀ y : ℤ, 3 ≤ y → y ≤ (∑ d ∈ (X * p).properDivisors, (d : ℤ)) - 3 →
      SubSum (X * p).properDivisors y := by
  have hp0 : 0 < p := hp.pos
  have hX0 : 0 < X := by rw [hX]; positivity
  have hpk1 : 0 < p ^ (k + 1) := by positivity
  rcases properDivisors_mul_prime_decomp hX hX₀ hp hcop with ⟨hdisj, hunion⟩
  set P := ∑ d ∈ X.properDivisors, (d : ℤ)
  set P₀ := ∑ d ∈ X₀.properDivisors, (d : ℤ)
  set S := (sigma 1 X : ℤ)
  set q := ((p ^ (k + 1) : ℕ) : ℤ)
  have hSP : P + (X : ℤ) = S := sum_properDivisors_add_self hX0
  have hPxp : (∑ d ∈ (X * p).properDivisors, (d : ℤ)) = S + P₀ * q := by
    rw [← hunion, sum_union hdisj, sum_divisors_eq_sigma,
        sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hpk1 h)]
    simp only [Nat.cast_mul, ← sum_mul, S, P₀, q]
  have hXdiv_low : ∀ r : ℤ, 3 ≤ r → r ≤ P - 3 → SubSum X.divisors r :=
    fun r h1 h2 => subSum_mono Nat.properDivisors_subset_divisors (hcovX r h1 h2)
  have hXdiv_high : ∀ r : ℤ, (X : ℤ) + 3 ≤ r → r ≤ S - 3 → SubSum X.divisors r := by
    intro r h1 h2
    have hmem : X ∉ X.properDivisors := by rw [Nat.mem_properDivisors]; omega
    have hsub : insert X X.properDivisors ⊆ X.divisors := by
      intro d hd; simp only [mem_insert] at hd
      rcases hd with rfl | hd
      · exact Nat.mem_divisors.mpr ⟨dvd_refl _, hX0.ne'⟩
      · exact Nat.properDivisors_subset_divisors hd
    rcases hcovX (r - (X : ℤ)) (by omega) (by omega) with ⟨s, hs, hsum⟩
    refine ⟨insert X s, (insert_subset_insert X hs).trans hsub, ?_⟩
    rw [sum_insert (fun hm => hmem (hs hm)), hsum]; ring
  have hcomb : ∀ a r : ℤ, SubSum X.divisors r → SubSum X₀.properDivisors a →
      SubSum (X * p).properDivisors (r + a * q) := by
    intro a r hr ha
    rw [← hunion]
    exact subSum_union_disjoint hdisj hr (subSum_image_mul hpk1 ha)
  have hhalf : ∀ y : ℤ, 3 ≤ y → y ≤ (P₀ - 3) * q + P - 3 →
      SubSum (X * p).properDivisors y := by
    intro y hy3 hyU
    by_cases hy_small : y ≤ P - 3
    · have := hcomb 0 y (hXdiv_low y hy3 hy_small) (subSum_zero _)
      simpa using this
    · by_cases hy_1 : y ≤ q + P - 3
      · have hq3 : q + 3 ≤ y := by omega
        have := hcomb 1 (y - q) (hXdiv_low (y - q) (by omega) (by omega)) (subSum_mem h1X₀)
        convert this using 1; ring
      · by_cases hy_3 : y ≤ 3 * q + 2
        · rcases hgapX with hgap_big | hgap_small
          · by_cases hyS : y ≤ S - 3
            · have := hcomb 0 y (hXdiv_high y (by omega) hyS) (subSum_zero _)
              simpa using this
            · have := hcomb 1 (y - q) (hXdiv_high (y - q) (by omega) (by omega)) (subSum_mem h1X₀)
              convert this using 1; ring
          · omega
        · have hqpos : 0 < q := by positivity
          let a : ℤ := min ((y - 3) / q) (P₀ - 3)
          have ha_ge : 3 ≤ a := by
            have hdiv : 3 ≤ (y - 3) / q := by
              rw [Int.le_ediv_iff_mul_le hqpos]; linarith
            exact le_min hdiv (by omega)
          have ha_le : a ≤ P₀ - 3 := min_le_right _ _
          have hr_ge : 3 ≤ y - a * q := by
            have ha1 : a ≤ (y - 3) / q := min_le_left _ _
            have hmul : a * q ≤ (y - 3) / q * q := mul_le_mul_of_nonneg_right ha1 (by omega)
            have hdiv_le : q * ((y - 3) / q) + (y - 3) % q = y - 3 := Int.mul_ediv_add_emod (y - 3) q
            have hmod := Int.emod_nonneg (y - 3) (by omega : q ≠ 0)
            linarith
          have hr_le : y - a * q ≤ P - 3 := by
            by_cases hmin : (y - 3) / q ≤ P₀ - 3
            · have ha_eq : a = (y - 3) / q := min_eq_left hmin
              rw [ha_eq]
              have hdiv := Int.mul_ediv_add_emod (y - 3) q
              have hmod := Int.emod_lt_of_pos (y - 3) hqpos
              linarith
            · have ha_eq : a = P₀ - 3 := min_eq_right (by omega)
              rw [ha_eq]; linarith
          have := hcomb a (y - a * q) (hXdiv_low (y - a * q) hr_ge hr_le) (hcovX₀ a ha_ge ha_le)
          convert this using 1; ring
  intro y hy3 hyU
  rw [hPxp] at hyU
  by_cases h : y ≤ (P₀ - 3) * q + P - 3
  · exact hhalf y hy3 h
  · have hy' : 3 ≤ (S + P₀ * q) - y := by omega
    have hy'U : (S + P₀ * q) - y ≤ (P₀ - 3) * q + P - 3 := by nlinarith
    have hcomp := subSum_compl (hhalf ((S + P₀ * q) - y) hy' hy'U)
    rw [hPxp] at hcomp
    convert hcomp using 1; ring

/-- Base lifting: for `385 ≤ p₁ ≤ 1143` prime and any `k ≥ 1` with `1155 * p₁^k` deficient,
`S_prop(1155 * p₁^k)` covers `[3, P - 3]`. -/
private lemma subSum_1155_mul_p1_pow {p₁ k : ℕ} (hp₁ : p₁.Prime)
    (hlo : 385 ≤ p₁) (hhi : p₁ ≤ 1143)
    (hdef : ∀ j ≤ k, (1155 * p₁ ^ j).Deficient) :
    ∀ y : ℤ, 3 ≤ y → y ≤ (∑ d ∈ (1155 * p₁ ^ k).properDivisors, (d : ℤ)) - 3 →
      SubSum (1155 * p₁ ^ k).properDivisors y := by
  induction k with
  | zero =>
    simpa [sum_properDivisors_1155] using subSum_1155_proper_interval
  | succ k ih =>
    have hcop : Nat.Coprime 1155 p₁ := by
      refine Nat.coprime_comm.mpr (hp₁.coprime_iff_not_dvd.mpr ?_)
      intro hdvd
      have := Nat.le_of_dvd (by norm_num) hdvd
      --Wait: p₁ ≤ 1143 doesn't rule out p₁ ∣ 1155! Wait: 385 ≤ p₁ and 1155 = 3*5*7*11, max prime factor is 11!
      have hp11 : p₁ ≤ 11 := by
        have h1 : p₁ ∣ 3 * 5 * 7 * 11 := hdvd
        rcases hp₁.dvd_mul.mp h1 with h2 | h11
        · rcases hp₁.dvd_mul.mp h2 with h3 | h7
          · rcases hp₁.dvd_mul.mp h3 with h3' | h5
            · exact le_trans (Nat.le_of_dvd (by norm_num) h3') (by norm_num)
            · exact le_trans (Nat.le_of_dvd (by norm_num) h5) (by norm_num)
          · exact le_trans (Nat.le_of_dvd (by norm_num) h7) (by norm_num)
        · exact Nat.le_of_dvd (by norm_num) h11
      omega
    have hcovX := ih (fun j hj => hdef j (Nat.le_succ_of_le hj))
    have hX0 : 0 < 1155 * p₁ ^ k := by have := hp₁.pos; positivity
    have hPX_ge : (1149 : ℤ) * ((p₁ ^ k : ℕ) : ℤ) ≤
        ∑ d ∈ (1155 * p₁ ^ k).properDivisors, (d : ℤ) := by
      have h := sum_properDivisors_ge_mul (a := 1155) (b := p₁ ^ k) (by norm_num) (by have := hp₁.pos; positivity)
      rw [sum_properDivisors_1155] at h
      exact h
    have hSX_ge : (2304 : ℤ) * ((p₁ ^ k : ℕ) : ℤ) ≤ (sigma 1 (1155 * p₁ ^ k) : ℤ) := by
      have h := sigma_ge_mul (a := 1155) (b := p₁ ^ k) (by norm_num) (by have := hp₁.pos; positivity) (hcop.pow_right k)
      rw [sigma_1155] at h
      exact_mod_cast h
    have hdefX := (deficient_iff_sigma_lt hX0).mp (hdef k (Nat.le_succ k))
    have hSP : (∑ d ∈ (1155 * p₁ ^ k).properDivisors, (d : ℤ)) + ((1155 * p₁ ^ k : ℕ) : ℤ) =
        (sigma 1 (1155 * p₁ ^ k) : ℤ) := sum_properDivisors_add_self hX0
    have hpk_pos : (1 : ℤ) ≤ ((p₁ ^ k : ℕ) : ℤ) := by
      have : 1 ≤ p₁ ^ k := Nat.one_le_pow _ _ hp₁.pos
      exact_mod_cast this
    have hpk1_eq : ((p₁ ^ (k + 1) : ℕ) : ℤ) = (p₁ : ℤ) * ((p₁ ^ k : ℕ) : ℤ) := by
      rw [pow_succ']; push_cast; ring
    have hstep := subSum_proper_mul_prime_step
      (X := 1155 * p₁ ^ k) (X₀ := 1155) (p := p₁) (k := k)
      rfl (by norm_num) hp₁ hcop
      (Nat.mem_properDivisors.mpr ⟨one_dvd _, by norm_num⟩)
      hcovX
      (fun y h1 h2 => subSum_1155_proper_interval y h1 (by rw [sum_properDivisors_1155] at h2; omega))
      (by rw [sum_properDivisors_1155]; norm_num)
      (by nlinarith)
      (by omega)
      (by rw [hpk1_eq]; nlinarith)
      (by rw [hpk1_eq]; nlinarith)
      (Or.inl (by rw [hpk1_eq]; push_cast at hPX_ge hSX_ge hpk_pos hSP ⊢; nlinarith))
      (by rw [sum_properDivisors_1155, hpk1_eq]; push_cast at hPX_ge hSX_ge hpk_pos hSP ⊢; nlinarith)
    have heq : 1155 * p₁ ^ (k + 1) = 1155 * p₁ ^ k * p₁ := by rw [pow_succ]; ring
    rw [heq]
    exact hstep

/-- Case 1: `m = 1` (`b = 1155`). Then `E ∈ [30, 2226]` with `E % 12 = 6` is a subset sum of `b.divisors`. -/
private lemma case_m_eq_one {q : ℕ} (hq : q.Prime) (hcop : (1155 : ℕ).Coprime q)
    (hltq : ∀ p ∈ (1155 : ℕ).primeFactors, p < q)
    (hnotSub : ¬ ∃ s ⊆ (1155 : ℕ).divisors, (∑ d ∈ s, (d : ℤ)) = (sigma 1 (1155 * q) : ℤ) - 2 * ((1155 * q : ℕ) : ℤ))
    (hE30 : 30 ≤ (sigma 1 (1155 * q) : ℤ) - 2 * ((1155 * q : ℕ) : ℤ))
    (hEmod : ((sigma 1 (1155 * q) : ℤ) - 2 * ((1155 * q : ℕ) : ℤ)) % 12 = 6) :
    False := by
  have h11ltq : 11 < q := hltq 11 (Nat.mem_primeFactors.mpr ⟨by norm_num, by norm_num, by norm_num⟩)
  have hE := excess_eq hq hcop
  rw [sigma_1155] at hE
  have hEle : (sigma 1 (1155 * q) : ℤ) - 2 * ((1155 * q : ℕ) : ℤ) ≤ 2301 := by omega
  exact hnotSub (subSum_1155_div_mod12 hE30 hEle hEmod)

/-- Inner prime-power lifting when `2 * p ≤ P(X) - 6` and `1155 ∣ X`. -/
private lemma subSum_proper_mul_prime_pow_small {X p a : ℕ}
    (hX0 : 0 < X) (hp : p.Prime) (hp385 : 385 ≤ p) (hcop : Nat.Coprime X p)
    (h1X : 1 ∈ X.properDivisors)
    (hcovX : ∀ y : ℤ, 3 ≤ y → y ≤ (∑ d ∈ X.properDivisors, (d : ℤ)) - 3 →
      SubSum X.properDivisors y)
    (hPX : 10 ≤ ∑ d ∈ X.properDivisors, (d : ℤ))
    (hX_lt_2P : (X : ℤ) ≤ 2 * ∑ d ∈ X.properDivisors, (d : ℤ))
    (hdef : ∀ j ≤ a, (X * p ^ j).Deficient)
    (h2p : 2 * (p : ℤ) ≤ (∑ d ∈ X.properDivisors, (d : ℤ)) - 6) :
    ∀ y : ℤ, 3 ≤ y → y ≤ (∑ d ∈ (X * p ^ a).properDivisors, (d : ℤ)) - 3 →
      SubSum (X * p ^ a).properDivisors y := by
  induction a with
  | zero => simpa using hcovX
  | succ j ih =>
    have hp0 : 0 < p := hp.pos
    have hcov_j := ih (fun i hi => hdef i (Nat.le_succ_of_le hi))
    have hXj0 : 0 < X * p ^ j := by positivity
    have hPXj_ge : (∑ d ∈ X.properDivisors, (d : ℤ)) * ((p ^ j : ℕ) : ℤ) ≤
        ∑ d ∈ (X * p ^ j).properDivisors, (d : ℤ) :=
      sum_properDivisors_ge_mul hX0 (by positivity)
    have hdef_j := (deficient_iff_sigma_lt hXj0).mp (hdef j (Nat.le_succ j))
    have hSP_j := sum_properDivisors_add_self hXj0
    have hpj_pos : (1 : ℤ) ≤ ((p ^ j : ℕ) : ℤ) := by
      have : 1 ≤ p ^ j := Nat.one_le_pow _ _ hp0
      exact_mod_cast this
    have hpj1_eq : ((p ^ (j + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ j : ℕ) : ℤ) := by
      rw [pow_succ']; push_cast; ring
    have h2pj1 : 2 * ((p ^ (j + 1) : ℕ) : ℤ) ≤ ∑ d ∈ (X * p ^ j).properDivisors, (d : ℤ) - 6 := by
      rw [hpj1_eq]; nlinarith
    have hstep := subSum_proper_mul_prime_step
      (X := X * p ^ j) (X₀ := X) (p := p) (k := j)
      rfl hX0 hp hcop h1X hcov_j hcovX hPX
      (by nlinarith)
      (by omega)
      (by linarith)
      (by linarith)
      (Or.inr h2pj1)
      (by
        rw [hpj1_eq]; push_cast at hPXj_ge hpj_pos hSP_j ⊢
        have hpz : (385 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp385
        have h1 : (X : ℤ) * (p : ℤ) ^ j ≤ 2 * (∑ d ∈ X.properDivisors, (d : ℤ)) * (p : ℤ) ^ j := by
          nlinarith only [hX_lt_2P, hpj_pos]
        have h2a : (∑ d ∈ X.properDivisors, (d : ℤ)) + 6 ≤
            (∑ d ∈ X.properDivisors, (d : ℤ) - 6) * (p : ℤ) := by
          nlinarith only [hPX, hpz]
        have h2 : (∑ d ∈ X.properDivisors, (d : ℤ)) * (p : ℤ) ^ j + 6 ≤
            (∑ d ∈ X.properDivisors, (d : ℤ) - 6) * ((p : ℤ) * (p : ℤ) ^ j) := by
          nlinarith only [h2a, hpj_pos]
        linarith only [h1, h2, hPXj_ge])
    have heq : X * p ^ (j + 1) = X * p ^ j * p := by rw [pow_succ]; ring
    rw [heq]
    exact hstep

/-- Outer lifting from `X` (`1155 * p₁ ∣ X ∣ b`, `b = X * r` with `Nat.Coprime X r`) to `b`. -/
private lemma subSum_proper_lift_from_X :
    ∀ r : ℕ, ∀ X q : ℕ, 0 < r → 0 < X →
      1155 ∣ X → Nat.Coprime 1155 (X / 1155) →
      (444675 : ℕ) ≤ X → (442365 : ℤ) ≤ ∑ d ∈ X.properDivisors, (d : ℤ) →
      (∀ p ∈ r.primeFactors, 385 ≤ p) →
      Nat.Coprime X r →
      q.Prime → (X * r).Coprime q → (∀ p ∈ (X * r).primeFactors, p < q) →
      X * r * q < 10 ^ 21 →
      (X * r * q).Abundant →
      (∀ d ∈ (X * r * q).properDivisors, d.Deficient) →
      (∀ y : ℤ, 3 ≤ y → y ≤ (∑ d ∈ X.properDivisors, (d : ℤ)) - 3 →
        SubSum X.properDivisors y) →
      ∀ y : ℤ, 3 ≤ y → y ≤ (∑ d ∈ (X * r).properDivisors, (d : ℤ)) - 3 →
        SubSum (X * r).properDivisors y := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro X q hr0 hX0 h1155X hcop1155X hX_ge hPX_ge hr385 hcopXr hq hcopq hltq hn_lt hab hdef hcovX
    by_cases hr1 : r = 1
    · subst hr1; simpa using hcovX
    · -- Let p = r.minFac
      set p := r.minFac
      have hp : p.Prime := Nat.minFac_prime hr1
      have hpr : p ∣ r := Nat.minFac_dvd r
      have hp385 : 385 ≤ p := hr385 p (Nat.mem_primeFactors.mpr ⟨hp, hpr, hr0.ne'⟩)
      have hcopXp : Nat.Coprime X p := hcopXr.coprime_dvd_right hpr
      have hmin : ∀ s ∈ r.primeFactors, p ≤ s := by
        intro s hs
        exact Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hs).two_le (Nat.dvd_of_mem_primeFactors hs)
      -- Split r = p^a * r' with p ∤ r'
      set a := r.factorization p
      have ha_pos : 0 < a := (Nat.Prime.dvd_iff_one_le_factorization hp hr0.ne').mp hpr
      have hpa_dvd : p ^ a ∣ r := Nat.ordProj_dvd r p
      rcases hpa_dvd with ⟨r', hr_eq⟩
      have hr'_pos : 0 < r' := by
        rcases Nat.eq_zero_or_pos r' with rfl | h
        · simp at hr_eq; omega
        · exact h
      have hnotp_r' : ¬ p ∣ r' := by
        intro hpr'
        have hpa1 : p ^ (a + 1) ∣ r := by
          rcases hpr' with ⟨t, rfl⟩
          exact ⟨t, by rw [hr_eq, pow_succ]; ring⟩
        have hv := (Nat.Prime.pow_dvd_iff_le_factorization hp hr0.ne').mp hpa1
        omega
      have hcop_pa_r' : Nat.Coprime (p ^ a) r' :=
        (hp.coprime_iff_not_dvd.mpr hnotp_r').pow_left a
      have h1X : 1 ∈ X.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, by omega⟩
      -- Note: 1155 * (X / 1155) = X, so 1149 * X ≤ 1155 * P(X) and 2 * X - σ(X) ≥ 6
      have hX_eq : X = 1155 * (X / 1155) := (Nat.mul_div_cancel' h1155X).symm
      have hXm0 : 0 < X / 1155 := by omega
      have hPX_1149 : (1149 : ℤ) * (X : ℤ) ≤ 1155 * ∑ d ∈ X.properDivisors, (d : ℤ) := by
        have h := sum_properDivisors_ge_mul (a := 1155) (b := X / 1155) (by norm_num) hXm0
        rw [sum_properDivisors_1155, ← hX_eq] at h
        have hxdiv : (1155 : ℤ) * ((X / 1155 : ℕ) : ℤ) = (X : ℤ) := by exact_mod_cast hX_eq.symm
        nlinarith
      have hX_lt_2P : (X : ℤ) ≤ 2 * ∑ d ∈ X.properDivisors, (d : ℤ) := by linarith
      have hdef_pow : ∀ j ≤ a, (X * p ^ j).Deficient := by
        intro j hj
        have hdvd_r : p ^ j ∣ r := dvd_trans (Nat.pow_dvd_pow p hj) ⟨r', hr_eq⟩
        have hdvd_n : X * p ^ j ∣ X * r * q :=
          dvd_mul_of_dvd_left (mul_dvd_mul_left X hdvd_r) q
        have hlt_n : X * p ^ j < X * r * q := by
          have hle_r : X * p ^ j ≤ X * r := Nat.mul_le_mul_left X (Nat.le_of_dvd hr0 hdvd_r)
          have hq2 : 2 ≤ q := hq.two_le
          have hXr0 : 0 < X * r := by positivity
          nlinarith
        exact hdef _ (Nat.mem_properDivisors.mpr ⟨hdvd_n, hlt_n⟩)
      -- Now split on 2 * p ≤ P(X) - 6 vs 2 * p > P(X) - 6
      by_cases h2p : 2 * (p : ℤ) ≤ ∑ d ∈ X.properDivisors, (d : ℤ) - 6
      · have hcov_Xpa := subSum_proper_mul_prime_pow_small hX0 hp hp385 hcopXp h1X hcovX
          (by omega) hX_lt_2P hdef_pow h2p
        have hr'_lt : r' < r := by
          have hpa_ge : 2 ≤ p ^ a := by
            calc 2 ≤ p := hp.two_le
              _ = p ^ 1 := (pow_one p).symm
              _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha_pos
          nlinarith
        have h1155_Xpa : 1155 ∣ X * p ^ a := dvd_mul_of_dvd_left h1155X _
        have hcop1155_Xpa : Nat.Coprime 1155 (X * p ^ a / 1155) := by
          have hdiv_eq : X * p ^ a / 1155 = (X / 1155) * p ^ a :=
            (Nat.div_mul_right_comm h1155X _).symm
          rw [hdiv_eq]
          have hcop1155p : Nat.Coprime 1155 p := hcopXp.coprime_dvd_left h1155X
          exact hcop1155X.mul_right (hcop1155p.pow_right a)
        have hXpa_ge : 444675 ≤ X * p ^ a := by
          have : 1 ≤ p ^ a := Nat.one_le_pow _ _ hp.pos
          nlinarith
        have hPXpa_ge : (442365 : ℤ) ≤ ∑ d ∈ (X * p ^ a).properDivisors, (d : ℤ) := by
          have h := sum_properDivisors_ge_mul hX0 (by have := hp.pos; positivity : 0 < p ^ a)
          have h1 : (1 : ℤ) ≤ ((p ^ a : ℕ) : ℤ) := by
            have : 1 ≤ p ^ a := Nat.one_le_pow _ _ hp.pos
            exact_mod_cast this
          nlinarith
        have hr'385 : ∀ s ∈ r'.primeFactors, 385 ≤ s := by
          intro s hs
          apply hr385 s
          rw [Nat.mem_primeFactors] at hs ⊢
          exact ⟨hs.1, dvd_trans hs.2.1 (by rw [hr_eq]; exact dvd_mul_left _ _), hr0.ne'⟩
        have hcop_Xpa_r' : Nat.Coprime (X * p ^ a) r' :=
          (hcopXr.coprime_dvd_right (by rw [hr_eq]; exact dvd_mul_left _ _)).mul_left hcop_pa_r'
        have hmul_eq : X * r = X * p ^ a * r' := by rw [hr_eq]; ring
        rw [hmul_eq] at hcopq hltq hn_lt hab hdef ⊢
        exact ih r' hr'_lt (X * p ^ a) q hr'_pos (by have := hp.pos; positivity)
          h1155_Xpa hcop1155_Xpa hXpa_ge hPXpa_ge hr'385 hcop_Xpa_r' hq hcopq hltq hn_lt hab hdef hcov_Xpa
      · -- Case 2 * p > P(X) - 6 ≥ 442,359 => p ≥ 221,180.
        -- Then r MUST equal p (else r has ≥ 2 prime factors ≥ p, so X * p^2 * q ≤ X * r * q < 10^21, impossible!).
        have hp_big : 200000 ≤ p := by omega
        have hpltq : p < q := hltq p (Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_right hpr X, by positivity⟩)
        have hr_eq_p : r = p := by
          by_contra hne
          rcases hpr with ⟨t, ht⟩
          have ht1 : 1 < t := by
            rcases Nat.lt_trichotomy t 1 with h0 | rfl | h1
            · have : t = 0 := by omega
              subst this; simp at ht; omega
            · simp at ht; exact absurd ht hne
            · exact h1
          have htm_prime : t.minFac.Prime := Nat.minFac_prime (by omega)
          have htm_dvd : t.minFac ∣ r := dvd_trans (Nat.minFac_dvd t) (by rw [ht]; exact dvd_mul_left _ _)
          have htm_ge_p : p ≤ t.minFac := hmin _ (Nat.mem_primeFactors.mpr ⟨htm_prime, htm_dvd, hr0.ne'⟩)
          have ht_ge_p : p ≤ t := le_trans htm_ge_p (Nat.le_of_dvd (by omega) (Nat.minFac_dvd t))
          have hprod : 444675 * 200000 ^ 3 ≤ X * r * q := by
            have h1 : 200000 * 200000 ≤ r := by rw [ht]; nlinarith
            have h2 : 200000 ≤ q := by omega
            have hXr : 444675 * (200000 * 200000) ≤ X * r := Nat.mul_le_mul hX_ge h1
            have hXrq : 444675 * (200000 * 200000) * 200000 ≤ X * r * q := Nat.mul_le_mul hXr h2
            linarith
          norm_num at hprod
          omega
        rw [hr_eq_p] at hcopq hab ⊢
        -- Now b = X * p, n = X * p * q is abundant!
        have hab' := (abundant_iff_two_mul_lt_sigma (by have := hp.pos; have := hq.pos; positivity)).mp hab
        rw [isMultiplicative_sigma.map_mul_of_coprime hcopq, sigma_prime_val hq,
            isMultiplicative_sigma.map_mul_of_coprime hcopXp, sigma_prime_val hp] at hab'
        have hdefX : X.Deficient := by
          have := hdef_pow 0 (Nat.zero_le a)
          simpa using this
        have h6 : (6 : ℤ) ≤ 2 * (X : ℤ) - (sigma 1 X : ℤ) := by
          have h := two_mul_sub_sigma_ge_six_cop hcop1155X hXm0 (by rwa [← hX_eq])
          rwa [← hX_eq] at h
        have hab_z : 2 * (X : ℤ) * (p : ℤ) * (q : ℤ) <
            (sigma 1 X : ℤ) * ((p : ℤ) + 1) * ((q : ℤ) + 1) := by
          have h' : (2 * (X * p * q) : ℤ) < ((sigma 1 X * (p + 1) * (q + 1) : ℕ) : ℤ) := by
            exact_mod_cast hab'
          push_cast at h'; linarith only [h']
        have h3p : 3 * (p : ℤ) < (sigma 1 X : ℤ) := by
          have hppos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
          have hqpos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq.pos
          have hpq : (p : ℤ) < (q : ℤ) := by exact_mod_cast hpltq
          have hsig0 : (0 : ℤ) ≤ (sigma 1 X : ℤ) := Nat.cast_nonneg _
          have hmul : 6 * ((p : ℤ) * (q : ℤ)) ≤ (2 * (X : ℤ) - (sigma 1 X : ℤ)) * ((p : ℤ) * (q : ℤ)) :=
            mul_le_mul_of_nonneg_right h6 (by positivity)
          have h1 : 6 * (p : ℤ) * (q : ℤ) < (sigma 1 X : ℤ) * ((p : ℤ) + (q : ℤ) + 1) := by
            nlinarith only [hab_z, hmul]
          have h2 : (sigma 1 X : ℤ) * ((p : ℤ) + (q : ℤ) + 1) ≤ (sigma 1 X : ℤ) * (2 * (q : ℤ)) :=
            mul_le_mul_of_nonneg_left (by omega) hsig0
          have h3 : 6 * (p : ℤ) * (q : ℤ) < 2 * (sigma 1 X : ℤ) * (q : ℤ) := by linarith only [h1, h2]
          nlinarith only [h3, hqpos]
        have hSP := sum_properDivisors_add_self hX0
        have hdefX_z : (sigma 1 X : ℤ) < 2 * (X : ℤ) := by
          exact_mod_cast (deficient_iff_sigma_lt hX0).mp hdefX
        have hpz_big : (200000 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp_big
        have hle1 : ((p ^ (0 + 1) : ℕ) : ℤ) ≤ ∑ d ∈ X.properDivisors, (d : ℤ) - 6 := by
          simp only [zero_add, pow_one]
          linarith only [h3p, hPX_1149, hdefX_z, hPX_ge]
        have hle2 : 2 * ((p ^ (0 + 1) : ℕ) : ℤ) ≤ (sigma 1 X : ℤ) - 6 := by
          simp only [zero_add, pow_one]
          linarith only [h3p, hpz_big]
        have hgapX : (X : ℤ) - ∑ d ∈ X.properDivisors, (d : ℤ) + 6 ≤ ((p ^ (0 + 1) : ℕ) : ℤ) ∨
            2 * ((p ^ (0 + 1) : ℕ) : ℤ) ≤ ∑ d ∈ X.properDivisors, (d : ℤ) - 6 := by
          left; simp only [zero_add, pow_one]; linarith only [h2p, hPX_1149, hPX_ge]
        have hsym : (X : ℤ) - ∑ d ∈ X.properDivisors, (d : ℤ) + 6 ≤
            (∑ d ∈ X.properDivisors, (d : ℤ) - 6) * ((p ^ (0 + 1) : ℕ) : ℤ) := by
          simp only [zero_add, pow_one]; nlinarith only [hPX_1149, hPX_ge, hpz_big]
        exact subSum_proper_mul_prime_step (X := X) (X₀ := X) (p := p) (k := 0)
          (by simp) hX0 hp hcopXp h1X hcovX hcovX (by omega) (by omega) (by omega)
          hle1 hle2 hgapX hsym

/-- Case 2: `m > 1` and smallest prime `p₁ ∣ m` satisfies `p₁ ≤ 1143`. -/
private lemma case_p1_le_1143 {m q : ℕ}
    (hm1 : 1 < m) (hcop1155 : Nat.Coprime 1155 m)
    (hp1_le : m.minFac ≤ 1143)
    (hq : q.Prime) (hcopq : (1155 * m).Coprime q)
    (hltq : ∀ p ∈ (1155 * m).primeFactors, p < q)
    (hn_lt : 1155 * m * q < 10 ^ 21)
    (hab : (1155 * m * q).Abundant)
    (hdef : ∀ d ∈ (1155 * m * q).properDivisors, d.Deficient)
    (hE30 : 30 ≤ (sigma 1 (1155 * m * q) : ℤ) - 2 * ((1155 * m * q : ℕ) : ℤ))
    (hcert : ∀ L g : ℤ, 1 ≤ L → 1 ≤ g →
      (2 * g + 1) * (2 * L + 8 * g + 8) ≤ ∑ d ∈ (1155 * m).properDivisors, (d : ℤ) →
      2 ≤ ((1155 * m : ℕ) : ℤ) - ∑ d ∈ (1155 * m).properDivisors, (d : ℤ) →
      (∀ y : ℤ, L ≤ y → y ≤ (∑ d ∈ (1155 * m).properDivisors, (d : ℤ)) - L →
        SubSum (1155 * m).properDivisors y) →
      (∀ k : ℤ, 0 ≤ k → k < ∑ d ∈ (1155 * m).properDivisors, (d : ℤ) →
        ∃ i : ℤ, SubSum (1155 * m).properDivisors i ∧ k - g < i ∧ i ≤ k) →
      ((sigma 1 (1155 * m * q) : ℤ) - 2 * ((1155 * m * q : ℕ) : ℤ)) < L ∧
        (Nat.gcd (sigma 1 (1155 * m)) (2 * (1155 * m)) : ℤ) < L) :
    False := by
  have hm0 : 0 < m := by omega
  have hdef_b : (1155 * m).Deficient :=
    hdef (1155 * m) (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, by have := hq.two_le; nlinarith⟩)
  set p₁ := m.minFac
  have hp₁ : p₁.Prime := Nat.minFac_prime (by omega)
  have hp₁m : p₁ ∣ m := Nat.minFac_dvd m
  have hp₁_ge : 385 ≤ p₁ := prime_ge_385_of_1155_deficient hcop1155 hm0 hdef_b hp₁ hp₁m
  set a := m.factorization p₁
  have ha_pos : 0 < a := (Nat.Prime.dvd_iff_one_le_factorization hp₁ hm0.ne').mp hp₁m
  rcases Nat.ordProj_dvd m p₁ with ⟨r, hm_eq⟩
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · simp at hm_eq; omega
    · exact h
  have hnotp₁_r : ¬ p₁ ∣ r := by
    intro h
    have hpa1 : p₁ ^ (a + 1) ∣ m := by
      rcases h with ⟨t, rfl⟩; exact ⟨t, by rw [hm_eq, pow_succ]; ring⟩
    have hv := (Nat.Prime.pow_dvd_iff_le_factorization hp₁ hm0.ne').mp hpa1
    omega
  have hcop_p1a_r : Nat.Coprime (p₁ ^ a) r :=
    (hp₁.coprime_iff_not_dvd.mpr hnotp₁_r).pow_left a
  have hcop1155_p1a : Nat.Coprime 1155 (p₁ ^ a) :=
    hcop1155.coprime_dvd_right (by rw [hm_eq]; exact dvd_mul_right _ _)
  have hcop1155_r : Nat.Coprime 1155 r :=
    hcop1155.coprime_dvd_right (by rw [hm_eq]; exact dvd_mul_left _ _)
  have hdef_p1j : ∀ j ≤ a, (1155 * p₁ ^ j).Deficient := by
    intro j hj
    have hdvd_m : p₁ ^ j ∣ m := dvd_trans (Nat.pow_dvd_pow p₁ hj) ⟨r, hm_eq⟩
    have hdvd_n : 1155 * p₁ ^ j ∣ 1155 * m * q :=
      dvd_mul_of_dvd_left (mul_dvd_mul_left 1155 hdvd_m) q
    have hlt_n : 1155 * p₁ ^ j < 1155 * m * q := by
      have hle_m : p₁ ^ j ≤ m := Nat.le_of_dvd hm0 hdvd_m
      have hq2 : 2 ≤ q := hq.two_le
      nlinarith
    exact hdef _ (Nat.mem_properDivisors.mpr ⟨hdvd_n, hlt_n⟩)
  have hcov_X := subSum_1155_mul_p1_pow hp₁ hp₁_ge hp1_le hdef_p1j
  set X := 1155 * p₁ ^ a
  have hX0 : 0 < X := by have := hp₁.pos; positivity
  have hp1a_ge : 385 ≤ p₁ ^ a := by
    calc 385 ≤ p₁ := hp₁_ge
      _ = p₁ ^ 1 := (pow_one p₁).symm
      _ ≤ p₁ ^ a := Nat.pow_le_pow_right hp₁.pos ha_pos
  have hX_ge : 444675 ≤ X := by dsimp [X]; nlinarith
  have hPX_ge : (442365 : ℤ) ≤ ∑ d ∈ X.properDivisors, (d : ℤ) := by
    have h := sum_properDivisors_ge_mul (a := 1155) (b := p₁ ^ a) (by norm_num) (by have := hp₁.pos; positivity)
    rw [sum_properDivisors_1155] at h
    have hp1a_z : (385 : ℤ) ≤ ((p₁ ^ a : ℕ) : ℤ) := by exact_mod_cast hp1a_ge
    nlinarith
  have hr385 : ∀ p ∈ r.primeFactors, 385 ≤ p := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    exact prime_ge_385_of_1155_deficient hcop1155 hm0 hdef_b hp.1
      (dvd_trans hp.2.1 (by rw [hm_eq]; exact dvd_mul_left _ _))
  have hcopXr : Nat.Coprime X r := hcop1155_r.mul_left hcop_p1a_r
  have hb_eq : 1155 * m = X * r := by dsimp [X]; rw [hm_eq]; ring
  have hcov_b : ∀ y : ℤ, 3 ≤ y → y ≤ (∑ d ∈ (1155 * m).properDivisors, (d : ℤ)) - 3 →
      SubSum (1155 * m).properDivisors y := by
    rw [hb_eq] at hcopq hltq hn_lt hab hdef ⊢
    exact subSum_proper_lift_from_X r X q hr0 hX0
      (dvd_mul_right 1155 _)
      (by rw [Nat.mul_div_cancel_left _ (by norm_num)]; exact hcop1155_p1a)
      hX_ge hPX_ge hr385 hcopXr hq hcopq hltq hn_lt hab hdef hcov_X
  have hPb_ge : (442365 : ℤ) ≤ ∑ d ∈ (1155 * m).properDivisors, (d : ℤ) := by
    rw [hb_eq]
    have h := sum_properDivisors_ge_mul hX0 hr0
    have hr1 : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr0
    nlinarith
  have h1b : 1 ∈ (1155 * m).properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, by omega⟩
  have hgap_b := subSum_gap_two_of_interval_three h1b (by omega) hcov_b
  have h6 := two_mul_sub_sigma_ge_six_cop hcop1155 hm0 hdef_b
  have hSP_b := sum_properDivisors_add_self (n := 1155 * m) (by positivity)
  have hres := hcert 30 2 (by norm_num) (by norm_num) (by omega) (by omega)
    (fun y h1 h2 => hcov_b y (by omega) (by omega)) hgap_b
  omega

/- ### Section 5a: Prime factor structure when all primes of `m` are `≥ 1144` -/

private lemma sigma_prime_pow_mul_pred_lt {p a : ℕ} (hp : p.Prime) :
    sigma 1 (p ^ a) * (p - 1) < p ^ (a + 1) := by
  rw [sigma_one_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hp0 := hp.pos
  induction a with
  | zero => simp; omega
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, pow_succ p (k + 1)]
    have hmul : p ^ (k + 1) * (p - 1) + p ^ (k + 1) = p ^ (k + 1) * p := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      have : p ^ (k + 1) ≤ p ^ (k + 1) * p := Nat.le_mul_of_pos_right _ hp.pos
      omega
    omega

private lemma sigma_mul_prod_pred_le :
    ∀ k : ℕ, 0 < k →
      sigma 1 k * (∏ p ∈ k.primeFactors, (p - 1)) ≤ k * (∏ p ∈ k.primeFactors, p) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk0
    by_cases hk1 : k = 1
    · subst hk1; simp
    · set p := k.minFac
      have hp : p.Prime := Nat.minFac_prime hk1
      have hpk : p ∣ k := Nat.minFac_dvd k
      set a := k.factorization p
      have ha : 0 < a := (Nat.Prime.dvd_iff_one_le_factorization hp hk0.ne').mp hpk
      rcases Nat.ordProj_dvd k p with ⟨r, hk_eq⟩
      have hr0 : 0 < r := by
        rcases Nat.eq_zero_or_pos r with rfl | h
        · simp at hk_eq; omega
        · exact h
      have hnotp : ¬ p ∣ r := by
        intro h
        have hpa1 : p ^ (a + 1) ∣ k := by
          rcases h with ⟨t, rfl⟩; exact ⟨t, by rw [hk_eq, pow_succ]; ring⟩
        have hv := (Nat.Prime.pow_dvd_iff_le_factorization hp hk0.ne').mp hpa1
        omega
      have hcop : Nat.Coprime (p ^ a) r := (hp.coprime_iff_not_dvd.mpr hnotp).pow_left a
      have hr_lt : r < k := by
        have hpa2 : 2 ≤ p ^ a := le_trans hp.two_le (by
          calc p = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha)
        nlinarith
      have ihr := ih r hr_lt hr0
      have hpf : k.primeFactors = insert p r.primeFactors := by
        rw [hk_eq, Nat.primeFactors_mul (by have := hp.pos; positivity) hr0.ne',
            Nat.primeFactors_pow p ha.ne', hp.primeFactors]
        simp
      have hp_not_r : p ∉ r.primeFactors := by
        rw [Nat.mem_primeFactors]; intro ⟨_, h, _⟩; exact hnotp h
      rw [hk_eq, isMultiplicative_sigma.map_mul_of_coprime hcop, ← hk_eq, hpf,
          prod_insert hp_not_r, prod_insert hp_not_r]
      have hstep : sigma 1 (p ^ a) * (p - 1) ≤ p ^ a * p := by
        have := sigma_prime_pow_mul_pred_lt (a := a) hp
        rw [pow_succ] at this; omega
      calc sigma 1 (p ^ a) * sigma 1 r * ((p - 1) * ∏ x ∈ r.primeFactors, (x - 1))
          = (sigma 1 (p ^ a) * (p - 1)) * (sigma 1 r * ∏ x ∈ r.primeFactors, (x - 1)) := by ring
        _ ≤ (p ^ a * p) * (r * ∏ x ∈ r.primeFactors, x) := Nat.mul_le_mul hstep ihr
        _ = p ^ a * r * (p * ∏ x ∈ r.primeFactors, x) := by ring
        _ = k * (p * ∏ x ∈ r.primeFactors, x) := by rw [← hk_eq]

private lemma prime_ge_1151_of_ge_1144 {p : ℕ} (hp : p.Prime) (h : 1144 ≤ p) : 1151 ≤ p := by
  by_contra hlt
  have : p ≤ 1150 := by omega
  interval_cases p <;> norm_num at hp

private lemma prime_ge_1153_of_gt_1151 {p : ℕ} (hp : p.Prime) (h : 1151 < p) : 1153 ≤ p := by
  by_contra hlt
  have : p = 1152 := by omega
  subst this; norm_num at hp

private lemma prime_ge_1163_of_gt_1153 {p : ℕ} (hp : p.Prime) (h : 1153 < p) : 1163 ≤ p := by
  by_contra hlt
  have : p ≤ 1162 := by omega
  interval_cases p <;> norm_num at hp

private lemma prod_ratio_bound_of_ge {S : Finset ℕ} {B : ℕ} (hB : 1 < B)
    (hge : ∀ p ∈ S, B ≤ p) :
    (∏ p ∈ S, p) * (B - 1) ^ S.card ≤ (∏ p ∈ S, (p - 1)) * B ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, card_insert_of_notMem ha, pow_succ, pow_succ]
    have haB : B ≤ a := hge a (mem_insert_self a s)
    have hstep : a * (B - 1) ≤ (a - 1) * B := by
      have ha1 : 1 ≤ a := by omega
      have hB1 : 1 ≤ B := by omega
      zify [ha1, hB1]
      nlinarith
    have ihs := ih (fun p hp => hge p (mem_insert_of_mem hp))
    calc a * (∏ x ∈ s, x) * ((B - 1) ^ s.card * (B - 1))
        = (a * (B - 1)) * ((∏ x ∈ s, x) * (B - 1) ^ s.card) := by ring
      _ ≤ ((a - 1) * B) * ((∏ x ∈ s, (x - 1)) * B ^ s.card) := Nat.mul_le_mul hstep ihs
      _ = (a - 1) * (∏ x ∈ s, (x - 1)) * (B ^ s.card * B) := by ring

/-- Monotonicity of `p / (p - 1)`: if `1 < a ≤ b`, then `b * (a - 1) ≤ (b - 1) * a`. -/
private lemma mul_pred_le_pred_mul {a b : ℕ} (ha : 1 < a) (hab : a ≤ b) :
    b * (a - 1) ≤ (b - 1) * a := by
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  zify [ha1, hb1]
  nlinarith

private lemma derive_p123_bounds (p₁ p₂ p₃ : ℕ) (_hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (_hp₃ : p₃.Prime)
    (h1151 : 1151 ≤ p₁) (h12 : p₁ < p₂) (h23 : p₂ < p₃)
    (hineq : 385 * (p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 3 < 384 * p₁ * p₂ * p₃ ^ 3) :
    p₁ ≤ 1922 ∧ p₂ ≤ 2310 ∧ p₃ ≤ 3473 := by
  have hp₂_1153 : 1153 ≤ p₂ := prime_ge_1153_of_gt_1151 hp₂ (by omega)
  have hbound_p1 : p₁ ≤ 1922 := by
    by_contra hgt
    have h1 : p₁ * 1922 ≤ (p₁ - 1) * 1923 := mul_pred_le_pred_mul (a := 1923) (by norm_num) (by omega)
    have h2 : p₂ * 1922 ≤ (p₂ - 1) * 1923 := mul_pred_le_pred_mul (a := 1923) (by norm_num) (by omega)
    have h3 : p₃ * 1922 ≤ (p₃ - 1) * 1923 := mul_pred_le_pred_mul (a := 1923) (by norm_num) (by omega)
    have h3p : p₃ ^ 3 * 1922 ^ 3 ≤ (p₃ - 1) ^ 3 * 1923 ^ 3 := by
      calc p₃ ^ 3 * 1922 ^ 3 = (p₃ * 1922) ^ 3 := by ring
        _ ≤ ((p₃ - 1) * 1923) ^ 3 := Nat.pow_le_pow_left h3 3
        _ = (p₃ - 1) ^ 3 * 1923 ^ 3 := by ring
    have hprod : p₁ * p₂ * p₃ ^ 3 * 1922 ^ 5 ≤ (p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 3 * 1923 ^ 5 := by
      calc p₁ * p₂ * p₃ ^ 3 * 1922 ^ 5
          = (p₁ * 1922) * (p₂ * 1922) * (p₃ ^ 3 * 1922 ^ 3) := by ring
        _ ≤ ((p₁ - 1) * 1923) * ((p₂ - 1) * 1923) * ((p₃ - 1) ^ 3 * 1923 ^ 3) :=
            Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3p
        _ = (p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 3 * 1923 ^ 5 := by ring
    have hnum : 384 * 1923 ^ 5 ≤ 385 * 1922 ^ 5 := by norm_num
    have hA : 385 * (p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 3 * 1922 ^ 5 <
        384 * (p₁ * p₂ * p₃ ^ 3 * 1922 ^ 5) := by
      have := Nat.mul_lt_mul_of_pos_right hineq (by norm_num : 0 < 1922 ^ 5)
      linarith only [this]
    have hB : 384 * (p₁ * p₂ * p₃ ^ 3 * 1922 ^ 5) ≤
        384 * ((p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 3 * 1923 ^ 5) :=
      Nat.mul_le_mul_left 384 hprod
    have hC : 384 * ((p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 3 * 1923 ^ 5) ≤
        385 * (p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 3 * 1922 ^ 5 := by
      calc 384 * ((p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 3 * 1923 ^ 5)
          = ((p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 3) * (384 * 1923 ^ 5) := by ring
        _ ≤ ((p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 3) * (385 * 1922 ^ 5) := Nat.mul_le_mul_left _ hnum
        _ = 385 * (p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 3 * 1922 ^ 5 := by ring
    omega
  have hbound_p2 : p₂ ≤ 2310 := by
    by_contra hgt
    have h1 : p₁ * 1150 ≤ (p₁ - 1) * 1151 := mul_pred_le_pred_mul (by norm_num) h1151
    have h2 : p₂ * 2310 ≤ (p₂ - 1) * 2311 := mul_pred_le_pred_mul (a := 2311) (by norm_num) (by omega)
    have h3 : p₃ * 2310 ≤ (p₃ - 1) * 2311 := mul_pred_le_pred_mul (a := 2311) (by norm_num) (by omega)
    have h3p : p₃ ^ 3 * 2310 ^ 3 ≤ (p₃ - 1) ^ 3 * 2311 ^ 3 := by
      calc p₃ ^ 3 * 2310 ^ 3 = (p₃ * 2310) ^ 3 := by ring
        _ ≤ ((p₃ - 1) * 2311) ^ 3 := Nat.pow_le_pow_left h3 3
        _ = (p₃ - 1) ^ 3 * 2311 ^ 3 := by ring
    have hprod : p₁ * p₂ * p₃ ^ 3 * (1150 * 2310 ^ 4) ≤
        (p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 3 * (1151 * 2311 ^ 4) := by
      calc p₁ * p₂ * p₃ ^ 3 * (1150 * 2310 ^ 4)
          = (p₁ * 1150) * (p₂ * 2310) * (p₃ ^ 3 * 2310 ^ 3) := by ring
        _ ≤ ((p₁ - 1) * 1151) * ((p₂ - 1) * 2311) * ((p₃ - 1) ^ 3 * 2311 ^ 3) :=
            Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3p
        _ = (p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 3 * (1151 * 2311 ^ 4) := by ring
    have hnum : 384 * (1151 * 2311 ^ 4) ≤ 385 * (1150 * 2310 ^ 4) := by norm_num
    have hA : 385 * (p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 3 * (1150 * 2310 ^ 4) <
        384 * (p₁ * p₂ * p₃ ^ 3 * (1150 * 2310 ^ 4)) := by
      have := Nat.mul_lt_mul_of_pos_right hineq (by norm_num : 0 < (1150 * 2310 ^ 4))
      linarith only [this]
    have hB : 384 * (p₁ * p₂ * p₃ ^ 3 * (1150 * 2310 ^ 4)) ≤
        384 * ((p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 3 * (1151 * 2311 ^ 4)) :=
      Nat.mul_le_mul_left 384 hprod
    have hC : 384 * ((p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 3 * (1151 * 2311 ^ 4)) ≤
        385 * (p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 3 * (1150 * 2310 ^ 4) := by
      calc 384 * ((p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 3 * (1151 * 2311 ^ 4))
          = ((p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 3) * (384 * (1151 * 2311 ^ 4)) := by ring
        _ ≤ ((p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 3) * (385 * (1150 * 2310 ^ 4)) := Nat.mul_le_mul_left _ hnum
        _ = 385 * (p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 3 * (1150 * 2310 ^ 4) := by ring
    omega
  have hbound_p3 : p₃ ≤ 3473 := by
    by_contra hgt
    have h1 : p₁ * 1150 ≤ (p₁ - 1) * 1151 := mul_pred_le_pred_mul (by norm_num) h1151
    have h2 : p₂ * 1152 ≤ (p₂ - 1) * 1153 := mul_pred_le_pred_mul (by norm_num) hp₂_1153
    have h3 : p₃ * 3473 ≤ (p₃ - 1) * 3474 := mul_pred_le_pred_mul (a := 3474) (by norm_num) (by omega)
    have h3p : p₃ ^ 3 * 3473 ^ 3 ≤ (p₃ - 1) ^ 3 * 3474 ^ 3 := by
      calc p₃ ^ 3 * 3473 ^ 3 = (p₃ * 3473) ^ 3 := by ring
        _ ≤ ((p₃ - 1) * 3474) ^ 3 := Nat.pow_le_pow_left h3 3
        _ = (p₃ - 1) ^ 3 * 3474 ^ 3 := by ring
    have hprod : p₁ * p₂ * p₃ ^ 3 * (1150 * 1152 * 3473 ^ 3) ≤
        (p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 3 * (1151 * 1153 * 3474 ^ 3) := by
      calc p₁ * p₂ * p₃ ^ 3 * (1150 * 1152 * 3473 ^ 3)
          = (p₁ * 1150) * (p₂ * 1152) * (p₃ ^ 3 * 3473 ^ 3) := by ring
        _ ≤ ((p₁ - 1) * 1151) * ((p₂ - 1) * 1153) * ((p₃ - 1) ^ 3 * 3474 ^ 3) :=
            Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3p
        _ = (p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 3 * (1151 * 1153 * 3474 ^ 3) := by ring
    have hnum : 384 * (1151 * 1153 * 3474 ^ 3) ≤ 385 * (1150 * 1152 * 3473 ^ 3) := by norm_num
    have hA : 385 * (p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 3 * (1150 * 1152 * 3473 ^ 3) <
        384 * (p₁ * p₂ * p₃ ^ 3 * (1150 * 1152 * 3473 ^ 3)) := by
      have := Nat.mul_lt_mul_of_pos_right hineq (by norm_num : 0 < (1150 * 1152 * 3473 ^ 3))
      linarith only [this]
    have hB : 384 * (p₁ * p₂ * p₃ ^ 3 * (1150 * 1152 * 3473 ^ 3)) ≤
        384 * ((p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 3 * (1151 * 1153 * 3474 ^ 3)) :=
      Nat.mul_le_mul_left 384 hprod
    have hC : 384 * ((p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 3 * (1151 * 1153 * 3474 ^ 3)) ≤
        385 * (p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 3 * (1150 * 1152 * 3473 ^ 3) := by
      calc 384 * ((p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 3 * (1151 * 1153 * 3474 ^ 3))
          = ((p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 3) * (384 * (1151 * 1153 * 3474 ^ 3)) := by ring
        _ ≤ ((p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 3) * (385 * (1150 * 1152 * 3473 ^ 3)) := Nat.mul_le_mul_left _ hnum
        _ = 385 * (p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 3 * (1150 * 1152 * 3473 ^ 3) := by ring
    omega
  exact ⟨hbound_p1, hbound_p2, hbound_p3⟩

/-- When all primes of `m` are `≥ 1144`, `m` has at least 3 distinct primes `1151 ≤ p₁ < p₂ < p₃ < q`
with `p₁ ≤ 1922`, `p₂ ≤ 2310`, `p₃ ≤ 3473`, and `m = p₁ * p₂ * p₃ * r` where either
`r ∈ {1, p₁, p₂, p₃}` (4-prime case) or `r` is a prime with `p₃ < r < q` (5-prime case),
together with the exact abundance ratio bound. -/
private lemma structure_p1_ge_1144 {m q : ℕ}
    (hm1 : 1 < m) (hcop1155 : Nat.Coprime 1155 m)
    (hp1_ge : 1144 ≤ m.minFac)
    (hq : q.Prime) (hcopq : (1155 * m).Coprime q)
    (hltq : ∀ p ∈ (1155 * m).primeFactors, p < q)
    (hn_lt : 1155 * m * q < 10 ^ 21)
    (hab : (1155 * m * q).Abundant) :
    ∃ p₁ p₂ p₃ r : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
      1151 ≤ p₁ ∧ p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < q ∧
      p₁ ≤ 1922 ∧ p₂ ≤ 2310 ∧ p₃ ≤ 3473 ∧
      m = p₁ * p₂ * p₃ * r ∧
      (((r = 1 ∨ r = p₁ ∨ r = p₂ ∨ r = p₃) ∧
          385 * (p₁ - 1) * (p₂ - 1) * (p₃ - 1) * (q - 1) < 384 * p₁ * p₂ * p₃ * q) ∨
       (r.Prime ∧ p₃ < r ∧ r < q ∧
          385 * (p₁ - 1) * (p₂ - 1) * (p₃ - 1) * (r - 1) * (q - 1) <
            384 * p₁ * p₂ * p₃ * r * q)) := by
  have hm0 : 0 < m := by omega
  have hq0 : 0 < q := hq.pos
  have hmq0 : 0 < m * q := by positivity
  have hcop_mq : Nat.Coprime 1155 (m * q) :=
    hcop1155.mul_right (hcopq.coprime_dvd_left (dvd_mul_right 1155 m))
  have hall_ge : ∀ p ∈ (m * q).primeFactors, 1151 ≤ p := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    have hpm : p ∣ m ∨ p ∣ q := hp.1.dvd_mul.mp hp.2.1
    rcases hpm with h | h
    · have hle : m.minFac ≤ p := Nat.minFac_le_of_dvd hp.1.two_le h
      exact prime_ge_1151_of_ge_1144 hp.1 (by omega)
    · have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp.1 hq).mp h
      rw [hpq]
      have hminp : m.minFac.Prime := Nat.minFac_prime (by omega)
      have hmin_lt : m.minFac < q :=
        hltq m.minFac (Nat.mem_primeFactors.mpr ⟨hminp, dvd_mul_of_dvd_right (Nat.minFac_dvd m) 1155, by positivity⟩)
      exact prime_ge_1151_of_ge_1144 hq (by omega)
  have hlen5 : (m * q).primeFactorsList.length ≤ 5 := by
    by_contra hgt
    have h6 : 6 ≤ (m * q).primeFactorsList.length := by omega
    have hprod_ge : 1144 ^ (m * q).primeFactorsList.length ≤ (m * q).primeFactorsList.prod := by
      have : ∀ l : List ℕ, (∀ x ∈ l, 1144 ≤ x) → 1144 ^ l.length ≤ l.prod := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t iht =>
          simp only [List.length_cons, pow_succ', List.prod_cons]
          exact Nat.mul_le_mul (hl a (by simp)) (iht (fun x hx => hl x (by simp [hx])))
      apply this
      intro x hx
      have hxpf : x ∈ (m * q).primeFactors := Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactorsList hx, Nat.dvd_of_mem_primeFactorsList hx, hmq0.ne'⟩
      have := hall_ge x hxpf; omega
    rw [Nat.prod_primeFactorsList hmq0.ne'] at hprod_ge
    have hpow : 1144 ^ 6 ≤ 1144 ^ (m * q).primeFactorsList.length := Nat.pow_le_pow_right (by norm_num) h6
    have hbig : 1155 * 1144 ^ 6 ≤ 1155 * m * q := by
      calc 1155 * 1144 ^ 6 ≤ 1155 * (m * q) := Nat.mul_le_mul_left 1155 (le_trans hpow hprod_ge)
        _ = 1155 * m * q := by ring
    norm_num at hbig
    omega
  have hab_prod : 385 * (∏ p ∈ (m * q).primeFactors, (p - 1)) <
      384 * (∏ p ∈ (m * q).primeFactors, p) := by
    have hab' := (abundant_iff_two_mul_lt_sigma (by positivity)).mp hab
    have heq : 1155 * m * q = 1155 * (m * q) := by ring
    rw [heq, isMultiplicative_sigma.map_mul_of_coprime hcop_mq, sigma_1155] at hab'
    have h1 : 385 * (m * q) < 384 * sigma 1 (m * q) := by omega
    have h2 := sigma_mul_prod_pred_le (m * q) hmq0
    have h3 : 385 * (m * q) * (∏ p ∈ (m * q).primeFactors, (p - 1)) <
        384 * (sigma 1 (m * q) * (∏ p ∈ (m * q).primeFactors, (p - 1))) := by
      have hpos : 0 < ∏ p ∈ (m * q).primeFactors, (p - 1) :=
        Finset.prod_pos (fun p hp => by have := hall_ge p hp; omega)
      nlinarith
    have h4 : 384 * (sigma 1 (m * q) * (∏ p ∈ (m * q).primeFactors, (p - 1))) ≤
        384 * ((m * q) * (∏ p ∈ (m * q).primeFactors, p)) := Nat.mul_le_mul_left 384 h2
    have h5 : 385 * (m * q) * (∏ p ∈ (m * q).primeFactors, (p - 1)) <
        384 * ((m * q) * (∏ p ∈ (m * q).primeFactors, p)) := lt_of_lt_of_le h3 h4
    nlinarith
  set L := (m * q).primeFactors.sort (· ≤ ·)
  have hL_nodup : L.Nodup := Finset.sort_nodup _ _
  have hL_sorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hL_strict : L.Pairwise (· < ·) :=
    (hL_sorted.and hL_nodup).imp fun h => lt_of_le_of_ne h.1 h.2
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ (m * q).primeFactors := fun x => Finset.mem_sort _
  have hL_toFinset : L.toFinset = (m * q).primeFactors := by
    ext x; simp [hL_mem]
  have hL_len_eq : L.length = (m * q).primeFactors.card := Finset.length_sort _
  have hL_len_le : L.length ≤ 5 := by
    rw [hL_len_eq, ← Nat.toFinset_factors (m * q)]
    exact le_trans (List.toFinset_card_le _) hlen5
  have hL_prod : ∏ p ∈ (m * q).primeFactors, p = L.prod := by
    rw [← hL_toFinset, List.prod_toFinset _ hL_nodup]; simp
  have hL_prod_pred : ∏ p ∈ (m * q).primeFactors, (p - 1) = (L.map (· - 1)).prod := by
    rw [← hL_toFinset, List.prod_toFinset _ hL_nodup]
  have hab_L : 385 * (L.map (· - 1)).prod < 384 * L.prod := by
    rwa [← hL_prod, ← hL_prod_pred]
  have hq_mem : q ∈ L := (hL_mem q).mpr (Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_left q m, hmq0.ne'⟩)
  have hle_q : ∀ x ∈ L, x ≤ q := by
    intro x hx
    rw [hL_mem, Nat.mem_primeFactors] at hx
    rcases hx.1.dvd_mul.mp hx.2.1 with hxm | hxq
    · have : x < q := hltq x (Nat.mem_primeFactors.mpr ⟨hx.1, dvd_mul_of_dvd_right hxm 1155, by positivity⟩)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hx.1 hq).mp hxq
      omega
  have hL_prime : ∀ x ∈ L, x.Prime := fun x hx => Nat.prime_of_mem_primeFactors ((hL_mem x).mp hx)
  have hL_len_ge : 4 ≤ L.length := by
    by_contra hlt
    match L with
    | [] =>
      simp at hab_L
    | [a] =>
      have ha : 1151 ≤ a := hall_ge a ((hL_mem a).mp (by simp))
      simp at hab_L; omega
    | [a, b] =>
      have ha : 1151 ≤ a := hall_ge a ((hL_mem a).mp (by simp))
      have hab' : a < b := by simp at hL_strict; exact hL_strict
      have h1 : a * 1150 ≤ (a - 1) * 1151 := mul_pred_le_pred_mul (by norm_num) ha
      have h2 : b * 1150 ≤ (b - 1) * 1151 := mul_pred_le_pred_mul (a := 1151) (by norm_num) (by omega)
      have hprod : a * b * (1150 * 1150) ≤ (a - 1) * (b - 1) * (1151 * 1151) := by
        calc a * b * (1150 * 1150) = (a * 1150) * (b * 1150) := by ring
          _ ≤ ((a - 1) * 1151) * ((b - 1) * 1151) := Nat.mul_le_mul h1 h2
          _ = (a - 1) * (b - 1) * (1151 * 1151) := by ring
      simp at hab_L
      nlinarith only [hab_L, hprod]
    | [a, b, c] =>
      have ha_p : a.Prime := hL_prime a (by simp)
      have hb_p : b.Prime := hL_prime b (by simp)
      have hc_p : c.Prime := hL_prime c (by simp)
      have ha : 1151 ≤ a := hall_ge a ((hL_mem a).mp (by simp))
      have hab' : a < b := by simp at hL_strict; exact hL_strict.1.1
      have hbc' : b < c := by simp at hL_strict; exact hL_strict.2
      have hb : 1153 ≤ b := prime_ge_1153_of_gt_1151 hb_p (by omega)
      have hc : 1163 ≤ c := prime_ge_1163_of_gt_1153 hc_p (by omega)
      have h1 : a * 1150 ≤ (a - 1) * 1151 := mul_pred_le_pred_mul (by norm_num) ha
      have h2 : b * 1152 ≤ (b - 1) * 1153 := mul_pred_le_pred_mul (by norm_num) hb
      have h3 : c * 1162 ≤ (c - 1) * 1163 := mul_pred_le_pred_mul (by norm_num) hc
      have hprod : a * b * c * (1150 * 1152 * 1162) ≤
          (a - 1) * (b - 1) * (c - 1) * (1151 * 1153 * 1163) := by
        calc a * b * c * (1150 * 1152 * 1162)
            = (a * 1150) * (b * 1152) * (c * 1162) := by ring
          _ ≤ ((a - 1) * 1151) * ((b - 1) * 1153) * ((c - 1) * 1163) :=
              Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
          _ = (a - 1) * (b - 1) * (c - 1) * (1151 * 1153 * 1163) := by ring
      simp at hab_L
      have hnum : 384 * (1151 * 1153 * 1163) ≤ 385 * (1150 * 1152 * 1162) := by norm_num
      have hhab : 385 * ((a - 1) * (b - 1) * (c - 1)) < 384 * (a * b * c) := by linarith only [hab_L]
      have hA : 385 * ((a - 1) * (b - 1) * (c - 1)) * (1150 * 1152 * 1162) <
          384 * (a * b * c * (1150 * 1152 * 1162)) := by
        have := Nat.mul_lt_mul_of_pos_right hhab (by norm_num : 0 < 1150 * 1152 * 1162)
        linarith only [this]
      have hB : 384 * (a * b * c * (1150 * 1152 * 1162)) ≤
          384 * ((a - 1) * (b - 1) * (c - 1) * (1151 * 1153 * 1163)) :=
        Nat.mul_le_mul_left 384 hprod
      have hC : 384 * ((a - 1) * (b - 1) * (c - 1) * (1151 * 1153 * 1163)) ≤
          385 * ((a - 1) * (b - 1) * (c - 1)) * (1150 * 1152 * 1162) := by
        calc 384 * ((a - 1) * (b - 1) * (c - 1) * (1151 * 1153 * 1163))
            = ((a - 1) * (b - 1) * (c - 1)) * (384 * (1151 * 1153 * 1163)) := by ring
          _ ≤ ((a - 1) * (b - 1) * (c - 1)) * (385 * (1150 * 1152 * 1162)) := Nat.mul_le_mul_left _ hnum
          _ = 385 * ((a - 1) * (b - 1) * (c - 1)) * (1150 * 1152 * 1162) := by ring
      omega
    | _ :: _ :: _ :: _ :: _ =>
      simp at hlt
  match L with
  | [p₁, p₂, p₃, p₄] =>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hL_strict
    have h12 : p₁ < p₂ := hL_strict.1.1
    have h23 : p₂ < p₃ := hL_strict.2.1.1
    have h34 : p₃ < p₄ := hL_strict.2.2.1
    have hp₁ : p₁.Prime := hL_prime p₁ (by simp)
    have hp₂ : p₂.Prime := hL_prime p₂ (by simp)
    have hp₃ : p₃.Prime := hL_prime p₃ (by simp)
    have h1151 : 1151 ≤ p₁ := hall_ge p₁ ((hL_mem p₁).mp (by simp))
    have hp₄_eq_q : p₄ = q := by
      have hle := hle_q p₄ (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_mem
      omega
    subst p₄
    have hab4 : 385 * (p₁ - 1) * (p₂ - 1) * (p₃ - 1) * (q - 1) < 384 * p₁ * p₂ * p₃ * q := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hab_L
      linarith only [hab_L]
    have hab3 : 385 * (p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 3 < 384 * p₁ * p₂ * p₃ ^ 3 := by
      have hq3 : q * (p₃ - 1) ≤ (q - 1) * p₃ := mul_pred_le_pred_mul (by omega) (by omega)
      have hL1 : 385 * (p₁ - 1) * (p₂ - 1) * (p₃ - 1) * (q * (p₃ - 1)) ≤
          385 * (p₁ - 1) * (p₂ - 1) * (p₃ - 1) * ((q - 1) * p₃) := Nat.mul_le_mul_left _ hq3
      have hL2 : 385 * (p₁ - 1) * (p₂ - 1) * (p₃ - 1) * (q - 1) * p₃ <
          384 * p₁ * p₂ * p₃ * q * p₃ := Nat.mul_lt_mul_of_pos_right hab4 hp₃.pos
      have hA : 385 * (p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 2 * q <
          384 * p₁ * p₂ * p₃ ^ 2 * q := by linarith only [hL1, hL2]
      have hB : 385 * (p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 2 < 384 * p₁ * p₂ * p₃ ^ 2 := by
        nlinarith only [hA, hq0]
      have hC : p₃ - 1 < p₃ := by omega
      have hpos1 : 0 < 385 * (p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 2 := by
        have : 0 < p₁ - 1 := by omega
        have : 0 < p₂ - 1 := by omega
        have : 0 < p₃ - 1 := by omega
        positivity
      nlinarith only [hB, hC, hpos1]
    obtain ⟨hb1, hb2, hb3⟩ := derive_p123_bounds p₁ p₂ p₃ hp₁ hp₂ hp₃ h1151 h12 h23 hab3
    have hdvd_m : ∀ x, x ∈ [p₁, p₂, p₃] → x ∣ m := by
      intro x hx
      have hxpf : x ∈ (m * q).primeFactors := (hL_mem x).mp (by simp at hx ⊢; tauto)
      rw [Nat.mem_primeFactors] at hxpf
      rcases hxpf.1.dvd_mul.mp hxpf.2.1 with h | h
      · exact h
      · have hxq := (Nat.prime_dvd_prime_iff_eq hxpf.1 hq).mp h
        simp at hx; omega
    have hcop12 : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr (by omega)
    have hcop13 : Nat.Coprime p₁ p₃ := (Nat.coprime_primes hp₁ hp₃).mpr (by omega)
    have hcop23 : Nat.Coprime p₂ p₃ := (Nat.coprime_primes hp₂ hp₃).mpr (by omega)
    have hp123m : p₁ * p₂ * p₃ ∣ m := by
      have h12m : p₁ * p₂ ∣ m := hcop12.mul_dvd_of_dvd_of_dvd (hdvd_m p₁ (by simp)) (hdvd_m p₂ (by simp))
      exact (hcop13.mul_left hcop23).mul_dvd_of_dvd_of_dvd h12m (hdvd_m p₃ (by simp))
    rcases hp123m with ⟨r, hm_eq⟩
    have hr0 : 0 < r := by
      rcases Nat.eq_zero_or_pos r with rfl | h
      · simp at hm_eq; omega
      · exact h
    have hr_len : r.primeFactorsList.length ≤ 1 := by
      have hmul_eq : m * q = (p₁ * p₂ * p₃ * q) * r := by rw [hm_eq]; ring
      have hperm := Nat.perm_primeFactorsList_mul (a := p₁ * p₂ * p₃ * q) (b := r)
        (by have := hp₁.pos; have := hp₂.pos; have := hp₃.pos; positivity) hr0.ne'
      rw [← hmul_eq] at hperm
      have hlen_sum := hperm.length_eq
      rw [List.length_append] at hlen_sum
      have hlen4 : (p₁ * p₂ * p₃ * q).primeFactorsList.length = 4 := by
        have hA := Nat.perm_primeFactorsList_mul (a := p₁) (b := p₂) hp₁.ne_zero hp₂.ne_zero
        have hB := Nat.perm_primeFactorsList_mul (a := p₁ * p₂) (b := p₃)
          (mul_ne_zero hp₁.ne_zero hp₂.ne_zero) hp₃.ne_zero
        have hC := Nat.perm_primeFactorsList_mul (a := p₁ * p₂ * p₃) (b := q)
          (mul_ne_zero (mul_ne_zero hp₁.ne_zero hp₂.ne_zero) hp₃.ne_zero) hq.ne_zero
        rw [hC.length_eq, List.length_append, hB.length_eq, List.length_append,
            hA.length_eq, List.length_append, Nat.primeFactorsList_prime hp₁, Nat.primeFactorsList_prime hp₂,
            Nat.primeFactorsList_prime hp₃, Nat.primeFactorsList_prime hq]
        simp
      omega
    have hr_cases : r = 1 ∨ r = p₁ ∨ r = p₂ ∨ r = p₃ := by
      match hrf : r.primeFactorsList with
      | [] =>
        left
        have := Nat.prod_primeFactorsList hr0.ne'
        rw [hrf] at this; simpa using this.symm
      | [s] =>
        have hs_eq : r = s := by
          have := Nat.prod_primeFactorsList hr0.ne'
          rw [hrf] at this; simpa using this.symm
        have hs_p : s.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hrf]; simp)
        have hs_mem : s ∈ [p₁, p₂, p₃, q] := (hL_mem s).mpr (Nat.mem_primeFactors.mpr
          ⟨hs_p, ⟨p₁ * p₂ * p₃ * q, by rw [hm_eq, hs_eq]; ring⟩, hmq0.ne'⟩)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_mem
        have hs_ne_q : s ≠ q := by
          intro hsq
          have hqm : q ∣ m := ⟨p₁ * p₂ * p₃, by rw [hm_eq, hs_eq, hsq]; ring⟩
          have hq1155m : q ∣ 1155 * m := dvd_mul_of_dvd_right hqm 1155
          have := Nat.dvd_gcd hq1155m (dvd_refl q)
          rw [hcopq.gcd_eq_one] at this
          exact hq.not_dvd_one this
        rcases hs_mem with rfl | rfl | rfl | rfl
        · right; left; exact hs_eq
        · right; right; left; exact hs_eq
        · right; right; right; exact hs_eq
        · exact absurd rfl hs_ne_q
      | _ :: _ :: _ =>
        rw [hrf] at hr_len; simp at hr_len
    exact ⟨p₁, p₂, p₃, r, hp₁, hp₂, hp₃, h1151, h12, h23, h34, hb1, hb2, hb3,
      hm_eq, Or.inl ⟨hr_cases, hab4⟩⟩
  | [p₁, p₂, p₃, p₄, p₅] =>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hL_strict
    have h12 : p₁ < p₂ := hL_strict.1.1
    have h23 : p₂ < p₃ := hL_strict.2.1.1
    have h34 : p₃ < p₄ := hL_strict.2.2.1.1
    have h45 : p₄ < p₅ := hL_strict.2.2.2.1
    have hp₁ : p₁.Prime := hL_prime p₁ (by simp)
    have hp₂ : p₂.Prime := hL_prime p₂ (by simp)
    have hp₃ : p₃.Prime := hL_prime p₃ (by simp)
    have hp₄ : p₄.Prime := hL_prime p₄ (by simp)
    have h1151 : 1151 ≤ p₁ := hall_ge p₁ ((hL_mem p₁).mp (by simp))
    have hp₅_eq_q : p₅ = q := by
      have hle := hle_q p₅ (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_mem
      omega
    subst p₅
    have hab5 : 385 * (p₁ - 1) * (p₂ - 1) * (p₃ - 1) * (p₄ - 1) * (q - 1) <
        384 * p₁ * p₂ * p₃ * p₄ * q := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hab_L
      linarith only [hab_L]
    have hab3 : 385 * (p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 3 < 384 * p₁ * p₂ * p₃ ^ 3 := by
      have h4 : p₄ * (p₃ - 1) ≤ (p₄ - 1) * p₃ := mul_pred_le_pred_mul (by omega) (by omega)
      have h5 : q * (p₃ - 1) ≤ (q - 1) * p₃ := mul_pred_le_pred_mul (by omega) (by omega)
      have h45_mul : p₄ * q * (p₃ - 1) ^ 2 ≤ (p₄ - 1) * (q - 1) * p₃ ^ 2 := by
        calc p₄ * q * (p₃ - 1) ^ 2 = (p₄ * (p₃ - 1)) * (q * (p₃ - 1)) := by ring
          _ ≤ ((p₄ - 1) * p₃) * ((q - 1) * p₃) := Nat.mul_le_mul h4 h5
          _ = (p₄ - 1) * (q - 1) * p₃ ^ 2 := by ring
      have hL1 : 385 * (p₁ - 1) * (p₂ - 1) * (p₃ - 1) * (p₄ * q * (p₃ - 1) ^ 2) ≤
          385 * (p₁ - 1) * (p₂ - 1) * (p₃ - 1) * ((p₄ - 1) * (q - 1) * p₃ ^ 2) :=
        Nat.mul_le_mul_left _ h45_mul
      have hL2 : 385 * (p₁ - 1) * (p₂ - 1) * (p₃ - 1) * (p₄ - 1) * (q - 1) * p₃ ^ 2 <
          384 * p₁ * p₂ * p₃ * p₄ * q * p₃ ^ 2 :=
        Nat.mul_lt_mul_of_pos_right hab5 (by have := hp₃.pos; positivity)
      have hA : 385 * (p₁ - 1) * (p₂ - 1) * (p₃ - 1) ^ 3 * (p₄ * q) <
          384 * p₁ * p₂ * p₃ ^ 3 * (p₄ * q) := by linarith only [hL1, hL2]
      have hpos : 0 < p₄ * q := Nat.mul_pos hp₄.pos hq0
      nlinarith only [hA, hpos]
    obtain ⟨hb1, hb2, hb3⟩ := derive_p123_bounds p₁ p₂ p₃ hp₁ hp₂ hp₃ h1151 h12 h23 hab3
    have hdvd_m : ∀ x, x ∈ [p₁, p₂, p₃, p₄] → x ∣ m := by
      intro x hx
      have hxpf : x ∈ (m * q).primeFactors := (hL_mem x).mp (by simp at hx ⊢; tauto)
      rw [Nat.mem_primeFactors] at hxpf
      rcases hxpf.1.dvd_mul.mp hxpf.2.1 with h | h
      · exact h
      · have hxq := (Nat.prime_dvd_prime_iff_eq hxpf.1 hq).mp h
        simp at hx; omega
    have hcop12 : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr (by omega)
    have hcop13 : Nat.Coprime p₁ p₃ := (Nat.coprime_primes hp₁ hp₃).mpr (by omega)
    have hcop23 : Nat.Coprime p₂ p₃ := (Nat.coprime_primes hp₂ hp₃).mpr (by omega)
    have hcop14 : Nat.Coprime p₁ p₄ := (Nat.coprime_primes hp₁ hp₄).mpr (by omega)
    have hcop24 : Nat.Coprime p₂ p₄ := (Nat.coprime_primes hp₂ hp₄).mpr (by omega)
    have hcop34 : Nat.Coprime p₃ p₄ := (Nat.coprime_primes hp₃ hp₄).mpr (by omega)
    have hp1234m : p₁ * p₂ * p₃ * p₄ ∣ m := by
      have h12m : p₁ * p₂ ∣ m := hcop12.mul_dvd_of_dvd_of_dvd (hdvd_m p₁ (by simp)) (hdvd_m p₂ (by simp))
      have h123m : p₁ * p₂ * p₃ ∣ m := (hcop13.mul_left hcop23).mul_dvd_of_dvd_of_dvd h12m (hdvd_m p₃ (by simp))
      exact ((hcop14.mul_left hcop24).mul_left hcop34).mul_dvd_of_dvd_of_dvd h123m (hdvd_m p₄ (by simp))
    rcases hp1234m with ⟨t, hm_eq⟩
    have ht0 : 0 < t := by
      rcases Nat.eq_zero_or_pos t with rfl | h
      · simp at hm_eq; omega
      · exact h
    have ht1 : t = 1 := by
      have hmul_eq : m * q = (p₁ * p₂ * p₃ * p₄ * q) * t := by rw [hm_eq]; ring
      have hperm := Nat.perm_primeFactorsList_mul (a := p₁ * p₂ * p₃ * p₄ * q) (b := t)
        (by have := hp₁.pos; have := hp₂.pos; have := hp₃.pos; have := hp₄.pos; positivity) ht0.ne'
      rw [← hmul_eq] at hperm
      have hlen_sum := hperm.length_eq
      rw [List.length_append] at hlen_sum
      have hlen5' : (p₁ * p₂ * p₃ * p₄ * q).primeFactorsList.length = 5 := by
        have hA := Nat.perm_primeFactorsList_mul (a := p₁) (b := p₂) hp₁.ne_zero hp₂.ne_zero
        have hB := Nat.perm_primeFactorsList_mul (a := p₁ * p₂) (b := p₃)
          (mul_ne_zero hp₁.ne_zero hp₂.ne_zero) hp₃.ne_zero
        have hC := Nat.perm_primeFactorsList_mul (a := p₁ * p₂ * p₃) (b := p₄)
          (mul_ne_zero (mul_ne_zero hp₁.ne_zero hp₂.ne_zero) hp₃.ne_zero) hp₄.ne_zero
        have hD := Nat.perm_primeFactorsList_mul (a := p₁ * p₂ * p₃ * p₄) (b := q)
          (mul_ne_zero (mul_ne_zero (mul_ne_zero hp₁.ne_zero hp₂.ne_zero) hp₃.ne_zero) hp₄.ne_zero) hq.ne_zero
        rw [hD.length_eq, List.length_append, hC.length_eq, List.length_append,
            hB.length_eq, List.length_append, hA.length_eq, List.length_append,
            Nat.primeFactorsList_prime hp₁, Nat.primeFactorsList_prime hp₂, Nat.primeFactorsList_prime hp₃,
            Nat.primeFactorsList_prime hp₄, Nat.primeFactorsList_prime hq]
        simp
      have htlen : t.primeFactorsList.length = 0 := by omega
      have htnil : t.primeFactorsList = [] := List.eq_nil_of_length_eq_zero htlen
      have := Nat.prod_primeFactorsList ht0.ne'
      rw [htnil] at this; simpa using this.symm
    subst ht1
    rw [mul_one] at hm_eq
    exact ⟨p₁, p₂, p₃, p₄, hp₁, hp₂, hp₃, h1151, h12, h23, by omega, hb1, hb2, hb3,
      hm_eq, Or.inr ⟨hp₄, h34, h45, hab5⟩⟩
  | [] => simp at hL_len_ge
  | [_] => simp at hL_len_ge
  | [_, _] => simp at hL_len_ge
  | [_, _, _] => simp at hL_len_ge
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hL_len_le; omega

/- ### Section 5b: Lifting `[33000, P(b) - 33000]` with gap `≤ 6` → `E < 33000` -/

private lemma finset_eq_of_subset_of_sum_eq {A B : Finset ℕ}
    (hsub : A ⊆ B) (hsum : ∑ d ∈ A, d = ∑ d ∈ B, d) (hpos : ∀ d ∈ B, 0 < d) : A = B := by
  have hsdiff := Finset.sum_sdiff hsub (f := id)
  simp only [id_eq] at hsdiff
  have hzero : ∑ d ∈ B \ A, d = 0 := by omega
  have hempty : B \ A = ∅ := by
    by_contra hne
    rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨x, hx⟩
    have hxB : x ∈ B := (Finset.mem_sdiff.mp hx).1
    have hle : x ≤ ∑ d ∈ B \ A, d := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
    have := hpos x hxB
    omega
  exact Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hempty)

private lemma coprime_1155_of_prime_ge_1151 {p : ℕ} (hp : p.Prime) (hge : 1151 ≤ p) :
    Nat.Coprime 1155 p := by
  refine Nat.coprime_comm.mpr (hp.coprime_iff_not_dvd.mpr fun h => ?_)
  have h1 : p ∣ 3 * 5 * 7 * 11 := h
  have hp11 : p ≤ 11 := by
    rcases hp.dvd_mul.mp h1 with h2 | h11
    · rcases hp.dvd_mul.mp h2 with h3 | h7
      · rcases hp.dvd_mul.mp h3 with h3' | h5
        · exact le_trans (Nat.le_of_dvd (by norm_num) h3') (by norm_num)
        · exact le_trans (Nat.le_of_dvd (by norm_num) h5) (by norm_num)
      · exact le_trans (Nat.le_of_dvd (by norm_num) h7) (by norm_num)
    · exact Nat.le_of_dvd (by norm_num) h11
  omega

private lemma subSum_1155_div_full {y : ℤ} (h0 : 0 ≤ y) (hhi : y ≤ 2304)
    (h2 : y ≠ 2) (h1147 : y ≠ 1147) (h1150 : y ≠ 1150) (h1151 : y ≠ 1151)
    (h1152 : y ≠ 1152) (h1153 : y ≠ 1153) (h1154 : y ≠ 1154)
    (h1157 : y ≠ 1157) (h2302 : y ≠ 2302) :
    SubSum (1155 : ℕ).divisors y := by
  by_cases h1 : 3 ≤ y ∧ y ≤ 1146
  · exact subSum_1155_div_low h1.1 h1.2
  · by_cases h2' : 1158 ≤ y ∧ y ≤ 2301
    · exact subSum_1155_div_high h2'.1 h2'.2
    · exact subSum_1155_div_special y (by omega)

private lemma subSum_1155_div_gap6 {k : ℤ} (hk0 : 0 ≤ k) (hkhi : k ≤ 2309) :
    ∃ i : ℤ, SubSum (1155 : ℕ).divisors i ∧ k - 6 < i ∧ i ≤ k := by
  by_cases h1 : k ≤ 2304
  · by_cases hgood : k ≠ 2 ∧ k ≠ 1147 ∧ k ≠ 1150 ∧ k ≠ 1151 ∧ k ≠ 1152 ∧
        k ≠ 1153 ∧ k ≠ 1154 ∧ k ≠ 1157 ∧ k ≠ 2302
    · exact ⟨k, subSum_1155_div_full hk0 h1 hgood.1 hgood.2.1 hgood.2.2.1 hgood.2.2.2.1
        hgood.2.2.2.2.1 hgood.2.2.2.2.2.1 hgood.2.2.2.2.2.2.1 hgood.2.2.2.2.2.2.2.1
        hgood.2.2.2.2.2.2.2.2, by omega, le_rfl⟩
    · by_cases hk2 : k = 2
      · exact ⟨1, subSum_1155_div_special 1 (by omega), by omega, by omega⟩
      · by_cases hk1147 : k = 1147
        · exact ⟨1146, subSum_1155_div_low (by omega) (by omega), by omega, by omega⟩
        · by_cases hk1154 : k ≤ 1154
          · exact ⟨1149, subSum_1155_div_special 1149 (by omega), by omega, by omega⟩
          · by_cases hk1157 : k = 1157
            · exact ⟨1156, subSum_1155_div_special 1156 (by omega), by omega, by omega⟩
            · exact ⟨2301, subSum_1155_div_high (by omega) (by omega), by omega, by omega⟩
  · exact ⟨2304, subSum_1155_div_special 2304 (by omega), by omega, by omega⟩

/-- Insert a nodup list `l` (disjoint from `S`) sequentially into `S`, preserving `[L, M - L]`
coverage and gap `≤ g`, provided each element satisfies the step bound at the time it is inserted. -/
private lemma subSum_insert_list {L g : ℤ} (hL : 1 ≤ L) (hg : 1 ≤ g) :
    ∀ (l : List ℕ) (S : Finset ℕ),
      l.Nodup → (∀ x ∈ l, x ∉ S) →
      (∀ y : ℤ, L ≤ y → y ≤ (∑ d ∈ S, (d : ℤ)) - L → SubSum S y) →
      (∀ t : ℤ, 0 ≤ t → t < ∑ d ∈ S, (d : ℤ) → ∃ i : ℤ, SubSum S i ∧ t - g < i ∧ i ≤ t) →
      (∀ i (hi : i < l.length),
        (l[i] : ℤ) ≤ (∑ d ∈ S, (d : ℤ)) + ((l.take i).sum : ℤ) - 2 * L + 1) →
      (∀ y : ℤ, L ≤ y → y ≤ (∑ d ∈ S ∪ l.toFinset, (d : ℤ)) - L → SubSum (S ∪ l.toFinset) y) ∧
      (∀ t : ℤ, 0 ≤ t → t < ∑ d ∈ S ∪ l.toFinset, (d : ℤ) →
        ∃ i : ℤ, SubSum (S ∪ l.toFinset) i ∧ t - g < i ∧ i ≤ t) := by
  intro l
  induction l with
  | nil =>
    intro S _ _ hcov hgap _
    simpa using ⟨hcov, hgap⟩
  | cons a t ih =>
    intro S hnod hdisj hcov hgap hstep
    rw [List.nodup_cons] at hnod
    have haS : a ∉ S := hdisj a (by simp)
    have ha_le : (a : ℤ) ≤ (∑ d ∈ S, (d : ℤ)) - 2 * L + 1 := by
      have h0 := hstep 0 (by simp)
      simpa using h0
    have hcov1 := subSum_insert_interval hcov a haS ha_le
    have hgap1 := subSum_insert_gap hL hg hcov hgap a haS ha_le
    have hdisj1 : ∀ x ∈ t, x ∉ insert a S := by
      intro x hx
      simp only [mem_insert, not_or]
      exact ⟨fun h => hnod.1 (h ▸ hx), hdisj x (by simp [hx])⟩
    have hstep1 : ∀ i (hi : i < t.length),
        (t[i] : ℤ) ≤ (∑ d ∈ insert a S, (d : ℤ)) + ((t.take i).sum : ℤ) - 2 * L + 1 := by
      intro i hi
      have h' := hstep (i + 1) (by simp; omega)
      rw [sum_insert haS]
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.sum_cons, Nat.cast_add] at h'
      linarith only [h']
    have hres := ih (insert a S) hnod.2 hdisj1 hcov1 hgap1 hstep1
    have heq : insert a S ∪ t.toFinset = S ∪ (a :: t).toFinset := by
      ext x; simp only [mem_union, mem_insert, List.mem_toFinset, List.mem_cons]; tauto
    rwa [heq] at hres

/-- Insert `k * D_prop(1155)` into `S`, preserving `[L, M - L]` coverage and gap `≤ g`,
provided `2 * k ≤ M - 2 * L + 1`. -/
private lemma subSum_union_mul_prop1155 {S : Finset ℕ} {L g : ℤ} {k : ℕ}
    (hk0 : 0 < k) (hL : 1 ≤ L) (hg : 1 ≤ g)
    (hdisj : Disjoint S ((1155 : ℕ).properDivisors.image (· * k)))
    (hcov : ∀ y : ℤ, L ≤ y → y ≤ (∑ d ∈ S, (d : ℤ)) - L → SubSum S y)
    (hgap : ∀ t : ℤ, 0 ≤ t → t < ∑ d ∈ S, (d : ℤ) → ∃ i : ℤ, SubSum S i ∧ t - g < i ∧ i ≤ t)
    (h2k : 2 * (k : ℤ) ≤ (∑ d ∈ S, (d : ℤ)) - 2 * L + 1) :
    (∀ y : ℤ, L ≤ y → y ≤ (∑ d ∈ S ∪ (1155 : ℕ).properDivisors.image (· * k), (d : ℤ)) - L →
      SubSum (S ∪ (1155 : ℕ).properDivisors.image (· * k)) y) ∧
    (∀ t : ℤ, 0 ≤ t → t < ∑ d ∈ S ∪ (1155 : ℕ).properDivisors.image (· * k), (d : ℤ) →
      ∃ i : ℤ, SubSum (S ∪ (1155 : ℕ).properDivisors.image (· * k)) i ∧ t - g < i ∧ i ≤ t) := by
  let ds : List ℕ := [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385]
  have hds_eq : ds.toFinset = (1155 : ℕ).properDivisors := by
    have hsub : ds.toFinset ⊆ (1155 : ℕ).properDivisors := by
      intro d hd
      apply properDivisors_1155_superset
      simp only [ds, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
        mem_insert, mem_singleton] at hd ⊢
      tauto
    have hsum_eq : ∑ d ∈ ds.toFinset, d = ∑ d ∈ (1155 : ℕ).properDivisors, d := by
      have h1 : (∑ d ∈ (1155 : ℕ).properDivisors, (d : ℤ)) = 1149 := sum_properDivisors_1155
      have h2 : ∑ d ∈ (1155 : ℕ).properDivisors, d = 1149 := by
        apply Int.ofNat.inj
        change ((∑ d ∈ (1155 : ℕ).properDivisors, d : ℕ) : ℤ) = ((1149 : ℕ) : ℤ)
        rw [Nat.cast_sum]; exact h1
      have h3 : ∑ d ∈ ds.toFinset, d = ds.sum := by
        have := List.sum_toFinset (fun d => d) (by decide : ds.Nodup)
        simpa only [List.map_id'] using this
      have h4 : ds.sum = 1149 := rfl
      rw [h2, h3, h4]
    exact finset_eq_of_subset_of_sum_eq hsub hsum_eq (fun d hd => Nat.pos_of_mem_properDivisors hd)
  let l : List ℕ := ds.map (· * k)
  have hl_toFinset : l.toFinset = (1155 : ℕ).properDivisors.image (· * k) := by
    rw [← hds_eq]
    ext x; simp [l]
  have hl_nodup : l.Nodup :=
    (by decide : ds.Nodup).map (fun a b h => Nat.eq_of_mul_eq_mul_right hk0 h)
  have hl_disj : ∀ x ∈ l, x ∉ S := by
    intro x hx hmem
    have hx' : x ∈ (1155 : ℕ).properDivisors.image (· * k) := by
      rw [← hl_toFinset]; exact List.mem_toFinset.mpr hx
    exact Finset.disjoint_left.mp hdisj hmem hx'
  have hds_step : ∀ i (hi : i < ds.length), ds[i] ≤ (ds.take i).sum + 2 := by
    intro i hi
    have hi15 : i < 15 := hi
    interval_cases i <;> norm_num [ds]
  have hl_step : ∀ i (hi : i < l.length),
      (l[i] : ℤ) ≤ (∑ d ∈ S, (d : ℤ)) + ((l.take i).sum : ℤ) - 2 * L + 1 := by
    intro i hi
    have hi' : i < ds.length := by simpa [l] using hi
    have hli : l[i] = ds[i] * k := by simp [l]
    have htake_map : ∀ (m : List ℕ) (j : ℕ), ((m.map (· * k)).take j).sum = (m.take j).sum * k := by
      intro m
      induction m with
      | nil => intro j; simp
      | cons a t iht =>
        intro j
        cases j with
        | zero => simp
        | succ j' => simp [iht, add_mul]
    have htake : (l.take i).sum = (ds.take i).sum * k := htake_map ds i
    have hle := hds_step i hi'
    rw [hli, htake, Nat.cast_mul, Nat.cast_mul]
    have hmul : ((ds[i] : ℤ) - ((ds.take i).sum : ℤ)) * (k : ℤ) ≤ 2 * (k : ℤ) := by
      have : (ds[i] : ℤ) - ((ds.take i).sum : ℤ) ≤ 2 := by omega
      nlinarith only [this, hk0]
    linarith only [hmul, h2k]
  rw [← hl_toFinset]
  exact subSum_insert_list hL hg l S hl_nodup hl_disj hcov hgap hl_step

/-- Insert `k * D(1155)` into `S`, preserving `[L, M - L]` coverage and gap `≤ g`,
provided `6 * k ≤ M - 2 * L + 1`. -/
private lemma subSum_union_mul_div1155 {S : Finset ℕ} {L g : ℤ} {k : ℕ}
    (hk0 : 0 < k) (hL : 1 ≤ L) (hg : 1 ≤ g)
    (hdisj : Disjoint S ((1155 : ℕ).divisors.image (· * k)))
    (hcov : ∀ y : ℤ, L ≤ y → y ≤ (∑ d ∈ S, (d : ℤ)) - L → SubSum S y)
    (hgap : ∀ t : ℤ, 0 ≤ t → t < ∑ d ∈ S, (d : ℤ) → ∃ i : ℤ, SubSum S i ∧ t - g < i ∧ i ≤ t)
    (h6k : 6 * (k : ℤ) ≤ (∑ d ∈ S, (d : ℤ)) - 2 * L + 1) :
    (∀ y : ℤ, L ≤ y → y ≤ (∑ d ∈ S ∪ (1155 : ℕ).divisors.image (· * k), (d : ℤ)) - L →
      SubSum (S ∪ (1155 : ℕ).divisors.image (· * k)) y) ∧
    (∀ t : ℤ, 0 ≤ t → t < ∑ d ∈ S ∪ (1155 : ℕ).divisors.image (· * k), (d : ℤ) →
      ∃ i : ℤ, SubSum (S ∪ (1155 : ℕ).divisors.image (· * k)) i ∧ t - g < i ∧ i ≤ t) := by
  have hcons : (1155 : ℕ).divisors = insert 1155 (1155 : ℕ).properDivisors := by
    rw [← Nat.cons_self_properDivisors (by norm_num : (1155 : ℕ) ≠ 0)]; simp
  have hdisj_p : Disjoint S ((1155 : ℕ).properDivisors.image (· * k)) :=
    hdisj.mono_right (image_subset_image Nat.properDivisors_subset_divisors)
  have hprop := subSum_union_mul_prop1155 hk0 hL hg hdisj_p hcov hgap (by linarith)
  have hnot1155 : 1155 * k ∉ S ∪ (1155 : ℕ).properDivisors.image (· * k) := by
    simp only [mem_union, mem_image, not_or, not_exists, not_and]
    refine ⟨?_, ?_⟩
    · intro hm
      exact Finset.disjoint_left.mp hdisj hm (mem_image_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl _, by norm_num⟩))
    · intro d hd heq
      have hd_eq : d = 1155 := Nat.eq_of_mul_eq_mul_right hk0 heq
      subst hd_eq
      exact (Nat.mem_properDivisors.mp hd).2.ne rfl
  have hsum_prop : ∑ d ∈ S ∪ (1155 : ℕ).properDivisors.image (· * k), (d : ℤ) =
      (∑ d ∈ S, (d : ℤ)) + 1149 * (k : ℤ) := by
    rw [sum_union hdisj_p, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hk0 h)]
    have : (∑ d ∈ (1155 : ℕ).properDivisors, ((d * k : ℕ) : ℤ)) =
        (∑ d ∈ (1155 : ℕ).properDivisors, (d : ℤ)) * (k : ℤ) := by
      rw [sum_mul]; apply sum_congr rfl; intro d _; push_cast; ring
    rw [this, sum_properDivisors_1155]
  have hunion : S ∪ (1155 : ℕ).divisors.image (· * k) =
      insert (1155 * k) (S ∪ (1155 : ℕ).properDivisors.image (· * k)) := by
    rw [hcons, image_insert, union_insert]
  rw [hunion]
  refine ⟨subSum_insert_interval hprop.1 (1155 * k) hnot1155 (by rw [hsum_prop]; push_cast; linarith),
          subSum_insert_gap hL hg hprop.1 hprop.2 (1155 * k) hnot1155 (by rw [hsum_prop]; push_cast; linarith)⟩

private lemma disjoint_mul_div1155 {a b : ℕ} (ha : Nat.Coprime 1155 a) (hb : Nat.Coprime 1155 b)
    (hne : a ≠ b) :
    Disjoint ((1155 : ℕ).divisors.image (· * a)) ((1155 : ℕ).divisors.image (· * b)) := by
  rw [Finset.disjoint_left]
  intro x hxa hxb
  rcases mem_image.mp hxa with ⟨d₁, hd₁, rfl⟩
  rcases mem_image.mp hxb with ⟨d₂, hd₂, heq⟩
  have hd₁_dvd : d₁ ∣ 1155 := (Nat.mem_divisors.mp hd₁).1
  have hd₂_dvd : d₂ ∣ 1155 := (Nat.mem_divisors.mp hd₂).1
  have hcop1b : Nat.Coprime d₁ b := hb.coprime_dvd_left hd₁_dvd
  have hcop2a : Nat.Coprime d₂ a := ha.coprime_dvd_left hd₂_dvd
  have hab : a ∣ b := (hcop2a.symm).dvd_of_dvd_mul_left ⟨d₁, by linarith⟩
  have hba : b ∣ a := (hcop1b.symm).dvd_of_dvd_mul_left ⟨d₂, by linarith⟩
  exact hne (Nat.dvd_antisymm hab hba)

private lemma sum_image_mul_div1155 {k : ℕ} (hk0 : 0 < k) :
    ∑ d ∈ (1155 : ℕ).divisors.image (· * k), (d : ℤ) = 2304 * (k : ℤ) := by
  rw [sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hk0 h)]
  have : (∑ d ∈ (1155 : ℕ).divisors, ((d * k : ℕ) : ℤ)) =
      (∑ d ∈ (1155 : ℕ).divisors, (d : ℤ)) * (k : ℤ) := by
    rw [sum_mul]; apply sum_congr rfl; intro d _; push_cast; ring
  rw [this, sum_divisors_eq_sigma, sigma_1155]; norm_num

private lemma sum_image_mul_prop1155 {k : ℕ} (hk0 : 0 < k) :
    ∑ d ∈ (1155 : ℕ).properDivisors.image (· * k), (d : ℤ) = 1149 * (k : ℤ) := by
  rw [sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hk0 h)]
  have : (∑ d ∈ (1155 : ℕ).properDivisors, ((d * k : ℕ) : ℤ)) =
      (∑ d ∈ (1155 : ℕ).properDivisors, (d : ℤ)) * (k : ℤ) := by
    rw [sum_mul]; apply sum_congr rfl; intro d _; push_cast; ring
  rw [this, sum_properDivisors_1155]

private lemma subSum_base_p1_p2 {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hcop1 : Nat.Coprime 1155 p₁) (hcop2 : Nat.Coprime 1155 p₂)
    (h1151 : 1151 ≤ p₁) (h12 : p₁ < p₂) (hp1_hi : p₁ ≤ 1922) (hp2_hi : p₂ ≤ 2310) :
    let S₀ := (1155 : ℕ).divisors ∪ (1155 : ℕ).divisors.image (· * p₁) ∪ (1155 : ℕ).divisors.image (· * p₂)
    (∑ d ∈ S₀, (d : ℤ)) = 2304 * (1 + (p₁ : ℤ) + (p₂ : ℤ)) ∧
    (∀ y : ℤ, 33000 ≤ y → y ≤ (∑ d ∈ S₀, (d : ℤ)) - 33000 → SubSum S₀ y) ∧
    (∀ t : ℤ, 0 ≤ t → t < ∑ d ∈ S₀, (d : ℤ) → ∃ i : ℤ, SubSum S₀ i ∧ t - 6 < i ∧ i ≤ t) := by
  intro S₀
  have hd01 : Disjoint (1155 : ℕ).divisors ((1155 : ℕ).divisors.image (· * p₁)) := by
    have h := disjoint_mul_div1155 (a := 1) (b := p₁) (by simp) hcop1 (by omega)
    simpa using h
  have hd02 : Disjoint (1155 : ℕ).divisors ((1155 : ℕ).divisors.image (· * p₂)) := by
    have h := disjoint_mul_div1155 (a := 1) (b := p₂) (by simp) hcop2 (by omega)
    simpa using h
  have hd12 : Disjoint ((1155 : ℕ).divisors.image (· * p₁)) ((1155 : ℕ).divisors.image (· * p₂)) :=
    disjoint_mul_div1155 hcop1 hcop2 (by omega)
  have hd01_2 : Disjoint ((1155 : ℕ).divisors ∪ (1155 : ℕ).divisors.image (· * p₁))
      ((1155 : ℕ).divisors.image (· * p₂)) := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
  have hsum : ∑ d ∈ S₀, (d : ℤ) = 2304 * (1 + (p₁ : ℤ) + (p₂ : ℤ)) := by
    change ∑ d ∈ ((1155 : ℕ).divisors ∪ (1155 : ℕ).divisors.image (· * p₁)) ∪
      (1155 : ℕ).divisors.image (· * p₂), (d : ℤ) = _
    rw [sum_union hd01_2, sum_union hd01, sum_divisors_eq_sigma, sigma_1155,
        sum_image_mul_div1155 hp₁.pos, sum_image_mul_div1155 hp₂.pos]
    push_cast; ring
  have hcomb : ∀ a b c : ℤ, SubSum (1155 : ℕ).divisors a → SubSum (1155 : ℕ).divisors b →
      SubSum (1155 : ℕ).divisors c → SubSum S₀ (a + b * (p₁ : ℤ) + c * (p₂ : ℤ)) := by
    intro a b c ha hb hc
    have h1 := subSum_union_disjoint hd01 ha (subSum_image_mul hp₁.pos hb)
    exact subSum_union_disjoint hd01_2 h1 (subSum_image_mul hp₂.pos hc)
  have hp1_odd : (p₁ : ℤ) % 2 = 1 := by
    have : p₁ % 2 = 1 := by
      rcases hp₁.eq_two_or_odd with h | h
      · omega
      · exact h
    omega
  have hp2_odd : (p₂ : ℤ) % 2 = 1 := by
    have : p₂ % 2 = 1 := by
      rcases hp₂.eq_two_or_odd with h | h
      · omega
      · exact h
    omega
  have hcov_half : ∀ y : ℤ, 33000 ≤ y → y ≤ 1152 * (1 + (p₁ : ℤ) + (p₂ : ℤ)) → SubSum S₀ y := by
    intro y hy_lo hy_hi
    set c₀ : ℤ := (y - 33000) / (p₂ : ℤ)
    have hc0_lo : 0 ≤ c₀ := Int.ediv_nonneg (by omega) (by omega)
    have hc0_hi : c₀ ≤ 2289 := by
      have : y - 33000 < 2290 * (p₂ : ℤ) := by omega
      have hlt : c₀ < 2290 := (Int.ediv_lt_iff_lt_mul (by omega : (0 : ℤ) < (p₂ : ℤ))).mpr (by linarith)
      omega
    have hrem_c0_lo : 33000 ≤ y - c₀ * (p₂ : ℤ) := by
      have hdm := Int.mul_ediv_add_emod (y - 33000) (p₂ : ℤ)
      have hmod : 0 ≤ (y - 33000) % (p₂ : ℤ) := Int.emod_nonneg _ (by omega)
      nlinarith only [hdm, hmod]
    have hrem_c0_hi : y - c₀ * (p₂ : ℤ) < 33000 + (p₂ : ℤ) := by
      have hdm := Int.mul_ediv_add_emod (y - 33000) (p₂ : ℤ)
      have hmod : (y - 33000) % (p₂ : ℤ) < (p₂ : ℤ) := Int.emod_lt_of_pos _ (by omega)
      nlinarith only [hdm, hmod]
    set c : ℤ := if c₀ ≤ 2 then 0 else if c₀ ≤ 1134 then c₀ else if c₀ ≤ 1157 then 1134 else c₀
    have hc_le : c ≤ c₀ := by dsimp only [c]; split_ifs <;> omega
    have hc_diff : c₀ - c ≤ 23 := by dsimp only [c]; split_ifs <;> omega
    have hc_cases : c = 0 ∨ (3 ≤ c ∧ c ≤ 1134) ∨ (1158 ≤ c ∧ c ≤ 2289) := by
      dsimp only [c]; split_ifs <;> omega
    have hc_ok : ∀ d : ℤ, (d = 0 ∨ d = 1 ∨ d = 6 ∨ d = 12) → SubSum (1155 : ℕ).divisors (c + d) := by
      intro d hd
      rcases hc_cases with hc0' | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
      · rw [hc0']
        rcases hd with rfl | rfl | rfl | rfl
        · exact subSum_1155_div_special 0 (by omega)
        · exact subSum_1155_div_special 1 (by omega)
        · exact subSum_1155_div_low (by omega) (by omega)
        · exact subSum_1155_div_low (by omega) (by omega)
      · exact subSum_1155_div_low (by omega) (by omega)
      · exact subSum_1155_div_high (by omega) (by omega)
    have hyc_lo : 33000 ≤ y - c * (p₂ : ℤ) := by nlinarith only [hrem_c0_lo, hc_le, h1151, h12]
    have hyc_hi : y - c * (p₂ : ℤ) ≤ 88440 := by nlinarith only [hrem_c0_hi, hc_diff, hp2_hi]
    set b : ℤ := (y - c * (p₂ : ℤ) - 3) / (p₁ : ℤ)
    have hb_lo : 17 ≤ b := by
      have : 17 * (p₁ : ℤ) ≤ y - c * (p₂ : ℤ) - 3 := by omega
      exact (Int.le_ediv_iff_mul_le (by omega : (0 : ℤ) < (p₁ : ℤ))).mpr (by linarith)
    have hb_hi : b ≤ 76 := by
      have : y - c * (p₂ : ℤ) - 3 < 77 * (p₁ : ℤ) := by omega
      have hlt : b < 77 := (Int.ediv_lt_iff_lt_mul (by omega : (0 : ℤ) < (p₁ : ℤ))).mpr (by linarith)
      omega
    set a : ℤ := y - c * (p₂ : ℤ) - b * (p₁ : ℤ)
    have ha_lo : 3 ≤ a := by
      have hdm := Int.mul_ediv_add_emod (y - c * (p₂ : ℤ) - 3) (p₁ : ℤ)
      have hmod : 0 ≤ (y - c * (p₂ : ℤ) - 3) % (p₁ : ℤ) := Int.emod_nonneg _ (by omega)
      nlinarith only [hdm, hmod]
    have ha_hi : a ≤ (p₁ : ℤ) + 2 := by
      have hdm := Int.mul_ediv_add_emod (y - c * (p₂ : ℤ) - 3) (p₁ : ℤ)
      have hmod : (y - c * (p₂ : ℤ) - 3) % (p₁ : ℤ) < (p₁ : ℤ) := Int.emod_lt_of_pos _ (by omega)
      nlinarith only [hdm, hmod]
    by_cases ha_bad : 1147 ≤ a ∧ a ≤ 1157
    · by_cases hgap10 : (p₂ : ℤ) - (p₁ : ℤ) ≤ 10
      · have hy_eq : y = (a - 6 * ((p₂ : ℤ) - (p₁ : ℤ))) + (b - 6) * (p₁ : ℤ) + (c + 6) * (p₂ : ℤ) := by
          dsimp only [a]; ring
        rw [hy_eq]
        exact hcomb _ _ _
          (subSum_1155_div_low (by omega) (by omega))
          (subSum_1155_div_low (by omega) (by omega))
          (hc_ok 6 (by omega))
      · by_cases hgap1144 : (p₂ : ℤ) - (p₁ : ℤ) ≤ 1144
        · have hy_eq : y = (a - ((p₂ : ℤ) - (p₁ : ℤ))) + (b - 1) * (p₁ : ℤ) + (c + 1) * (p₂ : ℤ) := by
            dsimp only [a]; ring
          rw [hy_eq]
          exact hcomb _ _ _
            (subSum_1155_div_low (by omega) (by omega))
            (subSum_1155_div_low (by omega) (by omega))
            (hc_ok 1 (by omega))
        · have hp1_small : (p₁ : ℤ) ≤ 1165 := by omega
          have hb28 : 28 ≤ b := by
            have : 28 * (p₁ : ℤ) ≤ y - c * (p₂ : ℤ) - 3 := by omega
            exact (Int.le_ediv_iff_mul_le (by omega : (0 : ℤ) < (p₁ : ℤ))).mpr (by linarith)
          have hy_eq : y = (a + 12 * (2 * (p₁ : ℤ) - (p₂ : ℤ))) + (b - 24) * (p₁ : ℤ) + (c + 12) * (p₂ : ℤ) := by
            dsimp only [a]; ring
          rw [hy_eq]
          refine hcomb _ _ _ ?_ (subSum_1155_div_low (by omega) (by omega)) (hc_ok 12 (by omega))
          by_cases hpos : 0 < 2 * (p₁ : ℤ) - (p₂ : ℤ)
          · exact subSum_1155_div_high (by omega) (by omega)
          · exact subSum_1155_div_low (by omega) (by omega)
    · have hy_eq : y = a + b * (p₁ : ℤ) + c * (p₂ : ℤ) := by dsimp only [a]; ring
      rw [hy_eq]
      exact hcomb _ _ _
        (subSum_1155_div_full (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (subSum_1155_div_low (by omega) (by omega))
        (by simpa using hc_ok 0 (by omega))
  have hcov : ∀ y : ℤ, 33000 ≤ y → y ≤ (∑ d ∈ S₀, (d : ℤ)) - 33000 → SubSum S₀ y := by
    intro y hlo hhi
    by_cases hhalf : y ≤ 1152 * (1 + (p₁ : ℤ) + (p₂ : ℤ))
    · exact hcov_half y hlo hhalf
    · have hcompl := subSum_compl (hcov_half ((∑ d ∈ S₀, (d : ℤ)) - y) (by omega) (by omega))
      simpa using hcompl
  have hgap_low : ∀ t : ℤ, 0 ≤ t → t ≤ 33010 → ∃ i : ℤ, SubSum S₀ i ∧ t - 6 < i ∧ i ≤ t := by
    intro t ht0 hthi
    set q₁ : ℤ := t / (p₁ : ℤ)
    set r₁ : ℤ := t % (p₁ : ℤ)
    have ht_eq : t = r₁ + q₁ * (p₁ : ℤ) := by
      have := Int.mul_ediv_add_emod t (p₁ : ℤ); linarith
    have hr1_lo : 0 ≤ r₁ := Int.emod_nonneg _ (by omega)
    have hr1_hi : r₁ < (p₁ : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hq1_lo : 0 ≤ q₁ := Int.ediv_nonneg ht0 (by omega)
    have hq1_hi : q₁ ≤ 28 := by
      have : t < 29 * (p₁ : ℤ) := by omega
      have hlt : q₁ < 29 := (Int.ediv_lt_iff_lt_mul (by omega : (0 : ℤ) < (p₁ : ℤ))).mpr (by linarith)
      omega
    by_cases hq2 : q₁ = 2
    · rw [hq2] at ht_eq
      by_cases hlt12 : t < (p₁ : ℤ) + (p₂ : ℤ)
      · rcases subSum_1155_div_gap6 (k := t - (p₁ : ℤ)) (by omega) (by omega) with ⟨i₁, hi₁, h1, h2⟩
        refine ⟨i₁ + 1 * (p₁ : ℤ) + 0 * (p₂ : ℤ),
          hcomb i₁ 1 0 hi₁ (subSum_1155_div_special 1 (by omega)) (subSum_1155_div_special 0 (by omega)),
          by omega, by omega⟩
      · rcases subSum_1155_div_gap6 (k := t - (p₁ : ℤ) - (p₂ : ℤ)) (by omega) (by omega) with ⟨i₂, hi₂, h1, h2⟩
        refine ⟨i₂ + 1 * (p₁ : ℤ) + 1 * (p₂ : ℤ),
          hcomb i₂ 1 1 hi₂ (subSum_1155_div_special 1 (by omega)) (subSum_1155_div_special 1 (by omega)),
          by omega, by omega⟩
    · rcases subSum_1155_div_gap6 (k := r₁) hr1_lo (by omega) with ⟨i₁, hi₁, h1, h2⟩
      have hq1_sub : SubSum (1155 : ℕ).divisors q₁ :=
        subSum_1155_div_full hq1_lo (by omega) hq2 (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨i₁ + q₁ * (p₁ : ℤ) + 0 * (p₂ : ℤ),
        hcomb i₁ q₁ 0 hi₁ hq1_sub (subSum_1155_div_special 0 (by omega)),
        by omega, by omega⟩
  have hgap : ∀ t : ℤ, 0 ≤ t → t < ∑ d ∈ S₀, (d : ℤ) → ∃ i : ℤ, SubSum S₀ i ∧ t - 6 < i ∧ i ≤ t := by
    intro t ht0 hthi
    by_cases h1 : t ≤ 33010
    · exact hgap_low t ht0 h1
    · by_cases h2 : t ≤ (∑ d ∈ S₀, (d : ℤ)) - 33000
      · exact ⟨t, hcov t (by omega) h2, by omega, le_rfl⟩
      · by_cases h3 : t ≤ (∑ d ∈ S₀, (d : ℤ)) - 6
        · rcases hgap_low ((∑ d ∈ S₀, (d : ℤ)) - t + 5) (by omega) (by omega) with ⟨j, hj, hj1, hj2⟩
          exact ⟨(∑ d ∈ S₀, (d : ℤ)) - j, subSum_compl hj, by omega, by omega⟩
        · have h5_mem : SubSum S₀ 5 := by
            have := hcomb 5 0 0 (subSum_1155_div_low (by omega) (by omega))
              (subSum_1155_div_special 0 (by omega)) (subSum_1155_div_special 0 (by omega))
            simpa using this
          exact ⟨(∑ d ∈ S₀, (d : ℤ)) - 5, subSum_compl h5_mem, by omega, by omega⟩
  exact ⟨hsum, hcov, hgap⟩

/-- Base 3-prime properDivisors coverage: for `X = 1155 * p₁ * p₂ * p₃` with `1151 ≤ p₁ < p₂ < p₃ ≤ 3473`,
`p₁ ≤ 1922`, `p₂ ≤ 2310`, `X.properDivisors` covers `[33000, P(X) - 33000]` with gap `≤ 6`. -/
private lemma subSum_proper_1155_p123 {p₁ p₂ p₃ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (h1151 : 1151 ≤ p₁) (h12 : p₁ < p₂) (h23 : p₂ < p₃)
    (hp1_hi : p₁ ≤ 1922) (hp2_hi : p₂ ≤ 2310) (hp3_hi : p₃ ≤ 3473) :
    let X := 1155 * p₁ * p₂ * p₃
    (∀ y : ℤ, 33000 ≤ y → y ≤ (∑ d ∈ X.properDivisors, (d : ℤ)) - 33000 → SubSum X.properDivisors y) ∧
    (∀ t : ℤ, 0 ≤ t → t < ∑ d ∈ X.properDivisors, (d : ℤ) →
      ∃ i : ℤ, SubSum X.properDivisors i ∧ t - 6 < i ∧ i ≤ t) := by
  intro X
  have hcop1 : Nat.Coprime 1155 p₁ := coprime_1155_of_prime_ge_1151 hp₁ h1151
  have hcop2 : Nat.Coprime 1155 p₂ := coprime_1155_of_prime_ge_1151 hp₂ (by omega)
  have hcop3 : Nat.Coprime 1155 p₃ := coprime_1155_of_prime_ge_1151 hp₃ (by omega)
  have hcop12 : Nat.Coprime 1155 (p₁ * p₂) := hcop1.mul_right hcop2
  have hcop13 : Nat.Coprime 1155 (p₁ * p₃) := hcop1.mul_right hcop3
  have hcop23 : Nat.Coprime 1155 (p₂ * p₃) := hcop2.mul_right hcop3
  have hcop123 : Nat.Coprime 1155 (p₁ * p₂ * p₃) := hcop12.mul_right hcop3
  have hbase := subSum_base_p1_p2 hp₁ hp₂ hcop1 hcop2 h1151 h12 hp1_hi hp2_hi
  set S₀ := (1155 : ℕ).divisors ∪ (1155 : ℕ).divisors.image (· * p₁) ∪ (1155 : ℕ).divisors.image (· * p₂)
  have hS0_sum : ∑ d ∈ S₀, (d : ℤ) = 2304 * (1 + (p₁ : ℤ) + (p₂ : ℤ)) := hbase.1
  have hd_S0_3 : Disjoint S₀ ((1155 : ℕ).divisors.image (· * p₃)) := by
    simp only [S₀, Finset.disjoint_union_left]
    exact ⟨⟨by simpa using disjoint_mul_div1155 (a := 1) (b := p₃) (by simp) hcop3 (by omega),
            disjoint_mul_div1155 hcop1 hcop3 (by omega)⟩,
           disjoint_mul_div1155 hcop2 hcop3 (by omega)⟩
  set S₁ := S₀ ∪ (1155 : ℕ).divisors.image (· * p₃)
  have hS1 := subSum_union_mul_div1155 hp₃.pos (by norm_num) (by norm_num) hd_S0_3 hbase.2.1 hbase.2.2
    (by rw [hS0_sum]; omega)
  have hS1_sum : ∑ d ∈ S₁, (d : ℤ) = 2304 * (1 + (p₁ : ℤ) + (p₂ : ℤ) + (p₃ : ℤ)) := by
    rw [sum_union hd_S0_3, hS0_sum, sum_image_mul_div1155 hp₃.pos]; ring
  have hne_12 : p₁ * p₂ ≠ 1 ∧ p₁ * p₂ ≠ p₁ ∧ p₁ * p₂ ≠ p₂ ∧ p₁ * p₂ ≠ p₃ := by
    refine ⟨by nlinarith only [h1151, h12], by nlinarith only [h1151, h12],
      by nlinarith only [h1151, h12], ?_⟩
    intro heq
    have := (Nat.prime_dvd_prime_iff_eq hp₁ hp₃).mp ⟨p₂, by linarith only [heq]⟩
    omega
  have hd_S1 : ∀ k : ℕ, Nat.Coprime 1155 k → k ≠ 1 → k ≠ p₁ → k ≠ p₂ → k ≠ p₃ →
      Disjoint S₁ ((1155 : ℕ).divisors.image (· * k)) := by
    intro k hck h1 h2 h3 h4
    simp only [S₁, S₀, Finset.disjoint_union_left]
    exact ⟨⟨⟨by simpa using disjoint_mul_div1155 (a := 1) (b := k) (by simp) hck h1.symm,
             disjoint_mul_div1155 hcop1 hck h2.symm⟩,
            disjoint_mul_div1155 hcop2 hck h3.symm⟩,
           disjoint_mul_div1155 hcop3 hck h4.symm⟩
  -- Step 2: p₁*p₂ * D_prop(1155)
  have hd_S1_12 : Disjoint S₁ ((1155 : ℕ).properDivisors.image (· * (p₁ * p₂))) :=
    (hd_S1 (p₁ * p₂) hcop12 hne_12.1 hne_12.2.1 hne_12.2.2.1 hne_12.2.2.2).mono_right
      (image_subset_image Nat.properDivisors_subset_divisors)
  set S₂ := S₁ ∪ (1155 : ℕ).properDivisors.image (· * (p₁ * p₂))
  have hS2 := subSum_union_mul_prop1155 (Nat.mul_pos hp₁.pos hp₂.pos) (by norm_num) (by norm_num)
    hd_S1_12 hS1.1 hS1.2 (by rw [hS1_sum]; push_cast; nlinarith only [h1151, h12, h23, hp1_hi, hp2_hi])
  have hS2_sum : ∑ d ∈ S₂, (d : ℤ) =
      2304 * (1 + (p₁ : ℤ) + (p₂ : ℤ) + (p₃ : ℤ)) + 1149 * ((p₁ : ℤ) * (p₂ : ℤ)) := by
    rw [sum_union hd_S1_12, hS1_sum, sum_image_mul_prop1155 (Nat.mul_pos hp₁.pos hp₂.pos)]; push_cast; ring
  -- Step 3: p₁*p₃ * D_prop(1155)
  have hd_S2_13 : Disjoint S₂ ((1155 : ℕ).properDivisors.image (· * (p₁ * p₃))) := by
    have hne13 : p₁ * p₃ ≠ 1 ∧ p₁ * p₃ ≠ p₁ ∧ p₁ * p₃ ≠ p₂ ∧ p₁ * p₃ ≠ p₃ ∧ p₁ * p₃ ≠ p₁ * p₂ :=
      ⟨by nlinarith only [h1151, h12, h23], by nlinarith only [h1151, h12, h23],
       by nlinarith only [h1151, h12, h23], by nlinarith only [h1151, h12, h23],
       by nlinarith only [h1151, h12, h23]⟩
    refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
    · exact (hd_S1 (p₁ * p₃) hcop13 hne13.1 hne13.2.1 hne13.2.2.1 hne13.2.2.2.1).mono_right
        (image_subset_image Nat.properDivisors_subset_divisors)
    · exact (disjoint_mul_div1155 hcop12 hcop13 hne13.2.2.2.2.symm).mono
        (image_subset_image Nat.properDivisors_subset_divisors)
        (image_subset_image Nat.properDivisors_subset_divisors)
  set S₃ := S₂ ∪ (1155 : ℕ).properDivisors.image (· * (p₁ * p₃))
  have hS3 := subSum_union_mul_prop1155 (Nat.mul_pos hp₁.pos hp₃.pos) (by norm_num) (by norm_num)
    hd_S2_13 hS2.1 hS2.2 (by rw [hS2_sum]; push_cast; nlinarith only [h1151, h12, h23, hp3_hi])
  have hS3_sum : ∑ d ∈ S₃, (d : ℤ) =
      2304 * (1 + (p₁ : ℤ) + (p₂ : ℤ) + (p₃ : ℤ)) + 1149 * ((p₁ : ℤ) * (p₂ : ℤ) + (p₁ : ℤ) * (p₃ : ℤ)) := by
    rw [sum_union hd_S2_13, hS2_sum, sum_image_mul_prop1155 (Nat.mul_pos hp₁.pos hp₃.pos)]; push_cast; ring
  -- Step 4: p₂*p₃ * D_prop(1155)
  have hd_S3_23 : Disjoint S₃ ((1155 : ℕ).properDivisors.image (· * (p₂ * p₃))) := by
    have hne23 : p₂ * p₃ ≠ 1 ∧ p₂ * p₃ ≠ p₁ ∧ p₂ * p₃ ≠ p₂ ∧ p₂ * p₃ ≠ p₃ ∧
        p₂ * p₃ ≠ p₁ * p₂ ∧ p₂ * p₃ ≠ p₁ * p₃ :=
      ⟨by nlinarith only [h1151, h12, h23], by nlinarith only [h1151, h12, h23],
       by nlinarith only [h1151, h12, h23], by nlinarith only [h1151, h12, h23],
       by nlinarith only [h1151, h12, h23], by nlinarith only [h1151, h12, h23]⟩
    simp only [S₃, S₂, Finset.disjoint_union_left]
    exact ⟨⟨(hd_S1 (p₂ * p₃) hcop23 hne23.1 hne23.2.1 hne23.2.2.1 hne23.2.2.2.1).mono_right
              (image_subset_image Nat.properDivisors_subset_divisors),
            (disjoint_mul_div1155 hcop12 hcop23 hne23.2.2.2.2.1.symm).mono
              (image_subset_image Nat.properDivisors_subset_divisors)
              (image_subset_image Nat.properDivisors_subset_divisors)⟩,
           (disjoint_mul_div1155 hcop13 hcop23 hne23.2.2.2.2.2.symm).mono
              (image_subset_image Nat.properDivisors_subset_divisors)
              (image_subset_image Nat.properDivisors_subset_divisors)⟩
  set S₄ := S₃ ∪ (1155 : ℕ).properDivisors.image (· * (p₂ * p₃))
  have hS4 := subSum_union_mul_prop1155 (Nat.mul_pos hp₂.pos hp₃.pos) (by norm_num) (by norm_num)
    hd_S3_23 hS3.1 hS3.2 (by rw [hS3_sum]; push_cast; nlinarith only [h1151, h12, h23, hp3_hi])
  have hS4_sum : ∑ d ∈ S₄, (d : ℤ) =
      2304 * (1 + (p₁ : ℤ) + (p₂ : ℤ) + (p₃ : ℤ)) +
      1149 * ((p₁ : ℤ) * (p₂ : ℤ) + (p₁ : ℤ) * (p₃ : ℤ) + (p₂ : ℤ) * (p₃ : ℤ)) := by
    rw [sum_union hd_S3_23, hS3_sum, sum_image_mul_prop1155 (Nat.mul_pos hp₂.pos hp₃.pos)]; push_cast; ring
  -- Step 5: insert 1155*(p₁*p₂), 1155*(p₁*p₃), 1155*(p₂*p₃)
  have hnot_1155_k : ∀ k : ℕ, 0 < k → Nat.Coprime 1155 k →
      k ≠ 1 → k ≠ p₁ → k ≠ p₂ → k ≠ p₃ → 1155 * k ∉ S₄ := by
    intro k hk0 hck h1 h2 h3 h4 hmem
    have h1155d : (1155 : ℕ) ∈ (1155 : ℕ).divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, by norm_num⟩
    have hm' : 1155 * k ∈ (1155 : ℕ).divisors.image (· * k) := mem_image_of_mem _ h1155d
    simp only [S₄, S₃, S₂, mem_union] at hmem
    rcases hmem with ((h | h) | h) | h
    · exact Finset.disjoint_left.mp (hd_S1 k hck h1 h2 h3 h4) h hm'
    · rcases mem_image.mp h with ⟨d, hd, heq⟩
      by_cases hk_eq : k = p₁ * p₂
      · subst hk_eq; exact (Nat.mem_properDivisors.mp hd).2.ne (Nat.eq_of_mul_eq_mul_right hk0 heq)
      · exact Finset.disjoint_left.mp (disjoint_mul_div1155 hcop12 hck (Ne.symm hk_eq))
          (mem_image_of_mem _ (Nat.properDivisors_subset_divisors hd)) (by rw [heq]; exact hm')
    · rcases mem_image.mp h with ⟨d, hd, heq⟩
      by_cases hk_eq : k = p₁ * p₃
      · subst hk_eq; exact (Nat.mem_properDivisors.mp hd).2.ne (Nat.eq_of_mul_eq_mul_right hk0 heq)
      · exact Finset.disjoint_left.mp (disjoint_mul_div1155 hcop13 hck (Ne.symm hk_eq))
          (mem_image_of_mem _ (Nat.properDivisors_subset_divisors hd)) (by rw [heq]; exact hm')
    · rcases mem_image.mp h with ⟨d, hd, heq⟩
      by_cases hk_eq : k = p₂ * p₃
      · subst hk_eq; exact (Nat.mem_properDivisors.mp hd).2.ne (Nat.eq_of_mul_eq_mul_right hk0 heq)
      · exact Finset.disjoint_left.mp (disjoint_mul_div1155 hcop23 hck (Ne.symm hk_eq))
          (mem_image_of_mem _ (Nat.properDivisors_subset_divisors hd)) (by rw [heq]; exact hm')
  have hnot_a : 1155 * (p₁ * p₂) ∉ S₄ :=
    hnot_1155_k (p₁ * p₂) (Nat.mul_pos hp₁.pos hp₂.pos) hcop12 hne_12.1 hne_12.2.1 hne_12.2.2.1 hne_12.2.2.2
  set S₅a := insert (1155 * (p₁ * p₂)) S₄
  have hle_a : ((1155 * (p₁ * p₂) : ℕ) : ℤ) ≤ (∑ d ∈ S₄, (d : ℤ)) - 2 * 33000 + 1 := by
    rw [hS4_sum]; push_cast; nlinarith only [h1151, h12, h23]
  have hS5a_cov := subSum_insert_interval hS4.1 (1155 * (p₁ * p₂)) hnot_a hle_a
  have hS5a_gap := subSum_insert_gap (by norm_num) (by norm_num) hS4.1 hS4.2 (1155 * (p₁ * p₂)) hnot_a hle_a
  have hS5a_sum : ∑ d ∈ S₅a, (d : ℤ) = (∑ d ∈ S₄, (d : ℤ)) + 1155 * ((p₁ : ℤ) * (p₂ : ℤ)) := by
    rw [sum_insert hnot_a]; push_cast; ring
  have hnot_b : 1155 * (p₁ * p₃) ∉ S₅a := by
    simp only [S₅a, mem_insert, not_or]
    exact ⟨by nlinarith only [h1151, h12, h23], hnot_1155_k (p₁ * p₃) (Nat.mul_pos hp₁.pos hp₃.pos) hcop13
      (by nlinarith only [h1151, h12, h23]) (by nlinarith only [h1151, h12, h23])
      (by nlinarith only [h1151, h12, h23]) (by nlinarith only [h1151, h12, h23])⟩
  set S₅b := insert (1155 * (p₁ * p₃)) S₅a
  have hle_b : ((1155 * (p₁ * p₃) : ℕ) : ℤ) ≤ (∑ d ∈ S₅a, (d : ℤ)) - 2 * 33000 + 1 := by
    rw [hS5a_sum, hS4_sum]; push_cast; nlinarith only [h1151, h12, h23]
  have hS5b_cov := subSum_insert_interval hS5a_cov (1155 * (p₁ * p₃)) hnot_b hle_b
  have hS5b_gap := subSum_insert_gap (by norm_num) (by norm_num) hS5a_cov hS5a_gap (1155 * (p₁ * p₃)) hnot_b hle_b
  have hS5b_sum : ∑ d ∈ S₅b, (d : ℤ) =
      (∑ d ∈ S₄, (d : ℤ)) + 1155 * ((p₁ : ℤ) * (p₂ : ℤ) + (p₁ : ℤ) * (p₃ : ℤ)) := by
    rw [sum_insert hnot_b, hS5a_sum]; push_cast; ring
  have hnot_c : 1155 * (p₂ * p₃) ∉ S₅b := by
    simp only [S₅b, S₅a, mem_insert, not_or]
    exact ⟨by nlinarith only [h1151, h12, h23], by nlinarith only [h1151, h12, h23],
      hnot_1155_k (p₂ * p₃) (Nat.mul_pos hp₂.pos hp₃.pos) hcop23
        (by nlinarith only [h1151, h12, h23]) (by nlinarith only [h1151, h12, h23])
        (by nlinarith only [h1151, h12, h23]) (by nlinarith only [h1151, h12, h23])⟩
  set S₅ := insert (1155 * (p₂ * p₃)) S₅b
  have hle_c : ((1155 * (p₂ * p₃) : ℕ) : ℤ) ≤ (∑ d ∈ S₅b, (d : ℤ)) - 2 * 33000 + 1 := by
    rw [hS5b_sum, hS4_sum]; push_cast
    have h2 : 6 * (p₂ : ℤ) * (p₃ : ℤ) + 66000 ≤ 2304 * (p₁ : ℤ) * (p₃ : ℤ) := by
      nlinarith only [h1151, h12, h23, hp2_hi]
    nlinarith only [h2, h1151, h12, h23]
  have hS5_cov := subSum_insert_interval hS5b_cov (1155 * (p₂ * p₃)) hnot_c hle_c
  have hS5_gap := subSum_insert_gap (by norm_num) (by norm_num) hS5b_cov hS5b_gap (1155 * (p₂ * p₃)) hnot_c hle_c
  have hS5_sum : ∑ d ∈ S₅, (d : ℤ) =
      2304 * (1 + (p₁ : ℤ) + (p₂ : ℤ) + (p₃ : ℤ) +
        (p₁ : ℤ) * (p₂ : ℤ) + (p₁ : ℤ) * (p₃ : ℤ) + (p₂ : ℤ) * (p₃ : ℤ)) := by
    rw [sum_insert hnot_c, hS5b_sum, hS4_sum]; push_cast; ring
  -- Step 6: p₁*p₂*p₃ * D_prop(1155)
  have hd_S5_123 : Disjoint S₅ ((1155 : ℕ).properDivisors.image (· * (p₁ * p₂ * p₃))) := by
    rw [Finset.disjoint_right]
    intro x hx hmem
    rcases mem_image.mp hx with ⟨d, hd, rfl⟩
    have hdm : d * (p₁ * p₂ * p₃) ∈ (1155 : ℕ).divisors.image (· * (p₁ * p₂ * p₃)) :=
      mem_image_of_mem _ (Nat.properDivisors_subset_divisors hd)
    have h12_ge : 1151 * 1152 ≤ p₁ * p₂ := by nlinarith only [h1151, h12]
    have h13_ge : 1151 * 1153 ≤ p₁ * p₃ := by nlinarith only [h1151, h12, h23]
    have h23_ge : 1152 * 1153 ≤ p₂ * p₃ := by nlinarith only [h1151, h12, h23]
    have h123_gt_12 : p₁ * p₂ < p₁ * p₂ * p₃ := by nlinarith only [h12_ge, h1151, h12, h23]
    have h123_gt_13 : p₁ * p₃ < p₁ * p₂ * p₃ := by
      have hassoc : p₁ * p₂ * p₃ = p₂ * (p₁ * p₃) := by ring
      nlinarith only [hassoc, h13_ge, h1151, h12]
    have h123_gt_23 : p₂ * p₃ < p₁ * p₂ * p₃ := by
      have hassoc : p₁ * p₂ * p₃ = p₁ * (p₂ * p₃) := by ring
      nlinarith only [hassoc, h23_ge, h1151]
    have h12_gt1 : p₁ < p₁ * p₂ := by nlinarith only [h1151, h12]
    have h12_gt2 : p₂ < p₁ * p₂ := by nlinarith only [h1151, h12]
    have h13_gt3 : p₃ < p₁ * p₃ := by nlinarith only [h1151, h12, h23]
    have hne_all : p₁ * p₂ * p₃ ≠ 1 ∧ p₁ * p₂ * p₃ ≠ p₁ ∧ p₁ * p₂ * p₃ ≠ p₂ ∧ p₁ * p₂ * p₃ ≠ p₃ ∧
        p₁ * p₂ * p₃ ≠ p₁ * p₂ ∧ p₁ * p₂ * p₃ ≠ p₁ * p₃ ∧ p₁ * p₂ * p₃ ≠ p₂ * p₃ :=
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    simp only [S₅, S₅b, S₅a, S₄, S₃, S₂, mem_insert, mem_union] at hmem
    rcases hmem with heq | heq | heq | (((h | h) | h) | h)
    · exact Finset.disjoint_left.mp (disjoint_mul_div1155 hcop23 hcop123 hne_all.2.2.2.2.2.2.symm)
        (mem_image_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl _, by norm_num⟩)) (by rw [← heq]; exact hdm)
    · exact Finset.disjoint_left.mp (disjoint_mul_div1155 hcop13 hcop123 hne_all.2.2.2.2.2.1.symm)
        (mem_image_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl _, by norm_num⟩)) (by rw [← heq]; exact hdm)
    · exact Finset.disjoint_left.mp (disjoint_mul_div1155 hcop12 hcop123 hne_all.2.2.2.2.1.symm)
        (mem_image_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl _, by norm_num⟩)) (by rw [← heq]; exact hdm)
    · exact Finset.disjoint_left.mp (hd_S1 _ hcop123 hne_all.1 hne_all.2.1 hne_all.2.2.1 hne_all.2.2.2.1) h hdm
    · exact Finset.disjoint_left.mp ((disjoint_mul_div1155 hcop12 hcop123 hne_all.2.2.2.2.1.symm).mono_left
        (image_subset_image Nat.properDivisors_subset_divisors)) h hdm
    · exact Finset.disjoint_left.mp ((disjoint_mul_div1155 hcop13 hcop123 hne_all.2.2.2.2.2.1.symm).mono_left
        (image_subset_image Nat.properDivisors_subset_divisors)) h hdm
    · exact Finset.disjoint_left.mp ((disjoint_mul_div1155 hcop23 hcop123 hne_all.2.2.2.2.2.2.symm).mono_left
        (image_subset_image Nat.properDivisors_subset_divisors)) h hdm
  set S₆ := S₅ ∪ (1155 : ℕ).properDivisors.image (· * (p₁ * p₂ * p₃))
  have h2_123 : 2 * ((p₁ * p₂ * p₃ : ℕ) : ℤ) ≤ (∑ d ∈ S₅, (d : ℤ)) - 2 * 33000 + 1 := by
    rw [hS5_sum]; push_cast
    have h12_pos : 0 < (p₁ : ℤ) * (p₂ : ℤ) := by nlinarith only [h1151, h12]
    have h13_pos : 0 < (p₁ : ℤ) * (p₃ : ℤ) := by nlinarith only [h1151, h12, h23]
    have h23_pos : 0 < (p₂ : ℤ) * (p₃ : ℤ) := by nlinarith only [h1151, h12, h23]
    have hA : (p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ) ≤ 3473 * ((p₁ : ℤ) * (p₂ : ℤ)) := by
      nlinarith only [h12_pos, hp3_hi]
    have hB : (p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ) ≤ 2310 * ((p₁ : ℤ) * (p₃ : ℤ)) := by
      have hassoc : (p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ) = (p₂ : ℤ) * ((p₁ : ℤ) * (p₃ : ℤ)) := by ring
      nlinarith only [hassoc, h13_pos, hp2_hi]
    have hC : (p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ) ≤ 1922 * ((p₂ : ℤ) * (p₃ : ℤ)) := by
      have hassoc : (p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ) = (p₁ : ℤ) * ((p₂ : ℤ) * (p₃ : ℤ)) := by ring
      nlinarith only [hassoc, h23_pos, hp1_hi]
    have hcomb_ineq : 2 * ((p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ)) ≤
        2304 * ((p₁ : ℤ) * (p₂ : ℤ) + (p₁ : ℤ) * (p₃ : ℤ) + (p₂ : ℤ) * (p₃ : ℤ)) := by
      have h1 : 2304 * 2310 * 1922 * ((p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ)) ≤
          2304 * 2310 * 1922 * 3473 * ((p₁ : ℤ) * (p₂ : ℤ)) := by linarith only [hA]
      have h2 : 2304 * 3473 * 1922 * ((p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ)) ≤
          2304 * 2310 * 1922 * 3473 * ((p₁ : ℤ) * (p₃ : ℤ)) := by linarith only [hB]
      have h3 : 2304 * 3473 * 2310 * ((p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ)) ≤
          2304 * 2310 * 1922 * 3473 * ((p₂ : ℤ) * (p₃ : ℤ)) := by linarith only [hC]
      have hpos123 : 0 ≤ (p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ) := by nlinarith only [h12_pos, h1151, h12, h23]
      linarith only [h1, h2, h3, hpos123]
    have hpos : 66000 ≤ 2304 * (1 + (p₁ : ℤ) + (p₂ : ℤ) + (p₃ : ℤ)) := by omega
    linarith only [hcomb_ineq, hpos]
  have hS6 := subSum_union_mul_prop1155 (Nat.mul_pos (Nat.mul_pos hp₁.pos hp₂.pos) hp₃.pos)
    (by norm_num) (by norm_num) hd_S5_123 hS5_cov hS5_gap h2_123
  have hS6_sub : S₆ ⊆ X.properDivisors := by
    have hX_pos : 0 < X := by have := hp₁.pos; have := hp₂.pos; have := hp₃.pos; positivity
    have h12_pos : 0 < p₁ * p₂ := Nat.mul_pos hp₁.pos hp₂.pos
    have h13_pos : 0 < p₁ * p₃ := Nat.mul_pos hp₁.pos hp₃.pos
    have h23_pos : 0 < p₂ * p₃ := Nat.mul_pos hp₂.pos hp₃.pos
    have h123_pos : 0 < p₁ * p₂ * p₃ := Nat.mul_pos h12_pos hp₃.pos
    have h123_gt1 : 1 < p₁ * p₂ * p₃ := by nlinarith only [h12_pos, h1151, h12, h23]
    intro x hx
    simp only [S₆, S₅, S₅b, S₅a, S₄, S₃, S₂, S₁, S₀, mem_union, mem_insert, mem_image] at hx
    rcases hx with (heq | heq | heq | ((((((hd | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩) |
      ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩)) | ⟨d, hd, rfl⟩
    · rw [heq, Nat.mem_properDivisors]
      refine ⟨⟨p₁, by dsimp [X]; ring⟩, ?_⟩
      have hlt : 1155 * (p₂ * p₃) * 1 < 1155 * (p₂ * p₃) * p₁ :=
        Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (by norm_num) (by nlinarith only [h1151, h12, h23]))
      simpa [X, mul_assoc, mul_left_comm, mul_comm] using hlt
    · rw [heq, Nat.mem_properDivisors]
      refine ⟨⟨p₂, by dsimp [X]; ring⟩, ?_⟩
      have hlt : 1155 * (p₁ * p₃) * 1 < 1155 * (p₁ * p₃) * p₂ :=
        Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (by norm_num) (by nlinarith only [h1151, h12, h23]))
      simpa [X, mul_assoc, mul_left_comm, mul_comm] using hlt
    · rw [heq, Nat.mem_properDivisors]
      refine ⟨⟨p₃, by dsimp [X]; ring⟩, ?_⟩
      have hlt : 1155 * (p₁ * p₂) * 1 < 1155 * (p₁ * p₂) * p₃ :=
        Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (by norm_num) (by nlinarith only [h1151, h12, h23]))
      simpa [X, mul_assoc, mul_left_comm, mul_comm] using hlt
    · rcases (Nat.mem_divisors.mp hd).1 with ⟨t, ht⟩
      have hdle := Nat.le_of_dvd (by norm_num) (Nat.mem_divisors.mp hd).1
      refine Nat.mem_properDivisors.mpr ⟨⟨t * p₁ * p₂ * p₃, by dsimp [X]; linear_combination p₁ * p₂ * p₃ * ht⟩, ?_⟩
      have hlt : 1155 * 1 < 1155 * (p₁ * p₂ * p₃) := Nat.mul_lt_mul_of_pos_left h123_gt1 (by norm_num)
      have : X = 1155 * (p₁ * p₂ * p₃) := by dsimp [X]; ring
      omega
    · rcases (Nat.mem_divisors.mp hd).1 with ⟨t, ht⟩
      have hdle := Nat.le_of_dvd (by norm_num) (Nat.mem_divisors.mp hd).1
      refine Nat.mem_properDivisors.mpr ⟨⟨t * p₂ * p₃, by dsimp [X]; linear_combination p₁ * p₂ * p₃ * ht⟩, ?_⟩
      have h1 : d * p₁ ≤ 1155 * p₁ := Nat.mul_le_mul_right p₁ hdle
      have h2 : (1155 * p₁) * 1 < (1155 * p₁) * (p₂ * p₃) :=
        Nat.mul_lt_mul_of_pos_left (by nlinarith only [h1151, h12, h23]) (Nat.mul_pos (by norm_num) (by omega))
      have h3 : X = (1155 * p₁) * (p₂ * p₃) := by dsimp [X]; ring
      omega
    · rcases (Nat.mem_divisors.mp hd).1 with ⟨t, ht⟩
      have hdle := Nat.le_of_dvd (by norm_num) (Nat.mem_divisors.mp hd).1
      refine Nat.mem_properDivisors.mpr ⟨⟨t * p₁ * p₃, by dsimp [X]; linear_combination p₁ * p₂ * p₃ * ht⟩, ?_⟩
      have h1 : d * p₂ ≤ 1155 * p₂ := Nat.mul_le_mul_right p₂ hdle
      have h2 : (1155 * p₂) * 1 < (1155 * p₂) * (p₁ * p₃) :=
        Nat.mul_lt_mul_of_pos_left (by nlinarith only [h1151, h12, h23]) (Nat.mul_pos (by norm_num) (by omega))
      have h3 : X = (1155 * p₂) * (p₁ * p₃) := by dsimp [X]; ring
      omega
    · rcases (Nat.mem_divisors.mp hd).1 with ⟨t, ht⟩
      have hdle := Nat.le_of_dvd (by norm_num) (Nat.mem_divisors.mp hd).1
      refine Nat.mem_properDivisors.mpr ⟨⟨t * p₁ * p₂, by dsimp [X]; linear_combination p₁ * p₂ * p₃ * ht⟩, ?_⟩
      have h1 : d * p₃ ≤ 1155 * p₃ := Nat.mul_le_mul_right p₃ hdle
      have h2 : (1155 * p₃) * 1 < (1155 * p₃) * (p₁ * p₂) :=
        Nat.mul_lt_mul_of_pos_left (by nlinarith only [h1151, h12]) (Nat.mul_pos (by norm_num) (by omega))
      have h3 : X = (1155 * p₃) * (p₁ * p₂) := by dsimp [X]; ring
      omega
    · rcases (Nat.mem_properDivisors.mp hd).1 with ⟨t, ht⟩
      have hdlt := (Nat.mem_properDivisors.mp hd).2
      refine Nat.mem_properDivisors.mpr ⟨⟨t * p₃, by dsimp [X]; linear_combination p₁ * p₂ * p₃ * ht⟩, ?_⟩
      have h1 : d * (p₁ * p₂) < 1155 * (p₁ * p₂) := Nat.mul_lt_mul_of_pos_right hdlt h12_pos
      have h2 : 1155 * (p₁ * p₂) * 1 ≤ 1155 * (p₁ * p₂) * p₃ := Nat.mul_le_mul_left _ (by omega)
      have h3 : X = 1155 * (p₁ * p₂) * p₃ := by dsimp [X]; ring
      omega
    · rcases (Nat.mem_properDivisors.mp hd).1 with ⟨t, ht⟩
      have hdlt := (Nat.mem_properDivisors.mp hd).2
      refine Nat.mem_properDivisors.mpr ⟨⟨t * p₂, by dsimp [X]; linear_combination p₁ * p₂ * p₃ * ht⟩, ?_⟩
      have h1 : d * (p₁ * p₃) < 1155 * (p₁ * p₃) := Nat.mul_lt_mul_of_pos_right hdlt h13_pos
      have h2 : 1155 * (p₁ * p₃) * 1 ≤ 1155 * (p₁ * p₃) * p₂ := Nat.mul_le_mul_left _ (by omega)
      have h3 : X = 1155 * (p₁ * p₃) * p₂ := by dsimp [X]; ring
      omega
    · rcases (Nat.mem_properDivisors.mp hd).1 with ⟨t, ht⟩
      have hdlt := (Nat.mem_properDivisors.mp hd).2
      refine Nat.mem_properDivisors.mpr ⟨⟨t * p₁, by dsimp [X]; linear_combination p₁ * p₂ * p₃ * ht⟩, ?_⟩
      have h1 : d * (p₂ * p₃) < 1155 * (p₂ * p₃) := Nat.mul_lt_mul_of_pos_right hdlt h23_pos
      have h2 : 1155 * (p₂ * p₃) * 1 ≤ 1155 * (p₂ * p₃) * p₁ := Nat.mul_le_mul_left _ (by omega)
      have h3 : X = 1155 * (p₂ * p₃) * p₁ := by dsimp [X]; ring
      omega
    · rcases (Nat.mem_properDivisors.mp hd).1 with ⟨t, ht⟩
      have hdlt := (Nat.mem_properDivisors.mp hd).2
      refine Nat.mem_properDivisors.mpr ⟨⟨t, by dsimp [X]; linear_combination p₁ * p₂ * p₃ * ht⟩, ?_⟩
      have h1 : d * (p₁ * p₂ * p₃) < 1155 * (p₁ * p₂ * p₃) := Nat.mul_lt_mul_of_pos_right hdlt h123_pos
      have h2 : X = 1155 * (p₁ * p₂ * p₃) := by dsimp [X]; ring
      omega
  have hS6_sum : (∑ d ∈ S₆, (d : ℤ)) = ∑ d ∈ X.properDivisors, (d : ℤ) := by
    have h1 : ∑ d ∈ S₆, (d : ℤ) =
        2304 * (1 + (p₁ : ℤ) + (p₂ : ℤ) + (p₃ : ℤ) +
          (p₁ : ℤ) * (p₂ : ℤ) + (p₁ : ℤ) * (p₃ : ℤ) + (p₂ : ℤ) * (p₃ : ℤ)) +
        1149 * ((p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ)) := by
      rw [sum_union hd_S5_123, hS5_sum, sum_image_mul_prop1155 (Nat.mul_pos (Nat.mul_pos hp₁.pos hp₂.pos) hp₃.pos)]
      push_cast; ring
    have hX0 : 0 < X := by have := hp₁.pos; have := hp₂.pos; have := hp₃.pos; positivity
    have hSP := sum_properDivisors_add_self hX0
    have hsig : sigma 1 X = 2304 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1) := by
      have hc12 : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr (by omega)
      have hc13 : Nat.Coprime p₁ p₃ := (Nat.coprime_primes hp₁ hp₃).mpr (by omega)
      have hc23 : Nat.Coprime p₂ p₃ := (Nat.coprime_primes hp₂ hp₃).mpr (by omega)
      have hXeq : X = 1155 * (p₁ * (p₂ * p₃)) := by dsimp [X]; ring
      rw [hXeq, isMultiplicative_sigma.map_mul_of_coprime (hcop1.mul_right (hcop2.mul_right hcop3)),
          isMultiplicative_sigma.map_mul_of_coprime (hc12.mul_right hc13),
          isMultiplicative_sigma.map_mul_of_coprime hc23,
          sigma_1155, sigma_prime_val hp₁, sigma_prime_val hp₂, sigma_prime_val hp₃]
      ring
    rw [hsig] at hSP
    push_cast [X] at hSP
    linarith only [h1, hSP]
  have hS6_eq : S₆ = X.properDivisors := by
    have hnat : ∑ d ∈ S₆, d = ∑ d ∈ X.properDivisors, d := by
      apply Int.ofNat.inj
      change ((∑ d ∈ S₆, d : ℕ) : ℤ) = ((∑ d ∈ X.properDivisors, d : ℕ) : ℤ)
      rw [Nat.cast_sum, Nat.cast_sum]
      exact hS6_sum
    exact finset_eq_of_subset_of_sum_eq hS6_sub hnat (fun d hd => Nat.pos_of_mem_properDivisors hd)
  rw [← hS6_eq]
  exact hS6


private lemma not_sq_dvd_of_coprime_mul {p t : ℕ} (hp : p.Prime) (hcop : Nat.Coprime p t) :
    ¬ p ^ 2 ∣ p * t := by
  rintro ⟨k, hk⟩
  have h1 : p * t = p * (p * k) := by rw [hk]; ring
  have h2 : t = p * k := Nat.eq_of_mul_eq_mul_left hp.pos h1
  have hdvd : p ∣ t := ⟨k, h2⟩
  have := Nat.dvd_gcd (dvd_refl p) hdvd
  rw [hcop.gcd_eq_one] at this
  exact hp.not_dvd_one this

/-- Symmetric lifting for `Y = X * a` where `X = 1155 * a * b * c` and `{a, b, c}` are distinct
primes in `[1151, 3473]` satisfying `2 * a * b * c ≤ 2304 * (b * c + a * c + a * b)`. -/
private lemma subSum_lift_square_prime {a b c : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (ha_lo : 1151 ≤ a) (hb_lo : 1151 ≤ b) (hc_lo : 1151 ≤ c)
    (ha_hi : a ≤ 3473) (hb_hi : b ≤ 3473) (hc_hi : c ≤ 3473)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hinv : 2 * (a : ℤ) * (b : ℤ) * (c : ℤ) ≤
      2304 * ((b : ℤ) * (c : ℤ) + (a : ℤ) * (c : ℤ) + (a : ℤ) * (b : ℤ)))
    (hcov_X : ∀ y : ℤ, 33000 ≤ y → y ≤ (∑ d ∈ (1155 * a * b * c).properDivisors, (d : ℤ)) - 33000 →
      SubSum (1155 * a * b * c).properDivisors y)
    (hgap_X : ∀ t : ℤ, 0 ≤ t → t < ∑ d ∈ (1155 * a * b * c).properDivisors, (d : ℤ) →
      ∃ i : ℤ, SubSum (1155 * a * b * c).properDivisors i ∧ t - 6 < i ∧ i ≤ t) :
    let Y := 1155 * a * b * c * a
    (∀ y : ℤ, 33000 ≤ y → y ≤ (∑ d ∈ Y.properDivisors, (d : ℤ)) - 33000 → SubSum Y.properDivisors y) ∧
    (∀ t : ℤ, 0 ≤ t → t < ∑ d ∈ Y.properDivisors, (d : ℤ) →
      ∃ i : ℤ, SubSum Y.properDivisors i ∧ t - 6 < i ∧ i ≤ t) := by
  intro Y
  set X := 1155 * a * b * c
  have hcopa : Nat.Coprime 1155 a := coprime_1155_of_prime_ge_1151 ha ha_lo
  have hcopb : Nat.Coprime 1155 b := coprime_1155_of_prime_ge_1151 hb hb_lo
  have hcopc : Nat.Coprime 1155 c := coprime_1155_of_prime_ge_1151 hc hc_lo
  have hcab : Nat.Coprime a b := (Nat.coprime_primes ha hb).mpr hab
  have hcac : Nat.Coprime a c := (Nat.coprime_primes ha hc).mpr hac
  have hcbc : Nat.Coprime b c := (Nat.coprime_primes hb hc).mpr hbc
  have hcop_a2 : Nat.Coprime 1155 (a ^ 2) := hcopa.pow_right 2
  have hcop_a2b : Nat.Coprime 1155 (a ^ 2 * b) := hcop_a2.mul_right hcopb
  have hcop_a2c : Nat.Coprime 1155 (a ^ 2 * c) := hcop_a2.mul_right hcopc
  have hcop_a2bc : Nat.Coprime 1155 (a ^ 2 * b * c) := hcop_a2b.mul_right hcopc
  have hnot_a2_X : ¬ a ^ 2 ∣ X := by
    have hXeq : X = a * (1155 * b * c) := by dsimp [X]; ring
    rw [hXeq]
    exact not_sq_dvd_of_coprime_mul ha ((hcopa.symm.mul_right hcab).mul_right hcac)
  have hX_disj_a2 : ∀ (S : Finset ℕ) (t : ℕ), Disjoint X.properDivisors (S.image (· * (a ^ 2 * t))) := by
    intro S t
    rw [Finset.disjoint_left]
    intro x hx hmem
    rcases mem_image.mp hmem with ⟨d, _, rfl⟩
    have hdvd_X : d * (a ^ 2 * t) ∣ X := (Nat.mem_properDivisors.mp hx).1
    exact hnot_a2_X (dvd_trans ⟨d * t, by ring⟩ hdvd_X)
  have hX_pos : 0 < X := by have := ha.pos; have := hb.pos; have := hc.pos; positivity
  have hsig_X : sigma 1 X = 2304 * (a + 1) * (b + 1) * (c + 1) := by
    have hXeq : X = 1155 * (a * (b * c)) := by dsimp [X]; ring
    rw [hXeq, isMultiplicative_sigma.map_mul_of_coprime (hcopa.mul_right (hcopb.mul_right hcopc)),
        isMultiplicative_sigma.map_mul_of_coprime (hcab.mul_right hcac),
        isMultiplicative_sigma.map_mul_of_coprime hcbc,
        sigma_1155, sigma_prime_val ha, sigma_prime_val hb, sigma_prime_val hc]
    ring
  have hPX : (∑ d ∈ X.properDivisors, (d : ℤ)) =
      2304 * ((a : ℤ) + 1) * ((b : ℤ) + 1) * ((c : ℤ) + 1) - 1155 * (a : ℤ) * (b : ℤ) * (c : ℤ) := by
    have hSP := sum_properDivisors_add_self hX_pos
    rw [hsig_X] at hSP
    push_cast [X] at hSP
    linarith only [hSP]
  have ha2_pos : 0 < a ^ 2 := pow_pos ha.pos 2
  have ha2b_pos : 0 < a ^ 2 * b := Nat.mul_pos ha2_pos hb.pos
  have ha2c_pos : 0 < a ^ 2 * c := Nat.mul_pos ha2_pos hc.pos
  have ha2bc_pos : 0 < a ^ 2 * b * c := Nat.mul_pos ha2b_pos hc.pos
  have hab_z : 0 < (a : ℤ) * (b : ℤ) := by nlinarith only [ha_lo, hb_lo]
  have hac_z : 0 < (a : ℤ) * (c : ℤ) := by nlinarith only [ha_lo, hc_lo]
  have hbc_z : 0 < (b : ℤ) * (c : ℤ) := by nlinarith only [hb_lo, hc_lo]
  have habc_ge : (1151 : ℤ) * 1151 * 1151 ≤ (a : ℤ) * (b : ℤ) * (c : ℤ) := by
    have h1 : (1151 : ℤ) * 1151 ≤ (a : ℤ) * (b : ℤ) := by nlinarith only [ha_lo, hb_lo]
    nlinarith only [h1, hc_lo]
  have hPX_ge : 1149 * (a : ℤ) * (b : ℤ) * (c : ℤ) +
      2304 * ((a : ℤ) * (b : ℤ) + (a : ℤ) * (c : ℤ) + (b : ℤ) * (c : ℤ)) ≤
      ∑ d ∈ X.properDivisors, (d : ℤ) := by
    rw [hPX]
    nlinarith only [ha_lo, hb_lo, hc_lo]
  -- Step 1: D(1155) * a^2
  have hd01 : Disjoint X.properDivisors ((1155 : ℕ).divisors.image (· * a ^ 2)) := by
    simpa using hX_disj_a2 (1155 : ℕ).divisors 1
  set U₁ := X.properDivisors ∪ (1155 : ℕ).divisors.image (· * a ^ 2)
  have h6_a2 : 6 * ((a ^ 2 : ℕ) : ℤ) ≤ (∑ d ∈ X.properDivisors, (d : ℤ)) - 2 * 33000 + 1 := by
    push_cast
    have h1 : 6 * (a : ℤ) ^ 2 ≤ 6 * 3473 ^ 2 := by nlinarith only [ha_lo, ha_hi]
    nlinarith only [hPX_ge, habc_ge, hab_z, hac_z, hbc_z, h1]
  have hU1 := subSum_union_mul_div1155 ha2_pos (by norm_num) (by norm_num) hd01 hcov_X hgap_X h6_a2
  have hU1_sum : ∑ d ∈ U₁, (d : ℤ) = (∑ d ∈ X.properDivisors, (d : ℤ)) + 2304 * (a : ℤ) ^ 2 := by
    rw [sum_union hd01, sum_image_mul_div1155 ha2_pos]; push_cast; ring
  -- Step 2: D(1155) * (a^2 * b)
  have hne_a2_a2b : a ^ 2 ≠ a ^ 2 * b := by
    intro h; have : a ^ 2 * 1 = a ^ 2 * b := by simpa using h
    have := Nat.eq_of_mul_eq_mul_left ha2_pos this; omega
  have hd12 : Disjoint U₁ ((1155 : ℕ).divisors.image (· * (a ^ 2 * b))) :=
    Finset.disjoint_union_left.mpr ⟨hX_disj_a2 _ b, disjoint_mul_div1155 hcop_a2 hcop_a2b hne_a2_a2b⟩
  set U₂ := U₁ ∪ (1155 : ℕ).divisors.image (· * (a ^ 2 * b))
  have h6_a2b : 6 * ((a ^ 2 * b : ℕ) : ℤ) ≤ (∑ d ∈ U₁, (d : ℤ)) - 2 * 33000 + 1 := by
    rw [hU1_sum]; push_cast
    have h1 : 6 * (a : ℤ) ≤ 1149 * (c : ℤ) := by omega
    have h2 : 6 * (a : ℤ) ^ 2 * (b : ℤ) ≤ 1149 * (a : ℤ) * (b : ℤ) * (c : ℤ) := by
      have h3 : (6 * (a : ℤ)) * ((a : ℤ) * (b : ℤ)) ≤ (1149 * (c : ℤ)) * ((a : ℤ) * (b : ℤ)) :=
        mul_le_mul_of_nonneg_right h1 hab_z.le
      linarith only [h3]
    nlinarith only [hPX_ge, h2, hab_z, hac_z, hbc_z, ha_lo]
  have hU2 := subSum_union_mul_div1155 ha2b_pos (by norm_num) (by norm_num) hd12 hU1.1 hU1.2 h6_a2b
  have hU2_sum : ∑ d ∈ U₂, (d : ℤ) =
      (∑ d ∈ X.properDivisors, (d : ℤ)) + 2304 * (a : ℤ) ^ 2 + 2304 * ((a : ℤ) ^ 2 * (b : ℤ)) := by
    rw [sum_union hd12, hU1_sum, sum_image_mul_div1155 ha2b_pos]; push_cast; ring
  -- Step 3: D(1155) * (a^2 * c)
  have hne_a2_a2c : a ^ 2 ≠ a ^ 2 * c := by
    intro h; have : a ^ 2 * 1 = a ^ 2 * c := by simpa using h
    have := Nat.eq_of_mul_eq_mul_left ha2_pos this; omega
  have hne_a2b_a2c : a ^ 2 * b ≠ a ^ 2 * c := by
    intro h; exact hbc (Nat.eq_of_mul_eq_mul_left ha2_pos h)
  have hd23 : Disjoint U₂ ((1155 : ℕ).divisors.image (· * (a ^ 2 * c))) := by
    simp only [U₂, U₁, Finset.disjoint_union_left]
    exact ⟨⟨hX_disj_a2 _ c, disjoint_mul_div1155 hcop_a2 hcop_a2c hne_a2_a2c⟩,
           disjoint_mul_div1155 hcop_a2b hcop_a2c hne_a2b_a2c⟩
  set U₃ := U₂ ∪ (1155 : ℕ).divisors.image (· * (a ^ 2 * c))
  have h6_a2c : 6 * ((a ^ 2 * c : ℕ) : ℤ) ≤ (∑ d ∈ U₂, (d : ℤ)) - 2 * 33000 + 1 := by
    rw [hU2_sum]; push_cast
    have h1 : 6 * (a : ℤ) ≤ 1149 * (b : ℤ) := by omega
    have h2 : 6 * (a : ℤ) ^ 2 * (c : ℤ) ≤ 1149 * (a : ℤ) * (b : ℤ) * (c : ℤ) := by
      have h3 : (6 * (a : ℤ)) * ((a : ℤ) * (c : ℤ)) ≤ (1149 * (b : ℤ)) * ((a : ℤ) * (c : ℤ)) :=
        mul_le_mul_of_nonneg_right h1 hac_z.le
      linarith only [h3]
    have hpos : 0 ≤ (a : ℤ) ^ 2 * (b : ℤ) := by nlinarith only [hab_z, ha_lo]
    nlinarith only [hPX_ge, h2, hpos, hab_z, hac_z, hbc_z, ha_lo]
  have hU3 := subSum_union_mul_div1155 ha2c_pos (by norm_num) (by norm_num) hd23 hU2.1 hU2.2 h6_a2c
  have hU3_sum : ∑ d ∈ U₃, (d : ℤ) =
      (∑ d ∈ X.properDivisors, (d : ℤ)) +
      2304 * ((a : ℤ) ^ 2 + (a : ℤ) ^ 2 * (b : ℤ) + (a : ℤ) ^ 2 * (c : ℤ)) := by
    rw [sum_union hd23, hU2_sum, sum_image_mul_div1155 ha2c_pos]; push_cast; ring
  -- Step 4: insert X
  have hnot_X_U3 : X ∉ U₃ := by
    simp only [U₃, U₂, U₁, mem_union, mem_image, not_or, not_exists, not_and]
    refine ⟨⟨⟨fun h => (Nat.mem_properDivisors.mp h).2.ne rfl, ?_⟩, ?_⟩, ?_⟩
    · intro d _ heq; exact hnot_a2_X ⟨d, by linarith only [heq]⟩
    · intro d _ heq; exact hnot_a2_X ⟨d * b, by rw [← heq]; ring⟩
    · intro d _ heq; exact hnot_a2_X ⟨d * c, by rw [← heq]; ring⟩
  set U₄ := insert X U₃
  have hX_le : (X : ℤ) ≤ (∑ d ∈ U₃, (d : ℤ)) - 2 * 33000 + 1 := by
    rw [hU3_sum]; push_cast [X]
    have h1 : 6 * (c : ℤ) ≤ 2304 * (a : ℤ) := by omega
    have h2 : 6 * (a : ℤ) * (b : ℤ) * (c : ℤ) ≤ 2304 * ((a : ℤ) ^ 2 * (b : ℤ)) := by
      have h3 : (6 * (c : ℤ)) * ((a : ℤ) * (b : ℤ)) ≤ (2304 * (a : ℤ)) * ((a : ℤ) * (b : ℤ)) :=
        mul_le_mul_of_nonneg_right h1 hab_z.le
      linarith only [h3]
    have hpos : 0 ≤ (a : ℤ) ^ 2 * (c : ℤ) := by nlinarith only [hac_z, ha_lo]
    nlinarith only [hPX_ge, h2, hpos, hab_z, hac_z, hbc_z, ha_lo]
  have hU4_cov := subSum_insert_interval hU3.1 X hnot_X_U3 hX_le
  have hU4_gap := subSum_insert_gap (by norm_num) (by norm_num) hU3.1 hU3.2 X hnot_X_U3 hX_le
  have hU4_sum : ∑ d ∈ U₄, (d : ℤ) =
      2304 * ((a : ℤ) + 1) * ((b : ℤ) + 1) * ((c : ℤ) + 1) +
      2304 * ((a : ℤ) ^ 2 + (a : ℤ) ^ 2 * (b : ℤ) + (a : ℤ) ^ 2 * (c : ℤ)) := by
    rw [sum_insert hnot_X_U3, hU3_sum, hPX]; push_cast [X]; ring
  -- Step 5: D_prop(1155) * (a^2 * b * c)
  have hne_a2_a2bc : a ^ 2 ≠ a ^ 2 * b * c := by
    intro h; have : a ^ 2 * 1 = a ^ 2 * (b * c) := by linarith only [h]
    have h1 := Nat.eq_of_mul_eq_mul_left ha2_pos this
    nlinarith only [h1, hb_lo, hc_lo]
  have hne_a2b_a2bc : a ^ 2 * b ≠ a ^ 2 * b * c := by
    intro h; have : (a ^ 2 * b) * 1 = (a ^ 2 * b) * c := by linarith only [h]
    have := Nat.eq_of_mul_eq_mul_left ha2b_pos this; omega
  have hne_a2c_a2bc : a ^ 2 * c ≠ a ^ 2 * b * c := by
    intro h; have : (a ^ 2 * c) * 1 = (a ^ 2 * c) * b := by
      have : a ^ 2 * b * c = (a ^ 2 * c) * b := by ring
      linarith only [h, this]
    have := Nat.eq_of_mul_eq_mul_left ha2c_pos this; omega
  have hd45 : Disjoint U₄ ((1155 : ℕ).properDivisors.image (· * (a ^ 2 * b * c))) := by
    rw [Finset.disjoint_left]
    intro x hx hmem
    rcases mem_image.mp hmem with ⟨d, hd, rfl⟩
    have hdm : d * (a ^ 2 * b * c) ∈ (1155 : ℕ).divisors.image (· * (a ^ 2 * b * c)) :=
      mem_image_of_mem _ (Nat.properDivisors_subset_divisors hd)
    simp only [U₄, U₃, U₂, U₁, mem_insert, mem_union] at hx
    rcases hx with heq | (((hx' | hx') | hx') | hx')
    · exact hnot_a2_X ⟨d * b * c, by rw [← heq]; ring⟩
    · exact Finset.disjoint_left.mp (hX_disj_a2 (1155 : ℕ).properDivisors (b * c)) hx'
        (by convert mem_image_of_mem (· * (a ^ 2 * (b * c))) hd using 1; ring)
    · exact Finset.disjoint_left.mp (disjoint_mul_div1155 hcop_a2 hcop_a2bc hne_a2_a2bc) hx' hdm
    · exact Finset.disjoint_left.mp (disjoint_mul_div1155 hcop_a2b hcop_a2bc hne_a2b_a2bc) hx' hdm
    · exact Finset.disjoint_left.mp (disjoint_mul_div1155 hcop_a2c hcop_a2bc hne_a2c_a2bc) hx' hdm
  set U₅ := U₄ ∪ (1155 : ℕ).properDivisors.image (· * (a ^ 2 * b * c))
  have h2_a2bc : 2 * ((a ^ 2 * b * c : ℕ) : ℤ) ≤ (∑ d ∈ U₄, (d : ℤ)) - 2 * 33000 + 1 := by
    rw [hU4_sum]; push_cast
    have hinv_a := mul_le_mul_of_nonneg_left hinv (by omega : (0 : ℤ) ≤ (a : ℤ))
    have hpos_a2 : 66000 ≤ 2304 * (a : ℤ) ^ 2 := by nlinarith only [ha_lo]
    have hpos_rest : 0 ≤ 2304 * ((a : ℤ) * (b : ℤ) + (a : ℤ) * (c : ℤ) + (b : ℤ) * (c : ℤ) +
        (a : ℤ) + (b : ℤ) + (c : ℤ) + 1) := by nlinarith only [hab_z, hac_z, hbc_z, ha_lo, hb_lo, hc_lo]
    linarith only [hinv_a, hpos_a2, hpos_rest]
  have hU5 := subSum_union_mul_prop1155 ha2bc_pos (by norm_num) (by norm_num) hd45 hU4_cov hU4_gap h2_a2bc
  have hU5_sub : U₅ ⊆ Y.properDivisors := by
    intro x hx
    simp only [U₅, U₄, U₃, U₂, U₁, mem_union, mem_insert, mem_image] at hx
    rcases hx with (rfl | (((hx' | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩)) | ⟨d, hd, rfl⟩
    · refine Nat.mem_properDivisors.mpr ⟨⟨a, rfl⟩, ?_⟩
      have : X * 1 < X * a := Nat.mul_lt_mul_of_pos_left (by omega) hX_pos
      simpa [Y] using this
    · rcases Nat.mem_properDivisors.mp hx' with ⟨hdvd, hlt⟩
      refine Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hdvd a, ?_⟩
      have : X * 1 < X * a := Nat.mul_lt_mul_of_pos_left (by omega) hX_pos
      have : Y = X * a := rfl
      omega
    · rcases (Nat.mem_divisors.mp hd).1 with ⟨t, ht⟩
      have hdle := Nat.le_of_dvd (by norm_num) (Nat.mem_divisors.mp hd).1
      refine Nat.mem_properDivisors.mpr ⟨⟨t * b * c, by dsimp [Y]; linear_combination a ^ 2 * b * c * ht⟩, ?_⟩
      have h1 : d * a ^ 2 ≤ 1155 * a ^ 2 := Nat.mul_le_mul_right _ hdle
      have h2 : (1155 * a ^ 2) * 1 < (1155 * a ^ 2) * (b * c) :=
        Nat.mul_lt_mul_of_pos_left (by nlinarith only [hb_lo, hc_lo]) (Nat.mul_pos (by norm_num) ha2_pos)
      have h3 : Y = (1155 * a ^ 2) * (b * c) := by dsimp [Y]; ring
      omega
    · rcases (Nat.mem_divisors.mp hd).1 with ⟨t, ht⟩
      have hdle := Nat.le_of_dvd (by norm_num) (Nat.mem_divisors.mp hd).1
      refine Nat.mem_properDivisors.mpr ⟨⟨t * c, by dsimp [Y]; linear_combination a ^ 2 * b * c * ht⟩, ?_⟩
      have h1 : d * (a ^ 2 * b) ≤ 1155 * (a ^ 2 * b) := Nat.mul_le_mul_right _ hdle
      have h2 : (1155 * (a ^ 2 * b)) * 1 < (1155 * (a ^ 2 * b)) * c :=
        Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (by norm_num) ha2b_pos)
      have h3 : Y = (1155 * (a ^ 2 * b)) * c := by dsimp [Y]; ring
      omega
    · rcases (Nat.mem_divisors.mp hd).1 with ⟨t, ht⟩
      have hdle := Nat.le_of_dvd (by norm_num) (Nat.mem_divisors.mp hd).1
      refine Nat.mem_properDivisors.mpr ⟨⟨t * b, by dsimp [Y]; linear_combination a ^ 2 * b * c * ht⟩, ?_⟩
      have h1 : d * (a ^ 2 * c) ≤ 1155 * (a ^ 2 * c) := Nat.mul_le_mul_right _ hdle
      have h2 : (1155 * (a ^ 2 * c)) * 1 < (1155 * (a ^ 2 * c)) * b :=
        Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (by norm_num) ha2c_pos)
      have h3 : Y = (1155 * (a ^ 2 * c)) * b := by dsimp [Y]; ring
      omega
    · rcases (Nat.mem_properDivisors.mp hd).1 with ⟨t, ht⟩
      have hdlt := (Nat.mem_properDivisors.mp hd).2
      refine Nat.mem_properDivisors.mpr ⟨⟨t, by dsimp [Y]; linear_combination a ^ 2 * b * c * ht⟩, ?_⟩
      have h1 : d * (a ^ 2 * b * c) < 1155 * (a ^ 2 * b * c) := Nat.mul_lt_mul_of_pos_right hdlt ha2bc_pos
      have h2 : Y = 1155 * (a ^ 2 * b * c) := by dsimp [Y]; ring
      omega
  have hU5_sum : (∑ d ∈ U₅, (d : ℤ)) = ∑ d ∈ Y.properDivisors, (d : ℤ) := by
    have h1 : ∑ d ∈ U₅, (d : ℤ) =
        2304 * ((a : ℤ) + 1) * ((b : ℤ) + 1) * ((c : ℤ) + 1) +
        2304 * ((a : ℤ) ^ 2 + (a : ℤ) ^ 2 * (b : ℤ) + (a : ℤ) ^ 2 * (c : ℤ)) +
        1149 * ((a : ℤ) ^ 2 * (b : ℤ) * (c : ℤ)) := by
      rw [sum_union hd45, hU4_sum, sum_image_mul_prop1155 ha2bc_pos]; push_cast; ring
    have hY_pos : 0 < Y := Nat.mul_pos hX_pos ha.pos
    have hSP := sum_properDivisors_add_self hY_pos
    have hsig_Y : sigma 1 Y = 2304 * (a ^ 2 + a + 1) * (b + 1) * (c + 1) := by
      have hYeq : Y = 1155 * (a ^ 2 * (b * c)) := by dsimp [Y]; ring
      rw [hYeq, isMultiplicative_sigma.map_mul_of_coprime (hcop_a2.mul_right (hcopb.mul_right hcopc)),
          isMultiplicative_sigma.map_mul_of_coprime ((hcab.pow_left 2).mul_right (hcac.pow_left 2)),
          isMultiplicative_sigma.map_mul_of_coprime hcbc,
          sigma_1155, sigma_prime_sq ha, sigma_prime_val hb, sigma_prime_val hc]
      ring
    rw [hsig_Y] at hSP
    push_cast [Y] at hSP
    linarith only [h1, hSP]
  have hU5_eq : U₅ = Y.properDivisors := by
    have hnat : ∑ d ∈ U₅, d = ∑ d ∈ Y.properDivisors, d := by
      apply Int.ofNat.inj
      change ((∑ d ∈ U₅, d : ℕ) : ℤ) = ((∑ d ∈ Y.properDivisors, d : ℕ) : ℤ)
      rw [Nat.cast_sum, Nat.cast_sum]
      exact hU5_sum
    exact finset_eq_of_subset_of_sum_eq hU5_sub hnat (fun d hd => Nat.pos_of_mem_properDivisors hd)
  rw [← hU5_eq]
  exact hU5

/-- Lifting for `Y = X * p₄` where `X = 1155 * p₁ * p₂ * p₃` and `p₃ < p₄ ≤ 24000` is prime. -/
private lemma subSum_lift_fourth_prime {p₁ p₂ p₃ p₄ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hp₄ : p₄.Prime)
    (h1151 : 1151 ≤ p₁) (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h34 : p₃ < p₄)
    (hp1_hi : p₁ ≤ 1922) (hp2_hi : p₂ ≤ 2310) (hp3_hi : p₃ ≤ 3473) (hp4_hi : p₄ ≤ 24000)
    (hcov_X : ∀ y : ℤ, 33000 ≤ y → y ≤ (∑ d ∈ (1155 * p₁ * p₂ * p₃).properDivisors, (d : ℤ)) - 33000 →
      SubSum (1155 * p₁ * p₂ * p₃).properDivisors y)
    (hgap_X : ∀ t : ℤ, 0 ≤ t → t < ∑ d ∈ (1155 * p₁ * p₂ * p₃).properDivisors, (d : ℤ) →
      ∃ i : ℤ, SubSum (1155 * p₁ * p₂ * p₃).properDivisors i ∧ t - 6 < i ∧ i ≤ t) :
    let Y := 1155 * p₁ * p₂ * p₃ * p₄
    (∀ y : ℤ, 33000 ≤ y → y ≤ (∑ d ∈ Y.properDivisors, (d : ℤ)) - 33000 → SubSum Y.properDivisors y) ∧
    (∀ t : ℤ, 0 ≤ t → t < ∑ d ∈ Y.properDivisors, (d : ℤ) →
      ∃ i : ℤ, SubSum Y.properDivisors i ∧ t - 6 < i ∧ i ≤ t) := by
  intro Y
  set X := 1155 * p₁ * p₂ * p₃
  have hcop1 : Nat.Coprime 1155 p₁ := coprime_1155_of_prime_ge_1151 hp₁ h1151
  have hcop2 : Nat.Coprime 1155 p₂ := coprime_1155_of_prime_ge_1151 hp₂ (by omega)
  have hcop3 : Nat.Coprime 1155 p₃ := coprime_1155_of_prime_ge_1151 hp₃ (by omega)
  have hcop4 : Nat.Coprime 1155 p₄ := coprime_1155_of_prime_ge_1151 hp₄ (by omega)
  have hc12 : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr (by omega)
  have hc13 : Nat.Coprime p₁ p₃ := (Nat.coprime_primes hp₁ hp₃).mpr (by omega)
  have hc23 : Nat.Coprime p₂ p₃ := (Nat.coprime_primes hp₂ hp₃).mpr (by omega)
  have hc14 : Nat.Coprime p₁ p₄ := (Nat.coprime_primes hp₁ hp₄).mpr (by omega)
  have hc24 : Nat.Coprime p₂ p₄ := (Nat.coprime_primes hp₂ hp₄).mpr (by omega)
  have hc34 : Nat.Coprime p₃ p₄ := (Nat.coprime_primes hp₃ hp₄).mpr (by omega)
  have hnot_p4_X : ¬ p₄ ∣ X := by
    have hcopX4 : Nat.Coprime p₄ X :=
      (((hcop4.symm.mul_right hc14.symm).mul_right hc24.symm).mul_right hc34.symm)
    intro hdvd
    have := Nat.dvd_gcd (dvd_refl p₄) hdvd
    rw [hcopX4.gcd_eq_one] at this
    exact hp₄.not_dvd_one this
  have hX_disj_p4 : ∀ (S : Finset ℕ) (t : ℕ), Disjoint X.properDivisors (S.image (· * (p₄ * t))) := by
    intro S t
    rw [Finset.disjoint_left]
    intro x hx hmem
    rcases mem_image.mp hmem with ⟨d, _, rfl⟩
    exact hnot_p4_X (dvd_trans ⟨d * t, by ring⟩ (Nat.mem_properDivisors.mp hx).1)
  have hX_pos : 0 < X := by have := hp₁.pos; have := hp₂.pos; have := hp₃.pos; positivity
  have hsig_X : sigma 1 X = 2304 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1) := by
    have hXeq : X = 1155 * (p₁ * (p₂ * p₃)) := by dsimp [X]; ring
    rw [hXeq, isMultiplicative_sigma.map_mul_of_coprime (hcop1.mul_right (hcop2.mul_right hcop3)),
        isMultiplicative_sigma.map_mul_of_coprime (hc12.mul_right hc13),
        isMultiplicative_sigma.map_mul_of_coprime hc23,
        sigma_1155, sigma_prime_val hp₁, sigma_prime_val hp₂, sigma_prime_val hp₃]
    ring
  have hPX : (∑ d ∈ X.properDivisors, (d : ℤ)) =
      2304 * ((p₁ : ℤ) + 1) * ((p₂ : ℤ) + 1) * ((p₃ : ℤ) + 1) - 1155 * (p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ) := by
    have hSP := sum_properDivisors_add_self hX_pos
    rw [hsig_X] at hSP
    push_cast [X] at hSP
    linarith only [hSP]
  have h12_z : 0 < (p₁ : ℤ) * (p₂ : ℤ) := by nlinarith only [h1151, h12]
  have h13_z : 0 < (p₁ : ℤ) * (p₃ : ℤ) := by nlinarith only [h1151, h12, h23]
  have h23_z : 0 < (p₂ : ℤ) * (p₃ : ℤ) := by nlinarith only [h1151, h12, h23]
  have h123_ge : (1151 : ℤ) * 1151 * 1151 ≤ (p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ) := by
    have h1 : (1151 : ℤ) * 1151 ≤ (p₁ : ℤ) * (p₂ : ℤ) := by nlinarith only [h1151, h12]
    nlinarith only [h1, h1151, h12, h23]
  have hPX_ge : 1149 * (p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ) + 2304 * ((p₁ : ℤ) * (p₂ : ℤ)) ≤
      ∑ d ∈ X.properDivisors, (d : ℤ) := by
    rw [hPX]
    nlinarith only [h1151, h12, h23, h12_z, h13_z, h23_z]
  have hcop_41 : Nat.Coprime 1155 (p₄ * p₁) := hcop4.mul_right hcop1
  have hcop_42 : Nat.Coprime 1155 (p₄ * p₂) := hcop4.mul_right hcop2
  have hcop_43 : Nat.Coprime 1155 (p₄ * p₃) := hcop4.mul_right hcop3
  have hcop_412 : Nat.Coprime 1155 (p₄ * (p₁ * p₂)) := hcop4.mul_right (hcop1.mul_right hcop2)
  have hcop_413 : Nat.Coprime 1155 (p₄ * (p₁ * p₃)) := hcop4.mul_right (hcop1.mul_right hcop3)
  have hcop_423 : Nat.Coprime 1155 (p₄ * (p₂ * p₃)) := hcop4.mul_right (hcop2.mul_right hcop3)
  have hcop_4123 : Nat.Coprime 1155 (p₄ * (p₁ * p₂ * p₃)) :=
    hcop4.mul_right ((hcop1.mul_right hcop2).mul_right hcop3)
  have hne_mul4 : ∀ a b : ℕ, a ≠ b → p₄ * a ≠ p₄ * b := fun _ _ h heq => h (Nat.eq_of_mul_eq_mul_left hp₄.pos heq)
  -- Step 1-4: p₄ * {1, p₁, p₂, p₃} * D(1155)
  have hd01 : Disjoint X.properDivisors ((1155 : ℕ).divisors.image (· * p₄)) := by
    simpa using hX_disj_p4 (1155 : ℕ).divisors 1
  set T₁ := X.properDivisors ∪ (1155 : ℕ).divisors.image (· * p₄)
  have hT1 := subSum_union_mul_div1155 hp₄.pos (by norm_num) (by norm_num) hd01 hcov_X hgap_X
    (by nlinarith only [hPX_ge, h123_ge, h12_z, hp4_hi])
  have hT1_sum : ∑ d ∈ T₁, (d : ℤ) = (∑ d ∈ X.properDivisors, (d : ℤ)) + 2304 * (p₄ : ℤ) := by
    rw [sum_union hd01, sum_image_mul_div1155 hp₄.pos]
  have hd12 : Disjoint T₁ ((1155 : ℕ).divisors.image (· * (p₄ * p₁))) :=
    Finset.disjoint_union_left.mpr ⟨hX_disj_p4 _ p₁,
      disjoint_mul_div1155 hcop4 hcop_41 (by simpa using hne_mul4 1 p₁ (by omega))⟩
  set T₂ := T₁ ∪ (1155 : ℕ).divisors.image (· * (p₄ * p₁))
  have hT2 := subSum_union_mul_div1155 (Nat.mul_pos hp₄.pos hp₁.pos) (by norm_num) (by norm_num)
    hd12 hT1.1 hT1.2 (by
      rw [hT1_sum]; push_cast
      have : 6 * (p₄ : ℤ) * (p₁ : ℤ) ≤ 6 * 24000 * 1922 := by nlinarith only [h1151, hp1_hi, h12, h23, h34, hp4_hi]
      nlinarith only [hPX_ge, h123_ge, h12_z, this, h1151, h12, h23, h34])
  have hT2_sum : ∑ d ∈ T₂, (d : ℤ) =
      (∑ d ∈ X.properDivisors, (d : ℤ)) + 2304 * ((p₄ : ℤ) + (p₄ : ℤ) * (p₁ : ℤ)) := by
    rw [sum_union hd12, hT1_sum, sum_image_mul_div1155 (Nat.mul_pos hp₄.pos hp₁.pos)]; push_cast; ring
  have hd23 : Disjoint T₂ ((1155 : ℕ).divisors.image (· * (p₄ * p₂))) := by
    simp only [T₂, T₁, Finset.disjoint_union_left]
    exact ⟨⟨hX_disj_p4 _ p₂, disjoint_mul_div1155 hcop4 hcop_42 (by simpa using hne_mul4 1 p₂ (by omega))⟩,
           disjoint_mul_div1155 hcop_41 hcop_42 (hne_mul4 p₁ p₂ (by omega))⟩
  set T₃ := T₂ ∪ (1155 : ℕ).divisors.image (· * (p₄ * p₂))
  have hT3 := subSum_union_mul_div1155 (Nat.mul_pos hp₄.pos hp₂.pos) (by norm_num) (by norm_num)
    hd23 hT2.1 hT2.2 (by
      rw [hT2_sum]; push_cast
      have : 6 * (p₄ : ℤ) * (p₂ : ℤ) ≤ 6 * 24000 * 2310 := by nlinarith only [h1151, h12, hp2_hi, h23, h34, hp4_hi]
      have hpos : 0 ≤ (p₄ : ℤ) * (p₁ : ℤ) := by nlinarith only [h1151, h12, h23, h34]
      nlinarith only [hPX_ge, h123_ge, h12_z, this, hpos, h1151, h12, h23, h34])
  have hT3_sum : ∑ d ∈ T₃, (d : ℤ) =
      (∑ d ∈ X.properDivisors, (d : ℤ)) + 2304 * ((p₄ : ℤ) + (p₄ : ℤ) * (p₁ : ℤ) + (p₄ : ℤ) * (p₂ : ℤ)) := by
    rw [sum_union hd23, hT2_sum, sum_image_mul_div1155 (Nat.mul_pos hp₄.pos hp₂.pos)]; push_cast; ring
  have hd34 : Disjoint T₃ ((1155 : ℕ).divisors.image (· * (p₄ * p₃))) := by
    simp only [T₃, T₂, T₁, Finset.disjoint_union_left]
    exact ⟨⟨⟨hX_disj_p4 _ p₃, disjoint_mul_div1155 hcop4 hcop_43 (by simpa using hne_mul4 1 p₃ (by omega))⟩,
            disjoint_mul_div1155 hcop_41 hcop_43 (hne_mul4 p₁ p₃ (by omega))⟩,
           disjoint_mul_div1155 hcop_42 hcop_43 (hne_mul4 p₂ p₃ (by omega))⟩
  set T₄ := T₃ ∪ (1155 : ℕ).divisors.image (· * (p₄ * p₃))
  have hT4 := subSum_union_mul_div1155 (Nat.mul_pos hp₄.pos hp₃.pos) (by norm_num) (by norm_num)
    hd34 hT3.1 hT3.2 (by
      rw [hT3_sum]; push_cast
      have : 6 * (p₄ : ℤ) * (p₃ : ℤ) ≤ 6 * 24000 * 3473 := by nlinarith only [h1151, h12, h23, hp3_hi, h34, hp4_hi]
      have hpos1 : 0 ≤ (p₄ : ℤ) * (p₁ : ℤ) := by nlinarith only [h1151, h12, h23, h34]
      have hpos2 : 0 ≤ (p₄ : ℤ) * (p₂ : ℤ) := by nlinarith only [h1151, h12, h23, h34]
      nlinarith only [hPX_ge, h123_ge, h12_z, this, hpos1, hpos2, h1151, h12, h23, h34])
  have hT4_sum : ∑ d ∈ T₄, (d : ℤ) =
      (∑ d ∈ X.properDivisors, (d : ℤ)) +
      2304 * ((p₄ : ℤ) * (1 + (p₁ : ℤ) + (p₂ : ℤ) + (p₃ : ℤ))) := by
    rw [sum_union hd34, hT3_sum, sum_image_mul_div1155 (Nat.mul_pos hp₄.pos hp₃.pos)]; push_cast; ring
  have hT4_ge_PX : ∑ d ∈ X.properDivisors, (d : ℤ) ≤ ∑ d ∈ T₄, (d : ℤ) := by
    rw [hT4_sum]
    have : 0 ≤ (p₄ : ℤ) * (1 + (p₁ : ℤ) + (p₂ : ℤ) + (p₃ : ℤ)) := by nlinarith only [h1151, h12, h23, h34]
    linarith only [this]
  have hd_T4 : ∀ k : ℕ, Nat.Coprime 1155 k → k ≠ 1 → k ≠ p₁ → k ≠ p₂ → k ≠ p₃ →
      Disjoint T₄ ((1155 : ℕ).divisors.image (· * (p₄ * k))) := by
    intro k hck h1 h2 h3 h4
    have hck4 : Nat.Coprime 1155 (p₄ * k) := hcop4.mul_right hck
    simp only [T₄, T₃, T₂, T₁, Finset.disjoint_union_left]
    exact ⟨⟨⟨⟨hX_disj_p4 _ k,
              disjoint_mul_div1155 hcop4 hck4 (by simpa using hne_mul4 1 k h1.symm)⟩,
             disjoint_mul_div1155 hcop_41 hck4 (hne_mul4 p₁ k h2.symm)⟩,
            disjoint_mul_div1155 hcop_42 hck4 (hne_mul4 p₂ k h3.symm)⟩,
           disjoint_mul_div1155 hcop_43 hck4 (hne_mul4 p₃ k h4.symm)⟩
  have hne_12 : p₁ * p₂ ≠ 1 ∧ p₁ * p₂ ≠ p₁ ∧ p₁ * p₂ ≠ p₂ ∧ p₁ * p₂ ≠ p₃ := by
    refine ⟨by nlinarith only [h1151, h12], by nlinarith only [h1151, h12],
      by nlinarith only [h1151, h12], ?_⟩
    intro heq
    have := (Nat.prime_dvd_prime_iff_eq hp₁ hp₃).mp ⟨p₂, by linarith only [heq]⟩
    omega
  have hne_13 : p₁ * p₃ ≠ 1 ∧ p₁ * p₃ ≠ p₁ ∧ p₁ * p₃ ≠ p₂ ∧ p₁ * p₃ ≠ p₃ ∧ p₁ * p₃ ≠ p₁ * p₂ :=
    ⟨by nlinarith only [h1151, h12, h23], by nlinarith only [h1151, h12, h23],
     by nlinarith only [h1151, h12, h23], by nlinarith only [h1151, h12, h23],
     by nlinarith only [h1151, h12, h23]⟩
  have hne_23 : p₂ * p₃ ≠ 1 ∧ p₂ * p₃ ≠ p₁ ∧ p₂ * p₃ ≠ p₂ ∧ p₂ * p₃ ≠ p₃ ∧
      p₂ * p₃ ≠ p₁ * p₂ ∧ p₂ * p₃ ≠ p₁ * p₃ :=
    ⟨by nlinarith only [h1151, h12, h23], by nlinarith only [h1151, h12, h23],
     by nlinarith only [h1151, h12, h23], by nlinarith only [h1151, h12, h23],
     by nlinarith only [h1151, h12, h23], by nlinarith only [h1151, h12, h23]⟩
  have h6_412 : 6 * (p₄ : ℤ) * ((p₁ : ℤ) * (p₂ : ℤ)) ≤ 1149 * (p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ) := by
    have h1 : 6 * (p₄ : ℤ) ≤ 1149 * (p₃ : ℤ) := by omega
    have h2 := mul_le_mul_of_nonneg_right h1 h12_z.le
    linarith only [h2]
  have h6_413 : 6 * (p₄ : ℤ) * ((p₁ : ℤ) * (p₃ : ℤ)) ≤ 1149 * (p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ) := by
    have h1 : 6 * (p₄ : ℤ) ≤ 1149 * (p₂ : ℤ) := by omega
    have h2 := mul_le_mul_of_nonneg_right h1 h13_z.le
    linarith only [h2]
  have h6_423 : 6 * (p₄ : ℤ) * ((p₂ : ℤ) * (p₃ : ℤ)) ≤ 1149 * (p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ) := by
    have h1 : 6 * (p₄ : ℤ) ≤ 1149 * (p₁ : ℤ) := by omega
    have h2 := mul_le_mul_of_nonneg_right h1 h23_z.le
    linarith only [h2]
  -- Step 5: p₄ * p₁ * p₂ * D(1155)
  have hd45 : Disjoint T₄ ((1155 : ℕ).divisors.image (· * (p₄ * (p₁ * p₂)))) :=
    hd_T4 (p₁ * p₂) (hcop1.mul_right hcop2) hne_12.1 hne_12.2.1 hne_12.2.2.1 hne_12.2.2.2
  set T₅ := T₄ ∪ (1155 : ℕ).divisors.image (· * (p₄ * (p₁ * p₂)))
  have hT5 := subSum_union_mul_div1155 (Nat.mul_pos hp₄.pos (Nat.mul_pos hp₁.pos hp₂.pos))
    (by norm_num) (by norm_num) hd45 hT4.1 hT4.2 (by
      push_cast
      have hpos : 66000 ≤ 2304 * ((p₁ : ℤ) * (p₂ : ℤ)) := by nlinarith only [h1151, h12]
      linarith only [hT4_ge_PX, hPX_ge, h6_412, hpos])
  have hT5_sum : ∑ d ∈ T₅, (d : ℤ) =
      (∑ d ∈ T₄, (d : ℤ)) + 2304 * ((p₄ : ℤ) * ((p₁ : ℤ) * (p₂ : ℤ))) := by
    rw [sum_union hd45, sum_image_mul_div1155 (Nat.mul_pos hp₄.pos (Nat.mul_pos hp₁.pos hp₂.pos))]; push_cast; ring
  -- Step 6: p₄ * p₁ * p₃ * D(1155)
  have hd56 : Disjoint T₅ ((1155 : ℕ).divisors.image (· * (p₄ * (p₁ * p₃)))) :=
    Finset.disjoint_union_left.mpr ⟨
      hd_T4 (p₁ * p₃) (hcop1.mul_right hcop3) hne_13.1 hne_13.2.1 hne_13.2.2.1 hne_13.2.2.2.1,
      disjoint_mul_div1155 hcop_412 hcop_413 (hne_mul4 _ _ hne_13.2.2.2.2.symm)⟩
  set T₆ := T₅ ∪ (1155 : ℕ).divisors.image (· * (p₄ * (p₁ * p₃)))
  have hT6 := subSum_union_mul_div1155 (Nat.mul_pos hp₄.pos (Nat.mul_pos hp₁.pos hp₃.pos))
    (by norm_num) (by norm_num) hd56 hT5.1 hT5.2 (by
      rw [hT5_sum]; push_cast
      have hpos1 : 66000 ≤ 2304 * ((p₁ : ℤ) * (p₂ : ℤ)) := by nlinarith only [h1151, h12]
      have hpos2 : 0 ≤ (p₄ : ℤ) * ((p₁ : ℤ) * (p₂ : ℤ)) := by nlinarith only [h12_z, h1151, h12, h23, h34]
      linarith only [hT4_ge_PX, hPX_ge, h6_413, hpos1, hpos2])
  have hT6_sum : ∑ d ∈ T₆, (d : ℤ) =
      (∑ d ∈ T₄, (d : ℤ)) + 2304 * ((p₄ : ℤ) * ((p₁ : ℤ) * (p₂ : ℤ) + (p₁ : ℤ) * (p₃ : ℤ))) := by
    rw [sum_union hd56, hT5_sum, sum_image_mul_div1155 (Nat.mul_pos hp₄.pos (Nat.mul_pos hp₁.pos hp₃.pos))]
    push_cast; ring
  -- Step 7: p₄ * p₂ * p₃ * D(1155)
  have hd67 : Disjoint T₆ ((1155 : ℕ).divisors.image (· * (p₄ * (p₂ * p₃)))) := by
    simp only [T₆, T₅, Finset.disjoint_union_left]
    exact ⟨⟨hd_T4 (p₂ * p₃) (hcop2.mul_right hcop3) hne_23.1 hne_23.2.1 hne_23.2.2.1 hne_23.2.2.2.1,
            disjoint_mul_div1155 hcop_412 hcop_423 (hne_mul4 _ _ hne_23.2.2.2.2.1.symm)⟩,
           disjoint_mul_div1155 hcop_413 hcop_423 (hne_mul4 _ _ hne_23.2.2.2.2.2.symm)⟩
  set T₇ := T₆ ∪ (1155 : ℕ).divisors.image (· * (p₄ * (p₂ * p₃)))
  have hT7 := subSum_union_mul_div1155 (Nat.mul_pos hp₄.pos (Nat.mul_pos hp₂.pos hp₃.pos))
    (by norm_num) (by norm_num) hd67 hT6.1 hT6.2 (by
      rw [hT6_sum]; push_cast
      have hpos1 : 66000 ≤ 2304 * ((p₁ : ℤ) * (p₂ : ℤ)) := by nlinarith only [h1151, h12]
      have hpos2 : 0 ≤ (p₄ : ℤ) * ((p₁ : ℤ) * (p₂ : ℤ) + (p₁ : ℤ) * (p₃ : ℤ)) := by
        nlinarith only [h12_z, h13_z, h1151, h12, h23, h34]
      linarith only [hT4_ge_PX, hPX_ge, h6_423, hpos1, hpos2])
  have hT7_sum : ∑ d ∈ T₇, (d : ℤ) =
      (∑ d ∈ T₄, (d : ℤ)) +
      2304 * ((p₄ : ℤ) * ((p₁ : ℤ) * (p₂ : ℤ) + (p₁ : ℤ) * (p₃ : ℤ) + (p₂ : ℤ) * (p₃ : ℤ))) := by
    rw [sum_union hd67, hT6_sum, sum_image_mul_div1155 (Nat.mul_pos hp₄.pos (Nat.mul_pos hp₂.pos hp₃.pos))]
    push_cast; ring
  -- Step 8: insert X
  have hnot_X_T7 : X ∉ T₇ := by
    simp only [T₇, T₆, T₅, T₄, T₃, T₂, T₁, mem_union, mem_image, not_or, not_exists, not_and]
    refine ⟨⟨⟨⟨⟨⟨⟨fun h => (Nat.mem_properDivisors.mp h).2.ne rfl, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro d _ heq; exact hnot_p4_X ⟨d, by linarith only [heq]⟩
    · intro d _ heq; exact hnot_p4_X ⟨d * p₁, by rw [← heq]; ring⟩
    · intro d _ heq; exact hnot_p4_X ⟨d * p₂, by rw [← heq]; ring⟩
    · intro d _ heq; exact hnot_p4_X ⟨d * p₃, by rw [← heq]; ring⟩
    · intro d _ heq; exact hnot_p4_X ⟨d * (p₁ * p₂), by rw [← heq]; ring⟩
    · intro d _ heq; exact hnot_p4_X ⟨d * (p₁ * p₃), by rw [← heq]; ring⟩
    · intro d _ heq; exact hnot_p4_X ⟨d * (p₂ * p₃), by rw [← heq]; ring⟩
  set T₈ := insert X T₇
  have hX_le : (X : ℤ) ≤ (∑ d ∈ T₇, (d : ℤ)) - 2 * 33000 + 1 := by
    rw [hT7_sum]; push_cast [X]
    have h1 : 6 * (p₃ : ℤ) ≤ 2304 * (p₄ : ℤ) := by omega
    have h2 : 6 * (p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ) ≤ 2304 * ((p₄ : ℤ) * ((p₁ : ℤ) * (p₂ : ℤ))) := by
      have h3 := mul_le_mul_of_nonneg_right h1 h12_z.le
      linarith only [h3]
    have hpos1 : 66000 ≤ 2304 * ((p₁ : ℤ) * (p₂ : ℤ)) := by nlinarith only [h1151, h12]
    have hpos2 : 0 ≤ (p₄ : ℤ) * ((p₁ : ℤ) * (p₃ : ℤ) + (p₂ : ℤ) * (p₃ : ℤ)) := by
      nlinarith only [h13_z, h23_z, h1151, h12, h23, h34]
    linarith only [hT4_ge_PX, hPX_ge, h2, hpos1, hpos2]
  have hT8_cov := subSum_insert_interval hT7.1 X hnot_X_T7 hX_le
  have hT8_gap := subSum_insert_gap (by norm_num) (by norm_num) hT7.1 hT7.2 X hnot_X_T7 hX_le
  have hT8_sum : ∑ d ∈ T₈, (d : ℤ) =
      2304 * ((p₁ : ℤ) + 1) * ((p₂ : ℤ) + 1) * ((p₃ : ℤ) + 1) +
      2304 * ((p₄ : ℤ) * (1 + (p₁ : ℤ) + (p₂ : ℤ) + (p₃ : ℤ) +
        (p₁ : ℤ) * (p₂ : ℤ) + (p₁ : ℤ) * (p₃ : ℤ) + (p₂ : ℤ) * (p₃ : ℤ))) := by
    rw [sum_insert hnot_X_T7, hT7_sum, hT4_sum, hPX]; push_cast [X]; ring
  -- Step 9: p₄ * p₁ * p₂ * p₃ * D_prop(1155)
  have h12_ge : 1151 * 1152 ≤ p₁ * p₂ := by nlinarith only [h1151, h12]
  have h13_ge : 1151 * 1153 ≤ p₁ * p₃ := by nlinarith only [h1151, h12, h23]
  have h23_ge : 1152 * 1153 ≤ p₂ * p₃ := by nlinarith only [h1151, h12, h23]
  have h123_gt_12 : p₁ * p₂ < p₁ * p₂ * p₃ := by nlinarith only [h12_ge, h1151, h12, h23]
  have h123_gt_13 : p₁ * p₃ < p₁ * p₂ * p₃ := by
    have hassoc : p₁ * p₂ * p₃ = p₂ * (p₁ * p₃) := by ring
    nlinarith only [hassoc, h13_ge, h1151, h12]
  have h123_gt_23 : p₂ * p₃ < p₁ * p₂ * p₃ := by
    have hassoc : p₁ * p₂ * p₃ = p₁ * (p₂ * p₃) := by ring
    nlinarith only [hassoc, h23_ge, h1151]
  have h12_gt1 : p₁ < p₁ * p₂ := by nlinarith only [h1151, h12]
  have h12_gt2 : p₂ < p₁ * p₂ := by nlinarith only [h1151, h12]
  have h13_gt3 : p₃ < p₁ * p₃ := by nlinarith only [h1151, h12, h23]
  have hd89 : Disjoint T₈ ((1155 : ℕ).properDivisors.image (· * (p₄ * (p₁ * p₂ * p₃)))) := by
    rw [Finset.disjoint_left]
    intro x hx hmem
    rcases mem_image.mp hmem with ⟨d, hd, rfl⟩
    have hdm : d * (p₄ * (p₁ * p₂ * p₃)) ∈ (1155 : ℕ).divisors.image (· * (p₄ * (p₁ * p₂ * p₃))) :=
      mem_image_of_mem _ (Nat.properDivisors_subset_divisors hd)
    simp only [T₈, T₇, T₆, T₅, mem_insert, mem_union] at hx
    rcases hx with heq | (((hx' | hx') | hx') | hx')
    · exact hnot_p4_X ⟨d * (p₁ * p₂ * p₃), by rw [← heq]; ring⟩
    · exact Finset.disjoint_left.mp (hd_T4 (p₁ * p₂ * p₃) ((hcop1.mul_right hcop2).mul_right hcop3)
        (by omega) (by omega) (by omega) (by omega)) hx' hdm
    · exact Finset.disjoint_left.mp (disjoint_mul_div1155 hcop_412 hcop_4123 (hne_mul4 _ _ (by omega))) hx' hdm
    · exact Finset.disjoint_left.mp (disjoint_mul_div1155 hcop_413 hcop_4123 (hne_mul4 _ _ (by omega))) hx' hdm
    · exact Finset.disjoint_left.mp (disjoint_mul_div1155 hcop_423 hcop_4123 (hne_mul4 _ _ (by omega))) hx' hdm
  set T₉ := T₈ ∪ (1155 : ℕ).properDivisors.image (· * (p₄ * (p₁ * p₂ * p₃)))
  have h2_4123 : 2 * ((p₄ * (p₁ * p₂ * p₃) : ℕ) : ℤ) ≤ (∑ d ∈ T₈, (d : ℤ)) - 2 * 33000 + 1 := by
    rw [hT8_sum]; push_cast
    have hA : (p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ) ≤ 3473 * ((p₁ : ℤ) * (p₂ : ℤ)) := by
      nlinarith only [h12_z, hp3_hi]
    have hB : (p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ) ≤ 2310 * ((p₁ : ℤ) * (p₃ : ℤ)) := by
      have hassoc : (p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ) = (p₂ : ℤ) * ((p₁ : ℤ) * (p₃ : ℤ)) := by ring
      nlinarith only [hassoc, h13_z, hp2_hi]
    have hC : (p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ) ≤ 1922 * ((p₂ : ℤ) * (p₃ : ℤ)) := by
      have hassoc : (p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ) = (p₁ : ℤ) * ((p₂ : ℤ) * (p₃ : ℤ)) := by ring
      nlinarith only [hassoc, h23_z, hp1_hi]
    have hinv : 2 * ((p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ)) ≤
        2304 * ((p₁ : ℤ) * (p₂ : ℤ) + (p₁ : ℤ) * (p₃ : ℤ) + (p₂ : ℤ) * (p₃ : ℤ)) := by
      have h1 : 2304 * 2310 * 1922 * ((p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ)) ≤
          2304 * 2310 * 1922 * 3473 * ((p₁ : ℤ) * (p₂ : ℤ)) := by linarith only [hA]
      have h2 : 2304 * 3473 * 1922 * ((p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ)) ≤
          2304 * 2310 * 1922 * 3473 * ((p₁ : ℤ) * (p₃ : ℤ)) := by linarith only [hB]
      have h3 : 2304 * 3473 * 2310 * ((p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ)) ≤
          2304 * 2310 * 1922 * 3473 * ((p₂ : ℤ) * (p₃ : ℤ)) := by linarith only [hC]
      have hpos123 : 0 ≤ (p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ) := by nlinarith only [h12_z, h1151, h12, h23]
      linarith only [h1, h2, h3, hpos123]
    have hinv4 := mul_le_mul_of_nonneg_left hinv (by omega : (0 : ℤ) ≤ (p₄ : ℤ))
    have hpos1 : 66000 ≤ 2304 * ((p₄ : ℤ) * (1 + (p₁ : ℤ) + (p₂ : ℤ) + (p₃ : ℤ))) := by
      nlinarith only [h1151, h12, h23, h34]
    have hpos2 : 0 ≤ 2304 * ((p₁ : ℤ) + 1) * ((p₂ : ℤ) + 1) * ((p₃ : ℤ) + 1) := by
      have h1 : 0 ≤ ((p₁ : ℤ) + 1) * ((p₂ : ℤ) + 1) := by nlinarith only [h1151, h12]
      nlinarith only [h1, h1151, h12, h23]
    linarith only [hinv4, hpos1, hpos2]
  have h4123_pos : 0 < p₄ * (p₁ * p₂ * p₃) :=
    Nat.mul_pos hp₄.pos (Nat.mul_pos (Nat.mul_pos hp₁.pos hp₂.pos) hp₃.pos)
  have hT9 := subSum_union_mul_prop1155 h4123_pos (by norm_num) (by norm_num) hd89 hT8_cov hT8_gap h2_4123
  have hT9_sub : T₉ ⊆ Y.properDivisors := by
    have h12_pos : 0 < p₁ * p₂ := Nat.mul_pos hp₁.pos hp₂.pos
    have h13_pos : 0 < p₁ * p₃ := Nat.mul_pos hp₁.pos hp₃.pos
    have h23_pos : 0 < p₂ * p₃ := Nat.mul_pos hp₂.pos hp₃.pos
    have h123_pos : 0 < p₁ * p₂ * p₃ := Nat.mul_pos h12_pos hp₃.pos
    intro x hx
    simp only [T₉, T₈, T₇, T₆, T₅, T₄, T₃, T₂, T₁, mem_union, mem_insert, mem_image] at hx
    rcases hx with (rfl | (((((((hx' | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩) |
      ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩)) | ⟨d, hd, rfl⟩
    · refine Nat.mem_properDivisors.mpr ⟨⟨p₄, rfl⟩, ?_⟩
      have : X * 1 < X * p₄ := Nat.mul_lt_mul_of_pos_left (by omega) hX_pos
      simpa [Y] using this
    · rcases Nat.mem_properDivisors.mp hx' with ⟨hdvd, hlt⟩
      refine Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hdvd p₄, ?_⟩
      have : X * 1 < X * p₄ := Nat.mul_lt_mul_of_pos_left (by omega) hX_pos
      have : Y = X * p₄ := rfl
      omega
    · rcases (Nat.mem_divisors.mp hd).1 with ⟨t, ht⟩
      have hdle := Nat.le_of_dvd (by norm_num) (Nat.mem_divisors.mp hd).1
      refine Nat.mem_properDivisors.mpr ⟨⟨t * (p₁ * p₂ * p₃), by dsimp [Y]; linear_combination p₁ * p₂ * p₃ * p₄ * ht⟩, ?_⟩
      have h1 : d * p₄ ≤ 1155 * p₄ := Nat.mul_le_mul_right _ hdle
      have h2 : (1155 * p₄) * 1 < (1155 * p₄) * (p₁ * p₂ * p₃) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (by norm_num) hp₄.pos)
      have h3 : Y = (1155 * p₄) * (p₁ * p₂ * p₃) := by dsimp [Y]; ring
      omega
    · rcases (Nat.mem_divisors.mp hd).1 with ⟨t, ht⟩
      have hdle := Nat.le_of_dvd (by norm_num) (Nat.mem_divisors.mp hd).1
      refine Nat.mem_properDivisors.mpr ⟨⟨t * (p₂ * p₃), by dsimp [Y]; linear_combination p₁ * p₂ * p₃ * p₄ * ht⟩, ?_⟩
      have h1 : d * (p₄ * p₁) ≤ 1155 * (p₄ * p₁) := Nat.mul_le_mul_right _ hdle
      have h2 : (1155 * (p₄ * p₁)) * 1 < (1155 * (p₄ * p₁)) * (p₂ * p₃) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (by norm_num) (Nat.mul_pos hp₄.pos hp₁.pos))
      have h3 : Y = (1155 * (p₄ * p₁)) * (p₂ * p₃) := by dsimp [Y]; ring
      omega
    · rcases (Nat.mem_divisors.mp hd).1 with ⟨t, ht⟩
      have hdle := Nat.le_of_dvd (by norm_num) (Nat.mem_divisors.mp hd).1
      refine Nat.mem_properDivisors.mpr ⟨⟨t * (p₁ * p₃), by dsimp [Y]; linear_combination p₁ * p₂ * p₃ * p₄ * ht⟩, ?_⟩
      have h1 : d * (p₄ * p₂) ≤ 1155 * (p₄ * p₂) := Nat.mul_le_mul_right _ hdle
      have h2 : (1155 * (p₄ * p₂)) * 1 < (1155 * (p₄ * p₂)) * (p₁ * p₃) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (by norm_num) (Nat.mul_pos hp₄.pos hp₂.pos))
      have h3 : Y = (1155 * (p₄ * p₂)) * (p₁ * p₃) := by dsimp [Y]; ring
      omega
    · rcases (Nat.mem_divisors.mp hd).1 with ⟨t, ht⟩
      have hdle := Nat.le_of_dvd (by norm_num) (Nat.mem_divisors.mp hd).1
      refine Nat.mem_properDivisors.mpr ⟨⟨t * (p₁ * p₂), by dsimp [Y]; linear_combination p₁ * p₂ * p₃ * p₄ * ht⟩, ?_⟩
      have h1 : d * (p₄ * p₃) ≤ 1155 * (p₄ * p₃) := Nat.mul_le_mul_right _ hdle
      have h2 : (1155 * (p₄ * p₃)) * 1 < (1155 * (p₄ * p₃)) * (p₁ * p₂) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (by norm_num) (Nat.mul_pos hp₄.pos hp₃.pos))
      have h3 : Y = (1155 * (p₄ * p₃)) * (p₁ * p₂) := by dsimp [Y]; ring
      omega
    · rcases (Nat.mem_divisors.mp hd).1 with ⟨t, ht⟩
      have hdle := Nat.le_of_dvd (by norm_num) (Nat.mem_divisors.mp hd).1
      refine Nat.mem_properDivisors.mpr ⟨⟨t * p₃, by dsimp [Y]; linear_combination p₁ * p₂ * p₃ * p₄ * ht⟩, ?_⟩
      have h1 : d * (p₄ * (p₁ * p₂)) ≤ 1155 * (p₄ * (p₁ * p₂)) := Nat.mul_le_mul_right _ hdle
      have h2 : (1155 * (p₄ * (p₁ * p₂))) * 1 < (1155 * (p₄ * (p₁ * p₂))) * p₃ :=
        Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (by norm_num) (Nat.mul_pos hp₄.pos h12_pos))
      have h3 : Y = (1155 * (p₄ * (p₁ * p₂))) * p₃ := by dsimp [Y]; ring
      omega
    · rcases (Nat.mem_divisors.mp hd).1 with ⟨t, ht⟩
      have hdle := Nat.le_of_dvd (by norm_num) (Nat.mem_divisors.mp hd).1
      refine Nat.mem_properDivisors.mpr ⟨⟨t * p₂, by dsimp [Y]; linear_combination p₁ * p₂ * p₃ * p₄ * ht⟩, ?_⟩
      have h1 : d * (p₄ * (p₁ * p₃)) ≤ 1155 * (p₄ * (p₁ * p₃)) := Nat.mul_le_mul_right _ hdle
      have h2 : (1155 * (p₄ * (p₁ * p₃))) * 1 < (1155 * (p₄ * (p₁ * p₃))) * p₂ :=
        Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (by norm_num) (Nat.mul_pos hp₄.pos h13_pos))
      have h3 : Y = (1155 * (p₄ * (p₁ * p₃))) * p₂ := by dsimp [Y]; ring
      omega
    · rcases (Nat.mem_divisors.mp hd).1 with ⟨t, ht⟩
      have hdle := Nat.le_of_dvd (by norm_num) (Nat.mem_divisors.mp hd).1
      refine Nat.mem_properDivisors.mpr ⟨⟨t * p₁, by dsimp [Y]; linear_combination p₁ * p₂ * p₃ * p₄ * ht⟩, ?_⟩
      have h1 : d * (p₄ * (p₂ * p₃)) ≤ 1155 * (p₄ * (p₂ * p₃)) := Nat.mul_le_mul_right _ hdle
      have h2 : (1155 * (p₄ * (p₂ * p₃))) * 1 < (1155 * (p₄ * (p₂ * p₃))) * p₁ :=
        Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (by norm_num) (Nat.mul_pos hp₄.pos h23_pos))
      have h3 : Y = (1155 * (p₄ * (p₂ * p₃))) * p₁ := by dsimp [Y]; ring
      omega
    · rcases (Nat.mem_properDivisors.mp hd).1 with ⟨t, ht⟩
      have hdlt := (Nat.mem_properDivisors.mp hd).2
      refine Nat.mem_properDivisors.mpr ⟨⟨t, by dsimp [Y]; linear_combination p₁ * p₂ * p₃ * p₄ * ht⟩, ?_⟩
      have h1 : d * (p₄ * (p₁ * p₂ * p₃)) < 1155 * (p₄ * (p₁ * p₂ * p₃)) :=
        Nat.mul_lt_mul_of_pos_right hdlt h4123_pos
      have h2 : Y = 1155 * (p₄ * (p₁ * p₂ * p₃)) := by dsimp [Y]; ring
      omega
  have hT9_sum : (∑ d ∈ T₉, (d : ℤ)) = ∑ d ∈ Y.properDivisors, (d : ℤ) := by
    have h1 : ∑ d ∈ T₉, (d : ℤ) =
        2304 * ((p₁ : ℤ) + 1) * ((p₂ : ℤ) + 1) * ((p₃ : ℤ) + 1) +
        2304 * ((p₄ : ℤ) * (1 + (p₁ : ℤ) + (p₂ : ℤ) + (p₃ : ℤ) +
          (p₁ : ℤ) * (p₂ : ℤ) + (p₁ : ℤ) * (p₃ : ℤ) + (p₂ : ℤ) * (p₃ : ℤ))) +
        1149 * ((p₄ : ℤ) * ((p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ))) := by
      rw [sum_union hd89, hT8_sum, sum_image_mul_prop1155 h4123_pos]; push_cast; ring
    have hY_pos : 0 < Y := Nat.mul_pos hX_pos hp₄.pos
    have hSP := sum_properDivisors_add_self hY_pos
    have hsig_Y : sigma 1 Y = 2304 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1) * (p₄ + 1) := by
      have hYeq : Y = X * p₄ := rfl
      have hcopX4 : Nat.Coprime X p₄ :=
        (((hcop4.mul_left hc14).mul_left hc24).mul_left hc34)
      rw [hYeq, isMultiplicative_sigma.map_mul_of_coprime hcopX4, hsig_X, sigma_prime_val hp₄]
    rw [hsig_Y] at hSP
    push_cast [Y] at hSP
    linarith only [h1, hSP]
  have hT9_eq : T₉ = Y.properDivisors := by
    have hnat : ∑ d ∈ T₉, d = ∑ d ∈ Y.properDivisors, d := by
      apply Int.ofNat.inj
      change ((∑ d ∈ T₉, d : ℕ) : ℤ) = ((∑ d ∈ Y.properDivisors, d : ℕ) : ℤ)
      rw [Nat.cast_sum, Nat.cast_sum]
      exact hT9_sum
    exact finset_eq_of_subset_of_sum_eq hT9_sub hnat (fun d hd => Nat.pos_of_mem_properDivisors hd)
  rw [← hT9_eq]
  exact hT9

/-- Combining the 3-prime base and 4th-factor lifting: for every `b = 1155 * p₁ * p₂ * p₃ * r`
arising from `structure_p1_ge_1144`, `b.properDivisors` covers `[33000, P(b) - 33000]` with gap `≤ 6`,
so `hcert 33000 6` yields `E < 33000` (and `gcd(σ(b), 2b) < 33000`). -/
private lemma excess_lt_33000_of_structure {p₁ p₂ p₃ r q : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (h1151 : 1151 ≤ p₁) (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h3q : p₃ < q)
    (hp1_hi : p₁ ≤ 1922) (hp2_hi : p₂ ≤ 2310) (hp3_hi : p₃ ≤ 3473)
    (hr_cases : r = 1 ∨ r = p₁ ∨ r = p₂ ∨ r = p₃ ∨ (r.Prime ∧ p₃ < r ∧ r < q))
    (hn_lt : 1155 * (p₁ * p₂ * p₃ * r) * q < 10 ^ 21)
    (hdef_b : (1155 * (p₁ * p₂ * p₃ * r)).Deficient)
    (hcert : ∀ L g : ℤ, 1 ≤ L → 1 ≤ g →
      (2 * g + 1) * (2 * L + 8 * g + 8) ≤ ∑ d ∈ (1155 * (p₁ * p₂ * p₃ * r)).properDivisors, (d : ℤ) →
      2 ≤ ((1155 * (p₁ * p₂ * p₃ * r) : ℕ) : ℤ) - ∑ d ∈ (1155 * (p₁ * p₂ * p₃ * r)).properDivisors, (d : ℤ) →
      (∀ y : ℤ, L ≤ y → y ≤ (∑ d ∈ (1155 * (p₁ * p₂ * p₃ * r)).properDivisors, (d : ℤ)) - L →
        SubSum (1155 * (p₁ * p₂ * p₃ * r)).properDivisors y) →
      (∀ k : ℤ, 0 ≤ k → k < ∑ d ∈ (1155 * (p₁ * p₂ * p₃ * r)).properDivisors, (d : ℤ) →
        ∃ i : ℤ, SubSum (1155 * (p₁ * p₂ * p₃ * r)).properDivisors i ∧ k - g < i ∧ i ≤ k) →
      ((sigma 1 (1155 * (p₁ * p₂ * p₃ * r) * q) : ℤ) - 2 * ((1155 * (p₁ * p₂ * p₃ * r) * q : ℕ) : ℤ)) < L ∧
        (Nat.gcd (sigma 1 (1155 * (p₁ * p₂ * p₃ * r))) (2 * (1155 * (p₁ * p₂ * p₃ * r))) : ℤ) < L) :
    ((sigma 1 (1155 * (p₁ * p₂ * p₃ * r) * q) : ℤ) - 2 * ((1155 * (p₁ * p₂ * p₃ * r) * q : ℕ) : ℤ)) < 33000 := by
  set X := 1155 * p₁ * p₂ * p₃
  set b := 1155 * (p₁ * p₂ * p₃ * r)
  have hbase := subSum_proper_1155_p123 hp₁ hp₂ hp₃ h1151 h12 h23 hp1_hi hp2_hi hp3_hi
  have hinv_123 : 2 * (p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ) ≤
      2304 * ((p₂ : ℤ) * (p₃ : ℤ) + (p₁ : ℤ) * (p₃ : ℤ) + (p₁ : ℤ) * (p₂ : ℤ)) := by
    have h12_z : 0 < (p₁ : ℤ) * (p₂ : ℤ) := by nlinarith only [h1151, h12]
    have h13_z : 0 < (p₁ : ℤ) * (p₃ : ℤ) := by nlinarith only [h1151, h12, h23]
    have h23_z : 0 < (p₂ : ℤ) * (p₃ : ℤ) := by nlinarith only [h1151, h12, h23]
    have hA : (p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ) ≤ 3473 * ((p₁ : ℤ) * (p₂ : ℤ)) := by
      nlinarith only [h12_z, hp3_hi]
    have hB : (p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ) ≤ 2310 * ((p₁ : ℤ) * (p₃ : ℤ)) := by
      have hassoc : (p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ) = (p₂ : ℤ) * ((p₁ : ℤ) * (p₃ : ℤ)) := by ring
      nlinarith only [hassoc, h13_z, hp2_hi]
    have hC : (p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ) ≤ 1922 * ((p₂ : ℤ) * (p₃ : ℤ)) := by
      have hassoc : (p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ) = (p₁ : ℤ) * ((p₂ : ℤ) * (p₃ : ℤ)) := by ring
      nlinarith only [hassoc, h23_z, hp1_hi]
    have h1 : 2304 * 2310 * 1922 * ((p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ)) ≤
        2304 * 2310 * 1922 * 3473 * ((p₁ : ℤ) * (p₂ : ℤ)) := by linarith only [hA]
    have h2 : 2304 * 3473 * 1922 * ((p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ)) ≤
        2304 * 2310 * 1922 * 3473 * ((p₁ : ℤ) * (p₃ : ℤ)) := by linarith only [hB]
    have h3 : 2304 * 3473 * 2310 * ((p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ)) ≤
        2304 * 2310 * 1922 * 3473 * ((p₂ : ℤ) * (p₃ : ℤ)) := by linarith only [hC]
    have hpos123 : 0 ≤ (p₁ : ℤ) * (p₂ : ℤ) * (p₃ : ℤ) := by nlinarith only [h12_z, h1151, h12, h23]
    linarith only [h1, h2, h3, hpos123]
  have hcov_gap :
      (∀ y : ℤ, 33000 ≤ y → y ≤ (∑ d ∈ b.properDivisors, (d : ℤ)) - 33000 → SubSum b.properDivisors y) ∧
      (∀ t : ℤ, 0 ≤ t → t < ∑ d ∈ b.properDivisors, (d : ℤ) →
        ∃ i : ℤ, SubSum b.properDivisors i ∧ t - 6 < i ∧ i ≤ t) := by
    rcases hr_cases with hr0' | hr1 | hr2 | hr3 | ⟨hrp, h3r, hrq⟩
    · have hbeq : b = X := by dsimp [b, X]; rw [hr0']; ring
      rw [hbeq]; exact hbase
    · have hbeq : b = 1155 * p₁ * p₂ * p₃ * p₁ := by dsimp [b]; rw [hr1]; ring
      rw [hbeq]
      exact subSum_lift_square_prime hp₁ hp₂ hp₃ h1151 (by omega) (by omega)
        (by omega) (by omega) hp3_hi (by omega) (by omega) (by omega) hinv_123 hbase.1 hbase.2
    · have hbeq : b = 1155 * p₂ * p₁ * p₃ * p₂ := by dsimp [b]; rw [hr2]; ring
      have hXeq : 1155 * p₂ * p₁ * p₃ = X := by dsimp [X]; ring
      rw [hbeq]
      exact subSum_lift_square_prime hp₂ hp₁ hp₃ (by omega) h1151 (by omega)
        (by omega) (by omega) hp3_hi (by omega) (by omega) (by omega)
        (by linarith only [hinv_123]) (by rw [hXeq]; exact hbase.1) (by rw [hXeq]; exact hbase.2)
    · have hbeq : b = 1155 * p₃ * p₁ * p₂ * p₃ := by dsimp [b]; rw [hr3]; ring
      have hXeq : 1155 * p₃ * p₁ * p₂ = X := by dsimp [X]; ring
      rw [hbeq]
      exact subSum_lift_square_prime hp₃ hp₁ hp₂ (by omega) h1151 (by omega)
        hp3_hi (by omega) (by omega) (by omega) (by omega) (by omega)
        (by linarith only [hinv_123]) (by rw [hXeq]; exact hbase.1) (by rw [hXeq]; exact hbase.2)
    · have hr_hi : r ≤ 24000 := by
        by_contra hgt'
        have hgt : 24000 < r := by omega
        have h12_ge : 1151 * 1153 ≤ p₁ * p₂ := by
          have hp2_ge : 1153 ≤ p₂ := prime_ge_1153_of_gt_1151 hp₂ (by omega)
          nlinarith only [h1151, hp2_ge]
        have hp3_ge : 1163 ≤ p₃ := prime_ge_1163_of_gt_1153 hp₃ (by
          have := prime_ge_1153_of_gt_1151 hp₂ (by omega); omega)
        have h123_ge : 1151 * 1153 * 1163 ≤ p₁ * p₂ * p₃ := by nlinarith only [h12_ge, hp3_ge]
        have hrq_ge : 24001 * 24001 ≤ r * q := by nlinarith only [hgt, hrq]
        have hprod : 1155 * (1151 * 1153 * 1163) * (24001 * 24001) ≤ 1155 * (p₁ * p₂ * p₃ * r) * q := by
          have h1 : 1155 * (p₁ * p₂ * p₃ * r) * q = 1155 * (p₁ * p₂ * p₃) * (r * q) := by ring
          rw [h1]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left 1155 h123_ge) hrq_ge
        dsimp only [b] at hn_lt
        omega
      have hbeq : b = 1155 * p₁ * p₂ * p₃ * r := by dsimp [b]; ring
      rw [hbeq]
      exact subSum_lift_fourth_prime hp₁ hp₂ hp₃ hrp h1151 h12 h23 h3r hp1_hi hp2_hi hp3_hi hr_hi
        hbase.1 hbase.2
  have hr_pos : 0 < r := by
    rcases hr_cases with rfl | rfl | rfl | rfl | ⟨hrp, _, _⟩
    · norm_num
    · exact hp₁.pos
    · exact hp₂.pos
    · exact hp₃.pos
    · exact hrp.pos
  have hX_pos : 0 < X := by have := hp₁.pos; have := hp₂.pos; have := hp₃.pos; positivity
  have hb_pos : 0 < b := by
    have : b = X * r := by dsimp [b, X]; ring
    rw [this]; exact Nat.mul_pos hX_pos hr_pos
  have hPb_ge : (13 : ℤ) * (2 * 33000 + 8 * 6 + 8) ≤ ∑ d ∈ b.properDivisors, (d : ℤ) := by
    have hbeq : b = 1155 * (p₁ * p₂ * p₃ * r) := rfl
    have h1 := sum_properDivisors_ge_mul (a := 1155) (b := p₁ * p₂ * p₃ * r) (by norm_num)
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp₁.pos hp₂.pos) hp₃.pos) hr_pos)
    rw [sum_properDivisors_1155] at h1
    have h12_ge : 1151 * 1152 ≤ p₁ * p₂ := by nlinarith only [h1151, h12]
    have h123_ge : 1151 * 1152 * 1153 ≤ p₁ * p₂ * p₃ := by nlinarith only [h12_ge, h1151, h12, h23]
    have hm_ge : 1151 * 1152 * 1153 ≤ p₁ * p₂ * p₃ * r := by nlinarith only [h123_ge, hr_pos]
    have hm_z : (1528822656 : ℤ) ≤ ((p₁ * p₂ * p₃ * r : ℕ) : ℤ) := by exact_mod_cast hm_ge
    dsimp only [b]
    linarith only [h1, hm_z]
  have hdef_gap : 2 ≤ (b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ) := by
    have hcop_m : Nat.Coprime 1155 (p₁ * p₂ * p₃ * r) := by
      have h1 := coprime_1155_of_prime_ge_1151 hp₁ h1151
      have h2 := coprime_1155_of_prime_ge_1151 hp₂ (by omega)
      have h3 := coprime_1155_of_prime_ge_1151 hp₃ (by omega)
      have h4 : Nat.Coprime 1155 r := by
        rcases hr_cases with rfl | rfl | rfl | rfl | ⟨hrp, h3r, _⟩
        · simp
        · exact h1
        · exact h2
        · exact h3
        · exact coprime_1155_of_prime_ge_1151 hrp (by omega)
      exact ((h1.mul_right h2).mul_right h3).mul_right h4
    have h6 := two_mul_sub_sigma_ge_six_cop hcop_m
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp₁.pos hp₂.pos) hp₃.pos) hr_pos) hdef_b
    have hSP := sum_properDivisors_add_self hb_pos
    linarith only [h6, hSP]
  exact (hcert 33000 6 (by norm_num) (by norm_num) hPb_ge hdef_gap hcov_gap.1 hcov_gap.2).1


/- ### Section 5c: Closing `30 ≤ E < 33000`, `E % 12 = 6` -/

private def checkPow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => checkPow2 f d lo && checkPow2 f d (lo + 2 ^ d)

private lemma checkPow2_sound {f : ℕ → Bool} {d lo n : ℕ}
    (h : checkPow2 f d lo = true) (hlo : lo ≤ n) (hhi : n < lo + 2 ^ d) :
    f n = true := by
  induction d generalizing lo with
  | zero =>
    have : n = lo := by omega
    subst this; exact h
  | succ d ih =>
    simp only [checkPow2, Bool.and_eq_true] at h
    by_cases hlt : n < lo + 2 ^ d
    · exact ih h.1 hlo hlt
    · exact ih h.2 (by omega) (by rw [pow_succ] at hhi; omega)

private def isPrimeSmall (n : ℕ) : Bool :=
  decide (2 ≤ n) &&
  (n == 2 || n % 2 != 0) && (n == 3 || n % 3 != 0) && (n == 5 || n % 5 != 0) &&
  (n == 7 || n % 7 != 0) && (n == 11 || n % 11 != 0) && (n == 13 || n % 13 != 0) &&
  (n == 17 || n % 17 != 0) && (n == 19 || n % 19 != 0) && (n == 23 || n % 23 != 0) &&
  (n == 29 || n % 29 != 0) && (n == 31 || n % 31 != 0) && (n == 37 || n % 37 != 0) &&
  (n == 41 || n % 41 != 0) && (n == 43 || n % 43 != 0) && (n == 47 || n % 47 != 0) &&
  (n == 53 || n % 53 != 0) && (n == 59 || n % 59 != 0)

private lemma prime_mod_or_eq {p r : ℕ} (hp : p.Prime) (hr : r.Prime) :
    (p == r || p % r != 0) = true := by
  by_cases h : p % r = 0
  · have hdvd : r ∣ p := Nat.dvd_of_mod_eq_zero h
    have heq : p = r := ((Nat.prime_dvd_prime_iff_eq hr hp).mp hdvd).symm
    simp [heq]
  · simp [h]

private lemma isPrimeSmall_of_prime {p : ℕ} (hp : p.Prime) : isPrimeSmall p = true := by
  unfold isPrimeSmall
  have h2 : decide (2 ≤ p) = true := decide_eq_true hp.two_le
  simp only [h2,
    prime_mod_or_eq hp (by norm_num : Nat.Prime 2),
    prime_mod_or_eq hp (by norm_num : Nat.Prime 3),
    prime_mod_or_eq hp (by norm_num : Nat.Prime 5),
    prime_mod_or_eq hp (by norm_num : Nat.Prime 7),
    prime_mod_or_eq hp (by norm_num : Nat.Prime 11),
    prime_mod_or_eq hp (by norm_num : Nat.Prime 13),
    prime_mod_or_eq hp (by norm_num : Nat.Prime 17),
    prime_mod_or_eq hp (by norm_num : Nat.Prime 19),
    prime_mod_or_eq hp (by norm_num : Nat.Prime 23),
    prime_mod_or_eq hp (by norm_num : Nat.Prime 29),
    prime_mod_or_eq hp (by norm_num : Nat.Prime 31),
    prime_mod_or_eq hp (by norm_num : Nat.Prime 37),
    prime_mod_or_eq hp (by norm_num : Nat.Prime 41),
    prime_mod_or_eq hp (by norm_num : Nat.Prime 43),
    prime_mod_or_eq hp (by norm_num : Nat.Prime 47),
    prime_mod_or_eq hp (by norm_num : Nat.Prime 53),
    prime_mod_or_eq hp (by norm_num : Nat.Prime 59),
    Bool.and_true]

private lemma quad_ratio_mono {B0 S0 x y : ℕ} (hx : 0 < x) (hxy : x ≤ y)
    (h : S0 * (x + 1) * (x + 1) ≤ B0 * x * x) :
    S0 * (y + 1) * (y + 1) ≤ B0 * y * y := by
  have h1 : x * (y + 1) ≤ (x + 1) * y := by nlinarith only [hxy]
  have h2 : (x * (y + 1)) ^ 2 ≤ ((x + 1) * y) ^ 2 := Nat.pow_le_pow_left h1 2
  have h3 : S0 * (x * (y + 1)) ^ 2 ≤ S0 * ((x + 1) * y) ^ 2 := Nat.mul_le_mul_left S0 h2
  have h4 : S0 * ((x + 1) * y) ^ 2 = (S0 * (x + 1) * (x + 1)) * (y * y) := by ring
  have h5 : (S0 * (x + 1) * (x + 1)) * (y * y) ≤ (B0 * x * x) * (y * y) := Nat.mul_le_mul_right _ h
  have h6 : (B0 * x * x) * (y * y) = (B0 * y * y) * (x * x) := by ring
  have h7 : S0 * (x * (y + 1)) ^ 2 = (S0 * (y + 1) * (y + 1)) * (x * x) := by ring
  have h8 : (S0 * (y + 1) * (y + 1)) * (x * x) ≤ (B0 * y * y) * (x * x) := by
    linarith only [h3, h4, h5, h6, h7]
  exact Nat.le_of_mul_le_mul_right h8 (Nat.mul_pos hx hx)

private def checkP4One (B0 S0 D E6 p4 : ℕ) : Bool :=
  if p4 % 5 == 0 || p4 % 7 == 0 || p4 % 11 == 0 then true
  else if B0 * p4 * p4 ≥ S0 * (p4 + 1) * (p4 + 1) then true
  else if D * p4 ≤ S0 then true
  else (S0 * (p4 + 1) - E6) % (D * p4 - S0) != 0

private def checkP4Pow2 (B0 S0 D E6 : ℕ) : ℕ → ℕ → Bool
  | 0, k =>
    let p4a := 6 * k + 1
    if B0 * p4a * p4a ≥ S0 * (p4a + 1) * (p4a + 1) then true
    else checkP4One B0 S0 D E6 p4a && checkP4One B0 S0 D E6 (6 * k + 5)
  | d + 1, k =>
    let p4a := 6 * k + 1
    if B0 * p4a * p4a ≥ S0 * (p4a + 1) * (p4a + 1) then true
    else checkP4Pow2 B0 S0 D E6 d k && checkP4Pow2 B0 S0 D E6 d (k + 2 ^ d)

private def checkP4Range (B0 S0 D E6 d lo : ℕ) : Bool :=
  let p4_end := 6 * (lo + 2 ^ d) + 1
  decide (S0 * (p4_end + 1) * (p4_end + 1) ≤ B0 * p4_end * p4_end) &&
    checkP4Pow2 B0 S0 D E6 d lo

private lemma checkP4Pow2_sound {B0 S0 D E6 d lo k p4 : ℕ}
    (h : checkP4Pow2 B0 S0 D E6 d lo = true)
    (hlo : lo ≤ k) (hhi : k < lo + 2 ^ d)
    (hp4_eq : p4 = 6 * k + 1 ∨ p4 = 6 * k + 5)
    (hquad : B0 * p4 * p4 < S0 * (p4 + 1) * (p4 + 1)) :
    checkP4One B0 S0 D E6 p4 = true := by
  induction d generalizing lo with
  | zero =>
    have hk : k = lo := by omega
    subst hk
    unfold checkP4Pow2 at h
    dsimp only at h
    split_ifs at h with hcut
    · exfalso
      have hmono := quad_ratio_mono (by omega : 0 < 6 * k + 1) (by omega : 6 * k + 1 ≤ p4) hcut
      omega
    · simp only [Bool.and_eq_true] at h
      rcases hp4_eq with rfl | rfl
      · exact h.1
      · exact h.2
  | succ d ih =>
    unfold checkP4Pow2 at h
    dsimp only at h
    split_ifs at h with hcut
    · exfalso
      have hmono := quad_ratio_mono (by omega : 0 < 6 * lo + 1) (by omega : 6 * lo + 1 ≤ p4) hcut
      omega
    · simp only [Bool.and_eq_true] at h
      by_cases hlt : k < lo + 2 ^ d
      · exact ih h.1 hlo hlt
      · exact ih h.2 (by omega) (by rw [pow_succ] at hhi; omega)

private lemma checkP4Range_contra {p₁ p₂ p₃ p₄ q E6 d lo : ℕ}
    (hp₄ : p₄.Prime) (hp4_ge : 13 ≤ p₄) (hp4_lo : 6 * lo + 1 ≤ p₄)
    (hquad : (385 * p₁ * p₂ * p₃) * p₄ * p₄ < (384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1)) * (p₄ + 1) * (p₄ + 1))
    (hdef : 384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1) * (p₄ + 1) < 385 * p₁ * p₂ * p₃ * p₄)
    (hEeq : (E6 : ℤ) = ((384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1) * (p₄ + 1) : ℕ) : ℤ) * ((q : ℤ) + 1) -
      ((385 * p₁ * p₂ * p₃ * p₄ : ℕ) : ℤ) * (q : ℤ))
    (hchk : checkP4Range (385 * p₁ * p₂ * p₃) (384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1))
      (385 * p₁ * p₂ * p₃ - 384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1)) E6 d lo = true) :
    False := by
  set B0 := 385 * p₁ * p₂ * p₃
  set S0 := 384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1)
  set D := B0 - S0
  unfold checkP4Range at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hp4_lt : p₄ < 6 * (lo + 2 ^ d) + 1 := by
    by_contra hge
    have hmono := quad_ratio_mono (by omega : 0 < 6 * (lo + 2 ^ d) + 1) (by omega : 6 * (lo + 2 ^ d) + 1 ≤ p₄) hchk.1
    omega
  have hp4_mod6 : p₄ % 6 = 1 ∨ p₄ % 6 = 5 := by
    have h2 : p₄ % 2 ≠ 0 := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 2) hp₄).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    have h3 : p₄ % 3 ≠ 0 := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hp₄).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    omega
  set k := p₄ / 6
  have hp4_eq : p₄ = 6 * k + 1 ∨ p₄ = 6 * k + 5 := by omega
  have h1 := checkP4Pow2_sound hchk.2 (by omega : lo ≤ k) (by omega : k < lo + 2 ^ d) hp4_eq hquad
  unfold checkP4One at h1
  have hm5 : p₄ % 5 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 5) hp₄).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have hm7 : p₄ % 7 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 7) hp₄).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have hm11 : p₄ % 11 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 11) hp₄).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have hB0_gt_S0 : S0 < B0 := by nlinarith only [hdef, hp4_ge]
  have hDp4_gt : S0 < D * p₄ := by
    have h1' : B0 * p₄ = (D + S0) * p₄ := by rw [Nat.sub_add_cancel hB0_gt_S0.le]
    nlinarith only [hdef, h1']
  have hif1 : (p₄ % 5 == 0 || p₄ % 7 == 0 || p₄ % 11 == 0) = false := by simp [hm5, hm7, hm11]
  have hif2 : ¬ (B0 * p₄ * p₄ ≥ S0 * (p₄ + 1) * (p₄ + 1)) := by omega
  have hif3 : ¬ (D * p₄ ≤ S0) := by omega
  simp only [hif1, Bool.false_eq_true, ↓reduceIte, hif2, hif3, bne_iff_ne, ne_eq] at h1
  -- Now prove (S0 * (p₄ + 1) - E6) % (D * p₄ - S0) = 0 from hEeq!
  have hnum_eq : S0 * (p₄ + 1) - E6 = q * (D * p₄ - S0) := by
    have hdef_z : (S0 : ℤ) * ((p₄ : ℤ) + 1) < (B0 : ℤ) * (p₄ : ℤ) := by exact_mod_cast hdef
    have hE6_le : E6 ≤ S0 * (p₄ + 1) := by
      have : (E6 : ℤ) ≤ (S0 : ℤ) * ((p₄ : ℤ) + 1) := by
        have hq0 : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
        push_cast at hEeq
        nlinarith only [hEeq, hdef_z, hq0]
      exact_mod_cast this
    have hz : ((S0 * (p₄ + 1) - E6 : ℕ) : ℤ) = ((q * (D * p₄ - S0) : ℕ) : ℤ) := by
      rw [Nat.cast_sub hE6_le, Nat.cast_mul (m := q), Nat.cast_sub hDp4_gt.le]
      have hD_z : (D : ℤ) = (B0 : ℤ) - (S0 : ℤ) := by exact_mod_cast Nat.cast_sub hB0_gt_S0.le
      push_cast at hEeq ⊢
      rw [hD_z]
      linarith only [hEeq]
    exact Int.ofNat.inj hz
  rw [hnum_eq, Nat.mul_mod_left] at h1
  exact h1 rfl

private lemma five_prime_excess_props {p₁ p₂ p₃ p₄ q : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hp₄ : p₄.Prime) (hq : q.Prime)
    (h1151 : 1151 ≤ p₁) (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h34 : p₃ < p₄) (h4q : p₄ < q)
    (hcopq : (1155 * (p₁ * p₂ * p₃ * p₄)).Coprime q)
    (hdef_b : (1155 * (p₁ * p₂ * p₃ * p₄)).Deficient)
    (hE_pos : 0 < (sigma 1 (1155 * (p₁ * p₂ * p₃ * p₄) * q) : ℤ) -
      2 * ((1155 * (p₁ * p₂ * p₃ * p₄) * q : ℕ) : ℤ))
    (E6 : ℕ) (hE6 : (sigma 1 (1155 * (p₁ * p₂ * p₃ * p₄) * q) : ℤ) -
      2 * ((1155 * (p₁ * p₂ * p₃ * p₄) * q : ℕ) : ℤ) = 6 * (E6 : ℤ)) :
    let B0 := 385 * p₁ * p₂ * p₃
    let S0 := 384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1)
    S0 * (p₄ + 1) < B0 * p₄ ∧
    B0 * p₄ * p₄ < S0 * (p₄ + 1) * (p₄ + 1) ∧
    B0 * p₃ * p₃ < S0 * (p₃ + 1) * (p₃ + 1) ∧
    Nat.gcd S0 B0 ∣ E6 ∧
    (E6 : ℤ) = ((S0 * (p₄ + 1) : ℕ) : ℤ) * ((q : ℤ) + 1) - ((B0 * p₄ : ℕ) : ℤ) * (q : ℤ) := by
  intro B0 S0
  set b := 1155 * (p₁ * p₂ * p₃ * p₄)
  have hcop1 := coprime_1155_of_prime_ge_1151 hp₁ h1151
  have hcop2 := coprime_1155_of_prime_ge_1151 hp₂ (by omega)
  have hcop3 := coprime_1155_of_prime_ge_1151 hp₃ (by omega)
  have hcop4 := coprime_1155_of_prime_ge_1151 hp₄ (by omega)
  have hc12 : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr (by omega)
  have hc13 : Nat.Coprime p₁ p₃ := (Nat.coprime_primes hp₁ hp₃).mpr (by omega)
  have hc14 : Nat.Coprime p₁ p₄ := (Nat.coprime_primes hp₁ hp₄).mpr (by omega)
  have hc23 : Nat.Coprime p₂ p₃ := (Nat.coprime_primes hp₂ hp₃).mpr (by omega)
  have hc24 : Nat.Coprime p₂ p₄ := (Nat.coprime_primes hp₂ hp₄).mpr (by omega)
  have hc34 : Nat.Coprime p₃ p₄ := (Nat.coprime_primes hp₃ hp₄).mpr (by omega)
  have hsig_b : sigma 1 b = 6 * (S0 * (p₄ + 1)) := by
    have hbeq : b = 1155 * (p₁ * (p₂ * (p₃ * p₄))) := by dsimp [b]; ring
    rw [hbeq, isMultiplicative_sigma.map_mul_of_coprime (hcop1.mul_right (hcop2.mul_right (hcop3.mul_right hcop4))),
        isMultiplicative_sigma.map_mul_of_coprime (hc12.mul_right (hc13.mul_right hc14)),
        isMultiplicative_sigma.map_mul_of_coprime (hc23.mul_right hc24),
        isMultiplicative_sigma.map_mul_of_coprime hc34,
        sigma_1155, sigma_prime_val hp₁, sigma_prime_val hp₂, sigma_prime_val hp₃, sigma_prime_val hp₄]
    dsimp [S0]; ring
  have h2b : 2 * b = 6 * (B0 * p₄) := by dsimp [b, B0]; ring
  have hb_pos : 0 < b := by have := hp₁.pos; have := hp₂.pos; have := hp₃.pos; have := hp₄.pos; positivity
  have hdef_lt : S0 * (p₄ + 1) < B0 * p₄ := by
    have h := (deficient_iff_sigma_lt hb_pos).mp hdef_b
    rw [hsig_b, h2b] at h
    linarith only [h]
  have hEeq_full := excess_eq hq hcopq
  rw [hsig_b] at hEeq_full
  have hEeq : (E6 : ℤ) = ((S0 * (p₄ + 1) : ℕ) : ℤ) * ((q : ℤ) + 1) - ((B0 * p₄ : ℕ) : ℤ) * (q : ℤ) := by
    have h2b_z : 2 * (b : ℤ) = 6 * ((B0 * p₄ : ℕ) : ℤ) := by exact_mod_cast h2b
    rw [h2b_z] at hEeq_full
    push_cast at hEeq_full hE6 ⊢
    linarith only [hEeq_full, hE6]
  have hab_lt : B0 * p₄ * q < S0 * (p₄ + 1) * (q + 1) := by
    have : (0 : ℤ) < ((S0 * (p₄ + 1) : ℕ) : ℤ) * ((q : ℤ) + 1) - ((B0 * p₄ : ℕ) : ℤ) * (q : ℤ) := by
      linarith only [hE_pos, hE6, hEeq]
    have h1 : ((B0 * p₄ * q : ℕ) : ℤ) < ((S0 * (p₄ + 1) * (q + 1) : ℕ) : ℤ) := by
      push_cast at this ⊢; linarith only [this]
    exact_mod_cast h1
  have hquad4 : B0 * p₄ * p₄ < S0 * (p₄ + 1) * (p₄ + 1) := by
    have h1 : (q + 1) * p₄ < q * (p₄ + 1) := by nlinarith only [h4q]
    have h2 : (B0 * p₄ * q) * p₄ < (S0 * (p₄ + 1) * (q + 1)) * p₄ := Nat.mul_lt_mul_of_pos_right hab_lt hp₄.pos
    have h3 : S0 * (p₄ + 1) * ((q + 1) * p₄) ≤ S0 * (p₄ + 1) * (q * (p₄ + 1)) :=
      Nat.mul_le_mul_left _ h1.le
    have h4 : (B0 * p₄ * p₄) * q < (S0 * (p₄ + 1) * (p₄ + 1)) * q := by linarith only [h2, h3]
    exact Nat.lt_of_mul_lt_mul_right h4
  have hquad3 : B0 * p₃ * p₃ < S0 * (p₃ + 1) * (p₃ + 1) := by
    by_contra hge
    have hle : S0 * (p₃ + 1) * (p₃ + 1) ≤ B0 * p₃ * p₃ := Nat.le_of_not_lt hge
    have hmono := quad_ratio_mono hp₃.pos h34.le hle
    exact (Nat.not_le_of_gt hquad4) hmono
  have hgcd : Nat.gcd S0 B0 ∣ E6 := by
    set g := Nat.gcd S0 B0
    have h1 : (g : ℤ) ∣ (S0 : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left S0 B0)
    have h2 : (g : ℤ) ∣ (B0 : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right S0 B0)
    have h3 : (g : ℤ) ∣ (E6 : ℤ) := by
      rw [hEeq]; push_cast
      exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 _) _)
    exact Int.ofNat_dvd.mp h3
  exact ⟨hdef_lt, hquad4, hquad3, hgcd, hEeq⟩

/-- For any `(p₁, p₂, p₃)` with `1153 ≤ p₁ < p₂ < p₃`, `1163 ≤ p₂`, `2311 ≤ p₃`, and `p₃ < q`,
none of the 4-prime cases `r ∈ {1, p₁, p₂, p₃}` can make `1155 * p₁ * p₂ * p₃ * r * q` abundant. -/
private lemma not_four_prime_of_ge_1153_1163_2311 {p₁ p₂ p₃ r q : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hq : q.Prime)
    (hp1_lo : 1153 ≤ p₁) (hp2_lo : 1163 ≤ p₂) (hp3_lo : 2311 ≤ p₃)
    (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h3q : p₃ < q)
    (hr : r = 1 ∨ r = p₁ ∨ r = p₂ ∨ r = p₃)
    (hcopq : (1155 * (p₁ * p₂ * p₃ * r)).Coprime q)
    (hab : (1155 * (p₁ * p₂ * p₃ * r) * q).Abundant) : False := by
  set b := 1155 * (p₁ * p₂ * p₃ * r)
  have hb_pos : 0 < b := by
    have : 0 < r := by rcases hr with rfl | rfl | rfl | rfl <;> [norm_num; exact hp₁.pos; exact hp₂.pos; exact hp₃.pos]
    have := hp₁.pos; have := hp₂.pos; have := hp₃.pos; positivity
  have hab_lt : 2 * b * q < sigma 1 b * (q + 1) := by
    have h := (abundant_iff_two_mul_lt_sigma (Nat.mul_pos hb_pos hq.pos)).mp hab
    rw [isMultiplicative_sigma.map_mul_of_coprime hcopq, sigma_prime_val hq] at h
    linarith only [h]
  have hcop1 := coprime_1155_of_prime_ge_1151 hp₁ (by omega)
  have hcop2 := coprime_1155_of_prime_ge_1151 hp₂ (by omega)
  have hcop3 := coprime_1155_of_prime_ge_1151 hp₃ (by omega)
  have hc12 : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr (by omega)
  have hc13 : Nat.Coprime p₁ p₃ := (Nat.coprime_primes hp₁ hp₃).mpr (by omega)
  have hc23 : Nat.Coprime p₂ p₃ := (Nat.coprime_primes hp₂ hp₃).mpr (by omega)
  -- Universal upper bound: (sigma 1 b) * p₁ * p₁ * p₂ * p₃ ≤ 2304 * (p₁^2 + p₁ + 1) * (p₂ + 1) * (p₃ + 1) * b / 1155
  -- Equivalently: 385 * p₁^2 * p₂ * p₃ * q < 384 * (p₁^2 + p₁ + 1) * (p₂ + 1) * (p₃ + 1) * (q + 1)
  have hkey : 385 * p₁ ^ 2 * p₂ * p₃ * q < 384 * (p₁ ^ 2 + p₁ + 1) * (p₂ + 1) * (p₃ + 1) * (q + 1) := by
    rcases hr with hr0 | hr1 | hr2 | hr3
    · have hsig : sigma 1 b = 2304 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1) := by
        have hbeq : b = 1155 * (p₁ * (p₂ * p₃)) := by dsimp [b]; rw [hr0]; ring
        rw [hbeq, isMultiplicative_sigma.map_mul_of_coprime (hcop1.mul_right (hcop2.mul_right hcop3)),
            isMultiplicative_sigma.map_mul_of_coprime (hc12.mul_right hc13),
            isMultiplicative_sigma.map_mul_of_coprime hc23,
            sigma_1155, sigma_prime_val hp₁, sigma_prime_val hp₂, sigma_prime_val hp₃]
        ring
      rw [hsig] at hab_lt
      have h1 : 385 * p₁ * p₂ * p₃ * q < 384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1) * (q + 1) := by
        dsimp [b] at hab_lt; rw [hr0] at hab_lt; linarith only [hab_lt]
      have h2 := Nat.mul_lt_mul_of_pos_left h1 hp₁.pos
      have h3 : p₁ * (p₁ + 1) ≤ p₁ ^ 2 + p₁ + 1 := by nlinarith
      have h4 : 384 * (p₁ * (p₁ + 1)) * (p₂ + 1) * (p₃ + 1) * (q + 1) ≤
          384 * (p₁ ^ 2 + p₁ + 1) * (p₂ + 1) * (p₃ + 1) * (q + 1) := by gcongr
      linarith only [h2, h4]
    · have hsig : sigma 1 b = 2304 * (p₁ ^ 2 + p₁ + 1) * (p₂ + 1) * (p₃ + 1) := by
        have hbeq : b = 1155 * (p₁ ^ 2 * (p₂ * p₃)) := by dsimp [b]; rw [hr1]; ring
        rw [hbeq, isMultiplicative_sigma.map_mul_of_coprime ((hcop1.pow_right 2).mul_right (hcop2.mul_right hcop3)),
            isMultiplicative_sigma.map_mul_of_coprime ((hc12.pow_left 2).mul_right (hc13.pow_left 2)),
            isMultiplicative_sigma.map_mul_of_coprime hc23,
            sigma_1155, sigma_prime_sq hp₁, sigma_prime_val hp₂, sigma_prime_val hp₃]
        ring
      rw [hsig] at hab_lt
      dsimp [b] at hab_lt; rw [hr1] at hab_lt
      linarith only [hab_lt]
    · have hsig : sigma 1 b = 2304 * (p₁ + 1) * (p₂ ^ 2 + p₂ + 1) * (p₃ + 1) := by
        have hbeq : b = 1155 * (p₂ ^ 2 * (p₁ * p₃)) := by dsimp [b]; rw [hr2]; ring
        rw [hbeq, isMultiplicative_sigma.map_mul_of_coprime ((hcop2.pow_right 2).mul_right (hcop1.mul_right hcop3)),
            isMultiplicative_sigma.map_mul_of_coprime ((hc12.symm.pow_left 2).mul_right (hc23.pow_left 2)),
            isMultiplicative_sigma.map_mul_of_coprime hc13,
            sigma_1155, sigma_prime_sq hp₂, sigma_prime_val hp₁, sigma_prime_val hp₃]
        ring
      rw [hsig] at hab_lt
      have h1 : 385 * p₁ * p₂ ^ 2 * p₃ * q < 384 * (p₁ + 1) * (p₂ ^ 2 + p₂ + 1) * (p₃ + 1) * (q + 1) := by
        dsimp [b] at hab_lt; rw [hr2] at hab_lt; linarith only [hab_lt]
      have hcmp : p₁ * (p₁ + 1) * (p₂ ^ 2 + p₂ + 1) ≤ (p₁ ^ 2 + p₁ + 1) * p₂ * (p₂ + 1) := by
        have hdiff : p₁ ^ 2 + p₁ ≤ p₂ ^ 2 + p₂ := by nlinarith only [h12]
        have hL : p₁ * (p₁ + 1) * (p₂ ^ 2 + p₂ + 1) = (p₁ ^ 2 + p₁) * (p₂ ^ 2 + p₂) + (p₁ ^ 2 + p₁) := by ring
        have hR : (p₁ ^ 2 + p₁ + 1) * p₂ * (p₂ + 1) = (p₁ ^ 2 + p₁) * (p₂ ^ 2 + p₂) + (p₂ ^ 2 + p₂) := by ring
        linarith only [hdiff, hL, hR]
      have h2 := Nat.mul_lt_mul_of_pos_left h1 hp₁.pos
      have h3 : (384 * (p₁ * (p₁ + 1) * (p₂ ^ 2 + p₂ + 1))) * ((p₃ + 1) * (q + 1)) ≤
          (384 * ((p₁ ^ 2 + p₁ + 1) * p₂ * (p₂ + 1))) * ((p₃ + 1) * (q + 1)) := by gcongr
      have h4 : (385 * p₁ ^ 2 * p₂ * p₃ * q) * p₂ <
          (384 * (p₁ ^ 2 + p₁ + 1) * (p₂ + 1) * (p₃ + 1) * (q + 1)) * p₂ := by linarith only [h2, h3]
      exact Nat.lt_of_mul_lt_mul_right h4
    · have hsig : sigma 1 b = 2304 * (p₁ + 1) * (p₂ + 1) * (p₃ ^ 2 + p₃ + 1) := by
        have hbeq : b = 1155 * (p₃ ^ 2 * (p₁ * p₂)) := by dsimp [b]; rw [hr3]; ring
        rw [hbeq, isMultiplicative_sigma.map_mul_of_coprime ((hcop3.pow_right 2).mul_right (hcop1.mul_right hcop2)),
            isMultiplicative_sigma.map_mul_of_coprime ((hc13.symm.pow_left 2).mul_right (hc23.symm.pow_left 2)),
            isMultiplicative_sigma.map_mul_of_coprime hc12,
            sigma_1155, sigma_prime_sq hp₃, sigma_prime_val hp₁, sigma_prime_val hp₂]
        ring
      rw [hsig] at hab_lt
      have h1 : 385 * p₁ * p₂ * p₃ ^ 2 * q < 384 * (p₁ + 1) * (p₂ + 1) * (p₃ ^ 2 + p₃ + 1) * (q + 1) := by
        dsimp [b] at hab_lt; rw [hr3] at hab_lt; linarith only [hab_lt]
      have hcmp : p₁ * (p₁ + 1) * (p₃ ^ 2 + p₃ + 1) ≤ (p₁ ^ 2 + p₁ + 1) * p₃ * (p₃ + 1) := by
        have hdiff : p₁ ^ 2 + p₁ ≤ p₃ ^ 2 + p₃ := by nlinarith only [h12, h23]
        have hL : p₁ * (p₁ + 1) * (p₃ ^ 2 + p₃ + 1) = (p₁ ^ 2 + p₁) * (p₃ ^ 2 + p₃) + (p₁ ^ 2 + p₁) := by ring
        have hR : (p₁ ^ 2 + p₁ + 1) * p₃ * (p₃ + 1) = (p₁ ^ 2 + p₁) * (p₃ ^ 2 + p₃) + (p₃ ^ 2 + p₃) := by ring
        linarith only [hdiff, hL, hR]
      have h2 := Nat.mul_lt_mul_of_pos_left h1 hp₁.pos
      have h3 : (384 * (p₁ * (p₁ + 1) * (p₃ ^ 2 + p₃ + 1))) * ((p₂ + 1) * (q + 1)) ≤
          (384 * ((p₁ ^ 2 + p₁ + 1) * p₃ * (p₃ + 1))) * ((p₂ + 1) * (q + 1)) := by gcongr
      have h4 : (385 * p₁ ^ 2 * p₂ * p₃ * q) * p₃ <
          (384 * (p₁ ^ 2 + p₁ + 1) * (p₂ + 1) * (p₃ + 1) * (q + 1)) * p₃ := by linarith only [h2, h3]
      exact Nat.lt_of_mul_lt_mul_right h4
  -- Now eliminate q using q > p₃, and bound (p₁, p₂, p₃) ≥ (1153, 1163, 2311)!
  have hq_elim : 385 * p₁ ^ 2 * p₂ * p₃ ^ 2 < 384 * (p₁ ^ 2 + p₁ + 1) * (p₂ + 1) * (p₃ + 1) ^ 2 := by
    have h1 : (q + 1) * p₃ < q * (p₃ + 1) := by nlinarith only [h3q]
    have h2 := Nat.mul_lt_mul_of_pos_right hkey hp₃.pos
    have h3 : (384 * (p₁ ^ 2 + p₁ + 1) * (p₂ + 1) * (p₃ + 1)) * ((q + 1) * p₃) ≤
        (384 * (p₁ ^ 2 + p₁ + 1) * (p₂ + 1) * (p₃ + 1)) * (q * (p₃ + 1)) := Nat.mul_le_mul_left _ h1.le
    have h4 : (385 * p₁ ^ 2 * p₂ * p₃ ^ 2) * q < (384 * (p₁ ^ 2 + p₁ + 1) * (p₂ + 1) * (p₃ + 1) ^ 2) * q := by
      linarith only [h2, h3]
    exact Nat.lt_of_mul_lt_mul_right h4
  have hc1 : (p₁ ^ 2 + p₁ + 1) * 1153 ^ 2 ≤ (1153 ^ 2 + 1153 + 1) * p₁ ^ 2 := by nlinarith only [hp1_lo]
  have hc2 : (p₂ + 1) * 1163 ≤ (1163 + 1) * p₂ := by nlinarith only [hp2_lo]
  have hc3 : (p₃ + 1) ^ 2 * 2311 ^ 2 ≤ (2311 + 1) ^ 2 * p₃ ^ 2 := by
    have : (p₃ + 1) * 2311 ≤ (2311 + 1) * p₃ := by nlinarith only [hp3_lo]
    have h := Nat.pow_le_pow_left this 2
    linarith only [h]
  have hprod : 384 * ((p₁ ^ 2 + p₁ + 1) * 1153 ^ 2) * ((p₂ + 1) * 1163) * ((p₃ + 1) ^ 2 * 2311 ^ 2) ≤
      384 * ((1153 ^ 2 + 1153 + 1) * p₁ ^ 2) * ((1163 + 1) * p₂) * ((2311 + 1) ^ 2 * p₃ ^ 2) := by gcongr
  have hnum : 384 * (1153 ^ 2 + 1153 + 1) * (1163 + 1) * (2311 + 1) ^ 2 ≤
      385 * 1153 ^ 2 * 1163 * 2311 ^ 2 := by norm_num
  have hfin : (384 * (p₁ ^ 2 + p₁ + 1) * (p₂ + 1) * (p₃ + 1) ^ 2) * (1153 ^ 2 * 1163 * 2311 ^ 2) ≤
      (385 * p₁ ^ 2 * p₂ * p₃ ^ 2) * (1153 ^ 2 * 1163 * 2311 ^ 2) := by
    have hA : (384 * (p₁ ^ 2 + p₁ + 1) * (p₂ + 1) * (p₃ + 1) ^ 2) * (1153 ^ 2 * 1163 * 2311 ^ 2) =
        384 * ((p₁ ^ 2 + p₁ + 1) * 1153 ^ 2) * ((p₂ + 1) * 1163) * ((p₃ + 1) ^ 2 * 2311 ^ 2) := by ring
    have hB : 384 * ((1153 ^ 2 + 1153 + 1) * p₁ ^ 2) * ((1163 + 1) * p₂) * ((2311 + 1) ^ 2 * p₃ ^ 2) =
        (384 * (1153 ^ 2 + 1153 + 1) * (1163 + 1) * (2311 + 1) ^ 2) * (p₁ ^ 2 * p₂ * p₃ ^ 2) := by ring
    have hC : (384 * (1153 ^ 2 + 1153 + 1) * (1163 + 1) * (2311 + 1) ^ 2) * (p₁ ^ 2 * p₂ * p₃ ^ 2) ≤
        (385 * 1153 ^ 2 * 1163 * 2311 ^ 2) * (p₁ ^ 2 * p₂ * p₃ ^ 2) := Nat.mul_le_mul_right _ hnum
    have hD : (385 * 1153 ^ 2 * 1163 * 2311 ^ 2) * (p₁ ^ 2 * p₂ * p₃ ^ 2) =
        (385 * p₁ ^ 2 * p₂ * p₃ ^ 2) * (1153 ^ 2 * 1163 * 2311 ^ 2) := by ring
    linarith only [hprod, hA, hB, hC, hD]
  have hfin2 := Nat.le_of_mul_le_mul_right hfin (by norm_num)
  omega

/-- Universal cubic abundance bound: in ALL 5 cases of `r`, `385 * p₁ * p₂ * p₃^3 < 384 * (p₁+1)*(p₂+1)*(p₃+1)^3`. -/
private lemma cubic_abundant_of_structure {p₁ p₂ p₃ r q : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hq : q.Prime)
    (h1151 : 1151 ≤ p₁) (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h3q : p₃ < q) (hp3_hi : p₃ ≤ 3473)
    (hr : r = 1 ∨ r = p₁ ∨ r = p₂ ∨ r = p₃ ∨ (r.Prime ∧ p₃ < r ∧ r < q))
    (hcopq : (1155 * (p₁ * p₂ * p₃ * r)).Coprime q)
    (hab : (1155 * (p₁ * p₂ * p₃ * r) * q).Abundant) :
    385 * p₁ * p₂ * p₃ ^ 3 < 384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1) ^ 3 := by
  set b := 1155 * (p₁ * p₂ * p₃ * r)
  have hb_pos : 0 < b := by
    have : 0 < r := by
      rcases hr with rfl | rfl | rfl | rfl | ⟨hrp, _, _⟩ <;>
        [norm_num; exact hp₁.pos; exact hp₂.pos; exact hp₃.pos; exact hrp.pos]
    have := hp₁.pos; have := hp₂.pos; have := hp₃.pos; positivity
  have hab_lt : 2 * b * q < sigma 1 b * (q + 1) := by
    have h := (abundant_iff_two_mul_lt_sigma (Nat.mul_pos hb_pos hq.pos)).mp hab
    rw [isMultiplicative_sigma.map_mul_of_coprime hcopq, sigma_prime_val hq] at h
    linarith only [h]
  have hcop1 := coprime_1155_of_prime_ge_1151 hp₁ h1151
  have hcop2 := coprime_1155_of_prime_ge_1151 hp₂ (by omega)
  have hcop3 := coprime_1155_of_prime_ge_1151 hp₃ (by omega)
  have hc12 : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr (by omega)
  have hc13 : Nat.Coprime p₁ p₃ := (Nat.coprime_primes hp₁ hp₃).mpr (by omega)
  have hc23 : Nat.Coprime p₂ p₃ := (Nat.coprime_primes hp₂ hp₃).mpr (by omega)
  rcases hr with hr0 | hr1 | hr2 | hr3 | ⟨hrp, h3r, hrq⟩
  · have hsig : sigma 1 b = 2304 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1) := by
      have hbeq : b = 1155 * (p₁ * (p₂ * p₃)) := by dsimp [b]; rw [hr0]; ring
      rw [hbeq, isMultiplicative_sigma.map_mul_of_coprime (hcop1.mul_right (hcop2.mul_right hcop3)),
          isMultiplicative_sigma.map_mul_of_coprime (hc12.mul_right hc13),
          isMultiplicative_sigma.map_mul_of_coprime hc23,
          sigma_1155, sigma_prime_val hp₁, sigma_prime_val hp₂, sigma_prime_val hp₃]; ring
    rw [hsig] at hab_lt; dsimp [b] at hab_lt; rw [hr0] at hab_lt
    have h1 : 385 * p₁ * p₂ * p₃ * q < 384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1) * (q + 1) := by linarith only [hab_lt]
    have h2 : (q + 1) * p₃ < q * (p₃ + 1) := by nlinarith only [h3q]
    have h3 := Nat.mul_lt_mul_of_pos_right h1 hp₃.pos
    have h4 : (384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1)) * ((q + 1) * p₃) ≤
        (384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1)) * (q * (p₃ + 1)) := Nat.mul_le_mul_left _ h2.le
    have h5 : (385 * p₁ * p₂ * p₃ ^ 2) * q < (384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1) ^ 2) * q := by linarith only [h3, h4]
    have h6 := Nat.lt_of_mul_lt_mul_right h5
    have h7 := Nat.mul_lt_mul_of_pos_right h6 hp₃.pos
    have h8 : (384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1) ^ 2) * p₃ ≤
        (384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1) ^ 2) * (p₃ + 1) := Nat.mul_le_mul_left _ (by omega)
    linarith only [h7, h8]
  · have hsig : sigma 1 b = 2304 * (p₁ ^ 2 + p₁ + 1) * (p₂ + 1) * (p₃ + 1) := by
      have hbeq : b = 1155 * (p₁ ^ 2 * (p₂ * p₃)) := by dsimp [b]; rw [hr1]; ring
      rw [hbeq, isMultiplicative_sigma.map_mul_of_coprime ((hcop1.pow_right 2).mul_right (hcop2.mul_right hcop3)),
          isMultiplicative_sigma.map_mul_of_coprime ((hc12.pow_left 2).mul_right (hc13.pow_left 2)),
          isMultiplicative_sigma.map_mul_of_coprime hc23,
          sigma_1155, sigma_prime_sq hp₁, sigma_prime_val hp₂, sigma_prime_val hp₃]; ring
    rw [hsig] at hab_lt; dsimp [b] at hab_lt; rw [hr1] at hab_lt
    have h1 : 385 * p₁ ^ 2 * p₂ * p₃ * q < 384 * (p₁ ^ 2 + p₁ + 1) * (p₂ + 1) * (p₃ + 1) * (q + 1) := by linarith only [hab_lt]
    have h2 : (p₁ ^ 2 + p₁ + 1) * p₃ ≤ p₁ * (p₁ + 1) * (p₃ + 1) := by
      have hsq : p₃ ≤ p₁ ^ 2 + p₁ := by nlinarith only [h1151, hp3_hi]
      have hL : (p₁ ^ 2 + p₁ + 1) * p₃ = (p₁ ^ 2 + p₁) * p₃ + p₃ := by ring
      have hR : p₁ * (p₁ + 1) * (p₃ + 1) = (p₁ ^ 2 + p₁) * p₃ + (p₁ ^ 2 + p₁) := by ring
      linarith only [hsq, hL, hR]
    have h3 : (q + 1) * p₃ < q * (p₃ + 1) := by nlinarith only [h3q]
    have h4 := Nat.mul_lt_mul_of_pos_right h1 (Nat.mul_pos hp₃.pos hp₃.pos)
    have h5 : (384 * ((p₁ ^ 2 + p₁ + 1) * p₃)) * ((p₂ + 1) * (p₃ + 1)) * ((q + 1) * p₃) ≤
        (384 * (p₁ * (p₁ + 1) * (p₃ + 1))) * ((p₂ + 1) * (p₃ + 1)) * (q * (p₃ + 1)) := by gcongr
    have h6 : (385 * p₁ * p₂ * p₃ ^ 3) * (p₁ * q) < (384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1) ^ 3) * (p₁ * q) := by
      linarith only [h4, h5]
    exact Nat.lt_of_mul_lt_mul_right h6
  · have hsig : sigma 1 b = 2304 * (p₁ + 1) * (p₂ ^ 2 + p₂ + 1) * (p₃ + 1) := by
      have hbeq : b = 1155 * (p₂ ^ 2 * (p₁ * p₃)) := by dsimp [b]; rw [hr2]; ring
      rw [hbeq, isMultiplicative_sigma.map_mul_of_coprime ((hcop2.pow_right 2).mul_right (hcop1.mul_right hcop3)),
          isMultiplicative_sigma.map_mul_of_coprime ((hc12.symm.pow_left 2).mul_right (hc23.pow_left 2)),
          isMultiplicative_sigma.map_mul_of_coprime hc13,
          sigma_1155, sigma_prime_sq hp₂, sigma_prime_val hp₁, sigma_prime_val hp₃]; ring
    rw [hsig] at hab_lt; dsimp [b] at hab_lt; rw [hr2] at hab_lt
    have h1 : 385 * p₁ * p₂ ^ 2 * p₃ * q < 384 * (p₁ + 1) * (p₂ ^ 2 + p₂ + 1) * (p₃ + 1) * (q + 1) := by linarith only [hab_lt]
    have h2 : (p₂ ^ 2 + p₂ + 1) * p₃ ≤ p₂ * (p₂ + 1) * (p₃ + 1) := by
      have hsq : p₃ ≤ p₂ ^ 2 + p₂ := by nlinarith only [h1151, h12, hp3_hi]
      have hL : (p₂ ^ 2 + p₂ + 1) * p₃ = (p₂ ^ 2 + p₂) * p₃ + p₃ := by ring
      have hR : p₂ * (p₂ + 1) * (p₃ + 1) = (p₂ ^ 2 + p₂) * p₃ + (p₂ ^ 2 + p₂) := by ring
      linarith only [hsq, hL, hR]
    have h3 : (q + 1) * p₃ < q * (p₃ + 1) := by nlinarith only [h3q]
    have h4 := Nat.mul_lt_mul_of_pos_right h1 (Nat.mul_pos hp₃.pos hp₃.pos)
    have h5 : (384 * ((p₂ ^ 2 + p₂ + 1) * p₃)) * ((p₁ + 1) * (p₃ + 1)) * ((q + 1) * p₃) ≤
        (384 * (p₂ * (p₂ + 1) * (p₃ + 1))) * ((p₁ + 1) * (p₃ + 1)) * (q * (p₃ + 1)) := by gcongr
    have h6 : (385 * p₁ * p₂ * p₃ ^ 3) * (p₂ * q) < (384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1) ^ 3) * (p₂ * q) := by
      linarith only [h4, h5]
    exact Nat.lt_of_mul_lt_mul_right h6
  · have hsig : sigma 1 b = 2304 * (p₁ + 1) * (p₂ + 1) * (p₃ ^ 2 + p₃ + 1) := by
      have hbeq : b = 1155 * (p₃ ^ 2 * (p₁ * p₂)) := by dsimp [b]; rw [hr3]; ring
      rw [hbeq, isMultiplicative_sigma.map_mul_of_coprime ((hcop3.pow_right 2).mul_right (hcop1.mul_right hcop2)),
          isMultiplicative_sigma.map_mul_of_coprime ((hc13.symm.pow_left 2).mul_right (hc23.symm.pow_left 2)),
          isMultiplicative_sigma.map_mul_of_coprime hc12,
          sigma_1155, sigma_prime_sq hp₃, sigma_prime_val hp₁, sigma_prime_val hp₂]; ring
    rw [hsig] at hab_lt; dsimp [b] at hab_lt; rw [hr3] at hab_lt
    have h1 : 385 * p₁ * p₂ * p₃ ^ 2 * q < 384 * (p₁ + 1) * (p₂ + 1) * (p₃ ^ 2 + p₃ + 1) * (q + 1) := by linarith only [hab_lt]
    have h2 : p₃ ^ 2 + p₃ + 1 ≤ (p₃ + 1) ^ 2 := by nlinarith
    have h3 : (q + 1) * p₃ < q * (p₃ + 1) := by nlinarith only [h3q]
    have h4 := Nat.mul_lt_mul_of_pos_right h1 hp₃.pos
    have h5 : (384 * (p₁ + 1) * (p₂ + 1)) * (p₃ ^ 2 + p₃ + 1) * ((q + 1) * p₃) ≤
        (384 * (p₁ + 1) * (p₂ + 1)) * (p₃ + 1) ^ 2 * (q * (p₃ + 1)) := by gcongr
    have h6 : (385 * p₁ * p₂ * p₃ ^ 3) * q < (384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1) ^ 3) * q := by
      linarith only [h4, h5]
    exact Nat.lt_of_mul_lt_mul_right h6
  · have hcop4 := coprime_1155_of_prime_ge_1151 hrp (by omega)
    have hc14 : Nat.Coprime p₁ r := (Nat.coprime_primes hp₁ hrp).mpr (by omega)
    have hc24 : Nat.Coprime p₂ r := (Nat.coprime_primes hp₂ hrp).mpr (by omega)
    have hc34 : Nat.Coprime p₃ r := (Nat.coprime_primes hp₃ hrp).mpr (by omega)
    have hsig : sigma 1 b = 2304 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1) * (r + 1) := by
      have hbeq : b = 1155 * (p₁ * (p₂ * (p₃ * r))) := by dsimp [b]; ring
      rw [hbeq, isMultiplicative_sigma.map_mul_of_coprime (hcop1.mul_right (hcop2.mul_right (hcop3.mul_right hcop4))),
          isMultiplicative_sigma.map_mul_of_coprime (hc12.mul_right (hc13.mul_right hc14)),
          isMultiplicative_sigma.map_mul_of_coprime (hc23.mul_right hc24),
          isMultiplicative_sigma.map_mul_of_coprime hc34,
          sigma_1155, sigma_prime_val hp₁, sigma_prime_val hp₂, sigma_prime_val hp₃, sigma_prime_val hrp]; ring
    rw [hsig] at hab_lt; dsimp [b] at hab_lt
    have h1 : 385 * p₁ * p₂ * p₃ * r * q < 384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1) * (r + 1) * (q + 1) := by
      linarith only [hab_lt]
    have h2 : (r + 1) * p₃ < r * (p₃ + 1) := by nlinarith only [h3r]
    have h3 : (q + 1) * p₃ < q * (p₃ + 1) := by nlinarith only [h3q]
    have h4 := Nat.mul_lt_mul_of_pos_right h1 (Nat.mul_pos hp₃.pos hp₃.pos)
    have h5 : (384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1)) * ((r + 1) * p₃) * ((q + 1) * p₃) ≤
        (384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1)) * (r * (p₃ + 1)) * (q * (p₃ + 1)) := by gcongr
    have h6 : (385 * p₁ * p₂ * p₃ ^ 3) * (r * q) < (384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1) ^ 3) * (r * q) := by
      linarith only [h4, h5]
    exact Nat.lt_of_mul_lt_mul_right h6

private lemma subSum_1155_div_even {y : ℤ} (h0 : 0 ≤ y) (hhi : y ≤ 2304) (heven : y % 2 = 0)
    (h2 : y ≠ 2) (h1150 : y ≠ 1150) (h1152 : y ≠ 1152) (h1154 : y ≠ 1154) (h2302 : y ≠ 2302) :
    SubSum (1155 : ℕ).divisors y :=
  subSum_1155_div_full h0 hhi h2 (by omega) h1150 (by omega) h1152 (by omega) h1154 (by omega) h2302

private lemma subSum_1155_div_odd {y : ℤ} (h0 : 0 ≤ y) (hhi : y ≤ 2304) (hodd : y % 2 = 1)
    (h1147 : y ≠ 1147) (h1151 : y ≠ 1151) (h1153 : y ≠ 1153) (h1157 : y ≠ 1157) :
    SubSum (1155 : ℕ).divisors y :=
  subSum_1155_div_full h0 hhi (by omega) h1147 (by omega) h1151 (by omega) h1153 (by omega) h1157 (by omega)

/-- Any linear combination `a + b₁*p₁ + b₂*p₂ + b₃*p₃` with `a, b₁, b₂, b₃ ∈ SubSum(D(1155))`
is a subset sum of `(1155 * (p₁ * p₂ * p₃ * r)).divisors`. -/
private lemma subSum_b_comb {p₁ p₂ p₃ r : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hr0 : 0 < r)
    (h1151 : 1151 ≤ p₁) (h12 : p₁ < p₂) (h23 : p₂ < p₃)
    {a b₁ b₂ b₃ : ℤ}
    (ha : SubSum (1155 : ℕ).divisors a) (hb₁ : SubSum (1155 : ℕ).divisors b₁)
    (hb₂ : SubSum (1155 : ℕ).divisors b₂) (hb₃ : SubSum (1155 : ℕ).divisors b₃) :
    SubSum (1155 * (p₁ * p₂ * p₃ * r)).divisors
      (a + b₁ * (p₁ : ℤ) + b₂ * (p₂ : ℤ) + b₃ * (p₃ : ℤ)) := by
  have hcop1 := coprime_1155_of_prime_ge_1151 hp₁ h1151
  have hcop2 := coprime_1155_of_prime_ge_1151 hp₂ (by omega)
  have hcop3 := coprime_1155_of_prime_ge_1151 hp₃ (by omega)
  have hd01 : Disjoint (1155 : ℕ).divisors ((1155 : ℕ).divisors.image (· * p₁)) := by
    simpa using disjoint_mul_div1155 (a := 1) (b := p₁) (by simp) hcop1 (by omega)
  have hd02 : Disjoint (1155 : ℕ).divisors ((1155 : ℕ).divisors.image (· * p₂)) := by
    simpa using disjoint_mul_div1155 (a := 1) (b := p₂) (by simp) hcop2 (by omega)
  have hd03 : Disjoint (1155 : ℕ).divisors ((1155 : ℕ).divisors.image (· * p₃)) := by
    simpa using disjoint_mul_div1155 (a := 1) (b := p₃) (by simp) hcop3 (by omega)
  have hd12 := disjoint_mul_div1155 hcop1 hcop2 (by omega)
  have hd13 := disjoint_mul_div1155 hcop1 hcop3 (by omega)
  have hd23 := disjoint_mul_div1155 hcop2 hcop3 (by omega)
  set S₀ := (1155 : ℕ).divisors ∪ (1155 : ℕ).divisors.image (· * p₁)
  set S₁ := S₀ ∪ (1155 : ℕ).divisors.image (· * p₂)
  set S₂ := S₁ ∪ (1155 : ℕ).divisors.image (· * p₃)
  have h1 : SubSum S₀ (a + b₁ * (p₁ : ℤ)) :=
    subSum_union_disjoint hd01 ha (subSum_image_mul hp₁.pos hb₁)
  have h2 : SubSum S₁ (a + b₁ * (p₁ : ℤ) + b₂ * (p₂ : ℤ)) :=
    subSum_union_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩) h1 (subSum_image_mul hp₂.pos hb₂)
  have h3 : SubSum S₂ (a + b₁ * (p₁ : ℤ) + b₂ * (p₂ : ℤ) + b₃ * (p₃ : ℤ)) :=
    subSum_union_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩)
      h2 (subSum_image_mul hp₃.pos hb₃)
  have hb_ne : 1155 * (p₁ * p₂ * p₃ * r) ≠ 0 := by
    have := hp₁.pos; have := hp₂.pos; have := hp₃.pos; positivity
  have hsub : S₂ ⊆ (1155 * (p₁ * p₂ * p₃ * r)).divisors := by
    intro x hx
    simp only [S₂, S₁, S₀, mem_union, mem_image] at hx
    rcases hx with ((hd | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.mem_divisors.mp hd).1 _, hb_ne⟩
    · rcases (Nat.mem_divisors.mp hd).1 with ⟨t, ht⟩
      exact Nat.mem_divisors.mpr ⟨⟨t * p₂ * p₃ * r, by linear_combination p₁ * p₂ * p₃ * r * ht⟩, hb_ne⟩
    · rcases (Nat.mem_divisors.mp hd).1 with ⟨t, ht⟩
      exact Nat.mem_divisors.mpr ⟨⟨t * p₁ * p₃ * r, by linear_combination p₁ * p₂ * p₃ * r * ht⟩, hb_ne⟩
    · rcases (Nat.mem_divisors.mp hd).1 with ⟨t, ht⟩
      exact Nat.mem_divisors.mpr ⟨⟨t * p₁ * p₂ * r, by linear_combination p₁ * p₂ * p₃ * r * ht⟩, hb_ne⟩
  exact subSum_mono hsub h3

/-- Subcase 3: `p₂ - p₁ ≤ 1144` and `3 * p₁ + 3 ≤ E < 33000` with `E % 12 = 6` ⇒ `SubSum b.divisors E`. -/
private lemma subcase3_cover {p₁ p₂ p₃ r : ℕ} {E : ℤ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hr0 : 0 < r)
    (h1151 : 1151 ≤ p₁) (h12 : p₁ < p₂) (h23 : p₂ < p₃)
    (hp1_hi : p₁ ≤ 1922) (hgap : p₂ - p₁ ≤ 1144)
    (hE_lo : 3 * (p₁ : ℤ) + 3 ≤ E) (hE_hi : E < 33000) (hE_mod : E % 12 = 6) :
    SubSum (1155 * (p₁ * p₂ * p₃ * r)).divisors E := by
  have hp1_odd : (p₁ : ℤ) % 2 = 1 := by
    rcases hp₁.eq_two_or_odd with h | h <;> omega
  have hp2_odd : (p₂ : ℤ) % 2 = 1 := by
    rcases hp₂.eq_two_or_odd with h | h <;> omega
  set q0 : ℤ := (E - 3) / (p₁ : ℤ)
  have hq0_lo : 3 ≤ q0 :=
    (Int.le_ediv_iff_mul_le (by omega : (0 : ℤ) < (p₁ : ℤ))).mpr (by linarith)
  have hq0_hi : q0 ≤ 28 := by
    have hlt29 : E - 3 < 29 * (p₁ : ℤ) := by omega
    have hlt := (Int.ediv_lt_iff_lt_mul (by omega : (0 : ℤ) < (p₁ : ℤ))).mpr hlt29
    omega
  set rem : ℤ := E - q0 * (p₁ : ℤ)
  have hrem_lo : 3 ≤ rem := by
    have hdm := Int.mul_ediv_add_emod (E - 3) (p₁ : ℤ)
    have hmod := Int.emod_nonneg (E - 3) (by omega : (p₁ : ℤ) ≠ 0)
    nlinarith only [hdm, hmod]
  have hrem_hi : rem ≤ (p₁ : ℤ) + 2 := by
    have hdm := Int.mul_ediv_add_emod (E - 3) (p₁ : ℤ)
    have hmod := Int.emod_lt_of_pos (E - 3) (by omega : (0 : ℤ) < (p₁ : ℤ))
    nlinarith only [hdm, hmod]
  have hsub0 : SubSum (1155 : ℕ).divisors 0 := subSum_1155_div_special 0 (by omega)
  have hsub1 : SubSum (1155 : ℕ).divisors 1 := subSum_1155_div_special 1 (by omega)
  by_cases hbad : rem = 1147 ∨ rem = 1150 ∨ rem = 1151 ∨ rem = 1152 ∨ rem = 1153 ∨ rem = 1154 ∨ rem = 1157
  · by_cases hq_even : q0 % 2 = 0
    · have hrem_even : rem % 2 = 0 := by dsimp [rem]; rw [Int.sub_emod, Int.mul_emod, hq_even, hp1_odd]; omega
      have hq4 : 4 ≤ q0 := by omega
      by_cases hg6 : 6 ≤ (p₂ : ℤ) - (p₁ : ℤ)
      · have hEq : E = (rem - ((p₂ : ℤ) - (p₁ : ℤ))) + (q0 - 1) * (p₁ : ℤ) + 1 * (p₂ : ℤ) + 0 * (p₃ : ℤ) := by
          dsimp [rem]; ring
        rw [hEq]
        exact subSum_b_comb hp₁ hp₂ hp₃ hr0 h1151 h12 h23
          (subSum_1155_div_even (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          (subSum_1155_div_low (by omega) (by omega)) hsub1 hsub0
      · have hEq : E = (rem - 3 * ((p₂ : ℤ) - (p₁ : ℤ))) + (q0 - 3) * (p₁ : ℤ) + 3 * (p₂ : ℤ) + 0 * (p₃ : ℤ) := by
          dsimp [rem]; ring
        rw [hEq]
        refine subSum_b_comb hp₁ hp₂ hp₃ hr0 h1151 h12 h23
          (subSum_1155_div_even (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
          (subSum_1155_div_low (by omega) (by omega)) hsub0
        by_cases hq4' : q0 = 4
        · rw [hq4']; exact hsub1
        · exact subSum_1155_div_low (by omega) (by omega)
    · have hrem_odd : rem % 2 = 1 := by
        have hq1 : q0 % 2 = 1 := by omega
        dsimp [rem]; rw [Int.sub_emod, Int.mul_emod, hq1, hp1_odd]; omega
      have hq_ne3 : q0 ≠ 3 := by
        intro h3
        have : rem % 3 = 0 := by dsimp [rem]; rw [h3]; omega
        omega
      have hq5 : 5 ≤ q0 := by omega
      by_cases hg12 : 12 ≤ (p₂ : ℤ) - (p₁ : ℤ)
      · have hEq : E = (rem - ((p₂ : ℤ) - (p₁ : ℤ))) + (q0 - 1) * (p₁ : ℤ) + 1 * (p₂ : ℤ) + 0 * (p₃ : ℤ) := by
          dsimp [rem]; ring
        rw [hEq]
        exact subSum_b_comb hp₁ hp₂ hp₃ hr0 h1151 h12 h23
          (subSum_1155_div_low (by omega) (by omega))
          (subSum_1155_div_low (by omega) (by omega)) hsub1 hsub0
      · have hEq : E = (rem - 4 * ((p₂ : ℤ) - (p₁ : ℤ))) + (q0 - 4) * (p₁ : ℤ) + 4 * (p₂ : ℤ) + 0 * (p₃ : ℤ) := by
          dsimp [rem]; ring
        rw [hEq]
        refine subSum_b_comb hp₁ hp₂ hp₃ hr0 h1151 h12 h23
          (subSum_1155_div_odd (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
          (subSum_1155_div_low (by omega) (by omega)) hsub0
        by_cases hq5' : q0 = 5
        · rw [hq5']; exact hsub1
        · exact subSum_1155_div_low (by omega) (by omega)
  · have hEq : E = rem + q0 * (p₁ : ℤ) + 0 * (p₂ : ℤ) + 0 * (p₃ : ℤ) := by dsimp [rem]; ring
    rw [hEq]
    exact subSum_b_comb hp₁ hp₂ hp₃ hr0 h1151 h12 h23
      (subSum_1155_div_full (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (subSum_1155_div_low (by omega) (by omega)) hsub0 hsub0


private def inD1155Nat (x : ℕ) : Bool :=
  decide (x ≤ 2304) && x != 2 && x != 2302 &&
  (decide (x < 1147) || decide (x > 1157) || x == 1148 || x == 1149 || x == 1155 || x == 1156)

private lemma subSum_1155_of_inD1155Nat {x : ℕ} (h : inD1155Nat x = true) :
    SubSum (1155 : ℕ).divisors (x : ℤ) := by
  unfold inD1155Nat at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at h
  exact subSum_1155_div_full (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Subcase 2: `p₂ - p₁ ≥ 1145` (so `p₁ ≤ 1165, 2296 ≤ p₂ ≤ 2310`). -/
private def checkSc2Nat (p₁ p₂ p₃ k : ℕ) : Bool :=
  let E := 12 * k + 6
  if E ≥ 33000 then true
  else
    let q0 := (E - 3) / p₁
    let tryC (b₁ b₂ b₃ : ℕ) : Bool :=
      let s := b₁ * p₁ + b₂ * p₂ + b₃ * p₃
      decide (s ≤ E) && inD1155Nat b₁ && inD1155Nat b₂ && inD1155Nat b₃ && inD1155Nat (E - s)
    tryC q0 0 0 || tryC (q0 - 1) 0 0 || tryC (q0 - 2) 1 0 || tryC (q0 - 3) 1 0 ||
      tryC (q0 - 4) 2 0 || tryC 0 1 0 || tryC 1 1 0 || tryC 0 0 1 || tryC 1 0 1

private lemma subSum_of_checkSc2Nat {p₁ p₂ p₃ r k : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hr0 : 0 < r)
    (h1151 : 1151 ≤ p₁) (h12 : p₁ < p₂) (h23 : p₂ < p₃)
    (hElt : 12 * k + 6 < 33000)
    (hchk : checkSc2Nat p₁ p₂ p₃ k = true) :
    SubSum (1155 * (p₁ * p₂ * p₃ * r)).divisors (12 * (k : ℤ) + 6) := by
  have htry : ∀ b₁ b₂ b₃ : ℕ,
      (decide (b₁ * p₁ + b₂ * p₂ + b₃ * p₃ ≤ 12 * k + 6) && inD1155Nat b₁ && inD1155Nat b₂ &&
        inD1155Nat b₃ && inD1155Nat ((12 * k + 6) - (b₁ * p₁ + b₂ * p₂ + b₃ * p₃))) = true →
      SubSum (1155 * (p₁ * p₂ * p₃ * r)).divisors (12 * (k : ℤ) + 6) := by
    intro b₁ b₂ b₃ ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    have hEq : (12 * (k : ℤ) + 6) =
        ((((12 * k + 6) - (b₁ * p₁ + b₂ * p₂ + b₃ * p₃) : ℕ) : ℤ)) +
        (b₁ : ℤ) * (p₁ : ℤ) + (b₂ : ℤ) * (p₂ : ℤ) + (b₃ : ℤ) * (p₃ : ℤ) := by
      have hle := ht.1.1.1.1
      rw [Nat.cast_sub hle]; push_cast; ring
    rw [hEq]
    exact subSum_b_comb hp₁ hp₂ hp₃ hr0 h1151 h12 h23
      (subSum_1155_of_inD1155Nat ht.2) (subSum_1155_of_inD1155Nat ht.1.1.1.2)
      (subSum_1155_of_inD1155Nat ht.1.1.2) (subSum_1155_of_inD1155Nat ht.1.2)
  unfold checkSc2Nat at hchk
  have hnotge : ¬ (12 * k + 6 ≥ 33000) := by omega
  simp only [hnotge, ↓reduceIte, Bool.or_eq_true] at hchk
  rcases hchk with (((((((h | h) | h) | h) | h) | h) | h) | h) | h <;> exact htry _ _ _ h

private lemma checkSc2_1151_2297_2309 : checkPow2 (checkSc2Nat 1151 2297 2309) 12 192 = true := by decide
private lemma checkSc2_1151_2297_2311 : checkPow2 (checkSc2Nat 1151 2297 2311) 12 192 = true := by decide
private lemma checkSc2_1151_2309_2311 : checkPow2 (checkSc2Nat 1151 2309 2311) 12 192 = true := by decide

private def checkSc2Classify (p₁ : ℕ) : Bool :=
  if !isPrimeSmall p₁ then true
  else checkPow2 (fun p₂ =>
    if !isPrimeSmall p₂ || p₂ < p₁ + 1145 || p₂ > 2310 then true
    else checkPow2 (fun p₃ =>
      if !isPrimeSmall p₃ || p₃ ≤ p₂ then true
      else if 385 * p₁ * p₂ * p₃ ^ 3 < 384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1) ^ 3 then
        decide ((p₁ = 1151 ∧ p₂ = 2297 ∧ p₃ = 2309) ∨
                (p₁ = 1151 ∧ p₂ = 2297 ∧ p₃ = 2311) ∨
                (p₁ = 1151 ∧ p₂ = 2309 ∧ p₃ = 2311))
      else true) 5 (p₂ + 1)) 4 2296

private lemma checkSc2Classify_ok : checkPow2 checkSc2Classify 4 1151 = true := by decide

private lemma subcase2_cover {p₁ p₂ p₃ r : ℕ} {E : ℤ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hr0 : 0 < r)
    (h1151 : 1151 ≤ p₁) (h12 : p₁ < p₂) (h23 : p₂ < p₃)
    (hp2_hi : p₂ ≤ 2310) (hgap : 1145 ≤ p₂ - p₁)
    (hcubic : 385 * p₁ * p₂ * p₃ ^ 3 < 384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1) ^ 3)
    (hE_lo : 2310 ≤ E) (hE_hi : E < 33000) (hE_mod : E % 12 = 6) :
    SubSum (1155 * (p₁ * p₂ * p₃ * r)).divisors E := by
  have hp1_hi : p₁ ≤ 1165 := by omega
  have hp2_lo : 2296 ≤ p₂ := by omega
  have hp3_hi : p₃ < p₂ + 1 + 2 ^ 5 := by
    by_contra hge
    have hp3_ge : 2328 ≤ p₃ := by omega
    have h1 : (p₁ + 1) * 1151 ≤ 1152 * p₁ := by nlinarith only [h1151]
    have h2 : (p₂ + 1) * 2296 ≤ 2297 * p₂ := by nlinarith only [hp2_lo]
    have h3 : (p₃ + 1) ^ 3 * 2328 ^ 3 ≤ 2329 ^ 3 * p₃ ^ 3 := by
      have : (p₃ + 1) * 2328 ≤ 2329 * p₃ := by nlinarith only [hp3_ge]
      have h := Nat.pow_le_pow_left this 3
      linarith only [h]
    have hprod : 384 * ((p₁ + 1) * 1151) * ((p₂ + 1) * 2296) * ((p₃ + 1) ^ 3 * 2328 ^ 3) ≤
        384 * (1152 * p₁) * (2297 * p₂) * (2329 ^ 3 * p₃ ^ 3) := by gcongr
    have hnum : 384 * 1152 * 2297 * 2329 ^ 3 ≤ 385 * 1151 * 2296 * 2328 ^ 3 := by norm_num
    have hfin : (384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1) ^ 3) * (1151 * 2296 * 2328 ^ 3) ≤
        (385 * p₁ * p₂ * p₃ ^ 3) * (1151 * 2296 * 2328 ^ 3) := by
      have hA : (384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1) ^ 3) * (1151 * 2296 * 2328 ^ 3) =
          384 * ((p₁ + 1) * 1151) * ((p₂ + 1) * 2296) * ((p₃ + 1) ^ 3 * 2328 ^ 3) := by ring
      have hB : 384 * (1152 * p₁) * (2297 * p₂) * (2329 ^ 3 * p₃ ^ 3) =
          (384 * 1152 * 2297 * 2329 ^ 3) * (p₁ * p₂ * p₃ ^ 3) := by ring
      have hC : (384 * 1152 * 2297 * 2329 ^ 3) * (p₁ * p₂ * p₃ ^ 3) ≤
          (385 * 1151 * 2296 * 2328 ^ 3) * (p₁ * p₂ * p₃ ^ 3) := Nat.mul_le_mul_right _ hnum
      have hD : (385 * 1151 * 2296 * 2328 ^ 3) * (p₁ * p₂ * p₃ ^ 3) =
          (385 * p₁ * p₂ * p₃ ^ 3) * (1151 * 2296 * 2328 ^ 3) := by ring
      linarith only [hprod, hA, hB, hC, hD]
    have := Nat.le_of_mul_le_mul_right hfin (by norm_num)
    omega
  have hc1 := checkPow2_sound checkSc2Classify_ok h1151 (by omega)
  unfold checkSc2Classify at hc1
  simp only [isPrimeSmall_of_prime hp₁, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc1
  have hc2 := checkPow2_sound hc1 hp2_lo (by omega)
  have hcond2 : (!isPrimeSmall p₂ || decide (p₂ < p₁ + 1145) || decide (p₂ > 2310)) = false := by
    simp [isPrimeSmall_of_prime hp₂]; omega
  simp only [hcond2, Bool.false_eq_true, ↓reduceIte] at hc2
  have hc3 := checkPow2_sound hc2 (by omega : p₂ + 1 ≤ p₃) hp3_hi
  have hcond3 : (!isPrimeSmall p₃ || decide (p₃ ≤ p₂)) = false := by
    simp [isPrimeSmall_of_prime hp₃]; omega
  simp only [hcond3, Bool.false_eq_true, ↓reduceIte, hcubic, decide_eq_true_eq] at hc3
  set k : ℕ := ((E - 6) / 12).toNat
  have hE_eq : E = 12 * (k : ℤ) + 6 := by omega
  have hk_lo : 192 ≤ k := by omega
  have hk_hi : k < 192 + 2 ^ 12 := by omega
  rw [hE_eq]
  rcases hc3 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact subSum_of_checkSc2Nat hp₁ hp₂ hp₃ hr0 h1151 h12 h23 (by omega)
      (checkPow2_sound checkSc2_1151_2297_2309 hk_lo hk_hi)
  · exact subSum_of_checkSc2Nat hp₁ hp₂ hp₃ hr0 h1151 h12 h23 (by omega)
      (checkPow2_sound checkSc2_1151_2297_2311 hk_lo hk_hi)
  · exact subSum_of_checkSc2Nat hp₁ hp₂ hp₃ hr0 h1151 h12 h23 (by omega)
      (checkPow2_sound checkSc2_1151_2309_2311 hk_lo hk_hi)

/-- Subcase 4 checker: `p₁ ∈ [1163, 1345]`, `p₂ ∈ [p₁ + 2, 1564]`, `E = p₁ + p₂ + c`, `p₃ = E - d`. -/
private def checkSc4Triple (p₁ p₂ E p₃ : ℕ) : Bool :=
  if !isPrimeSmall p₃ || p₃ ≤ p₂ then true
  else
    let B0 := 385 * p₁ * p₂ * p₃
    let S0 := 384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1)
    if B0 * p₃ * p₃ ≥ S0 * (p₃ + 1) * (p₃ + 1) then true
    else
      let E6 := E / 6
      if E6 % Nat.gcd S0 B0 != 0 then true
      else checkP4Range B0 S0 (B0 - S0) E6 9 (p₃ / 6)

private def checkSc4Pair (p₁ p₂ : ℕ) : Bool :=
  if !isPrimeSmall p₂ || p₂ ≤ p₁ || p₂ > 1564 then true
  else
    let chkC (c : ℕ) : Bool :=
      let E := p₁ + p₂ + c
      if E % 12 != 6 || E ≥ 3 * p₁ then true
      else checkSc4Triple p₁ p₂ E (E - 1147) &&
           checkSc4Triple p₁ p₂ E (E - 1151) &&
           checkSc4Triple p₁ p₂ E (E - 1153) &&
           checkSc4Triple p₁ p₂ E (E - 1157)
    chkC 1150 && chkC 1152 && chkC 1154

private def checkSc4P1 (p₁ : ℕ) : Bool :=
  if !isPrimeSmall p₁ || p₁ > 1345 then true
  else checkPow2 (checkSc4Pair p₁) 9 (p₁ + 2)

private lemma checkSc4_part1 : checkPow2 checkSc4P1 7 1163 = true := by decide
private lemma checkSc4_part2 : checkPow2 checkSc4P1 6 1291 = true := by decide

private lemma subcase4_contra {p₁ p₂ p₃ r q : ℕ} {E : ℤ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hq : q.Prime)
    (h1151 : 1151 ≤ p₁) (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h3q : p₃ < q)
    (hp1_hi : p₁ ≤ 1922) (hp2_hi : p₂ ≤ 2310) (hp3_hi : p₃ ≤ 3473)
    (hgap : p₂ - p₁ ≤ 1144)
    (hr : r = 1 ∨ r = p₁ ∨ r = p₂ ∨ r = p₃ ∨ (r.Prime ∧ p₃ < r ∧ r < q))
    (hcopq : (1155 * (p₁ * p₂ * p₃ * r)).Coprime q)
    (hab : (1155 * (p₁ * p₂ * p₃ * r) * q).Abundant)
    (hdef_b : (1155 * (p₁ * p₂ * p₃ * r)).Deficient)
    (hE_def : E = (sigma 1 (1155 * (p₁ * p₂ * p₃ * r) * q) : ℤ) -
      2 * ((1155 * (p₁ * p₂ * p₃ * r) * q : ℕ) : ℤ))
    (hE_lo : (p₁ : ℤ) + 2302 ≤ E) (hE_hi : E ≤ 3 * (p₁ : ℤ) + 2) (hE_mod : E % 12 = 6)
    (hnotSub : ¬ SubSum (1155 * (p₁ * p₂ * p₃ * r)).divisors E) : False := by
  have hr0 : 0 < r := by
    rcases hr with rfl | rfl | rfl | rfl | ⟨hrp, _, _⟩ <;>
      [norm_num; exact hp₁.pos; exact hp₂.pos; exact hp₃.pos; exact hrp.pos]
  have hp1_odd : (p₁ : ℤ) % 2 = 1 := by rcases hp₁.eq_two_or_odd with h | h <;> omega
  have hp2_odd : (p₂ : ℤ) % 2 = 1 := by rcases hp₂.eq_two_or_odd with h | h <;> omega
  have hp3_odd : (p₃ : ℤ) % 2 = 1 := by rcases hp₃.eq_two_or_odd with h | h <;> omega
  have hsub0 : SubSum (1155 : ℕ).divisors 0 := subSum_1155_div_special 0 (by omega)
  have hsub1 : SubSum (1155 : ℕ).divisors 1 := subSum_1155_div_special 1 (by omega)
  have hsub3 : SubSum (1155 : ℕ).divisors 3 := subSum_1155_div_low (by omega) (by omega)
  -- 1. E ≥ p₂ + 2305 (else (0,1,0) covers E)
  have hE_p2 : (p₂ : ℤ) + 2305 ≤ E := by
    by_contra hlt
    have hEq : E = (E - (p₂ : ℤ)) + 0 * (p₁ : ℤ) + 1 * (p₂ : ℤ) + 0 * (p₃ : ℤ) := by ring
    exact hnotSub (hEq ▸ subSum_b_comb hp₁ hp₂ hp₃ hr0 h1151 h12 h23
      (subSum_1155_div_odd (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      hsub0 hsub1 hsub0)
  -- 2. E - p₁ - p₂ ∈ {1150, 1152, 1154} (else (1,1,0) covers E)
  have hc_mem : E - (p₁ : ℤ) - (p₂ : ℤ) = 1150 ∨ E - (p₁ : ℤ) - (p₂ : ℤ) = 1152 ∨
      E - (p₁ : ℤ) - (p₂ : ℤ) = 1154 := by
    by_contra hnot
    have hEq : E = (E - (p₁ : ℤ) - (p₂ : ℤ)) + 1 * (p₁ : ℤ) + 1 * (p₂ : ℤ) + 0 * (p₃ : ℤ) := by ring
    exact hnotSub (hEq ▸ subSum_b_comb hp₁ hp₂ hp₃ hr0 h1151 h12 h23
      (subSum_1155_div_even (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      hsub1 hsub1 hsub0)
  -- 3. E < 3 * p₁ (else (3,0,0) covers E since E - 3*p₁ = 1 ∈ D(1155))
  have hE_lt3p1 : E < 3 * (p₁ : ℤ) := by
    by_contra hge
    have hEq : E = (E - 3 * (p₁ : ℤ)) + 3 * (p₁ : ℤ) + 0 * (p₂ : ℤ) + 0 * (p₃ : ℤ) := by ring
    exact hnotSub (hEq ▸ subSum_b_comb hp₁ hp₂ hp₃ hr0 h1151 h12 h23
      (by
        have h1 : E - 3 * (p₁ : ℤ) = 1 := by omega
        rw [h1]; exact hsub1) hsub3 hsub0 hsub0)
  -- 4. 1163 ≤ p₁ (since p₁ = 1151 or 1153 leaves no E ≡ 6 (mod 12) in [p₁+2302, 3p₁-1])
  have hp1_1163 : 1163 ≤ p₁ := by
    have hgt1151 : 1151 < p₁ := by omega
    have hge1153 := prime_ge_1153_of_gt_1151 hp₁ hgt1151
    have hgt1153 : 1153 < p₁ := by omega
    exact prime_ge_1163_of_gt_1153 hp₁ hgt1153
  -- 5. E - p₃ ∈ {1147, 1151, 1153, 1157} (else (0,0,1), (1,0,1), or (0,1,1) covers E)
  have hd_mem : E - (p₃ : ℤ) = 1147 ∨ E - (p₃ : ℤ) = 1151 ∨ E - (p₃ : ℤ) = 1153 ∨ E - (p₃ : ℤ) = 1157 := by
    by_contra hnot
    by_cases hle2304 : E - (p₃ : ℤ) ≤ 2304
    · have hEq : E = (E - (p₃ : ℤ)) + 0 * (p₁ : ℤ) + 0 * (p₂ : ℤ) + 1 * (p₃ : ℤ) := by ring
      exact hnotSub (hEq ▸ subSum_b_comb hp₁ hp₂ hp₃ hr0 h1151 h12 h23
        (subSum_1155_div_odd (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        hsub0 hsub0 hsub1)
    · -- E - p₃ ≥ 2305: try (1,0,1)
      by_cases h101 : E - (p₁ : ℤ) - (p₃ : ℤ) = 1150 ∨ E - (p₁ : ℤ) - (p₃ : ℤ) = 1152 ∨
          E - (p₁ : ℤ) - (p₃ : ℤ) = 1154
      · -- Then p₃ - p₂ ∈ {2, 4}; try (0,1,1)!
        -- Note: cannot have p₂ = p₁ + 2 and p₃ = p₂ + 2 (mod 3 contradiction for primes > 3)
        have hnot_twin3 : ¬ (p₂ = p₁ + 2 ∧ p₃ = p₂ + 2) := by
          rintro ⟨h2, h3⟩
          have hm1 : p₁ % 3 ≠ 0 := fun h => by
            have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hp₁).mp (Nat.dvd_of_mod_eq_zero h); omega
          have hm2 : p₂ % 3 ≠ 0 := fun h => by
            have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hp₂).mp (Nat.dvd_of_mod_eq_zero h); omega
          have hm3 : p₃ % 3 ≠ 0 := fun h => by
            have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hp₃).mp (Nat.dvd_of_mod_eq_zero h); omega
          omega
        have hEq : E = (E - (p₂ : ℤ) - (p₃ : ℤ)) + 0 * (p₁ : ℤ) + 1 * (p₂ : ℤ) + 1 * (p₃ : ℤ) := by ring
        exact hnotSub (hEq ▸ subSum_b_comb hp₁ hp₂ hp₃ hr0 h1151 h12 h23
          (subSum_1155_div_even (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          hsub0 hsub1 hsub1)
      · have hEq : E = (E - (p₁ : ℤ) - (p₃ : ℤ)) + 1 * (p₁ : ℤ) + 0 * (p₂ : ℤ) + 1 * (p₃ : ℤ) := by ring
        exact hnotSub (hEq ▸ subSum_b_comb hp₁ hp₂ hp₃ hr0 h1151 h12 h23
          (subSum_1155_div_even (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          hsub1 hsub0 hsub1)
  -- 6. Force r = p₄ prime via not_four_prime_of_ge_1153_1163_2311
  have hr_prime : r.Prime ∧ p₃ < r ∧ r < q := by
    rcases hr with hr0' | hr1 | hr2 | hr3 | h5
    · exact False.elim (not_four_prime_of_ge_1153_1163_2311 hp₁ hp₂ hp₃ hq
        (by omega) (by omega) (by omega) h12 h23 h3q (Or.inl hr0') hcopq hab)
    · exact False.elim (not_four_prime_of_ge_1153_1163_2311 hp₁ hp₂ hp₃ hq
        (by omega) (by omega) (by omega) h12 h23 h3q (Or.inr (Or.inl hr1)) hcopq hab)
    · exact False.elim (not_four_prime_of_ge_1153_1163_2311 hp₁ hp₂ hp₃ hq
        (by omega) (by omega) (by omega) h12 h23 h3q (Or.inr (Or.inr (Or.inl hr2))) hcopq hab)
    · exact False.elim (not_four_prime_of_ge_1153_1163_2311 hp₁ hp₂ hp₃ hq
        (by omega) (by omega) (by omega) h12 h23 h3q (Or.inr (Or.inr (Or.inr hr3))) hcopq hab)
    · exact h5
  -- 7. Upper bounds p₁ ≤ 1345, p₂ ≤ 1564 from cubic_abundant_of_structure
  have hcubic := cubic_abundant_of_structure hp₁ hp₂ hp₃ hq h1151 h12 h23 h3q hp3_hi hr hcopq hab
  have hp1_1345 : p₁ ≤ 1345 := by
    by_contra hgt
    have h1 : 1346 ≤ p₁ := by omega
    have h2 : 1348 ≤ p₂ := by omega
    have h3 : 2687 ≤ p₃ := by omega
    have hc1 : (p₁ + 1) * 1346 ≤ 1347 * p₁ := by nlinarith only [h1]
    have hc2 : (p₂ + 1) * 1348 ≤ 1349 * p₂ := by nlinarith only [h2]
    have hc3 : (p₃ + 1) ^ 3 * 2687 ^ 3 ≤ 2688 ^ 3 * p₃ ^ 3 := by
      have : (p₃ + 1) * 2687 ≤ 2688 * p₃ := by nlinarith only [h3]
      have h := Nat.pow_le_pow_left this 3; linarith only [h]
    have hprod : 384 * ((p₁ + 1) * 1346) * ((p₂ + 1) * 1348) * ((p₃ + 1) ^ 3 * 2687 ^ 3) ≤
        384 * (1347 * p₁) * (1349 * p₂) * (2688 ^ 3 * p₃ ^ 3) := by gcongr
    have hnum : 384 * 1347 * 1349 * 2688 ^ 3 ≤ 385 * 1346 * 1348 * 2687 ^ 3 := by norm_num
    have hfin : (384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1) ^ 3) * (1346 * 1348 * 2687 ^ 3) ≤
        (385 * p₁ * p₂ * p₃ ^ 3) * (1346 * 1348 * 2687 ^ 3) := by
      have hA : (384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1) ^ 3) * (1346 * 1348 * 2687 ^ 3) =
          384 * ((p₁ + 1) * 1346) * ((p₂ + 1) * 1348) * ((p₃ + 1) ^ 3 * 2687 ^ 3) := by ring
      have hB : 384 * (1347 * p₁) * (1349 * p₂) * (2688 ^ 3 * p₃ ^ 3) =
          (384 * 1347 * 1349 * 2688 ^ 3) * (p₁ * p₂ * p₃ ^ 3) := by ring
      have hC : (384 * 1347 * 1349 * 2688 ^ 3) * (p₁ * p₂ * p₃ ^ 3) ≤
          (385 * 1346 * 1348 * 2687 ^ 3) * (p₁ * p₂ * p₃ ^ 3) := Nat.mul_le_mul_right _ hnum
      have hD : (385 * 1346 * 1348 * 2687 ^ 3) * (p₁ * p₂ * p₃ ^ 3) =
          (385 * p₁ * p₂ * p₃ ^ 3) * (1346 * 1348 * 2687 ^ 3) := by ring
      linarith only [hprod, hA, hB, hC, hD]
    have := Nat.le_of_mul_le_mul_right hfin (by norm_num); omega
  have hp2_1564 : p₂ ≤ 1564 := by
    by_contra hgt
    have h2 : 1565 ≤ p₂ := by omega
    have h3 : 2721 ≤ p₃ := by omega
    have hc1 : (p₁ + 1) * 1163 ≤ 1164 * p₁ := by nlinarith only [hp1_1163]
    have hc2 : (p₂ + 1) * 1565 ≤ 1566 * p₂ := by nlinarith only [h2]
    have hc3 : (p₃ + 1) ^ 3 * 2721 ^ 3 ≤ 2722 ^ 3 * p₃ ^ 3 := by
      have : (p₃ + 1) * 2721 ≤ 2722 * p₃ := by nlinarith only [h3]
      have h := Nat.pow_le_pow_left this 3; linarith only [h]
    have hprod : 384 * ((p₁ + 1) * 1163) * ((p₂ + 1) * 1565) * ((p₃ + 1) ^ 3 * 2721 ^ 3) ≤
        384 * (1164 * p₁) * (1566 * p₂) * (2722 ^ 3 * p₃ ^ 3) := by gcongr
    have hnum : 384 * 1164 * 1566 * 2722 ^ 3 ≤ 385 * 1163 * 1565 * 2721 ^ 3 := by norm_num
    have hfin : (384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1) ^ 3) * (1163 * 1565 * 2721 ^ 3) ≤
        (385 * p₁ * p₂ * p₃ ^ 3) * (1163 * 1565 * 2721 ^ 3) := by
      have hA : (384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1) ^ 3) * (1163 * 1565 * 2721 ^ 3) =
          384 * ((p₁ + 1) * 1163) * ((p₂ + 1) * 1565) * ((p₃ + 1) ^ 3 * 2721 ^ 3) := by ring
      have hB : 384 * (1164 * p₁) * (1566 * p₂) * (2722 ^ 3 * p₃ ^ 3) =
          (384 * 1164 * 1566 * 2722 ^ 3) * (p₁ * p₂ * p₃ ^ 3) := by ring
      have hC : (384 * 1164 * 1566 * 2722 ^ 3) * (p₁ * p₂ * p₃ ^ 3) ≤
          (385 * 1163 * 1565 * 2721 ^ 3) * (p₁ * p₂ * p₃ ^ 3) := Nat.mul_le_mul_right _ hnum
      have hD : (385 * 1163 * 1565 * 2721 ^ 3) * (p₁ * p₂ * p₃ ^ 3) =
          (385 * p₁ * p₂ * p₃ ^ 3) * (1163 * 1565 * 2721 ^ 3) := by ring
      linarith only [hprod, hA, hB, hC, hD]
    have := Nat.le_of_mul_le_mul_right hfin (by norm_num); omega
  -- 8. Invoke checkSc4_part1 / checkSc4_part2!
  have hchk1 : checkSc4P1 p₁ = true := by
    by_cases hlt : p₁ < 1291
    · exact checkPow2_sound checkSc4_part1 hp1_1163 (by omega)
    · exact checkPow2_sound checkSc4_part2 (by omega) (by omega)
  unfold checkSc4P1 at hchk1
  have hc1' : (!isPrimeSmall p₁ || decide (p₁ > 1345)) = false := by
    simp [isPrimeSmall_of_prime hp₁]; omega
  simp only [hc1', Bool.false_eq_true, ↓reduceIte] at hchk1
  have hchk2 := checkPow2_sound hchk1 (by omega : p₁ + 2 ≤ p₂) (by omega : p₂ < p₁ + 2 + 2 ^ 9)
  unfold checkSc4Pair at hchk2
  have hc2' : (!isPrimeSmall p₂ || decide (p₂ ≤ p₁) || decide (p₂ > 1564)) = false := by
    simp [isPrimeSmall_of_prime hp₂]; omega
  simp only [hc2', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk2
  set En : ℕ := E.toNat
  have hEn : (En : ℤ) = E := Int.toNat_of_nonneg (by omega)
  have hEn_mod : En % 12 = 6 := by omega
  have hEn_lt3p1 : En < 3 * p₁ := by omega
  have hchk3 : checkSc4Triple p₁ p₂ En p₃ = true := by
    have hfromC : ∀ c : ℕ, En = p₁ + p₂ + c →
        (let E := p₁ + p₂ + c;
         if E % 12 != 6 || E ≥ 3 * p₁ then true
         else checkSc4Triple p₁ p₂ E (E - 1147) && checkSc4Triple p₁ p₂ E (E - 1151) &&
              checkSc4Triple p₁ p₂ E (E - 1153) && checkSc4Triple p₁ p₂ E (E - 1157)) = true →
        checkSc4Triple p₁ p₂ En p₃ = true := by
      intro c hEc hcc
      dsimp only at hcc
      rw [← hEc] at hcc
      have hif : (En % 12 != 6 || decide (En ≥ 3 * p₁)) = false := by simp [hEn_mod]; omega
      simp only [hif, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcc
      rcases hd_mem with h | h | h | h
      · have : p₃ = En - 1147 := by omega
        rw [this]; exact hcc.1.1.1
      · have : p₃ = En - 1151 := by omega
        rw [this]; exact hcc.1.1.2
      · have : p₃ = En - 1153 := by omega
        rw [this]; exact hcc.1.2
      · have : p₃ = En - 1157 := by omega
        rw [this]; exact hcc.2
    rcases hc_mem with h | h | h
    · exact hfromC 1150 (by omega) hchk2.1.1
    · exact hfromC 1152 (by omega) hchk2.1.2
    · exact hfromC 1154 (by omega) hchk2.2
  unfold checkSc4Triple at hchk3
  have hc3' : (!isPrimeSmall p₃ || decide (p₃ ≤ p₂)) = false := by
    simp [isPrimeSmall_of_prime hp₃]; omega
  simp only [hc3', Bool.false_eq_true, ↓reduceIte] at hchk3
  have hE6 : (sigma 1 (1155 * (p₁ * p₂ * p₃ * r) * q) : ℤ) -
      2 * ((1155 * (p₁ * p₂ * p₃ * r) * q : ℕ) : ℤ) = 6 * ((En / 6 : ℕ) : ℤ) := by omega
  have h5 := five_prime_excess_props hp₁ hp₂ hp₃ hr_prime.1 hq h1151 h12 h23 hr_prime.2.1 hr_prime.2.2
    hcopq hdef_b (by omega) (En / 6) hE6
  dsimp only at h5 hchk3
  have hnot_ge : ¬ (385 * p₁ * p₂ * p₃ * p₃ * p₃ ≥ 384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1) * (p₃ + 1) * (p₃ + 1)) := by
    omega
  have hgcd0 : (En / 6 % Nat.gcd (384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1)) (385 * p₁ * p₂ * p₃) != 0) = false := by
    simp [Nat.mod_eq_zero_of_dvd h5.2.2.2.1]
  have hif_q3 : ¬ (385 * p₁ * p₂ * p₃ * p₃ * p₃ ≥ 384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1) * (p₃ + 1) * (p₃ + 1)) := hnot_ge
  simp only [h5.2.2.1.not_ge, ↓reduceIte, hgcd0, Bool.false_eq_true] at hchk3
  exact checkP4Range_contra hr_prime.1 (by omega) (by omega) h5.2.1 h5.1 h5.2.2.2.2 hchk3


/-- Subcase 5a checker: `p₂ - p₁ ≤ 10`, `p₃ - p₁ ≤ 10`, `E = p₁ + d` (`d ∈ {1147,1151,1153,1157}`). -/
private def checkFourPrime (p₁ p₂ p₃ E : ℕ) : Bool :=
  let chk (b s : ℕ) : Bool :=
    if s ≥ 2 * b then true else (s - E) % (2 * b - s) != 0
  let b0 := 1155 * p₁ * p₂ * p₃
  chk b0 (2304 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1)) &&
  chk (b0 * p₁) (2304 * (p₁ * p₁ + p₁ + 1) * (p₂ + 1) * (p₃ + 1)) &&
  chk (b0 * p₂) (2304 * (p₁ + 1) * (p₂ * p₂ + p₂ + 1) * (p₃ + 1)) &&
  chk (b0 * p₃) (2304 * (p₁ + 1) * (p₂ + 1) * (p₃ * p₃ + p₃ + 1))

private lemma checkFourPrime_contra {p₁ p₂ p₃ r q En : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hq : q.Prime)
    (h1151 : 1151 ≤ p₁) (h12 : p₁ < p₂) (h23 : p₂ < p₃)
    (hr : r = 1 ∨ r = p₁ ∨ r = p₂ ∨ r = p₃)
    (hcopq : (1155 * (p₁ * p₂ * p₃ * r)).Coprime q)
    (hdef_b : (1155 * (p₁ * p₂ * p₃ * r)).Deficient)
    (hEeq : (En : ℤ) = (sigma 1 (1155 * (p₁ * p₂ * p₃ * r) * q) : ℤ) -
      2 * ((1155 * (p₁ * p₂ * p₃ * r) * q : ℕ) : ℤ))
    (hchk : checkFourPrime p₁ p₂ p₃ En = true) : False := by
  set b := 1155 * (p₁ * p₂ * p₃ * r)
  have hcop1 := coprime_1155_of_prime_ge_1151 hp₁ h1151
  have hcop2 := coprime_1155_of_prime_ge_1151 hp₂ (by omega)
  have hcop3 := coprime_1155_of_prime_ge_1151 hp₃ (by omega)
  have hc12 : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr (by omega)
  have hc13 : Nat.Coprime p₁ p₃ := (Nat.coprime_primes hp₁ hp₃).mpr (by omega)
  have hc23 : Nat.Coprime p₂ p₃ := (Nat.coprime_primes hp₂ hp₃).mpr (by omega)
  have hchk_one : ∀ (b' s' : ℕ), b = b' → sigma 1 b = s' →
      (if s' ≥ 2 * b' then true else (s' - En) % (2 * b' - s') != 0) = true → False := by
    intro b' s' hb' hs' hc
    have hb_pos : 0 < b := by
      have : 0 < r := by rcases hr with rfl | rfl | rfl | rfl <;> [norm_num; exact hp₁.pos; exact hp₂.pos; exact hp₃.pos]
      have := hp₁.pos; have := hp₂.pos; have := hp₃.pos; positivity
    have hlt : s' < 2 * b' := by
      have := (deficient_iff_sigma_lt hb_pos).mp hdef_b
      rw [hs', hb'] at this; exact this
    have hnot : ¬ (s' ≥ 2 * b') := by omega
    simp only [hnot, ↓reduceIte, bne_iff_ne, ne_eq] at hc
    have hex := excess_eq hq hcopq
    rw [hs', hb'] at hex
    have hEeq' := hEeq
    rw [hb'] at hEeq'
    have hEn_le : En ≤ s' := by
      have h1 : (En : ℤ) = (s' : ℤ) * ((q : ℤ) + 1) - 2 * (b' : ℤ) * (q : ℤ) := by linarith only [hex, hEeq']
      have hlt_z : (s' : ℤ) < 2 * (b' : ℤ) := by exact_mod_cast hlt
      have hq0 : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
      have : (En : ℤ) ≤ (s' : ℤ) := by nlinarith only [h1, hlt_z, hq0]
      exact_mod_cast this
    have hnum_eq : s' - En = q * (2 * b' - s') := by
      have hz : ((s' - En : ℕ) : ℤ) = ((q * (2 * b' - s') : ℕ) : ℤ) := by
        rw [Nat.cast_sub hEn_le, Nat.cast_mul, Nat.cast_sub hlt.le]
        push_cast; linarith only [hex, hEeq']
      exact Int.ofNat.inj hz
    rw [hnum_eq, Nat.mul_mod_left] at hc
    exact hc rfl
  unfold checkFourPrime at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hr with hr0 | hr1 | hr2 | hr3
  · apply hchk_one (1155 * p₁ * p₂ * p₃) (2304 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1))
      (by dsimp [b]; rw [hr0]; ring) _ hchk.1.1.1
    have hbeq : b = 1155 * (p₁ * (p₂ * p₃)) := by dsimp [b]; rw [hr0]; ring
    rw [hbeq, isMultiplicative_sigma.map_mul_of_coprime (hcop1.mul_right (hcop2.mul_right hcop3)),
        isMultiplicative_sigma.map_mul_of_coprime (hc12.mul_right hc13),
        isMultiplicative_sigma.map_mul_of_coprime hc23,
        sigma_1155, sigma_prime_val hp₁, sigma_prime_val hp₂, sigma_prime_val hp₃]; ring
  · apply hchk_one (1155 * p₁ * p₂ * p₃ * p₁) (2304 * (p₁ * p₁ + p₁ + 1) * (p₂ + 1) * (p₃ + 1))
      (by dsimp [b]; rw [hr1]; ring) _ hchk.1.1.2
    have hbeq : b = 1155 * (p₁ ^ 2 * (p₂ * p₃)) := by dsimp [b]; rw [hr1]; ring
    rw [hbeq, isMultiplicative_sigma.map_mul_of_coprime ((hcop1.pow_right 2).mul_right (hcop2.mul_right hcop3)),
        isMultiplicative_sigma.map_mul_of_coprime ((hc12.pow_left 2).mul_right (hc13.pow_left 2)),
        isMultiplicative_sigma.map_mul_of_coprime hc23,
        sigma_1155, sigma_prime_sq hp₁, sigma_prime_val hp₂, sigma_prime_val hp₃]; ring
  · apply hchk_one (1155 * p₁ * p₂ * p₃ * p₂) (2304 * (p₁ + 1) * (p₂ * p₂ + p₂ + 1) * (p₃ + 1))
      (by dsimp [b]; rw [hr2]; ring) _ hchk.1.2
    have hbeq : b = 1155 * (p₂ ^ 2 * (p₁ * p₃)) := by dsimp [b]; rw [hr2]; ring
    rw [hbeq, isMultiplicative_sigma.map_mul_of_coprime ((hcop2.pow_right 2).mul_right (hcop1.mul_right hcop3)),
        isMultiplicative_sigma.map_mul_of_coprime ((hc12.symm.pow_left 2).mul_right (hc23.pow_left 2)),
        isMultiplicative_sigma.map_mul_of_coprime hc13,
        sigma_1155, sigma_prime_sq hp₂, sigma_prime_val hp₁, sigma_prime_val hp₃]; ring
  · apply hchk_one (1155 * p₁ * p₂ * p₃ * p₃) (2304 * (p₁ + 1) * (p₂ + 1) * (p₃ * p₃ + p₃ + 1))
      (by dsimp [b]; rw [hr3]; ring) _ hchk.2
    have hbeq : b = 1155 * (p₃ ^ 2 * (p₁ * p₂)) := by dsimp [b]; rw [hr3]; ring
    rw [hbeq, isMultiplicative_sigma.map_mul_of_coprime ((hcop3.pow_right 2).mul_right (hcop1.mul_right hcop2)),
        isMultiplicative_sigma.map_mul_of_coprime ((hc13.symm.pow_left 2).mul_right (hc23.symm.pow_left 2)),
        isMultiplicative_sigma.map_mul_of_coprime hc12,
        sigma_1155, sigma_prime_sq hp₃, sigma_prime_val hp₁, sigma_prime_val hp₂]; ring

private def checkSc5aTriple (p₁ p₂ p₃ E : ℕ) : Bool :=
  if !isPrimeSmall p₃ || p₃ ≤ p₂ || inD1155Nat (E - p₃) then true
  else
    let ok4 := checkFourPrime p₁ p₂ p₃ E
    let B0 := 385 * p₁ * p₂ * p₃
    let S0 := 384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1)
    let E6 := E / 6
    let ok5 := if E6 % Nat.gcd S0 B0 != 0 then true
               else checkP4Range B0 S0 (B0 - S0) E6 11 (p₃ / 6)
    ok4 && ok5

private def checkSc5aP1 (p₁ : ℕ) : Bool :=
  if !isPrimeSmall p₁ || p₁ > 1922 then true
  else
    let chkD (d : ℕ) : Bool :=
      let E := p₁ + d
      if E % 12 != 6 || E < 2310 then true
      else
        let chkP2 (off2 : ℕ) : Bool :=
          let p₂ := p₁ + off2
          if !isPrimeSmall p₂ || inD1155Nat (E - p₂) then true
          else
            checkSc5aTriple p₁ p₂ (p₁ + 4) E &&
            checkSc5aTriple p₁ p₂ (p₁ + 6) E &&
            checkSc5aTriple p₁ p₂ (p₁ + 8) E &&
            checkSc5aTriple p₁ p₂ (p₁ + 10) E
        chkP2 2 && chkP2 4 && chkP2 6 && chkP2 8
    chkD 1147 && chkD 1151 && chkD 1153 && chkD 1157

private lemma checkSc5a_ok : checkPow2 checkSc5aP1 10 1151 = true := by decide

/-- Subcase 5b classifier + 8 pairs. -/
private def checkSc5bClassify (p₁ : ℕ) : Bool :=
  if !isPrimeSmall p₁ || p₁ > 1402 then true
  else
    let chkD (d : ℕ) : Bool :=
      let E := p₁ + d
      if E % 12 != 6 || E < 2310 then true
      else
        let chkP2 (off2 : ℕ) : Bool :=
          let p₂ := p₁ + off2
          if !isPrimeSmall p₂ || inD1155Nat (E - p₂) then true
          else if 385 * p₁ * p₂ * (E + 1) ^ 3 ≥ 384 * (p₁ + 1) * (p₂ + 1) * (E + 2) ^ 3 then true
          else if (E / 6) % Nat.gcd (384 * (p₁ + 1) * (p₂ + 1)) (385 * p₁ * p₂) != 0 then true
          else decide (
            (p₁ = 1153 ∧ p₂ = 1163 ∧ E = 2310) ∨
            (p₁ = 1213 ∧ p₂ = 1223 ∧ E = 2370) ∨
            (p₁ = 1277 ∧ p₂ = 1279 ∧ E = 2430) ∨
            (p₁ = 1277 ∧ p₂ = 1283 ∧ E = 2430) ∨
            (p₁ = 1279 ∧ p₂ = 1283 ∧ E = 2430) ∨
            (p₁ = 1303 ∧ p₂ = 1307 ∧ E = 2454) ∨
            (p₁ = 1321 ∧ p₂ = 1327 ∧ E = 2478) ∨
            (p₁ = 1361 ∧ p₂ = 1367 ∧ E = 2514))
        chkP2 2 && chkP2 4 && chkP2 6 && chkP2 8 && chkP2 10
    chkD 1147 && chkD 1151 && chkD 1153 && chkD 1157

private lemma checkSc5bClassify_ok : checkPow2 checkSc5bClassify 8 1153 = true := by decide

private def checkSc5bP3 (p₁ p₂ E6 p₃ : ℕ) : Bool :=
  if !isPrimeSmall p₃ then true
  else
    let B0 := 385 * p₁ * p₂ * p₃
    let S0 := 384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1)
    if B0 * p₃ * p₃ ≥ S0 * (p₃ + 1) * (p₃ + 1) then true
    else if E6 % Nat.gcd S0 B0 != 0 then true
    else checkP4Range B0 S0 (B0 - S0) E6 9 (p₃ / 6)

private lemma c5b_1a : checkPow2 (checkSc5bP3 1153 1163 385) 7 2311 = true := by decide
private lemma c5b_1b : checkPow2 (checkSc5bP3 1153 1163 385) 7 2439 = true := by decide
private lemma c5b_1c : checkPow2 (checkSc5bP3 1153 1163 385) 8 2567 = true := by decide
private lemma c5b_1d : checkPow2 (checkSc5bP3 1153 1163 385) 8 2823 = true := by decide
private lemma c5b_1e : checkPow2 (checkSc5bP3 1153 1163 385) 8 3079 = true := by decide
private lemma c5b_1f : checkPow2 (checkSc5bP3 1153 1163 385) 7 3335 = true := by decide
private lemma c5b_2a : checkPow2 (checkSc5bP3 1213 1223 395) 8 2371 = true := by decide
private lemma c5b_2b : checkPow2 (checkSc5bP3 1213 1223 395) 8 2627 = true := by decide
private lemma c5b_2c : checkPow2 (checkSc5bP3 1213 1223 395) 8 2883 = true := by decide
private lemma c5b_3  : checkPow2 (checkSc5bP3 1277 1279 405) 9 2431 = true := by decide
private lemma c5b_4  : checkPow2 (checkSc5bP3 1277 1283 405) 9 2431 = true := by decide
private lemma c5b_5  : checkPow2 (checkSc5bP3 1279 1283 405) 9 2431 = true := by decide
private lemma c5b_6  : checkPow2 (checkSc5bP3 1303 1307 409) 9 2455 = true := by decide
private lemma c5b_7  : checkPow2 (checkSc5bP3 1321 1327 413) 9 2479 = true := by decide
private lemma c5b_8  : checkPow2 (checkSc5bP3 1361 1367 419) 7 2515 = true := by decide

private lemma cubic_mono_p3 {p₁ p₂ a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (h : 384 * (p₁ + 1) * (p₂ + 1) * (a + 1) ^ 3 ≤ 385 * p₁ * p₂ * a ^ 3) :
    384 * (p₁ + 1) * (p₂ + 1) * (b + 1) ^ 3 ≤ 385 * p₁ * p₂ * b ^ 3 := by
  have h1 : a * (b + 1) ≤ (a + 1) * b := by nlinarith only [hab]
  have h2 : (a * (b + 1)) ^ 3 ≤ ((a + 1) * b) ^ 3 := Nat.pow_le_pow_left h1 3
  have h3 : 384 * (p₁ + 1) * (p₂ + 1) * (a * (b + 1)) ^ 3 ≤
      384 * (p₁ + 1) * (p₂ + 1) * ((a + 1) * b) ^ 3 := Nat.mul_le_mul_left _ h2
  have h4 : 384 * (p₁ + 1) * (p₂ + 1) * ((a + 1) * b) ^ 3 =
      (384 * (p₁ + 1) * (p₂ + 1) * (a + 1) ^ 3) * b ^ 3 := by ring
  have h5 : (384 * (p₁ + 1) * (p₂ + 1) * (a + 1) ^ 3) * b ^ 3 ≤ (385 * p₁ * p₂ * a ^ 3) * b ^ 3 :=
    Nat.mul_le_mul_right _ h
  have h6 : (385 * p₁ * p₂ * a ^ 3) * b ^ 3 = (385 * p₁ * p₂ * b ^ 3) * a ^ 3 := by ring
  have h7 : 384 * (p₁ + 1) * (p₂ + 1) * (a * (b + 1)) ^ 3 =
      (384 * (p₁ + 1) * (p₂ + 1) * (b + 1) ^ 3) * a ^ 3 := by ring
  have h8 : (384 * (p₁ + 1) * (p₂ + 1) * (b + 1) ^ 3) * a ^ 3 ≤ (385 * p₁ * p₂ * b ^ 3) * a ^ 3 := by
    linarith only [h3, h4, h5, h6, h7]
  exact Nat.le_of_mul_le_mul_right h8 (pow_pos ha 3)

private lemma subcase5_contra {p₁ p₂ p₃ r q : ℕ} {E : ℤ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hq : q.Prime)
    (h1151 : 1151 ≤ p₁) (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h3q : p₃ < q)
    (hp1_hi : p₁ ≤ 1922) (hp2_hi : p₂ ≤ 2310) (hp3_hi : p₃ ≤ 3473)
    (hgap : p₂ - p₁ ≤ 1144)
    (hr : r = 1 ∨ r = p₁ ∨ r = p₂ ∨ r = p₃ ∨ (r.Prime ∧ p₃ < r ∧ r < q))
    (hcopq : (1155 * (p₁ * p₂ * p₃ * r)).Coprime q)
    (hab : (1155 * (p₁ * p₂ * p₃ * r) * q).Abundant)
    (hdef_b : (1155 * (p₁ * p₂ * p₃ * r)).Deficient)
    (hE_def : E = (sigma 1 (1155 * (p₁ * p₂ * p₃ * r) * q) : ℤ) -
      2 * ((1155 * (p₁ * p₂ * p₃ * r) * q : ℕ) : ℤ))
    (hE_lo : 2310 ≤ E) (hE_hi : E ≤ (p₁ : ℤ) + 2301) (hE_mod : E % 12 = 6)
    (hnotSub : ¬ SubSum (1155 * (p₁ * p₂ * p₃ * r)).divisors E) : False := by
  have hr0 : 0 < r := by
    rcases hr with rfl | rfl | rfl | rfl | ⟨hrp, _, _⟩ <;>
      [norm_num; exact hp₁.pos; exact hp₂.pos; exact hp₃.pos; exact hrp.pos]
  have hp1_odd : (p₁ : ℤ) % 2 = 1 := by rcases hp₁.eq_two_or_odd with h | h <;> omega
  have hp2_odd : (p₂ : ℤ) % 2 = 1 := by rcases hp₂.eq_two_or_odd with h | h <;> omega
  have hp3_odd : (p₃ : ℤ) % 2 = 1 := by rcases hp₃.eq_two_or_odd with h | h <;> omega
  have hsub0 : SubSum (1155 : ℕ).divisors 0 := subSum_1155_div_special 0 (by omega)
  have hsub1 : SubSum (1155 : ℕ).divisors 1 := subSum_1155_div_special 1 (by omega)
  -- 1. E - p₁ ∈ {1147, 1151, 1153, 1157} (else (1,0,0) covers E)
  have hd1 : E - (p₁ : ℤ) = 1147 ∨ E - (p₁ : ℤ) = 1151 ∨ E - (p₁ : ℤ) = 1153 ∨ E - (p₁ : ℤ) = 1157 := by
    by_contra hnot
    have hEq : E = (E - (p₁ : ℤ)) + 1 * (p₁ : ℤ) + 0 * (p₂ : ℤ) + 0 * (p₃ : ℤ) := by ring
    exact hnotSub (hEq ▸ subSum_b_comb hp₁ hp₂ hp₃ hr0 h1151 h12 h23
      (subSum_1155_div_odd (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      hsub1 hsub0 hsub0)
  -- 2. E - p₂ ∈ {1147, 1151, 1153} and p₂ - p₁ ≤ 10 (else (0,1,0) covers E)
  have hd2 : E - (p₂ : ℤ) = 1147 ∨ E - (p₂ : ℤ) = 1151 ∨ E - (p₂ : ℤ) = 1153 := by
    by_contra hnot
    have hEq : E = (E - (p₂ : ℤ)) + 0 * (p₁ : ℤ) + 1 * (p₂ : ℤ) + 0 * (p₃ : ℤ) := by ring
    exact hnotSub (hEq ▸ subSum_b_comb hp₁ hp₂ hp₃ hr0 h1151 h12 h23
      (subSum_1155_div_odd (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      hsub0 hsub1 hsub0)
  set En : ℕ := E.toNat
  have hEn : (En : ℤ) = E := Int.toNat_of_nonneg (by omega)
  have hnot_inD2 : inD1155Nat (En - p₂) = false := by
    unfold inD1155Nat
    rcases hd2 with h | h | h
    · have : En - p₂ = 1147 := by omega
      rw [this]; rfl
    · have : En - p₂ = 1151 := by omega
      rw [this]; rfl
    · have : En - p₂ = 1153 := by omega
      rw [this]; rfl
  -- 3. Split on p₃ ≤ E vs E + 1 ≤ p₃
  by_cases hp3_le : (p₃ : ℤ) ≤ E
  · -- Subcase 5a: E - p₃ ∈ {1147, 1151, 1153} (else (0,0,1) covers E)
    have hd3 : E - (p₃ : ℤ) = 1147 ∨ E - (p₃ : ℤ) = 1151 ∨ E - (p₃ : ℤ) = 1153 := by
      by_contra hnot
      have hEq : E = (E - (p₃ : ℤ)) + 0 * (p₁ : ℤ) + 0 * (p₂ : ℤ) + 1 * (p₃ : ℤ) := by ring
      exact hnotSub (hEq ▸ subSum_b_comb hp₁ hp₂ hp₃ hr0 h1151 h12 h23
        (subSum_1155_div_odd (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        hsub0 hsub0 hsub1)
    have hnot_inD3 : inD1155Nat (En - p₃) = false := by
      unfold inD1155Nat
      rcases hd3 with h | h | h
      · have : En - p₃ = 1147 := by omega
        rw [this]; rfl
      · have : En - p₃ = 1151 := by omega
        rw [this]; rfl
      · have : En - p₃ = 1153 := by omega
        rw [this]; rfl
    have hchk1 := checkPow2_sound checkSc5a_ok h1151 (by omega : p₁ < 1151 + 2 ^ 10)
    unfold checkSc5aP1 at hchk1
    have hc1 : (!isPrimeSmall p₁ || decide (p₁ > 1922)) = false := by simp [isPrimeSmall_of_prime hp₁]; omega
    simp only [hc1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk1
    have hchk_d : ∀ d : ℕ, En = p₁ + d →
        (let E := p₁ + d
         if E % 12 != 6 || decide (E < 2310) then true
         else
           let chkP2 (off2 : ℕ) : Bool :=
             let p₂ := p₁ + off2
             if !isPrimeSmall p₂ || inD1155Nat (E - p₂) then true
             else checkSc5aTriple p₁ p₂ (p₁ + 4) E && checkSc5aTriple p₁ p₂ (p₁ + 6) E &&
                  checkSc5aTriple p₁ p₂ (p₁ + 8) E && checkSc5aTriple p₁ p₂ (p₁ + 10) E
           chkP2 2 && chkP2 4 && chkP2 6 && chkP2 8) = true →
        checkSc5aTriple p₁ p₂ p₃ En = true := by
      intro d hEd hcd
      dsimp only at hcd
      rw [← hEd] at hcd
      have hif : (En % 12 != 6 || decide (En < 2310)) = false := by simp; omega
      simp only [hif, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcd
      have hfrom2 : ∀ off2 : ℕ, p₂ = p₁ + off2 →
          (if !isPrimeSmall (p₁ + off2) || inD1155Nat (En - (p₁ + off2)) then true
           else checkSc5aTriple p₁ (p₁ + off2) (p₁ + 4) En && checkSc5aTriple p₁ (p₁ + off2) (p₁ + 6) En &&
                checkSc5aTriple p₁ (p₁ + off2) (p₁ + 8) En && checkSc5aTriple p₁ (p₁ + off2) (p₁ + 10) En) = true →
          checkSc5aTriple p₁ p₂ p₃ En = true := by
        intro off2 hp2eq h2
        rw [← hp2eq] at h2
        have hif2 : (!isPrimeSmall p₂ || inD1155Nat (En - p₂)) = false := by
          simp [isPrimeSmall_of_prime hp₂, hnot_inD2]
        simp only [hif2, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h2
        have hp3_cases : p₃ = p₁ + 4 ∨ p₃ = p₁ + 6 ∨ p₃ = p₁ + 8 ∨ p₃ = p₁ + 10 := by omega
        rcases hp3_cases with h | h | h | h
        · rw [h]; exact h2.1.1.1
        · rw [h]; exact h2.1.1.2
        · rw [h]; exact h2.1.2
        · rw [h]; exact h2.2
      have hp2_cases : p₂ = p₁ + 2 ∨ p₂ = p₁ + 4 ∨ p₂ = p₁ + 6 ∨ p₂ = p₁ + 8 := by omega
      rcases hp2_cases with h | h | h | h
      · exact hfrom2 2 h hcd.1.1.1
      · exact hfrom2 4 h hcd.1.1.2
      · exact hfrom2 6 h hcd.1.2
      · exact hfrom2 8 h hcd.2
    have htrip : checkSc5aTriple p₁ p₂ p₃ En = true := by
      rcases hd1 with h | h | h | h
      · exact hchk_d 1147 (by omega) hchk1.1.1.1
      · exact hchk_d 1151 (by omega) hchk1.1.1.2
      · exact hchk_d 1153 (by omega) hchk1.1.2
      · exact hchk_d 1157 (by omega) hchk1.2
    unfold checkSc5aTriple at htrip
    have hif3 : (!isPrimeSmall p₃ || decide (p₃ ≤ p₂) || inD1155Nat (En - p₃)) = false := by
      simp [isPrimeSmall_of_prime hp₃, hnot_inD3]; omega
    simp only [hif3, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at htrip
    rcases hr with hr0' | hr1 | hr2 | hr3 | ⟨hrp, h3r, hrq⟩
    · exact checkFourPrime_contra hp₁ hp₂ hp₃ hq h1151 h12 h23 (Or.inl hr0') hcopq hdef_b (by omega) htrip.1
    · exact checkFourPrime_contra hp₁ hp₂ hp₃ hq h1151 h12 h23 (Or.inr (Or.inl hr1)) hcopq hdef_b (by omega) htrip.1
    · exact checkFourPrime_contra hp₁ hp₂ hp₃ hq h1151 h12 h23 (Or.inr (Or.inr (Or.inl hr2))) hcopq hdef_b (by omega) htrip.1
    · exact checkFourPrime_contra hp₁ hp₂ hp₃ hq h1151 h12 h23 (Or.inr (Or.inr (Or.inr hr3))) hcopq hdef_b (by omega) htrip.1
    · have hE6 : (sigma 1 (1155 * (p₁ * p₂ * p₃ * r) * q) : ℤ) -
          2 * ((1155 * (p₁ * p₂ * p₃ * r) * q : ℕ) : ℤ) = 6 * ((En / 6 : ℕ) : ℤ) := by omega
      have h5 := five_prime_excess_props hp₁ hp₂ hp₃ hrp hq h1151 h12 h23 h3r hrq
        hcopq hdef_b (by omega) (En / 6) hE6
      have hok5 := htrip.2
      dsimp only at h5 hok5
      have hgcd0 : (En / 6 % Nat.gcd (384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1)) (385 * p₁ * p₂ * p₃) != 0) = false := by
        simp [Nat.mod_eq_zero_of_dvd h5.2.2.2.1]
      simp only [hgcd0, Bool.false_eq_true, ↓reduceIte] at hok5
      exact checkP4Range_contra hrp (by omega) (by omega) h5.2.1 h5.1 h5.2.2.2.2 hok5
  · -- Subcase 5b: En + 1 ≤ p₃
    have hp1_1153 : 1153 ≤ p₁ := by omega
    have hp2_1163 : 1163 ≤ p₂ := by
      have hgt1153 : 1153 < p₂ := by omega
      exact prime_ge_1163_of_gt_1153 hp₂ hgt1153
    have hp3_2311 : 2311 ≤ p₃ := by omega
    have hr_prime : r.Prime ∧ p₃ < r ∧ r < q := by
      rcases hr with hr0' | hr1 | hr2 | hr3 | h5
      · exact False.elim (not_four_prime_of_ge_1153_1163_2311 hp₁ hp₂ hp₃ hq
          hp1_1153 hp2_1163 hp3_2311 h12 h23 h3q (Or.inl hr0') hcopq hab)
      · exact False.elim (not_four_prime_of_ge_1153_1163_2311 hp₁ hp₂ hp₃ hq
          hp1_1153 hp2_1163 hp3_2311 h12 h23 h3q (Or.inr (Or.inl hr1)) hcopq hab)
      · exact False.elim (not_four_prime_of_ge_1153_1163_2311 hp₁ hp₂ hp₃ hq
          hp1_1153 hp2_1163 hp3_2311 h12 h23 h3q (Or.inr (Or.inr (Or.inl hr2))) hcopq hab)
      · exact False.elim (not_four_prime_of_ge_1153_1163_2311 hp₁ hp₂ hp₃ hq
          hp1_1153 hp2_1163 hp3_2311 h12 h23 h3q (Or.inr (Or.inr (Or.inr hr3))) hcopq hab)
      · exact h5
    have hcubic := cubic_abundant_of_structure hp₁ hp₂ hp₃ hq h1151 h12 h23 h3q hp3_hi hr hcopq hab
    have hcubic_E : 385 * p₁ * p₂ * (En + 1) ^ 3 < 384 * (p₁ + 1) * (p₂ + 1) * (En + 2) ^ 3 := by
      by_contra hge
      have hmono := cubic_mono_p3 (by omega : 0 < En + 1) (by omega : En + 1 ≤ p₃) (Nat.le_of_not_lt hge)
      exact (Nat.not_le_of_gt hcubic) hmono
    have hp1_1402 : p₁ ≤ 1402 := by
      by_contra hgt
      have h1 : 1403 ≤ p₁ := by omega
      have h2 : 1405 ≤ p₂ := by omega
      have h3 : 2551 ≤ En + 1 := by omega
      have hc1 : (p₁ + 1) * 1403 ≤ 1404 * p₁ := by nlinarith only [h1]
      have hc2 : (p₂ + 1) * 1405 ≤ 1406 * p₂ := by nlinarith only [h2]
      have hc3 : (En + 2) ^ 3 * 2551 ^ 3 ≤ 2552 ^ 3 * (En + 1) ^ 3 := by
        have : (En + 2) * 2551 ≤ 2552 * (En + 1) := by nlinarith only [h3]
        have h := Nat.pow_le_pow_left this 3; linarith only [h]
      have hprod : 384 * ((p₁ + 1) * 1403) * ((p₂ + 1) * 1405) * ((En + 2) ^ 3 * 2551 ^ 3) ≤
          384 * (1404 * p₁) * (1406 * p₂) * (2552 ^ 3 * (En + 1) ^ 3) := by gcongr
      have hnum : 384 * 1404 * 1406 * 2552 ^ 3 ≤ 385 * 1403 * 1405 * 2551 ^ 3 := by norm_num
      have hfin : (384 * (p₁ + 1) * (p₂ + 1) * (En + 2) ^ 3) * (1403 * 1405 * 2551 ^ 3) ≤
          (385 * p₁ * p₂ * (En + 1) ^ 3) * (1403 * 1405 * 2551 ^ 3) := by
        have hA : (384 * (p₁ + 1) * (p₂ + 1) * (En + 2) ^ 3) * (1403 * 1405 * 2551 ^ 3) =
            384 * ((p₁ + 1) * 1403) * ((p₂ + 1) * 1405) * ((En + 2) ^ 3 * 2551 ^ 3) := by ring
        have hB : 384 * (1404 * p₁) * (1406 * p₂) * (2552 ^ 3 * (En + 1) ^ 3) =
            (384 * 1404 * 1406 * 2552 ^ 3) * (p₁ * p₂ * (En + 1) ^ 3) := by ring
        have hC : (384 * 1404 * 1406 * 2552 ^ 3) * (p₁ * p₂ * (En + 1) ^ 3) ≤
            (385 * 1403 * 1405 * 2551 ^ 3) * (p₁ * p₂ * (En + 1) ^ 3) := Nat.mul_le_mul_right _ hnum
        have hD : (385 * 1403 * 1405 * 2551 ^ 3) * (p₁ * p₂ * (En + 1) ^ 3) =
            (385 * p₁ * p₂ * (En + 1) ^ 3) * (1403 * 1405 * 2551 ^ 3) := by ring
        linarith only [hprod, hA, hB, hC, hD]
      have := Nat.le_of_mul_le_mul_right hfin (by norm_num); omega
    have hE6 : (sigma 1 (1155 * (p₁ * p₂ * p₃ * r) * q) : ℤ) -
        2 * ((1155 * (p₁ * p₂ * p₃ * r) * q : ℕ) : ℤ) = 6 * ((En / 6 : ℕ) : ℤ) := by omega
    have h5 := five_prime_excess_props hp₁ hp₂ hp₃ hr_prime.1 hq h1151 h12 h23 hr_prime.2.1 hr_prime.2.2
      hcopq hdef_b (by omega) (En / 6) hE6
    dsimp only at h5
    have hgcd12 : Nat.gcd (384 * (p₁ + 1) * (p₂ + 1)) (385 * p₁ * p₂) ∣ En / 6 := by
      have hdvd : Nat.gcd (384 * (p₁ + 1) * (p₂ + 1)) (385 * p₁ * p₂) ∣
          Nat.gcd (384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1)) (385 * p₁ * p₂ * p₃) :=
        Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
          (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
      exact dvd_trans hdvd h5.2.2.2.1
    -- Classify (p₁, p₂, En) into the 8 surviving triples!
    have hcls1 := checkPow2_sound checkSc5bClassify_ok hp1_1153 (by omega : p₁ < 1153 + 2 ^ 8)
    unfold checkSc5bClassify at hcls1
    have hif1 : (!isPrimeSmall p₁ || decide (p₁ > 1402)) = false := by simp [isPrimeSmall_of_prime hp₁]; omega
    simp only [hif1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcls1
    have hcls :
        (p₁ = 1153 ∧ p₂ = 1163 ∧ En = 2310) ∨
        (p₁ = 1213 ∧ p₂ = 1223 ∧ En = 2370) ∨
        (p₁ = 1277 ∧ p₂ = 1279 ∧ En = 2430) ∨
        (p₁ = 1277 ∧ p₂ = 1283 ∧ En = 2430) ∨
        (p₁ = 1279 ∧ p₂ = 1283 ∧ En = 2430) ∨
        (p₁ = 1303 ∧ p₂ = 1307 ∧ En = 2454) ∨
        (p₁ = 1321 ∧ p₂ = 1327 ∧ En = 2478) ∨
        (p₁ = 1361 ∧ p₂ = 1367 ∧ En = 2514) := by
      have hfromD : ∀ d : ℕ, En = p₁ + d →
          (let E := p₁ + d
           if E % 12 != 6 || decide (E < 2310) then true
           else
             let chkP2 (off2 : ℕ) : Bool :=
               let p₂ := p₁ + off2
               if !isPrimeSmall p₂ || inD1155Nat (E - p₂) then true
               else if 385 * p₁ * p₂ * (E + 1) ^ 3 ≥ 384 * (p₁ + 1) * (p₂ + 1) * (E + 2) ^ 3 then true
               else if (E / 6) % Nat.gcd (384 * (p₁ + 1) * (p₂ + 1)) (385 * p₁ * p₂) != 0 then true
               else decide (
                 (p₁ = 1153 ∧ p₂ = 1163 ∧ E = 2310) ∨
                 (p₁ = 1213 ∧ p₂ = 1223 ∧ E = 2370) ∨
                 (p₁ = 1277 ∧ p₂ = 1279 ∧ E = 2430) ∨
                 (p₁ = 1277 ∧ p₂ = 1283 ∧ E = 2430) ∨
                 (p₁ = 1279 ∧ p₂ = 1283 ∧ E = 2430) ∨
                 (p₁ = 1303 ∧ p₂ = 1307 ∧ E = 2454) ∨
                 (p₁ = 1321 ∧ p₂ = 1327 ∧ E = 2478) ∨
                 (p₁ = 1361 ∧ p₂ = 1367 ∧ E = 2514))
             chkP2 2 && chkP2 4 && chkP2 6 && chkP2 8 && chkP2 10) = true →
          ((p₁ = 1153 ∧ p₂ = 1163 ∧ En = 2310) ∨
        (p₁ = 1213 ∧ p₂ = 1223 ∧ En = 2370) ∨
        (p₁ = 1277 ∧ p₂ = 1279 ∧ En = 2430) ∨
        (p₁ = 1277 ∧ p₂ = 1283 ∧ En = 2430) ∨
        (p₁ = 1279 ∧ p₂ = 1283 ∧ En = 2430) ∨
        (p₁ = 1303 ∧ p₂ = 1307 ∧ En = 2454) ∨
        (p₁ = 1321 ∧ p₂ = 1327 ∧ En = 2478) ∨
        (p₁ = 1361 ∧ p₂ = 1367 ∧ En = 2514)) := by
        intro d hEd hcd
        dsimp only at hcd
        rw [← hEd] at hcd
        have hif : (En % 12 != 6 || decide (En < 2310)) = false := by simp; omega
        simp only [hif, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcd
        have hfrom2 : ∀ off2 : ℕ, p₂ = p₁ + off2 →
            (if !isPrimeSmall (p₁ + off2) || inD1155Nat (En - (p₁ + off2)) then true
             else if 385 * p₁ * (p₁ + off2) * (En + 1) ^ 3 ≥ 384 * (p₁ + 1) * (p₁ + off2 + 1) * (En + 2) ^ 3 then true
             else if (En / 6) % Nat.gcd (384 * (p₁ + 1) * (p₁ + off2 + 1)) (385 * p₁ * (p₁ + off2)) != 0 then true
             else decide (
               (p₁ = 1153 ∧ p₁ + off2 = 1163 ∧ En = 2310) ∨
               (p₁ = 1213 ∧ p₁ + off2 = 1223 ∧ En = 2370) ∨
               (p₁ = 1277 ∧ p₁ + off2 = 1279 ∧ En = 2430) ∨
               (p₁ = 1277 ∧ p₁ + off2 = 1283 ∧ En = 2430) ∨
               (p₁ = 1279 ∧ p₁ + off2 = 1283 ∧ En = 2430) ∨
               (p₁ = 1303 ∧ p₁ + off2 = 1307 ∧ En = 2454) ∨
               (p₁ = 1321 ∧ p₁ + off2 = 1327 ∧ En = 2478) ∨
               (p₁ = 1361 ∧ p₁ + off2 = 1367 ∧ En = 2514))) = true →
            ((p₁ = 1153 ∧ p₂ = 1163 ∧ En = 2310) ∨
        (p₁ = 1213 ∧ p₂ = 1223 ∧ En = 2370) ∨
        (p₁ = 1277 ∧ p₂ = 1279 ∧ En = 2430) ∨
        (p₁ = 1277 ∧ p₂ = 1283 ∧ En = 2430) ∨
        (p₁ = 1279 ∧ p₂ = 1283 ∧ En = 2430) ∨
        (p₁ = 1303 ∧ p₂ = 1307 ∧ En = 2454) ∨
        (p₁ = 1321 ∧ p₂ = 1327 ∧ En = 2478) ∨
        (p₁ = 1361 ∧ p₂ = 1367 ∧ En = 2514)) := by
          intro off2 hp2eq h2
          rw [← hp2eq] at h2
          have hif2a : (!isPrimeSmall p₂ || inD1155Nat (En - p₂)) = false := by
            simp [isPrimeSmall_of_prime hp₂, hnot_inD2]
          have hif2c : (En / 6 % Nat.gcd (384 * (p₁ + 1) * (p₂ + 1)) (385 * p₁ * p₂) != 0) = false := by
            simp [Nat.mod_eq_zero_of_dvd hgcd12]
          simp only [hif2a, Bool.false_eq_true, ↓reduceIte, hcubic_E.not_ge, hif2c, decide_eq_true_eq] at h2
          exact h2
        have hp2_cases : p₂ = p₁ + 2 ∨ p₂ = p₁ + 4 ∨ p₂ = p₁ + 6 ∨ p₂ = p₁ + 8 ∨ p₂ = p₁ + 10 := by omega
        rcases hp2_cases with h | h | h | h | h
        · exact hfrom2 2 h hcd.1.1.1.1
        · exact hfrom2 4 h hcd.1.1.1.2
        · exact hfrom2 6 h hcd.1.1.2
        · exact hfrom2 8 h hcd.1.2
        · exact hfrom2 10 h hcd.2
      rcases hd1 with h | h | h | h
      · exact hfromD 1147 (by omega) hcls1.1.1.1
      · exact hfromD 1151 (by omega) hcls1.1.1.2
      · exact hfromD 1153 (by omega) hcls1.1.2
      · exact hfromD 1157 (by omega) hcls1.2
    -- Helper to close any of the 8 pairs once checkSc5bP3 p₁ p₂ (En/6) p₃ = true!
    have hfinish : checkSc5bP3 p₁ p₂ (En / 6) p₃ = true → False := by
      intro hchk
      unfold checkSc5bP3 at hchk
      have hgcd0 : (En / 6 % Nat.gcd (384 * (p₁ + 1) * (p₂ + 1) * (p₃ + 1)) (385 * p₁ * p₂ * p₃) != 0) = false := by
        simp [Nat.mod_eq_zero_of_dvd h5.2.2.2.1]
      simp only [isPrimeSmall_of_prime hp₃, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        h5.2.2.1.not_ge, hgcd0] at hchk
      exact checkP4Range_contra hr_prime.1 (by omega) (by omega) h5.2.1 h5.1 h5.2.2.2.2 hchk
    rcases hcls with ⟨rfl, rfl, hEn_eq⟩ | ⟨rfl, rfl, hEn_eq⟩ | ⟨rfl, rfl, hEn_eq⟩ |
        ⟨rfl, rfl, hEn_eq⟩ | ⟨rfl, rfl, hEn_eq⟩ | ⟨rfl, rfl, hEn_eq⟩ |
        ⟨rfl, rfl, hEn_eq⟩ | ⟨rfl, rfl, hEn_eq⟩
    · have hlt : p₃ < 3463 := by
        by_contra hge
        have := cubic_mono_p3 (p₁ := 1153) (p₂ := 1163) (by norm_num : 0 < 3463) (by omega : 3463 ≤ p₃) (by norm_num)
        omega
      apply hfinish; rw [hEn_eq]
      by_cases h1 : p₃ < 2439
      · exact checkPow2_sound c5b_1a (by omega) (by omega)
      · by_cases h2 : p₃ < 2567
        · exact checkPow2_sound c5b_1b (by omega) (by omega)
        · by_cases h3 : p₃ < 2823
          · exact checkPow2_sound c5b_1c (by omega) (by omega)
          · by_cases h4 : p₃ < 3079
            · exact checkPow2_sound c5b_1d (by omega) (by omega)
            · by_cases h5' : p₃ < 3335
              · exact checkPow2_sound c5b_1e (by omega) (by omega)
              · exact checkPow2_sound c5b_1f (by omega) (by omega)
    · have hlt : p₃ < 3139 := by
        by_contra hge
        have := cubic_mono_p3 (p₁ := 1213) (p₂ := 1223) (by norm_num : 0 < 3139) (by omega : 3139 ≤ p₃) (by norm_num)
        omega
      apply hfinish; rw [hEn_eq]
      by_cases h1 : p₃ < 2627
      · exact checkPow2_sound c5b_2a (by omega) (by omega)
      · by_cases h2 : p₃ < 2883
        · exact checkPow2_sound c5b_2b (by omega) (by omega)
        · exact checkPow2_sound c5b_2c (by omega) (by omega)
    · have hlt : p₃ < 2943 := by
        by_contra hge
        have := cubic_mono_p3 (p₁ := 1277) (p₂ := 1279) (by norm_num : 0 < 2943) (by omega : 2943 ≤ p₃) (by norm_num)
        omega
      apply hfinish; rw [hEn_eq]; exact checkPow2_sound c5b_3 (by omega) (by omega)
    · have hlt : p₃ < 2943 := by
        by_contra hge
        have := cubic_mono_p3 (p₁ := 1277) (p₂ := 1283) (by norm_num : 0 < 2943) (by omega : 2943 ≤ p₃) (by norm_num)
        omega
      apply hfinish; rw [hEn_eq]; exact checkPow2_sound c5b_4 (by omega) (by omega)
    · have hlt : p₃ < 2943 := by
        by_contra hge
        have := cubic_mono_p3 (p₁ := 1279) (p₂ := 1283) (by norm_num : 0 < 2943) (by omega : 2943 ≤ p₃) (by norm_num)
        omega
      apply hfinish; rw [hEn_eq]; exact checkPow2_sound c5b_5 (by omega) (by omega)
    · have hlt : p₃ < 2967 := by
        by_contra hge
        have := cubic_mono_p3 (p₁ := 1303) (p₂ := 1307) (by norm_num : 0 < 2967) (by omega : 2967 ≤ p₃) (by norm_num)
        omega
      apply hfinish; rw [hEn_eq]; exact checkPow2_sound c5b_6 (by omega) (by omega)
    · have hlt : p₃ < 2991 := by
        by_contra hge
        have := cubic_mono_p3 (p₁ := 1321) (p₂ := 1327) (by norm_num : 0 < 2991) (by omega : 2991 ≤ p₃) (by norm_num)
        omega
      apply hfinish; rw [hEn_eq]; exact checkPow2_sound c5b_7 (by omega) (by omega)
    · have hlt : p₃ < 2643 := by
        by_contra hge
        have := cubic_mono_p3 (p₁ := 1361) (p₂ := 1367) (by norm_num : 0 < 2643) (by omega : 2643 ≤ p₃) (by norm_num)
        omega
      apply hfinish; rw [hEn_eq]; exact checkPow2_sound c5b_8 (by omega) (by omega)

/-- Case 3: `m > 1` and smallest prime `p₁ ∣ m` satisfies `1144 ≤ p₁`. -/
private lemma case_p1_ge_1144 {m q : ℕ}
    (hm1 : 1 < m) (hcop1155 : Nat.Coprime 1155 m)
    (hp1_ge : 1144 ≤ m.minFac)
    (hq : q.Prime) (hcopq : (1155 * m).Coprime q)
    (hltq : ∀ p ∈ (1155 * m).primeFactors, p < q)
    (hn_lt : 1155 * m * q < 10 ^ 21)
    (hab : (1155 * m * q).Abundant)
    (hdef : ∀ d ∈ (1155 * m * q).properDivisors, d.Deficient)
    (hnotSub : ¬ ∃ s ⊆ (1155 * m).divisors, (∑ d ∈ s, (d : ℤ)) =
      (sigma 1 (1155 * m * q) : ℤ) - 2 * ((1155 * m * q : ℕ) : ℤ))
    (hE30 : 30 ≤ (sigma 1 (1155 * m * q) : ℤ) - 2 * ((1155 * m * q : ℕ) : ℤ))
    (hEmod : ((sigma 1 (1155 * m * q) : ℤ) - 2 * ((1155 * m * q : ℕ) : ℤ)) % 12 = 6)
    (hcert : ∀ L g : ℤ, 1 ≤ L → 1 ≤ g →
      (2 * g + 1) * (2 * L + 8 * g + 8) ≤ ∑ d ∈ (1155 * m).properDivisors, (d : ℤ) →
      2 ≤ ((1155 * m : ℕ) : ℤ) - ∑ d ∈ (1155 * m).properDivisors, (d : ℤ) →
      (∀ y : ℤ, L ≤ y → y ≤ (∑ d ∈ (1155 * m).properDivisors, (d : ℤ)) - L →
        SubSum (1155 * m).properDivisors y) →
      (∀ k : ℤ, 0 ≤ k → k < ∑ d ∈ (1155 * m).properDivisors, (d : ℤ) →
        ∃ i : ℤ, SubSum (1155 * m).properDivisors i ∧ k - g < i ∧ i ≤ k) →
      ((sigma 1 (1155 * m * q) : ℤ) - 2 * ((1155 * m * q : ℕ) : ℤ)) < L ∧
        (Nat.gcd (sigma 1 (1155 * m)) (2 * (1155 * m)) : ℤ) < L) :
    False := by
  rcases structure_p1_ge_1144 hm1 hcop1155 hp1_ge hq hcopq hltq hn_lt hab with
    ⟨p₁, p₂, p₃, r, hp₁, hp₂, hp₃, h1151, h12, h23, h3q, hp1_hi, hp2_hi, hp3_hi, hm_eq, hstruct⟩
  subst hm_eq
  have hr_cases : r = 1 ∨ r = p₁ ∨ r = p₂ ∨ r = p₃ ∨ (r.Prime ∧ p₃ < r ∧ r < q) := by
    rcases hstruct with ⟨h4, _⟩ | ⟨hrp, h3r, hrq, _⟩
    · rcases h4 with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hrp, h3r, hrq⟩)))
  have hr0 : 0 < r := by
    rcases hr_cases with rfl | rfl | rfl | rfl | ⟨hrp, _, _⟩ <;>
      [norm_num; exact hp₁.pos; exact hp₂.pos; exact hp₃.pos; exact hrp.pos]
  have hdef_b : (1155 * (p₁ * p₂ * p₃ * r)).Deficient :=
    hdef (1155 * (p₁ * p₂ * p₃ * r)) (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, by
      have hq2 := hq.two_le
      have hb0 : 0 < 1155 * (p₁ * p₂ * p₃ * r) := by
        have := hp₁.pos; have := hp₂.pos; have := hp₃.pos; positivity
      nlinarith only [hq2, hb0]⟩)
  set E : ℤ := (sigma 1 (1155 * (p₁ * p₂ * p₃ * r) * q) : ℤ) -
    2 * ((1155 * (p₁ * p₂ * p₃ * r) * q : ℕ) : ℤ)
  have hE_lt : E < 33000 :=
    excess_lt_33000_of_structure hp₁ hp₂ hp₃ h1151 h12 h23 h3q hp1_hi hp2_hi hp3_hi
      hr_cases hn_lt hdef_b hcert
  have hnotSub' : ¬ SubSum (1155 * (p₁ * p₂ * p₃ * r)).divisors E := hnotSub
  -- Subcase 1: E ≤ 2301
  by_cases hE_le2301 : E ≤ 2301
  · have h1155_sub : (1155 : ℕ).divisors ⊆ (1155 * (p₁ * p₂ * p₃ * r)).divisors := by
      intro d hd
      exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.mem_divisors.mp hd).1 _,
        by have := hp₁.pos; have := hp₂.pos; have := hp₃.pos; positivity⟩
    exact hnotSub' (subSum_mono h1155_sub (subSum_1155_div_mod12 hE30 hE_le2301 hEmod))
  · have hE_ge2310 : 2310 ≤ E := by omega
    -- Subcase 2: p₂ - p₁ ≥ 1145
    by_cases hgap : 1145 ≤ p₂ - p₁
    · have hcubic := cubic_abundant_of_structure hp₁ hp₂ hp₃ hq h1151 h12 h23 h3q hp3_hi hr_cases hcopq hab
      exact hnotSub' (subcase2_cover hp₁ hp₂ hp₃ hr0 h1151 h12 h23 hp2_hi hgap hcubic hE_ge2310 hE_lt hEmod)
    · have hgap_le : p₂ - p₁ ≤ 1144 := by omega
      -- Subcase 3: E ≥ 3 * p₁ + 3
      by_cases hE_hi3 : 3 * (p₁ : ℤ) + 3 ≤ E
      · exact hnotSub' (subcase3_cover hp₁ hp₂ hp₃ hr0 h1151 h12 h23 hp1_hi hgap_le hE_hi3 hE_lt hEmod)
      · -- Subcase 4: p₁ + 2302 ≤ E ≤ 3 * p₁ + 2
        by_cases hE_mid : (p₁ : ℤ) + 2302 ≤ E
        · exact subcase4_contra hp₁ hp₂ hp₃ hq h1151 h12 h23 h3q hp1_hi hp2_hi hp3_hi
            hgap_le hr_cases hcopq hab hdef_b rfl hE_mid (by omega) hEmod hnotSub'
        · -- Subcase 5: 2310 ≤ E ≤ p₁ + 2301
          exact subcase5_contra hp₁ hp₂ hp₃ hq h1151 h12 h23 h3q hp1_hi hp2_hi hp3_hi
            hgap_le hr_cases hcopq hab hdef_b rfl hE_ge2310 (by omega) hEmod hnotSub'

end Erdos470H1Proof

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.H1 := by
  intro b q hv3 h5 hv5 h7 h11 hb1 hq _hq3 hcopq hltq
  dsimp only
  intro hn_lt _hodd hab hdef h3n _hex hnotSub _hG _hE0 hE30 hEmod _hgood hcert
  exfalso
  rcases Erdos470H1Proof.exact_1155_dvd hv3 h5 hv5 h7 h11 hb1 hq hltq hdef h3n with
    ⟨m, rfl, hcop1155, hm0⟩
  by_cases hm1 : m = 1
  · subst hm1
    simp only [mul_one] at hcopq hltq hnotSub hE30 hEmod
    exact Erdos470H1Proof.case_m_eq_one hq hcopq hltq hnotSub hE30 hEmod
  · have hm_gt1 : 1 < m := by omega
    by_cases hp1 : m.minFac ≤ 1143
    · exact Erdos470H1Proof.case_p1_le_1143 hm_gt1 hcop1155 hp1 hq hcopq hltq hn_lt hab hdef hE30 hcert
    · exact Erdos470H1Proof.case_p1_ge_1144 hm_gt1 hcop1155 (by omega) hq hcopq hltq hn_lt hab hdef
        hnotSub hE30 hEmod hcert
