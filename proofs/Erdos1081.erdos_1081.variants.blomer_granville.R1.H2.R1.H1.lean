import OMAReductions.R_Erdos1081_erdos_1081_variants_blomer_granville_R1_H2_R1
import Mathlib

/-!
Elementary step proof of depth-2 hypothesis `Erdos1081.erdos_1081.variants.blomer_granville.R1.H2.R1.H1`:

1. Finite Euler products, dyadic zeta/alternating-`chi4` bounds, and Rankin trick proving
   `G(z) = ∑_{d ∈ D(z)} 1 / φ(d) ≥ (1 / 20) * √(log z)` for `log z ≥ 40`.
2. Square-product reduction: `IsSquare (v₁ * v₂)` extracts a common squarefree cube `g ^ 3`,
   reducing `u₁ ^ 2 * v₁ ^ 3 + u₂ ^ 2 * v₂ ^ 3` to `g ^ 3 * (A ^ 2 + B ^ 2)`.
3. Fermat `3 mod 4` decomposition and elementary Selberg upper sieve (`≤ N / G(z) + z ^ 2`),
   yielding Landau's `O(Y / √(log Y))` upper bound on sums of two squares and `O(x / √(log x))`
   on the square-discriminant small-core count, absorbed into `x / (log x) ^ alpha * (log log x)`.
-/

namespace Erdos1081H1

open Real
open Finset
open ArithmeticFunction hiding log
open _root_.Nat hiding log sqrt gcd lcm

def D (z : ℕ) : Finset ℕ :=
  (Icc 1 z).filter (fun d => Squarefree d ∧ ∀ p ∈ d.primeFactors, p % 4 = 3)

noncomputable def G (z : ℕ) : ℝ :=
  ∑ d ∈ D z, ((totient d : ℝ)⁻¹)

/- ### Section 1: Elementary real power and arithmetic helpers -/

private lemma pow_le_pow_left_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ n : ℕ, a ^ n ≤ b ^ n
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, pow_succ]
      have ha_pow : 0 ≤ a ^ n := pow_nonneg ha n
      exact mul_le_mul (pow_le_pow_left_nonneg ha hab n) hab ha
        (le_trans ha_pow (pow_le_pow_left_nonneg ha hab n))

private lemma pow_le_pow_right_ge_one {a : ℝ} (ha : 1 ≤ a) {m n : ℕ} (hmn : m ≤ n) :
    a ^ m ≤ a ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add]
  have ha0 : 0 ≤ a := le_trans zero_le_one ha
  have hk : 1 ≤ a ^ k := by
    have := pow_le_pow_left_nonneg zero_le_one ha k
    simpa using this
  calc a ^ m = a ^ m * 1 := (mul_one _).symm
    _ ≤ a ^ m * a ^ k := mul_le_mul_of_nonneg_left hk (pow_nonneg ha0 m)

private lemma nat_le_two_pow_real : ∀ n : ℕ, (n : ℝ) ≤ (2 : ℝ) ^ n
  | 0 => by norm_num
  | n + 1 => by
      rw [cast_add, cast_one, pow_succ]
      have ih := nat_le_two_pow_real n
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := by
        have := pow_le_pow_left_nonneg (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2) n
        simpa using this
      linarith

private lemma nat_lt_two_pow : ∀ n : ℕ, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have ih := nat_lt_two_pow n
      have h1 : 1 ≤ 2 ^ n := one_le_pow n 2 (by decide)
      rw [pow_succ]
      omega

private lemma one_add_mul_le_pow_real {d : ℝ} (hd : 0 ≤ d) :
    ∀ n : ℕ, 1 + (n : ℝ) * d ≤ (1 + d) ^ n
  | 0 => by simp
  | n + 1 => by
      rw [cast_add, cast_one, pow_succ]
      have ih := one_add_mul_le_pow_real hd n
      have hsq : 0 ≤ (n : ℝ) * d * d := mul_nonneg (mul_nonneg (cast_nonneg n) hd) hd
      have hexp : (1 + (n : ℝ) * d) * (1 + d) = 1 + ((n : ℝ) + 1) * d + (n : ℝ) * d * d := by ring
      have hstep : 1 + ((n : ℝ) + 1) * d ≤ (1 + (n : ℝ) * d) * (1 + d) := by linarith
      exact le_trans hstep (mul_le_mul_of_nonneg_right ih (by linarith))

private lemma rpow_neg_le_rpow_neg {x y u : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hu : 0 ≤ u) :
    y ^ (-u) ≤ x ^ (-u) := by
  have hy : 0 ≤ y := le_trans hx.le hxy
  rw [rpow_neg hy, rpow_neg hx.le]
  exact inv_anti₀ (rpow_pos_of_pos hx u) (rpow_le_rpow hx.le hxy hu)

private lemma rpow_neg_nat_le_half {p : ℕ} (hp : 2 ≤ p) {u : ℝ} (hu : 1 ≤ u) :
    (p : ℝ) ^ (-u) ≤ 1 / 2 := by
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h1 : (p : ℝ) ^ (-u) ≤ (2 : ℝ) ^ (-u) :=
    rpow_neg_le_rpow_neg (by norm_num) hp_ge2 (by linarith)
  have h2 : (2 : ℝ) ^ (-u) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
    rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [rpow_neg_one] at h2
  linarith

private lemma rpow_neg_two_mul_le_inv_sq {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : 1 ≤ u) :
    (n : ℝ) ^ (-(2 * u)) ≤ 1 / (n : ℝ) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := le_trans zero_le_one hn1
  have h1 : (n : ℝ) ^ (-(2 * u)) ≤ (n : ℝ) ^ (-(2 : ℝ)) :=
    rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have h2 : (n : ℝ) ^ (-(2 : ℝ)) = 1 / (n : ℝ) ^ 2 := by
    rw [rpow_neg hn0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, one_div]
  linarith

/- ### Section 2: Real Dirichlet character chi4 -/

private def chi4 (n : ℕ) : ℝ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

private lemma chi4_one : chi4 1 = 1 := by
  norm_num [chi4]

private lemma chi4_two : chi4 2 = 0 := by
  norm_num [chi4]

private lemma abs_chi4_le_one (n : ℕ) : |chi4 n| ≤ 1 := by
  unfold chi4
  split_ifs <;> norm_num

private lemma chi4_of_mod4_eq_one {n : ℕ} (h : n % 4 = 1) : chi4 n = 1 := by
  simp [chi4, h]

private lemma chi4_of_mod4_eq_three {n : ℕ} (h : n % 4 = 3) : chi4 n = -1 := by
  simp [chi4, h]

private lemma chi4_of_mod4_eq_zero {n : ℕ} (h : n % 4 = 0) : chi4 n = 0 := by
  simp [chi4, h]

private lemma chi4_of_mod4_eq_two {n : ℕ} (h : n % 4 = 2) : chi4 n = 0 := by
  simp [chi4, h]

private lemma chi4_mul (a b : ℕ) : chi4 (a * b) = chi4 a * chi4 b := by
  have hmod : (a * b) % 4 = (a % 4 * (b % 4)) % 4 := mul_mod a b 4
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  unfold chi4
  rw [hmod]
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
    rw [ha, hb] <;> norm_num

/- ### Section 3: Unified finite Euler product expansion via smoothSet -/

private def smoothSet (S : Finset ℕ) (K : ℕ) : Finset ℕ :=
  (Icc 1 ((∏ p ∈ S, p) ^ K)).filter
    (fun n => (∀ p ∈ n.primeFactors, p ∈ S) ∧ (∀ p ∈ S, n.factorization p ≤ K))

private def P (M : ℕ) : Finset ℕ :=
  (Icc 1 M).filter Nat.Prime

private def P3 (M : ℕ) : Finset ℕ :=
  (Icc 1 M).filter (fun p => p.Prime ∧ p % 4 = 3)

private lemma prime_of_mem_P {M p : ℕ} (hp : p ∈ P M) : p.Prime :=
  (mem_filter.mp hp).2

private lemma prime_of_mem_P3 {M p : ℕ} (hp : p ∈ P3 M) : p.Prime :=
  (mem_filter.mp hp).2.1

private lemma le_prod_pow_of_smooth {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {K n : ℕ}
    (hn : 0 < n) (hpf : ∀ p ∈ n.primeFactors, p ∈ S)
    (hfac : ∀ p ∈ S, n.factorization p ≤ K) :
    n ≤ (∏ p ∈ S, p) ^ K := by
  have h1 : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
    prod_primeFactors_pow_factorization hn.ne'
  rw [h1, ← prod_pow S K (fun p => p)]
  have h2 : ∏ p ∈ n.primeFactors, p ^ n.factorization p ≤ ∏ p ∈ n.primeFactors, p ^ K := by
    apply prod_le_prod'
    intro p hp
    exact Nat.pow_le_pow_right (prime_of_mem_primeFactors hp).pos (hfac p (hpf p hp))
  have h3 : ∏ p ∈ n.primeFactors, p ^ K ≤ ∏ p ∈ S, p ^ K := by
    apply prod_le_prod_of_subset_of_one_le'
    · intro p hp
      exact hpf p hp
    · intro p hp _
      exact one_le_pow K p (hS p hp).pos
  exact le_trans h2 h3

private lemma mem_smoothSet_iff {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {K n : ℕ} :
    n ∈ smoothSet S K ↔
      0 < n ∧ (∀ p ∈ n.primeFactors, p ∈ S) ∧ (∀ p ∈ S, n.factorization p ≤ K) := by
  constructor
  · intro hn
    rcases mem_filter.mp hn with ⟨hIcc, hpf, hfac⟩
    have h1 : 1 ≤ n := (mem_Icc.mp hIcc).1
    exact ⟨by omega, hpf, hfac⟩
  · rintro ⟨hn0, hpf, hfac⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, ?_⟩, hpf, hfac⟩
    exact le_prod_pow_of_smooth hS hn0 hpf hfac

private lemma smoothSet_empty (K : ℕ) : smoothSet ∅ K = {1} := by
  ext n
  rw [mem_smoothSet_iff (S := ∅) (by simp), mem_singleton]
  constructor
  · rintro ⟨hn0, hpf, _⟩
    have hempty : n.primeFactors = ∅ := by
      ext p
      simp only [notMem_empty, iff_false]
      intro hp
      exact notMem_empty p (hpf p hp)
    rcases primeFactors_eq_empty.mp hempty with rfl | rfl
    · omega
    · rfl
  · rintro rfl
    refine ⟨by decide, ?_, by simp⟩
    intro p hp
    rw [primeFactors_one] at hp
    exact (notMem_empty p hp).elim

private lemma mul_hom_pow {f : ℕ → ℝ} (hf1 : f 1 = 1)
    (hfmul : ∀ a b, 0 < a → 0 < b → f (a * b) = f a * f b)
    {q : ℕ} (hq : 0 < q) : ∀ k : ℕ, f (q ^ k) = f q ^ k
  | 0 => by simp [hf1]
  | k + 1 => by
      rw [pow_succ, pow_succ, hfmul (q ^ k) q (Nat.pow_pos hq) hq, mul_hom_pow hf1 hfmul hq k]

private lemma prod_geom_eq_sum_smoothSet {f : ℕ → ℝ} (hf1 : f 1 = 1)
    (hfmul : ∀ a b, 0 < a → 0 < b → f (a * b) = f a * f b)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (K : ℕ) :
    ∏ p ∈ S, (∑ k ∈ range (K + 1), f p ^ k) = ∑ n ∈ smoothSet S K, f n := by
  induction S using Finset.induction_on with
  | empty =>
      rw [prod_empty, smoothSet_empty, sum_singleton, hf1]
  | @insert q S hqS ih =>
      have hq : q.Prime := hS q (mem_insert_self q S)
      have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
      rw [prod_insert hqS, ih hS', sum_mul_sum,
        ← sum_product' (range (K + 1)) (smoothSet S K) (fun k m => f q ^ k * f m)]
      have hm_fac_q : ∀ m ∈ smoothSet S K, m.factorization q = 0 := by
        intro m hm
        rcases (mem_smoothSet_iff hS').mp hm with ⟨_, hmpf, _⟩
        by_contra hne
        have hmem : q ∈ m.primeFactors := by
          rw [← Nat.support_factorization]
          exact Finsupp.mem_support_iff.mpr hne
        exact hqS (hmpf q hmem)
      refine sum_bij (fun km _ => q ^ km.1 * km.2) ?_ ?_ ?_ ?_
      · intro km hkm
        rcases mem_product.mp hkm with ⟨hk, hm⟩
        have hkK : km.1 ≤ K := by
          have := mem_range.mp hk
          omega
        rcases (mem_smoothSet_iff hS').mp hm with ⟨hm0, hmpf, hmfac⟩
        rw [mem_smoothSet_iff hS]
        refine ⟨Nat.mul_pos (Nat.pow_pos hq.pos) hm0, ?_, ?_⟩
        · intro p hp
          rw [primeFactors_mul (Nat.pow_pos hq.pos).ne' hm0.ne', mem_union] at hp
          rcases hp with hp1 | hp2
          · by_cases hk0 : km.1 = 0
            · rw [hk0, pow_zero, primeFactors_one] at hp1
              exact (notMem_empty p hp1).elim
            · rw [primeFactors_prime_pow hk0 hq, mem_singleton] at hp1
              rw [hp1]
              exact mem_insert_self q S
          · exact mem_insert_of_mem (hmpf p hp2)
        · intro p hp
          rw [Nat.factorization_mul (Nat.pow_pos hq.pos).ne' hm0.ne', Finsupp.add_apply,
            hq.factorization_pow]
          by_cases hpq : p = q
          · rw [hpq, Finsupp.single_eq_same, hm_fac_q km.2 hm, add_zero]
            exact hkK
          · rw [Finsupp.single_eq_of_ne hpq, zero_add]
            have hpS : p ∈ S := by
              rcases mem_insert.mp hp with rfl | hpS
              · exact (hpq rfl).elim
              · exact hpS
            exact hmfac p hpS
      · intro km₁ hkm₁ km₂ hkm₂ heq
        rcases mem_product.mp hkm₁ with ⟨_, hm₁⟩
        rcases mem_product.mp hkm₂ with ⟨_, hm₂⟩
        have hm₁0 : 0 < km₁.2 := ((mem_smoothSet_iff hS').mp hm₁).1
        have hm₂0 : 0 < km₂.2 := ((mem_smoothSet_iff hS').mp hm₂).1
        have hfac_eq : (q ^ km₁.1 * km₁.2).factorization q = (q ^ km₂.1 * km₂.2).factorization q :=
          congrArg (fun x => x.factorization q) heq
        rw [Nat.factorization_mul (Nat.pow_pos hq.pos).ne' hm₁0.ne',
            Nat.factorization_mul (Nat.pow_pos hq.pos).ne' hm₂0.ne',
            Finsupp.add_apply, Finsupp.add_apply,
            hq.factorization_pow, hq.factorization_pow,
            Finsupp.single_eq_same, Finsupp.single_eq_same,
            hm_fac_q km₁.2 hm₁, hm_fac_q km₂.2 hm₂, add_zero, add_zero] at hfac_eq
        have hm_eq : km₁.2 = km₂.2 := by
          rw [hfac_eq] at heq
          exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hq.pos) heq
        exact Prod.ext hfac_eq hm_eq
      · intro n hn
        rcases (mem_smoothSet_iff hS).mp hn with ⟨hn0, hnpf, hnfac⟩
        set k := n.factorization q
        set m := n / q ^ k
        have hdvd : q ^ k ∣ n := ordProj_dvd n q
        have hkm_eq : q ^ k * m = n := Nat.mul_div_cancel' hdvd
        have hm0 : 0 < m :=
          Nat.pos_of_ne_zero fun hm_zero => hn0.ne' (by rw [hm_zero, mul_zero] at hkm_eq; exact hkm_eq.symm)
        have hk_le : k ≤ K := hnfac q (mem_insert_self q S)
        have hm_fac : m.factorization = n.factorization - (q ^ k).factorization :=
          factorization_div hdvd
        have hm_fac_q0 : m.factorization q = 0 := by
          rw [hm_fac, Finsupp.tsub_apply, hq.factorization_pow, Finsupp.single_eq_same]
          exact Nat.sub_self k
        have hm_mem : m ∈ smoothSet S K := by
          rw [mem_smoothSet_iff hS']
          refine ⟨hm0, ?_, ?_⟩
          · intro p hp
            have hpm : p ∣ m := dvd_of_mem_primeFactors hp
            have hpn : p ∣ n := dvd_trans hpm (by rw [← hkm_eq]; exact dvd_mul_left m (q ^ k))
            have hp_in : p ∈ n.primeFactors :=
              mem_primeFactors.mpr ⟨prime_of_mem_primeFactors hp, hpn, hn0.ne'⟩
            rcases mem_insert.mp (hnpf p hp_in) with rfl | hpS
            · have hq_ne : m.factorization p ≠ 0 := by
                rw [← Nat.support_factorization] at hp
                exact Finsupp.mem_support_iff.mp hp
              exact (hq_ne hm_fac_q0).elim
            · exact hpS
          · intro p hpS
            have hpq : p ≠ q := fun heq => hqS (heq ▸ hpS)
            rw [hm_fac, Finsupp.tsub_apply, hq.factorization_pow,
              Finsupp.single_eq_of_ne hpq, Nat.sub_zero]
            exact hnfac p (mem_insert_of_mem hpS)
        refine ⟨(k, m), mem_product.mpr ⟨mem_range.mpr (by omega), hm_mem⟩, hkm_eq⟩
      · intro km hkm
        rcases mem_product.mp hkm with ⟨_, hm⟩
        have hm0 : 0 < km.2 := ((mem_smoothSet_iff hS').mp hm).1
        rw [← mul_hom_pow hf1 hfmul hq.pos km.1, ← hfmul (q ^ km.1) km.2 (Nat.pow_pos hq.pos) hm0]

private lemma Icc_subset_smoothSet {M K : ℕ} (hMK : M ≤ K) :
    Icc 1 M ⊆ smoothSet (P M) K := by
  intro n hn
  rcases mem_Icc.mp hn with ⟨hn1, hnM⟩
  have hn0 : 0 < n := by omega
  rw [mem_smoothSet_iff (fun p hp => prime_of_mem_P hp)]
  refine ⟨hn0, ?_, ?_⟩
  · intro p hp
    have hpPrime : p.Prime := prime_of_mem_primeFactors hp
    have hpn : p ≤ n := le_of_mem_primeFactors hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := hpPrime.pos; omega, le_trans hpn hnM⟩, hpPrime⟩
  · intro p _
    have hlt : n.factorization p < n := factorization_lt p hn0.ne'
    omega

private lemma smoothSet_one_filter_subset_D (M z : ℕ) :
    (smoothSet (P3 M) 1).filter (· ≤ z) ⊆ D z := by
  intro d hd
  rcases mem_filter.mp hd with ⟨hds, hdz⟩
  rcases (mem_smoothSet_iff (fun p hp => prime_of_mem_P3 hp)).mp hds with ⟨hd0, hdpf, hdfac⟩
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hdz⟩, ?_, ?_⟩
  · rw [squarefree_iff_factorization_le_one hd0.ne']
    intro p
    by_cases hp : p ∈ P3 M
    · exact hdfac p hp
    · have hp_not : p ∉ d.primeFactors := fun h => hp (hdpf p h)
      rw [← Nat.support_factorization] at hp_not
      rw [Finsupp.notMem_support_iff.mp hp_not]
      omega
  · intro p hp
    exact (mem_filter.mp (hdpf p hp)).2.2

/- ### Section 4: Finite geometric sum and product Lipschitz bound -/

private lemma geom_sum_eq_real_range (r : ℝ) :
    ∀ n : ℕ, (1 - r) * (∑ k ∈ range n, r ^ k) = 1 - r ^ n
  | 0 => by simp
  | n + 1 => by
      rw [sum_range_succ, mul_add, geom_sum_eq_real_range r n]
      ring

private lemma geom_sum_approx {r : ℝ} (hr : |r| ≤ 1 / 2) (K : ℕ) :
    |(1 - r)⁻¹| ≤ 2 ∧
    |∑ k ∈ range (K + 1), r ^ k| ≤ 2 ∧
    |(1 - r)⁻¹ - ∑ k ∈ range (K + 1), r ^ k| ≤ (1 / 2 : ℝ) ^ K := by
  rcases abs_le.mp hr with ⟨hr_lo, hr_hi⟩
  have h1mr_ge : (1 / 2 : ℝ) ≤ 1 - r := by linarith
  have h1mr_pos : (0 : ℝ) < 1 - r := by linarith
  have hinv_le : |(1 - r)⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr h1mr_pos)]
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h1mr_ge
    norm_num at h
    exact h
  have hsum_le : |∑ k ∈ range (K + 1), r ^ k| ≤ 2 := by
    have htri : |∑ k ∈ range (K + 1), r ^ k| ≤
        ∑ k ∈ range (K + 1), |r ^ k| := abs_sum_le_sum_abs _ _
    have hpow : ∑ k ∈ range (K + 1), |r ^ k| ≤
        ∑ k ∈ range (K + 1), (1 / 2 : ℝ) ^ k := by
      apply sum_le_sum
      intro k _
      rw [abs_pow]
      exact pow_le_pow_left_nonneg (abs_nonneg r) hr k
    have hhalf := geom_sum_eq_real_range (1 / 2 : ℝ) (K + 1)
    have hpow_nonneg : 0 ≤ (1 / 2 : ℝ) ^ (K + 1) := pow_nonneg (by norm_num) (K + 1)
    linarith
  have hdiff_le : |(1 - r)⁻¹ - ∑ k ∈ range (K + 1), r ^ k| ≤ (1 / 2 : ℝ) ^ K := by
    have hmul : (1 - r) * ((1 - r)⁻¹ - ∑ k ∈ range (K + 1), r ^ k) = r ^ (K + 1) := by
      rw [mul_sub, mul_inv_cancel₀ h1mr_pos.ne', geom_sum_eq_real_range r (K + 1)]
      ring
    have heq : (1 - r)⁻¹ - ∑ k ∈ range (K + 1), r ^ k = r ^ (K + 1) / (1 - r) := by
      rw [eq_div_iff h1mr_pos.ne', mul_comm]
      exact hmul
    rw [heq, abs_div, abs_pow, abs_of_pos h1mr_pos]
    have hnum : |r| ^ (K + 1) ≤ (1 / 2 : ℝ) ^ (K + 1) :=
      pow_le_pow_left_nonneg (abs_nonneg r) hr (K + 1)
    have hden : (1 - r)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1mr_ge
    calc |r| ^ (K + 1) / (1 - r)
        = |r| ^ (K + 1) * (1 - r)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (1 / 2 : ℝ) ^ (K + 1) * (1 / 2 : ℝ)⁻¹ :=
          mul_le_mul hnum hden (inv_nonneg.mpr h1mr_pos.le) (pow_nonneg (by norm_num) _)
      _ = (1 / 2 : ℝ) ^ K := by
          rw [pow_succ, mul_assoc]
          norm_num
  exact ⟨hinv_le, hsum_le, hdiff_le⟩

private lemma abs_prod_sub_prod_le (S : Finset ℕ) (a b : ℕ → ℝ) {B ε : ℝ}
    (hB : 1 ≤ B) (hε : 0 ≤ ε)
    (h : ∀ i ∈ S, |a i| ≤ B ∧ |b i| ≤ B ∧ |a i - b i| ≤ ε) :
    |∏ i ∈ S, a i - ∏ i ∈ S, b i| ≤ (S.card : ℝ) * B ^ S.card * ε := by
  induction S using Finset.induction_on with
  | empty =>
      simp
  | @insert x S hxS ih =>
      have hB0 : 0 ≤ B := le_trans zero_le_one hB
      have hx := h x (mem_insert_self x S)
      have hS : ∀ i ∈ S, |a i| ≤ B ∧ |b i| ≤ B ∧ |a i - b i| ≤ ε :=
        fun i hi => h i (mem_insert_of_mem hi)
      have hih := ih hS
      rw [prod_insert hxS, prod_insert hxS, card_insert_of_notMem hxS]
      have hP : |∏ i ∈ S, a i| ≤ B ^ S.card := by
        rw [abs_prod]
        calc ∏ i ∈ S, |a i|
            ≤ ∏ _i ∈ S, B := prod_le_prod (fun i _ => abs_nonneg _) (fun i hi => (hS i hi).1)
          _ = B ^ S.card := prod_const B
      have hsplit : a x * (∏ i ∈ S, a i) - b x * (∏ i ∈ S, b i) =
          (a x - b x) * (∏ i ∈ S, a i) + b x * (∏ i ∈ S, a i - ∏ i ∈ S, b i) := by ring
      rw [hsplit]
      have htri := abs_add_le ((a x - b x) * (∏ i ∈ S, a i))
        (b x * (∏ i ∈ S, a i - ∏ i ∈ S, b i))
      rw [abs_mul, abs_mul] at htri
      have hterm1 : |a x - b x| * |∏ i ∈ S, a i| ≤ ε * B ^ (S.card + 1) := by
        have h1 : |a x - b x| * |∏ i ∈ S, a i| ≤ ε * B ^ S.card :=
          mul_le_mul hx.2.2 hP (abs_nonneg _) hε
        have hBpow : B ^ S.card ≤ B ^ (S.card + 1) :=
          pow_le_pow_right_ge_one hB (le_succ S.card)
        exact le_trans h1 (mul_le_mul_of_nonneg_left hBpow hε)
      have hterm2 : |b x| * |∏ i ∈ S, a i - ∏ i ∈ S, b i| ≤
          (S.card : ℝ) * B ^ (S.card + 1) * ε := by
        have h2 : |b x| * |∏ i ∈ S, a i - ∏ i ∈ S, b i| ≤
            B * ((S.card : ℝ) * B ^ S.card * ε) :=
          mul_le_mul hx.2.1 hih (abs_nonneg _) hB0
        have hrew : B * ((S.card : ℝ) * B ^ S.card * ε) =
            (S.card : ℝ) * B ^ (S.card + 1) * ε := by
          rw [pow_succ]
          ring
        linarith
      rw [cast_add, cast_one]
      have hrhs : ε * B ^ (S.card + 1) + (S.card : ℝ) * B ^ (S.card + 1) * ε =
          ((S.card : ℝ) + 1) * B ^ (S.card + 1) * ε := by ring
      linarith

private lemma prod_error_le_one_twelfth {S : Finset ℕ} {M : ℕ} (hSM : S ⊆ Icc 1 M) :
    (S.card : ℝ) * (2 : ℝ) ^ S.card * (1 / 2 : ℝ) ^ (2 * M + 10) ≤ 1 / 12 := by
  have hcard : S.card ≤ M := by
    have h1 := card_le_card hSM
    rw [card_Icc] at h1
    omega
  have hcard_r : (S.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcard
  have hpow : (2 : ℝ) ^ S.card ≤ (2 : ℝ) ^ M :=
    pow_le_pow_right_ge_one (by norm_num) hcard
  have hM2 : (M : ℝ) ≤ (2 : ℝ) ^ M := nat_le_two_pow_real M
  have h1 : (S.card : ℝ) * (2 : ℝ) ^ S.card ≤ (2 : ℝ) ^ M * (2 : ℝ) ^ M := by
    have hstep1 : (S.card : ℝ) * (2 : ℝ) ^ S.card ≤ (M : ℝ) * (2 : ℝ) ^ M :=
      mul_le_mul hcard_r hpow (pow_nonneg (by norm_num) _) (cast_nonneg M)
    have hstep2 : (M : ℝ) * (2 : ℝ) ^ M ≤ (2 : ℝ) ^ M * (2 : ℝ) ^ M :=
      mul_le_mul_of_nonneg_right hM2 (pow_nonneg (by norm_num) _)
    exact le_trans hstep1 hstep2
  have h2 : (2 : ℝ) ^ M * (2 : ℝ) ^ M * (1 / 2 : ℝ) ^ (2 * M + 10) = 1 / 1024 := by
    rw [← pow_add, show M + M = 2 * M by omega, pow_add (1 / 2 : ℝ) (2 * M) 10, one_div, inv_pow,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero (2 * M) (by norm_num : (2 : ℝ) ≠ 0)), one_mul]
    norm_num
  have h3 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (2 * M + 10))
  linarith

private lemma abs_prod_inv_sub_sum_smoothSet_le {f : ℕ → ℝ} (hf1 : f 1 = 1)
    (hfmul : ∀ a b, 0 < a → 0 < b → f (a * b) = f a * f b)
    {S : Finset ℕ} {M : ℕ} (hS : ∀ p ∈ S, p.Prime) (hSM : S ⊆ Icc 1 M)
    (hf_half : ∀ p ∈ S, |f p| ≤ 1 / 2) :
    |∏ p ∈ S, (1 - f p)⁻¹ - ∑ n ∈ smoothSet S (2 * M + 10), f n| ≤ 1 / 12 := by
  set K := 2 * M + 10
  rw [← prod_geom_eq_sum_smoothSet hf1 hfmul S hS K]
  have hlip := abs_prod_sub_prod_le S (fun p => (1 - f p)⁻¹)
    (fun p => ∑ k ∈ range (K + 1), f p ^ k)
    (B := 2) (ε := (1 / 2 : ℝ) ^ K) (by norm_num) (pow_nonneg (by norm_num) K)
    (fun p hp => geom_sum_approx (hf_half p hp) K)
  exact le_trans hlip (prod_error_le_one_twelfth hSM)

/- ### Section 5: Finite dyadic bounds for n^(-u) and inverse-square telescoping -/

private lemma two_rpow_neg_bounds {u : ℝ} (hu1 : 1 < u) (hu2 : u ≤ 5 / 4) :
    1 - (u - 1) ≤ (2 : ℝ) ^ (-(u - 1)) ∧
    (2 : ℝ) ^ (-(u - 1)) ≤ (1 + (u - 1) / 2)⁻¹ ∧
    (2 : ℝ) ^ (-(u - 1)) ≤ 1 - (u - 1) / 3 ∧
    (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (-u) := by
  set s := u - 1
  have hs0 : 0 < s := by linarith
  have hs4 : s ≤ 1 / 4 := by linarith
  have hlog_gt : (1 / 2 : ℝ) < log 2 := lt_trans (by norm_num) log_two_gt_d9
  have hlog_lt : log 2 < 1 := lt_trans log_two_lt_d9 (by norm_num)
  have hdef : (2 : ℝ) ^ (-s) = exp (-(s * log 2)) := by
    rw [rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hlb : 1 - s ≤ (2 : ℝ) ^ (-s) := by
    rw [hdef]
    have h1 := add_one_le_exp (-(s * log 2))
    have h2 : s * log 2 ≤ s * 1 := mul_le_mul_of_nonneg_left hlog_lt.le hs0.le
    linarith
  have hub_inv : (2 : ℝ) ^ (-s) ≤ (1 + s / 2)⁻¹ := by
    rw [hdef, exp_neg]
    have h1 := add_one_le_exp (s * log 2)
    have h2 : s * (1 / 2) ≤ s * log 2 := mul_le_mul_of_nonneg_left hlog_gt.le hs0.le
    have h3 : 1 + s / 2 ≤ exp (s * log 2) := by linarith
    exact inv_anti₀ (by linarith) h3
  have hub_lin : (2 : ℝ) ^ (-s) ≤ 1 - s / 3 := by
    have hpos : (0 : ℝ) < 1 + s / 2 := by linarith
    have hprod : 1 ≤ (1 - s / 3) * (1 + s / 2) := by
      have hexp : (1 - s / 3) * (1 + s / 2) = 1 + s / 6 - (s * s) / 6 := by ring
      have hss : s * s ≤ (1 / 4 : ℝ) * s := mul_le_mul_of_nonneg_right hs4 hs0.le
      linarith
    have hinv_le : (1 + s / 2)⁻¹ ≤ 1 - s / 3 := by
      rw [inv_eq_one_div, div_le_iff₀ hpos]
      exact hprod
    exact le_trans hub_inv hinv_le
  have h2u : (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (-u) := by
    have hsplit : (2 : ℝ) ^ (-u) = (2 : ℝ) ^ (-1 : ℝ) * (2 : ℝ) ^ (-s) := by
      rw [← rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      dsimp only [s]
      ring
    rw [hsplit, rpow_neg_one]
    linarith
  exact ⟨hlb, hub_inv, hub_lin, h2u⟩

private lemma sum_Ico_dyadic_split (f : ℕ → ℝ) (a : ℕ) :
    ∀ m : ℕ, ∑ j ∈ range m, (∑ n ∈ Ico (2 ^ (a + j)) (2 ^ (a + j + 1)), f n) =
      ∑ n ∈ Ico (2 ^ a) (2 ^ (a + m)), f n
  | 0 => by simp
  | m + 1 => by
      rw [sum_range_succ, sum_Ico_dyadic_split f a m]
      have h1 : 2 ^ a ≤ 2 ^ (a + m) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ (a + m) ≤ 2 ^ (a + m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hcon := sum_Ico_consecutive f h1 h2
      simpa [Nat.add_assoc] using hcon

private lemma dyadic_block_upper {u : ℝ} (hu : 0 ≤ u) (j : ℕ) :
    ∑ n ∈ Ico ((2 : ℕ) ^ j) (2 ^ (j + 1)), (n : ℝ) ^ (-u) ≤
      ((2 : ℝ) ^ (-(u - 1))) ^ j := by
  have hterm : ∀ n ∈ Ico ((2 : ℕ) ^ j) (2 ^ (j + 1)),
      (n : ℝ) ^ (-u) ≤ ((2 ^ j : ℕ) : ℝ) ^ (-u) := by
    intro n hn
    have hle : 2 ^ j ≤ n := (mem_Ico.mp hn).1
    have hpos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := cast_pos.mpr (Nat.pow_pos (by decide : 0 < 2))
    exact rpow_neg_le_rpow_neg hpos (by exact_mod_cast hle) hu
  have hsum := sum_le_sum hterm
  rw [sum_const, card_Ico, nsmul_eq_mul] at hsum
  have hcard : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by
    rw [pow_succ, mul_two, Nat.add_sub_cancel]
  rw [hcard, cast_pow, cast_ofNat] at hsum
  have hid : (2 : ℝ) ^ j * ((2 : ℝ) ^ j) ^ (-u) = ((2 : ℝ) ^ (-(u - 1))) ^ j := by
    rw [← rpow_natCast (2 : ℝ) j, ← rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← rpow_add (by norm_num : (0 : ℝ) < 2),
      ← rpow_natCast ((2 : ℝ) ^ (-(u - 1))) j,
      ← rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  linarith

private lemma dyadic_block_lower {u : ℝ} (hu : 0 ≤ u) (j : ℕ) :
    (2 : ℝ) ^ (-u) * ((2 : ℝ) ^ (-(u - 1))) ^ j ≤
      ∑ n ∈ Ico ((2 : ℕ) ^ j) (2 ^ (j + 1)), (n : ℝ) ^ (-u) := by
  have hterm : ∀ n ∈ Ico ((2 : ℕ) ^ j) (2 ^ (j + 1)),
      ((2 ^ (j + 1) : ℕ) : ℝ) ^ (-u) ≤ (n : ℝ) ^ (-u) := by
    intro n hn
    rcases mem_Ico.mp hn with ⟨hle, hlt⟩
    have hn0 : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hle
    exact rpow_neg_le_rpow_neg (cast_pos.mpr hn0) (by exact_mod_cast hlt.le) hu
  have hsum := sum_le_sum hterm
  rw [sum_const, card_Ico, nsmul_eq_mul] at hsum
  have hcard : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by
    rw [pow_succ, mul_two, Nat.add_sub_cancel]
  rw [hcard, cast_pow, cast_pow, cast_ofNat] at hsum
  have hid : (2 : ℝ) ^ j * ((2 : ℝ) ^ (j + 1)) ^ (-u) =
      (2 : ℝ) ^ (-u) * ((2 : ℝ) ^ (-(u - 1))) ^ j := by
    rw [← rpow_natCast (2 : ℝ) j,
      ← rpow_natCast (2 : ℝ) (j + 1),
      ← rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← rpow_add (by norm_num : (0 : ℝ) < 2),
      ← rpow_natCast ((2 : ℝ) ^ (-(u - 1))) j,
      ← rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    push_cast
    ring
  linarith

private lemma dyadic_upper_bound {u : ℝ} (hu1 : 1 < u) (hu2 : u ≤ 5 / 4) (B : ℕ) :
    ∑ n ∈ Icc 1 B, (n : ℝ) ^ (-u) ≤ 3 / (u - 1) := by
  set s := u - 1
  have hs0 : 0 < s := by linarith
  have hb := two_rpow_neg_bounds hu1 hu2
  set r := (2 : ℝ) ^ (-s)
  have hr_pos : 0 < r := rpow_pos_of_pos (by norm_num) (-s)
  have h1mr : s / 3 ≤ 1 - r := by linarith [hb.2.2.1]
  have h1mr_pos : 0 < 1 - r := by linarith
  have hsub : Icc 1 B ⊆ Ico 1 (2 ^ B) := by
    intro n hn
    rcases mem_Icc.mp hn with ⟨h1, hB⟩
    exact mem_Ico.mpr ⟨h1, lt_of_le_of_lt hB (nat_lt_two_pow B)⟩
  have hle1 : ∑ n ∈ Icc 1 B, (n : ℝ) ^ (-u) ≤
      ∑ n ∈ Ico (1 : ℕ) (2 ^ B), (n : ℝ) ^ (-u) :=
    sum_le_sum_of_subset_of_nonneg hsub
      (fun n _ _ => rpow_nonneg (cast_nonneg n) (-u))
  have hsplit := sum_Ico_dyadic_split (fun n => (n : ℝ) ^ (-u)) 0 B
  simp only [pow_zero, zero_add] at hsplit
  have hle2 : ∑ n ∈ Ico (1 : ℕ) (2 ^ B), (n : ℝ) ^ (-u) ≤ ∑ j ∈ range B, r ^ j := by
    rw [← hsplit]
    exact sum_le_sum (fun j _ => dyadic_block_upper (by linarith) j)
  have hgeom := geom_sum_eq_real_range r B
  have hrB : 0 ≤ r ^ B := pow_nonneg hr_pos.le B
  have hle3 : ∑ j ∈ range B, r ^ j ≤ (1 - r)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ h1mr_pos, mul_comm]
    linarith
  have hle4 : (1 - r)⁻¹ ≤ 3 / s := by
    have h := inv_anti₀ (by linarith : (0 : ℝ) < s / 3) h1mr
    rw [inv_div] at h
    exact h
  exact le_trans hle1 (le_trans hle2 (le_trans hle3 hle4))

private lemma rpow_J_bound {u : ℝ} (hu1 : 1 < u) (hu2 : u ≤ 5 / 4)
    {J : ℕ} (hJ : 72 / (u - 1) ^ 2 ≤ (J : ℝ)) :
    ((2 : ℝ) ^ (-(u - 1))) ^ J ≤ (u - 1) / 36 := by
  set s := u - 1
  have hs0 : 0 < s := by linarith
  have hb := two_rpow_neg_bounds hu1 hu2
  set r := (2 : ℝ) ^ (-s)
  have hr_pos : 0 < r := rpow_pos_of_pos (by norm_num) (-s)
  have hpow : r ^ J ≤ ((1 + s / 2) ^ J)⁻¹ := by
    rw [← inv_pow]
    exact pow_le_pow_left_nonneg hr_pos.le hb.2.1 J
  have hbern := one_add_mul_le_pow_real (by linarith : (0 : ℝ) ≤ s / 2) J
  have hJs : 36 / s ≤ (J : ℝ) * (s / 2) := by
    have hmul := mul_le_mul_of_nonneg_right hJ (by linarith : (0 : ℝ) ≤ s / 2)
    have heq : 72 / s ^ 2 * (s / 2) = 36 / s := by field_simp [hs0.ne'] <;> ring
    linarith
  have hden : 36 / s ≤ (1 + s / 2) ^ J := by linarith
  have hinv := inv_anti₀ (by positivity : (0 : ℝ) < 36 / s) hden
  rw [inv_div] at hinv
  exact le_trans hpow hinv

private lemma dyadic_tail_bound {u : ℝ} (hu1 : 1 < u) (hu2 : u ≤ 5 / 4)
    {J : ℕ} (hJ : 72 / (u - 1) ^ 2 ≤ (J : ℝ)) (B : ℕ) :
    ∑ n ∈ Icc (2 ^ J + 1) B, (n : ℝ) ^ (-u) ≤ 1 / 12 := by
  set s := u - 1
  have hs0 : 0 < s := by linarith
  have hb := two_rpow_neg_bounds hu1 hu2
  set r := (2 : ℝ) ^ (-s)
  have hr_pos : 0 < r := rpow_pos_of_pos (by norm_num) (-s)
  have h1mr : s / 3 ≤ 1 - r := by linarith [hb.2.2.1]
  have h1mr_pos : 0 < 1 - r := by linarith
  have hsub : Icc (2 ^ J + 1) B ⊆ Ico (2 ^ J) (2 ^ (J + B)) := by
    intro n hn
    rcases mem_Icc.mp hn with ⟨h1, hB⟩
    have hB_lt : B < 2 ^ (J + B) :=
      lt_of_lt_of_le (nat_lt_two_pow B) (Nat.pow_le_pow_right (by decide) (by omega))
    exact mem_Ico.mpr ⟨by omega, lt_of_le_of_lt hB hB_lt⟩
  have hle1 : ∑ n ∈ Icc (2 ^ J + 1) B, (n : ℝ) ^ (-u) ≤
      ∑ n ∈ Ico ((2 : ℕ) ^ J) (2 ^ (J + B)), (n : ℝ) ^ (-u) :=
    sum_le_sum_of_subset_of_nonneg hsub
      (fun n _ _ => rpow_nonneg (cast_nonneg n) (-u))
  have hsplit := sum_Ico_dyadic_split (fun n => (n : ℝ) ^ (-u)) J B
  have hle2 : ∑ n ∈ Ico ((2 : ℕ) ^ J) (2 ^ (J + B)), (n : ℝ) ^ (-u) ≤
      r ^ J * ∑ j ∈ range B, r ^ j := by
    rw [← hsplit, mul_sum]
    apply sum_le_sum
    intro j _
    rw [← pow_add]
    exact dyadic_block_upper (by linarith) (J + j)
  have hgeom := geom_sum_eq_real_range r B
  have hrB : 0 ≤ r ^ B := pow_nonneg hr_pos.le B
  have hsum_le : ∑ j ∈ range B, r ^ j ≤ 3 / s := by
    have h3 : ∑ j ∈ range B, r ^ j ≤ (1 - r)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ h1mr_pos, mul_comm]
      linarith
    have h4 : (1 - r)⁻¹ ≤ 3 / s := by
      have h := inv_anti₀ (by linarith : (0 : ℝ) < s / 3) h1mr
      rw [inv_div] at h
      exact h
    exact le_trans h3 h4
  have hrJ : r ^ J ≤ s / 36 := rpow_J_bound hu1 hu2 hJ
  have hprod : r ^ J * ∑ j ∈ range B, r ^ j ≤ (s / 36) * (3 / s) :=
    mul_le_mul hrJ hsum_le (sum_nonneg (fun j _ => pow_nonneg hr_pos.le j)) (by linarith)
  have heq : (s / 36) * (3 / s) = 1 / 12 := by field_simp [hs0.ne'] <;> ring
  linarith

private lemma dyadic_lower_bound {u : ℝ} (hu1 : 1 < u) (hu2 : u ≤ 5 / 4)
    {J : ℕ} (hJ : 72 / (u - 1) ^ 2 ≤ (J : ℝ)) :
    1 / (4 * (u - 1)) + 1 / 12 ≤ ∑ n ∈ Icc (1 : ℕ) (2 ^ J), (n : ℝ) ^ (-u) := by
  set s := u - 1
  have hs0 : 0 < s := by linarith
  have hs4 : s ≤ 1 / 4 := by linarith
  have hb := two_rpow_neg_bounds hu1 hu2
  set r := (2 : ℝ) ^ (-s)
  have h1mr_le : 1 - r ≤ s := by linarith [hb.1]
  have h1mr_pos : 0 < 1 - r := by linarith [hb.2.2.1]
  have hrJ : r ^ J ≤ s / 36 := rpow_J_bound hu1 hu2 hJ
  have hsub : Ico 1 (2 ^ J) ⊆ Icc 1 (2 ^ J) := by
    intro n hn
    rcases mem_Ico.mp hn with ⟨h1, h2⟩
    exact mem_Icc.mpr ⟨h1, h2.le⟩
  have hge1 : ∑ n ∈ Ico (1 : ℕ) (2 ^ J), (n : ℝ) ^ (-u) ≤
      ∑ n ∈ Icc (1 : ℕ) (2 ^ J), (n : ℝ) ^ (-u) :=
    sum_le_sum_of_subset_of_nonneg hsub
      (fun n _ _ => rpow_nonneg (cast_nonneg n) (-u))
  have hsplit := sum_Ico_dyadic_split (fun n => (n : ℝ) ^ (-u)) 0 J
  simp only [pow_zero, zero_add] at hsplit
  have hge2 : (2 : ℝ) ^ (-u) * ∑ j ∈ range J, r ^ j ≤
      ∑ n ∈ Ico (1 : ℕ) (2 ^ J), (n : ℝ) ^ (-u) := by
    rw [← hsplit, mul_sum]
    exact sum_le_sum (fun j _ => dyadic_block_lower (by linarith) j)
  have hgeom := geom_sum_eq_real_range r J
  have hsum_eq : ∑ j ∈ range J, r ^ j = (1 - r ^ J) / (1 - r) := by
    rw [eq_div_iff h1mr_pos.ne', mul_comm]
    exact hgeom
  have hnum_ge : (11 / 12 : ℝ) ≤ 1 - r ^ J := by linarith
  have hden_ge : s⁻¹ ≤ (1 - r)⁻¹ := inv_anti₀ h1mr_pos h1mr_le
  have hsum_ge : (11 / 12 : ℝ) / s ≤ ∑ j ∈ range J, r ^ j := by
    rw [hsum_eq, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul hnum_ge hden_ge (inv_nonneg.mpr hs0.le) (by linarith)
  have hprod_ge : (1 / 3 : ℝ) * ((11 / 12 : ℝ) / s) ≤
      (2 : ℝ) ^ (-u) * ∑ j ∈ range J, r ^ j :=
    mul_le_mul hb.2.2.2 hsum_ge (by positivity) (rpow_nonneg (by norm_num) (-u))
  have hcmp : 1 / (4 * s) + 1 / 12 ≤ (1 / 3 : ℝ) * ((11 / 12 : ℝ) / s) := by
    have hdiff : (1 / 3 : ℝ) * ((11 / 12 : ℝ) / s) - (1 / (4 * s) + 1 / 12) =
        (2 - 3 * s) / (36 * s) := by
      field_simp [hs0.ne'] <;> ring
    have hpos_num : 0 ≤ 2 - 3 * s := by linarith
    have hpos_den : 0 ≤ 36 * s := by linarith
    have hnonneg : 0 ≤ (2 - 3 * s) / (36 * s) := div_nonneg hpos_num hpos_den
    linarith
  linarith

private lemma sum_inv_sq_le_two_sub : ∀ B : ℕ, 1 ≤ B →
    ∑ n ∈ Icc 1 B, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 - 1 / (B : ℝ)
  | 0, hB => by omega
  | 1, _ => by
      simp only [Icc_self, sum_singleton, cast_one]
      norm_num
  | B + 2, _ => by
      have ih := sum_inv_sq_le_two_sub (B + 1) (by omega)
      rw [sum_Icc_succ_top (by omega : 1 ≤ B + 2)]
      have hB1 : (0 : ℝ) < (B + 1 : ℕ) := cast_pos.mpr (by omega)
      have hB2 : (0 : ℝ) < (B + 2 : ℕ) := cast_pos.mpr (by omega)
      have hcast : ((B + 2 : ℕ) : ℝ) = ((B + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hstep : (1 : ℝ) / ((B + 2 : ℕ) : ℝ) ^ 2 ≤
          1 / ((B + 1 : ℕ) : ℝ) - 1 / ((B + 2 : ℕ) : ℝ) := by
        have hsub : 1 / ((B + 1 : ℕ) : ℝ) - 1 / ((B + 2 : ℕ) : ℝ) =
            1 / (((B + 1 : ℕ) : ℝ) * ((B + 2 : ℕ) : ℝ)) := by
          field_simp [hB1.ne', hB2.ne']
          linarith
        rw [hsub]
        apply one_div_le_one_div_of_le (mul_pos hB1 hB2)
        rw [sq]
        exact mul_le_mul_of_nonneg_right (by linarith) hB2.le
      linarith

private lemma sum_inv_sq_le_two_A (B : ℕ) :
    ∑ n ∈ Icc 1 B, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 := by
  by_cases hB : B = 0
  · subst hB
    simp
  · have h1 := sum_inv_sq_le_two_sub B (by omega)
    have hpos : (0 : ℝ) ≤ 1 / (B : ℝ) := div_nonneg zero_le_one (cast_nonneg B)
    linarith

/- ### Section 6: Finite alternating chi4 sum bounds -/

private lemma chi4_block_sum (j : ℕ) (u : ℝ) :
    ∑ n ∈ Icc (4 * j + 1) (4 * j + 4), chi4 n * (n : ℝ) ^ (-u) =
      ((4 * j + 1 : ℕ) : ℝ) ^ (-u) - ((4 * j + 3 : ℕ) : ℝ) ^ (-u) := by
  rw [show 4 * j + 4 = (4 * j + 3) + 1 by omega,
      sum_Icc_succ_top (by omega : 4 * j + 1 ≤ (4 * j + 3) + 1),
      show 4 * j + 3 = (4 * j + 2) + 1 by omega,
      sum_Icc_succ_top (by omega : 4 * j + 1 ≤ (4 * j + 2) + 1),
      show 4 * j + 2 = (4 * j + 1) + 1 by omega,
      sum_Icc_succ_top (by omega : 4 * j + 1 ≤ (4 * j + 1) + 1),
      Icc_self, sum_singleton]
  have h1 : chi4 (4 * j + 1) = 1 := chi4_of_mod4_eq_one (by omega)
  have h2 : chi4 (4 * j + 1 + 1) = 0 := chi4_of_mod4_eq_two (by omega)
  have h3 : chi4 (4 * j + 1 + 1 + 1) = -1 := chi4_of_mod4_eq_three (by omega)
  have h4 : chi4 (4 * j + 1 + 1 + 1 + 1) = 0 := chi4_of_mod4_eq_zero (by omega)
  rw [h1, h2, h3, h4]
  have heq3 : (4 * j + 1 + 1 + 1 : ℕ) = 4 * j + 3 := by omega
  rw [heq3]
  ring

private lemma sum_Icc_split_add (f : ℕ → ℝ) (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ n ∈ Icc a c, f n =
      (∑ n ∈ Icc a b, f n) + ∑ n ∈ Icc (b + 1) c, f n := by
  have hcon := sum_Ico_consecutive f (m := a) (n := b + 1) (k := c + 1) (by omega) (by omega)
  have h1 : Ico a (b + 1) = Icc a b := by
    ext x; simp only [mem_Ico, mem_Icc]; omega
  have h2 : Ico (b + 1) (c + 1) = Icc (b + 1) c := by
    ext x; simp only [mem_Ico, mem_Icc]; omega
  have h3 : Ico a (c + 1) = Icc a c := by
    ext x; simp only [mem_Ico, mem_Icc]; omega
  rw [h1, h2, h3] at hcon
  exact hcon.symm

private lemma chi4_sum_lower_aux {u : ℝ} (hu : 1 ≤ u) :
    ∀ k : ℕ, 2 / 3 ≤ ∑ n ∈ Icc 1 (4 * (k + 1)), chi4 n * (n : ℝ) ^ (-u)
  | 0 => by
      have h := chi4_block_sum 0 u
      simp only [mul_zero, zero_add, cast_one, one_rpow] at h
      rw [show 4 * (0 + 1) = 4 by decide, h]
      have h3 : ((3 : ℕ) : ℝ) ^ (-u) ≤ 1 / 3 := by
        rw [cast_ofNat]
        have hle := rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (by linarith : -u ≤ -1)
        rw [rpow_neg_one] at hle
        linarith
      linarith
  | k + 1 => by
      have ih := chi4_sum_lower_aux hu k
      rw [sum_Icc_split_add _ 1 (4 * (k + 1)) (4 * (k + 2)) (by omega) (by omega)]
      have hblk := chi4_block_sum (k + 1) u
      have heq1 : 4 * (k + 1) + 4 = 4 * (k + 2) := by omega
      rw [heq1] at hblk
      rw [hblk]
      have hnonneg : ((4 * (k + 1) + 3 : ℕ) : ℝ) ^ (-u) ≤ ((4 * (k + 1) + 1 : ℕ) : ℝ) ^ (-u) :=
        rpow_neg_le_rpow_neg (cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : 4 * (k + 1) + 1 ≤ 4 * (k + 1) + 3)) (by linarith)
      linarith

private lemma chi4_sum_upper_aux {u : ℝ} (hu : 0 ≤ u) :
    ∀ k : ℕ, ∑ n ∈ Icc 1 (4 * (k + 1)), chi4 n * (n : ℝ) ^ (-u) ≤
      1 - ((4 * k + 3 : ℕ) : ℝ) ^ (-u)
  | 0 => by
      have h := chi4_block_sum 0 u
      simp only [mul_zero, zero_add, cast_one, one_rpow] at h ⊢
      rw [show 4 * 1 = 4 by decide, h]
  | k + 1 => by
      have ih := chi4_sum_upper_aux hu k
      rw [sum_Icc_split_add _ 1 (4 * (k + 1)) (4 * (k + 2)) (by omega) (by omega)]
      have hblk := chi4_block_sum (k + 1) u
      have heq1 : 4 * (k + 1) + 4 = 4 * (k + 2) := by omega
      rw [heq1] at hblk
      rw [hblk]
      have hstep : ((4 * (k + 1) + 1 : ℕ) : ℝ) ^ (-u) ≤ ((4 * k + 3 : ℕ) : ℝ) ^ (-u) :=
        rpow_neg_le_rpow_neg (cast_pos.mpr (by omega))
          (by exact_mod_cast (by omega : 4 * k + 3 ≤ 4 * (k + 1) + 1)) hu
      linarith

private lemma chi4_sum_bounds {u : ℝ} (hu : 1 ≤ u) {m : ℕ} (hm : 1 ≤ m) :
    2 / 3 ≤ ∑ n ∈ Icc 1 (4 * m), chi4 n * (n : ℝ) ^ (-u) ∧
    ∑ n ∈ Icc 1 (4 * m), chi4 n * (n : ℝ) ^ (-u) ≤ 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine ⟨chi4_sum_lower_aux hu k, ?_⟩
  have hub := chi4_sum_upper_aux (by linarith : 0 ≤ u) k
  have hnonneg : 0 ≤ ((4 * k + 3 : ℕ) : ℝ) ^ (-u) := rpow_nonneg (cast_nonneg _) (-u)
  linarith

/- ### Section 7: Finite Euler products Z_M, L_M, F_M, E_M and exact identity -/

private noncomputable def Z_M (M : ℕ) (u : ℝ) : ℝ :=
  ∏ p ∈ P M, (1 - (p : ℝ) ^ (-u))⁻¹

private noncomputable def L_M (M : ℕ) (u : ℝ) : ℝ :=
  ∏ p ∈ P M, (1 - chi4 p * (p : ℝ) ^ (-u))⁻¹

private noncomputable def F_M (M : ℕ) (u : ℝ) : ℝ :=
  ∏ p ∈ P3 M, (1 + (p : ℝ) ^ (-u))

private noncomputable def E_M (M : ℕ) (u : ℝ) : ℝ :=
  ∏ p ∈ P3 M, (1 - (p : ℝ) ^ (-(2 * u)))⁻¹

private lemma rpow_neg_mul_hom (u : ℝ) (a b : ℕ) (_ha : 0 < a) (_hb : 0 < b) :
    ((a * b : ℕ) : ℝ) ^ (-u) = (a : ℝ) ^ (-u) * (b : ℝ) ^ (-u) := by
  rw [cast_mul, mul_rpow (cast_nonneg a) (cast_nonneg b)]

private lemma chi4_rpow_neg_mul_hom (u : ℝ) (a b : ℕ) (_ha : 0 < a) (_hb : 0 < b) :
    chi4 (a * b) * ((a * b : ℕ) : ℝ) ^ (-u) =
      (chi4 a * (a : ℝ) ^ (-u)) * (chi4 b * (b : ℝ) ^ (-u)) := by
  rw [chi4_mul, cast_mul, mul_rpow (cast_nonneg a) (cast_nonneg b)]
  ring

private lemma F_M_eq_sum_smoothSet (M : ℕ) (u : ℝ) :
    F_M M u = ∑ d ∈ smoothSet (P3 M) 1, (d : ℝ) ^ (-u) := by
  have h := prod_geom_eq_sum_smoothSet (f := fun n => (n : ℝ) ^ (-u))
    (by simp) (rpow_neg_mul_hom u) (P3 M) (fun p hp => prime_of_mem_P3 hp) 1
  rw [← h]
  unfold F_M
  apply prod_congr rfl
  intro p _
  rw [sum_range_succ, sum_range_succ, sum_range_zero]
  simp

private lemma Z_M_bounds {u : ℝ} (hu1 : 1 < u) (hu2 : u ≤ 5 / 4)
    {J : ℕ} (hJ : 72 / (u - 1) ^ 2 ≤ (J : ℝ)) :
    1 / (4 * (u - 1)) ≤ Z_M (2 ^ J) u ∧ Z_M (2 ^ J) u ≤ 4 / (u - 1) := by
  set M := 2 ^ J
  set K := 2 * M + 10
  set B := (∏ p ∈ P M, p) ^ K
  have happrox : |Z_M M u - ∑ n ∈ smoothSet (P M) K, (n : ℝ) ^ (-u)| ≤ 1 / 12 := by
    unfold Z_M
    apply abs_prod_inv_sub_sum_smoothSet_le (by simp) (rpow_neg_mul_hom u)
      (fun p hp => prime_of_mem_P hp) (filter_subset _ _)
    intro p hp
    rw [abs_of_nonneg (rpow_nonneg (cast_nonneg p) (-u))]
    exact rpow_neg_nat_le_half (prime_of_mem_P hp).two_le hu1.le
  rcases abs_le.mp happrox with ⟨happrox_lo, happrox_hi⟩
  have hsub_lb : Icc 1 M ⊆ smoothSet (P M) K := Icc_subset_smoothSet (by dsimp only [K]; omega)
  have hsum_lb : 1 / (4 * (u - 1)) + 1 / 12 ≤ ∑ n ∈ smoothSet (P M) K, (n : ℝ) ^ (-u) :=
    le_trans (dyadic_lower_bound hu1 hu2 hJ)
      (sum_le_sum_of_subset_of_nonneg hsub_lb
        (fun n _ _ => rpow_nonneg (cast_nonneg n) (-u)))
  have hsub_ub : smoothSet (P M) K ⊆ Icc 1 B := filter_subset _ _
  have hsum_ub : ∑ n ∈ smoothSet (P M) K, (n : ℝ) ^ (-u) ≤ 3 / (u - 1) :=
    le_trans
      (sum_le_sum_of_subset_of_nonneg hsub_ub
        (fun n _ _ => rpow_nonneg (cast_nonneg n) (-u)))
      (dyadic_upper_bound hu1 hu2 B)
  have h12_le : (1 / 12 : ℝ) ≤ 1 / (u - 1) := by
    have h := one_div_le_one_div_of_le (by linarith : (0 : ℝ) < u - 1) (by linarith : u - 1 ≤ 1 / 4)
    norm_num at h
    rw [one_div (u - 1)]
    linarith
  have h34 : 3 / (u - 1) + 1 / (u - 1) = 4 / (u - 1) := by ring
  exact ⟨by linarith, by linarith⟩

private lemma L_M_bounds {u : ℝ} (hu1 : 1 < u) (hu2 : u ≤ 5 / 4)
    {J : ℕ} (hJ : 72 / (u - 1) ^ 2 ≤ (J : ℝ)) (hJ2 : 2 ≤ J) :
    1 / 2 ≤ L_M (2 ^ J) u ∧ L_M (2 ^ J) u ≤ 7 / 6 := by
  set M := 2 ^ J
  set K := 2 * M + 10
  set B := (∏ p ∈ P M, p) ^ K
  have happrox : |L_M M u - ∑ n ∈ smoothSet (P M) K, chi4 n * (n : ℝ) ^ (-u)| ≤ 1 / 12 := by
    unfold L_M
    apply abs_prod_inv_sub_sum_smoothSet_le
      (by simp [chi4_one]) (chi4_rpow_neg_mul_hom u)
      (fun p hp => prime_of_mem_P hp) (filter_subset _ _)
    intro p hp
    rw [abs_mul, abs_of_nonneg (rpow_nonneg (cast_nonneg p) (-u))]
    have h1 := abs_chi4_le_one p
    have h2 := rpow_neg_nat_le_half (prime_of_mem_P hp).two_le hu1.le
    calc |chi4 p| * (p : ℝ) ^ (-u)
        ≤ 1 * (1 / 2) := mul_le_mul h1 h2 (rpow_nonneg (cast_nonneg p) (-u)) zero_le_one
      _ = 1 / 2 := one_mul _
  have hsplit := sum_filter_add_sum_filter_not (smoothSet (P M) K) (· ≤ M)
    (fun n => chi4 n * (n : ℝ) ^ (-u))
  have hmain_eq : (smoothSet (P M) K).filter (· ≤ M) = Icc 1 M := by
    ext n
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨hn, hnM⟩
      have h1 : 1 ≤ n := (mem_Icc.mp (mem_filter.mp hn).1).1
      exact ⟨h1, hnM⟩
    · rintro ⟨h1, hnM⟩
      exact ⟨Icc_subset_smoothSet (by dsimp only [K]; omega) (mem_Icc.mpr ⟨h1, hnM⟩), hnM⟩
  have htail_sub : (smoothSet (P M) K).filter (fun n => ¬ n ≤ M) ⊆ Icc (M + 1) B := by
    intro n hn
    rcases mem_filter.mp hn with ⟨hns, hngt⟩
    have hnB : n ≤ B := (mem_Icc.mp (mem_filter.mp hns).1).2
    exact mem_Icc.mpr ⟨by omega, hnB⟩
  have htail_le : |∑ n ∈ (smoothSet (P M) K).filter (fun n => ¬ n ≤ M),
      chi4 n * (n : ℝ) ^ (-u)| ≤ 1 / 12 := by
    calc |∑ n ∈ (smoothSet (P M) K).filter (fun n => ¬ n ≤ M), chi4 n * (n : ℝ) ^ (-u)|
        ≤ ∑ n ∈ (smoothSet (P M) K).filter (fun n => ¬ n ≤ M), |chi4 n * (n : ℝ) ^ (-u)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ (smoothSet (P M) K).filter (fun n => ¬ n ≤ M), (n : ℝ) ^ (-u) := by
          apply sum_le_sum
          intro n _
          rw [abs_mul, abs_of_nonneg (rpow_nonneg (cast_nonneg n) (-u))]
          have h1 := abs_chi4_le_one n
          calc |chi4 n| * (n : ℝ) ^ (-u)
              ≤ 1 * (n : ℝ) ^ (-u) :=
                mul_le_mul_of_nonneg_right h1 (rpow_nonneg (cast_nonneg n) (-u))
            _ = (n : ℝ) ^ (-u) := one_mul _
      _ ≤ ∑ n ∈ Icc (M + 1) B, (n : ℝ) ^ (-u) :=
          sum_le_sum_of_subset_of_nonneg htail_sub
            (fun n _ _ => rpow_nonneg (cast_nonneg n) (-u))
      _ ≤ 1 / 12 := dyadic_tail_bound hu1 hu2 hJ B
  have hM4 : M = 4 * 2 ^ (J - 2) := by
    change 2 ^ J = 4 * 2 ^ (J - 2)
    have hpow : 2 ^ J = 2 ^ (2 + (J - 2)) := by congr 1; omega
    rw [hpow, pow_add]
    norm_num
  have hmain_b : 2 / 3 ≤ ∑ n ∈ Icc 1 M, chi4 n * (n : ℝ) ^ (-u) ∧
      ∑ n ∈ Icc 1 M, chi4 n * (n : ℝ) ^ (-u) ≤ 1 := by
    rw [hM4]
    exact chi4_sum_bounds hu1.le (one_le_pow (J - 2) 2 (by decide))
  rw [hmain_eq] at hsplit
  rcases abs_le.mp happrox with ⟨ha_lo, ha_hi⟩
  rcases abs_le.mp htail_le with ⟨ht_lo, ht_hi⟩
  rcases hmain_b with ⟨hm_lo, hm_hi⟩
  exact ⟨by linarith, by linarith⟩

private lemma E_M_bounds (M : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    1 ≤ E_M M u ∧ E_M M u ≤ 3 := by
  constructor
  · unfold E_M
    apply one_le_prod
    intro p hp
    have hp2 : 2 ≤ p := (prime_of_mem_P3 hp).two_le
    have hp_pos : 0 < (p : ℝ) ^ (-(2 * u)) :=
      rpow_pos_of_pos (cast_pos.mpr (by omega)) (-(2 * u))
    have hp_le : (p : ℝ) ^ (-(2 * u)) ≤ 1 / 2 :=
      rpow_neg_nat_le_half hp2 (by linarith)
    have h1 : 1 - (p : ℝ) ^ (-(2 * u)) ≤ 1 := by linarith
    have hpos : 0 < 1 - (p : ℝ) ^ (-(2 * u)) := by linarith
    have hinv := inv_anti₀ hpos h1
    simpa using hinv
  · set K := 2 * M + 10
    set B := (∏ p ∈ P3 M, p) ^ K
    have happrox : |E_M M u - ∑ n ∈ smoothSet (P3 M) K, (n : ℝ) ^ (-(2 * u))| ≤ 1 / 12 := by
      unfold E_M
      apply abs_prod_inv_sub_sum_smoothSet_le (by simp) (rpow_neg_mul_hom (2 * u))
        (fun p hp => prime_of_mem_P3 hp) (filter_subset _ _)
      intro p hp
      rw [abs_of_nonneg (rpow_nonneg (cast_nonneg p) (-(2 * u)))]
      exact rpow_neg_nat_le_half (prime_of_mem_P3 hp).two_le (by linarith)
    have hsub : smoothSet (P3 M) K ⊆ Icc 1 B := filter_subset _ _
    have hsum_le : ∑ n ∈ smoothSet (P3 M) K, (n : ℝ) ^ (-(2 * u)) ≤ 2 := by
      calc ∑ n ∈ smoothSet (P3 M) K, (n : ℝ) ^ (-(2 * u))
          ≤ ∑ n ∈ Icc 1 B, (n : ℝ) ^ (-(2 * u)) :=
            sum_le_sum_of_subset_of_nonneg hsub
              (fun n _ _ => rpow_nonneg (cast_nonneg n) (-(2 * u)))
        _ ≤ ∑ n ∈ Icc 1 B, (1 : ℝ) / (n : ℝ) ^ 2 := by
            apply sum_le_sum
            intro n hn
            exact rpow_neg_two_mul_le_inv_sq (mem_Icc.mp hn).1 hu
        _ ≤ 2 := sum_inv_sq_le_two_A B
    rcases abs_le.mp happrox with ⟨_, ha_hi⟩
    linarith

private lemma Z_div_L_eq {M : ℕ} (hM : 2 ≤ M) {u : ℝ} (hu : 1 ≤ u) :
    Z_M M u / L_M M u = (1 - (2 : ℝ) ^ (-u))⁻¹ * E_M M u * (F_M M u) ^ 2 := by
  set g : ℕ → ℝ := fun p => (1 - chi4 p * (p : ℝ) ^ (-u)) / (1 - (p : ℝ) ^ (-u))
  have hdiv : Z_M M u / L_M M u = ∏ p ∈ P M, g p := by
    unfold Z_M L_M
    rw [div_eq_mul_inv, ← prod_inv_distrib, ← prod_mul_distrib]
    apply prod_congr rfl
    intro p _
    simp only [g, inv_inv, div_eq_mul_inv]
    ring
  rw [hdiv]
  have hsplit := prod_filter_mul_prod_filter_not (P M) (fun p => p % 4 = 3) g
  rw [← hsplit]
  have hP3_eq : (P M).filter (fun p => p % 4 = 3) = P3 M := by
    ext p
    simp only [P, P3, mem_filter]
    tauto
  have hprod3 : ∏ p ∈ (P M).filter (fun p => p % 4 = 3), g p = E_M M u * (F_M M u) ^ 2 := by
    rw [hP3_eq]
    unfold E_M F_M
    rw [← prod_pow, ← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have hpPrime := prime_of_mem_P3 hp
    have hp3 : p % 4 = 3 := (mem_filter.mp hp).2.2
    have hchi : chi4 p = -1 := chi4_of_mod4_eq_three hp3
    have hpu_le : (p : ℝ) ^ (-u) ≤ 1 / 2 := rpow_neg_nat_le_half hpPrime.two_le hu
    have hsq : ((p : ℝ) ^ (-u)) ^ 2 = (p : ℝ) ^ (-(2 * u)) := by
      rw [sq, ← rpow_add (cast_pos.mpr hpPrime.pos)]
      congr 1
      ring
    have hden1 : 1 - (p : ℝ) ^ (-u) ≠ 0 := by linarith
    have hden2 : 1 - (p : ℝ) ^ (-(2 * u)) ≠ 0 := by
      have : (p : ℝ) ^ (-(2 * u)) ≤ 1 / 2 := rpow_neg_nat_le_half hpPrime.two_le (by linarith)
      linarith
    rw [← hsq] at hden2
    simp only [g, hchi]
    rw [← hsq]
    field_simp [hden1, hden2] <;> ring
  have h2mem : 2 ∈ (P M).filter (fun p => ¬ p % 4 = 3) := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide, hM⟩, prime_two⟩, by decide⟩
  have hprod_other : ∏ p ∈ (P M).filter (fun p => ¬ p % 4 = 3), g p = (1 - (2 : ℝ) ^ (-u))⁻¹ := by
    rw [prod_eq_single_of_mem 2 h2mem]
    · simp only [g, chi4_two, zero_mul, sub_zero, one_div, cast_ofNat]
    · intro p hp hp2
      rcases mem_filter.mp hp with ⟨hpP, hp_not3⟩
      have hpPrime := prime_of_mem_P hpP
      have hodd : p % 2 = 1 := by
        rcases hpPrime.eq_two_or_odd with rfl | hodd
        · exact (hp2 rfl).elim
        · exact hodd
      have hp1 : p % 4 = 1 := by omega
      have hchi : chi4 p = 1 := chi4_of_mod4_eq_one hp1
      have hpu_le : (p : ℝ) ^ (-u) ≤ 1 / 2 := rpow_neg_nat_le_half hpPrime.two_le hu
      have hden : 1 - (p : ℝ) ^ (-u) ≠ 0 := by linarith
      simp only [g, hchi, one_mul, div_self hden]
  rw [hprod3, hprod_other]
  ring

/- ### Section 8: Rankin's trick and the main lower bound G_lower_bound -/

private lemma exp_neg_eight_le : exp (-8) ≤ 1 / 256 := by
  rw [exp_neg]
  have h2 : (2 : ℝ) ≤ exp 1 := exp_one_gt_two.le
  have hpow : (2 : ℝ) ^ 8 ≤ (exp 1) ^ 8 := pow_le_pow_left_nonneg (by norm_num) h2 8
  have h256 : (256 : ℝ) ≤ exp 8 := by
    norm_num at hpow
    exact hpow
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 256) h256
  norm_num at hinv ⊢
  exact hinv

lemma G_lower_bound {z : ℕ} (hz : (40 : ℝ) ≤ log (z : ℝ)) :
    (1 / 20 : ℝ) * sqrt (log (z : ℝ)) ≤ G z := by
  set L := log (z : ℝ)
  have hL40 : (40 : ℝ) ≤ L := hz
  have hLpos : 0 < L := by linarith
  have hz2 : 2 ≤ z := by
    by_contra hz_lt
    have h01 : z = 0 ∨ z = 1 := by omega
    rcases h01 with rfl | rfl
    · have : L = 0 := by simp [L]
      linarith
    · have : L = 0 := by simp [L]
      linarith
  have hz_pos : (0 : ℝ) < (z : ℝ) := cast_pos.mpr (by omega)
  set t := 1 + 10 / L
  set t' := 1 + 2 / L
  have ht1 : 1 < t := by
    have : 0 < 10 / L := div_pos (by norm_num) hLpos
    linarith
  have ht2 : t ≤ 5 / 4 := by
    have : 10 / L ≤ 1 / 4 := by
      rw [div_le_iff₀ hLpos]
      linarith
    linarith
  have ht'1 : 1 < t' := by
    have : 0 < 2 / L := div_pos (by norm_num) hLpos
    linarith
  have ht'2 : t' ≤ 5 / 4 := by
    have : 2 / L ≤ 1 / 4 := by
      rw [div_le_iff₀ hLpos]
      linarith
    linarith
  set J := max (ceil (72 / (t' - 1) ^ 2)) (z + 2)
  set M := 2 ^ J
  have hJ2 : 2 ≤ J := le_trans (by omega : 2 ≤ z + 2) (le_max_right _ _)
  have hM2 : 2 ≤ M := by
    have h : 2 ^ 2 ≤ M := Nat.pow_le_pow_right (by decide) hJ2
    omega
  have hJt' : 72 / (t' - 1) ^ 2 ≤ (J : ℝ) := by
    have h1 : 72 / (t' - 1) ^ 2 ≤ (ceil (72 / (t' - 1) ^ 2) : ℝ) := le_ceil _
    have h2 : (ceil (72 / (t' - 1) ^ 2) : ℝ) ≤ (J : ℝ) :=
      cast_le.mpr (le_max_left _ _)
    exact le_trans h1 h2
  have hJt : 72 / (t - 1) ^ 2 ≤ (J : ℝ) := by
    have hst'_pos : 0 < t' - 1 := by linarith
    have hst_le : t' - 1 ≤ t - 1 := by
      have : 2 / L ≤ 10 / L := div_le_div_of_nonneg_right (by norm_num) hLpos.le
      linarith
    have hsq_le : (t' - 1) ^ 2 ≤ (t - 1) ^ 2 :=
      pow_le_pow_left_nonneg hst'_pos.le hst_le 2
    have hdiv_le : 72 / (t - 1) ^ 2 ≤ 72 / (t' - 1) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos hst'_pos 2) hsq_le
    exact le_trans hdiv_le hJt'
  have hZt := Z_M_bounds ht1 ht2 hJt
  have hLt := L_M_bounds ht1 ht2 hJt hJ2
  have hEt := E_M_bounds M ht1.le
  have hZt' := Z_M_bounds ht'1 ht'2 hJt'
  have hLt' := L_M_bounds ht'1 ht'2 hJt' hJ2
  have hEt' := E_M_bounds M ht'1.le
  have hF_nonneg : ∀ u : ℝ, 0 ≤ F_M M u := fun u =>
    prod_nonneg (fun p _ => by
      have := rpow_nonneg (cast_nonneg p) (-u)
      linarith)
  -- Lower bound on F_M M t
  have hFt_sq : L / 280 ≤ (F_M M t) ^ 2 := by
    have hid := Z_div_L_eq hM2 ht1.le
    have h2t_le : (2 : ℝ) ^ (-t) ≤ 1 / 2 := by
      simpa using rpow_neg_nat_le_half (p := 2) (by decide) ht1.le
    have h1m2t : (1 / 2 : ℝ) ≤ 1 - (2 : ℝ) ^ (-t) := by linarith
    have h1m2t_pos : (0 : ℝ) < 1 - (2 : ℝ) ^ (-t) := by linarith
    have hFsq_eq : (F_M M t) ^ 2 = (Z_M M t / L_M M t) * (1 - (2 : ℝ) ^ (-t)) / E_M M t := by
      have hEne : E_M M t ≠ 0 := by linarith [hEt.1]
      rw [hid]
      field_simp [h1m2t_pos.ne', hEne] <;> ring
    have hZt_lb : L / 40 ≤ Z_M M t := by
      have heq : 1 / (4 * (t - 1)) = L / 40 := by
        have ht_sub : t - 1 = 10 / L := by dsimp only [t]; ring
        rw [ht_sub]
        field_simp [hLpos.ne'] <;> ring
      linarith [hZt.1]
    have hZL : (L / 40) / (7 / 6) ≤ Z_M M t / L_M M t := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have hinv := inv_anti₀ (by linarith [hLt.1] : 0 < L_M M t) hLt.2
      exact mul_le_mul hZt_lb hinv (by norm_num) (by linarith)
    have hnum : (L / 40) / (7 / 6) * (1 / 2) ≤ (Z_M M t / L_M M t) * (1 - (2 : ℝ) ^ (-t)) :=
      mul_le_mul hZL h1m2t (by norm_num) (div_nonneg (by linarith) (by linarith [hLt.1]))
    have hdivE : (L / 40) / (7 / 6) * (1 / 2) / 3 ≤
        (Z_M M t / L_M M t) * (1 - (2 : ℝ) ^ (-t)) / E_M M t := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have hinv := inv_anti₀ (by linarith [hEt.1] : 0 < E_M M t) hEt.2
      exact mul_le_mul hnum hinv (by norm_num)
        (mul_nonneg (div_nonneg (by linarith) (by linarith [hLt.1])) h1m2t_pos.le)
    rw [hFsq_eq]
    linarith
  have hFt_lb : (37 / 640 : ℝ) * sqrt L ≤ F_M M t := by
    have h1 : sqrt (L / 280) ≤ F_M M t := (sqrt_le_left (hF_nonneg t)).mpr hFt_sq
    have hconst : ((37 / 640 : ℝ) * sqrt L) ^ 2 ≤ L / 280 := by
      rw [mul_pow, sq_sqrt hLpos.le]
      have h37 : (37 / 640 : ℝ) ^ 2 ≤ 1 / 280 := by norm_num
      linarith [mul_le_mul_of_nonneg_right h37 hLpos.le]
    exact le_trans (le_sqrt_of_sq_le hconst) h1
  -- Upper bound on F_M M t'
  have hFt'_sq : (F_M M t') ^ 2 ≤ 4 * L := by
    have hid := Z_div_L_eq hM2 ht'1.le
    have h2t'_pos : (0 : ℝ) ≤ (2 : ℝ) ^ (-t') := rpow_nonneg (by norm_num) (-t')
    have h2t'_le : (2 : ℝ) ^ (-t') ≤ 1 / 2 := by
      simpa using rpow_neg_nat_le_half (p := 2) (by decide) ht'1.le
    have h1m2t'_le : 1 - (2 : ℝ) ^ (-t') ≤ 1 := by linarith
    have h1m2t'_pos : (0 : ℝ) < 1 - (2 : ℝ) ^ (-t') := by linarith
    have hFsq_eq : (F_M M t') ^ 2 = (Z_M M t' / L_M M t') * (1 - (2 : ℝ) ^ (-t')) / E_M M t' := by
      have hEne : E_M M t' ≠ 0 := by linarith [hEt'.1]
      rw [hid]
      field_simp [h1m2t'_pos.ne', hEne] <;> ring
    have hZt'_ub : Z_M M t' ≤ 2 * L := by
      have heq : 4 / (t' - 1) = 2 * L := by
        have ht'_sub : t' - 1 = 2 / L := by dsimp only [t']; ring
        rw [ht'_sub]
        field_simp [hLpos.ne'] <;> ring
      linarith [hZt'.2]
    have hZL : Z_M M t' / L_M M t' ≤ (2 * L) / (1 / 2) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hLt'.1
      exact mul_le_mul hZt'_ub hinv (inv_nonneg.mpr (by linarith [hLt'.1])) (by linarith)
    have hnum : (Z_M M t' / L_M M t') * (1 - (2 : ℝ) ^ (-t')) ≤ (2 * L) / (1 / 2) * 1 :=
      mul_le_mul hZL h1m2t'_le h1m2t'_pos.le (by positivity)
    have hdivE : (Z_M M t' / L_M M t') * (1 - (2 : ℝ) ^ (-t')) / E_M M t' ≤
        (2 * L) / (1 / 2) * 1 / 1 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1) hEt'.1
      exact mul_le_mul hnum hinv (inv_nonneg.mpr (by linarith [hEt'.1])) (by positivity)
    rw [hFsq_eq]
    linarith
  have hFt'_ub : F_M M t' ≤ 2 * sqrt L := by
    have h1 : F_M M t' ≤ sqrt (4 * L) := le_sqrt_of_sq_le hFt'_sq
    have h2 : sqrt (4 * L) = 2 * sqrt L := by
      rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) L,
        show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  -- Rankin's trick on F_M M t
  have hF_split : F_M M t =
      (∑ d ∈ (smoothSet (P3 M) 1).filter (· ≤ z), (d : ℝ) ^ (-t)) +
      (∑ d ∈ (smoothSet (P3 M) 1).filter (fun d => ¬ d ≤ z), (d : ℝ) ^ (-t)) := by
    rw [F_M_eq_sum_smoothSet]
    exact (sum_filter_add_sum_filter_not (smoothSet (P3 M) 1) (· ≤ z) _).symm
  have htail_rankin :
      ∑ d ∈ (smoothSet (P3 M) 1).filter (fun d => ¬ d ≤ z), (d : ℝ) ^ (-t) ≤
        (1 / 128 : ℝ) * sqrt L := by
    have hterm : ∀ d ∈ (smoothSet (P3 M) 1).filter (fun d => ¬ d ≤ z),
        (d : ℝ) ^ (-t) ≤ exp (-8) * (d : ℝ) ^ (-t') := by
      intro d hd
      have hd_gt : z < d := by
        have := (mem_filter.mp hd).2
        omega
      have hd_pos : (0 : ℝ) < (d : ℝ) := cast_pos.mpr (by omega)
      have hzd : (z : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_gt.le
      have hsplit_exp : (d : ℝ) ^ (-t) = (d : ℝ) ^ (-(8 / L)) * (d : ℝ) ^ (-t') := by
        rw [← rpow_add hd_pos]
        congr 1
        dsimp only [t, t']
        ring
      have hdz_rpow : (d : ℝ) ^ (-(8 / L)) ≤ (z : ℝ) ^ (-(8 / L)) :=
        rpow_neg_le_rpow_neg hz_pos hzd (div_nonneg (by norm_num) hLpos.le)
      have hz_exp : (z : ℝ) ^ (-(8 / L)) = exp (-8) := by
        rw [rpow_def_of_pos hz_pos]
        congr 1
        change L * -(8 / L) = -8
        field_simp [hLpos.ne'] <;> ring
      rw [hsplit_exp, ← hz_exp]
      exact mul_le_mul_of_nonneg_right hdz_rpow (rpow_nonneg hd_pos.le (-t'))
    calc ∑ d ∈ (smoothSet (P3 M) 1).filter (fun d => ¬ d ≤ z), (d : ℝ) ^ (-t)
        ≤ ∑ d ∈ (smoothSet (P3 M) 1).filter (fun d => ¬ d ≤ z), exp (-8) * (d : ℝ) ^ (-t') :=
          sum_le_sum hterm
      _ = exp (-8) * ∑ d ∈ (smoothSet (P3 M) 1).filter (fun d => ¬ d ≤ z), (d : ℝ) ^ (-t') :=
          (mul_sum _ _ _).symm
      _ ≤ exp (-8) * ∑ d ∈ smoothSet (P3 M) 1, (d : ℝ) ^ (-t') :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun d _ _ => rpow_nonneg (cast_nonneg d) (-t')))
            (exp_pos (-8)).le
      _ = exp (-8) * F_M M t' := by rw [← F_M_eq_sum_smoothSet]
      _ ≤ (1 / 256 : ℝ) * (2 * sqrt L) :=
          mul_le_mul exp_neg_eight_le hFt'_ub (hF_nonneg t') (by norm_num)
      _ = (1 / 128 : ℝ) * sqrt L := by ring
  have hmain_lb : (1 / 20 : ℝ) * sqrt L ≤
      ∑ d ∈ (smoothSet (P3 M) 1).filter (· ≤ z), (d : ℝ) ^ (-t) := by
    linarith
  have hmain_le_D : ∑ d ∈ (smoothSet (P3 M) 1).filter (· ≤ z), (d : ℝ) ^ (-t) ≤
      ∑ d ∈ D z, (d : ℝ) ^ (-t) :=
    sum_le_sum_of_subset_of_nonneg (smoothSet_one_filter_subset_D M z)
      (fun d _ _ => rpow_nonneg (cast_nonneg d) (-t))
  have hD_le_G : ∑ d ∈ D z, (d : ℝ) ^ (-t) ≤ G z := by
    unfold G
    apply sum_le_sum
    intro d hd
    have hd1 : 1 ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
    have hd1_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have h1 : (d : ℝ) ^ (-t) ≤ (d : ℝ) ^ (-1 : ℝ) :=
      rpow_le_rpow_of_exponent_le hd1_r (by linarith)
    rw [rpow_neg_one] at h1
    have hphi_pos : (0 : ℝ) < (totient d : ℝ) :=
      cast_pos.mpr (totient_pos.mpr (by omega))
    have hphi_le : (totient d : ℝ) ≤ (d : ℝ) := by exact_mod_cast totient_le d
    exact le_trans h1 (inv_anti₀ hphi_pos hphi_le)
  exact le_trans hmain_lb (le_trans hmain_le_D hD_le_G)


/- ### Section 1: Square-product reduction -/

lemma sq_mul_cube_of_isSquare_mul {u₁ v₁ u₂ v₂ : ℕ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hsq : IsSquare (v₁ * v₂)) :
    ∃ g a₁ a₂ : ℕ, 0 < g ∧ g ≤ v₁ ∧
      u₁ ^ 2 * v₁ ^ 3 + u₂ ^ 2 * v₂ ^ 3 =
        g ^ 3 * ((u₁ * a₁ ^ 3) ^ 2 + (u₂ * a₂ ^ 3) ^ 2) := by
  rcases sq_mul_squarefree_of_pos hv₁ with ⟨g₁, a₁, hg₁_pos, ha₁_pos, hv₁_eq, hg₁_sf⟩
  rcases sq_mul_squarefree_of_pos hv₂ with ⟨g₂, a₂, hg₂_pos, ha₂_pos, hv₂_eq, hg₂_sf⟩
  rcases hsq with ⟨r, hr⟩
  have hprod : (a₁ * a₂) ^ 2 * (g₁ * g₂) = r ^ 2 := by
    calc (a₁ * a₂) ^ 2 * (g₁ * g₂)
        = (a₁ ^ 2 * g₁) * (a₂ ^ 2 * g₂) := by ring
      _ = v₁ * v₂ := by rw [hv₁_eq, hv₂_eq]
      _ = r * r := hr
      _ = r ^ 2 := (pow_two r).symm
  have hg_eq : g₁ = g₂ := by
    rw [Nat.Squarefree.ext_iff hg₁_sf hg₂_sf]
    intro p hp
    have ha_ne : (a₁ * a₂) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Nat.mul_ne_zero ha₁_pos.ne' ha₂_pos.ne')
    have hg_ne : g₁ * g₂ ≠ 0 := Nat.mul_ne_zero hg₁_pos.ne' hg₂_pos.ne'
    have hfac := congr_arg (fun k : ℕ => k.factorization p) hprod
    rw [Nat.factorization_mul ha_ne hg_ne, Nat.factorization_mul hg₁_pos.ne' hg₂_pos.ne',
      factorization_pow, factorization_pow] at hfac
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hfac
    have hg₁_le : g₁.factorization p ≤ 1 := hg₁_sf.natFactorization_le_one p
    have hg₂_le : g₂.factorization p ≤ 1 := hg₂_sf.natFactorization_le_one p
    have hfeq : g₁.factorization p = g₂.factorization p := by omega
    rw [hp.dvd_iff_one_le_factorization hg₁_pos.ne',
      hp.dvd_iff_one_le_factorization hg₂_pos.ne', hfeq]
  subst hg_eq
  have ha₁_sq_pos : 0 < a₁ ^ 2 := pow_pos ha₁_pos 2
  have hg_le : g₁ ≤ v₁ := by
    rw [← hv₁_eq]
    exact Nat.le_mul_of_pos_left g₁ ha₁_sq_pos
  refine ⟨g₁, a₁, a₂, hg₁_pos, hg_le, ?_⟩
  rw [← hv₁_eq, ← hv₂_eq]
  ring

/- ### Section 2: Fermat `3 mod 4` decomposition -/

lemma sum_two_sq_factor {m : ℕ} (hm : 0 < m) (hsq : ∃ A B : ℕ, m = A ^ 2 + B ^ 2) :
    ∃ s b : ℕ, 0 < s ∧ 0 < b ∧ m = s ^ 2 * b ∧ ∀ p ∈ b.primeFactors, p % 4 ≠ 3 := by
  rcases eq_sq_add_sq_iff_eq_sq_mul.mp hsq with ⟨s, b, hm_eq, hneg1⟩
  have hs : 0 < s := by
    by_contra hs0
    have h0 : s = 0 := by omega
    subst h0
    simp at hm_eq
    omega
  have hb : 0 < b := by
    by_contra hb0
    have h0 : b = 0 := by omega
    subst h0
    simp at hm_eq
    omega
  refine ⟨s, b, hs, hb, hm_eq, fun p hp => ?_⟩
  exact mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hp hneg1

/- ### Section 3: Elementary Selberg upper sieve -/

lemma mem_D_iff {z d : ℕ} :
    d ∈ D z ↔ 1 ≤ d ∧ d ≤ z ∧ Squarefree d ∧ ∀ p ∈ d.primeFactors, p % 4 = 3 := by
  simp only [D, mem_filter, mem_Icc, and_assoc]

lemma one_mem_D {z : ℕ} (hz : 1 ≤ z) : 1 ∈ D z := by
  rw [mem_D_iff]
  exact ⟨le_rfl, hz, squarefree_one, by simp⟩

lemma D_dvd_closed {z d e : ℕ} (he : e ∈ D z) (hde : d ∣ e) : d ∈ D z := by
  rcases mem_D_iff.mp he with ⟨he1, hez, he_sf, he_pf⟩
  have he_pos : 0 < e := by omega
  have hd_pos : 0 < d := pos_of_dvd_of_pos hde he_pos
  have hd_le : d ≤ e := le_of_dvd he_pos hde
  have hd_sf : Squarefree d := Squarefree.squarefree_of_dvd hde he_sf
  have hd_pf : ∀ p ∈ d.primeFactors, p % 4 = 3 := fun p hp =>
    he_pf p (primeFactors_mono hde he_pos.ne' hp)
  exact mem_D_iff.mpr ⟨hd_pos, hd_le.trans hez, hd_sf, hd_pf⟩

lemma D_card_le (z : ℕ) : (D z).card ≤ z := by
  calc (D z).card
      ≤ (Icc 1 z).card := card_filter_le _ _
    _ = z + 1 - 1 := card_Icc 1 z
    _ = z := by omega

lemma G_pos {z : ℕ} (hz : 1 ≤ z) : 0 < G z := by
  have h1 : (1 : ℝ) ≤ G z := by
    calc (1 : ℝ)
        = ((totient 1 : ℝ)⁻¹) := by simp
      _ ≤ G z := single_le_sum (f := fun d => ((totient d : ℝ)⁻¹)) (fun d _ => by positivity) (one_mem_D hz)
  linarith

noncomputable def lam (z d : ℕ) : ℝ :=
  (d : ℝ) * ∑ e ∈ (D z).filter (d ∣ ·),
    ((moebius (e / d) : ℝ) * (moebius e : ℝ)) /
      ((totient e : ℝ) * G z)

lemma lam_one {z : ℕ} (hz : 1 ≤ z) : lam z 1 = 1 := by
  unfold lam
  have hfilt : (D z).filter (1 ∣ ·) = D z :=
    filter_true_of_mem (fun e _ => one_dvd e)
  rw [hfilt, cast_one, one_mul]
  have hGpos : 0 < G z := G_pos hz
  have hsum :
      ∑ e ∈ D z,
        ((moebius (e / 1) : ℝ) * (moebius e : ℝ)) /
          ((totient e : ℝ) * G z) =
      ∑ e ∈ D z, ((totient e : ℝ)⁻¹) * (G z)⁻¹ := by
    refine sum_congr rfl fun e he => ?_
    have he_sf : Squarefree e := (mem_D_iff.mp he).2.2.1
    have hμ_int : moebius e * moebius e = 1 := by
      rw [← sq]
      exact moebius_sq_eq_one_of_squarefree he_sf
    have hμ_real :
        (moebius e : ℝ) * (moebius e : ℝ) = 1 := by
      exact_mod_cast hμ_int
    rw [Nat.div_one, hμ_real, one_div, mul_inv_rev, mul_comm]
  rw [hsum, ← sum_mul]
  change G z * (G z)⁻¹ = 1
  exact mul_inv_cancel₀ hGpos.ne'

lemma sum_div_moebius_eq (m : ℕ) :
    ∑ r ∈ m.divisors, (moebius r : ℝ) = if m = 1 then 1 else 0 := by
  have h1 :=
    congr_arg (fun f : ArithmeticFunction ℤ => f m) moebius_mul_coe_zeta
  rw [coe_mul_zeta_apply, one_apply] at h1
  have h2 :
      ((∑ r ∈ m.divisors, moebius r : ℤ) : ℝ) =
        ((if m = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) :=
    congr_arg Int.cast h1
  rw [Int.cast_sum] at h2
  split_ifs at h2 ⊢ <;> simpa using h2

lemma selberg_linear_inversion {z a : ℕ} (ha : a ∈ D z) :
    ∑ d ∈ (D z).filter (a ∣ ·), lam z d / (d : ℝ) =
      (moebius a : ℝ) / ((totient a : ℝ) * G z) := by
  have ha_pos : 0 < a := by
    have := (mem_D_iff.mp ha).1
    omega
  have hstep1 :
      ∑ d ∈ (D z).filter (a ∣ ·), lam z d / (d : ℝ) =
        ∑ d ∈ (D z).filter (a ∣ ·), ∑ e ∈ (D z).filter (d ∣ ·),
          ((moebius (e / d) : ℝ) * (moebius e : ℝ)) /
            ((totient e : ℝ) * G z) := by
    refine sum_congr rfl fun d hd => ?_
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      have h1 : 1 ≤ d := (mem_D_iff.mp (mem_filter.mp hd).1).1
      exact_mod_cast (by omega : 0 < d)
    unfold lam
    exact mul_div_cancel_left₀ _ hd_pos.ne'
  rw [hstep1]
  have hswap :
      (∑ d ∈ (D z).filter (a ∣ ·), ∑ e ∈ (D z).filter (d ∣ ·),
        ((moebius (e / d) : ℝ) * (moebius e : ℝ)) /
          ((totient e : ℝ) * G z)) =
      ∑ e ∈ (D z).filter (a ∣ ·), ∑ d ∈ e.divisors.filter (a ∣ ·),
        ((moebius (e / d) : ℝ) * (moebius e : ℝ)) /
          ((totient e : ℝ) * G z) := by
    refine sum_comm' (fun d e => ?_)
    simp only [mem_filter, mem_divisors]
    constructor
    · rintro ⟨⟨_, had⟩, heD, hde⟩
      have he_ne : e ≠ 0 := by
        have := (mem_D_iff.mp heD).1
        omega
      exact ⟨⟨⟨hde, he_ne⟩, had⟩, heD, dvd_trans had hde⟩
    · rintro ⟨⟨⟨hde, _⟩, had⟩, heD, _⟩
      exact ⟨⟨D_dvd_closed heD hde, had⟩, heD, hde⟩
  rw [hswap]
  have hstep2 :
      (∑ e ∈ (D z).filter (a ∣ ·), ∑ d ∈ e.divisors.filter (a ∣ ·),
        ((moebius (e / d) : ℝ) * (moebius e : ℝ)) /
          ((totient e : ℝ) * G z)) =
      ∑ e ∈ (D z).filter (a ∣ ·),
        if e = a then (moebius e : ℝ) / ((totient e : ℝ) * G z) else 0 := by
    refine sum_congr rfl fun e he => ?_
    rcases mem_filter.mp he with ⟨heD, hae⟩
    have he_ne : e ≠ 0 := by
      have := (mem_D_iff.mp heD).1
      omega
    have hfactor :
        (∑ d ∈ e.divisors.filter (a ∣ ·),
          ((moebius (e / d) : ℝ) * (moebius e : ℝ)) /
            ((totient e : ℝ) * G z)) =
        (∑ d ∈ e.divisors.filter (a ∣ ·), (moebius (e / d) : ℝ)) *
          ((moebius e : ℝ) / ((totient e : ℝ) * G z)) := by
      rw [sum_mul]
      refine sum_congr rfl fun d _ => ?_
      ring
    rw [hfactor]
    have hbij :
        (∑ d ∈ e.divisors.filter (a ∣ ·), (moebius (e / d) : ℝ)) =
        ∑ r ∈ (e / a).divisors, (moebius r : ℝ) := by
      refine sum_bij (fun d _ => e / d) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro d hd
        simp only [mem_filter, mem_divisors] at hd ⊢
        rcases hd with ⟨⟨hde, _⟩, had⟩
        have hq_ne : e / a ≠ 0 := by
          intro h0
          have hmul := Nat.mul_div_cancel' hae
          rw [h0, mul_zero] at hmul
          exact he_ne hmul.symm
        exact ⟨div_dvd_div_left hde had, hq_ne⟩
      · intro d₁ hd₁ d₂ hd₂ heq
        simp only [mem_filter, mem_divisors] at hd₁ hd₂
        have h1 : d₁ * (e / d₁) = e := Nat.mul_div_cancel' hd₁.1.1
        have h2 : d₂ * (e / d₂) = e := Nat.mul_div_cancel' hd₂.1.1
        have hq_pos : 0 < e / d₁ :=
          Nat.pos_of_ne_zero fun h0 => hd₁.1.2 (by rw [h0, mul_zero] at h1; exact h1.symm)
        rw [heq] at h1 hq_pos
        exact Nat.mul_right_cancel hq_pos (h1.trans h2.symm)
      · intro r hr
        simp only [mem_divisors] at hr
        rcases hr with ⟨⟨k, hk⟩, hq_ne⟩
        have he_eq : e = a * k * r := by
          calc e = a * (e / a) := (Nat.mul_div_cancel' hae).symm
            _ = a * (r * k) := by rw [hk]
            _ = a * k * r := by ring
        have hak_pos : 0 < a * k :=
          Nat.pos_of_ne_zero fun h0 => he_ne (by rw [h0, zero_mul] at he_eq; exact he_eq)
        refine ⟨a * k, ?_, ?_⟩
        · simp only [mem_filter, mem_divisors]
          exact ⟨⟨⟨r, he_eq⟩, he_ne⟩, dvd_mul_right a k⟩
        · rw [he_eq]
          exact Nat.mul_div_cancel_left r hak_pos
    rw [hbij, sum_div_moebius_eq (e / a)]
    have heq_iff : e / a = 1 ↔ e = a := by
      constructor
      · intro h1
        have hmul := Nat.mul_div_cancel' hae
        rw [h1, mul_one] at hmul
        exact hmul.symm
      · intro h1
        subst h1
        exact Nat.div_self ha_pos
    simp only [heq_iff]
    split_ifs <;> ring
  rw [hstep2, sum_ite_eq', if_pos (mem_filter.mpr ⟨ha, dvd_rfl⟩)]

lemma selberg_quadratic_form {z : ℕ} (hz : 1 ≤ z) :
    ∑ d₁ ∈ D z, ∑ d₂ ∈ D z, lam z d₁ * lam z d₂ / (Nat.lcm d₁ d₂ : ℝ) = (G z)⁻¹ := by
  have hGpos : 0 < G z := G_pos hz
  have hstep1 :
      (∑ d₁ ∈ D z, ∑ d₂ ∈ D z, lam z d₁ * lam z d₂ / (Nat.lcm d₁ d₂ : ℝ)) =
      ∑ d₁ ∈ D z, ∑ d₂ ∈ D z, ∑ a ∈ D z,
        if a ∣ d₁ ∧ a ∣ d₂ then
          (totient a : ℝ) * (lam z d₁ / (d₁ : ℝ)) * (lam z d₂ / (d₂ : ℝ))
        else 0 := by
    refine sum_congr rfl fun d₁ hd₁ => sum_congr rfl fun d₂ hd₂ => ?_
    have hd₁_pos : 0 < d₁ := by
      have := (mem_D_iff.mp hd₁).1
      omega
    have hd₂_pos : 0 < d₂ := by
      have := (mem_D_iff.mp hd₂).1
      omega
    have hd₁_r : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast hd₁_pos
    have hd₂_r : (0 : ℝ) < (d₂ : ℝ) := by exact_mod_cast hd₂_pos
    have hlcm_pos : (0 : ℝ) < (Nat.lcm d₁ d₂ : ℝ) := by
      exact_mod_cast lcm_pos hd₁_pos hd₂_pos
    have hgl : (Nat.gcd d₁ d₂ : ℝ) * (Nat.lcm d₁ d₂ : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm d₁ d₂
    have hinv : ((Nat.lcm d₁ d₂ : ℝ)⁻¹) = (Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) := by
      rw [eq_div_iff (mul_ne_zero hd₁_r.ne' hd₂_r.ne'), ← hgl]
      calc ((Nat.lcm d₁ d₂ : ℝ)⁻¹) * ((Nat.gcd d₁ d₂ : ℝ) * (Nat.lcm d₁ d₂ : ℝ))
          = (Nat.gcd d₁ d₂ : ℝ) * (((Nat.lcm d₁ d₂ : ℝ)⁻¹) * (Nat.lcm d₁ d₂ : ℝ)) := by ring
        _ = (Nat.gcd d₁ d₂ : ℝ) * 1 := by rw [inv_mul_cancel₀ hlcm_pos.ne']
        _ = (Nat.gcd d₁ d₂ : ℝ) := mul_one _
    have hgcd_ne : Nat.gcd d₁ d₂ ≠ 0 := fun h0 =>
      hd₁_pos.ne' (zero_dvd_iff.mp (h0 ▸ Nat.gcd_dvd_left d₁ d₂))
    have hgcd_sum :
        (Nat.gcd d₁ d₂ : ℝ) =
          ∑ a ∈ D z, if a ∣ d₁ ∧ a ∣ d₂ then (totient a : ℝ) else 0 := by
      rw [← sum_filter]
      have hset : (D z).filter (fun a => a ∣ d₁ ∧ a ∣ d₂) = (Nat.gcd d₁ d₂).divisors := by
        ext a
        simp only [mem_filter, mem_divisors, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨_, h1, h2⟩
          exact ⟨⟨h1, h2⟩, hgcd_ne⟩
        · rintro ⟨⟨h1, h2⟩, _⟩
          exact ⟨D_dvd_closed hd₁ h1, h1, h2⟩
      rw [hset, ← cast_sum, sum_totient]
    have hrew :
        lam z d₁ * lam z d₂ / (Nat.lcm d₁ d₂ : ℝ) =
          (Nat.gcd d₁ d₂ : ℝ) * ((lam z d₁ / (d₁ : ℝ)) * (lam z d₂ / (d₂ : ℝ))) := by
      rw [div_eq_mul_inv, hinv]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [hrew, hgcd_sum, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  rw [hstep1]
  have hswap1 :
      (∑ d₁ ∈ D z, ∑ d₂ ∈ D z, ∑ a ∈ D z,
        if a ∣ d₁ ∧ a ∣ d₂ then
          (totient a : ℝ) * (lam z d₁ / (d₁ : ℝ)) * (lam z d₂ / (d₂ : ℝ))
        else 0) =
      ∑ d₁ ∈ D z, ∑ a ∈ D z, ∑ d₂ ∈ D z,
        if a ∣ d₁ ∧ a ∣ d₂ then
          (totient a : ℝ) * (lam z d₁ / (d₁ : ℝ)) * (lam z d₂ / (d₂ : ℝ))
        else 0 := by
    refine sum_congr rfl fun d₁ _ => sum_comm
  rw [hswap1, sum_comm]
  have hstep2 :
      (∑ a ∈ D z, ∑ d₁ ∈ D z, ∑ d₂ ∈ D z,
        if a ∣ d₁ ∧ a ∣ d₂ then
          (totient a : ℝ) * (lam z d₁ / (d₁ : ℝ)) * (lam z d₂ / (d₂ : ℝ))
        else 0) =
      ∑ a ∈ D z, ((totient a : ℝ)⁻¹) * ((G z) ^ 2)⁻¹ := by
    refine sum_congr rfl fun a ha => ?_
    have hinner :
        (∑ d₁ ∈ D z, ∑ d₂ ∈ D z,
          if a ∣ d₁ ∧ a ∣ d₂ then
            (totient a : ℝ) * (lam z d₁ / (d₁ : ℝ)) * (lam z d₂ / (d₂ : ℝ))
          else 0) =
        (totient a : ℝ) *
          (∑ d₁ ∈ (D z).filter (a ∣ ·), lam z d₁ / (d₁ : ℝ)) *
          (∑ d₂ ∈ (D z).filter (a ∣ ·), lam z d₂ / (d₂ : ℝ)) := by
      conv_rhs => rw [sum_filter, mul_assoc, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun d₁ _ => ?_
      conv_rhs => rw [mul_sum]
      refine sum_congr rfl fun d₂ _ => ?_
      by_cases h1 : a ∣ d₁ <;> by_cases h2 : a ∣ d₂ <;> simp [h1, h2] <;> ring
    rw [hinner, selberg_linear_inversion ha]
    have ha_pos : 0 < a := by
      have := (mem_D_iff.mp ha).1
      omega
    have hφ_pos : (0 : ℝ) < (totient a : ℝ) := by
      exact_mod_cast totient_pos.mpr ha_pos
    have ha_sf : Squarefree a := (mem_D_iff.mp ha).2.2.1
    have hμ_int : moebius a ^ 2 = 1 :=
      moebius_sq_eq_one_of_squarefree ha_sf
    have hμ_real : (moebius a : ℝ) ^ 2 = 1 := by
      exact_mod_cast hμ_int
    have hmul_cancel : (totient a : ℝ) * ((totient a : ℝ)⁻¹) = 1 :=
      mul_inv_cancel₀ hφ_pos.ne'
    calc (totient a : ℝ) *
            ((moebius a : ℝ) / ((totient a : ℝ) * G z)) *
            ((moebius a : ℝ) / ((totient a : ℝ) * G z))
        = ((totient a : ℝ) * ((totient a : ℝ)⁻¹)) *
            ((moebius a : ℝ) ^ 2) *
            (((totient a : ℝ)⁻¹) * ((G z) ^ 2)⁻¹) := by
            simp only [div_eq_mul_inv, mul_inv_rev, sq]
            ring
      _ = 1 * 1 * (((totient a : ℝ)⁻¹) * ((G z) ^ 2)⁻¹) := by
            rw [hmul_cancel, hμ_real]
      _ = ((totient a : ℝ)⁻¹) * ((G z) ^ 2)⁻¹ := by ring
  rw [hstep2, ← sum_mul]
  change G z * ((G z) ^ 2)⁻¹ = (G z)⁻¹
  calc G z * ((G z) ^ 2)⁻¹
      = (G z * (G z)⁻¹) * (G z)⁻¹ := by
        simp only [sq, mul_inv_rev]
        ring
    _ = 1 * (G z)⁻¹ := by rw [mul_inv_cancel₀ hGpos.ne']
    _ = (G z)⁻¹ := one_mul _

lemma div_totient_eq_sum_inv_totient :
    ∀ d : ℕ, Squarefree d →
      (d : ℝ) / (totient d : ℝ) = ∑ a ∈ d.divisors, ((totient a : ℝ)⁻¹) := by
  intro d
  induction d using recOnPosPrimePosCoprime with
  | zero =>
    intro hsf
    exact absurd hsf not_squarefree_zero
  | one =>
    intro _
    simp
  | prime_pow p k hp hk =>
    intro hsf
    have hk1 : k = 1 := by
      by_contra hne
      have h2 : 2 ≤ k := by omega
      have hp2 : p * p ∣ p ^ k := by
        rw [← sq]
        exact pow_dvd_pow p h2
      exact hp.not_isUnit (hsf p hp2)
    subst hk1
    rw [pow_one, hp.divisors, sum_pair hp.ne_one.symm, totient_one,
      totient_prime hp]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [cast_sub hp.one_le, cast_one]
    rw [hcast, cast_one, inv_one, ← one_div, eq_comm]
    calc (1 : ℝ) + 1 / ((p : ℝ) - 1)
        = ((p : ℝ) - 1) / ((p : ℝ) - 1) + 1 / ((p : ℝ) - 1) := by rw [div_self hp1_ne]
      _ = (((p : ℝ) - 1) + 1) / ((p : ℝ) - 1) := (add_div _ _ _).symm
      _ = (p : ℝ) / ((p : ℝ) - 1) := by ring
  | coprime a b ha hb hab iha ihb =>
    intro hsf
    have hsf_a : Squarefree a := Squarefree.squarefree_of_dvd (dvd_mul_right a b) hsf
    have hsf_b : Squarefree b := Squarefree.squarefree_of_dvd (dvd_mul_left b a) hsf
    have ha_eq := iha hsf_a
    have hb_eq := ihb hsf_b
    rw [totient_mul hab, cast_mul, cast_mul, mul_div_mul_comm, ha_eq, hb_eq,
      sum_mul_sum, ← sum_product']
    refine sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_product, mem_divisors] at hp ⊢
      exact ⟨mul_dvd_mul hp.1.1 hp.2.1, Nat.mul_ne_zero hp.1.2 hp.2.2⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [mem_product, mem_divisors] at hp₁ hp₂
      have hp₁_cop : p₁.2.Coprime a := hab.symm.coprime_dvd_left hp₁.2.1
      have hp₂_cop : p₂.2.Coprime a := hab.symm.coprime_dvd_left hp₂.2.1
      have h1 : p₁.1 = (p₁.1 * p₁.2).gcd a := by
        rw [mul_comm, gcd_mul_of_coprime_of_dvd hp₁_cop hp₁.1.1]
      have h2 : p₂.1 = (p₂.1 * p₂.2).gcd a := by
        rw [mul_comm, gcd_mul_of_coprime_of_dvd hp₂_cop hp₂.1.1]
      have hfst : p₁.1 = p₂.1 := by rw [h1, h2, heq]
      have hp₁_pos : 0 < p₁.1 :=
        pos_of_dvd_of_pos hp₁.1.1 (by omega : 0 < a)
      have hsnd : p₁.2 = p₂.2 := Nat.mul_left_cancel hp₁_pos (by rw [← hfst] at heq; exact heq)
      exact Prod.ext hfst hsnd
    · intro c hc
      simp only [mem_divisors] at hc
      refine ⟨(c.gcd a, c.gcd b), ?_, ?_⟩
      · simp only [mem_product, mem_divisors]
        exact ⟨⟨Nat.gcd_dvd_right c a, by omega⟩, ⟨Nat.gcd_dvd_right c b, by omega⟩⟩
      · exact (gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hab).mpr hc.1
    · intro p hp
      simp only [mem_product, mem_divisors] at hp
      have hcop : p.1.Coprime p.2 :=
        (hab.coprime_dvd_left hp.1.1).coprime_dvd_right hp.2.1
      rw [totient_mul hcop, cast_mul, mul_inv_rev, mul_comm]

lemma abs_lam_le_one {z d : ℕ} (hz : 1 ≤ z) (hd : d ∈ D z) : |lam z d| ≤ 1 := by
  have hGpos : 0 < G z := G_pos hz
  rcases mem_D_iff.mp hd with ⟨hd1, _, hd_sf, _⟩
  have hd_pos : 0 < d := by omega
  have hφd_pos : (0 : ℝ) < (totient d : ℝ) := by
    exact_mod_cast totient_pos.mpr hd_pos
  have hlam_eq :
      lam z d =
        (moebius d : ℝ) * (G z)⁻¹ * ((d : ℝ) / (totient d : ℝ)) *
          ∑ e ∈ (D z).filter (d ∣ ·), ((totient (e / d) : ℝ)⁻¹) := by
    unfold lam
    have hsum :
        (∑ e ∈ (D z).filter (d ∣ ·),
          ((moebius (e / d) : ℝ) * (moebius e : ℝ)) /
            ((totient e : ℝ) * G z)) =
        ∑ e ∈ (D z).filter (d ∣ ·),
          ((moebius d : ℝ) / ((totient d : ℝ) * G z)) *
            ((totient (e / d) : ℝ)⁻¹) := by
      refine sum_congr rfl fun e he => ?_
      rcases mem_filter.mp he with ⟨heD, hde⟩
      have he_sf : Squarefree e := (mem_D_iff.mp heD).2.2.1
      have hmul_eq : d * (e / d) = e := Nat.mul_div_cancel' hde
      have hcop : d.Coprime (e / d) := coprime_of_squarefree_mul (by rwa [hmul_eq])
      have hq_sf : Squarefree (e / d) :=
        Squarefree.squarefree_of_dvd ⟨d, by rw [mul_comm, hmul_eq]⟩ he_sf
      have hμe :
          moebius e =
            moebius d * moebius (e / d) := by
        conv_lhs => rw [← hmul_eq]
        exact isMultiplicative_moebius.map_mul_of_coprime hcop
      have hμq_sq : moebius (e / d) ^ 2 = 1 :=
        moebius_sq_eq_one_of_squarefree hq_sf
      have hμ_prod_int :
          moebius (e / d) * moebius e =
            moebius d := by
        rw [hμe]
        calc moebius (e / d) *
                (moebius d * moebius (e / d))
            = moebius d * moebius (e / d) ^ 2 := by ring
          _ = moebius d * 1 := by rw [hμq_sq]
          _ = moebius d := mul_one _
      have hμ_prod :
          (moebius (e / d) : ℝ) * (moebius e : ℝ) =
            (moebius d : ℝ) := by
        exact_mod_cast hμ_prod_int
      have hφe : totient e = totient d * totient (e / d) := by
        conv_lhs => rw [← hmul_eq]
        exact totient_mul hcop
      rw [hμ_prod, hφe, cast_mul]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [hsum, ← mul_sum]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hμ_abs : |(moebius d : ℝ)| = 1 := by
    exact_mod_cast abs_moebius_eq_one_of_squarefree hd_sf
  have hprod_nonneg :
      0 ≤ ((d : ℝ) / (totient d : ℝ)) *
        ∑ e ∈ (D z).filter (d ∣ ·), ((totient (e / d) : ℝ)⁻¹) := by
    refine mul_nonneg (by positivity) (sum_nonneg fun e _ => by positivity)
  have habs_eq :
      |lam z d| =
        (G z)⁻¹ * (((d : ℝ) / (totient d : ℝ)) *
          ∑ e ∈ (D z).filter (d ∣ ·), ((totient (e / d) : ℝ)⁻¹)) := by
    rw [hlam_eq, mul_assoc ((moebius d : ℝ) * (G z)⁻¹), abs_mul, abs_mul,
      hμ_abs, one_mul, abs_of_pos (inv_pos.mpr hGpos), abs_of_nonneg hprod_nonneg]
  rw [habs_eq, div_totient_eq_sum_inv_totient d hd_sf, sum_mul_sum, ← sum_product']
  set S : Finset (ℕ × ℕ) := d.divisors ×ˢ ((D z).filter (d ∣ ·))
  set f : ℕ × ℕ → ℕ := fun p => p.1 * (p.2 / d)
  have hS_sub : S.image f ⊆ D z := by
    intro k hk
    rcases mem_image.mp hk with ⟨⟨a, e⟩, hp, rfl⟩
    simp only [S, mem_product, mem_divisors, mem_filter] at hp
    rcases hp with ⟨⟨had, _⟩, heD, hde⟩
    have hdvd : a * (e / d) ∣ e := by
      calc a * (e / d) ∣ d * (e / d) := mul_dvd_mul_right had (e / d)
        _ = e := Nat.mul_div_cancel' hde
    exact D_dvd_closed heD hdvd
  have hS_inj : Set.InjOn f S := by
    rintro ⟨a₁, e₁⟩ hp₁ ⟨a₂, e₂⟩ hp₂ heq
    simp only [S, mem_coe, mem_product, mem_divisors, mem_filter] at hp₁ hp₂
    rcases hp₁ with ⟨⟨ha₁d, _⟩, he₁D, hde₁⟩
    rcases hp₂ with ⟨⟨ha₂d, _⟩, he₂D, hde₂⟩
    have hcop₁ : (e₁ / d).Coprime d :=
      (coprime_of_squarefree_mul (by
        rw [Nat.mul_div_cancel' hde₁]
        exact (mem_D_iff.mp he₁D).2.2.1)).symm
    have hcop₂ : (e₂ / d).Coprime d :=
      (coprime_of_squarefree_mul (by
        rw [Nat.mul_div_cancel' hde₂]
        exact (mem_D_iff.mp he₂D).2.2.1)).symm
    have h1 : a₁ = (a₁ * (e₁ / d)).gcd d := by
      rw [mul_comm, gcd_mul_of_coprime_of_dvd hcop₁ ha₁d]
    have h2 : a₂ = (a₂ * (e₂ / d)).gcd d := by
      rw [mul_comm, gcd_mul_of_coprime_of_dvd hcop₂ ha₂d]
    have ha_eq : a₁ = a₂ := by
      have heq' : a₁ * (e₁ / d) = a₂ * (e₂ / d) := heq
      rw [h1, h2, heq']
    have ha₁_pos : 0 < a₁ := pos_of_dvd_of_pos ha₁d hd_pos
    have hq_eq : e₁ / d = e₂ / d := by
      have heq' : a₁ * (e₁ / d) = a₁ * (e₂ / d) := by
        simpa [f, ha_eq] using heq
      exact Nat.mul_left_cancel ha₁_pos heq'
    have he_eq : e₁ = e₂ := by
      calc e₁ = d * (e₁ / d) := (Nat.mul_div_cancel' hde₁).symm
        _ = d * (e₂ / d) := by rw [hq_eq]
        _ = e₂ := Nat.mul_div_cancel' hde₂
    exact Prod.ext ha_eq he_eq
  have hsum_le :
      (∑ p ∈ S, ((totient p.1 : ℝ)⁻¹) * ((totient (p.2 / d) : ℝ)⁻¹)) ≤ G z := by
    have hcongr :
        (∑ p ∈ S, ((totient p.1 : ℝ)⁻¹) * ((totient (p.2 / d) : ℝ)⁻¹)) =
        ∑ p ∈ S, ((totient (f p) : ℝ)⁻¹) := by
      refine sum_congr rfl fun p hp => ?_
      simp only [S, mem_product, mem_divisors, mem_filter] at hp
      rcases hp with ⟨⟨hap, _⟩, heD, hde⟩
      have hcop_d : d.Coprime (p.2 / d) :=
        coprime_of_squarefree_mul (by
          rw [Nat.mul_div_cancel' hde]
          exact (mem_D_iff.mp heD).2.2.1)
      have hcop : p.1.Coprime (p.2 / d) := hcop_d.coprime_dvd_left hap
      simp only [f]
      rw [totient_mul hcop, cast_mul, mul_inv_rev, mul_comm]
    have himg :
        ∑ k ∈ S.image f, ((totient k : ℝ)⁻¹) = ∑ p ∈ S, ((totient (f p) : ℝ)⁻¹) :=
      sum_image hS_inj
    rw [hcongr, ← himg]
    exact sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => by positivity)
  calc (G z)⁻¹ * ∑ p ∈ S, ((totient p.1 : ℝ)⁻¹) * ((totient (p.2 / d) : ℝ)⁻¹)
      ≤ (G z)⁻¹ * G z := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hGpos.le)
    _ = 1 := inv_mul_cancel₀ hGpos.ne'

lemma card_multiples_Icc (N L : ℕ) (hL : 0 < L) :
    ((Icc 1 N).filter (L ∣ ·)).card = N / L := by
  have hcard : (Icc 1 (N / L)).card = ((Icc 1 N).filter (L ∣ ·)).card := by
    refine card_bij (fun k _ => k * L) ?_ ?_ ?_
    · intro k hk
      simp only [mem_Icc, mem_filter] at hk ⊢
      refine ⟨⟨?_, ?_⟩, dvd_mul_left L k⟩
      · exact Nat.mul_pos (by omega) hL
      · calc k * L ≤ (N / L) * L := mul_le_mul_right L hk.2
          _ ≤ N := div_mul_le_self N L
    · intro k₁ _ k₂ _ heq
      exact Nat.mul_right_cancel hL heq
    · intro m hm
      simp only [mem_filter, mem_Icc] at hm
      rcases hm with ⟨⟨hm1, hmN⟩, hLm⟩
      refine ⟨m / L, ?_, Nat.div_mul_cancel hLm⟩
      simp only [mem_Icc]
      constructor
      · exact div_pos (le_of_dvd (by omega) hLm) hL
      · exact (le_div_iff_mul_le hL).mpr (by rw [Nat.div_mul_cancel hLm]; exact hmN)
  rw [← hcard, card_Icc, Nat.add_sub_cancel]

lemma selberg_sieve_upper_bound {N z : ℕ} (hz : 1 ≤ z) :
    (((Icc 1 N).filter (fun m => ∀ p ∈ m.primeFactors, p % 4 ≠ 3)).card : ℝ) ≤
      (N : ℝ) / G z + (z : ℝ) ^ 2 := by
  set A : Finset ℕ := (Icc 1 N).filter (fun m => ∀ p ∈ m.primeFactors, p % 4 ≠ 3)
  have hone_on_A : ∀ m ∈ A, (∑ d ∈ (D z).filter (· ∣ m), lam z d) ^ 2 = 1 := by
    intro m hm
    rcases mem_filter.mp hm with ⟨hmI, hm_pf⟩
    have hm1 : 1 ≤ m := (mem_Icc.mp hmI).1
    have hfilt : (D z).filter (· ∣ m) = {1} := by
      ext d
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hdD, hdm⟩
        by_contra hd_ne
        rcases exists_prime_and_dvd hd_ne with ⟨p, hp, hpd⟩
        have hd_ne0 : d ≠ 0 := by
          have := (mem_D_iff.mp hdD).1
          omega
        have hpD : p ∈ d.primeFactors := hp.mem_primeFactors hpd hd_ne0
        have hp3 : p % 4 = 3 := (mem_D_iff.mp hdD).2.2.2 p hpD
        have hpm : p ∈ m.primeFactors := primeFactors_mono hdm (by omega) hpD
        exact hm_pf p hpm hp3
      · rintro rfl
        exact ⟨one_mem_D hz, one_dvd m⟩
    rw [hfilt, sum_singleton, lam_one hz, one_pow]
  have hA_le :
      (A.card : ℝ) ≤
        ∑ m ∈ Icc 1 N, (∑ d ∈ (D z).filter (· ∣ m), lam z d) ^ 2 := by
    calc (A.card : ℝ)
        = ∑ _m ∈ A, (1 : ℝ) := by simp
      _ = ∑ m ∈ A, (∑ d ∈ (D z).filter (· ∣ m), lam z d) ^ 2 :=
          sum_congr rfl fun m hm => (hone_on_A m hm).symm
      _ ≤ ∑ m ∈ Icc 1 N, (∑ d ∈ (D z).filter (· ∣ m), lam z d) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun _ _ _ => sq_nonneg _)
  have hexpand :
      (∑ m ∈ Icc 1 N, (∑ d ∈ (D z).filter (· ∣ m), lam z d) ^ 2) =
      ∑ d₁ ∈ D z, ∑ d₂ ∈ D z,
        ((N / Nat.lcm d₁ d₂ : ℕ) : ℝ) * (lam z d₁ * lam z d₂) := by
    have h1 :
        (∑ m ∈ Icc 1 N, (∑ d ∈ (D z).filter (· ∣ m), lam z d) ^ 2) =
        ∑ m ∈ Icc 1 N, ∑ d₁ ∈ D z, ∑ d₂ ∈ D z,
          if Nat.lcm d₁ d₂ ∣ m then lam z d₁ * lam z d₂ else 0 := by
      refine sum_congr rfl fun m _ => ?_
      rw [sq, sum_filter, sum_mul_sum]
      refine sum_congr rfl fun d₁ _ => sum_congr rfl fun d₂ _ => ?_
      by_cases h1 : d₁ ∣ m <;> by_cases h2 : d₂ ∣ m <;> simp [Nat.lcm_dvd_iff, h1, h2]
    rw [h1, sum_comm]
    refine sum_congr rfl fun d₁ hd₁ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun d₂ hd₂ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hd₁_pos : 0 < d₁ := by
      have := (mem_D_iff.mp hd₁).1
      omega
    have hd₂_pos : 0 < d₂ := by
      have := (mem_D_iff.mp hd₂).1
      omega
    rw [card_multiples_Icc N (Nat.lcm d₁ d₂) (lcm_pos hd₁_pos hd₂_pos)]
  have hsplit :
      (∑ d₁ ∈ D z, ∑ d₂ ∈ D z, ((N / Nat.lcm d₁ d₂ : ℕ) : ℝ) * (lam z d₁ * lam z d₂)) =
        (N : ℝ) / G z +
          ∑ d₁ ∈ D z, ∑ d₂ ∈ D z,
            (((N / Nat.lcm d₁ d₂ : ℕ) : ℝ) - (N : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) *
              (lam z d₁ * lam z d₂) := by
    have hadd :
        (∑ d₁ ∈ D z, ∑ d₂ ∈ D z, ((N / Nat.lcm d₁ d₂ : ℕ) : ℝ) * (lam z d₁ * lam z d₂)) =
        (∑ d₁ ∈ D z, ∑ d₂ ∈ D z, (N : ℝ) * (lam z d₁ * lam z d₂ / (Nat.lcm d₁ d₂ : ℝ))) +
          ∑ d₁ ∈ D z, ∑ d₂ ∈ D z,
            (((N / Nat.lcm d₁ d₂ : ℕ) : ℝ) - (N : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) *
              (lam z d₁ * lam z d₂) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun d₁ _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun d₂ _ => ?_
      ring
    rw [hadd]
    congr 1
    have hpull :
        (∑ d₁ ∈ D z, ∑ d₂ ∈ D z, (N : ℝ) * (lam z d₁ * lam z d₂ / (Nat.lcm d₁ d₂ : ℝ))) =
        (N : ℝ) * ∑ d₁ ∈ D z, ∑ d₂ ∈ D z, lam z d₁ * lam z d₂ / (Nat.lcm d₁ d₂ : ℝ) := by
      rw [mul_sum]
      refine sum_congr rfl fun d₁ _ => ?_
      rw [mul_sum]
    rw [hpull, selberg_quadratic_form hz, div_eq_mul_inv]
  have herr :
      (∑ d₁ ∈ D z, ∑ d₂ ∈ D z,
        (((N / Nat.lcm d₁ d₂ : ℕ) : ℝ) - (N : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) *
          (lam z d₁ * lam z d₂)) ≤ (z : ℝ) ^ 2 := by
    have hterm :
        ∀ d₁ ∈ D z, ∀ d₂ ∈ D z,
          (((N / Nat.lcm d₁ d₂ : ℕ) : ℝ) - (N : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) *
            (lam z d₁ * lam z d₂) ≤ 1 := by
      intro d₁ hd₁ d₂ hd₂
      have hd₁_pos : 0 < d₁ := by
        have := (mem_D_iff.mp hd₁).1
        omega
      have hd₂_pos : 0 < d₂ := by
        have := (mem_D_iff.mp hd₂).1
        omega
      set L := Nat.lcm d₁ d₂
      have hL_pos : 0 < L := lcm_pos hd₁_pos hd₂_pos
      have hL_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
      have hle_N : N / L * L ≤ N := div_mul_le_self N L
      have hmod : N % L < L := mod_lt N hL_pos
      have hdm : L * (N / L) + N % L = N := div_add_mod N L
      have hN_lt : N < (N / L + 1) * L := by
        rw [add_mul, one_mul, mul_comm (N / L) L]
        omega
      have hle_Nr : ((N / L : ℕ) : ℝ) * (L : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle_N
      have hN_ltr : (N : ℝ) < (((N / L : ℕ) : ℝ) + 1) * (L : ℝ) := by exact_mod_cast hN_lt
      have hq_le : ((N / L : ℕ) : ℝ) ≤ (N : ℝ) / (L : ℝ) := (le_div_iff₀ hL_r).mpr hle_Nr
      have hq_gt : (N : ℝ) / (L : ℝ) < ((N / L : ℕ) : ℝ) + 1 := (div_lt_iff₀ hL_r).mpr hN_ltr
      have hfrac_abs : |((N / L : ℕ) : ℝ) - (N : ℝ) / (L : ℝ)| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      have h1 := abs_lam_le_one hz hd₁
      have h2 := abs_lam_le_one hz hd₂
      have hprod_abs : |lam z d₁ * lam z d₂| ≤ 1 := by
        rw [abs_mul]
        calc |lam z d₁| * |lam z d₂| ≤ 1 * 1 :=
              mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      calc (((N / L : ℕ) : ℝ) - (N : ℝ) / (L : ℝ)) * (lam z d₁ * lam z d₂)
          ≤ |(((N / L : ℕ) : ℝ) - (N : ℝ) / (L : ℝ)) * (lam z d₁ * lam z d₂)| := le_abs_self _
        _ = |((N / L : ℕ) : ℝ) - (N : ℝ) / (L : ℝ)| * |lam z d₁ * lam z d₂| := abs_mul _ _
        _ ≤ 1 * 1 := mul_le_mul hfrac_abs hprod_abs (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hsum1 :
        (∑ d₁ ∈ D z, ∑ d₂ ∈ D z,
          (((N / Nat.lcm d₁ d₂ : ℕ) : ℝ) - (N : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) *
            (lam z d₁ * lam z d₂)) ≤
        ∑ _d₁ ∈ D z, ∑ _d₂ ∈ D z, (1 : ℝ) :=
      sum_le_sum fun d₁ hd₁ => sum_le_sum fun d₂ hd₂ => hterm d₁ hd₁ d₂ hd₂
    have hcard_le : ((D z).card : ℝ) ≤ (z : ℝ) := by exact_mod_cast D_card_le z
    calc (∑ d₁ ∈ D z, ∑ d₂ ∈ D z,
            (((N / Nat.lcm d₁ d₂ : ℕ) : ℝ) - (N : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) *
              (lam z d₁ * lam z d₂))
        ≤ ∑ _d₁ ∈ D z, ∑ _d₂ ∈ D z, (1 : ℝ) := hsum1
      _ = ((D z).card : ℝ) * ((D z).card : ℝ) := by simp
      _ ≤ (z : ℝ) * (z : ℝ) := mul_le_mul hcard_le hcard_le (cast_nonneg _) (cast_nonneg _)
      _ = (z : ℝ) ^ 2 := (sq (z : ℝ)).symm
  calc (A.card : ℝ)
      ≤ ∑ m ∈ Icc 1 N, (∑ d ∈ (D z).filter (· ∣ m), lam z d) ^ 2 := hA_le
    _ = ∑ d₁ ∈ D z, ∑ d₂ ∈ D z,
          ((N / Nat.lcm d₁ d₂ : ℕ) : ℝ) * (lam z d₁ * lam z d₂) := hexpand
    _ = (N : ℝ) / G z +
          ∑ d₁ ∈ D z, ∑ d₂ ∈ D z,
            (((N / Nat.lcm d₁ d₂ : ℕ) : ℝ) - (N : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) *
              (lam z d₁ * lam z d₂) := hsplit
    _ ≤ (N : ℝ) / G z + (z : ℝ) ^ 2 := add_le_add_right herr _

/- ### Section 4: Telescoping sums and sum-of-two-squares upper bound -/

lemma sum_inv_sq_tail_le_sub (K M : ℕ) (hK : 1 ≤ K) (hKM : K ≤ M) :
    ∑ s ∈ Icc (K + 1) M, (1 : ℝ) / (s : ℝ) ^ 2 ≤ (1 : ℝ) / (K : ℝ) - (1 : ℝ) / (M : ℝ) := by
  induction M, hKM using le_induction with
  | base =>
    rw [Icc_eq_empty_of_lt (by omega : K < K + 1), sum_empty, sub_self]
  | succ m hm ih =>
    rw [sum_Icc_succ_top (by omega : K + 1 ≤ m + 1)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hstep :
        (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤
          (1 : ℝ) / (m : ℝ) - (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ hm_pos.ne' (by linarith : (m : ℝ) + 1 ≠ 0)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hnum : (1 : ℝ) * ((m : ℝ) + 1) - (m : ℝ) * 1 = 1 := by ring
      rw [hnum, one_mul, one_mul]
      nlinarith
    linarith

lemma sum_inv_sq_tail_le (K M : ℕ) (hK : 1 ≤ K) :
    ∑ s ∈ Icc (K + 1) M, (1 : ℝ) / (s : ℝ) ^ 2 ≤ (1 : ℝ) / (K : ℝ) := by
  by_cases hKM : K ≤ M
  · have h := sum_inv_sq_tail_le_sub K M hK hKM
    have hnonneg : (0 : ℝ) ≤ (1 : ℝ) / (M : ℝ) := by positivity
    linarith
  · rw [Icc_eq_empty_of_lt (by omega : M < K + 1), sum_empty]
    positivity

lemma sum_inv_sq_le_two (M : ℕ) :
    ∑ s ∈ Icc 1 M, (1 : ℝ) / (s : ℝ) ^ 2 ≤ 2 := by
  by_cases hM : M = 0
  · subst hM
    rw [Icc_eq_empty_of_lt (by omega : 0 < 1), sum_empty]
    norm_num
  · have hM1 : 1 ≤ M := by omega
    have hsplit : Icc 1 M = insert 1 (Icc 2 M) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    have hnotmem : (1 : ℕ) ∉ Icc 2 M := by
      simp only [mem_Icc]
      omega
    rw [hsplit, sum_insert hnotmem]
    have htail := sum_inv_sq_tail_le 1 M le_rfl
    norm_num at htail ⊢
    linarith

lemma no_three_mod_four_card_le
    (hG : ∀ {z : ℕ}, (40 : ℝ) ≤ log (z : ℝ) →
      (1 / 20 : ℝ) * sqrt (log (z : ℝ)) ≤ G z)
    {Y : ℝ} (hY : exp 200 ≤ Y) :
    (((Icc 1 (floor Y)).filter (fun m => ∀ p ∈ m.primeFactors, p % 4 ≠ 3)).card : ℝ) ≤
      61 * Y / sqrt (log Y) := by
  have hY_pos : 0 < Y := lt_of_lt_of_le (exp_pos 200) hY
  have hlogY_ge : (200 : ℝ) ≤ log Y := (le_log_iff_exp_le hY_pos).mpr hY
  have hlogY_pos : 0 < log Y := by linarith
  have hexp1 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have hlog2_le : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  set N : ℕ := floor Y
  have hY_half_ge : exp 199 ≤ Y / 2 := by
    have h200 : exp 200 = exp 1 * exp 199 := by
      rw [← exp_add]
      congr 1
      norm_num
    have hexp199_pos : 0 < exp 199 := exp_pos 199
    nlinarith [hY, h200, hexp1]
  have hexp199_ge1 : (1 : ℝ) ≤ exp 199 := one_le_exp (by norm_num)
  have hN_ge_half : Y / 2 ≤ (N : ℝ) := by
    have hfl := sub_one_lt_floor Y
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN_le_Y : (N : ℝ) ≤ Y := floor_le hY_pos.le
  have hlogN_ge : log Y - 1 ≤ log (N : ℝ) := by
    calc log Y - 1
        ≤ log Y - log 2 := by linarith
      _ = log (Y / 2) := (log_div hY_pos.ne' (by norm_num)).symm
      _ ≤ log (N : ℝ) := log_le_log (by linarith) hN_ge_half
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / 4)
  have hR_pos : 0 < R := rpow_pos_of_pos hN_pos _
  have hlogR : log R = (1 / 4 : ℝ) * log (N : ℝ) := log_rpow hN_pos _
  have hlogR_ge : (49 : ℝ) ≤ log R := by linarith
  have hR_ge : exp 49 ≤ R := (le_log_iff_exp_le hR_pos).mp hlogR_ge
  have hR_half_ge : exp 48 ≤ R / 2 := by
    have h49 : exp 49 = exp 1 * exp 48 := by
      rw [← exp_add]
      congr 1
      norm_num
    have hexp48_pos : 0 < exp 48 := exp_pos 48
    nlinarith [hR_ge, h49, hexp1]
  have hexp48_ge1 : (1 : ℝ) ≤ exp 48 := one_le_exp (by norm_num)
  set z : ℕ := floor R
  have hz_ge_half : R / 2 ≤ (z : ℝ) := by
    have hfl := sub_one_lt_floor R
    linarith
  have hz_pos_r : (0 : ℝ) < (z : ℝ) := by linarith
  have hz1 : 1 ≤ z := by
    have : (1 : ℝ) ≤ (z : ℝ) := by linarith
    exact_mod_cast this
  have hlogz_ge : (1 / 4 : ℝ) * log Y - 5 / 4 ≤ log (z : ℝ) := by
    calc (1 / 4 : ℝ) * log Y - 5 / 4
        = (1 / 4 : ℝ) * (log Y - 1) - 1 := by ring
      _ ≤ log R - log 2 := by linarith
      _ = log (R / 2) := (log_div hR_pos.ne' (by norm_num)).symm
      _ ≤ log (z : ℝ) := log_le_log (by linarith) hz_ge_half
  have hlogz_40 : (40 : ℝ) ≤ log (z : ℝ) := by linarith
  have hlogz_ninth : (1 / 9 : ℝ) * log Y ≤ log (z : ℝ) := by linarith
  have hsqrt_z : (1 / 3 : ℝ) * sqrt (log Y) ≤ sqrt (log (z : ℝ)) := by
    have h9 : sqrt (1 / 9 : ℝ) = 1 / 3 := by
      rw [show (1 / 9 : ℝ) = (1 / 3 : ℝ) ^ 2 by norm_num, sqrt_sq (by norm_num)]
    calc (1 / 3 : ℝ) * sqrt (log Y)
        = sqrt (1 / 9 : ℝ) * sqrt (log Y) := by rw [h9]
      _ = sqrt ((1 / 9 : ℝ) * log Y) := (sqrt_mul (by norm_num) _).symm
      _ ≤ sqrt (log (z : ℝ)) := sqrt_le_sqrt hlogz_ninth
  have hG_lb : (1 / 60 : ℝ) * sqrt (log Y) ≤ G z := by
    have hGz := hG hlogz_40
    linarith
  have hsqrt_logY_pos : 0 < sqrt (log Y) := sqrt_pos.mpr hlogY_pos
  have hmain : (N : ℝ) / G z ≤ 60 * Y / sqrt (log Y) := by
    calc (N : ℝ) / G z
        ≤ Y / G z := div_le_div_of_nonneg_right hN_le_Y (G_pos hz1).le
      _ ≤ Y / ((1 / 60 : ℝ) * sqrt (log Y)) :=
          div_le_div_of_nonneg_left hY_pos.le (by positivity) hG_lb
      _ = 60 * Y / sqrt (log Y) := by
          simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, inv_one]
          ring
  have hz_le_R : (z : ℝ) ≤ R := floor_le hR_pos.le
  have hR_le_Y4 : R ≤ Y ^ ((1 : ℝ) / 4) :=
    rpow_le_rpow hN_pos.le hN_le_Y (by norm_num)
  have hz_sq_le : (z : ℝ) ^ 2 ≤ sqrt Y := by
    have hz_le_Y4 : (z : ℝ) ≤ Y ^ ((1 : ℝ) / 4) := hz_le_R.trans hR_le_Y4
    calc (z : ℝ) ^ 2
        ≤ (Y ^ ((1 : ℝ) / 4)) ^ 2 := by
          nlinarith [hz_pos_r, hz_le_Y4, rpow_nonneg hY_pos.le ((1 : ℝ) / 4)]
      _ = (Y ^ ((1 : ℝ) / 4)) ^ (2 : ℝ) := by
          simp
      _ = Y ^ ((1 : ℝ) / 4 * 2) := (rpow_mul hY_pos.le _ _).symm
      _ = Y ^ ((1 : ℝ) / 2) := by congr 1; norm_num
      _ = sqrt Y := (sqrt_eq_rpow Y).symm
  have herr : (z : ℝ) ^ 2 ≤ Y / sqrt (log Y) := by
    have hlogY_le_Y : log Y ≤ Y := by linarith [log_le_sub_one_of_pos hY_pos]
    have hsqrt_le : sqrt (log Y) ≤ sqrt Y := sqrt_le_sqrt hlogY_le_Y
    have hmul : sqrt Y * sqrt (log Y) ≤ Y := by
      calc sqrt Y * sqrt (log Y)
          ≤ sqrt Y * sqrt Y :=
            mul_le_mul_of_nonneg_left hsqrt_le (sqrt_nonneg Y)
        _ = Y := mul_self_sqrt hY_pos.le
    calc (z : ℝ) ^ 2
        ≤ sqrt Y := hz_sq_le
      _ ≤ Y / sqrt (log Y) := (le_div_iff₀ hsqrt_logY_pos).mpr hmul
  calc (((Icc 1 N).filter (fun m => ∀ p ∈ m.primeFactors, p % 4 ≠ 3)).card : ℝ)
      ≤ (N : ℝ) / G z + (z : ℝ) ^ 2 := selberg_sieve_upper_bound hz1
    _ ≤ 60 * Y / sqrt (log Y) + Y / sqrt (log Y) := add_le_add hmain herr
    _ = 61 * Y / sqrt (log Y) := by ring

lemma sum_two_sq_card_le
    (hG : ∀ {z : ℕ}, (40 : ℝ) ≤ log (z : ℝ) →
      (1 / 20 : ℝ) * sqrt (log (z : ℝ)) ≤ G z)
    {Y : ℝ} (hY : exp 400 ≤ Y) :
    (((Icc 1 (floor Y)).filter
      (fun m => ∃ A ≤ m, ∃ B ≤ m, m = A ^ 2 + B ^ 2)).card : ℝ) ≤
      245 * Y / sqrt (log Y) := by
  have hY_pos : 0 < Y := lt_of_lt_of_le (exp_pos 400) hY
  have hlogY_ge : (400 : ℝ) ≤ log Y := (le_log_iff_exp_le hY_pos).mpr hY
  have hlogY_pos : 0 < log Y := by linarith
  have hY_ge1 : (1 : ℝ) ≤ Y := le_trans (one_le_exp (by norm_num)) hY
  have hsqrt_logY_pos : 0 < sqrt (log Y) := sqrt_pos.mpr hlogY_pos
  set M_set : Finset ℕ :=
    (Icc 1 (floor Y)).filter (fun m => ∃ A ≤ m, ∃ B ≤ m, m = A ^ 2 + B ^ 2)
  set f_cnt : ℕ → ℕ := fun s =>
    ((Icc 1 (floor (Y / (s : ℝ) ^ 2))).filter
      (fun b => ∀ p ∈ b.primeFactors, p % 4 ≠ 3)).card
  have hM_card :
      M_set.card ≤ ∑ s ∈ Icc 1 (floor Y), f_cnt s := by
    set B : ℕ → Finset ℕ := fun s =>
      ((Icc 1 (floor (Y / (s : ℝ) ^ 2))).filter
        (fun b => ∀ p ∈ b.primeFactors, p % 4 ≠ 3)).image (fun b => s ^ 2 * b)
    have hsub : M_set ⊆ (Icc 1 (floor Y)).biUnion B := by
      intro m hm
      rcases mem_filter.mp hm with ⟨hmI, hsq⟩
      rcases mem_Icc.mp hmI with ⟨hm1, hmY⟩
      rcases hsq with ⟨A, _, B0, _, hm_ab⟩
      rcases sum_two_sq_factor (by omega : 0 < m) ⟨A, B0, hm_ab⟩ with
        ⟨s, b, hs, hb, hm_eq, hb_pf⟩
      rw [mem_biUnion]
      refine ⟨s, mem_Icc.mpr ⟨hs, ?_⟩, ?_⟩
      · have hs_le_m : s ≤ m := by
          rw [hm_eq]
          have h1 : s ≤ s ^ 2 := by nlinarith
          exact h1.trans (Nat.le_mul_of_pos_right (s ^ 2) hb)
        exact hs_le_m.trans hmY
      · rw [mem_image]
        refine ⟨b, mem_filter.mpr ⟨mem_Icc.mpr ⟨hb, ?_⟩, hb_pf⟩, hm_eq.symm⟩
        apply le_floor
        have hm_r : (m : ℝ) ≤ Y :=
          le_trans (by exact_mod_cast hmY) (floor_le hY_pos.le)
        have hsb_r : (s : ℝ) ^ 2 * (b : ℝ) ≤ Y := by
          have heq : (s : ℝ) ^ 2 * (b : ℝ) = (m : ℝ) := by exact_mod_cast hm_eq.symm
          linarith
        have hs2_pos : (0 : ℝ) < (s : ℝ) ^ 2 := by
          have : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
          positivity
        exact (le_div_iff₀ hs2_pos).mpr (by rw [mul_comm]; exact hsb_r)
    calc M_set.card
        ≤ ((Icc 1 (floor Y)).biUnion B).card := card_le_card hsub
      _ ≤ ∑ s ∈ Icc 1 (floor Y), (B s).card := card_biUnion_le
      _ ≤ ∑ s ∈ Icc 1 (floor Y), f_cnt s :=
          sum_le_sum fun s _ => card_image_le
  set K : ℕ := floor (Y ^ ((1 : ℝ) / 4))
  have hY4_ge1 : (1 : ℝ) ≤ Y ^ ((1 : ℝ) / 4) := one_le_rpow hY_ge1 (by norm_num)
  have hK1 : 1 ≤ K := (one_le_floor_iff _).mpr hY4_ge1
  have hY4_le_Y : Y ^ ((1 : ℝ) / 4) ≤ Y := by
    calc Y ^ ((1 : ℝ) / 4)
        ≤ Y ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hY_ge1 (by norm_num)
      _ = Y := rpow_one Y
  have hK_le : K ≤ floor Y := floor_mono hY4_le_Y
  have hIcc_split :
      Icc 1 (floor Y) = Icc 1 K ∪ Icc (K + 1) (floor Y) := by
    ext s
    simp only [mem_Icc, mem_union]
    omega
  have hIcc_disj : Disjoint (Icc 1 K) (Icc (K + 1) (floor Y)) := by
    rw [disjoint_left]
    intro s hs1 hs2
    simp only [mem_Icc] at hs1 hs2
    omega
  have hsum_split :
      (∑ s ∈ Icc 1 (floor Y), (f_cnt s : ℝ)) =
        (∑ s ∈ Icc 1 K, (f_cnt s : ℝ)) +
          (∑ s ∈ Icc (K + 1) (floor Y), (f_cnt s : ℝ)) := by
    rw [hIcc_split, sum_union hIcc_disj]
  have hsmall :
      (∑ s ∈ Icc 1 K, (f_cnt s : ℝ)) ≤ 244 * Y / sqrt (log Y) := by
    have hterm :
        ∀ s ∈ Icc 1 K,
          (f_cnt s : ℝ) ≤ (122 * Y / sqrt (log Y)) * ((1 : ℝ) / (s : ℝ) ^ 2) := by
      intro s hs
      rcases mem_Icc.mp hs with ⟨hs1, hsK⟩
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
      have hs_le_Y4 : (s : ℝ) ≤ Y ^ ((1 : ℝ) / 4) :=
        le_trans (by exact_mod_cast hsK) (floor_le (by positivity))
      have hs2_le : (s : ℝ) ^ 2 ≤ sqrt Y := by
        calc (s : ℝ) ^ 2
            ≤ (Y ^ ((1 : ℝ) / 4)) ^ 2 := by
              nlinarith [hs_pos, hs_le_Y4, rpow_nonneg hY_pos.le ((1 : ℝ) / 4)]
          _ = (Y ^ ((1 : ℝ) / 4)) ^ (2 : ℝ) := by
              simp
          _ = Y ^ ((1 : ℝ) / 4 * 2) := (rpow_mul hY_pos.le _ _).symm
          _ = Y ^ ((1 : ℝ) / 2) := by congr 1; norm_num
          _ = sqrt Y := (sqrt_eq_rpow Y).symm
      set Ys : ℝ := Y / (s : ℝ) ^ 2
      have hYs_ge : sqrt Y ≤ Ys := by
        calc sqrt Y
            = Y / sqrt Y := by
              rw [eq_div_iff (sqrt_pos.mpr hY_pos).ne', mul_self_sqrt hY_pos.le]
          _ ≤ Y / (s : ℝ) ^ 2 := div_le_div_of_nonneg_left hY_pos.le (by positivity) hs2_le
      have hYs_pos : 0 < Ys := lt_of_lt_of_le (sqrt_pos.mpr hY_pos) hYs_ge
      have hlogYs_ge : (1 / 2 : ℝ) * log Y ≤ log Ys := by
        calc (1 / 2 : ℝ) * log Y
            = log (Y ^ ((1 : ℝ) / 2)) := (log_rpow hY_pos _).symm
          _ = log (sqrt Y) := by rw [← sqrt_eq_rpow]
          _ ≤ log Ys := log_le_log (sqrt_pos.mpr hY_pos) hYs_ge
      have hYs_exp : exp 200 ≤ Ys :=
        (le_log_iff_exp_le hYs_pos).mp (by linarith)
      have hsqrt_Ys :
          (1 / 2 : ℝ) * sqrt (log Y) ≤ sqrt (log Ys) := by
        have h4 : sqrt (1 / 4 : ℝ) = 1 / 2 := by
          rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, sqrt_sq (by norm_num)]
        calc (1 / 2 : ℝ) * sqrt (log Y)
            = sqrt (1 / 4 : ℝ) * sqrt (log Y) := by rw [h4]
          _ = sqrt ((1 / 4 : ℝ) * log Y) := (sqrt_mul (by norm_num) _).symm
          _ ≤ sqrt (log Ys) := sqrt_le_sqrt (by linarith)
      have hbound := no_three_mod_four_card_le hG hYs_exp
      calc (f_cnt s : ℝ)
          ≤ 61 * Ys / sqrt (log Ys) := hbound
        _ ≤ 61 * Ys / ((1 / 2 : ℝ) * sqrt (log Y)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_Ys
        _ = (122 * Y / sqrt (log Y)) * ((1 : ℝ) / (s : ℝ) ^ 2) := by
            simp only [Ys, div_eq_mul_inv, mul_inv_rev, inv_inv, inv_one]
            ring
    calc (∑ s ∈ Icc 1 K, (f_cnt s : ℝ))
        ≤ ∑ s ∈ Icc 1 K,
            (122 * Y / sqrt (log Y)) * ((1 : ℝ) / (s : ℝ) ^ 2) :=
          sum_le_sum hterm
      _ = (122 * Y / sqrt (log Y)) *
            ∑ s ∈ Icc 1 K, (1 : ℝ) / (s : ℝ) ^ 2 := (mul_sum _ _ _).symm
      _ ≤ (122 * Y / sqrt (log Y)) * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_le_two K) (by positivity)
      _ = 244 * Y / sqrt (log Y) := by ring
  have hlarge :
      (∑ s ∈ Icc (K + 1) (floor Y), (f_cnt s : ℝ)) ≤ Y / sqrt (log Y) := by
    have htriv :
        ∀ s ∈ Icc (K + 1) (floor Y),
          (f_cnt s : ℝ) ≤ Y * ((1 : ℝ) / (s : ℝ) ^ 2) := by
      intro s _
      have hc : f_cnt s ≤ floor (Y / (s : ℝ) ^ 2) := by
        calc f_cnt s
            ≤ (Icc 1 (floor (Y / (s : ℝ) ^ 2))).card := card_filter_le _ _
          _ = floor (Y / (s : ℝ) ^ 2) + 1 - 1 := card_Icc 1 _
          _ = floor (Y / (s : ℝ) ^ 2) := by omega
      calc (f_cnt s : ℝ)
          ≤ (floor (Y / (s : ℝ) ^ 2) : ℝ) := by exact_mod_cast hc
        _ ≤ Y / (s : ℝ) ^ 2 := floor_le (by positivity)
        _ = Y * ((1 : ℝ) / (s : ℝ) ^ 2) := by ring
    have hK_lb : sqrt (log Y) ≤ (K : ℝ) := by
      have hY4_exp : (1 / 4 : ℝ) * log Y + 1 ≤ Y ^ ((1 : ℝ) / 4) := by
        have heq : exp ((1 / 4 : ℝ) * log Y) = Y ^ ((1 : ℝ) / 4) := by
          rw [← log_rpow hY_pos, exp_log (rpow_pos_of_pos hY_pos _)]
        rw [← heq]
        exact add_one_le_exp _
      have hK_ge : (1 / 4 : ℝ) * log Y ≤ (K : ℝ) := by
        have hfl := sub_one_lt_floor (Y ^ ((1 : ℝ) / 4))
        linarith
      have hsq_le : log Y ≤ ((1 / 4 : ℝ) * log Y) ^ 2 := by nlinarith
      have hsqrt_le : sqrt (log Y) ≤ (1 / 4 : ℝ) * log Y := by
        calc sqrt (log Y)
            ≤ sqrt (((1 / 4 : ℝ) * log Y) ^ 2) := sqrt_le_sqrt hsq_le
          _ = (1 / 4 : ℝ) * log Y := sqrt_sq (by linarith)
      linarith
    calc (∑ s ∈ Icc (K + 1) (floor Y), (f_cnt s : ℝ))
        ≤ ∑ s ∈ Icc (K + 1) (floor Y), Y * ((1 : ℝ) / (s : ℝ) ^ 2) :=
          sum_le_sum htriv
      _ = Y * ∑ s ∈ Icc (K + 1) (floor Y), (1 : ℝ) / (s : ℝ) ^ 2 :=
          (mul_sum _ _ _).symm
      _ ≤ Y * ((1 : ℝ) / (K : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le K (floor Y) hK1) hY_pos.le
      _ = Y / (K : ℝ) := by ring
      _ ≤ Y / sqrt (log Y) :=
          div_le_div_of_nonneg_left hY_pos.le hsqrt_logY_pos hK_lb
  have hM_card_r :
      (M_set.card : ℝ) ≤ ∑ s ∈ Icc 1 (floor Y), (f_cnt s : ℝ) := by
    have hcast : (M_set.card : ℝ) ≤ ((∑ s ∈ Icc 1 (floor Y), f_cnt s : ℕ) : ℝ) := by
      exact_mod_cast hM_card
    simpa only [cast_sum] using hcast
  calc (M_set.card : ℝ)
      ≤ ∑ s ∈ Icc 1 (floor Y), (f_cnt s : ℝ) := hM_card_r
    _ = (∑ s ∈ Icc 1 K, (f_cnt s : ℝ)) +
          (∑ s ∈ Icc (K + 1) (floor Y), (f_cnt s : ℝ)) := hsum_split
    _ ≤ 244 * Y / sqrt (log Y) + Y / sqrt (log Y) := add_le_add hsmall hlarge
    _ = 245 * Y / sqrt (log Y) := by ring

/- ### Section 5: Final assembly -/

lemma alpha_lt_quarter : Erdos1081.alpha < 1 / 4 := by
  unfold Erdos1081.alpha
  have h1 : (3 / 4 : ℝ) ^ (3 : ℝ) < (2 ^ (-(1 : ℝ) / 3)) ^ (3 : ℝ) := by
    rw [← rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : -(1 : ℝ) / 3 * 3 = (-1 : ℝ) := by ring
    rw [hexp, rpow_neg (by norm_num : (0 : ℝ) ≤ 2), rpow_one]
    have h3 : (3 / 4 : ℝ) ^ (3 : ℝ) = (3 / 4 : ℝ) ^ (3 : ℕ) := by
      simpa using rpow_natCast (3 / 4 : ℝ) 3
    rw [h3]
    norm_num
  have h2 : (3 / 4 : ℝ) < 2 ^ (-(1 : ℝ) / 3) :=
    (rpow_lt_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 3)).mp h1
  linarith

lemma H1_of_G_lower_bound
    (hG : ∀ {z : ℕ}, (40 : ℝ) ≤ log (z : ℝ) →
      (1 / 20 : ℝ) * sqrt (log (z : ℝ)) ≤ G z) :
    OMA.R_Erdos1081_erdos_1081_variants_blomer_granville_R1_H2_R1.H1 := by
  refine ⟨1, one_pos, ?_⟩
  have hL_ev : ∀ᶠ x : ℝ in Filter.atTop, ((10 : ℝ) ^ 12) ≤ log x :=
    tendsto_log_atTop.eventually (Filter.eventually_ge_atTop ((10 : ℝ) ^ 12))
  have hLL_ev : ∀ᶠ x : ℝ in Filter.atTop, (1 : ℝ) ≤ log (log x) :=
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually
      (Filter.eventually_ge_atTop (1 : ℝ))
  have hx0_ev : ∀ᶠ x : ℝ in Filter.atTop, (0 : ℝ) < x :=
    Filter.eventually_gt_atTop (0 : ℝ)
  filter_upwards [hL_ev, hLL_ev, hx0_ev] with x hL hLL hx0
  set L : ℝ := log x
  set T : ℕ := floor (L ^ 2)
  have hL_pos : 0 < L := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 12 by norm_num]
  have hL_ge1 : (1 : ℝ) ≤ L := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 12 by norm_num]
  have hsqrtL_pos : 0 < sqrt L := sqrt_pos.mpr hL_pos
  set S : Set ℕ :=
    {n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧
      ∃ u₁ v₁ u₂ v₂ : ℕ, 0 < u₁ ∧ 0 < v₁ ∧ 0 < u₂ ∧ 0 < v₂ ∧
        v₁ ≤ T ∧ v₂ ≤ T ∧ IsSquare (v₁ * v₂) ∧ n = u₁ ^ 2 * v₁ ^ 3 + u₂ ^ 2 * v₂ ^ 3}
  set twoSq : ℕ → Finset ℕ := fun g =>
    (Icc 1 (floor (x / (g : ℝ) ^ 3))).filter
      (fun m => ∃ A ≤ m, ∃ B ≤ m, m = A ^ 2 + B ^ 2)
  set F : Finset ℕ :=
    (Icc 1 T).biUnion (fun g => (twoSq g).image (fun m => g ^ 3 * m))
  have hsub : S ⊆ (F : Set ℕ) := by
    rintro n ⟨hn0, hnx, u₁, v₁, u₂, v₂, _, hv₁, _, hv₂, hv₁T, _, hsq, rfl⟩
    rcases sq_mul_cube_of_isSquare_mul hv₁ hv₂ hsq with ⟨g, a₁, a₂, hg_pos, hg_le, hrepr⟩
    set m : ℕ := (u₁ * a₁ ^ 3) ^ 2 + (u₂ * a₂ ^ 3) ^ 2
    have hm_pos : 0 < m := by
      by_contra hm0
      have h0 : m = 0 := by omega
      rw [hrepr, h0, mul_zero] at hn0
      omega
    rw [mem_coe, mem_biUnion]
    refine ⟨g, mem_Icc.mpr ⟨hg_pos, hg_le.trans hv₁T⟩, ?_⟩
    rw [mem_image]
    refine ⟨m, ?_, hrepr.symm⟩
    have hA_le : u₁ * a₁ ^ 3 ≤ m := by
      have h1 : u₁ * a₁ ^ 3 ≤ (u₁ * a₁ ^ 3) ^ 2 := le_self_pow two_ne_zero _
      omega
    have hB_le : u₂ * a₂ ^ 3 ≤ m := by
      have h1 : u₂ * a₂ ^ 3 ≤ (u₂ * a₂ ^ 3) ^ 2 := le_self_pow two_ne_zero _
      omega
    refine mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hm_pos, ?_⟩, ⟨u₁ * a₁ ^ 3, hA_le, u₂ * a₂ ^ 3, hB_le, rfl⟩⟩
    apply le_floor
    have hgm_r : (g : ℝ) ^ 3 * (m : ℝ) ≤ x := by
      have heq : (g : ℝ) ^ 3 * (m : ℝ) = ((u₁ ^ 2 * v₁ ^ 3 + u₂ ^ 2 * v₂ ^ 3 : ℕ) : ℝ) := by
        exact_mod_cast hrepr.symm
      linarith
    have hg3_pos : (0 : ℝ) < (g : ℝ) ^ 3 := by
      have : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
      positivity
    exact (le_div_iff₀ hg3_pos).mpr (by rw [mul_comm]; exact hgm_r)
  have hncard_le : (S.ncard : ℝ) ≤ ∑ g ∈ Icc 1 T, ((twoSq g).card : ℝ) := by
    have h1 : S.ncard ≤ F.card := by
      calc S.ncard ≤ (F : Set ℕ).ncard := Set.ncard_le_ncard hsub F.finite_toSet
        _ = F.card := Set.ncard_coe_finset F
    have h2 : F.card ≤ ∑ g ∈ Icc 1 T, (twoSq g).card := by
      calc F.card
          ≤ ∑ g ∈ Icc 1 T, ((twoSq g).image (fun m => g ^ 3 * m)).card :=
            card_biUnion_le
        _ ≤ ∑ g ∈ Icc 1 T, (twoSq g).card :=
            sum_le_sum fun g _ => card_image_le
    have hcast : (S.ncard : ℝ) ≤ ((∑ g ∈ Icc 1 T, (twoSq g).card : ℕ) : ℝ) := by
      exact_mod_cast h1.trans h2
    simpa only [cast_sum] using hcast
  have hlogL_bound : 6 * log L ≤ (1 / 2 : ℝ) * L := by
    have hlogL_eq : log L = 2 * log (sqrt L) := by
      calc log L
          = log (sqrt L ^ 2) := by rw [sq_sqrt hL_pos.le]
        _ = 2 * log (sqrt L) := by
            simpa using log_pow (sqrt L) 2
    have hlog_sqrt : log (sqrt L) ≤ sqrt L - 1 :=
      log_le_sub_one_of_pos hsqrtL_pos
    have h24_le : (24 : ℝ) ≤ sqrt L :=
      le_sqrt_of_sq_le (by linarith [show (24 : ℝ) ^ 2 ≤ (10 : ℝ) ^ 12 by norm_num])
    have h24_mul : 24 * sqrt L ≤ L := by
      calc 24 * sqrt L
          ≤ sqrt L * sqrt L := mul_le_mul_of_nonneg_right h24_le hsqrtL_pos.le
        _ = L := mul_self_sqrt hL_pos.le
    linarith
  have hsum_bound :
      (∑ g ∈ Icc 1 T, ((twoSq g).card : ℝ)) ≤ 980 * x / sqrt L := by
    have hterm :
        ∀ g ∈ Icc 1 T,
          ((twoSq g).card : ℝ) ≤ (490 * x / sqrt L) * ((1 : ℝ) / (g : ℝ) ^ 2) := by
      intro g hg
      rcases mem_Icc.mp hg with ⟨hg1, hgT⟩
      have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
      have hg_ge1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg1
      have hg_le_L2 : (g : ℝ) ≤ L ^ 2 :=
        le_trans (by exact_mod_cast hgT) (floor_le (by positivity))
      have hg3_le : (g : ℝ) ^ 3 ≤ L ^ 6 := by
        have hg2_le : (g : ℝ) * (g : ℝ) ≤ L ^ 2 * L ^ 2 :=
          mul_le_mul hg_le_L2 hg_le_L2 hg_pos.le (by positivity)
        calc (g : ℝ) ^ 3
            = (g : ℝ) * (g : ℝ) * (g : ℝ) := by ring
          _ ≤ (L ^ 2 * L ^ 2) * L ^ 2 :=
              mul_le_mul hg2_le hg_le_L2 hg_pos.le (by positivity)
          _ = L ^ 6 := by ring
      set Yg : ℝ := x / (g : ℝ) ^ 3
      have hYg_pos : 0 < Yg := div_pos hx0 (by positivity)
      have hlogYg_ge : (1 / 2 : ℝ) * L ≤ log Yg := by
        have hlog_g3 : log ((g : ℝ) ^ 3) ≤ 6 * log L := by
          calc log ((g : ℝ) ^ 3)
              ≤ log (L ^ 6) := log_le_log (by positivity) hg3_le
            _ = 6 * log L := by simpa using log_pow L 6
        have hlog_div : log Yg = L - log ((g : ℝ) ^ 3) :=
          log_div hx0.ne' (pow_pos hg_pos 3).ne'
        linarith
      have hYg_exp : exp 400 ≤ Yg :=
        (le_log_iff_exp_le hYg_pos).mp
          (by linarith [show (800 : ℝ) ≤ (10 : ℝ) ^ 12 by norm_num])
      have hsqrt_Yg : (1 / 2 : ℝ) * sqrt L ≤ sqrt (log Yg) := by
        have h4 : sqrt (1 / 4 : ℝ) = 1 / 2 := by
          rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, sqrt_sq (by norm_num)]
        calc (1 / 2 : ℝ) * sqrt L
            = sqrt (1 / 4 : ℝ) * sqrt L := by rw [h4]
          _ = sqrt ((1 / 4 : ℝ) * L) := (sqrt_mul (by norm_num) _).symm
          _ ≤ sqrt (log Yg) := sqrt_le_sqrt (by linarith)
      have hbound := sum_two_sq_card_le hG hYg_exp
      have hg_sq_le_cube : (g : ℝ) ^ 2 ≤ (g : ℝ) ^ 3 := by
        calc (g : ℝ) ^ 2
            = (g : ℝ) ^ 2 * 1 := (mul_one _).symm
          _ ≤ (g : ℝ) ^ 2 * (g : ℝ) := mul_le_mul_of_nonneg_left hg_ge1 (sq_nonneg _)
          _ = (g : ℝ) ^ 3 := by ring
      have hinv_le : (1 : ℝ) / (g : ℝ) ^ 3 ≤ (1 : ℝ) / (g : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) hg_sq_le_cube
      calc ((twoSq g).card : ℝ)
          ≤ 245 * Yg / sqrt (log Yg) := hbound
        _ ≤ 245 * Yg / ((1 / 2 : ℝ) * sqrt L) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_Yg
        _ = (490 * x / sqrt L) * ((1 : ℝ) / (g : ℝ) ^ 3) := by
            simp only [Yg, div_eq_mul_inv, mul_inv_rev, inv_inv, inv_one]
            ring
        _ ≤ (490 * x / sqrt L) * ((1 : ℝ) / (g : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
    calc (∑ g ∈ Icc 1 T, ((twoSq g).card : ℝ))
        ≤ ∑ g ∈ Icc 1 T, (490 * x / sqrt L) * ((1 : ℝ) / (g : ℝ) ^ 2) :=
          sum_le_sum hterm
      _ = (490 * x / sqrt L) * ∑ g ∈ Icc 1 T, (1 : ℝ) / (g : ℝ) ^ 2 :=
          (mul_sum _ _ _).symm
      _ ≤ (490 * x / sqrt L) * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_le_two T) (by positivity)
      _ = 980 * x / sqrt L := by ring
  have h980_le : (980 : ℝ) * L ^ Erdos1081.alpha ≤ sqrt L := by
    have hα_le : L ^ Erdos1081.alpha ≤ L ^ ((1 : ℝ) / 4) :=
      rpow_le_rpow_of_exponent_le hL_ge1 alpha_lt_quarter.le
    have h980_rpow : (980 : ℝ) ≤ L ^ ((1 : ℝ) / 4) := by
      have h4 : (980 : ℝ) ^ (4 : ℝ) ≤ (L ^ ((1 : ℝ) / 4)) ^ (4 : ℝ) := by
        rw [← rpow_mul hL_pos.le]
        have hexp : (1 : ℝ) / 4 * 4 = 1 := by ring
        rw [hexp, rpow_one]
        have hpow : (980 : ℝ) ^ (4 : ℝ) = (980 : ℝ) ^ (4 : ℕ) := by
          simpa using rpow_natCast (980 : ℝ) 4
        rw [hpow]
        linarith [show (980 : ℝ) ^ (4 : ℕ) ≤ (10 : ℝ) ^ 12 by norm_num]
      exact (rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 4)).mp h4
    have hL4_pos : 0 < L ^ ((1 : ℝ) / 4) := rpow_pos_of_pos hL_pos _
    calc (980 : ℝ) * L ^ Erdos1081.alpha
        ≤ (980 : ℝ) * L ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left hα_le (by norm_num)
      _ ≤ L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right h980_rpow hL4_pos.le
      _ = L ^ ((1 : ℝ) / 4 + (1 : ℝ) / 4) := (rpow_add hL_pos _ _).symm
      _ = L ^ ((1 : ℝ) / 2) := by congr 1; norm_num
      _ = sqrt L := (sqrt_eq_rpow L).symm
  have hLα_pos : 0 < L ^ Erdos1081.alpha := rpow_pos_of_pos hL_pos _
  have hcomp : 980 * x / sqrt L ≤ x / L ^ Erdos1081.alpha := by
    rw [div_le_div_iff₀ hsqrtL_pos hLα_pos]
    nlinarith [hx0, h980_le]
  have hfinal : x / L ^ Erdos1081.alpha ≤ x / L ^ Erdos1081.alpha * log L ^ (1 : ℝ) := by
    rw [rpow_one]
    calc x / L ^ Erdos1081.alpha
        = x / L ^ Erdos1081.alpha * 1 := (mul_one _).symm
      _ ≤ x / L ^ Erdos1081.alpha * log L :=
          mul_le_mul_of_nonneg_left hLL (div_pos hx0 hLα_pos).le
  exact le_trans hncard_le (le_trans hsum_bound (le_trans hcomp hfinal))


end Erdos1081H1

theorem OMA.solution : OMA.R_Erdos1081_erdos_1081_variants_blomer_granville_R1_H2_R1.H1 :=
  Erdos1081H1.H1_of_G_lower_bound Erdos1081H1.G_lower_bound
