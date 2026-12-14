import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H2_R2
import Mathlib

-- Credit: @longvvy

/-!
# Primitive prime divisor for `2 ^ a + 1` (`a ≥ 5`)

For every `a ≥ 5`, there exists a prime `q` dividing `2 ^ a + 1` with `a ∣ q - 1`, proved via
Bang–Zsigmondy's cyclotomic argument on `Φ_{2a}(2)`.
-/

open Polynomial Finset

private lemma odd_two_pow_add_one (a : ℕ) (ha : 0 < a) : ¬ 2 ∣ 2 ^ a + 1 := by
  have h : 2 ^ a = 2 * 2 ^ (a - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel ha]
  omega

private lemma cyclotomic_two_mul_dvd_pow_add_one (a : ℕ) (ha : 0 < a) :
    ((cyclotomic (2 * a) ℤ).eval 2).natAbs ∣ 2 ^ a + 1 := by
  have h2a_pos : 0 < 2 * a := by omega
  have hprod := prod_cyclotomic_eq_X_pow_sub_one h2a_pos ℤ
  have hsub : a.divisors ⊆ (2 * a).divisors :=
    Nat.divisors_subset_of_dvd h2a_pos.ne' (dvd_mul_left a 2)
  have hmem : 2 * a ∈ (2 * a).divisors \ a.divisors := by
    rw [Finset.mem_sdiff, Nat.mem_divisors, Nat.mem_divisors]
    refine ⟨⟨dvd_rfl, h2a_pos.ne'⟩, ?_⟩
    rintro ⟨hdvd, _⟩
    have := Nat.le_of_dvd ha hdvd
    omega
  have hmul_prod :
      (∏ i ∈ a.divisors, cyclotomic i ℤ) * ∏ i ∈ (2 * a).divisors \ a.divisors, cyclotomic i ℤ =
        X ^ (2 * a) - 1 := by
    rw [mul_comm, Finset.prod_sdiff hsub, hprod]
  rw [prod_cyclotomic_eq_X_pow_sub_one ha ℤ] at hmul_prod
  have hfac : (X ^ a - 1 : ℤ[X]) * (X ^ a + 1) = X ^ (2 * a) - 1 := by
    rw [show 2 * a = a * 2 by ring, pow_mul]
    ring
  have hne : (X ^ a - 1 : ℤ[X]) ≠ 0 := X_pow_sub_C_ne_zero ha 1
  have heq : ∏ i ∈ (2 * a).divisors \ a.divisors, cyclotomic i ℤ = X ^ a + 1 :=
    mul_left_cancel₀ hne (hmul_prod.trans hfac.symm)
  have hdvd_poly : cyclotomic (2 * a) ℤ ∣ X ^ a + 1 := by
    rw [← heq]
    exact Finset.dvd_prod_of_mem _ hmem
  obtain ⟨r, hr⟩ := hdvd_poly
  have hdvd_int : (cyclotomic (2 * a) ℤ).eval 2 ∣ ((2 ^ a + 1 : ℕ) : ℤ) := by
    refine ⟨r.eval 2, ?_⟩
    have := congr_arg (eval (2 : ℤ)) hr
    push_cast
    simpa using this
  have hnat : ((cyclotomic (2 * a) ℤ).eval 2).natAbs ∣ (((2 ^ a + 1 : ℕ) : ℤ)).natAbs :=
    Int.natAbs_dvd_natAbs.mpr hdvd_int
  simpa only [Int.natAbs_natCast] using hnat

private lemma cyclotomic_dvd_geom_sum_div (n q : ℕ) (hn : 0 < n) (hq : 1 < q) (hqn : q ∣ n) :
    ((cyclotomic n ℤ).eval 2).natAbs ∣ ∑ i ∈ range q, (2 ^ (n / q)) ^ i := by
  let d := n / q
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd hn hqn) (by omega)
  have hnd : n = d * q := by rw [Nat.div_mul_cancel hqn]
  have hdvd_d : d.divisors ⊆ n.divisors := Nat.divisors_subset_of_dvd hn.ne' ⟨q, hnd⟩
  have hmem : n ∈ n.divisors \ d.divisors := by
    rw [Finset.mem_sdiff, Nat.mem_divisors, Nat.mem_divisors]
    refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
    rintro ⟨h1, _⟩
    have := Nat.le_of_dvd hd_pos h1
    have : d < n := by
      rw [hnd]
      exact lt_mul_of_one_lt_right hd_pos hq
    omega
  have hmul :
      (∏ i ∈ d.divisors, cyclotomic i ℤ) * ∏ i ∈ n.divisors \ d.divisors, cyclotomic i ℤ =
        X ^ n - 1 := by
    rw [mul_comm, Finset.prod_sdiff hdvd_d, prod_cyclotomic_eq_X_pow_sub_one hn ℤ]
  rw [prod_cyclotomic_eq_X_pow_sub_one hd_pos ℤ] at hmul
  have hgeom : (X ^ d - 1 : ℤ[X]) * (∑ i ∈ range q, (X ^ d) ^ i) = X ^ n - 1 := by
    have := geom_sum_mul (X ^ d : ℤ[X]) q
    rw [mul_comm] at this
    simpa [← pow_mul, ← hnd] using this
  have hne : (X ^ d - 1 : ℤ[X]) ≠ 0 := X_pow_sub_C_ne_zero hd_pos 1
  have heq : ∏ i ∈ n.divisors \ d.divisors, cyclotomic i ℤ = ∑ i ∈ range q, (X ^ d) ^ i :=
    mul_left_cancel₀ hne (hmul.trans hgeom.symm)
  have hdvd_poly : cyclotomic n ℤ ∣ ∑ i ∈ range q, (X ^ d) ^ i := by
    rw [← heq]
    exact Finset.dvd_prod_of_mem _ hmem
  obtain ⟨r, hr⟩ := hdvd_poly
  have hdvd_int : (cyclotomic n ℤ).eval 2 ∣ ((∑ i ∈ range q, (2 ^ d) ^ i : ℕ) : ℤ) := by
    refine ⟨r.eval 2, ?_⟩
    have := congr_arg (eval (2 : ℤ)) hr
    simp only [eval_mul, eval_finsetSum, eval_pow, eval_X, show (2 : ℤ) ^ d = ((2 ^ d : ℕ) : ℤ) by norm_cast] at this
    push_cast
    exact this
  have hnat : ((cyclotomic n ℤ).eval 2).natAbs ∣ ((∑ i ∈ range q, (2 ^ d) ^ i : ℕ) : ℤ).natAbs :=
    Int.natAbs_dvd_natAbs.mpr hdvd_int
  simpa only [Int.natAbs_natCast] using hnat

private lemma not_sq_dvd_geom_sum_of_odd_prime {q u : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hu : 1 ≡ u [MOD q]) : ¬ q ^ 2 ∣ ∑ i ∈ range q, u ^ i := by
  intro hsq
  have hq_pos : 0 < q := hq.pos
  have hu1 : 1 ≤ u := by
    by_contra! hu0
    have hu_z : u = 0 := by omega
    subst hu_z
    have hmod : 1 % q = 0 % q := hu
    rw [Nat.mod_eq_of_lt hq.one_lt, Nat.zero_mod] at hmod
    omega
  have hq_dvd_sub : q ∣ u - 1 := (Nat.modEq_iff_dvd' hu1).mp hu
  obtain ⟨t, ht⟩ := hq_dvd_sub
  have hu_eq : u = 1 + q * t := by omega
  have hqsq : (q : ZMod (q ^ 2)) ^ 2 = 0 := by
    have h : ((q ^ 2 : ℕ) : ZMod (q ^ 2)) = 0 := ZMod.natCast_self (q ^ 2)
    exact_mod_cast h
  have hpow_zmod : ∀ i : ℕ, (u : ZMod (q ^ 2)) ^ i = 1 + (i : ZMod (q ^ 2)) * q * t := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        (u : ZMod (q ^ 2)) ^ (i + 1) = (u : ZMod (q ^ 2)) ^ i * u := pow_succ _ _
        _ = (1 + (i : ZMod (q ^ 2)) * q * t) * (1 + (q : ZMod (q ^ 2)) * t) := by
          rw [ih, show (u : ZMod (q ^ 2)) = 1 + (q : ZMod (q ^ 2)) * t by rw [hu_eq]; push_cast; rfl]
        _ = 1 + ((i + 1 : ℕ) : ZMod (q ^ 2)) * q * t := by
          push_cast
          linear_combination (i : ZMod (q ^ 2)) * (t : ZMod (q ^ 2)) ^ 2 * hqsq
  have hsum_zmod : ((∑ i ∈ range q, u ^ i : ℕ) : ZMod (q ^ 2)) = q := by
    push_cast
    calc
      ∑ i ∈ range q, (u : ZMod (q ^ 2)) ^ i =
          ∑ i ∈ range q, (1 + (i : ZMod (q ^ 2)) * q * t) :=
        Finset.sum_congr rfl fun i _ => hpow_zmod i
      _ = (q : ZMod (q ^ 2)) + ((∑ i ∈ range q, i : ℕ) : ZMod (q ^ 2)) * q * t := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        congr 1
        push_cast
        rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ = (q : ZMod (q ^ 2)) := by
        have htri : q ∣ ∑ i ∈ range q, i := by
          rw [Finset.sum_range_id]
          have hq_odd : Odd q := hq.odd_of_ne_two hq2
          obtain ⟨m, hm⟩ := hq_odd
          refine ⟨m, ?_⟩
          have : q - 1 = 2 * m := by omega
          rw [this, show q * (2 * m) = 2 * (q * m) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
        obtain ⟨k, hk⟩ := htri
        rw [hk]
        push_cast
        linear_combination (k : ZMod (q ^ 2)) * (t : ZMod (q ^ 2)) * hqsq
  have hzero : ((∑ i ∈ range q, u ^ i : ℕ) : ZMod (q ^ 2)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ (q ^ 2)).mpr hsq
  have hq0 : (q : ZMod (q ^ 2)) = 0 := hsum_zmod.symm.trans hzero
  have hdiv : q ^ 2 ∣ q := (ZMod.natCast_eq_zero_iff q (q ^ 2)).mp hq0
  have := Nat.le_of_dvd hq_pos hdiv
  nlinarith [hq.two_le]

private lemma odd_totient_cubic_bound (a : ℕ) (ha : Odd a) :
    16 * a ^ 3 ≤ 81 * a.totient ^ 4 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  rw [Nat.totient_eq_prod_factorization ha0]
  have hfac := Nat.prod_factorization_pow_eq_self ha0
  have h81_16 : ∀ S : Finset ℕ, (∀ p ∈ S, Odd p ∧ p.Prime ∧ 1 ≤ a.factorization p) →
      16 * (∏ p ∈ S, (p ^ a.factorization p) ^ 3) ≤
      81 * (∏ p ∈ S, (p ^ (a.factorization p - 1) * (p - 1)) ^ 4) := by
    intro S hS
    have h_elem : ∀ p ∈ S, p ≠ 3 →
        (p ^ a.factorization p) ^ 3 ≤ (p ^ (a.factorization p - 1) * (p - 1)) ^ 4 := by
      intro p hp hp3
      obtain ⟨hp_odd, hp_prime, hk⟩ := hS p hp
      have hp5 : 5 ≤ p := by
        obtain ⟨k, hk'⟩ := hp_odd
        have := hp_prime.two_le
        omega
      rcases Nat.exists_eq_add_of_le' hk with ⟨m, hm⟩
      rw [hm, show m + 1 - 1 = m by omega, mul_pow, ← pow_mul, ← pow_mul]
      have hbase : p ^ 3 ≤ (p - 1) ^ 4 := by
        set s := p - 1
        have hp_eq : p = s + 1 := by omega
        have hsub : 4 ≤ s := by omega
        have hs4 : 4 * s ^ 3 ≤ s ^ 4 := by
          calc
            4 * s ^ 3 ≤ s * s ^ 3 := Nat.mul_le_mul_right _ hsub
            _ = s ^ 4 := by ring
        rw [hp_eq]
        nlinarith [sq_nonneg s]
      have hpow : p ^ (3 * m) ≤ p ^ (4 * m) := Nat.pow_le_pow_right hp_prime.pos (by omega)
      calc
        p ^ ((m + 1) * 3) = p ^ (3 * m) * p ^ 3 := by ring
        _ ≤ p ^ (4 * m) * (p - 1) ^ 4 := Nat.mul_le_mul hpow hbase
        _ = p ^ (m * 4) * (p - 1) ^ 4 := by ring
    by_cases h3 : 3 ∈ S
    · rw [← Finset.mul_prod_erase S _ h3, ← Finset.mul_prod_erase S _ h3]
      obtain ⟨_, _, hk3⟩ := hS 3 h3
      have h3_le : 16 * (3 ^ a.factorization 3) ^ 3 ≤
          81 * (3 ^ (a.factorization 3 - 1) * (3 - 1)) ^ 4 := by
        rcases Nat.exists_eq_add_of_le' hk3 with ⟨m, hm⟩
        rw [hm, show m + 1 - 1 = m by omega]
        have : 81 * (3 ^ m * (3 - 1)) ^ 4 = 16 * 3 ^ (4 * m + 4) := by ring
        rw [this, show (3 ^ (m + 1)) ^ 3 = 3 ^ (3 * m + 3) by ring]
        exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hrest : ∏ p ∈ S.erase 3, (p ^ a.factorization p) ^ 3 ≤
          ∏ p ∈ S.erase 3, (p ^ (a.factorization p - 1) * (p - 1)) ^ 4 :=
        Finset.prod_le_prod' fun p hp =>
          h_elem p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
      calc
        16 * ((3 ^ a.factorization 3) ^ 3 * ∏ p ∈ S.erase 3, (p ^ a.factorization p) ^ 3) =
            (16 * (3 ^ a.factorization 3) ^ 3) * ∏ p ∈ S.erase 3, (p ^ a.factorization p) ^ 3 := by ring
        _ ≤ (81 * (3 ^ (a.factorization 3 - 1) * (3 - 1)) ^ 4) *
              ∏ p ∈ S.erase 3, (p ^ (a.factorization p - 1) * (p - 1)) ^ 4 :=
          Nat.mul_le_mul h3_le hrest
        _ = 81 * ((3 ^ (a.factorization 3 - 1) * (3 - 1)) ^ 4 *
              ∏ p ∈ S.erase 3, (p ^ (a.factorization p - 1) * (p - 1)) ^ 4) := by ring
    · have hrest : ∏ p ∈ S, (p ^ a.factorization p) ^ 3 ≤
          ∏ p ∈ S, (p ^ (a.factorization p - 1) * (p - 1)) ^ 4 :=
        Finset.prod_le_prod' fun p hp => h_elem p hp (fun h => h3 (h ▸ hp))
      exact Nat.mul_le_mul (by norm_num) hrest
  have hS : ∀ p ∈ a.factorization.support, Odd p ∧ p.Prime ∧ 1 ≤ a.factorization p := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ a := Nat.dvd_of_mem_primeFactors hp
    have hpos : 0 < a.factorization p := hp_prime.factorization_pos_of_dvd ha0 hp_dvd
    exact ⟨ha.of_dvd_nat hp_dvd, hp_prime, hpos⟩
  have hmain := h81_16 _ hS
  rw [Finset.prod_pow, Finset.prod_pow] at hmain
  change 16 * (∏ p ∈ a.factorization.support, p ^ a.factorization p) ^ 3 ≤
      81 * (∏ p ∈ a.factorization.support, p ^ (a.factorization p - 1) * (p - 1)) ^ 4 at hmain
  have hfac' : ∏ p ∈ a.factorization.support, p ^ a.factorization p = a := hfac
  rw [hfac'] at hmain
  exact hmain

private lemma even_totient_sq_bound (n : ℕ) (hn : 0 < n) :
    n ≤ 2 * n.totient ^ 2 := by
  have hn0 : n ≠ 0 := hn.ne'
  rw [Nat.totient_eq_prod_factorization hn0]
  have hfac := Nat.prod_factorization_pow_eq_self hn0
  have hrest_elem : ∀ p ∈ n.factorization.support, p ≠ 2 →
      p ^ n.factorization p ≤ (p ^ (n.factorization p - 1) * (p - 1)) ^ 2 := by
    intro p hp hp2
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
    have hk : 1 ≤ n.factorization p :=
      hp_prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    rcases Nat.exists_eq_add_of_le' hk with ⟨m, hm⟩
    rw [hm, show m + 1 - 1 = m by omega, mul_pow, ← pow_mul]
    have hbase : p ≤ (p - 1) ^ 2 := by
      set s := p - 1
      have hp_eq : p = s + 1 := by omega
      have hsub : 2 ≤ s := by omega
      have hs2 : 2 * s ≤ s ^ 2 := by
        calc
          2 * s ≤ s * s := Nat.mul_le_mul_right _ hsub
          _ = s ^ 2 := by ring
      rw [hp_eq]
      nlinarith
    have hpow : p ^ m ≤ p ^ (2 * m) := Nat.pow_le_pow_right hp_prime.pos (by omega)
    calc
      p ^ (m + 1) = p ^ m * p := by ring
      _ ≤ p ^ (2 * m) * (p - 1) ^ 2 := Nat.mul_le_mul hpow hbase
      _ = p ^ (m * 2) * (p - 1) ^ 2 := by ring
  have hprod : ∏ p ∈ n.factorization.support, p ^ n.factorization p ≤
      2 * (∏ p ∈ n.factorization.support, p ^ (n.factorization p - 1) * (p - 1)) ^ 2 := by
    rw [← Finset.prod_pow]
    by_cases h2 : 2 ∈ n.factorization.support
    · rw [← Finset.mul_prod_erase _ _ h2, ← Finset.mul_prod_erase _ _ h2]
      have hk : 1 ≤ n.factorization 2 :=
        Nat.prime_two.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors h2)
      have h2_le : 2 ^ n.factorization 2 ≤
          2 * (2 ^ (n.factorization 2 - 1) * (2 - 1)) ^ 2 := by
        rcases Nat.exists_eq_add_of_le' hk with ⟨m, hm⟩
        rw [hm, show m + 1 - 1 = m by omega]
        have : 2 * (2 ^ m * (2 - 1)) ^ 2 = 2 ^ (2 * m + 1) := by ring
        rw [this]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hrest : ∏ p ∈ n.factorization.support.erase 2, p ^ n.factorization p ≤
          ∏ p ∈ n.factorization.support.erase 2, (p ^ (n.factorization p - 1) * (p - 1)) ^ 2 :=
        Finset.prod_le_prod' fun p hp =>
          hrest_elem p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
      calc
        2 ^ n.factorization 2 * ∏ p ∈ n.factorization.support.erase 2, p ^ n.factorization p ≤
            (2 * (2 ^ (n.factorization 2 - 1) * (2 - 1)) ^ 2) *
              ∏ p ∈ n.factorization.support.erase 2, (p ^ (n.factorization p - 1) * (p - 1)) ^ 2 :=
          Nat.mul_le_mul h2_le hrest
        _ = 2 * ((2 ^ (n.factorization 2 - 1) * (2 - 1)) ^ 2 *
              ∏ p ∈ n.factorization.support.erase 2, (p ^ (n.factorization p - 1) * (p - 1)) ^ 2) := by
          ring
    · have hrest : ∏ p ∈ n.factorization.support, p ^ n.factorization p ≤
          ∏ p ∈ n.factorization.support, (p ^ (n.factorization p - 1) * (p - 1)) ^ 2 :=
        Finset.prod_le_prod' fun p hp => hrest_elem p hp (fun h => h2 (h ▸ hp))
      exact hrest.trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have hfac' : ∏ p ∈ n.factorization.support, p ^ n.factorization p = n := hfac
  change n ≤ 2 * (∏ p ∈ n.factorization.support, p ^ (n.factorization p - 1) * (p - 1)) ^ 2
  conv_lhs => rw [← hfac']
  exact hprod

private lemma three_pow_gt_pow_four : ∀ k : ℕ, 8 ≤ k → k ^ 4 < 3 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1) ^ 4 < 3 * k ^ 4 := by
      have hk3 : 0 < k ^ 3 := by positivity
      have hk4 : 8 * k ^ 3 ≤ k ^ 4 := by
        calc
          8 * k ^ 3 ≤ k * k ^ 3 := Nat.mul_le_mul_right _ hk
          _ = k ^ 4 := by ring
      nlinarith [sq_nonneg k]
    calc
      (k + 1) ^ 4 < 3 * k ^ 4 := hstep
      _ < 3 * 3 ^ k := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
      _ = 3 ^ (k + 1) := by ring

private lemma nine_pow_gt_two_pow_mul_totient_six : ∀ k : ℕ, 12 ≤ k → 2 ^ k * (11 * k ^ 6) < 9 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpoly : 2 * (k + 1) ^ 6 < 9 * k ^ 6 := by
      have h12 : 12 * (k + 1) ≤ 13 * k := by omega
      have hpow : 12 ^ 6 * (k + 1) ^ 6 ≤ 13 ^ 6 * k ^ 6 := by
        simpa [mul_pow] using Nat.pow_le_pow_left h12 6
      have hk6 : 0 < k ^ 6 := by positivity
      nlinarith
    calc
      2 ^ (k + 1) * (11 * (k + 1) ^ 6) = 2 ^ k * 11 * (2 * (k + 1) ^ 6) := by ring
      _ < 2 ^ k * 11 * (9 * k ^ 6) := Nat.mul_lt_mul_of_pos_left hpoly (by positivity)
      _ = 9 * (2 ^ k * (11 * k ^ 6)) := by ring
      _ < 9 * 9 ^ k := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
      _ = 9 ^ (k + 1) := by ring

private lemma norm_mul_neg_ge_three (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    3 ≤ ‖(2 : ℂ) - ζ‖ * ‖(2 : ℂ) + ζ‖ := by
  rw [← norm_mul]
  have hmul_eq : ((2 : ℂ) - ζ) * ((2 : ℂ) + ζ) = 4 - ζ ^ 2 := by ring
  rw [hmul_eq]
  have htri : ‖(4 : ℂ)‖ - ‖ζ ^ 2‖ ≤ ‖(4 : ℂ) - ζ ^ 2‖ := norm_sub_norm_le _ _
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  have hsq : ‖ζ ^ 2‖ = 1 := by rw [norm_pow, hζ, one_pow]
  linarith

private lemma norm_neg_two_pair_ge (ω : ℂ) (hω : ‖ω‖ = 1) :
    (9 : ℝ) / 2 ≤ ‖(-2 : ℂ) - ω‖ ^ 2 * ‖(-2 : ℂ) - ω ^ 2‖ ^ 2 := by
  have hsq1 : ω.re ^ 2 + ω.im ^ 2 = 1 := by
    have := congr_arg (fun x : ℝ => x ^ 2) hω
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    nlinarith
  have hre_ge : -1 ≤ ω.re := by nlinarith [sq_nonneg ω.im]
  have h1 : ‖(-2 : ℂ) - ω‖ ^ 2 = 5 + 4 * ω.re := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.neg_re, Complex.sub_im, Complex.neg_im,
      Complex.re_ofNat, Complex.im_ofNat]
    nlinarith
  have h2 : ‖(-2 : ℂ) - ω ^ 2‖ ^ 2 = 1 + 8 * ω.re ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.neg_re, Complex.re_ofNat, Complex.sub_im,
      Complex.neg_im, Complex.im_ofNat, sq, Complex.mul_re, Complex.mul_im]
    nlinarith
  rw [h1, h2]
  have hid : 2 * ((5 + 4 * ω.re) * (1 + 8 * ω.re ^ 2)) - 9 =
      16 * ω.re ^ 2 * (4 * ω.re + 4) + (4 * ω.re + 1) ^ 2 := by ring
  nlinarith [sq_nonneg (4 * ω.re + 1), sq_nonneg ω.re]

private lemma even_totient_sq_lt_three_pow (a : ℕ) (ha : 6 ≤ a) (ha_even : Even a) :
    a ^ 2 < 3 ^ (2 * a).totient := by
  have htot := even_totient_sq_bound (2 * a) (by omega)
  have hle : a ≤ (2 * a).totient ^ 2 := by omega
  have hsq : a ^ 2 ≤ (2 * a).totient ^ 4 := by
    simpa [← pow_mul] using Nat.pow_le_pow_left hle 2
  by_cases h8 : 8 ≤ (2 * a).totient
  · exact hsq.trans_lt (three_pow_gt_pow_four _ h8)
  · have h_even_tot : (2 * a).totient = 2 * a.totient := Nat.totient_two_mul_of_even ha_even
    obtain ⟨r, hr⟩ := Nat.totient_even (by omega : 2 < a)
    have ha_tot_pos : 0 < a.totient := Nat.totient_pos.mpr (by omega)
    have ha_tot2 : a.totient = 2 := by omega
    have h4 : (2 * a).totient = 4 := by omega
    have ha_le : a ≤ 16 := by
      rw [h4] at hle
      norm_num at hle
      exact hle
    rcases ha_even with ⟨m, hm⟩
    have hm_cases : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
    rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · have : a = 6 := by omega
      subst this
      have h12 : (2 * 6).totient = 4 := by
        rw [show 2 * 6 = 4 * 3 by norm_num, Nat.totient_mul (by norm_num),
          show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow Nat.prime_two (by norm_num),
          Nat.totient_prime Nat.prime_three]
        norm_num
      rw [h12]; norm_num
    · exfalso
      have : a = 8 := by omega
      subst this
      have h8t : (8 : ℕ).totient = 4 := by
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.totient_prime_pow Nat.prime_two (by norm_num)]
        norm_num
      omega
    · exfalso
      have : a = 10 := by omega
      subst this
      have h10t : (10 : ℕ).totient = 4 := by
        rw [show (10 : ℕ) = 2 * 5 by norm_num, Nat.totient_mul (by norm_num),
          Nat.totient_two, Nat.totient_prime (by norm_num)]
      omega
    · exfalso
      have : a = 12 := by omega
      subst this
      have h12t : (12 : ℕ).totient = 4 := by
        rw [show (12 : ℕ) = 4 * 3 by norm_num, Nat.totient_mul (by norm_num),
          show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow Nat.prime_two (by norm_num),
          Nat.totient_prime Nat.prime_three]
        norm_num
      omega
    · exfalso
      have : a = 14 := by omega
      subst this
      have h14t : (14 : ℕ).totient = 6 := by
        rw [show (14 : ℕ) = 2 * 7 by norm_num, Nat.totient_mul (by norm_num),
          Nat.totient_two, Nat.totient_prime (by norm_num)]
      omega
    · exfalso
      have : a = 16 := by omega
      subst this
      have h16t : (16 : ℕ).totient = 8 := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.totient_prime_pow Nat.prime_two (by norm_num)]
        norm_num
      omega

private lemma odd_totient_pow4_lt_nine_pow (a : ℕ) (ha : 7 ≤ a) (ha_odd : Odd a) :
    2 ^ a.totient * a ^ 4 < 9 ^ a.totient := by
  have h81 := odd_totient_cubic_bound a ha_odd
  by_cases h12 : 12 ≤ a.totient
  · have ha4_le : a ^ 4 ≤ 11 * a.totient ^ 6 := by
      have ha3 : a ^ 3 ≤ 6 * a.totient ^ 4 := by omega
      have h11 : 6 ^ 4 ≤ 11 ^ 3 := by norm_num
      have ha12 : (a ^ 4) ^ 3 ≤ (11 * a.totient ^ 6) ^ 3 := by
        calc
          (a ^ 4) ^ 3 = (a ^ 3) ^ 4 := by ring
          _ ≤ (6 * a.totient ^ 4) ^ 4 := Nat.pow_le_pow_left ha3 4
          _ = 6 ^ 4 * a.totient ^ 16 := by ring
          _ ≤ 11 ^ 3 * a.totient ^ 16 := Nat.mul_le_mul_right _ h11
          _ ≤ 11 ^ 3 * (a.totient ^ 16 * a.totient ^ 2) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity))
          _ = (11 * a.totient ^ 6) ^ 3 := by ring
      by_contra! hgt
      have hlt3 := Nat.pow_lt_pow_left hgt (by norm_num : 3 ≠ 0)
      exact hlt3.not_ge ha12
    have := nine_pow_gt_two_pow_mul_totient_six a.totient h12
    calc
      2 ^ a.totient * a ^ 4 ≤ 2 ^ a.totient * (11 * a.totient ^ 6) :=
        Nat.mul_le_mul_left _ ha4_le
      _ < 9 ^ a.totient := this
  · obtain ⟨r, hr⟩ := Nat.totient_even (by omega : 2 < a)
    have ha_tot_lt : a.totient ≤ 10 := by omega
    have ha_le : a ≤ 37 := by
      have h10 : a.totient ^ 4 ≤ 10 ^ 4 := Nat.pow_le_pow_left ha_tot_lt 4
      have ha3 : 16 * a ^ 3 ≤ 81 * 10 ^ 4 := by
        calc
          16 * a ^ 3 ≤ 81 * a.totient ^ 4 := h81
          _ ≤ 81 * 10 ^ 4 := Nat.mul_le_mul_left 81 h10
      by_contra! h38
      have h38_3 : 38 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
      linarith
    have ha_odd_cases : a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 ∨ a = 15 ∨ a = 17 ∨ a = 19 ∨
        a = 21 ∨ a = 23 ∨ a = 25 ∨ a = 27 ∨ a = 29 ∨ a = 31 ∨ a = 33 ∨ a = 35 ∨ a = 37 := by
      obtain ⟨k, hk⟩ := ha_odd
      omega
    rcases ha_odd_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have ht : (7 : ℕ).totient = 6 := Nat.totient_prime (by norm_num)
      rw [ht]; norm_num
    · have ht : (9 : ℕ).totient = 6 := by
        rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]
        norm_num
      rw [ht]; norm_num
    · have ht : (11 : ℕ).totient = 10 := Nat.totient_prime (by norm_num)
      rw [ht]; norm_num
    · exfalso; have ht : (13 : ℕ).totient = 12 := Nat.totient_prime (by norm_num); omega
    · have ht : (15 : ℕ).totient = 8 := by
        rw [show (15 : ℕ) = 3 * 5 by norm_num, Nat.totient_mul (by norm_num),
          Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
      rw [ht]; norm_num
    · exfalso; have ht : (17 : ℕ).totient = 16 := Nat.totient_prime (by norm_num); omega
    · exfalso; have ht : (19 : ℕ).totient = 18 := Nat.totient_prime (by norm_num); omega
    · exfalso
      have ht : (21 : ℕ).totient = 12 := by
        rw [show (21 : ℕ) = 3 * 7 by norm_num, Nat.totient_mul (by norm_num),
          Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
      omega
    · exfalso; have ht : (23 : ℕ).totient = 22 := Nat.totient_prime (by norm_num); omega
    · exfalso
      have ht : (25 : ℕ).totient = 20 := by
        rw [show (25 : ℕ) = 5 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]
        norm_num
      omega
    · exfalso
      have ht : (27 : ℕ).totient = 18 := by
        rw [show (27 : ℕ) = 3 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]
        norm_num
      omega
    · exfalso; have ht : (29 : ℕ).totient = 28 := Nat.totient_prime (by norm_num); omega
    · exfalso; have ht : (31 : ℕ).totient = 30 := Nat.totient_prime (by norm_num); omega
    · exfalso
      have ht : (33 : ℕ).totient = 20 := by
        rw [show (33 : ℕ) = 3 * 11 by norm_num, Nat.totient_mul (by norm_num),
          Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
      omega
    · exfalso
      have ht : (35 : ℕ).totient = 24 := by
        rw [show (35 : ℕ) = 5 * 7 by norm_num, Nat.totient_mul (by norm_num),
          Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
      omega
    · exfalso; have ht : (37 : ℕ).totient = 36 := Nat.totient_prime (by norm_num); omega

private lemma a_lt_cyclotomic_eval_two (a : ℕ) (ha : 6 ≤ a) :
    a < ((cyclotomic (2 * a) ℤ).eval 2).natAbs := by
  have hn_pos : 0 < 2 * a := by omega
  have hpos_int : 0 < (cyclotomic (2 * a) ℤ).eval 2 := cyclotomic_pos (by omega) 2
  have heval_C : (((cyclotomic (2 * a) ℤ).eval 2).natAbs : ℝ) =
      ‖(cyclotomic (2 * a) ℂ).eval (2 : ℂ)‖ := by
    have hc : (cyclotomic (2 * a) ℂ).eval (2 : ℂ) = (((cyclotomic (2 * a) ℤ).eval 2 : ℤ) : ℂ) := by
      rw [← map_cyclotomic_int (2 * a) ℂ, eval_map]
      simp
    rw [hc, Complex.norm_intCast]
    have hcast : (((cyclotomic (2 * a) ℤ).eval 2).natAbs : ℤ) = (cyclotomic (2 * a) ℤ).eval 2 :=
      Int.natAbs_of_nonneg hpos_int.le
    rw [← hcast]
    simp
  have hprim2a := Complex.isPrimitiveRoot_exp (2 * a) hn_pos.ne'
  have hprod_C : (cyclotomic (2 * a) ℂ).eval (2 : ℂ) =
      ∏ ζ ∈ primitiveRoots (2 * a) ℂ, (2 - ζ) := by
    rw [cyclotomic_eq_prod_X_sub_primitiveRoots hprim2a, eval_prod]
    refine Finset.prod_congr rfl fun ζ _ => by simp
  rcases Nat.even_or_odd a with ⟨m, hm⟩ | ha_odd
  · have ha_even : Even a := ⟨m, hm⟩
    have hneg_mem : ∀ ζ ∈ primitiveRoots (2 * a) ℂ, -ζ ∈ primitiveRoots (2 * a) ℂ := by
      intro ζ hζ
      rw [mem_primitiveRoots hn_pos] at hζ ⊢
      have hζ_a : ζ ^ a = -1 := by
        have hsq : (ζ ^ a) ^ 2 = 1 := by rw [← pow_mul, mul_comm, hζ.pow_eq_one]
        rcases sq_eq_one_iff.mp hsq with h1 | hm1
        · exact absurd (hζ.dvd_of_pow_eq_one a h1) (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
        · exact hm1
      refine ⟨?_, ?_⟩
      · rw [neg_pow, show (-1 : ℂ) ^ (2 * a) = 1 by simp [pow_mul], one_mul, hζ.pow_eq_one]
      · intro l hl
        have hl2 : ζ ^ (2 * l) = 1 := by
          calc
            ζ ^ (2 * l) = (ζ ^ 2) ^ l := by rw [← pow_mul]
            _ = ((-ζ) ^ 2) ^ l := by rw [neg_sq]
            _ = ((-ζ) ^ l) ^ 2 := by rw [← pow_mul, mul_comm 2 l, pow_mul]
            _ = 1 := by rw [hl, one_pow]
        have hdvd : 2 * a ∣ 2 * l := hζ.dvd_of_pow_eq_one (2 * l) hl2
        have had : a ∣ l := Nat.dvd_of_mul_dvd_mul_left (by norm_num) hdvd
        rcases Nat.even_or_odd (l / a) with ⟨k, hk⟩ | ⟨k, hk⟩
        · refine ⟨k, ?_⟩
          rw [← Nat.mul_div_cancel' had, hk]
          ring
        · exfalso
          have hl_eq : l = a * (2 * k + 1) := by rw [← Nat.mul_div_cancel' had, hk]
          have hl_even : Even l := by rw [hl_eq]; exact ha_even.mul_right _
          have hneg1 : (-ζ) ^ l = -1 := by
            rw [neg_pow, hl_even.neg_one_pow, one_mul, hl_eq, pow_mul, hζ_a]
            exact Odd.neg_one_pow (by simp)
          rw [hl] at hneg1
          norm_num at hneg1
    have hnorm_sq : (3 : ℝ) ^ (2 * a).totient ≤
        (((cyclotomic (2 * a) ℤ).eval 2).natAbs : ℝ) ^ 2 := by
      rw [heval_C, hprod_C, norm_prod, sq]
      have hneg_bij : ∏ ζ ∈ primitiveRoots (2 * a) ℂ, ‖(2 : ℂ) - ζ‖ =
          ∏ ζ ∈ primitiveRoots (2 * a) ℂ, ‖(2 : ℂ) + ζ‖ :=
        Finset.prod_bij (fun ζ _ => -ζ) hneg_mem (fun _ _ _ _ h => neg_inj.mp h)
          (fun ζ hζ => ⟨-ζ, hneg_mem ζ hζ, neg_neg ζ⟩)
          (fun ζ _ => by simp [sub_eq_add_neg, add_comm])
      calc
        (3 : ℝ) ^ (2 * a).totient = ∏ _ζ ∈ primitiveRoots (2 * a) ℂ, (3 : ℝ) := by
          rw [Finset.prod_const, Complex.card_primitiveRoots]
        _ ≤ ∏ ζ ∈ primitiveRoots (2 * a) ℂ, (‖(2 : ℂ) - ζ‖ * ‖(2 : ℂ) + ζ‖) := by
          apply Finset.prod_le_prod (fun _ _ => by norm_num)
          intro ζ hζ
          rw [mem_primitiveRoots hn_pos] at hζ
          exact norm_mul_neg_ge_three ζ (hζ.norm'_eq_one hn_pos.ne')
        _ = (∏ ζ ∈ primitiveRoots (2 * a) ℂ, ‖(2 : ℂ) - ζ‖) *
              ∏ ζ ∈ primitiveRoots (2 * a) ℂ, ‖(2 : ℂ) + ζ‖ := Finset.prod_mul_distrib
        _ = (∏ ζ ∈ primitiveRoots (2 * a) ℂ, ‖(2 : ℂ) - ζ‖) *
              ∏ ζ ∈ primitiveRoots (2 * a) ℂ, ‖(2 : ℂ) - ζ‖ := by rw [← hneg_bij]
    have hsq_bound := even_totient_sq_lt_three_pow a ha ha_even
    have hnat_sq : a ^ 2 < ((cyclotomic (2 * a) ℤ).eval 2).natAbs ^ 2 := by
      rw [← @Nat.cast_lt ℝ]
      push_cast
      have h3r : ((a : ℝ) ^ 2) < (3 : ℝ) ^ (2 * a).totient := by exact_mod_cast hsq_bound
      exact h3r.trans_le hnorm_sq
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    omega
  · have ha7 : 7 ≤ a := by obtain ⟨k, hk⟩ := ha_odd; omega
    have ha_pos : 0 < a := by omega
    have hprima := Complex.isPrimitiveRoot_exp a ha_pos.ne'
    have heval_neg : (((cyclotomic (2 * a) ℤ).eval 2).natAbs : ℝ) =
        ‖(cyclotomic a ℂ).eval (-2 : ℂ)‖ := by
      rw [heval_C, hprod_C, norm_prod, cyclotomic_eq_prod_X_sub_primitiveRoots hprima, eval_prod,
        norm_prod]
      refine Finset.prod_bij (fun ζ _ => -ζ) ?_ ?_ ?_ ?_
      · intro ζ hζ
        rw [mem_primitiveRoots hn_pos] at hζ
        rw [mem_primitiveRoots ha_pos]
        have hζ_a : ζ ^ a = -1 := by
          have hsq : (ζ ^ a) ^ 2 = 1 := by rw [← pow_mul, mul_comm, hζ.pow_eq_one]
          rcases sq_eq_one_iff.mp hsq with h1 | hm1
          · exact absurd (hζ.dvd_of_pow_eq_one a h1) (fun hd => by have := Nat.le_of_dvd ha_pos hd; omega)
          · exact hm1
        refine ⟨?_, ?_⟩
        · rw [neg_pow, ha_odd.neg_one_pow, hζ_a]; norm_num
        · intro l hl
          have hl2 : ζ ^ (2 * l) = 1 := by
            calc
              ζ ^ (2 * l) = (ζ ^ 2) ^ l := by rw [← pow_mul]
              _ = ((-ζ) ^ 2) ^ l := by rw [neg_sq]
              _ = ((-ζ) ^ l) ^ 2 := by rw [← pow_mul, mul_comm 2 l, pow_mul]
              _ = 1 := by rw [hl, one_pow]
          exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) (hζ.dvd_of_pow_eq_one (2 * l) hl2)
      · intro _ _ _ _ h; exact neg_inj.mp h
      · intro ω hω
        rw [mem_primitiveRoots ha_pos] at hω
        refine ⟨-ω, ?_, neg_neg ω⟩
        rw [mem_primitiveRoots hn_pos]
        refine ⟨?_, ?_⟩
        · rw [neg_pow, show (-1 : ℂ) ^ (2 * a) = 1 by simp [pow_mul], one_mul,
            show 2 * a = a * 2 by ring, pow_mul, hω.pow_eq_one, one_pow]
        · intro l hl
          have hl2 : ω ^ (2 * l) = 1 := by
            calc
              ω ^ (2 * l) = (ω ^ 2) ^ l := by rw [← pow_mul]
              _ = ((-ω) ^ 2) ^ l := by rw [neg_sq]
              _ = ((-ω) ^ l) ^ 2 := by rw [← pow_mul, mul_comm 2 l, pow_mul]
              _ = 1 := by rw [hl, one_pow]
          have hdvd : a ∣ 2 * l := hω.dvd_of_pow_eq_one (2 * l) hl2
          have hal : a ∣ l := (Nat.coprime_two_right.mpr ha_odd).dvd_of_dvd_mul_left hdvd
          have hl_even : Even l := by
            by_contra! hodd
            have hodd' : Odd l := Nat.not_even_iff_odd.mp hodd
            obtain ⟨q0, hq0⟩ := hal
            have hω_pow : ω ^ l = 1 := by rw [hq0, pow_mul, hω.pow_eq_one, one_pow]
            have h1 : (-ω) ^ l = -1 := by
              rw [neg_pow, hodd'.neg_one_pow, hω_pow]; norm_num
            rw [hl] at h1; norm_num at h1
          obtain ⟨t, ht⟩ := hl_even
          have hωl : ω ^ (2 * t) = 1 := by
            have h2t : (-ω) ^ (2 * t) = 1 := by rwa [show 2 * t = l by omega]
            rw [neg_pow, show (-1 : ℂ) ^ (2 * t) = 1 by simp [pow_mul], one_mul] at h2t
            exact h2t
          have hat : a ∣ t :=
            (Nat.coprime_two_right.mpr ha_odd).dvd_of_dvd_mul_left (hω.dvd_of_pow_eq_one (2 * t) hωl)
          obtain ⟨k, hk⟩ := hat
          refine ⟨k, ?_⟩
          rw [ht, hk]
          ring
      · intro ζ _
        simp only [eval_sub, eval_X, eval_C]
        rw [show (-2 : ℂ) - (-ζ) = -(2 - ζ) by ring, norm_neg]
    have hnorm_pow4 : ((9 : ℝ) / 2) ^ a.totient ≤
        (((cyclotomic (2 * a) ℤ).eval 2).natAbs : ℝ) ^ 4 := by
      rw [heval_neg, cyclotomic_eq_prod_X_sub_primitiveRoots hprima, eval_prod, norm_prod]
      simp only [eval_sub, eval_X, eval_C]
      have hsq_bij : ∏ ω ∈ primitiveRoots a ℂ, ‖(-2 : ℂ) - ω‖ =
          ∏ ω ∈ primitiveRoots a ℂ, ‖(-2 : ℂ) - ω ^ 2‖ := by
        let k := (a + 1) / 2
        have hk2 : 2 * k = a + 1 := by obtain ⟨m, hm⟩ := ha_odd; omega
        have hcop2 : Nat.Coprime 2 a := Nat.coprime_two_left.mpr ha_odd
        have hcopk : Nat.Coprime k a := by
          have h1 : Nat.Coprime (2 * k) a := by
            rw [hk2, Nat.coprime_self_add_left]
            exact Nat.coprime_one_left a
          exact h1.coprime_dvd_left (dvd_mul_left k 2)
        refine Finset.prod_nbij' (fun ω => ω ^ k) (fun ω => ω ^ 2) ?_ ?_ ?_ ?_ ?_
        · intro ω hω
          rw [mem_primitiveRoots ha_pos] at hω ⊢
          exact hω.pow_of_coprime k hcopk
        · intro ω hω
          rw [mem_primitiveRoots ha_pos] at hω ⊢
          exact hω.pow_of_coprime 2 hcop2
        · intro ω hω
          rw [mem_primitiveRoots ha_pos] at hω
          rw [← pow_mul, mul_comm k 2, hk2, pow_succ, hω.pow_eq_one, one_mul]
        · intro ω hω
          rw [mem_primitiveRoots ha_pos] at hω
          rw [← pow_mul, hk2, pow_succ, hω.pow_eq_one, one_mul]
        · intro ω hω
          rw [mem_primitiveRoots ha_pos] at hω
          congr 1
          rw [← pow_mul, mul_comm k 2, hk2, pow_succ, hω.pow_eq_one, one_mul]
      have h4 : (∏ ω ∈ primitiveRoots a ℂ, ‖(-2 : ℂ) - ω‖) ^ 4 =
          (∏ ω ∈ primitiveRoots a ℂ, (‖(-2 : ℂ) - ω‖ ^ 2 * ‖(-2 : ℂ) - ω ^ 2‖ ^ 2)) := by
        calc
          (∏ ω ∈ primitiveRoots a ℂ, ‖(-2 : ℂ) - ω‖) ^ 4 =
              (∏ ω ∈ primitiveRoots a ℂ, ‖(-2 : ℂ) - ω‖) ^ 2 *
                (∏ ω ∈ primitiveRoots a ℂ, ‖(-2 : ℂ) - ω‖) ^ 2 := by ring
          _ = (∏ ω ∈ primitiveRoots a ℂ, ‖(-2 : ℂ) - ω‖) ^ 2 *
                (∏ ω ∈ primitiveRoots a ℂ, ‖(-2 : ℂ) - ω ^ 2‖) ^ 2 := by rw [← hsq_bij]
          _ = ∏ ω ∈ primitiveRoots a ℂ, (‖(-2 : ℂ) - ω‖ ^ 2 * ‖(-2 : ℂ) - ω ^ 2‖ ^ 2) := by
            rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      rw [h4]
      calc
        ((9 : ℝ) / 2) ^ a.totient = ∏ _ω ∈ primitiveRoots a ℂ, ((9 : ℝ) / 2) := by
          rw [Finset.prod_const, Complex.card_primitiveRoots]
        _ ≤ ∏ ω ∈ primitiveRoots a ℂ, (‖(-2 : ℂ) - ω‖ ^ 2 * ‖(-2 : ℂ) - ω ^ 2‖ ^ 2) := by
          apply Finset.prod_le_prod (fun _ _ => by norm_num)
          intro ω hω
          rw [mem_primitiveRoots ha_pos] at hω
          exact norm_neg_two_pair_ge ω (hω.norm'_eq_one ha_pos.ne')
    have hpow4_bound := odd_totient_pow4_lt_nine_pow a ha7 ha_odd
    have hnat_pow4 : a ^ 4 < ((cyclotomic (2 * a) ℤ).eval 2).natAbs ^ 4 := by
      have hr : (a : ℝ) ^ 4 < ((9 : ℝ) / 2) ^ a.totient := by
        rw [div_pow, lt_div_iff₀ (by positivity)]
        rw [mul_comm]
        exact_mod_cast hpow4_bound
      rw [← @Nat.cast_lt ℝ]
      push_cast
      exact hr.trans_le hnorm_pow4
    by_contra! hle
    have := Nat.pow_le_pow_left hle 4
    omega

private lemma eval_cyclotomic_zmod_eq_zero {n q : ℕ} (hq : q ∣ ((cyclotomic n ℤ).eval 2).natAbs) :
    (cyclotomic n (ZMod q)).IsRoot (2 : ZMod q) := by
  rw [IsRoot.def, ← map_cyclotomic_int n (ZMod q), eval_map]
  have hev : eval₂ (Int.castRingHom (ZMod q)) (2 : ZMod q) (cyclotomic n ℤ) =
      Int.castRingHom (ZMod q) (Polynomial.eval (2 : ℤ) (cyclotomic n ℤ)) := by
    have h2 : (2 : ZMod q) = Int.castRingHom (ZMod q) (2 : ℤ) := by norm_num
    rw [h2]
    exact (Polynomial.hom_eval₂ (cyclotomic n ℤ) (RingHom.id ℤ) (Int.castRingHom (ZMod q)) (2 : ℤ)).symm
  rw [hev]
  simp only [eq_intCast]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (Int.natCast_dvd.mpr hq)

private lemma prime_dvd_cyclotomic_not_dvd_order {a q : ℕ} (_ha : 1 ≤ a) (hq : q.Prime)
    (hq_dvd : q ∣ ((cyclotomic (2 * a) ℤ).eval 2).natAbs) (hq_ndvd : ¬ q ∣ 2 * a) :
    2 * a ∣ q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero ((2 * a : ℕ) : ZMod q) := ⟨mt (ZMod.natCast_eq_zero_iff (2 * a) q).mp hq_ndvd⟩
  have hroot : (cyclotomic (2 * a) (ZMod q)).IsRoot (2 : ZMod q) :=
    eval_cyclotomic_zmod_eq_zero hq_dvd
  have hprim : IsPrimitiveRoot (2 : ZMod q) (2 * a) := isRoot_cyclotomic_iff.mp hroot
  have h2_ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    have : q = 2 := (Nat.dvd_prime Nat.prime_two).mp this |>.resolve_left hq.ne_one
    exact hq_ndvd (this ▸ dvd_mul_right 2 a)
  exact hprim.dvd_of_pow_eq_one (q - 1) (ZMod.pow_card_sub_one_eq_one h2_ne)

private lemma prime_dvd_cyclotomic_dvd_unique {a q₁ q₂ : ℕ} (ha : 1 ≤ a)
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (h1 : q₁ ∣ ((cyclotomic (2 * a) ℤ).eval 2).natAbs)
    (h2 : q₂ ∣ ((cyclotomic (2 * a) ℤ).eval 2).natAbs)
    (hd1 : q₁ ∣ a) (hd2 : q₂ ∣ a) : q₁ = q₂ := by
  have hq₁2 : q₁ ≠ 2 := by
    intro h; subst h
    exact odd_two_pow_add_one a ha (h1.trans (cyclotomic_two_mul_dvd_pow_add_one a ha))
  have hq₂2 : q₂ ≠ 2 := by
    intro h; subst h
    exact odd_two_pow_add_one a ha (h2.trans (cyclotomic_two_mul_dvd_pow_add_one a ha))
  have hord_lt : ∀ {q r : ℕ}, q.Prime → q ≠ 2 → q ∣ ((cyclotomic (2 * a) ℤ).eval 2).natAbs →
      q ∣ a → r.Prime → r ∣ a → r ≠ q → r < q := by
    intro q r hq hq2 hqdvd hqa hr hra hrq
    have : Fact q.Prime := ⟨hq⟩
    let k := (2 * a).factorization q
    let m := ordCompl[q] (2 * a)
    have h2a_ne : 2 * a ≠ 0 := by omega
    have hdecomp : q ^ k * m = 2 * a := Nat.ordProj_mul_ordCompl_eq_self (2 * a) q
    have hqm : ¬ q ∣ m := Nat.not_dvd_ordCompl hq h2a_ne
    have hroot2a : (cyclotomic (q ^ k * m) (ZMod q)).IsRoot (2 : ZMod q) := by
      rw [hdecomp]
      exact eval_cyclotomic_zmod_eq_zero hqdvd
    have : NeZero (m : ZMod q) := ⟨mt (ZMod.natCast_eq_zero_iff m q).mp hqm⟩
    have hprim : IsPrimitiveRoot (2 : ZMod q) m :=
      isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp hroot2a
    have h2_ne : (2 : ZMod q) ≠ 0 := by
      intro h0
      have : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
      have : q = 2 := (Nat.dvd_prime Nat.prime_two).mp this |>.resolve_left hq.ne_one
      exact hq2 this
    have hm_dvd : m ∣ q - 1 :=
      hprim.dvd_of_pow_eq_one (q - 1) (ZMod.pow_card_sub_one_eq_one h2_ne)
    have hrm : r ∣ m := by
      have hr2a : r ∣ q ^ k * m := hdecomp.symm ▸ dvd_mul_of_dvd_right hra 2
      have hrcop : Nat.Coprime r (q ^ k) :=
        ((hr.coprime_iff_not_dvd.mpr fun hrq' =>
          hrq ((Nat.dvd_prime hq).mp hrq' |>.resolve_left hr.ne_one)).pow_right k)
      exact hrcop.dvd_of_dvd_mul_left hr2a
    have hm_le := Nat.le_of_dvd (by have := hq.two_le; omega) hm_dvd
    have hr_le := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hm_dvd (by have := hq.two_le; omega)) hrm
    omega
  by_contra hne
  have hlt1 := hord_lt hq₁ hq₁2 h1 hd1 hq₂ hd2 (Ne.symm hne)
  have hlt2 := hord_lt hq₂ hq₂2 h2 hd2 hq₁ hd1 hne
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H2_R2.H1 := by
  intro a ha
  by_cases ha5 : a = 5
  · subst ha5
    exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  have ha6 : 6 ≤ a := by omega
  have ha_pos : 0 < a := by omega
  let N := ((cyclotomic (2 * a) ℤ).eval 2).natAbs
  have hN_pos : 0 < N := by
    have := cyclotomic_pos (show 2 < 2 * a by omega) (2 : ℤ)
    exact Int.natAbs_pos.mpr this.ne'
  have hN_gt : a < N := a_lt_cyclotomic_eval_two a ha6
  have hN_dvd : N ∣ 2 ^ a + 1 := cyclotomic_two_mul_dvd_pow_add_one a ha_pos
  by_cases hex : ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ ¬ q ∣ 2 * a
  · obtain ⟨q, hq, hqN, hqn⟩ := hex
    have hord := prime_dvd_cyclotomic_not_dvd_order ha_pos hq hqN hqn
    exact ⟨q, hq, hqN.trans hN_dvd, (dvd_mul_left a 2).trans hord⟩
  · exfalso
    push Not at hex
    have hall : ∀ q ∈ N.primeFactors, q ∣ a := by
      intro q hq
      have hq_prime := Nat.prime_of_mem_primeFactors hq
      have hqN := Nat.dvd_of_mem_primeFactors hq
      have hq2a := hex q hq_prime hqN
      have hq2 : q ≠ 2 := by
        intro h; subst h
        exact odd_two_pow_add_one a ha_pos (hqN.trans hN_dvd)
      have hnd2 : ¬ q ∣ 2 := fun h => by
        have := Nat.le_of_dvd (by norm_num) h
        have := hq_prime.two_le
        omega
      exact (hq_prime.coprime_iff_not_dvd.mpr hnd2).dvd_of_dvd_mul_left hq2a
    rcases N.primeFactors.eq_empty_or_nonempty with h_emp | ⟨q, hq⟩
    · have hN1 : N = 1 := by
        rw [← Nat.prod_factorization_pow_eq_self hN_pos.ne', Finsupp.prod]
        simp [Nat.support_factorization, h_emp]
      rw [hN1] at hN_gt
      omega
    · have hq_prime := Nat.prime_of_mem_primeFactors hq
      have hqN := Nat.dvd_of_mem_primeFactors hq
      have hqa := hall q hq
      have hq2 : q ≠ 2 := by
        intro h; subst h
        exact odd_two_pow_add_one a ha_pos (hqN.trans hN_dvd)
      have hsupp : N.primeFactors = {q} := by
        ext r
        simp only [Finset.mem_singleton]
        constructor
        · intro hr
          exact prime_dvd_cyclotomic_dvd_unique ha_pos (Nat.prime_of_mem_primeFactors hr) hq_prime
            (Nat.dvd_of_mem_primeFactors hr) hqN (hall r hr) hqa
        · rintro rfl; exact hq
      have hno_sq : ¬ q ^ 2 ∣ N := by
        intro hsq
        have : Fact q.Prime := ⟨hq_prime⟩
        let k := (2 * a).factorization q
        let m := ordCompl[q] (2 * a)
        have h2a_ne : 2 * a ≠ 0 := by omega
        have hdecomp : q ^ k * m = 2 * a := Nat.ordProj_mul_ordCompl_eq_self (2 * a) q
        have hqm : ¬ q ∣ m := Nat.not_dvd_ordCompl hq_prime h2a_ne
        have hk_pos : 0 < k := hq_prime.factorization_pos_of_dvd h2a_ne (dvd_mul_of_dvd_right hqa 2)
        have hroot2a : (cyclotomic (q ^ k * m) (ZMod q)).IsRoot (2 : ZMod q) := by
          rw [hdecomp]
          exact eval_cyclotomic_zmod_eq_zero hqN
        have : NeZero (m : ZMod q) := ⟨mt (ZMod.natCast_eq_zero_iff m q).mp hqm⟩
        have hprim : IsPrimitiveRoot (2 : ZMod q) m :=
          isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp hroot2a
        have h2_pow_m : (2 : ZMod q) ^ m = 1 := hprim.pow_eq_one
        have hm_dvd_div : m ∣ 2 * a / q := by
          have : q ^ k * m = q * (q ^ (k - 1) * m) := by
            rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk_pos]
          rw [← hdecomp, this, Nat.mul_div_cancel_left _ hq_prime.pos]
          exact dvd_mul_left m _
        have hu_mod : 1 ≡ 2 ^ (2 * a / q) [MOD q] := by
          have hpow1 : (2 : ZMod q) ^ (2 * a / q) = 1 := by
            obtain ⟨t, ht⟩ := hm_dvd_div
            rw [ht, pow_mul, h2_pow_m, one_pow]
          rw [← ZMod.natCast_eq_natCast_iff]
          simpa using hpow1.symm
        have hgeom_dvd := cyclotomic_dvd_geom_sum_div (2 * a) q (by omega) hq_prime.one_lt
          (dvd_mul_of_dvd_right hqa 2)
        exact not_sq_dvd_geom_sum_of_odd_prime hq_prime hq2 hu_mod (hsq.trans hgeom_dvd)
      have hfac1 : N.factorization q = 1 := by
        have hpos : 0 < N.factorization q := hq_prime.factorization_pos_of_dvd hN_pos.ne' hqN
        by_contra! hne1
        have hge2 : 2 ≤ N.factorization q := by omega
        exact hno_sq ((pow_dvd_pow q hge2).trans (Nat.ordProj_dvd N q))
      have hN_eq : N = q := by
        rw [← Nat.prod_factorization_pow_eq_self hN_pos.ne', Finsupp.prod,
          show N.factorization.support = {q} by simpa [Nat.support_factorization] using hsupp,
          Finset.prod_singleton, hfac1, pow_one]
      have hq_le : q ≤ a := Nat.le_of_dvd ha_pos hqa
      linarith
