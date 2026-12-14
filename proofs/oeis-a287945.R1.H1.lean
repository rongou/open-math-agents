import OMAReductions.R_oeis_a287945_R1

/-!
# Proof of `oeis-a287945.R1.H1` (non-Wieferich case of OEIS A287945)

For every prime `p = prime(n)` with `n > 6` (so `p >= 17`) and `p^2 ∤ 2^(p-1) - 1`,
we prove that there exists a prime `q > p` with `q ∣ 2^p - 2` and `p - 1 ∣ q - 1`.

Proof outline (elementary Bang / cyclotomic bound):
1. `m := p - 1 >= 16` is even and `Φ := (Polynomial.cyclotomic m ℤ).eval 2 > 0` divides `2^m - 1`.
2. Any prime `q ∣ Φ.natAbs` either has multiplicative order `m` modulo `q` (giving `m ∣ q - 1`,
   so `q = p` or `q > p`) or has order `d < m` dividing `m`, in which case `q ∣ m` and
   `¬ q^2 ∣ Φ.natAbs` (via geometric-sum cancellation and lifting modulo `q^2`).
3. If no prime `q > p` has `m ∣ q - 1` and `q ∣ 2^p - 2`, then combining (2) with the
   non-Wieferich hypothesis `¬ p^2 ∣ 2^m - 1` forces `Φ.natAbs ∣ m * p`, so `Φ.natAbs <= p * m`.
4. Möbius inversion in `ℚ` together with the elementary lower bound
   `∏_{d=1}^m (1 - 2^(-d)) > 1 / 4` yields `2 ^ m.totient < 4 * Φ.natAbs`.
5. Combining with `m^2 <= 8 * m.totient^3` gives `2^t < 64 * t^3` (`t := m.totient`),
   so `t <= 18`, which forces `48 * m <= 210 * t`, hence `m <= 78`, `p <= 79`.
6. The finite check on primes `p ∈ [17, 79]` reduces to `p ∈ {17, 19, 23, 31, 37, 43}`,
   each solved by an explicit witness `q ∈ {257, 73, 89, 151, 73, 127}`.
-/

namespace OMA.P_oeis_a287945_R1_H1

open Polynomial Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Step 1: For `6 < n`, `pr n` is prime and at least `17`. -/
private lemma pr_prime_and_ge_17 {n : ℕ} (hn : 6 < n) :
    (OMA.S_oeis_a287945.pr n).Prime ∧ 17 ≤ OMA.S_oeis_a287945.pr n := by
  unfold OMA.S_oeis_a287945.pr
  refine ⟨Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _, ?_⟩
  have hcount : Nat.count Nat.Prime 17 = 6 := by decide
  have h17 : Nat.nth Nat.Prime 6 = 17 := by
    rw [← hcount]
    exact Nat.nth_count (by decide : Nat.Prime 17)
  rw [← h17]
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)

/-- Step 2a: For `a * b = m` with `0 < a` and `1 < b`, `Φ_m(2)` divides `∑_{j < b} (2^a)^j`. -/
private lemma cyclotomic_eval_two_dvd_geom_sum {m a b : ℕ}
    (ha : 0 < a) (hb : 1 < b) (h : a * b = m) :
    (cyclotomic m ℤ).eval 2 ∣ ∑ j ∈ Finset.range b, ((2 : ℤ) ^ a) ^ j := by
  have hm_pos : 0 < m := by
    rw [← h]
    exact Nat.mul_pos ha (by omega)
  have ha_lt : a < m := by
    rw [← h]
    exact lt_mul_of_one_lt_right ha hb
  have ha_prop : a ∈ m.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨⟨b, h.symm⟩, ha_lt⟩
  have hdvd_poly : (X ^ a - 1 : ℤ[X]) * cyclotomic m ℤ ∣ X ^ m - 1 :=
    X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ ha_prop
  have hgeom : (X ^ a - 1 : ℤ[X]) * (∑ j ∈ Finset.range b, (X ^ a) ^ j) = X ^ m - 1 := by
    rw [mul_comm, geom_sum_mul, ← pow_mul, h]
  rw [← hgeom] at hdvd_poly
  have hne : (X ^ a - 1 : ℤ[X]) ≠ 0 := by
    have hmonic : (X ^ a - C (1 : ℤ)).Monic := monic_X_pow_sub_C (1 : ℤ) ha.ne'
    simpa only [map_one] using hmonic.ne_zero
  have hdvd_sum : cyclotomic m ℤ ∣ ∑ j ∈ Finset.range b, (X ^ a) ^ j :=
    (mul_dvd_mul_iff_left hne).mp hdvd_poly
  rcases hdvd_sum with ⟨P, hP⟩
  refine ⟨P.eval 2, ?_⟩
  have hev := congr_arg (Polynomial.eval (2 : ℤ)) hP
  simpa [Polynomial.eval_mul, Polynomial.eval_finsetSum, Polynomial.eval_pow,
    Polynomial.eval_X] using hev

/-- Elementary binomial-like expansion modulo `q^2`:
`(q : ℤ)^2 ∣ (1 + a * q)^j - (1 + j * a * q)`. -/
private lemma sq_dvd_one_add_mul_pow_sub (q : ℕ) (a : ℤ) :
    ∀ j : ℕ, ((q : ℤ) ^ 2) ∣ (1 + a * (q : ℤ)) ^ j - (1 + (j : ℤ) * a * (q : ℤ))
  | 0 => by simp
  | j + 1 => by
    rcases sq_dvd_one_add_mul_pow_sub q a j with ⟨c, hc⟩
    refine ⟨c * (1 + a * (q : ℤ)) + (j : ℤ) * a ^ 2, ?_⟩
    have h1 : (1 + a * (q : ℤ)) ^ j = 1 + (j : ℤ) * a * (q : ℤ) + (q : ℤ) ^ 2 * c := by
      linarith
    rw [pow_succ, h1]
    push_cast
    ring

/-- If `q` is an odd prime and `q ∣ x - 1`, then `¬ (q : ℤ)^2 ∣ ∑_{j < q} x^j`. -/
private lemma not_sq_dvd_geom_sum_of_prime {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    {x : ℤ} (hx : (q : ℤ) ∣ x - 1) :
    ¬ ((q : ℤ) ^ 2 ∣ ∑ j ∈ Finset.range q, x ^ j) := by
  rcases hx with ⟨a, ha⟩
  have hx_eq : x = 1 + a * (q : ℤ) := by linarith
  have hterm : ((q : ℤ) ^ 2) ∣
      ∑ j ∈ Finset.range q, (x ^ j - (1 + (j : ℤ) * a * (q : ℤ))) := by
    refine Finset.dvd_sum fun j _ => ?_
    rw [hx_eq]
    exact sq_dvd_one_add_mul_pow_sub q a j
  have hsum_split :
      ∑ j ∈ Finset.range q, (x ^ j - (1 + (j : ℤ) * a * (q : ℤ))) =
        (∑ j ∈ Finset.range q, x ^ j) -
          ((q : ℤ) + (∑ j ∈ Finset.range q, (j : ℤ)) * a * (q : ℤ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, ← Finset.sum_mul, ← Finset.sum_mul]
  rw [hsum_split] at hterm
  have hsum_id : (q : ℤ) ∣ ∑ j ∈ Finset.range q, (j : ℤ) := by
    have hnat : 2 * ∑ j ∈ Finset.range q, j = q * (q - 1) := by
      simpa [mul_comm] using Finset.sum_range_id_mul_two q
    have hodd : Odd q := hq.odd_of_ne_two hq2
    rcases hodd with ⟨k, hk⟩
    have hsum_nat : ∑ j ∈ Finset.range q, j = q * k := by
      have : q - 1 = 2 * k := by omega
      rw [this] at hnat
      linarith
    refine ⟨(k : ℤ), ?_⟩
    have hcast : (∑ j ∈ Finset.range q, (j : ℤ)) = ((∑ j ∈ Finset.range q, j : ℕ) : ℤ) := by
      push_cast
      rfl
    rw [hcast, hsum_nat]
    push_cast
    rfl
  have hsq_mid : ((q : ℤ) ^ 2) ∣ (∑ j ∈ Finset.range q, (j : ℤ)) * a * (q : ℤ) := by
    rcases hsum_id with ⟨t, ht⟩
    refine ⟨t * a, ?_⟩
    rw [ht]
    ring
  intro hsq_geom
  have hsq_q : ((q : ℤ) ^ 2) ∣ (q : ℤ) := by
    have hdiff : ((q : ℤ) ^ 2) ∣
        (q : ℤ) + (∑ j ∈ Finset.range q, (j : ℤ)) * a * (q : ℤ) := by
      have := dvd_sub hsq_geom hterm
      simpa using this
    have := dvd_sub hdiff hsq_mid
    simpa using this
  have hsq_nat : q ^ 2 ∣ q := by
    have hcast : ((q ^ 2 : ℕ) : ℤ) ∣ (q : ℤ) := by
      simpa using hsq_q
    exact Int.ofNat_dvd.mp hcast
  have hle : q ^ 2 ≤ q := Nat.le_of_dvd hq.pos hsq_nat
  have hgt : q < q ^ 2 := by
    have : 2 ≤ q := hq.two_le
    nlinarith
  omega

/-- Step 2b: Positivity and divisibility of `Φ_m(2)` into `2^m - 1`. -/
private lemma cyclotomic_eval_two_pos (m : ℕ) : 0 < (cyclotomic m ℤ).eval 2 :=
  cyclotomic_pos' m (R := ℤ) (by norm_num : (1 : ℤ) < 2)

private lemma cyclotomic_eval_two_natAbs_dvd {m : ℕ} (_hm : 0 < m) :
    ((cyclotomic m ℤ).eval 2).natAbs ∣ 2 ^ m - 1 := by
  have hdvd_poly : cyclotomic m ℤ ∣ X ^ m - 1 := cyclotomic.dvd_X_pow_sub_one m ℤ
  rcases hdvd_poly with ⟨P, hP⟩
  have hev : (cyclotomic m ℤ).eval 2 ∣ (2 : ℤ) ^ m - 1 := by
    refine ⟨P.eval 2, ?_⟩
    have := congr_arg (Polynomial.eval (2 : ℤ)) hP
    simpa [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one] using this
  have hpos : 0 < (cyclotomic m ℤ).eval 2 := cyclotomic_eval_two_pos m
  have h1 : (1 : ℕ) ≤ 2 ^ m := Nat.one_le_two_pow
  have hcast : (((((cyclotomic m ℤ).eval 2).natAbs : ℕ) : ℤ)) ∣ ((2 ^ m - 1 : ℕ) : ℤ) := by
    rw [Int.natAbs_of_nonneg hpos.le, Nat.cast_sub h1]
    simpa using hev
  exact Int.ofNat_dvd.mp hcast

/-- Step 2c (Bang non-primitive divisor lemma):
If a prime `q` divides `Φ_m(2).natAbs`, then either `m ∣ q - 1`, or BOTH `q ∣ m`
and `¬ q^2 ∣ Φ_m(2).natAbs`. -/
private lemma prime_dvd_cyclotomic_eval_two_cases {m q : ℕ} (hm : 0 < m) (hq : q.Prime)
    (hq_dvd : q ∣ ((cyclotomic m ℤ).eval 2).natAbs) :
    m ∣ q - 1 ∨ (q ∣ m ∧ ¬ q ^ 2 ∣ ((cyclotomic m ℤ).eval 2).natAbs) := by
  have : Fact q.Prime := ⟨hq⟩
  have hpos_phi : 0 < (cyclotomic m ℤ).eval 2 := cyclotomic_eval_two_pos m
  have hq_dvd_int : (q : ℤ) ∣ (cyclotomic m ℤ).eval 2 := by
    have h1 := Int.ofNat_dvd.mpr hq_dvd
    rwa [Int.natAbs_of_nonneg hpos_phi.le] at h1
  have hq_dvd_mers : q ∣ 2 ^ m - 1 := dvd_trans hq_dvd (cyclotomic_eval_two_natAbs_dvd hm)
  have hq2 : q ≠ 2 := by
    intro h2
    subst h2
    have h2_pow : 2 ∣ 2 ^ m := dvd_pow_self 2 hm.ne'
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hsub : 2 ∣ 2 ^ m - (2 ^ m - 1) := Nat.dvd_sub h2_pow hq_dvd_mers
    have heq : 2 ^ m - (2 ^ m - 1) = 1 := by omega
    rw [heq] at hsub
    norm_num at hsub
  have hpow_zmod : (2 : ZMod q) ^ m = 1 := by
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hzero : ((2 ^ m - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hq_dvd_mers
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hzero
    exact hzero
  set d := orderOf (2 : ZMod q)
  have hd_dvd_m : d ∣ m := orderOf_dvd_of_pow_eq_one hpow_zmod
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_m hm
  have h2_ne_zero : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hd2
    have hge : 2 ≤ q := hq.two_le
    exact hq2 (by omega)
  have hd_dvd_qsub1 : d ∣ q - 1 := by
    have hfermat : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2_ne_zero
    exact orderOf_dvd_of_pow_eq_one hfermat
  by_cases hdm : d = m
  · left
    rwa [← hdm]
  · right
    have hd_lt : d < m := lt_of_le_of_ne (Nat.le_of_dvd hm hd_dvd_m) hdm
    set r := m / d
    have hdr : d * r = m := Nat.mul_div_cancel' hd_dvd_m
    have hr_gt1 : 1 < r := by
      by_contra hle
      have hr1 : r ≤ 1 := by omega
      have : m ≤ d := by nlinarith
      omega
    have hphi_dvd_r : (cyclotomic m ℤ).eval 2 ∣ ∑ j ∈ Finset.range r, ((2 : ℤ) ^ d) ^ j :=
      cyclotomic_eval_two_dvd_geom_sum hd_pos hr_gt1 hdr
    have hq_dvd_rsum : (q : ℤ) ∣ ∑ j ∈ Finset.range r, ((2 : ℤ) ^ d) ^ j :=
      dvd_trans hq_dvd_int hphi_dvd_r
    have hq_dvd_r : q ∣ r := by
      have hz0 : ((∑ j ∈ Finset.range r, ((2 : ℤ) ^ d) ^ j : ℤ) : ZMod q) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hq_dvd_rsum
      have hpow_d : (2 : ZMod q) ^ d = 1 := pow_orderOf_eq_one (2 : ZMod q)
      have hz1 : ((∑ j ∈ Finset.range r, ((2 : ℤ) ^ d) ^ j : ℤ) : ZMod q) = (r : ZMod q) := by
        push_cast
        simp [hpow_d]
      rw [hz1] at hz0
      exact (ZMod.natCast_eq_zero_iff r q).mp hz0
    have hq_dvd_m : q ∣ m := by
      rw [← hdr]
      exact dvd_mul_of_dvd_right hq_dvd_r d
    refine ⟨hq_dvd_m, ?_⟩
    set k := m / q
    have hkq : k * q = m := Nat.div_mul_cancel hq_dvd_m
    have hk_pos : 0 < k :=
      Nat.pos_of_ne_zero fun hk0 => by rw [hk0, zero_mul] at hkq; exact hm.ne' hkq.symm
    have hd_dvd_k : d ∣ k := by
      rcases hq_dvd_r with ⟨s, hs⟩
      refine ⟨s, ?_⟩
      have h1 : k * q = d * s * q := by
        calc k * q = m := hkq
        _ = d * r := hdr.symm
        _ = d * (q * s) := by rw [hs]
        _ = d * s * q := by ring
      exact Nat.eq_of_mul_eq_mul_right hq.pos h1
    have hphi_dvd_qsum : (cyclotomic m ℤ).eval 2 ∣ ∑ j ∈ Finset.range q, ((2 : ℤ) ^ k) ^ j :=
      cyclotomic_eval_two_dvd_geom_sum hk_pos hq.one_lt hkq
    have hpow_k : (2 : ZMod q) ^ k = 1 := by
      rcases hd_dvd_k with ⟨s, hs⟩
      rw [hs, pow_mul, pow_orderOf_eq_one, one_pow]
    have hq_dvd_xsub1 : (q : ℤ) ∣ (2 : ℤ) ^ k - 1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      rw [hpow_k, sub_self]
    have hnot_sq_sum := not_sq_dvd_geom_sum_of_prime hq hq2 hq_dvd_xsub1
    intro hsq_phi
    apply hnot_sq_sum
    have hsq_int : ((q : ℤ) ^ 2) ∣ (cyclotomic m ℤ).eval 2 := by
      have h1 : ((q ^ 2 : ℕ) : ℤ) ∣ (((cyclotomic m ℤ).eval 2).natAbs : ℤ) :=
        Int.ofNat_dvd.mpr hsq_phi
      rw [Int.natAbs_of_nonneg hpos_phi.le] at h1
      simpa using h1
    exact dvd_trans hsq_int hphi_dvd_qsum

/-- Step 3: If no prime `q > p` divides `2^p - 2` with `p - 1 ∣ q - 1`, and `p` is non-Wieferich,
then `Φ_{p-1}(2).natAbs ∣ (p - 1) * p`, hence `Φ_{p-1}(2).natAbs ≤ p * (p - 1)`. -/
private lemma cyclotomic_le_mul_of_no_witness {p : ℕ} (hp : p.Prime)
    (hnonW : ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1)
    (hno : ∀ q : ℕ, q.Prime → q ∣ 2 ^ p - 2 → p - 1 ∣ q - 1 → ¬ p < q) :
    ((cyclotomic (p - 1) ℤ).eval 2).natAbs ≤ p * (p - 1) := by
  set m := p - 1
  have hm_pos : 0 < m := by
    have := hp.two_le
    omega
  set N := ((cyclotomic m ℤ).eval 2).natAbs
  have hN_pos : 0 < N := Int.natAbs_pos.mpr (cyclotomic_eval_two_pos m).ne'
  have hmp_pos : 0 < p * m := Nat.mul_pos hp.pos hm_pos
  have hN_dvd : N ∣ p * m := by
    rw [← Nat.factorization_le_iff_dvd hN_pos.ne' hmp_pos.ne']
    intro q
    by_cases hq_prime : q.Prime
    · by_cases hq_dvd : q ∣ N
      · have hq_dvd_mers : q ∣ 2 ^ m - 1 :=
          dvd_trans hq_dvd (cyclotomic_eval_two_natAbs_dvd hm_pos)
        have hq_dvd_2p : q ∣ 2 ^ p - 2 := by
          have heq : 2 ^ p - 2 = 2 * (2 ^ m - 1) := by
            have hp1 : p = m + 1 := by
              have := hp.two_le
              omega
            have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
            conv_lhs => rw [hp1, pow_succ']
            omega
          rw [heq]
          exact dvd_mul_of_dvd_right hq_dvd_mers 2
        rcases prime_dvd_cyclotomic_eval_two_cases hm_pos hq_prime hq_dvd with
          hm_q | ⟨hq_m, hnot_sq⟩
        · have hqp : q = p := by
            have hle : q ≤ p := by
              by_contra hlt
              exact hno q hq_prime hq_dvd_2p hm_q (by omega)
            have hq_ge : m ≤ q - 1 := Nat.le_of_dvd (by have := hq_prime.two_le; omega) hm_q
            omega
          subst hqp
          have hnot_sq : ¬ q ^ 2 ∣ N := fun hsq =>
            hnonW (dvd_trans hsq (cyclotomic_eval_two_natAbs_dvd hm_pos))
          have hfac_le : N.factorization q ≤ 1 := by
            by_contra hgt
            have h2 : 2 ≤ N.factorization q := by omega
            exact hnot_sq (dvd_trans (Nat.pow_dvd_pow q h2) (Nat.ordProj_dvd N q))
          have hfac_ge : 1 ≤ (q * m).factorization q := by
            have hqd : q ∣ q * m := dvd_mul_right q m
            exact Nat.Prime.factorization_pos_of_dvd hq_prime hmp_pos.ne' hqd
          omega
        · have hfac_le : N.factorization q ≤ 1 := by
            by_contra hgt
            have h2 : 2 ≤ N.factorization q := by omega
            exact hnot_sq (dvd_trans (Nat.pow_dvd_pow q h2) (Nat.ordProj_dvd N q))
          have hfac_ge : 1 ≤ (p * m).factorization q := by
            have hqd : q ∣ p * m := dvd_mul_of_dvd_right hq_m p
            exact Nat.Prime.factorization_pos_of_dvd hq_prime hmp_pos.ne' hqd
          omega
      · simp [Nat.factorization_eq_zero_of_not_dvd hq_dvd]
    · simp [Nat.factorization_eq_zero_of_not_prime N hq_prime]
  exact Nat.le_of_dvd hmp_pos hN_dvd

/-- Step 4a: Elementary product lower bound in `ℚ`:
`∏_{d=2}^{k+1} (1 - 2^(-d)) ≥ 1/2 + 2^(-(k+1))`. -/
private lemma prod_one_sub_inv_two_pow_ge :
    ∀ k : ℕ, (1 / 2 : ℚ) + (2 : ℚ)⁻¹ ^ (k + 1) ≤
      ∏ d ∈ Finset.Icc 2 (k + 1), (1 - (2 : ℚ)⁻¹ ^ d)
  | 0 => by
    have hIcc : Finset.Icc 2 1 = ∅ := by decide
    rw [hIcc]
    norm_num
  | k + 1 => by
    have hIcc : Finset.Icc 2 (k + 1 + 1) = insert (k + 2) (Finset.Icc 2 (k + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 2 ∉ Finset.Icc 2 (k + 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.prod_insert hnotmem]
    have ih := prod_one_sub_inv_two_pow_ge k
    have hfac_nonneg : (0 : ℚ) ≤ 1 - (2 : ℚ)⁻¹ ^ (k + 2) := by
      have hpow : (2 : ℚ)⁻¹ ^ (k + 2) ≤ 1 := by
        exact pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hstep : ((1 / 2 : ℚ) + (2 : ℚ)⁻¹ ^ (k + 1)) * (1 - (2 : ℚ)⁻¹ ^ (k + 2)) ≥
        (1 / 2 : ℚ) + (2 : ℚ)⁻¹ ^ (k + 2) := by
      set u : ℚ := (2 : ℚ)⁻¹ ^ (k + 2)
      have hu_pos : 0 < u := by positivity
      have hu_le : u ≤ 1 / 4 := by
        have h1 : u = (2 : ℚ)⁻¹ ^ k * (2 : ℚ)⁻¹ ^ 2 := by
          change (2 : ℚ)⁻¹ ^ (k + 2) = (2 : ℚ)⁻¹ ^ k * (2 : ℚ)⁻¹ ^ 2
          rw [← pow_add]
        have h2 : (2 : ℚ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      have hprev : (2 : ℚ)⁻¹ ^ (k + 1) = 2 * u := by
        change (2 : ℚ)⁻¹ ^ (k + 1) = 2 * (2 : ℚ)⁻¹ ^ (k + 2)
        rw [pow_succ']
        ring
      rw [hprev]
      nlinarith
    calc (1 / 2 : ℚ) + (2 : ℚ)⁻¹ ^ (k + 1 + 1)
        ≤ ((1 / 2 : ℚ) + (2 : ℚ)⁻¹ ^ (k + 1)) * (1 - (2 : ℚ)⁻¹ ^ (k + 2)) := hstep
      _ ≤ (1 - (2 : ℚ)⁻¹ ^ (k + 2)) * ∏ d ∈ Finset.Icc 2 (k + 1), (1 - (2 : ℚ)⁻¹ ^ d) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left ih hfac_nonneg

private lemma quarter_lt_prod_Icc {m : ℕ} (hm : 0 < m) :
    (1 / 4 : ℚ) < ∏ d ∈ Finset.Icc 1 m, (1 - (2 : ℚ)⁻¹ ^ d) := by
  have hIcc : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : 1 ∉ Finset.Icc 2 m := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.prod_insert hnotmem]
  have hm_eq : m = (m - 1) + 1 := by omega
  have hge := prod_one_sub_inv_two_pow_ge (m - 1)
  rw [← hm_eq] at hge
  have hpos : (0 : ℚ) < (2 : ℚ)⁻¹ ^ m := by positivity
  have hhalf : (1 / 2 : ℚ) < ∏ d ∈ Finset.Icc 2 m, (1 - (2 : ℚ)⁻¹ ^ d) := by linarith
  have h1 : (1 - (2 : ℚ)⁻¹ ^ 1) = 1 / 2 := by norm_num
  rw [h1]
  linarith

/-- Step 4b: Möbius inversion in `ℚ` yields `2 ^ m.totient < 4 * Φ_m(2).natAbs`. -/
private lemma two_pow_totient_lt_four_mul_cyclotomic {m : ℕ} (hm : 0 < m) :
    2 ^ m.totient < 4 * ((cyclotomic m ℤ).eval 2).natAbs := by
  -- Express eval 2 (cyclotomic m ℚ) via Möbius inversion
  have hprod : ∀ n > 0, ∏ i ∈ n.divisors, (cyclotomic i ℚ).eval 2 = (2 : ℚ) ^ n - 1 := by
    intro n hn
    have h := congr_arg (Polynomial.eval (2 : ℚ)) (prod_cyclotomic_eq_X_pow_sub_one hn ℚ)
    simpa [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one] using h
  have hf_ne : ∀ n > 0, (cyclotomic n ℚ).eval 2 ≠ 0 := fun n _ =>
    (cyclotomic_pos' n (R := ℚ) (by norm_num : (1 : ℚ) < 2)).ne'
  have hg_ne : ∀ n > 0, (2 : ℚ) ^ n - 1 ≠ 0 := by
    intro n hn
    have h2 : (1 : ℚ) < (2 : ℚ) ^ n := one_lt_pow₀ (by norm_num) hn.ne'
    linarith
  have hmoeb_phi :
      ∏ x ∈ m.divisorsAntidiagonal, ((2 : ℚ) ^ x.2 - 1) ^ (μ x.1) =
        (cyclotomic m ℚ).eval 2 :=
    (prod_eq_iff_prod_pow_moebius_eq_of_nonzero hf_ne hg_ne).mp hprod m hm
  -- Express m.totient via Möbius inversion
  have hsum_tot : ∀ n : ℕ, 0 < n → ∑ i ∈ n.divisors, (i.totient : ℤ) = (n : ℤ) := by
    intro n _
    exact_mod_cast Nat.sum_totient n
  have hmoeb_tot :
      ∑ x ∈ m.divisorsAntidiagonal, μ x.1 * (x.2 : ℤ) = (m.totient : ℤ) := by
    simpa [zsmul_eq_mul] using
      (sum_eq_iff_sum_smul_moebius_eq (R := ℤ)).mp hsum_tot m hm
  -- Split `(2^d - 1) = 2^d * (1 - 2^(-d))`
  have hsplit :
      ∏ x ∈ m.divisorsAntidiagonal, ((2 : ℚ) ^ x.2 - 1) ^ (μ x.1) =
        (∏ x ∈ m.divisorsAntidiagonal, ((2 : ℚ) ^ x.2) ^ (μ x.1)) *
          (∏ x ∈ m.divisorsAntidiagonal, (1 - (2 : ℚ)⁻¹ ^ x.2) ^ (μ x.1)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [← mul_zpow]
    congr 1
    have hmul : (2 : ℚ) ^ x.2 * (2 : ℚ)⁻¹ ^ x.2 = 1 := by
      rw [← mul_pow]
      norm_num
    linarith [mul_sub ((2 : ℚ) ^ x.2) 1 ((2 : ℚ)⁻¹ ^ x.2)]
  have hpow_part :
      ∏ x ∈ m.divisorsAntidiagonal, ((2 : ℚ) ^ x.2) ^ (μ x.1) = (2 : ℚ) ^ m.totient := by
    have h1 :
        ∏ x ∈ m.divisorsAntidiagonal, ((2 : ℚ) ^ x.2) ^ (μ x.1) =
          ∏ x ∈ m.divisorsAntidiagonal, (2 : ℚ) ^ (μ x.1 * (x.2 : ℤ)) := by
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [← zpow_natCast (2 : ℚ) x.2, ← zpow_mul, mul_comm]
    have hprod_zpow : ∀ (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℤ),
        ∏ x ∈ s, (2 : ℚ) ^ (f x) = (2 : ℚ) ^ (∑ x ∈ s, f x) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
          zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    rw [h1, hprod_zpow, hmoeb_tot, zpow_natCast]
  -- Lower bound each `(1 - 2^(-d)) ^ (μ x.1)` by `1 - 2^(-d)`
  have hfrac_le :
      ∏ x ∈ m.divisorsAntidiagonal, (1 - (2 : ℚ)⁻¹ ^ x.2) ≤
        ∏ x ∈ m.divisorsAntidiagonal, (1 - (2 : ℚ)⁻¹ ^ x.2) ^ (μ x.1) := by
    refine Finset.prod_le_prod (fun x hx => ?_) (fun x hx => ?_)
    · have hx2 : 0 < x.2 := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
      have hlt : (2 : ℚ)⁻¹ ^ x.2 < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hx2.ne'
      linarith
    · have hx2 : 0 < x.2 := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
      set a : ℚ := 1 - (2 : ℚ)⁻¹ ^ x.2 with ha_def
      have ha_pos : 0 < a := by
        have hlt : (2 : ℚ)⁻¹ ^ x.2 < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hx2.ne'
        linarith
      have ha_le1 : a ≤ 1 := by
        have hpos : (0 : ℚ) ≤ (2 : ℚ)⁻¹ ^ x.2 := by positivity
        linarith
      have hmu_cases : μ x.1 = 1 ∨ μ x.1 = 0 ∨ μ x.1 = -1 := by
        have habs := abs_le.mp (ArithmeticFunction.abs_moebius_le_one (n := x.1))
        omega
      rcases hmu_cases with h1 | h0 | hm1
      · rw [h1, zpow_one]
      · rw [h0, zpow_zero]
        exact ha_le1
      · rw [hm1, zpow_neg_one]
        have hinv : 1 ≤ a⁻¹ := (one_le_inv₀ ha_pos).mpr ha_le1
        linarith
  -- Compare product over `m.divisorsAntidiagonal` with product over `Finset.Icc 1 m`
  have hprod_antidiag :
      ∏ x ∈ m.divisorsAntidiagonal, (1 - (2 : ℚ)⁻¹ ^ x.2) =
        ∏ d ∈ m.divisors, (1 - (2 : ℚ)⁻¹ ^ d) := by
    rw [Nat.prod_divisorsAntidiagonal' (f := fun _ d => 1 - (2 : ℚ)⁻¹ ^ d)]
  have hdiv_sub : m.divisors ⊆ Finset.Icc 1 m := by
    intro d hd
    rw [Finset.mem_Icc]
    exact ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd)⟩
  have hIcc_le_div :
      ∏ d ∈ Finset.Icc 1 m, (1 - (2 : ℚ)⁻¹ ^ d) ≤
        ∏ d ∈ m.divisors, (1 - (2 : ℚ)⁻¹ ^ d) := by
    rw [← Finset.prod_sdiff hdiv_sub]
    have hprod_nonneg : 0 ≤ ∏ d ∈ m.divisors, (1 - (2 : ℚ)⁻¹ ^ d) := by
      refine Finset.prod_nonneg fun d hd => ?_
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hlt : (2 : ℚ)⁻¹ ^ d < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hd_pos.ne'
      linarith
    have hsdiff_le1 : ∏ d ∈ Finset.Icc 1 m \ m.divisors, (1 - (2 : ℚ)⁻¹ ^ d) ≤ 1 := by
      refine Finset.prod_le_one (fun d hd => ?_) (fun d _ => ?_)
      · have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1).1
        have hlt : (2 : ℚ)⁻¹ ^ d < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
        linarith
      · have hpos : (0 : ℚ) ≤ (2 : ℚ)⁻¹ ^ d := by positivity
        linarith
    calc (∏ d ∈ Finset.Icc 1 m \ m.divisors, (1 - (2 : ℚ)⁻¹ ^ d)) *
          (∏ d ∈ m.divisors, (1 - (2 : ℚ)⁻¹ ^ d))
        ≤ 1 * (∏ d ∈ m.divisors, (1 - (2 : ℚ)⁻¹ ^ d)) :=
          mul_le_mul_of_nonneg_right hsdiff_le1 hprod_nonneg
      _ = ∏ d ∈ m.divisors, (1 - (2 : ℚ)⁻¹ ^ d) := one_mul _
  -- Assemble the inequality in `ℚ`
  have hq_lt : (2 : ℚ) ^ m.totient * (1 / 4 : ℚ) < (cyclotomic m ℚ).eval 2 := by
    rw [← hmoeb_phi, hsplit, hpow_part]
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ m.totient := by positivity
    have hq_prod : (1 / 4 : ℚ) < ∏ x ∈ m.divisorsAntidiagonal, (1 - (2 : ℚ)⁻¹ ^ x.2) ^ (μ x.1) :=
      lt_of_lt_of_le (quarter_lt_prod_Icc hm) (hIcc_le_div.trans (hprod_antidiag ▸ hfrac_le))
    exact mul_lt_mul_of_pos_left hq_prod h2pos
  -- Cast `(cyclotomic m ℚ).eval 2 = ((cyclotomic m ℤ).eval 2).natAbs`
  have hcast_phi : (cyclotomic m ℚ).eval 2 = ((((cyclotomic m ℤ).eval 2).natAbs : ℕ) : ℚ) := by
    have hmap : Polynomial.map (Int.castRingHom ℚ) (cyclotomic m ℤ) = cyclotomic m ℚ :=
      map_cyclotomic_int m ℚ
    have hev : (cyclotomic m ℚ).eval 2 = (((cyclotomic m ℤ).eval 2 : ℤ) : ℚ) := by
      rw [← hmap]
      simpa using (Polynomial.eval_map_apply (Int.castRingHom ℚ) (2 : ℤ) (p := cyclotomic m ℤ))
    have hpos_int : 0 < (cyclotomic m ℤ).eval 2 := cyclotomic_eval_two_pos m
    have habs : ((((cyclotomic m ℤ).eval 2).natAbs : ℕ) : ℤ) = (cyclotomic m ℤ).eval 2 :=
      Int.natAbs_of_nonneg hpos_int.le
    rw [hev]
    conv_lhs => rw [← habs, Int.cast_natCast]
  rw [hcast_phi] at hq_lt
  have hq_lt4 : ((2 ^ m.totient : ℕ) : ℚ) < ((4 * ((cyclotomic m ℤ).eval 2).natAbs : ℕ) : ℚ) := by
    push_cast
    linarith
  exact_mod_cast hq_lt4

/-- Step 5a: For any integer `c >= 1` not divisible by `2` or `3`, `c^2 <= c.totient^3`. -/
private lemma sq_le_totient_cube_of_ge_five :
    ∀ c : ℕ, 0 < c → ¬ 2 ∣ c → ¬ 3 ∣ c → c ^ 2 ≤ c.totient ^ 3 := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro hc h2 h3
    by_cases hc1 : c = 1
    · subst hc1; decide
    · set q := c.minFac
      have hq : q.Prime := Nat.minFac_prime hc1
      have hq_dvd : q ∣ c := Nat.minFac_dvd c
      have hq5 : 5 ≤ q := by
        have hq2 : q ≠ 2 := fun h => h2 (h ▸ hq_dvd)
        have hq3 : q ≠ 3 := fun h => h3 (h ▸ hq_dvd)
        have hge2 : 2 ≤ q := hq.two_le
        have hq4 : q ≠ 4 := fun h => by rw [h] at hq; norm_num at hq
        omega
      set e := c.factorization q
      have he_pos : 0 < e := Nat.Prime.factorization_pos_of_dvd hq hc.ne' hq_dvd
      set a := q ^ c.factorization q
      set b := c / q ^ c.factorization q
      have hab : a * b = c := Nat.ordProj_mul_ordCompl_eq_self c q
      have hb_pos : 0 < b := Nat.ordCompl_pos q hc.ne'
      have hcop : Nat.Coprime a b :=
        Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hq hc.ne')
      have ha_gt1 : 1 < a := one_lt_pow₀ hq.one_lt he_pos.ne'
      have hb_lt : b < c := by
        rw [← hab]
        exact lt_mul_of_one_lt_left hb_pos ha_gt1
      have hb2 : ¬ 2 ∣ b := fun hd => h2 (hab ▸ dvd_mul_of_dvd_right hd a)
      have hb3 : ¬ 3 ∣ b := fun hd => h3 (hab ▸ dvd_mul_of_dvd_right hd a)
      have ih_b : b ^ 2 ≤ b.totient ^ 3 := ih b hb_lt hb_pos hb2 hb3
      have ha_ineq : a ^ 2 ≤ a.totient ^ 3 := by
        change (q ^ e) ^ 2 ≤ (Nat.totient (q ^ e)) ^ 3
        rw [Nat.totient_prime_pow hq he_pos]
        have hq_cube : q ^ 2 ≤ (q - 1) ^ 3 := by
          have : q = (q - 1) + 1 := by omega
          have hsq1 : (q - 1) ^ 2 ≥ 16 := by nlinarith
          nlinarith
        have hpow_le : q ^ (2 * (e - 1)) ≤ q ^ (3 * (e - 1)) :=
          Nat.pow_le_pow_right hq.pos (by omega)
        have h1 : (q ^ e) ^ 2 = q ^ (2 * (e - 1)) * q ^ 2 := by
          rw [← pow_mul, ← pow_add]
          congr 1
          omega
        have h2 : (q ^ (e - 1) * (q - 1)) ^ 3 = q ^ (3 * (e - 1)) * (q - 1) ^ 3 := by
          rw [mul_pow, ← pow_mul]
          congr 1
          ring_nf
        rw [h1, h2]
        exact Nat.mul_le_mul hpow_le hq_cube
      rw [← hab, mul_pow, Nat.totient_mul hcop, mul_pow]
      exact Nat.mul_le_mul ha_ineq ih_b

/-- Step 5b: Universal elementary bound `m^2 <= 8 * m.totient^3` for all `m >= 1`. -/
private lemma sq_le_eight_mul_totient_cube {m : ℕ} (hm : 0 < m) :
    m ^ 2 ≤ 8 * m.totient ^ 3 := by
  set a := 2 ^ m.factorization 2
  set r := m / 2 ^ m.factorization 2
  have har : a * r = m := Nat.ordProj_mul_ordCompl_eq_self m 2
  have hr_pos : 0 < r := Nat.ordCompl_pos 2 hm.ne'
  have hr2 : ¬ 2 ∣ r := Nat.not_dvd_ordCompl Nat.prime_two hm.ne'
  have hcop_ar : Nat.Coprime a r :=
    Nat.Coprime.pow_left _ (Nat.coprime_ordCompl Nat.prime_two hm.ne')
  set b := 3 ^ r.factorization 3
  set c := r / 3 ^ r.factorization 3
  have hbc : b * c = r := Nat.ordProj_mul_ordCompl_eq_self r 3
  have hc_pos : 0 < c := Nat.ordCompl_pos 3 hr_pos.ne'
  have hc2 : ¬ 2 ∣ c := fun hd => hr2 (hbc ▸ dvd_mul_of_dvd_right hd b)
  have hc3 : ¬ 3 ∣ c := Nat.not_dvd_ordCompl Nat.prime_three hr_pos.ne'
  have hcop_bc : Nat.Coprime b c :=
    Nat.Coprime.pow_left _ (Nat.coprime_ordCompl Nat.prime_three hr_pos.ne')
  have ha_ineq : a ^ 2 ≤ 4 * a.totient ^ 3 := by
    change (2 ^ (m.factorization 2)) ^ 2 ≤ 4 * (Nat.totient (2 ^ (m.factorization 2))) ^ 3
    cases h : m.factorization 2 with
    | zero => decide
    | succ k =>
      rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos k), Nat.succ_sub_one]
      have h1 : (2 ^ (k + 1)) ^ 2 = 4 * 2 ^ (2 * k) := by
        rw [← pow_mul]
        have : 4 * 2 ^ (2 * k) = 2 ^ (2 * k + 2) := by
          rw [pow_add]
          ring
        rw [this]
        congr 1
        omega
      have h2 : 4 * (2 ^ k * (2 - 1)) ^ 3 = 4 * 2 ^ (3 * k) := by
        simp only [Nat.reduceSub, mul_one, ← pow_mul]
        congr 2
        omega
      rw [h1, h2]
      exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) (by omega))
  have hb_ineq : b ^ 2 ≤ 2 * b.totient ^ 3 := by
    change (3 ^ (r.factorization 3)) ^ 2 ≤ 2 * (Nat.totient (3 ^ (r.factorization 3))) ^ 3
    cases h : r.factorization 3 with
    | zero => decide
    | succ k =>
      rw [Nat.totient_prime_pow Nat.prime_three (Nat.succ_pos k), Nat.succ_sub_one]
      have h1 : (3 ^ (k + 1)) ^ 2 = 9 * 3 ^ (2 * k) := by
        rw [← pow_mul]
        have : 9 * 3 ^ (2 * k) = 3 ^ (2 * k + 2) := by
          rw [pow_add]
          ring
        rw [this]
        congr 1
        omega
      have h2 : 2 * (3 ^ k * (3 - 1)) ^ 3 = 16 * 3 ^ (3 * k) := by
        have : (3 ^ k * 2) ^ 3 = 8 * 3 ^ (3 * k) := by
          rw [mul_pow, ← pow_mul]
          ring_nf
        simpa [Nat.reduceSub, this] using (by ring : 2 * (8 * 3 ^ (3 * k)) = 16 * 3 ^ (3 * k))
      rw [h1, h2]
      exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by decide) (by omega))
  have hc_ineq : c ^ 2 ≤ c.totient ^ 3 := sq_le_totient_cube_of_ge_five c hc_pos hc2 hc3
  have hr_ineq : r ^ 2 ≤ 2 * r.totient ^ 3 := by
    rw [← hbc, mul_pow, Nat.totient_mul hcop_bc, mul_pow]
    calc b ^ 2 * c ^ 2 ≤ (2 * b.totient ^ 3) * c.totient ^ 3 := Nat.mul_le_mul hb_ineq hc_ineq
      _ = 2 * (b.totient ^ 3 * c.totient ^ 3) := by ring
  rw [← har, mul_pow, Nat.totient_mul hcop_ar, mul_pow]
  calc a ^ 2 * r ^ 2 ≤ (4 * a.totient ^ 3) * (2 * r.totient ^ 3) :=
        Nat.mul_le_mul ha_ineq hr_ineq
    _ = 8 * (a.totient ^ 3 * r.totient ^ 3) := by ring

/-- Step 5c: `64 * t^3 < 2^t` for all `t >= 19`. -/
private lemma sixty_four_mul_cube_lt_two_pow :
    ∀ t : ℕ, 19 ≤ t → 64 * t ^ 3 < 2 ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk2 : 19 * 19 ≤ k * k := Nat.mul_le_mul hk hk
    have hstep : 64 * (k + 1) ^ 3 ≤ 2 * (64 * k ^ 3) := by nlinarith
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    omega

/-- Step 5d: If `0 < m` and `m.totient <= 18`, then `m <= 78`. -/
private lemma le_78_of_totient_le_18 {m : ℕ} (hm : 0 < m) (ht : m.totient ≤ 18) : m ≤ 78 := by
  set a := 2 ^ m.factorization 2
  set r1 := m / 2 ^ m.factorization 2
  have har1 : a * r1 = m := Nat.ordProj_mul_ordCompl_eq_self m 2
  have hr1_pos : 0 < r1 := Nat.ordCompl_pos 2 hm.ne'
  have hr1_2 : ¬ 2 ∣ r1 := Nat.not_dvd_ordCompl Nat.prime_two hm.ne'
  have hcop_ar1 : Nat.Coprime a r1 :=
    Nat.Coprime.pow_left _ (Nat.coprime_ordCompl Nat.prime_two hm.ne')
  set b := 3 ^ r1.factorization 3
  set r2 := r1 / 3 ^ r1.factorization 3
  have hbr2 : b * r2 = r1 := Nat.ordProj_mul_ordCompl_eq_self r1 3
  have hr2_pos : 0 < r2 := Nat.ordCompl_pos 3 hr1_pos.ne'
  have hr2_2 : ¬ 2 ∣ r2 := fun hd => hr1_2 (hbr2 ▸ dvd_mul_of_dvd_right hd b)
  have hr2_3 : ¬ 3 ∣ r2 := Nat.not_dvd_ordCompl Nat.prime_three hr1_pos.ne'
  have hcop_br2 : Nat.Coprime b r2 :=
    Nat.Coprime.pow_left _ (Nat.coprime_ordCompl Nat.prime_three hr1_pos.ne')
  set c := 5 ^ r2.factorization 5
  set r := r2 / 5 ^ r2.factorization 5
  have hcr : c * r = r2 := Nat.ordProj_mul_ordCompl_eq_self r2 5
  have hr_pos : 0 < r := Nat.ordCompl_pos 5 hr2_pos.ne'
  have hr_2 : ¬ 2 ∣ r := fun hd => hr2_2 (hcr ▸ dvd_mul_of_dvd_right hd c)
  have hr_3 : ¬ 3 ∣ r := fun hd => hr2_3 (hcr ▸ dvd_mul_of_dvd_right hd c)
  have hr_5 : ¬ 5 ∣ r := Nat.not_dvd_ordCompl (by norm_num : Nat.Prime 5) hr2_pos.ne'
  have hcop_cr : Nat.Coprime c r :=
    Nat.Coprime.pow_left _ (Nat.coprime_ordCompl (by norm_num : Nat.Prime 5) hr2_pos.ne')
  have htot_eq : m.totient = a.totient * (b.totient * (c.totient * r.totient)) := by
    rw [← har1, Nat.totient_mul hcop_ar1, ← hbr2, Nat.totient_mul hcop_br2,
      ← hcr, Nat.totient_mul hcop_cr]
  have hr_tot_le : r.totient ≤ 18 := by
    have ha_pos : 0 < a.totient := Nat.totient_pos.mpr (by positivity)
    have hb_pos : 0 < b.totient := Nat.totient_pos.mpr (by positivity)
    have hc_pos : 0 < c.totient := Nat.totient_pos.mpr (by positivity)
    have h1 : 1 ≤ a.totient * b.totient * c.totient := by
      have : 0 < a.totient * b.totient * c.totient := by positivity
      omega
    have h2 : r.totient ≤ m.totient := by
      rw [htot_eq]
      nlinarith
    omega
  have ha_le : a ≤ 2 * a.totient := by
    change 2 ^ m.factorization 2 ≤ 2 * (2 ^ m.factorization 2).totient
    cases m.factorization 2 with
    | zero => norm_num
    | succ k =>
      rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos k), Nat.succ_sub_one]
      simp [pow_succ']
  have hb_le : 2 * b ≤ 3 * b.totient := by
    change 2 * 3 ^ r1.factorization 3 ≤ 3 * (3 ^ r1.factorization 3).totient
    cases r1.factorization 3 with
    | zero => norm_num
    | succ k =>
      rw [Nat.totient_prime_pow Nat.prime_three (Nat.succ_pos k), Nat.succ_sub_one]
      have : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ']
      rw [this]
      omega
  have hc_le : 4 * c ≤ 5 * c.totient := by
    change 4 * 5 ^ r2.factorization 5 ≤ 5 * (5 ^ r2.factorization 5).totient
    cases r2.factorization 5 with
    | zero => norm_num
    | succ k =>
      rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 5) (Nat.succ_pos k), Nat.succ_sub_one]
      have : 5 ^ (k + 1) = 5 * 5 ^ k := by rw [pow_succ']
      rw [this]
      omega
  have hr_le : 6 * r ≤ 7 * r.totient := by
    by_cases hr1 : r = 1
    · rw [hr1]; norm_num
    · set q := r.minFac
      have hq : q.Prime := Nat.minFac_prime hr1
      have hq_dvd : q ∣ r := Nat.minFac_dvd r
      have hq7 : 7 ≤ q := by
        have hq2 : q ≠ 2 := fun h => hr_2 (h ▸ hq_dvd)
        have hq3 : q ≠ 3 := fun h => hr_3 (h ▸ hq_dvd)
        have hq5 : q ≠ 5 := fun h => hr_5 (h ▸ hq_dvd)
        have hq4 : q ≠ 4 := fun h => by rw [h] at hq; norm_num at hq
        have hq6 : q ≠ 6 := fun h => by rw [h] at hq; norm_num at hq
        have := hq.two_le
        omega
      set e := r.factorization q
      have he_pos : 0 < e := Nat.Prime.factorization_pos_of_dvd hq hr_pos.ne' hq_dvd
      set s := r / q ^ e
      have hqs : q ^ e * s = r := Nat.ordProj_mul_ordCompl_eq_self r q
      have hs_pos : 0 < s := Nat.ordCompl_pos q hr_pos.ne'
      have hcop_qs : Nat.Coprime (q ^ e) s :=
        Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hq hr_pos.ne')
      have hs1 : s = 1 := by
        by_contra hs_ne
        set q' := s.minFac
        have hq' : q'.Prime := Nat.minFac_prime hs_ne
        have hq'_dvd : q' ∣ s := Nat.minFac_dvd s
        have hq'_dvd_r : q' ∣ r := hqs ▸ dvd_mul_of_dvd_right hq'_dvd (q ^ e)
        have hq'7 : 7 ≤ q' := by
          have hq'2 : q' ≠ 2 := fun h => hr_2 (h ▸ hq'_dvd_r)
          have hq'3 : q' ≠ 3 := fun h => hr_3 (h ▸ hq'_dvd_r)
          have hq'5 : q' ≠ 5 := fun h => hr_5 (h ▸ hq'_dvd_r)
          have hq'4 : q' ≠ 4 := fun h => by rw [h] at hq'; norm_num at hq'
          have hq'6 : q' ≠ 6 := fun h => by rw [h] at hq'; norm_num at hq'
          have := hq'.two_le
          omega
        have hqe_tot : 6 ≤ (q ^ e).totient := by
          rw [Nat.totient_prime_pow hq he_pos]
          have : 1 ≤ q ^ (e - 1) := Nat.one_le_pow _ _ hq.pos
          have hq_sub : 6 ≤ q - 1 := by omega
          nlinarith
        have hs_tot : 6 ≤ s.totient := by
          have hdvd_tot : q'.totient ∣ s.totient := Nat.totient_dvd_of_dvd hq'_dvd
          have hle_tot : q'.totient ≤ s.totient :=
            Nat.le_of_dvd (Nat.totient_pos.mpr hs_pos) hdvd_tot
          rw [Nat.totient_prime hq'] at hle_tot
          omega
        have hrtot_mul : r.totient = (q ^ e).totient * s.totient := by
          rw [← hqs, Nat.totient_mul hcop_qs]
        nlinarith
      have hr_eq : r = q ^ e := by
        rw [← hqs, hs1, mul_one]
      rw [hr_eq, Nat.totient_prime_pow hq he_pos]
      have hqe_eq : q ^ e = q ^ (e - 1) * q := by
        have he1 : e = (e - 1) + 1 := by omega
        conv_lhs => rw [he1, pow_succ]
      rw [hqe_eq]
      have h67 : 6 * q ≤ 7 * (q - 1) := by omega
      have : 6 * (q ^ (e - 1) * q) = q ^ (e - 1) * (6 * q) := by ring
      have h2 : 7 * (q ^ (e - 1) * (q - 1)) = q ^ (e - 1) * (7 * (q - 1)) := by ring
      rw [this, h2]
      exact Nat.mul_le_mul_left _ h67
  have hmul48 : 48 * m ≤ 210 * m.totient := by
    have hm_eq : m = a * (b * (c * r)) := by rw [← har1, ← hbr2, ← hcr]
    rw [htot_eq, hm_eq]
    have h1 : 24 * (c * r) ≤ 35 * (c.totient * r.totient) := by
      have := Nat.mul_le_mul hc_le hr_le
      linarith
    have h2 : 48 * (b * (c * r)) ≤ 105 * (b.totient * (c.totient * r.totient)) := by
      have := Nat.mul_le_mul hb_le h1
      linarith
    have h3 := Nat.mul_le_mul ha_le h2
    linarith
  omega

/-- Step 6a: Finite check on primes `17 <= p <= 79`. -/
private lemma prime_mem_17_to_79 {p : ℕ} (hp : p.Prime) (h1 : 17 ≤ p) (h2 : p ≤ 79) :
    p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨
    p = 47 ∨ p = 53 ∨ p = 59 ∨ p = 61 ∨ p = 67 ∨ p = 71 ∨ p = 73 ∨ p = 79 := by
  interval_cases p <;> (try norm_num at hp) <;> simp

private lemma small_prime_candidates {p : ℕ} (hp : p.Prime) (h1 : 17 ≤ p) (h2 : p ≤ 79)
    (ht : (p - 1).totient ≤ 18) (hbound : 2 ^ (p - 1).totient < 4 * p * (p - 1)) :
    p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 31 ∨ p = 37 ∨ p = 43 := by
  have hmem := prime_mem_17_to_79 hp h1 h2
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · left; rfl
  · right; left; rfl
  · right; right; left; rfl
  · -- p = 29: φ(28) = 12, 2^12 = 4096 ≥ 3248
    exfalso
    have hφ : (28 : ℕ).totient = 12 := by
      have : (28 : ℕ) = 2 ^ 2 * 7 := by norm_num
      rw [this, Nat.totient_mul (by norm_num),
        Nat.totient_prime_pow Nat.prime_two (by norm_num),
        Nat.totient_prime (by norm_num : Nat.Prime 7)]
      norm_num
    norm_num [hφ] at hbound
  · right; right; right; left; rfl
  · right; right; right; right; left; rfl
  · -- p = 41: φ(40) = 16, 2^16 = 65536 ≥ 6560
    exfalso
    have hφ : (40 : ℕ).totient = 16 := by
      have : (40 : ℕ) = 2 ^ 3 * 5 := by norm_num
      rw [this, Nat.totient_mul (by norm_num),
        Nat.totient_prime_pow Nat.prime_two (by norm_num),
        Nat.totient_prime (by norm_num : Nat.Prime 5)]
      norm_num
    norm_num [hφ] at hbound
  · right; right; right; right; right; rfl
  · -- p = 47: φ(46) = 22 > 18
    exfalso
    have hφ : (46 : ℕ).totient = 22 := by
      have : (46 : ℕ) = 2 * 23 := by norm_num
      rw [this, Nat.totient_mul (by norm_num),
        Nat.totient_prime Nat.prime_two,
        Nat.totient_prime (by norm_num : Nat.Prime 23)]
    norm_num [hφ] at ht
  · -- p = 53: φ(52) = 24 > 18
    exfalso
    have hφ : (52 : ℕ).totient = 24 := by
      have : (52 : ℕ) = 2 ^ 2 * 13 := by norm_num
      rw [this, Nat.totient_mul (by norm_num),
        Nat.totient_prime_pow Nat.prime_two (by norm_num),
        Nat.totient_prime (by norm_num : Nat.Prime 13)]
      norm_num
    norm_num [hφ] at ht
  · -- p = 59: φ(58) = 28 > 18
    exfalso
    have hφ : (58 : ℕ).totient = 28 := by
      have : (58 : ℕ) = 2 * 29 := by norm_num
      rw [this, Nat.totient_mul (by norm_num),
        Nat.totient_prime Nat.prime_two,
        Nat.totient_prime (by norm_num : Nat.Prime 29)]
    norm_num [hφ] at ht
  · -- p = 61: φ(60) = 16, 2^16 = 65536 ≥ 14640
    exfalso
    have hφ : (60 : ℕ).totient = 16 := by
      have : (60 : ℕ) = 2 ^ 2 * (3 * 5) := by norm_num
      rw [this, Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
        Nat.totient_prime_pow Nat.prime_two (by norm_num),
        Nat.totient_prime Nat.prime_three,
        Nat.totient_prime (by norm_num : Nat.Prime 5)]
      norm_num
    norm_num [hφ] at hbound
  · -- p = 67: φ(66) = 20 > 18
    exfalso
    have hφ : (66 : ℕ).totient = 20 := by
      have : (66 : ℕ) = 2 * (3 * 11) := by norm_num
      rw [this, Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
        Nat.totient_prime Nat.prime_two, Nat.totient_prime Nat.prime_three,
        Nat.totient_prime (by norm_num : Nat.Prime 11)]
    norm_num [hφ] at ht
  · -- p = 71: φ(70) = 24 > 18
    exfalso
    have hφ : (70 : ℕ).totient = 24 := by
      have : (70 : ℕ) = 2 * (5 * 7) := by norm_num
      rw [this, Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
        Nat.totient_prime Nat.prime_two,
        Nat.totient_prime (by norm_num : Nat.Prime 5),
        Nat.totient_prime (by norm_num : Nat.Prime 7)]
    norm_num [hφ] at ht
  · -- p = 73: φ(72) = 24 > 18
    exfalso
    have hφ : (72 : ℕ).totient = 24 := by
      have : (72 : ℕ) = 2 ^ 3 * 3 ^ 2 := by norm_num
      rw [this, Nat.totient_mul (by norm_num),
        Nat.totient_prime_pow Nat.prime_two (by norm_num),
        Nat.totient_prime_pow Nat.prime_three (by norm_num)]
      norm_num
    norm_num [hφ] at ht
  · -- p = 79: φ(78) = 24 > 18
    exfalso
    have hφ : (78 : ℕ).totient = 24 := by
      have : (78 : ℕ) = 2 * (3 * 13) := by norm_num
      rw [this, Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
        Nat.totient_prime Nat.prime_two, Nat.totient_prime Nat.prime_three,
        Nat.totient_prime (by norm_num : Nat.Prime 13)]
    norm_num [hφ] at ht

/-- Helper: if `q ∣ 2^d - 1` and `d ∣ p - 1`, then `q ∣ 2^p - 2`. -/
private lemma dvd_two_pow_sub_two_of_dvd_mersenne {p d q : ℕ}
    (hp : 1 ≤ p) (hd : d ∣ p - 1) (hq : q ∣ 2 ^ d - 1) :
    q ∣ 2 ^ p - 2 := by
  have heq : 2 ^ p - 2 = 2 * (2 ^ (p - 1) - 1) := by
    have h1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
    have hp1 : p = (p - 1) + 1 := by omega
    conv_lhs => rw [hp1, pow_succ']
    omega
  rw [heq]
  have hdvd_mers : 2 ^ d - 1 ∣ 2 ^ (p - 1) - 1 := by
    rcases hd with ⟨k, hk⟩
    rw [hk, pow_mul]
    have hpow : ∀ n : ℕ, 2 ^ d - 1 ∣ (2 ^ d) ^ n - 1 := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        have h1 : 1 ≤ (2 ^ d) ^ m := Nat.one_le_pow _ _ (by positivity)
        have h2 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        have h3 : 1 ≤ (2 ^ d) ^ (m + 1) := Nat.one_le_pow _ _ (by positivity)
        have hstep : (2 ^ d) ^ (m + 1) - 1 =
            (2 ^ d) ^ m * (2 ^ d - 1) + ((2 ^ d) ^ m - 1) := by
          zify [h1, h2, h3]
          rw [pow_succ]
          ring
        rw [hstep]
        exact dvd_add (dvd_mul_left _ _) ih
    exact hpow k
  exact dvd_mul_of_dvd_right (dvd_trans hq hdvd_mers) 2

/-- Step 6b: Explicit witnesses for the 6 exceptional small primes. -/
private lemma small_prime_witness {p : ℕ}
    (hp : p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 31 ∨ p = 37 ∨ p = 43) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ p - 2 ∧ p - 1 ∣ q - 1 ∧ p < q := by
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨257, by norm_num, dvd_two_pow_sub_two_of_dvd_mersenne (by norm_num) (d := 16)
      (by norm_num) (by norm_num), by norm_num, by norm_num⟩
  · exact ⟨73, by norm_num, dvd_two_pow_sub_two_of_dvd_mersenne (by norm_num) (d := 9)
      (by norm_num) (by norm_num), by norm_num, by norm_num⟩
  · exact ⟨89, by norm_num, dvd_two_pow_sub_two_of_dvd_mersenne (by norm_num) (d := 11)
      (by norm_num) (by norm_num), by norm_num, by norm_num⟩
  · exact ⟨151, by norm_num, dvd_two_pow_sub_two_of_dvd_mersenne (by norm_num) (d := 15)
      (by norm_num) (by norm_num), by norm_num, by norm_num⟩
  · exact ⟨73, by norm_num, dvd_two_pow_sub_two_of_dvd_mersenne (by norm_num) (d := 9)
      (by norm_num) (by norm_num), by norm_num, by norm_num⟩
  · exact ⟨127, by norm_num, dvd_two_pow_sub_two_of_dvd_mersenne (by norm_num) (d := 7)
      (by norm_num) (by norm_num), by norm_num, by norm_num⟩

end OMA.P_oeis_a287945_R1_H1

theorem OMA.solution : OMA.R_oeis_a287945_R1.H1 := by
  intro n hn hnonW
  set p := OMA.S_oeis_a287945.pr n
  have ⟨hp, hp17⟩ := OMA.P_oeis_a287945_R1_H1.pr_prime_and_ge_17 hn
  by_contra hno_ex
  push Not at hno_ex
  have hno : ∀ q : ℕ, q.Prime → q ∣ 2 ^ p - 2 → p - 1 ∣ q - 1 → ¬ p < q := by
    intro q hq hdvd hmod hlt
    exact hlt.not_ge (hno_ex q hq hdvd hmod)
  have hm_pos : 0 < p - 1 := by omega
  have hupper : ((Polynomial.cyclotomic (p - 1) ℤ).eval 2).natAbs ≤ p * (p - 1) :=
    OMA.P_oeis_a287945_R1_H1.cyclotomic_le_mul_of_no_witness hp hnonW hno
  have hlower : 2 ^ (p - 1).totient < 4 * ((Polynomial.cyclotomic (p - 1) ℤ).eval 2).natAbs :=
    OMA.P_oeis_a287945_R1_H1.two_pow_totient_lt_four_mul_cyclotomic hm_pos
  have hbound : 2 ^ (p - 1).totient < 4 * p * (p - 1) := by
    have : 4 * ((Polynomial.cyclotomic (p - 1) ℤ).eval 2).natAbs ≤ 4 * p * (p - 1) := by
      nlinarith
    omega
  have hsq : (p - 1) ^ 2 ≤ 8 * (p - 1).totient ^ 3 :=
    OMA.P_oeis_a287945_R1_H1.sq_le_eight_mul_totient_cube hm_pos
  have h64 : 2 ^ (p - 1).totient < 64 * (p - 1).totient ^ 3 := by
    have h4pm : 4 * p * (p - 1) ≤ 8 * (p - 1) ^ 2 := by
      have : p ≤ 2 * (p - 1) := by omega
      nlinarith
    omega
  have ht_le : (p - 1).totient ≤ 18 := by
    by_contra hgt
    have h19 : 19 ≤ (p - 1).totient := by omega
    have := OMA.P_oeis_a287945_R1_H1.sixty_four_mul_cube_lt_two_pow _ h19
    omega
  have hm_le78 : p - 1 ≤ 78 :=
    OMA.P_oeis_a287945_R1_H1.le_78_of_totient_le_18 hm_pos ht_le
  have hp_le : p ≤ 79 := by omega
  have hp_small :=
    OMA.P_oeis_a287945_R1_H1.small_prime_candidates hp hp17 hp_le ht_le hbound
  rcases OMA.P_oeis_a287945_R1_H1.small_prime_witness hp_small with ⟨q, hq, hdvd, hmod, hlt⟩
  exact hno q hq hdvd hmod hlt
