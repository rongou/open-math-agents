import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1_H2_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R6.H3.R1.H2.R2.H1

For each `j ∈ Finset.range e`, let `x_j = 2 ^ (q ^ (j + 1) * b)` and
`N_j = (x_j ^ q + 1) / (x_j + 1)`. Using the alternating geometric sum and the binomial
expansion of `(q * m - 1) ^ q + 1`, we show that `N_j` has a prime divisor `p_j` not dividing
`x_j + 1`. Then `-x_j` has multiplicative order `q` modulo `p_j`, giving `q ∣ p_j - 1`.
Moreover, `p_j ∣ 2 ^ (q ^ (e + 1) * b) + 1`, and for `j₁ < j₂` we have `p_{j₁} ∣ x_{j₂} + 1`
while `p_{j₂} ∤ x_{j₂} + 1`, so the `e` primes `p_0, ..., p_{e - 1}` are pairwise distinct.
-/

open Finset

private lemma pow_add_one_dvd_pow_mul_add_one (a m : ℕ) (hm : Odd m) :
    a + 1 ∣ a ^ m + 1 := by
  have hZ : ((a : ℤ) + 1) ∣ (a : ℤ) ^ m + 1 := by
    have h := hm.nat_add_dvd_pow_add_pow a 1
    simpa using Int.natCast_dvd_natCast.mpr h
  exact Int.natCast_dvd_natCast.mp (by simpa using hZ)

private lemma exists_prime_dvd_quot_not_dvd (x q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (hxq : q < x) (hx2 : 2 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ p ∣ (x ^ q + 1) / (x + 1) ∧ ¬ p ∣ x + 1 := by
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hq_odd : Odd q := hq.odd_of_ne_two hq2
  have hdvd : x + 1 ∣ x ^ q + 1 := pow_add_one_dvd_pow_mul_add_one x q hq_odd
  set N : ℕ := (x ^ q + 1) / (x + 1) with hNdef
  have hNmul : (x + 1) * N = x ^ q + 1 := Nat.mul_div_cancel' hdvd
  by_contra hnone
  push_neg at hnone
  -- Every prime factor of N divides x + 1, hence must equal q
  have hall_q : ∀ p : ℕ, p.Prime → p ∣ N → p = q := by
    intro p hp hpN
    have hpx : p ∣ x + 1 := hnone p hp hpN
    have : Fact p.Prime := ⟨hp⟩
    -- Alternating sum identity: (x + 1) * N = x^q + 1 = (x + 1) * ∑_{i<q} (-1)^i x^i in ℤ
    have hgeom : ((x : ℤ) + 1) * (∑ i ∈ Finset.range q, (-1 : ℤ) ^ i * (x : ℤ) ^ i) =
        (x : ℤ) ^ q + 1 := by
      have hsum : (∑ i ∈ Finset.range q, (- (x : ℤ)) ^ i) * (-(x : ℤ) - 1) =
          (-(x : ℤ)) ^ q - 1 := geom_sum_mul (-(x : ℤ)) q
      have hpow : (-(x : ℤ)) ^ q = -((x : ℤ) ^ q) := hq_odd.neg_pow (x : ℤ)
      have hterm : ∑ i ∈ Finset.range q, (-1 : ℤ) ^ i * (x : ℤ) ^ i =
          ∑ i ∈ Finset.range q, (-(x : ℤ)) ^ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_pow]; simp
      rw [hterm]
      rw [hpow] at hsum
      linear_combination -hsum
    have hNZ : (N : ℤ) = ∑ i ∈ Finset.range q, (-1 : ℤ) ^ i * (x : ℤ) ^ i := by
      have h1 : ((x : ℤ) + 1) * (N : ℤ) = (x : ℤ) ^ q + 1 := by exact_mod_cast hNmul
      have hx0 : ((x : ℤ) + 1) ≠ 0 := by positivity
      exact mul_left_cancel₀ hx0 (h1.trans hgeom.symm)
    have hx_mod : (x : ZMod p) = -1 := by
      have h0 : ((x + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpx
      push_cast at h0
      linear_combination h0
    have hN_mod : ((N : ℤ) : ZMod p) = 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff N p).mpr hpN
    have hq_mod : (q : ZMod p) = 0 := by
      rw [hNZ] at hN_mod
      push_cast at hN_mod
      have hsum1 : ∑ i ∈ Finset.range q, (-1 : ZMod p) ^ i * (x : ZMod p) ^ i = (q : ZMod p) := by
        rw [hx_mod]
        simp only [← mul_pow, neg_mul, neg_neg, one_mul, one_pow, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, mul_one]
      rw [hsum1] at hN_mod
      exact hN_mod
    have hpq : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp hq_mod
    exact (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
  -- Next show ¬ q^2 ∣ N
  have hnot_q2 : ¬ q ^ 2 ∣ N := by
    intro hq2N
    have hqN : q ∣ N := (dvd_pow_self q (by decide : 2 ≠ 0)).trans hq2N
    have hqx : q ∣ x + 1 := hnone q hq hqN
    obtain ⟨m, hm⟩ := hqx
    have hq3_dvd : ((q : ℤ) ^ 3 * (m : ℤ)) ∣ ((x : ℤ) ^ q + 1 - (q : ℤ) ^ 2 * (m : ℤ)) := by
      have hxZ : (x : ℤ) = (q : ℤ) * (m : ℤ) - 1 := by
        have : (x : ℤ) + 1 = (q : ℤ) * (m : ℤ) := by exact_mod_cast hm
        linarith
      rw [hxZ, show (q : ℤ) * (m : ℤ) - 1 = (q : ℤ) * (m : ℤ) + (-1 : ℤ) by ring, add_pow]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one, one_mul]
      have hnegq : (-1 : ℤ) ^ q = -1 := hq_odd.neg_one_pow
      rw [Nat.sub_zero, hnegq]
      have hnegq1 : (-1 : ℤ) ^ (q - 1) = 1 := by
        have hev : Even (q - 1) := by obtain ⟨t, ht⟩ := hq_odd; exact ⟨t, by omega⟩
        exact hev.neg_one_pow
      have hterm1 : ((q : ℤ) * (m : ℤ)) * (-1 : ℤ) ^ (q - 1) * (q : ℤ) = (q : ℤ) ^ 2 * (m : ℤ) := by
        rw [hnegq1]; ring
      have hidx : (∑ k ∈ Finset.range (q + 1 - 1), ((q : ℤ) * (m : ℤ)) ^ (k + 1) *
            (-1 : ℤ) ^ (q - (k + 1)) * (q.choose (k + 1) : ℤ)) =
          (∑ k ∈ Finset.range (q - 1), ((q : ℤ) * (m : ℤ)) ^ (k + 2) *
            (-1 : ℤ) ^ (q - (k + 2)) * (q.choose (k + 2) : ℤ)) +
          ((q : ℤ) * (m : ℤ)) * (-1 : ℤ) ^ (q - 1) * (q : ℤ) := by
        have hqeq : q + 1 - 1 = (q - 1) + 1 := by omega
        rw [hqeq, Finset.sum_range_succ']
        simp only [Nat.choose_one_right, pow_one, zero_add]
      -- Simplify the goal cleanly using Finset.dvd_sum
      have hgoal_eq : (∑ x_1 ∈ Finset.range q,
            ((q : ℤ) * (m : ℤ)) ^ (x_1 + 1) * (-1 : ℤ) ^ (q - (x_1 + 1)) * ↑(q.choose (x_1 + 1))) +
          -1 + 1 - (q : ℤ) ^ 2 * (m : ℤ) =
          ∑ k ∈ Finset.range (q - 1), ((q : ℤ) * (m : ℤ)) ^ (k + 2) *
            (-1 : ℤ) ^ (q - (k + 2)) * (q.choose (k + 2) : ℤ) := by
        have h1 := hidx
        simp only [Nat.add_sub_cancel] at h1
        rw [h1, hterm1]
        ring
      rw [hgoal_eq]
      apply Finset.dvd_sum
      intro k hk
      cases k with
      | zero =>
        simp only [zero_add]
        have hq_dvd_ch2 : q ∣ q.choose 2 := hq.dvd_choose_self (by omega) (by omega)
        obtain ⟨c, hc⟩ := hq_dvd_ch2
        refine ⟨(m : ℤ) * (-1 : ℤ) ^ (q - 2) * (c : ℤ), ?_⟩
        rw [hc]
        push_cast
        ring
      | succ k' =>
        refine ⟨((q : ℤ) * (m : ℤ)) ^ k' * (m : ℤ) ^ 2 * (-1 : ℤ) ^ (q - (k' + 3)) *
            (q.choose (k' + 3) : ℤ), ?_⟩
        have hpow_eq : ((q : ℤ) * (m : ℤ)) ^ (k' + 1 + 2) =
            (q : ℤ) ^ 3 * (m : ℤ) * (((q : ℤ) * (m : ℤ)) ^ k' * (m : ℤ) ^ 2) := by
          rw [show k' + 1 + 2 = k' + 3 by omega, pow_add]
          ring
        rw [hpow_eq]
        ring
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, mul_zero] at hm
      omega
    have hq2_dvd_Nsub : (q : ℤ) ^ 2 ∣ (N : ℤ) - (q : ℤ) := by
      obtain ⟨c, hc⟩ := hq3_dvd
      have h1 : (q : ℤ) * (m : ℤ) * ((N : ℤ) - (q : ℤ)) = (q : ℤ) * (m : ℤ) * ((q : ℤ) ^ 2 * c) := by
        have hNmulZ : ((q : ℤ) * (m : ℤ)) * (N : ℤ) = (x : ℤ) ^ q + 1 := by
          have : (q * m) * N = x ^ q + 1 := by rw [← hm]; exact hNmul
          exact_mod_cast this
        linear_combination hNmulZ + hc
      have hqm0 : (q : ℤ) * (m : ℤ) ≠ 0 := by positivity
      exact ⟨c, mul_left_cancel₀ hqm0 h1⟩
    have hq2_dvd_q : (q : ℤ) ^ 2 ∣ (q : ℤ) := by
      have hq2NZ : (q : ℤ) ^ 2 ∣ (N : ℤ) := by exact_mod_cast hq2N
      have := dvd_sub hq2NZ hq2_dvd_Nsub
      simpa using this
    have hq2_le : q ^ 2 ≤ q := Nat.le_of_dvd hq.pos (Int.natCast_dvd_natCast.mp (by simpa using hq2_dvd_q))
    nlinarith
  -- Since every prime factor of N is q and q^2 ∤ N, N ≤ q
  have hN_pos : 0 < N := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0, mul_zero] at hNmul
    omega
  have hN_le_q : N ≤ q := by
    have hfac : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p :=
      (Nat.prod_factorization_pow_eq_self hN_pos.ne').symm
    by_cases hqN : q ∣ N
    · have hpf : N.primeFactors = {q} := by
        ext p
        simp only [Nat.mem_primeFactors, Finset.mem_singleton]
        constructor
        · rintro ⟨hp, hpN, _⟩; exact hall_q p hp hpN
        · rintro rfl; exact ⟨hq, hqN, hN_pos.ne'⟩
      have hv_le : N.factorization q ≤ 1 := by
        by_contra h2
        have hge2 : 2 ≤ N.factorization q := by omega
        exact hnot_q2 ((hq.pow_dvd_iff_le_factorization hN_pos.ne').mpr hge2)
      rw [hfac, hpf, Finset.prod_singleton]
      calc q ^ N.factorization q ≤ q ^ 1 := Nat.pow_le_pow_right hq.pos hv_le
        _ = q := pow_one q
    · have hpf : N.primeFactors = ∅ := by
        ext p
        simp only [Nat.mem_primeFactors, Finset.notMem_empty, iff_false, not_and]
        intro hp hpN _
        exact hqN (hall_q p hp hpN ▸ hpN)
      rw [hfac, hpf, Finset.prod_empty]
      omega
  -- Contradiction: (x + 1) * N = x^q + 1 > (x + 1) * q
  have hbig : (x + 1) * q < x ^ q + 1 := by
    have h3 : x * x * x ≤ x ^ q := by
      calc x * x * x = x ^ 3 := by ring
        _ ≤ x ^ q := Nat.pow_le_pow_right (by omega) hq3
    nlinarith
  have hle : (x + 1) * N ≤ (x + 1) * q := Nat.mul_le_mul_left (x + 1) hN_le_q
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1_H2_R2.H1 := by
  intro b q e hb hq hq2
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hq_odd : Odd q := hq.odd_of_ne_two hq2
  let x : ℕ → ℕ := fun j => 2 ^ (q ^ (j + 1) * b)
  have hex : ∀ j ∈ Finset.range e,
      ∃ p : ℕ, p.Prime ∧ p ∣ (x j ^ q + 1) / (x j + 1) ∧ ¬ p ∣ x j + 1 := by
    intro j _
    have hq_pow : q ≤ q ^ (j + 1) * b := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ (j + 1) := Nat.pow_le_pow_right hq.pos (by omega)
        _ ≤ q ^ (j + 1) * b := Nat.le_mul_of_pos_right _ hb
    have hxq : q < x j := by
      calc q < 2 ^ q := Nat.lt_two_pow_self
        _ ≤ 2 ^ (q ^ (j + 1) * b) := Nat.pow_le_pow_right (by omega) hq_pow
    have hx2 : 2 ≤ x j := by omega
    exact exists_prime_dvd_quot_not_dvd (x j) q hq hq2 hxq hx2
  choose p hp_prime hp_dvd hp_not_dvd using hex
  let S : Finset ℕ := (Finset.range e).attach.image (fun j => p j.1 j.2)
  have hlt_contra : ∀ (a b' : {j // j ∈ Finset.range e}), a.1 < b'.1 →
      p a.1 a.2 = p b'.1 b'.2 → False := by
    intro a b' hlt hab
    have hpa_dvd_xq : p a.1 a.2 ∣ x a.1 ^ q + 1 := by
      have h1 : x a.1 + 1 ∣ x a.1 ^ q + 1 := pow_add_one_dvd_pow_mul_add_one _ q hq_odd
      have h2 := Nat.mul_div_cancel' h1
      exact (hp_dvd a.1 a.2).trans ⟨x a.1 + 1, by rw [mul_comm]; exact h2.symm⟩
    have hxq_eq : x a.1 ^ q = 2 ^ (q ^ (a.1 + 2) * b) := by
      dsimp only [x]
      rw [← pow_mul]
      congr 1
      rw [pow_succ]
      ring
    have hstep : 2 ^ (q ^ (a.1 + 2) * b) + 1 ∣ x b'.1 + 1 := by
      dsimp only [x]
      have hexp : q ^ (b'.1 + 1) * b = (q ^ (a.1 + 2) * b) * q ^ (b'.1 + 1 - (a.1 + 2)) := by
        have hsub : b'.1 + 1 = (a.1 + 2) + (b'.1 + 1 - (a.1 + 2)) := by omega
        conv_lhs => rw [hsub, pow_add]
        ring
      conv_rhs => rw [hexp, pow_mul]
      exact pow_add_one_dvd_pow_mul_add_one _ _ (hq_odd.pow)
    have hpa_dvd_xb : p a.1 a.2 ∣ x b'.1 + 1 := by
      rw [hxq_eq] at hpa_dvd_xq
      exact hpa_dvd_xq.trans hstep
    rw [hab] at hpa_dvd_xb
    exact hp_not_dvd b'.1 b'.2 hpa_dvd_xb
  have hinj : Set.InjOn (fun j : {j // j ∈ Finset.range e} => p j.1 j.2)
      ((Finset.range e).attach : Set {j // j ∈ Finset.range e}) := by
    intro a _ b' _ hab
    dsimp only at hab
    rcases lt_trichotomy a.1 b'.1 with hlt | heq | hgt
    · exact (hlt_contra a b' hlt hab).elim
    · exact Subtype.ext heq
    · exact (hlt_contra b' a hgt hab.symm).elim
  have hS_card : S.card = e := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_attach, Finset.card_range]
  have hS_sub : S ⊆ (2 ^ (q ^ (e + 1) * b) + 1).primeFactors.filter (fun r => q ∣ r - 1) := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨⟨j, hj⟩, _, rfl⟩
    have hjp : (p j hj).Prime := hp_prime j hj
    have hj_lt : j < e := Finset.mem_range.mp hj
    have hdvd_xq : p j hj ∣ x j ^ q + 1 := by
      have h1 : x j + 1 ∣ x j ^ q + 1 := pow_add_one_dvd_pow_mul_add_one _ q hq_odd
      have h2 := Nat.mul_div_cancel' h1
      exact (hp_dvd j hj).trans ⟨x j + 1, by rw [mul_comm]; exact h2.symm⟩
    have hdvd_top : p j hj ∣ 2 ^ (q ^ (e + 1) * b) + 1 := by
      have hxq_eq : x j ^ q = 2 ^ (q ^ (j + 2) * b) := by
        dsimp only [x]
        rw [← pow_mul]
        congr 1
        rw [pow_succ]
        ring
      rw [hxq_eq] at hdvd_xq
      have hstep : 2 ^ (q ^ (j + 2) * b) + 1 ∣ 2 ^ (q ^ (e + 1) * b) + 1 := by
        have hexp : q ^ (e + 1) * b = (q ^ (j + 2) * b) * q ^ (e + 1 - (j + 2)) := by
          have hsub : e + 1 = (j + 2) + (e + 1 - (j + 2)) := by omega
          conv_lhs => rw [hsub, pow_add]
          ring
        conv_rhs => rw [hexp, pow_mul]
        exact pow_add_one_dvd_pow_mul_add_one _ _ (hq_odd.pow)
      exact hdvd_xq.trans hstep
    have hq_dvd_sub : q ∣ p j hj - 1 := by
      have : Fact (p j hj).Prime := ⟨hjp⟩
      have hx_pow_neg1 : (x j : ZMod (p j hj)) ^ q = -1 := by
        have h0 : ((x j ^ q + 1 : ℕ) : ZMod (p j hj)) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_xq
        push_cast at h0
        linear_combination h0
      have hneg_x_ne0 : (-(x j : ZMod (p j hj))) ≠ 0 := by
        intro h0
        have hx0 : (x j : ZMod (p j hj)) = 0 := neg_eq_zero.mp h0
        rw [hx0, zero_pow hq.ne_zero] at hx_pow_neg1
        have h10 : (1 : ZMod (p j hj)) = 0 := by linear_combination hx_pow_neg1
        exact one_ne_zero h10
      let u : (ZMod (p j hj))ˣ := Units.mk0 (-(x j : ZMod (p j hj))) hneg_x_ne0
      have hu_pow : u ^ q = 1 := by
        apply Units.ext
        dsimp only [u]
        simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
        rw [hq_odd.neg_pow, hx_pow_neg1, neg_neg]
      have hu_ne1 : u ≠ 1 := by
        intro h1
        have hval : -(x j : ZMod (p j hj)) = 1 := congrArg Units.val h1
        have h0 : ((x j + 1 : ℕ) : ZMod (p j hj)) = 0 := by
          push_cast
          linear_combination -hval
        exact hp_not_dvd j hj ((ZMod.natCast_eq_zero_iff _ _).mp h0)
      have hord : orderOf u = q := by
        rcases (Nat.dvd_prime hq).mp (orderOf_dvd_iff_pow_eq_one.mpr hu_pow) with h1 | hq'
        · exact absurd (orderOf_eq_one_iff.mp h1) hu_ne1
        · exact hq'
      have hdvd_card : q ∣ Fintype.card (ZMod (p j hj))ˣ := by
        rw [← hord]
        exact orderOf_dvd_card
      rwa [ZMod.card_units_eq_totient, Nat.totient_prime hjp] at hdvd_card
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hjp, hdvd_top, by positivity⟩, hq_dvd_sub⟩
  rw [← hS_card]
  convert Finset.card_le_card hS_sub
