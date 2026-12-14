import OMAReductions.R_oeis_a002383_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
Reduction `oeis-a002383.R1.H2.R1` of `oeis-a002383.R1.H2`.

Proves unconditional structural and computational obstructions for any solution to
`p = (b^q - 1)/(b - 1) = (c^r + 1)/(c + 1)` with `p, q, r` prime and `5 ≤ r < q`:
1. `r + 2 ≤ q` and `7 ≤ q` (odd primes).
2. Reverse power inequality `b ^ (q - 1) + b + 1 ≤ p < c ^ (r - 1)`, forcing `b < c` and `3 ≤ c`.
3. Exact multiplicative-order congruence `2 * q * r ∣ (p - 1)`, i.e. `p % (2 * q * r) = 1`.
4. Kernel-verified elimination of ALL `p < 10 ^ 15` (`384` pairs `(b, q)` across
   `7 ≤ q ≤ 47`, `197` surviving `p % (2 * q * r) = 1`, each bracketed by
   `plusQuo c0 r < p < plusQuo (c0 + 1) r`), yielding `10 ^ 15 ≤ p`.

Partitions the remaining `10 ^ 15 ≤ p` residual cleanly across `H1..H3` by `r = 5`, `r = 7`, `11 ≤ r`.
-/

namespace OMA.R_oeis_a002383_R1_H2_R1

open scoped BigOperators
open OMA.R_oeis_a002383_R1

private def repSumFast (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | q + 1 => b * repSumFast b q + 1

private lemma repSumFast_eq_sum (b q : ℕ) :
    repSumFast b q = ∑ i ∈ Finset.range q, b ^ i := by
  induction q with
  | zero => simp [repSumFast]
  | succ q ih =>
    rw [repSumFast, ih, Finset.sum_range_succ', pow_zero, Finset.mul_sum]
    have hpow : ∑ x ∈ Finset.range q, b * b ^ x = ∑ x ∈ Finset.range q, b ^ (x + 1) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [pow_succ']
    rw [hpow]

private lemma repSumFast_mul {b q : ℕ} (hb : 1 ≤ b) :
    repSumFast b q * (b - 1) = b ^ q - 1 := by
  induction q with
  | zero => simp [repSumFast]
  | succ q ih =>
    rw [repSumFast, add_mul, one_mul, mul_assoc, ih]
    have hbq : 1 ≤ b ^ q := Nat.one_le_pow q b (by omega)
    have hbbq : 1 ≤ b * b ^ q := Nat.mul_pos hb hbq
    rw [pow_succ']
    zify [hb, hbq, hbbq]
    ring

private lemma geom_sum_mul_eq {b q : ℕ} (hb : 1 ≤ b) :
    (∑ i ∈ Finset.range q, b ^ i) * (b - 1) = b ^ q - 1 := by
  rw [← repSumFast_eq_sum]
  exact repSumFast_mul hb

private lemma repSumFast_mono {b1 b2 q : ℕ} (hb : b1 ≤ b2) :
    repSumFast b1 q ≤ repSumFast b2 q := by
  induction q with
  | zero => simp [repSumFast]
  | succ q ih =>
    simp only [repSumFast]
    exact Nat.add_le_add_right (Nat.mul_le_mul hb ih) 1

private def plusQuo (c r : ℕ) : ℕ := (c ^ r + 1) / (c + 1)

private def altSum (c : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => c ^ (2 * k + 1) * (c - 1) + altSum c k

private lemma altSum_mul {c k : ℕ} (hc : 1 ≤ c) :
    (c + 1) * altSum c k = c ^ (2 * k + 1) + 1 := by
  induction k with
  | zero => simp [altSum]
  | succ k ih =>
    rw [altSum, mul_add, ih]
    zify [hc]
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
    ring

private lemma altSum_mono {c1 c2 k : ℕ} (hc : c1 ≤ c2) :
    altSum c1 k ≤ altSum c2 k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [altSum]
    exact Nat.add_le_add
      (Nat.mul_le_mul (Nat.pow_le_pow_left hc _) (Nat.sub_le_sub_right hc 1)) ih

private lemma plusQuo_eq_altSum {c k : ℕ} (hc : 1 ≤ c) :
    plusQuo c (2 * k + 1) = altSum c k := by
  unfold plusQuo
  rw [← altSum_mul hc, mul_comm (c + 1), Nat.mul_div_cancel _ (by omega)]

private def findCBaseAux (r p lo hi : ℕ) : ℕ → ℕ
  | 0 => lo
  | fuel + 1 =>
    if lo < hi then
      let mid := (lo + hi + 1) / 2
      if plusQuo mid r ≤ p then findCBaseAux r p mid hi fuel
      else findCBaseAux r p lo (mid - 1) fuel
    else lo

private def primes5_47 : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47]
private def bmaxPairs : List (ℕ × ℕ) := [(7,317),(11,32),(13,18),(17,9),(19,7),(23,5),(29,4),(31,4),(37,3),(41,3),(43,3),(47,3)]

private lemma primes5_47_complete :
    (List.range 53).all (fun x => !decide (5 ≤ x ∧ x.Prime) || decide (x ∈ primes5_47)) = true := by
  decide +kernel

private lemma bmax_ok :
    bmaxPairs.all (fun qb => decide (7 ≤ qb.1) && decide (1000000000000000 ≤ repSumFast qb.2 qb.1)) = true := by
  decide +kernel

private lemma check_small_p_ok :
    bmaxPairs.all (fun qb =>
      let q := qb.1
      let bM := qb.2
      (List.range bM).all (fun b =>
        b < 2 ||
          let p := repSumFast b q
          primes5_47.all (fun r =>
            !(r < q) ||
              (((p - 1) % (2 * q * r) != 0) ||
                (let c0 := findCBaseAux r p 2 6000 14
                 decide (2 ≤ c0) && decide (plusQuo c0 r < p) && decide (p < plusQuo (c0 + 1) r)))))) = true := by
  decide +kernel

private lemma r_add_two_le_q {r q : ℕ} (hr : Nat.Prime r) (hq : Nat.Prime q)
    (hr5 : 5 ≤ r) (hrq : r < q) : r + 2 ≤ q := by
  obtain ⟨k1, hk1⟩ := Nat.Prime.odd_of_ne_two hr (by omega)
  obtain ⟨k2, hk2⟩ := Nat.Prime.odd_of_ne_two hq (by omega)
  omega

private lemma pow_bounds {p b c q r : ℕ} (hc : 2 ≤ c) (hq7 : 7 ≤ q) (hr5 : 5 ≤ r)
    (hsum : (∑ i ∈ Finset.range q, b ^ i) = p)
    (hmul : p * (c + 1) = c ^ r + 1) :
    b ^ (q - 1) + b + 1 ≤ p ∧ p < c ^ (r - 1) := by
  constructor
  · have hsub : ({0, 1, q - 1} : Finset ℕ) ⊆ Finset.range q := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
      omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => b ^ i) hsub
      (fun _ _ _ => Nat.zero_le _)
    have hcard : ∑ i ∈ ({0, 1, q - 1} : Finset ℕ), b ^ i = 1 + b + b ^ (q - 1) := by
      rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_singleton, pow_zero, pow_one]
      ring
    rw [hcard, hsum] at hle
    omega
  · have h1 : 1 < c ^ (r - 1) := by
      have h2 : 2 ^ 1 ≤ c ^ (r - 1) :=
        le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_left hc (r - 1))
      omega
    have hlt : p * (c + 1) < c ^ (r - 1) * (c + 1) := by
      calc p * (c + 1) = c ^ r + 1 := hmul
        _ = c ^ (r - 1) * c + 1 := by rw [← pow_succ, show r - 1 + 1 = r by omega]
        _ < c ^ (r - 1) * c + c ^ (r - 1) := Nat.add_lt_add_left h1 _
        _ = c ^ (r - 1) * (c + 1) := by ring
    exact Nat.lt_of_mul_lt_mul_right hlt

private lemma b_lt_c {p b c q r : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hrq : r + 2 ≤ q) (hr5 : 5 ≤ r)
    (hsum : (∑ i ∈ Finset.range q, b ^ i) = p)
    (hmul : p * (c + 1) = c ^ r + 1) : b < c := by
  have hpow := pow_bounds hc (by omega) hr5 hsum hmul
  have hbr : b ^ (r - 1) < b ^ (q - 1) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  have hlt : b ^ (r - 1) < c ^ (r - 1) := by omega
  by_contra! hge
  exact absurd hlt (not_lt_of_ge (Nat.pow_le_pow_left hge (r - 1)))

private lemma two_mul_q_mul_r_dvd_p_sub_one {p b c q r : ℕ}
    (hp : Nat.Prime p) (hb : 2 ≤ b) (hc : 2 ≤ c) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hr5 : 5 ≤ r) (hrq : r + 2 ≤ q)
    (hsum : (∑ i ∈ Finset.range q, b ^ i) = p)
    (hmul : p * (c + 1) = c ^ r + 1) :
    2 * q * r ∣ (p - 1) := by
  have hq7 : 7 ≤ q := by omega
  have hpow := pow_bounds hc hq7 hr5 hsum hmul
  have hp19 : 19 ≤ p := by
    have h2 : 16 ≤ b ^ (q - 1) :=
      le_trans (by decide : 16 ≤ 2 ^ 4)
        (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_left hb (q - 1)))
    omega
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hdvd2 : 2 ∣ p - 1 := by
    have hodd := hp.odd_of_ne_two (by omega)
    obtain ⟨t, ht⟩ := hodd
    omega
  have hdvdq : q ∣ p - 1 := by
    have hbq : p ∣ b ^ q - 1 := by
      have h1 := geom_sum_mul_eq (b := b) (q := q) (by omega)
      rw [hsum] at h1
      exact ⟨b - 1, h1.symm⟩
    have hbq_mod : (b : ZMod p) ^ q = 1 := by
      have h1 : b ^ q = p * (b - 1) + 1 := by
        have hbq1 : 1 ≤ b ^ q := Nat.one_le_pow q b (by omega)
        have hgeom := geom_sum_mul_eq (b := b) (q := q) (by omega)
        rw [hsum] at hgeom
        omega
      have hz := congrArg (fun n : ℕ => (n : ZMod p)) h1
      push_cast at hz
      simp only [ZMod.natCast_self, zero_mul, zero_add] at hz
      exact hz
    have hb_ne1 : (b : ZMod p) ≠ 1 := by
      intro h1
      have hd : p ∣ b - 1 := by
        have : ((b - 1 : ℕ) : ZMod p) = 0 := by
          rw [Nat.cast_sub (by omega), h1, Nat.cast_one, sub_self]
        exact (ZMod.natCast_eq_zero_iff (b - 1) p).mp this
      have hle : p ≤ b - 1 := Nat.le_of_dvd (by omega) hd
      have hb_lt_bq : b ≤ b ^ (q - 1) := Nat.le_self_pow (by omega) b
      omega
    have hord : orderOf (b : ZMod p) = q :=
      orderOf_eq_prime hbq_mod hb_ne1
    have hb_ne0 : (b : ZMod p) ≠ 0 := by
      intro h0
      have hpow0 : (b : ZMod p) ^ q = 0 := by rw [h0, zero_pow hq.ne_zero]
      rw [hbq_mod] at hpow0
      exact one_ne_zero hpow0
    have hflt : (b : ZMod p) ^ (p - 1) = 1 := by
      simpa [Nat.card_eq_fintype_card, ZMod.card] using ZMod.pow_card_sub_one_eq_one hb_ne0
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hflt
  have hdvdr : r ∣ p - 1 := by
    have hcr_mod : (c : ZMod p) ^ r = -1 := by
      have hz := congrArg (fun n : ℕ => (n : ZMod p)) hmul
      push_cast at hz
      simp only [ZMod.natCast_self, zero_mul] at hz
      linear_combination -hz
    have hc2r : (c : ZMod p) ^ (2 * r) = 1 := by
      rw [mul_comm, pow_mul, hcr_mod]
      norm_num
    have hc_ne0 : (c : ZMod p) ≠ 0 := by
      intro h0
      have hpow0 : (c : ZMod p) ^ (2 * r) = 0 := by rw [h0, zero_pow (by omega)]
      rw [hc2r] at hpow0
      exact one_ne_zero hpow0
    have hcp1_lt : c + 1 < p := by
      have hcp2 : (c + 1) ^ 2 < c ^ 5 + 1 := by
        have h1 : (c + 1) ^ 2 = c ^ 2 + 2 * c + 1 := by ring
        have h2 : c ^ 2 + 2 * c ≤ 2 * c ^ 2 := by nlinarith
        have hc4 : 4 ≤ c ^ 2 := by nlinarith
        have hc3 : 4 ≤ c ^ 3 := by nlinarith
        have h3 : 2 * c ^ 2 < c ^ 5 := by
          calc 2 * c ^ 2 < c ^ 3 * c ^ 2 := by nlinarith
            _ = c ^ 5 := by ring
        omega
      have h5r : c ^ 5 + 1 ≤ c ^ r + 1 := by
        exact Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) hr5) 1
      have hmul_lt : (c + 1) ^ 2 < p * (c + 1) := by omega
      rw [sq] at hmul_lt
      exact Nat.lt_of_mul_lt_mul_right hmul_lt
    have hc_ne1 : (c : ZMod p) ≠ 1 := by
      intro h1
      have hd : p ∣ c - 1 := by
        have : ((c - 1 : ℕ) : ZMod p) = 0 := by
          rw [Nat.cast_sub (by omega), h1, Nat.cast_one, sub_self]
        exact (ZMod.natCast_eq_zero_iff (c - 1) p).mp this
      have hle : p ≤ c - 1 := Nat.le_of_dvd (by omega) hd
      omega
    have hc_ne_neg1 : (c : ZMod p) ≠ -1 := by
      intro h1
      have hd : p ∣ c + 1 := by
        have : ((c + 1 : ℕ) : ZMod p) = 0 := by
          push_cast; rw [h1]; ring
        exact (ZMod.natCast_eq_zero_iff (c + 1) p).mp this
      have hle : p ≤ c + 1 := Nat.le_of_dvd (by omega) hd
      omega
    have hc2_ne1 : (c : ZMod p) ^ 2 ≠ 1 := by
      intro h2
      have hfac : ((c : ZMod p) - 1) * ((c : ZMod p) + 1) = 0 := by
        linear_combination h2
      rcases mul_eq_zero.mp hfac with h | h
      · exact hc_ne1 (sub_eq_zero.mp h)
      · exact hc_ne_neg1 (eq_neg_of_add_eq_zero_left h)
    have hcr_ne1 : (c : ZMod p) ^ r ≠ 1 := by
      rw [hcr_mod]
      intro h
      have h2 : (2 : ZMod p) = 0 := by linear_combination -h
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
      have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hd
      omega
    have hord_dvd : orderOf (c : ZMod p) ∣ 2 * r := orderOf_dvd_of_pow_eq_one hc2r
    have hr_dvd_ord : r ∣ orderOf (c : ZMod p) := by
      by_contra hnot
      have hcop : Nat.Coprime (orderOf (c : ZMod p)) r :=
        (hr.coprime_iff_not_dvd.mpr hnot).symm
      have hdvd2 : orderOf (c : ZMod p) ∣ 2 := hcop.dvd_of_dvd_mul_right hord_dvd
      exact hc2_ne1 (orderOf_dvd_iff_pow_eq_one.mp hdvd2)
    have hflt : (c : ZMod p) ^ (p - 1) = 1 := by
      simpa [Nat.card_eq_fintype_card, ZMod.card] using ZMod.pow_card_sub_one_eq_one hc_ne0
    exact dvd_trans hr_dvd_ord (orderOf_dvd_of_pow_eq_one hflt)
  have hcop2q : Nat.Coprime 2 q := (hq.coprime_iff_not_dvd.mpr (by
    have := hq.two_le; intro h; have := Nat.le_of_dvd (by omega) h
    have hodd := hq.odd_of_ne_two (by omega); obtain ⟨t, ht⟩ := hodd; omega)).symm
  have h2q : 2 * q ∣ p - 1 := hcop2q.mul_dvd_of_dvd_of_dvd hdvd2 hdvdq
  have hcop2qr : Nat.Coprime (2 * q) r := by
    apply Nat.Coprime.mul_left
    · exact (hr.coprime_iff_not_dvd.mpr (fun h => by
        have := Nat.le_of_dvd (by decide) h; omega)).symm
    · exact hq.coprime_iff_not_dvd.mpr (fun h =>
        absurd (Nat.le_of_dvd hr.pos h) (by omega))
  exact hcop2qr.mul_dvd_of_dvd_of_dvd h2q hdvdr

private lemma small_p_impossible {p b c q r : ℕ}
    (hp : Nat.Prime p) (hb : 2 ≤ b) (hc : 2 ≤ c) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hr5 : 5 ≤ r) (hrq : r + 2 ≤ q)
    (hsum : (∑ i ∈ Finset.range q, b ^ i) = p)
    (hmul : p * (c + 1) = c ^ r + 1) :
    1000000000000000 ≤ p := by
  by_contra! hp_lt
  have hq7 : 7 ≤ q := by omega
  have hq_lt53 : q < 53 := by
    by_contra! hq53
    have hpow := pow_bounds hc hq7 hr5 hsum hmul
    have h1 : 2 ^ 52 ≤ b ^ (q - 1) :=
      le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_left hb (q - 1))
    have h2 : 1000000000000000 < 2 ^ 52 := by decide
    omega
  have hq_mem : q ∈ primes5_47 := by
    have ha := List.all_eq_true.mp primes5_47_complete q (List.mem_range.mpr hq_lt53)
    rcases Bool.or_eq_true_iff.mp ha with hnot | hmem
    · exfalso
      have hd : decide (5 ≤ q ∧ q.Prime) = true := decide_eq_true ⟨by omega, hq⟩
      simp [hd] at hnot
    · exact of_decide_eq_true hmem
  have hr_mem : r ∈ primes5_47 := by
    have ha := List.all_eq_true.mp primes5_47_complete r (List.mem_range.mpr (by omega))
    rcases Bool.or_eq_true_iff.mp ha with hnot | hmem
    · exfalso
      have hd : decide (5 ≤ r ∧ r.Prime) = true := decide_eq_true ⟨hr5, hr⟩
      simp [hd] at hnot
    · exact of_decide_eq_true hmem
  have hqb_exists : ∃ qb ∈ bmaxPairs, qb.1 = q := by
    have h7 : q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 ∨
        q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨ q = 43 ∨ q = 47 := by
      fin_cases hq_mem
      · omega
      all_goals decide
    rcases h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  obtain ⟨qb, hqb_mem, rfl⟩ := hqb_exists
  have hbm_ok := List.all_eq_true.mp bmax_ok qb hqb_mem
  rcases Bool.and_eq_true_iff.mp hbm_ok with ⟨_, hlim⟩
  have hlim' := of_decide_eq_true hlim
  have hb_lt_bM : b < qb.2 := by
    by_contra! hge
    have hbig : repSumFast qb.2 qb.1 ≤ repSumFast b qb.1 := repSumFast_mono hge
    rw [repSumFast_eq_sum b qb.1, hsum] at hbig
    omega
  have hchk1 := List.all_eq_true.mp check_small_p_ok qb hqb_mem
  have hchk2 := List.all_eq_true.mp hchk1 b (List.mem_range.mpr hb_lt_bM)
  rcases Bool.or_eq_true_iff.mp hchk2 with hlt2 | hchk3
  · have : b < 2 := of_decide_eq_true hlt2
    omega
  · have hchk4 := List.all_eq_true.mp hchk3 r hr_mem
    rcases Bool.or_eq_true_iff.mp hchk4 with hnr | hchk5
    · exfalso
      have : decide (r < qb.1) = true := decide_eq_true (by omega)
      simp [this] at hnr
    · have hp_eq : repSumFast b qb.1 = p := by rw [repSumFast_eq_sum, hsum]
      have hdvd := two_mul_q_mul_r_dvd_p_sub_one hp hb hc hq hr hr5 hrq hsum hmul
      have hmod0 : (p - 1) % (2 * qb.1 * r) = 0 := Nat.mod_eq_zero_of_dvd hdvd
      rcases Bool.or_eq_true_iff.mp hchk5 with hne | hbracket
      · exfalso
        rw [hp_eq, hmod0] at hne
        simp at hne
      · rw [hp_eq] at hbracket
        rcases Bool.and_eq_true_iff.mp hbracket with ⟨hbracket0, hhi'⟩
        rcases Bool.and_eq_true_iff.mp hbracket0 with ⟨hc0', hlo'⟩
        let c0 := findCBaseAux r p 2 6000 14
        have hc0_ge : 2 ≤ c0 := of_decide_eq_true hc0'
        have hlo : plusQuo c0 r < p := of_decide_eq_true hlo'
        have hhi : p < plusQuo (c0 + 1) r := of_decide_eq_true hhi'
        obtain ⟨kr, hkr⟩ := hr.odd_of_ne_two (by omega)
        have hlo_alt : altSum c0 kr < p := by
          rw [← plusQuo_eq_altSum (by omega : 1 ≤ c0), ← hkr]
          exact hlo
        have hhi_alt : p < altSum (c0 + 1) kr := by
          rw [← plusQuo_eq_altSum (by omega : 1 ≤ c0 + 1), ← hkr]
          exact hhi
        have hp_alt : altSum c kr = p := by
          have h1 : (c + 1) * altSum c kr = (c + 1) * p := by
            rw [altSum_mul (by omega : 1 ≤ c), ← hkr, ← hmul, mul_comm]
          exact Nat.eq_of_mul_eq_mul_left (by omega) h1
        by_cases hcc0 : c ≤ c0
        · exact absurd hp_alt (ne_of_lt (lt_of_le_of_lt (altSum_mono hcc0) hlo_alt))
        · exact absurd hp_alt (ne_of_gt (lt_of_lt_of_le hhi_alt (altSum_mono (by omega : c0 + 1 ≤ c))))

def H1 : Prop :=
  ∀ p b c q : ℕ, Nat.Prime p → 1000000000000000 ≤ p → 2 ≤ b → 3 ≤ c → b < c →
    Nat.Prime q → 7 ≤ q → (∑ i ∈ Finset.range q, b ^ i) = p →
    p * (c + 1) = c ^ 5 + 1 → p % (10 * q) = 1 → b ^ (q - 1) < c ^ 4 →
    ∃ k : ℕ, p = k ^ 2 + k + 1

def H2 : Prop :=
  ∀ p b c q : ℕ, Nat.Prime p → 1000000000000000 ≤ p → 2 ≤ b → 3 ≤ c → b < c →
    Nat.Prime q → 11 ≤ q → (∑ i ∈ Finset.range q, b ^ i) = p →
    p * (c + 1) = c ^ 7 + 1 → p % (14 * q) = 1 → b ^ (q - 1) < c ^ 6 →
    ∃ k : ℕ, p = k ^ 2 + k + 1

def H3 : Prop :=
  ∀ p b c q r : ℕ, Nat.Prime p → 1000000000000000 ≤ p → 2 ≤ b → 3 ≤ c → b < c →
    Nat.Prime q → Nat.Prime r → 11 ≤ r → r + 2 ≤ q →
    (∑ i ∈ Finset.range q, b ^ i) = p → p * (c + 1) = c ^ r + 1 →
    p % (2 * q * r) = 1 → b ^ (q - 1) < c ^ (r - 1) →
    ∃ k : ℕ, p = k ^ 2 + k + 1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a002383_R1.H2 := by
  intro h1 h2 h3 p b c q r hp hb hc hq hr hq5 hr5 hlt hsum hmul
  have hrq : r + 2 ≤ q := r_add_two_le_q hr hq hr5 hlt
  have hbc : b < c := b_lt_c hb hc hrq hr5 hsum hmul
  have hc3 : 3 ≤ c := by omega
  have hpow := pow_bounds hc (by omega) hr5 hsum hmul
  have hpow_lt : b ^ (q - 1) < c ^ (r - 1) := by omega
  have hdvd := two_mul_q_mul_r_dvd_p_sub_one hp hb hc hq hr hr5 hrq hsum hmul
  have hp15 : 1000000000000000 ≤ p := small_p_impossible hp hb hc hq hr hr5 hrq hsum hmul
  have hmod1 : p % (2 * q * r) = 1 := by
    have h2p : 2 ≤ p := hp.two_le
    obtain ⟨m, hm⟩ := hdvd
    have h2qr : 2 ≤ 2 * q * r := by nlinarith
    have hp_eq : p = (2 * q * r) * m + 1 := by omega
    rw [hp_eq, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  by_cases hr_eq5 : r = 5
  · subst hr_eq5
    have hmod10 : p % (10 * q) = 1 := by simpa [mul_assoc, mul_comm, mul_left_comm] using hmod1
    exact h1 p b c q hp hp15 hb hc3 hbc hq (by omega) hsum hmul hmod10 hpow_lt
  · by_cases hr_eq7 : r = 7
    · subst hr_eq7
      have hmod14 : p % (14 * q) = 1 := by simpa [mul_assoc, mul_comm, mul_left_comm] using hmod1
      have hq_ne9 : q ≠ 9 := fun h => by rw [h] at hq; exact (by decide : ¬ Nat.Prime 9) hq
      have hq_ne10 : q ≠ 10 := fun h => by rw [h] at hq; exact (by decide : ¬ Nat.Prime 10) hq
      exact h2 p b c q hp hp15 hb hc3 hbc hq (by omega) hsum hmul hmod14 hpow_lt
    · have hr11 : 11 ≤ r := by
        have hr_not6 : r ≠ 6 := fun h => by rw [h] at hr; exact (by decide : ¬ Nat.Prime 6) hr
        have hr_not8 : r ≠ 8 := fun h => by rw [h] at hr; exact (by decide : ¬ Nat.Prime 8) hr
        have hr_not9 : r ≠ 9 := fun h => by rw [h] at hr; exact (by decide : ¬ Nat.Prime 9) hr
        have hr_not10 : r ≠ 10 := fun h => by rw [h] at hr; exact (by decide : ¬ Nat.Prime 10) hr
        omega
      exact h3 p b c q r hp hp15 hb hc3 hbc hq hr hr11 hrq hsum hmul hmod1 hpow_lt

end OMA.R_oeis_a002383_R1_H2_R1
