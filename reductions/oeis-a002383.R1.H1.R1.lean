import OMAReductions.R_oeis_a002383_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
Reduction `oeis-a002383.R1.H1.R1` of `oeis-a002383.R1.H1`.

Proves unconditional structural and computational obstructions for any solution to
`p = (b^q - 1)/(b - 1) = (c^r + 1)/(c + 1)` with `p, q, r` prime and `5 ≤ q < r`:
1. `q + 2 ≤ r` and `7 ≤ r` (odd primes).
2. Strict base ordering `c < b`, plus `¬(c = 2 ∧ b = 3)` via `mod 8`, giving `4 ≤ b`.
3. Reverse power inequality `b ^ (q - 1) + b + 1 ≤ p < c ^ (r - 1)`.
4. Exact multiplicative-order congruence `2 * q * r ∣ (p - 1)`, i.e. `p % (2 * q * r) = 1`.
5. Kernel-verified elimination of ALL `p < 10 ^ 15` (`384` pairs `(c, r)` across
   `7 ≤ r ≤ 47`, `191` surviving `p % (2 * q * r) = 1`, each bracketed by `repSum b0 q < p < repSum (b0 + 1) q`),
   yielding `10 ^ 15 ≤ p`.

Partitions the remaining `10 ^ 15 ≤ p` residual cleanly across `H1..H3` by `q = 5`, `q = 7`, `11 ≤ q`.
-/

namespace OMA.R_oeis_a002383_R1_H1_R1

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

private def findBaseAux (q p lo hi : ℕ) : ℕ → ℕ
  | 0 => lo
  | fuel + 1 =>
    if lo < hi then
      let mid := (lo + hi + 1) / 2
      if repSumFast mid q ≤ p then findBaseAux q p mid hi fuel
      else findBaseAux q p lo (mid - 1) fuel
    else lo

private def primes5_47 : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47]
private def cmaxPairs : List (ℕ × ℕ) := [(7,317),(11,32),(13,18),(17,9),(19,7),(23,5),(29,4),(31,4),(37,3),(41,3),(43,3),(47,3)]

private lemma primes5_47_complete :
    (List.range 53).all (fun x => !decide (5 ≤ x ∧ x.Prime) || decide (x ∈ primes5_47)) = true := by
  decide +kernel

private lemma cmax_ok :
    cmaxPairs.all (fun rc => decide (7 ≤ rc.1) && decide (1000000000000000 ≤ plusQuo rc.2 rc.1)) = true := by
  decide +kernel

private lemma check_small_p_ok :
    cmaxPairs.all (fun rc =>
      let r := rc.1
      let cM := rc.2
      (List.range cM).all (fun c =>
        c < 2 ||
          let p := plusQuo c r
          primes5_47.all (fun q =>
            !(q < r) ||
              (((p - 1) % (2 * q * r) != 0) ||
                (let b0 := findBaseAux q p 2 6000 14
                 decide (repSumFast b0 q < p) && decide (p < repSumFast (b0 + 1) q)))))) = true := by
  decide +kernel

private lemma plusQuo_ge_of_cM {cM c r : ℕ} (_hcM : 2 ≤ cM) (hc : cM ≤ c) (hr : 7 ≤ r)
    (hlim : 1000000000000000 ≤ plusQuo cM r) :
    1000000000000000 * (c + 1) ≤ c ^ r + 1 := by
  have h1 : 1000000000000000 * (cM + 1) ≤ cM ^ r + 1 := by
    have hmod := Nat.div_mul_le_self (cM ^ r + 1) (cM + 1)
    have hmul : 1000000000000000 * (cM + 1) ≤ plusQuo cM r * (cM + 1) :=
      Nat.mul_le_mul_right _ hlim
    exact le_trans hmul hmod
  have hpow_ge : 1000000000000000 ≤ cM ^ (r - 1) := by
    by_contra! hlt
    have hmul : cM ^ r ≤ cM * 999999999999999 := by
      rw [show r = (r - 1) + 1 by omega, pow_succ']
      exact Nat.mul_le_mul_left cM (by omega)
    omega
  obtain ⟨t, rfl⟩ : ∃ t, c = cM + t := ⟨c - cM, by omega⟩
  have hbern : ∀ k : ℕ, cM ^ k + k * cM ^ (k - 1) * t ≤ (cM + t) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ']
      have hk_eq : k + 1 - 1 = k := by omega
      rw [hk_eq]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hk1 : k * cM ^ (k - 1) * t * cM = k * cM ^ k * t := by
          rw [show k = (k - 1) + 1 by omega]
          have : cM ^ (k - 1) * cM = cM ^ ((k - 1) + 1) := (pow_succ cM (k - 1)).symm
          calc ((k - 1 + 1) * cM ^ (k - 1) * t) * cM
              = (k - 1 + 1) * (cM ^ (k - 1) * cM) * t := by ring
            _ = (k - 1 + 1) * cM ^ (k - 1 + 1) * t := by rw [this]
        have hstep1 : cM * (cM ^ k + k * cM ^ (k - 1) * t) ≤ cM * (cM + t) ^ k :=
          Nat.mul_le_mul_left cM ih
        have hstep2 : t * cM ^ k ≤ t * (cM + t) ^ k :=
          Nat.mul_le_mul_left t (Nat.pow_le_pow_left (by omega) k)
        have hsum : (cM + t) * (cM + t) ^ k = cM * (cM + t) ^ k + t * (cM + t) ^ k := by ring
        rw [hsum]
        have hlhs : cM * cM ^ k + (k + 1) * cM ^ k * t =
            cM * (cM ^ k + k * cM ^ (k - 1) * t) + t * cM ^ k := by
          calc cM * cM ^ k + (k + 1) * cM ^ k * t
              = cM * cM ^ k + k * cM ^ k * t + t * cM ^ k := by ring
            _ = cM * cM ^ k + cM * (k * cM ^ (k - 1) * t) + t * cM ^ k := by
                rw [← hk1]; ring
            _ = cM * (cM ^ k + k * cM ^ (k - 1) * t) + t * cM ^ k := by ring
        rw [hlhs]
        exact Nat.add_le_add hstep1 hstep2
  have hbr := hbern r
  have hr_ge : 1000000000000000 * t ≤ r * cM ^ (r - 1) * t := by
    have h1r : 1000000000000000 ≤ r * cM ^ (r - 1) := by nlinarith
    exact Nat.mul_le_mul_right t h1r
  omega

private lemma q_add_two_le_r {q r : ℕ} (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hq5 : 5 ≤ q) (hqr : q < r) : q + 2 ≤ r := by
  obtain ⟨k1, hk1⟩ := Nat.Prime.odd_of_ne_two hq (by omega)
  obtain ⟨k2, hk2⟩ := Nat.Prime.odd_of_ne_two hr (by omega)
  omega

private lemma c_lt_b {p b c q r : ℕ} (_hp : Nat.Prime p) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hqr : q + 2 ≤ r) (_hq5 : 5 ≤ q)
    (hsum : (∑ i ∈ Finset.range q, b ^ i) = p)
    (hmul : p * (c + 1) = c ^ r + 1) : c < b := by
  have hp_lt_bq : p < b ^ q := by
    have hgeom : p * (b - 1) + 1 = b ^ q := by
      have h1 := geom_sum_mul_eq (b := b) (q := q) (by omega)
      rw [hsum] at h1
      have hbq : 1 ≤ b ^ q := Nat.one_le_pow q b (by omega)
      omega
    have hb1 : 1 ≤ b - 1 := by omega
    have hle : p ≤ p * (b - 1) := Nat.le_mul_of_pos_right p hb1
    omega
  have hcq_lt_p : c ^ q < p := by
    have hc2 : c + 1 < c ^ 2 := by nlinarith
    have h1 : (c + 1) * c ^ q ≤ (c + 1) * c ^ (r - 2) :=
      Nat.mul_le_mul_left (c + 1) (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : (c + 1) * c ^ (r - 2) < c ^ 2 * c ^ (r - 2) :=
      Nat.mul_lt_mul_of_pos_right hc2 (Nat.pow_pos (by omega))
    have h3 : c ^ 2 * c ^ (r - 2) = c ^ r := by
      rw [← pow_add, show 2 + (r - 2) = r by omega]
    have h4 : (c + 1) * c ^ q < p * (c + 1) := by
      calc (c + 1) * c ^ q ≤ (c + 1) * c ^ (r - 2) := h1
        _ < c ^ 2 * c ^ (r - 2) := h2
        _ = c ^ r := h3
        _ < c ^ r + 1 := Nat.lt_succ_self _
        _ = p * (c + 1) := hmul.symm
    rw [mul_comm (c + 1) (c ^ q)] at h4
    exact Nat.lt_of_mul_lt_mul_right h4
  have hpow : c ^ q < b ^ q := lt_trans hcq_lt_p hp_lt_bq
  by_contra! hle
  exact absurd hpow (not_lt_of_ge (Nat.pow_le_pow_left hle q))

private lemma not_c2_b3 {p q r : ℕ} (_hq5 : 5 ≤ q) (hr7 : 7 ≤ r)
    (hodd_q : q % 2 = 1)
    (hsum : (∑ i ∈ Finset.range q, 3 ^ i) = p)
    (hmul : p * 3 = 2 ^ r + 1) : False := by
  have hgeom : 2 * p + 1 = 3 ^ q := by
    have h1 := geom_sum_mul_eq (b := 3) (q := q) (by omega)
    rw [hsum] at h1
    have h3q : 1 ≤ 3 ^ q := Nat.one_le_pow q 3 (by omega)
    omega
  have heq : 3 ^ (q + 1) = 2 ^ (r + 1) + 5 := by
    rw [pow_succ']
    omega
  have h3pow : ∀ k : ℕ, 3 ^ (2 * k) % 8 = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      omega
  obtain ⟨k, hk⟩ : ∃ k, q + 1 = 2 * k := ⟨(q + 1) / 2, by omega⟩
  have hlhs : 3 ^ (q + 1) % 8 = 1 := by rw [hk, h3pow k]
  have hrhs : 2 ^ (r + 1) % 8 = 0 := by
    obtain ⟨t, ht⟩ : ∃ t, r + 1 = 3 + t := ⟨r + 1 - 3, by omega⟩
    rw [ht, pow_add]
    have : 2 ^ 3 = 8 := by decide
    omega
  omega

private lemma pow_bounds {p b c q r : ℕ} (_hb : 2 ≤ b) (hc : 2 ≤ c) (hq5 : 5 ≤ q) (hr7 : 7 ≤ r)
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

private lemma two_mul_q_mul_r_dvd_p_sub_one {p b c q r : ℕ}
    (hp : Nat.Prime p) (hb : 2 ≤ b) (hc : 2 ≤ c) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hq5 : 5 ≤ q) (hqr : q + 2 ≤ r)
    (hsum : (∑ i ∈ Finset.range q, b ^ i) = p)
    (hmul : p * (c + 1) = c ^ r + 1) :
    2 * q * r ∣ (p - 1) := by
  have hr7 : 7 ≤ r := by omega
  have hpow := pow_bounds hb hc hq5 hr7 hsum hmul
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
      exact ⟨b - 1, by exact h1.symm⟩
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
      have hcb : c < b := c_lt_b hp hb hc hqr hq5 hsum hmul
      have hb_le : b ≤ b ^ (q - 1) := Nat.le_self_pow (by omega) b
      omega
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
    · exact (hr.coprime_iff_not_dvd.mpr (fun h =>
        absurd (Nat.le_of_dvd hq.pos h) (by omega))).symm
  exact hcop2qr.mul_dvd_of_dvd_of_dvd h2q hdvdr

private lemma small_p_impossible {p b c q r : ℕ}
    (hp : Nat.Prime p) (hb : 2 ≤ b) (hc : 2 ≤ c) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hq5 : 5 ≤ q) (hqr : q + 2 ≤ r)
    (hsum : (∑ i ∈ Finset.range q, b ^ i) = p)
    (hmul : p * (c + 1) = c ^ r + 1) :
    1000000000000000 ≤ p := by
  by_contra! hp_lt
  have hr7 : 7 ≤ r := by omega
  have hr_lt53 : r < 53 := by
    by_contra! hr53
    have h1 : (c + 1) * c ^ (r - 2) < c ^ 2 * c ^ (r - 2) := by
      have : c + 1 < c ^ 2 := by nlinarith
      exact Nat.mul_lt_mul_of_pos_right this (Nat.pow_pos (by omega))
    have h2 : c ^ 2 * c ^ (r - 2) = c ^ r := by
      rw [← pow_add, show 2 + (r - 2) = r by omega]
    have h3 : 2 ^ 51 ≤ c ^ (r - 2) :=
      le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_left hc (r - 2))
    have h4 : 1000000000000000 < 2 ^ 51 := by decide
    have h5 : 1000000000000000 * (c + 1) < (c + 1) * c ^ (r - 2) := by
      rw [mul_comm 1000000000000000 (c + 1)]
      exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le h4 h3) (by omega)
    have h6 : 1000000000000000 * (c + 1) < p * (c + 1) := by omega
    have h7 : 1000000000000000 < p := Nat.lt_of_mul_lt_mul_right h6
    omega
  have hr_mem : r ∈ primes5_47 := by
    have ha := List.all_eq_true.mp primes5_47_complete r (List.mem_range.mpr hr_lt53)
    rcases Bool.or_eq_true_iff.mp ha with hnot | hmem
    · exfalso
      have hd : decide (5 ≤ r ∧ r.Prime) = true := decide_eq_true ⟨by omega, hr⟩
      simp [hd] at hnot
    · exact of_decide_eq_true hmem
  have hq_mem : q ∈ primes5_47 := by
    have ha := List.all_eq_true.mp primes5_47_complete q (List.mem_range.mpr (by omega))
    rcases Bool.or_eq_true_iff.mp ha with hnot | hmem
    · exfalso
      have hd : decide (5 ≤ q ∧ q.Prime) = true := decide_eq_true ⟨hq5, hq⟩
      simp [hd] at hnot
    · exact of_decide_eq_true hmem
  have hrc_exists : ∃ rc ∈ cmaxPairs, rc.1 = r := by
    have h7 : r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 ∨
        r = 29 ∨ r = 31 ∨ r = 37 ∨ r = 41 ∨ r = 43 ∨ r = 47 := by
      fin_cases hr_mem
      · omega
      all_goals decide
    rcases h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  obtain ⟨rc, hrc_mem, rfl⟩ := hrc_exists
  have hcm_ok := List.all_eq_true.mp cmax_ok rc hrc_mem
  rcases Bool.and_eq_true_iff.mp hcm_ok with ⟨_, hlim⟩
  have hlim' := of_decide_eq_true hlim
  have hcM_ge : 2 ≤ rc.2 := by
    by_contra! hlt
    have hsmall : plusQuo rc.2 rc.1 < 1000000000000000 := by
      have : rc.2 = 0 ∨ rc.2 = 1 := by omega
      rcases this with h0 | h1
      · simp [plusQuo, h0, zero_pow (by omega : rc.1 ≠ 0)]
      · simp [plusQuo, h1]
    omega
  have hc_lt_cM : c < rc.2 := by
    by_contra! hge
    have hbig := plusQuo_ge_of_cM hcM_ge hge hr7 hlim'
    rw [← hmul] at hbig
    have : 1000000000000000 ≤ p := Nat.le_of_mul_le_mul_right hbig (by omega)
    omega
  have hchk1 := List.all_eq_true.mp check_small_p_ok rc hrc_mem
  have hchk2 := List.all_eq_true.mp hchk1 c (List.mem_range.mpr hc_lt_cM)
  rcases Bool.or_eq_true_iff.mp hchk2 with hlt2 | hchk3
  · have : c < 2 := of_decide_eq_true hlt2
    omega
  · have hchk4 := List.all_eq_true.mp hchk3 q hq_mem
    rcases Bool.or_eq_true_iff.mp hchk4 with hnq | hchk5
    · exfalso
      have : decide (q < rc.1) = true := decide_eq_true (by omega)
      simp [this] at hnq
    · have hp_eq : plusQuo c rc.1 = p := by
        unfold plusQuo
        rw [← hmul, Nat.mul_div_cancel p (by omega)]
      have hdvd := two_mul_q_mul_r_dvd_p_sub_one hp hb hc hq hr hq5 hqr hsum hmul
      have hmod0 : (p - 1) % (2 * q * rc.1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
      rcases Bool.or_eq_true_iff.mp hchk5 with hne | hbracket
      · exfalso
        rw [hp_eq, hmod0] at hne
        simp at hne
      · dsimp only at hbracket
        rw [hp_eq] at hbracket
        rcases Bool.and_eq_true_iff.mp hbracket with ⟨hlo', hhi'⟩
        let b0 := findBaseAux q p 2 6000 14
        have hlo : repSumFast b0 q < p := of_decide_eq_true hlo'
        have hhi : p < repSumFast (b0 + 1) q := of_decide_eq_true hhi'
        have hrep : repSumFast b q = p := by rw [repSumFast_eq_sum, hsum]
        by_cases hbb0 : b ≤ b0
        · exact absurd hrep (ne_of_lt (lt_of_le_of_lt (repSumFast_mono hbb0) hlo))
        · exact absurd hrep (ne_of_gt (lt_of_lt_of_le hhi (repSumFast_mono (by omega : b0 + 1 ≤ b))))

def H1 : Prop :=
  ∀ p b c r : ℕ, Nat.Prime p → 1000000000000000 ≤ p → 4 ≤ b → 2 ≤ c → c < b →
    Nat.Prime r → 7 ≤ r → (∑ i ∈ Finset.range 5, b ^ i) = p →
    p * (c + 1) = c ^ r + 1 → p % (10 * r) = 1 → b ^ 4 < c ^ (r - 1) →
    ∃ k : ℕ, p = k ^ 2 + k + 1

def H2 : Prop :=
  ∀ p b c r : ℕ, Nat.Prime p → 1000000000000000 ≤ p → 4 ≤ b → 2 ≤ c → c < b →
    Nat.Prime r → 11 ≤ r → (∑ i ∈ Finset.range 7, b ^ i) = p →
    p * (c + 1) = c ^ r + 1 → p % (14 * r) = 1 → b ^ 6 < c ^ (r - 1) →
    ∃ k : ℕ, p = k ^ 2 + k + 1

def H3 : Prop :=
  ∀ p b c q r : ℕ, Nat.Prime p → 1000000000000000 ≤ p → 4 ≤ b → 2 ≤ c → c < b →
    Nat.Prime q → Nat.Prime r → 11 ≤ q → q + 2 ≤ r →
    (∑ i ∈ Finset.range q, b ^ i) = p → p * (c + 1) = c ^ r + 1 →
    p % (2 * q * r) = 1 → b ^ (q - 1) < c ^ (r - 1) →
    ∃ k : ℕ, p = k ^ 2 + k + 1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a002383_R1.H1 := by
  intro h1 h2 h3 p b c q r hp hb hc hq hr hq5 hr5 hlt hsum hmul
  have hqr : q + 2 ≤ r := q_add_two_le_r hq hr hq5 hlt
  have hcb : c < b := c_lt_b hp hb hc hqr hq5 hsum hmul
  have hb4 : 4 ≤ b := by
    by_contra! hb_lt
    have hbc : b = 3 ∧ c = 2 := by omega
    rcases hbc with ⟨rfl, rfl⟩
    obtain ⟨kq, hkq⟩ := hq.odd_of_ne_two (by omega)
    exact not_c2_b3 hq5 (by omega) (by omega) hsum hmul
  have hpow := pow_bounds hb hc hq5 (by omega) hsum hmul
  have hpow_lt : b ^ (q - 1) < c ^ (r - 1) := by omega
  have hdvd := two_mul_q_mul_r_dvd_p_sub_one hp hb hc hq hr hq5 hqr hsum hmul
  have hp15 : 1000000000000000 ≤ p := small_p_impossible hp hb hc hq hr hq5 hqr hsum hmul
  have hmod1 : p % (2 * q * r) = 1 := by
    have h31 : 2 ≤ p := hp.two_le
    obtain ⟨m, hm⟩ := hdvd
    have h2qr : 2 ≤ 2 * q * r := by nlinarith
    have hp_eq : p = (2 * q * r) * m + 1 := by omega
    rw [hp_eq, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  by_cases hq_eq5 : q = 5
  · subst hq_eq5
    exact h1 p b c r hp hp15 hb4 hc hcb hr (by omega) hsum hmul hmod1 hpow_lt
  · by_cases hq_eq7 : q = 7
    · subst hq_eq7
      have hr_ne9 : r ≠ 9 := fun h => by rw [h] at hr; exact (by decide : ¬ Nat.Prime 9) hr
      have hr_ne10 : r ≠ 10 := fun h => by rw [h] at hr; exact (by decide : ¬ Nat.Prime 10) hr
      exact h2 p b c r hp hp15 hb4 hc hcb hr (by omega) hsum hmul hmod1 hpow_lt
    · have hq11 : 11 ≤ q := by
        have hq_not6 : q ≠ 6 := fun h => by rw [h] at hq; exact (by decide : ¬ Nat.Prime 6) hq
        have hq_not8 : q ≠ 8 := fun h => by rw [h] at hq; exact (by decide : ¬ Nat.Prime 8) hq
        have hq_not9 : q ≠ 9 := fun h => by rw [h] at hq; exact (by decide : ¬ Nat.Prime 9) hq
        have hq_not10 : q ≠ 10 := fun h => by rw [h] at hq; exact (by decide : ¬ Nat.Prime 10) hq
        omega
      exact h3 p b c q r hp hp15 hb4 hc hcb hq hr hq11 hqr hsum hmul hmod1 hpow_lt

end OMA.R_oeis_a002383_R1_H1_R1
