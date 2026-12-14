import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H1_R2

/-!
# Bounding the full seed order using its simple prime successor

A last lift in the repeated prime forces a seed divisor whose binary order
contains the full repeated-prime part of the exponent. The balance forces
a simple prime divisor of its successor, supplied by that seed prime alone.
The two steps handle whether this simple prime contributes to the valuation
at the repeated prime. They retain the squarefreeness restrictions on the
core exponent.

Credit: @Payday1sNTtomorr0wX
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H1_R2_H2_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2

private lemma prod_one_add_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hsum

private lemma single_core_balance {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hR : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) = {q})
    (ha : 1 ≤ n.factorization 2) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let a := n.factorization 2
    let k := n.factorization q
    q.Prime ∧ q ≠ 2 ∧ 2 ≤ k ∧
    (2 ^ a + 1) * (1 + q ^ k) * ∏ p ∈ S, (p + 1) =
      2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p := by
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let a := n.factorization 2
  let k := n.factorization q
  have hpos : 0 < n := hn.2
  have hqR : q ∈ R := by
    change q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    rw [hR]
    exact Finset.mem_singleton_self q
  obtain ⟨hq_pf, hq_ne2, hq_ne1⟩ := Finset.mem_filter.mp hqR
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
  have hq_pos : 1 ≤ k := hq_prime.factorization_pos_of_dvd hpos.ne'
    (Nat.dvd_of_mem_primeFactors hq_pf)
  have hk2 : 2 ≤ k := by omega
  have h2_pf : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hpf_eq : n.primeFactors = insert 2 (insert q S) := by
    ext p
    simp only [Finset.mem_insert, S, Finset.mem_filter]
    constructor
    · intro hp
      by_cases h2 : p = 2
      · exact Or.inl h2
      · by_cases h1 : n.factorization p = 1
        · exact Or.inr (Or.inr ⟨hp, h2, h1⟩)
        · have hpR : p ∈ R := Finset.mem_filter.mpr ⟨hp, h2, h1⟩
          have hpq : p = q := Finset.mem_singleton.mp (hR ▸ hpR)
          exact Or.inr (Or.inl hpq)
    · rintro (rfl | rfl | ⟨hp, -, -⟩)
      · exact h2_pf
      · exact hq_pf
      · exact hp
  have h2_not_mem : 2 ∉ insert q S := by
    simp only [Finset.mem_insert, S, Finset.mem_filter]
    rintro (h | ⟨-, h, -⟩)
    · exact hq_ne2 h.symm
    · exact h rfl
  have hq_not_mem : q ∉ S := by
    simp only [S, Finset.mem_filter]
    rintro ⟨-, -, h1⟩
    exact hq_ne1 h1
  have hbal := prod_one_add_eq_two_mul hn
  have hn_eq : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
    (prod_primeFactors_pow_self hpos.ne').symm
  have hS_prod : ∏ p ∈ S, p ^ n.factorization p = ∏ p ∈ S, p := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  have hS_shift : ∏ p ∈ S, (1 + p ^ n.factorization p) = ∏ p ∈ S, (p + 1) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2.2, pow_one, add_comm]
  rw [hpf_eq, Finset.prod_insert h2_not_mem, Finset.prod_insert hq_not_mem, hS_shift] at hbal
  rw [hpf_eq, Finset.prod_insert h2_not_mem, Finset.prod_insert hq_not_mem, hS_prod] at hn_eq
  refine ⟨hq_prime, hq_ne2, hk2, ?_⟩
  have hbal' : (1 + 2 ^ a) * ((1 + q ^ k) * ∏ p ∈ S, (p + 1)) =
      2 * (2 ^ a * (q ^ k * ∏ p ∈ S, p)) :=
    hbal.trans (congrArg (2 * ·) hn_eq)
  change (2 ^ a + 1) * (1 + q ^ k) * ∏ p ∈ S, (p + 1) =
      2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p
  rw [add_comm (2 ^ a) 1, pow_succ]
  linarith

private theorem prime_dvd_fermat_sub_one {q x : ℕ} (hq : q.Prime) (hbase : ¬ q ∣ x) :
    q ∣ x ^ (q - 1) - 1 :=
  Nat.dvd_of_mod_eq_zero <|
    Nat.pow_card_sub_one_sub_one_mod_card hq ((hq.coprime_iff_not_dvd.mpr hbase).symm)

private theorem prime_not_dvd_base_of_dvd_pow_add_one {q x a : ℕ}
    (hq : q.Prime) (ha : 0 < a) (hseed : q ∣ x ^ a + 1) : ¬ q ∣ x := by
  intro h
  have hpow := h.trans (dvd_pow_self x ha.ne')
  exact hq.not_dvd_one ((Nat.dvd_add_iff_right (n := 1) hpow).mpr hseed)

private theorem pow_add_one_factorization_eq_fermat_add_exponent {q x a : ℕ}
    (hq : q.Prime) (hq_ne_two : q ≠ 2) (hx : 1 < x) (ha : 0 < a)
    (hseed : q ∣ x ^ a + 1) :
    (x ^ a + 1).factorization q =
      (x ^ (q - 1) - 1).factorization q + a.factorization q := by
  let _ : Fact q.Prime := ⟨hq⟩
  have htwo : ¬ q ∣ 2 := fun h => hq_ne_two ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have hbase := prime_not_dvd_base_of_dvd_pow_add_one hq ha hseed
  have hpow (n : ℕ) : ¬ q ∣ x ^ n := fun h => hbase (hq.dvd_of_dvd_pow h)
  have hq_sub_pos : 0 < q - 1 := by have := hq.two_le; omega
  have hsq_exp_pos : 0 < a * 2 := by omega
  have hseed_base_gt : 1 < x ^ a := one_lt_pow₀ hx ha.ne'
  have hflt := prime_dvd_fermat_sub_one hq hbase
  have hsplit : x ^ (a * 2) - 1 = (x ^ a + 1) * (x ^ a - 1) := by
    rw [pow_mul]
    simpa only [one_pow] using Nat.sq_sub_sq (x ^ a) 1
  have hseed_sq : q ∣ x ^ (a * 2) - 1 := by
    rw [hsplit]
    exact dvd_mul_of_dvd_left hseed _
  have hminus : ¬ q ∣ x ^ a - 1 := by
    intro hd
    have hdiff : x ^ a + 1 - (x ^ a - 1) = 2 := by omega
    exact htwo (hdiff ▸ Nat.dvd_sub hseed hd)
  have hval_seed : padicValNat q (x ^ (a * 2) - 1) = padicValNat q (x ^ a + 1) := by
    rw [hsplit, padicValNat.mul (Nat.succ_ne_zero _) (Nat.sub_ne_zero_of_lt hseed_base_gt),
      padicValNat.eq_zero_of_not_dvd hminus, add_zero]
  have hval_exponent : padicValNat q (a * 2) = padicValNat q a := by
    rw [padicValNat.mul ha.ne' (by decide : (2 : ℕ) ≠ 0),
      padicValNat.eq_zero_of_not_dvd htwo, add_zero]
  have hval_fermat_exp : padicValNat q (q - 1) = 0 :=
    padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hq_sub_pos (by omega))
  have hodd := hq.odd_of_ne_two hq_ne_two
  have hleft := padicValNat.pow_sub_pow (p := q) (y := 1) hodd
    (one_lt_pow₀ hx hq_sub_pos.ne') hflt (hpow _) hsq_exp_pos.ne'
  have hright := padicValNat.pow_sub_pow (p := q) (y := 1) hodd
    (one_lt_pow₀ hx hsq_exp_pos.ne') hseed_sq (hpow _) hq_sub_pos.ne'
  simp only [one_pow, ← pow_mul] at hleft hright
  rw [Nat.mul_comm (q - 1) (a * 2), hright, hval_seed, hval_fermat_exp, add_zero,
    hval_exponent] at hleft
  simpa only [Nat.factorization_def _ hq] using hleft

private theorem prime_sq_dvd_pow_add_one_of_dvd_exponent {p x a : ℕ}
    (hp : p.Prime) (hp_ne_two : p ≠ 2) (hx : 1 < x) (ha : 0 < a)
    (hd_exp : p ∣ a) (hd_pow : p ∣ x ^ a + 1) :
    p ^ 2 ∣ x ^ a + 1 := by
  apply (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero (x ^ a))).mpr
  change 2 ≤ (x ^ a + 1).factorization p
  rw [pow_add_one_factorization_eq_fermat_add_exponent hp hp_ne_two hx ha hd_pow]
  have hp_sub_pos : 0 < p - 1 := by have := hp.two_le; omega
  have hflt_ne : x ^ (p - 1) - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (one_lt_pow₀ hx hp_sub_pos.ne')
  have hbase := prime_not_dvd_base_of_dvd_pow_add_one hp ha hd_pow
  have hflt_pos := hp.factorization_pos_of_dvd hflt_ne (prime_dvd_fermat_sub_one hp hbase)
  have ha_pos := hp.factorization_pos_of_dvd ha.ne' hd_exp
  omega

private theorem seed_factorization_mul_prime_pow {q a : ℕ}
    (hq : q.Prime) (hq_ne_two : q ≠ 2) (hseed : q ∣ 2 ^ a + 1) (j : ℕ) :
    (2 ^ (a * q ^ j) + 1).factorization q = (2 ^ a + 1).factorization q + j := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hpow : ¬ q ∣ (2 : ℕ) ^ a := fun h =>
    hq_ne_two ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
  have hodd : Odd (q ^ j) := (hq.odd_of_ne_two hq_ne_two).pow
  have hlift := padicValNat.pow_add_pow (p := q) (y := 1)
    (hq.odd_of_ne_two hq_ne_two) hseed hpow hodd
  simpa only [Nat.factorization_def _ hq, pow_mul, one_pow, padicValNat.prime_pow] using hlift

private theorem two_not_dvd_seed {a : ℕ} (ha : 0 < a) : ¬ 2 ∣ 2 ^ a + 1 :=
  fun hd => Nat.prime_two.not_dvd_one
    ((Nat.dvd_add_iff_right (n := 1) (dvd_pow_self 2 ha.ne')).mpr hd)

private theorem factorization_prod_distinct_primes {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (r : ℕ) :
    (∏ p ∈ S, p).factorization r = if r ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod_apply fun p hp => (hS p hp).ne_zero]
  calc
    _ = ∑ p ∈ S, if r = p then 1 else 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(hS p hp).factorization, Finsupp.single_apply]
      simp only [eq_comm]
    _ = _ := Finset.sum_ite_eq S r (fun _ => 1)

private theorem factorization_le_simple_indicator {a q k r x : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hS : ∀ p ∈ S, p.Prime)
    (hx : x ≠ 0) (hbalance : x ∣ 2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p)
    (hr_ne_two : r ≠ 2) (hr_ne_q : r ≠ q) :
    x.factorization r ≤ if r ∈ S then 1 else 0 := by
  have hprime_pow_ne : q ^ k ≠ 0 := pow_ne_zero _ hq.ne_zero
  have hprod_ne : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero
  have htwo_pow_ne : (2 : ℕ) ^ (a + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hval :=
    (Nat.factorization_le_iff_dvd hx (mul_ne_zero
      (mul_ne_zero htwo_pow_ne hprime_pow_ne) hprod_ne)).mpr hbalance r
  rw [Nat.factorization_mul (mul_ne_zero htwo_pow_ne hprime_pow_ne) hprod_ne,
    Nat.factorization_mul htwo_pow_ne hprime_pow_ne,
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.prime_two.factorization_pow, hq.factorization_pow,
    Finsupp.single_eq_of_ne hr_ne_two, Finsupp.single_eq_of_ne hr_ne_q,
    zero_add, zero_add, factorization_prod_distinct_primes hS] at hval
  exact hval

private theorem seed_factorization_le_simple_indicator {a q k r : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hS : ∀ p ∈ S, p.Prime)
    (hbalance : 2 ^ a + 1 ∣ 2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p)
    (hr_ne_two : r ≠ 2) (hr_ne_q : r ≠ q) :
    (2 ^ a + 1).factorization r ≤ if r ∈ S then 1 else 0 :=
  factorization_le_simple_indicator hq hS (Nat.succ_ne_zero _) hbalance hr_ne_two hr_ne_q

private theorem seed_factorization_le_one_of_single_repeated_prime {a q k r : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hS : ∀ p ∈ S, p.Prime)
    (hbalance : 2 ^ a + 1 ∣ 2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p)
    (hr_ne_two : r ≠ 2) (hr_ne_q : r ≠ q) :
    (2 ^ a + 1).factorization r ≤ 1 :=
  (seed_factorization_le_simple_indicator hq hS hbalance hr_ne_two hr_ne_q).trans (by
    split <;> decide)

private theorem seed_square_divisor_prime_eq {a q k r : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hS : ∀ p ∈ S, p.Prime)
    (hbalance : 2 ^ a + 1 ∣ 2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p) :
    r.Prime → r ≠ 2 → r ^ 2 ∣ 2 ^ a + 1 → r = q := by
  intro hr hr_ne_two hr_square
  by_contra hr_ne_q
  have hle :=
    seed_factorization_le_one_of_single_repeated_prime hq hS hbalance hr_ne_two hr_ne_q
  have hge := (hr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp hr_square
  change 2 ≤ (2 ^ a + 1).factorization r at hge
  exact (by decide : ¬ 2 ≤ (1 : ℕ)) (hge.trans hle)

private theorem seed_dvd_at_odd_multiple (b : ℕ) {m : ℕ} (hm : Odd m) :
    (2 : ℕ) ^ b + 1 ∣ 2 ^ (b * m) + 1 := by
  simpa only [pow_mul, one_pow] using hm.nat_add_dvd_pow_add_pow ((2 : ℕ) ^ b) 1

private theorem mul_add_one_lt_pow_add_one {x m : ℕ} (hx : 3 ≤ x) (hm : 2 ≤ m) :
    m * (x + 1) < x ^ m + 1 := by
  induction m, hm using Nat.le_induction with
  | base =>
    calc
      2 * (x + 1) < x * 3 := by omega
      _ ≤ x * x := Nat.mul_le_mul_left x hx
      _ < x ^ 2 + 1 := by rw [pow_two]; omega
  | succ m hm ih =>
    have hx_le : x + 1 ≤ x ^ m := calc
      x + 1 ≤ x * 2 := by omega
      _ ≤ x ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left x (by omega)
      _ ≤ x ^ m := Nat.pow_le_pow_right (by omega) hm
    calc
      (m + 1) * (x + 1) = m * (x + 1) + (x + 1) := by rw [Nat.add_mul, one_mul]
      _ ≤ x ^ m + x ^ m := Nat.add_le_add (Nat.lt_succ_iff.mp ih) hx_le
      _ ≤ x ^ (m + 1) := by
        rw [pow_succ, ← Nat.mul_two]
        exact Nat.mul_le_mul_left _ (by omega)
      _ < x ^ (m + 1) + 1 := Nat.lt_succ_self _

private theorem seed_lift_quotient_factorization_eq_exponent {b q j : ℕ}
    (hq : q.Prime) (hq_ne_two : q ≠ 2) (hq_seed : q ∣ 2 ^ b + 1) :
    ((2 ^ (b * q ^ j) + 1) / (2 ^ b + 1)).factorization q = j := by
  have hdiv := seed_dvd_at_odd_multiple b ((hq.odd_of_ne_two hq_ne_two).pow : Odd (q ^ j))
  rw [Nat.factorization_div hdiv, Finsupp.tsub_apply,
    seed_factorization_mul_prime_pow hq hq_ne_two hq_seed j, Nat.add_sub_cancel_left]

private theorem seed_lift_quotient_has_other_prime {b q : ℕ}
    (hb : 2 ≤ b) (hq : q.Prime) (hq_ne_two : q ≠ 2) (hq_seed : q ∣ 2 ^ b + 1) :
    ∃ r : ℕ, r.Prime ∧ r ≠ q ∧ r ∣ (2 ^ (b * q) + 1) / (2 ^ b + 1) := by
  have hdiv := seed_dvd_at_odd_multiple b (hq.odd_of_ne_two hq_ne_two)
  let d := (2 ^ (b * q) + 1) / (2 ^ b + 1)
  have hmul : (2 ^ b + 1) * d = 2 ^ (b * q) + 1 := Nat.mul_div_cancel' hdiv
  have hlt : q * (2 ^ b + 1) < 2 ^ (b * q) + 1 := by
    rw [pow_mul]
    have hx : 3 ≤ (2 : ℕ) ^ b := (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hb)
    exact mul_add_one_lt_pow_add_one hx hq.two_le
  have hqd : q < d := by
    by_contra! h
    have hle := Nat.mul_le_mul_left (2 ^ b + 1) h
    rw [hmul, Nat.mul_comm (2 ^ b + 1) q] at hle
    exact (not_le_of_gt hlt) hle
  have hval : d.factorization q = 1 := by
    change ((2 ^ (b * q) + 1) / (2 ^ b + 1)).factorization q = 1
    simpa only [pow_one] using
      seed_lift_quotient_factorization_eq_exponent (j := 1) hq hq_ne_two hq_seed
  have hq_dvd_d : q ∣ d := Nat.dvd_of_factorization_pos (by rw [hval]; decide)
  obtain ⟨m, hm⟩ := hq_dvd_d
  have hm_ne_one : m ≠ 1 := by
    rintro rfl
    rw [mul_one] at hm
    omega
  obtain ⟨r, hr, hrm⟩ := Nat.exists_prime_and_dvd hm_ne_one
  have hr_ne_q : r ≠ q := by
    rintro rfl
    have hsq : r ^ 2 ∣ d := by
      rw [hm, pow_two]
      exact Nat.mul_dvd_mul (dvd_refl r) hrm
    have hge := (hr.pow_dvd_iff_le_factorization (by omega : d ≠ 0)).mp hsq
    omega
  refine ⟨r, hr, hr_ne_q, ?_⟩
  change r ∣ d
  rw [hm]
  exact dvd_mul_of_dvd_right hrm q

private theorem order_of_negative_seed_base {b q r i : ℕ}
    (hq : q.Prime) (hq_ne_two : q ≠ 2) (hr : r.Prime)
    (hnew : r ∣ 2 ^ (b * q ^ (i + 1)) + 1) (hold : ¬ r ∣ 2 ^ (b * q ^ i) + 1) :
    orderOf (-((2 : ZMod r) ^ b)) = q ^ (i + 1) := by
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact r.Prime := ⟨hr⟩
  let x : ZMod r := -((2 : ZMod r) ^ b)
  have hiff (j : ℕ) : x ^ q ^ j = 1 ↔ r ∣ 2 ^ (b * q ^ j) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_two,
      pow_mul]
    dsimp only [x]
    rw [((hq.odd_of_ne_two hq_ne_two).pow : Odd (q ^ j)).neg_pow, neg_eq_iff_add_eq_zero]
  have hfin := (hiff (i + 1)).mpr hnew
  have hnot := fun he => hold ((hiff i).mp he)
  exact orderOf_eq_prime_pow (p := q) hnot hfin

private theorem twice_prime_pow_dvd_sub_one_of_new_seed_prime {b q r i : ℕ}
    (hq : q.Prime) (hq_ne_two : q ≠ 2) (hr : r.Prime) (hr_ne_two : r ≠ 2)
    (hnew : r ∣ 2 ^ (b * q ^ (i + 1)) + 1) (hold : ¬ r ∣ 2 ^ (b * q ^ i) + 1) :
    2 * q ^ (i + 1) ∣ r - 1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  let x : ZMod r := -((2 : ZMod r) ^ b)
  have horder : orderOf x = q ^ (i + 1) := order_of_negative_seed_base hq hq_ne_two hr hnew hold
  have hx_ne : x ≠ 0 := by
    intro hz
    have hfin : x ^ q ^ (i + 1) = 1 := horder ▸ pow_orderOf_eq_one x
    rw [hz, zero_pow (pow_ne_zero _ hq.ne_zero)] at hfin
    exact zero_ne_one hfin
  have hq_pow : q ^ (i + 1) ∣ r - 1 := by
    rw [← horder]
    exact ZMod.orderOf_dvd_card_sub_one hx_ne
  have hcop : Nat.Coprime 2 (q ^ (i + 1)) := by
    rw [Nat.prime_two.coprime_iff_not_dvd, ← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.mpr ((hq.odd_of_ne_two hq_ne_two).pow)
  exact hcop.mul_dvd_of_dvd_of_dvd (hr.even_sub_one hr_ne_two).two_dvd hq_pow

private theorem prime_pow_dvd_binary_order_of_new_seed_prime {b q r i : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hr : r.Prime)
    (hnew : r ∣ 2 ^ (b * q ^ (i + 1)) + 1) (hold : ¬ r ∣ 2 ^ (b * q ^ i) + 1) :
    q ^ (i + 1) ∣ orderOf (2 : ZMod r) := by
  let d := orderOf (2 : ZMod r)
  let x := -((2 : ZMod r) ^ b)
  have horder : orderOf x = q ^ (i + 1) := order_of_negative_seed_base hq hq2 hr hnew hold
  have hd : (2 : ZMod r) ^ d = 1 := pow_orderOf_eq_one _
  have hx : x ^ (2 * d) = 1 := by
    dsimp only [x]
    rw [pow_mul, neg_sq, ← pow_mul, ← pow_mul, show b * (2 * d) = d * (b * 2) by ac_rfl,
      pow_mul, hd, one_pow]
  have hdvd : q ^ (i + 1) ∣ 2 * d := horder ▸ orderOf_dvd_of_pow_eq_one hx
  have hcop : (q ^ (i + 1)).Coprime 2 :=
    ((Nat.coprime_primes hq Nat.prime_two).mpr hq2).pow_left _
  exact hcop.dvd_of_dvd_mul_left hdvd

private theorem prime_dvd_seed_at_mul_prime_pow_iff {b q j : ℕ} (hq : q.Prime) :
    q ∣ 2 ^ (b * q ^ j) + 1 ↔ q ∣ 2 ^ b + 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  simp only [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_two,
    pow_mul, ZMod.pow_card_pow]

private theorem prime_not_dvd_add_one_of_dvd_sub_one {q r : ℕ}
    (hq : q.Prime) (hq_ne_two : q ≠ 2) (hr_pos : 0 < r) (hminus : q ∣ r - 1) :
    ¬ q ∣ r + 1 := by
  intro hd
  have hdiff : r + 1 - (r - 1) = 2 := by omega
  have htwo : q ∣ 2 := hdiff ▸ Nat.dvd_sub hd hminus
  exact hq_ne_two ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp htwo)

private theorem seed_lift_forces_simple_prime_at {a b q k i : ℕ} {S : Finset ℕ}
    (hc : 2 ≤ b * q ^ i) (hq : q.Prime) (hq_ne_two : q ≠ 2) (hq_seed : q ∣ 2 ^ b + 1)
    (hS : ∀ p ∈ S, p.Prime)
    (hdiv_final : 2 ^ (b * q ^ (i + 1)) + 1 ∣ 2 ^ a + 1)
    (hbalance : 2 ^ a + 1 ∣ 2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p) :
    ∃ r ∈ S, 2 * q ^ (i + 1) ∣ r - 1 ∧
      r ∣ 2 ^ (b * q ^ (i + 1)) + 1 ∧ ¬ r ∣ 2 ^ (b * q ^ i) + 1 := by
  let c := b * q ^ i
  have hq_odd := hq.odd_of_ne_two hq_ne_two
  change 2 ≤ c at hc
  have hq_old : q ∣ 2 ^ c + 1 :=
    hq_seed.trans (seed_dvd_at_odd_multiple b (hq_odd.pow : Odd (q ^ i)))
  obtain ⟨r, hr, hr_ne_q, hr_quotient⟩ :=
    seed_lift_quotient_has_other_prime hc hq hq_ne_two hq_old
  have hdiv := seed_dvd_at_odd_multiple c hq_odd
  have hmul := Nat.mul_div_cancel' hdiv
  have hr_new : r ∣ 2 ^ (c * q) + 1 := by
    rw [← hmul]
    exact dvd_mul_of_dvd_right hr_quotient _
  have hnext : c * q = b * q ^ (i + 1) := by rw [pow_succ, ← mul_assoc]
  have hr_final : r ∣ 2 ^ a + 1 := (hnext ▸ hr_new).trans hdiv_final
  have hr_ne_two : r ≠ 2 := fun h =>
    two_not_dvd_seed (mul_pos (by omega : 0 < c) hq.pos) (h ▸ hr_new)
  have hr_not_old : ¬ r ∣ 2 ^ c + 1 := by
    intro hr_old
    have hsq_new : r ^ 2 ∣ 2 ^ (c * q) + 1 := by
      rw [← hmul, pow_two]
      exact Nat.mul_dvd_mul hr_old hr_quotient
    have hsq_final : r ^ 2 ∣ 2 ^ a + 1 := (hnext ▸ hsq_new).trans hdiv_final
    exact hr_ne_q (seed_square_divisor_prime_eq hq hS hbalance hr hr_ne_two hsq_final)
  have hr_mem : r ∈ S := by
    by_contra hnot
    have hle := seed_factorization_le_simple_indicator hq hS hbalance hr_ne_two hr_ne_q
    rw [if_neg hnot] at hle
    exact (not_lt_of_ge hle) (hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hr_final)
  rw [hnext] at hr_new
  exact ⟨r, hr_mem,
    twice_prime_pow_dvd_sub_one_of_new_seed_prime hq hq_ne_two hr hr_ne_two hr_new hr_not_old,
    hr_new, hr_not_old⟩

private theorem exponent_forces_simple_prime_with_full_order {a q k : ℕ} {S : Finset ℕ}
    (ha : 4 ≤ a) (hq : q.Prime) (hq_a : q ∣ a) (hq_seed : q ∣ 2 ^ a + 1)
    (hS : ∀ p ∈ S, p.Prime)
    (hbalance : 2 ^ a + 1 ∣ 2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p) :
    ∃ r ∈ S, (r ∣ 2 ^ a + 1) ∧ (2 * q ^ a.factorization q ∣ r - 1) ∧
      q ^ a.factorization q ∣ orderOf (2 : ZMod r) := by
  have ha_pos : 0 < a := by omega
  have hq_ne_two : q ≠ 2 := fun h => two_not_dvd_seed ha_pos (h ▸ hq_seed)
  obtain ⟨i, hi_succ⟩ := Nat.exists_eq_succ_of_ne_zero
    (hq.factorization_pos_of_dvd ha_pos.ne' hq_a).ne'
  have hi : a.factorization q = i + 1 := by simpa only [Nat.succ_eq_add_one] using hi_succ
  let b := a / q ^ a.factorization q
  have ha_split : a = b * q ^ (i + 1) := by
    rw [← hi, Nat.mul_comm b]
    exact (Nat.mul_div_cancel' (Nat.ordProj_dvd a q)).symm
  have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h => ha_pos.ne' (by simpa [h] using ha_split)
  have hq_base : q ∣ 2 ^ b + 1 :=
    (prime_dvd_seed_at_mul_prime_pow_iff hq).mp (ha_split ▸ hq_seed)
  have hc : 2 ≤ b * q ^ i := by
    by_contra! hlt
    have hc_le : b * q ^ i ≤ 1 := Nat.le_of_lt_succ hlt
    have hb_le := Nat.le_mul_of_pos_right b (pow_pos hq.pos i)
    have hb_one : b = 1 := Nat.le_antisymm (hb_le.trans hc_le) (Nat.succ_le_of_lt hb_pos)
    have hc_one : b * q ^ i = 1 := Nat.le_antisymm hc_le ((Nat.succ_le_of_lt hb_pos).trans hb_le)
    rw [hb_one] at hq_base
    change q ∣ 3 at hq_base
    have hq_three := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq_base
    rw [ha_split, pow_succ, ← mul_assoc, hc_one, one_mul, hq_three] at ha
    omega
  have hdiv_final : 2 ^ (b * q ^ (i + 1)) + 1 ∣ 2 ^ a + 1 := by
    rw [← ha_split]
  obtain ⟨r, hr, hcongr, hr_seed, hr_old⟩ :=
    seed_lift_forces_simple_prime_at hc hq hq_ne_two hq_base hS hdiv_final hbalance
  have hord := prime_pow_dvd_binary_order_of_new_seed_prime hq hq_ne_two (hS r hr) hr_seed hr_old
  exact ⟨r, hr, by simpa only [← ha_split] using hr_seed,
    by simpa only [hi] using hcongr, by simpa only [hi] using hord⟩

private theorem one_add_pow_factorization_two_of_even {x k : ℕ}
    (hx : Odd x) (hk : Even k) : (1 + x ^ k).factorization 2 = 1 := by
  have hne : 1 + x ^ k ≠ 0 := by positivity
  have htwo : 2 ∣ 1 + x ^ k :=
    even_iff_two_dvd.mp ((by decide : Odd (1 : ℕ)).add_odd (hx.pow : Odd (x ^ k)))
  have hge := Nat.prime_two.factorization_pos_of_dvd hne htwo
  obtain ⟨m, rfl⟩ := hk
  obtain ⟨t, ht⟩ : Odd (x ^ m) := hx.pow
  have hcore : 1 + x ^ (m + m) = 4 * (t * t + t) + 2 := by
    rw [pow_add, ht]
    ring
  have hno_four : ¬ (2 : ℕ) ^ 2 ∣ 1 + x ^ (m + m) := by
    rw [hcore]
    omega
  have hlt : ¬ 2 ≤ (1 + x ^ (m + m)).factorization 2 := fun h =>
    hno_four ((Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr h)
  omega

private theorem gcd_core_exponent_eq_gcd_two {q k : ℕ}
    (hq_gt : 1 < q) (hq_odd : Odd q) (hk : 0 < k)
    (hsq : ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ^ 2 ∣ 1 + q ^ k) :
    k.gcd (1 + q ^ k) = k.gcd 2 := by
  have hne : 1 + q ^ k ≠ 0 := by positivity
  have htwo : 2 ∣ 1 + q ^ k :=
    even_iff_two_dvd.mp ((by decide : Odd (1 : ℕ)).add_odd (hq_odd.pow : Odd (q ^ k)))
  have hback := Nat.dvd_gcd (Nat.gcd_dvd_left k 2) ((Nat.gcd_dvd_right k 2).trans htwo)
  refine Nat.dvd_antisymm (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_) hback
  apply (Nat.factorization_prime_le_iff_dvd
    (Nat.gcd_pos_of_pos_left (1 + q ^ k) hk).ne' two_ne_zero).mp
  intro r hr
  rw [Nat.factorization_gcd hk.ne' hne, Finsupp.inf_apply]
  by_cases hr_two : r = 2
  · subst r
    rw [Nat.prime_two.factorization_self]
    by_cases hk_two : 2 ∣ k
    · rw [one_add_pow_factorization_two_of_even hq_odd (even_iff_two_dvd.mpr hk_two)]
      exact Nat.min_le_right _ _
    · rw [Nat.factorization_eq_zero_of_not_dvd hk_two, Nat.zero_min]
      decide
  · by_cases hr_k : r ∣ k
    · have hr_not_core : ¬ r ∣ 1 + q ^ k := by
        intro hd
        have hsq_dvd := prime_sq_dvd_pow_add_one_of_dvd_exponent hr hr_two hq_gt hk hr_k
          (by simpa only [Nat.add_comm] using hd)
        exact hsq r hr hr_two (by simpa only [Nat.add_comm] using hsq_dvd)
      rw [Nat.factorization_eq_zero_of_not_dvd hr_not_core, Nat.min_zero]
      exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_dvd hr_k, Nat.zero_min]
      exact Nat.zero_le _

private theorem core_exponent_excludes_odd_multiples {q k b r : ℕ}
    (hq : 1 < q) (hk : 0 < k)
    (hsq : ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ^ 2 ∣ 1 + q ^ k)
    (hr : r.Prime) (hr_ne_two : r ≠ 2) (hr_base : r ∣ q ^ b + 1) :
    ¬ ∃ m : ℕ, Odd m ∧ r ∣ m ∧ k = b * m := by
  rintro ⟨m, hm, hr_m, rfl⟩
  have hdiv : q ^ b + 1 ∣ q ^ (b * m) + 1 := by
    simpa only [pow_mul, one_pow] using hm.nat_add_dvd_pow_add_pow (q ^ b) 1
  have hsq_dvd := prime_sq_dvd_pow_add_one_of_dvd_exponent hr hr_ne_two hq hk
    (dvd_mul_of_dvd_right hr_m b) (hr_base.trans hdiv)
  exact hsq r hr hr_ne_two (by simpa only [Nat.add_comm] using hsq_dvd)

private theorem three_core_odd_exponent_not_dvd_21 {k : ℕ}
    (hk : Odd k) (hsq : ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ^ 2 ∣ 1 + 3 ^ k) :
    ¬ 21 ∣ k := by
  rintro ⟨m, rfl⟩
  have hm := (Nat.odd_mul.mp hk).2
  apply core_exponent_excludes_odd_multiples (by decide : 1 < (3 : ℕ)) hk.pos hsq
    (by decide : Nat.Prime 7) (by decide) (by decide : 7 ∣ 3 ^ 3 + 1)
  exact ⟨7 * m, (by decide : Odd (7 : ℕ)).mul hm, dvd_mul_right 7 m, by
    rw [← mul_assoc]
    rfl⟩

private theorem seed_prime_successor_has_odd_divisor {a r : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hseed : r ∣ 2 ^ a + 1) :
    ∃ s : ℕ, s.Prime ∧ s ≠ 2 ∧ s ∣ r + 1 := by
  let t := (r + 1).factorization 2
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self (r + 1) 2
  by_cases hcompl : ordCompl[2] (r + 1) = 1
  · have hpow : (2 : ℕ) ^ t = r + 1 := by simpa only [hcompl, mul_one] using hsplit
    have ht_even : Even t := by
      by_contra hnot
      have ht_odd := Nat.not_even_iff_odd.mp hnot
      let _ : Fact r.Prime := ⟨hr⟩
      have hplus : (2 : ZMod r) ^ a = -1 := by
        apply eq_neg_iff_add_eq_zero.mpr
        simpa using (ZMod.natCast_eq_zero_iff (2 ^ a + 1) r).mpr hseed
      have hpow_cast := congrArg (fun n : ℕ => (n : ZMod r)) hpow
      have htwo_to_t : (2 : ZMod r) ^ t = 1 := by simpa using hpow_cast
      have hsame : ((2 : ZMod r) ^ a) ^ t = ((2 : ZMod r) ^ t) ^ a := by
        rw [← pow_mul, Nat.mul_comm a t, pow_mul]
      rw [hplus, htwo_to_t, ht_odd.neg_one_pow, one_pow] at hsame
      have hzero : (2 : ZMod r) = 0 := by
        simpa only [one_add_one_eq_two] using neg_eq_iff_add_eq_zero.mp hsame
      have hd := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using hzero)
      exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd)
    obtain ⟨m, hm⟩ := ht_even
    have hm2 : 2 ≤ m := by
      by_contra! hsmall
      interval_cases m <;> simp_all
    have hbig : 4 ≤ (2 : ℕ) ^ m := by
      exact Nat.pow_le_pow_right two_pos hm2
    have hd : (2 : ℕ) ^ m - 1 ∣ r := by
      have h := Nat.pow_sub_one_dvd_pow_sub_one 2 (show m ∣ t from ⟨2, by omega⟩)
      rwa [hpow, Nat.add_sub_cancel] at h
    have hr_big : (2 : ℕ) ^ m - 1 < r := by
      have hsquare : ((2 : ℕ) ^ m) ^ 2 = r + 1 := by
        rw [← pow_mul, show m * 2 = t by omega, hpow]
      have hlt := lt_self_pow₀ (by omega : 1 < (2 : ℕ) ^ m) (m := 2) (by decide)
      rw [hsquare] at hlt
      omega
    exact ((Nat.prime_def_lt'.mp hr).2 _ (by omega) hr_big hd).elim
  · obtain ⟨s, hs, hd⟩ := Nat.exists_prime_and_dvd hcompl
    refine ⟨s, hs, ?_, hd.trans (Nat.ordCompl_dvd _ _)⟩
    intro heq
    exact Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero r) (heq ▸ hd)

private theorem odd_prime_supply_balance {b u s : ℕ} {S : Finset ℕ}
    (hb : b ≠ 0) (hu : u ≠ 0) (hS : ∀ p ∈ S, p.Prime) (hs2 : s ≠ 2)
    (E : u * (∏ p ∈ S, (p + 1)) = (2 * b) * ∏ p ∈ S, p) :
    u.factorization s + (∑ p ∈ S, (p + 1).factorization s) =
      b.factorization s + if s ∈ S then 1 else 0 := by
  have hprod_ne := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero
  have hval := congrArg (fun n : ℕ => n.factorization s) E
  rw [Nat.factorization_mul hu (Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.succ_ne_zero _),
    Nat.factorization_mul (mul_ne_zero two_ne_zero hb) hprod_ne,
    Nat.factorization_mul two_ne_zero hb, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_prod_apply fun _ _ => Nat.succ_ne_zero _,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne hs2, zero_add,
    factorization_prod_distinct_primes hS] at hval
  exact hval

private theorem seed_prime_forces_unique_simple_successor_divisor {a b u r : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hb : b ≠ 0) (hS : ∀ p ∈ S, p.Prime) (hr : r ∈ S) (hr3 : r ≠ 3)
    (hseed : r ∣ 2 ^ a + 1)
    (houtside : ∀ s, s.Prime → s ≠ 2 → s ∣ r + 1 → ¬ s ∣ b)
    (E : u * (∏ p ∈ S, (p + 1)) = (2 * b) * ∏ p ∈ S, p) :
    ∃ s ∈ S, s ∣ r + 1 ∧ ¬ s ∣ u ∧ ∀ p ∈ S, s ∣ p + 1 → p = r := by
  classical
  have hr2 : r ≠ 2 := fun h => two_not_dvd_seed ha (h ▸ hseed)
  obtain ⟨s, hs, hs2, hds⟩ := seed_prime_successor_has_odd_divisor (hS r hr) hr2 hr3 hseed
  have hprod_ne := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero
  have hrhs := mul_ne_zero (mul_ne_zero two_ne_zero hb) hprod_ne
  have hu : u ≠ 0 := fun h => hrhs (by simpa [h] using E.symm)
  have hval := odd_prime_supply_balance hb hu hS hs2 E
  rw [Nat.factorization_eq_zero_of_not_dvd (houtside s hs hs2 hds), zero_add] at hval
  let f (p : ℕ) := (p + 1).factorization s
  have hpos : 1 ≤ f r := hs.dvd_iff_one_le_factorization (Nat.succ_ne_zero r) |>.mp hds
  have hsum : 1 ≤ ∑ p ∈ S, f p := hpos.trans
    (Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hr)
  change _ + (∑ p ∈ S, f p) = _ at hval
  have hs_mem : s ∈ S := by
    by_contra hnot
    rw [if_neg hnot] at hval
    omega
  rw [if_pos hs_mem] at hval
  refine ⟨s, hs_mem, hds, ?_, ?_⟩
  · intro hd
    have h := hs.factorization_pos_of_dvd hu hd
    omega
  · intro p hp hp_dvd
    by_contra hne
    have hp_pos : 1 ≤ f p := hs.dvd_iff_one_le_factorization (Nat.succ_ne_zero p) |>.mp hp_dvd
    have htwo : f r + f p ≤ ∑ z ∈ S, f z := by
      have hp' : p ∈ S.erase r := Finset.mem_erase.mpr ⟨hne, hp⟩
      have hle := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hp'
      rw [← Finset.add_sum_erase _ _ hr]
      exact Nat.add_le_add_left hle _
    omega

private theorem exponent_valuation_le_order_valuation_along_seed_edge {a q k : ℕ} {S : Finset ℕ}
    (ha : 4 ≤ a) (hq : q.Prime) (hq2 : q ≠ 2) (hqa : q ∣ a) (hseed : q ∣ 2 ^ a + 1)
    (hS : ∀ p ∈ S, p.Prime)
    (E : (2 ^ a + 1) * (1 + q ^ k) * (∏ p ∈ S, (p + 1)) =
      2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p) :
    ∃ r ∈ S, ∃ s ∈ S, (r ∣ 2 ^ a + 1) ∧ ¬ q ∣ r + 1 ∧ (s ∣ r + 1) ∧
      ¬ s ∣ (2 ^ a + 1) * (1 + q ^ k) ∧ (∀ p ∈ S, s ∣ p + 1 → p = r) ∧
      a.factorization q ≤ (orderOf (2 : ZMod r)).factorization q := by
  have ha_pos : 0 < a := by omega
  have hdiv : 2 ^ a + 1 ∣ 2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p := by
    rw [← E, mul_assoc]
    exact dvd_mul_right _ _
  obtain ⟨r, hr, hr_seed, hr_congr, hr_ord⟩ :=
    exponent_forces_simple_prime_with_full_order ha hq hqa hseed hS hdiv
  have hj : (a.factorization q) ≠ 0 := (hq.factorization_pos_of_dvd ha_pos.ne' hqa).ne'
  have hq_pred : q ∣ r - 1 :=
    ((dvd_pow_self q hj).trans (dvd_mul_left (q ^ a.factorization q) 2)).trans hr_congr
  have hr3 : r ≠ 3 := by
    intro h
    rw [h] at hq_pred
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq_pred)
  have hr2 : r ≠ 2 := fun h => two_not_dvd_seed ha_pos (h ▸ hr_seed)
  have hr_q : ¬ q ∣ r + 1 := prime_not_dvd_add_one_of_dvd_sub_one hq hq2 (hS r hr).pos hq_pred
  have houtside (s : ℕ) (hs : s.Prime) (hs2 : s ≠ 2)
      (hd : s ∣ r + 1) : ¬ s ∣ 2 ^ a * q ^ k := by
    intro h
    rcases hs.dvd_mul.mp h with htwo | hqpow
    · exact hs2 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp (hs.dvd_of_dvd_pow htwo))
    · have heq := (Nat.prime_dvd_prime_iff_eq hs hq).mp (hs.dvd_of_dvd_pow hqpow)
      exact hr_q (heq ▸ hd)
  obtain ⟨s, hs, hrs, hs_new, hs_unique⟩ := seed_prime_forces_unique_simple_successor_divisor
    ha_pos (b := 2 ^ a * q ^ k) (u := (2 ^ a + 1) * (1 + q ^ k))
    (mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ hq.ne_zero))
    hS hr hr3 hr_seed houtside (by simpa only [pow_succ', mul_assoc] using E)
  let _ : Fact r.Prime := ⟨hS r hr⟩
  have htwo_ne : (2 : ZMod r) ≠ 0 := by
    intro h
    exact hr2 ((Nat.prime_dvd_prime_iff_eq (hS r hr) Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 r).mp (by simpa only [Nat.cast_ofNat] using h)))
  have horder_ne : orderOf (2 : ZMod r) ≠ 0 := by
    intro h
    have hdvd := ZMod.orderOf_dvd_card_sub_one htwo_ne
    rw [h, zero_dvd_iff] at hdvd
    have := (hS r hr).two_le
    omega
  exact ⟨r, hr, s, hs, hr_seed, hr_q, hrs, hs_new, hs_unique,
    (hq.pow_dvd_iff_le_factorization horder_ne).mp hr_ord⟩

/-- Bound the binary orders of seed primes with a uniquely supplied
simple prime that contributes to the valuation at the repeated prime. -/
def H1 : Prop :=
  ∀ q : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    let k := n.factorization q
    4 ≤ S.card → R = {q} → 4 ≤ a → q.Prime → q ≠ 2 → 2 ≤ k → q ∣ 2 ^ a + 1 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ^ 2 ∣ 1 + q ^ k) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + q ^ k → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) →
    (2 ^ a + 1).factorization q + ∑ p ∈ S, (p + 1).factorization q = k →
    Nat.gcd k (1 + q ^ k) = Nat.gcd k 2 →
    (q = 3 → Odd k → ¬ 21 ∣ k) →
    ∀ r ∈ S, ∀ s ∈ S, r ∣ 2 ^ a + 1 → (¬ q ∣ r + 1) → s ∣ r + 1 →
      (¬ s ∣ (2 ^ a + 1) * (1 + q ^ k)) → (∀ p ∈ S, s ∣ p + 1 → p = r) →
      (q ∣ s + 1) → (orderOf (2 : ZMod r)).factorization q ≤ B

/-- Bound the binary orders of seed primes with a uniquely supplied
simple prime that does not contribute to the valuation at the repeated prime. -/
def H2 : Prop :=
  ∀ q : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    let k := n.factorization q
    4 ≤ S.card → R = {q} → 4 ≤ a → q.Prime → q ≠ 2 → 2 ≤ k → q ∣ 2 ^ a + 1 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ^ 2 ∣ 1 + q ^ k) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + q ^ k → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) →
    (2 ^ a + 1).factorization q + ∑ p ∈ S, (p + 1).factorization q = k →
    Nat.gcd k (1 + q ^ k) = Nat.gcd k 2 →
    (q = 3 → Odd k → ¬ 21 ∣ k) →
    ∀ r ∈ S, ∀ s ∈ S, r ∣ 2 ^ a + 1 → (¬ q ∣ r + 1) → s ∣ r + 1 →
      (¬ s ∣ (2 ^ a + 1) * (1 + q ^ k)) → (∀ p ∈ S, s ∣ p + 1 → p = r) →
      (¬ q ∣ s + 1) → (orderOf (2 : ZMod r)).factorization q ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H1_R2.H2 := by
  intro h1 h2 q
  obtain ⟨B1, hB1⟩ := h1 q
  obtain ⟨B2, hB2⟩ := h2 q
  refine ⟨max B1 B2, ?_⟩
  intro n hn S R a k hS hR ha hq hq2 hk hseed hsq hforced hbalance
  by_cases hqa : q ∣ a
  · have hprime (p : ℕ) (hp : p ∈ S) : p.Prime :=
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have E := (single_core_balance hn hR (by omega : 1 ≤ a)).2.2.2
    obtain ⟨r, hr, s, hs, hr_seed, hr_q, hrs, hs_new, hs_unique, hord⟩ :=
      exponent_valuation_le_order_valuation_along_seed_edge ha hq hq2 hqa hseed hprime E
    have hgcd := gcd_core_exponent_eq_gcd_two hq.one_lt (hq.odd_of_ne_two hq2) (by omega : 0 < k) hsq
    have h21 : q = 3 → Odd k → ¬ 21 ∣ k := by
      intro heq hodd
      exact three_core_odd_exponent_not_dvd_21 hodd (heq ▸ hsq)
    by_cases hq_s : q ∣ s + 1
    · exact hord.trans ((hB1 n hn hS hR ha hq hq2 hk hseed hsq hforced hbalance
        hgcd h21 r hr s hs hr_seed hr_q hrs hs_new hs_unique hq_s).trans (le_max_left B1 B2))
    · exact hord.trans ((hB2 n hn hS hR ha hq hq2 hk hseed hsq hforced hbalance
        hgcd h21 r hr s hs hr_seed hr_q hrs hs_new hs_unique hq_s).trans (le_max_right B1 B2))
  · change a.factorization q ≤ max B1 B2
    rw [Nat.factorization_eq_zero_of_not_dvd hqa]
    exact Nat.zero_le _

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H1_R2_H2_R1
