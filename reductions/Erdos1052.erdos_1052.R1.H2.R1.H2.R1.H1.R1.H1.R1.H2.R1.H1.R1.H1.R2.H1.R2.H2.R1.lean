import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2
import Mathlib

/-!
# Separate the small and large binary valuations in the high Fermat branch

The repeated odd kernel has at least two members. Its lower abundance and
admissibility ceiling also cap its cardinality at 9534. Write the binary
exponent as a power of two times an odd number. At valuation at least 35,
the order of the odd-part power of 2 modulo any odd prime divisor of the
binary shift is at least 2^36. Consequently the least repeated prime
is below every such divisor. Its entire contribution to the balance must be supplied
by the other odd shifts.

The two hypotheses isolate the finitely many valuation indices from 6
through 34 and the complementary case with this nonbinary supplier
constraint.
-/

namespace Erdos1052FermatSmallCandidates

private def squaredResidue (base modulus : ℕ) : ℕ → ℕ
  | 0 => base % modulus
  | v + 1 => squaredResidue base modulus v ^ 2 % modulus

private theorem squaredResidue_eq (base modulus v : ℕ) :
    squaredResidue base modulus v = base ^ (2 ^ v) % modulus := by
  induction v with
  | zero => simp [squaredResidue]
  | succ v ih =>
    rw [squaredResidue, ih, pow_succ (2 : ℕ) v, pow_mul base (2 ^ v) 2, ← Nat.pow_mod]

private def SmallCandidate (t p : ℕ) : Prop :=
  (t = 9 ∧ p = 2424833) ∨ (t = 11 ∧ p = 974849) ∨ (t = 12 ∧ p = 114689)

private instance (t p : ℕ) : Decidable (SmallCandidate t p) := by
  unfold SmallCandidate
  infer_instance

private def passes (t k : ℕ) : Bool :=
  let p := 2 ^ (t + 1) * k + 1
  decide (p < 5000000 ∧ p % 3 = 2 ∧ squaredResidue 2 p t + 1 = p → SmallCandidate t p)

private def scanBlock (t b : ℕ) : Bool :=
  (List.range 512).all fun i =>
    let j := 512 * b + i
    passes t (3 * j + 1) && passes t (3 * j + 2)

-- Check each bounded block separately to keep kernel reduction memory bounded.
section
set_option maxRecDepth 8000 in
private theorem scan_6_0 : scanBlock 6 0 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_6_1 : scanBlock 6 1 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_6_2 : scanBlock 6 2 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_6_3 : scanBlock 6 3 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_6_4 : scanBlock 6 4 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_6_5 : scanBlock 6 5 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_6_6 : scanBlock 6 6 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_6_7 : scanBlock 6 7 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_6_8 : scanBlock 6 8 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_6_9 : scanBlock 6 9 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_6_10 : scanBlock 6 10 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_6_11 : scanBlock 6 11 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_6_12 : scanBlock 6 12 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_6_13 : scanBlock 6 13 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_6_14 : scanBlock 6 14 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_6_15 : scanBlock 6 15 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_6_16 : scanBlock 6 16 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_6_17 : scanBlock 6 17 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_6_18 : scanBlock 6 18 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_6_19 : scanBlock 6 19 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_6_20 : scanBlock 6 20 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_6_21 : scanBlock 6 21 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_6_22 : scanBlock 6 22 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_6_23 : scanBlock 6 23 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_6_24 : scanBlock 6 24 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_6_25 : scanBlock 6 25 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_7_0 : scanBlock 7 0 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_7_1 : scanBlock 7 1 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_7_2 : scanBlock 7 2 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_7_3 : scanBlock 7 3 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_7_4 : scanBlock 7 4 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_7_5 : scanBlock 7 5 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_7_6 : scanBlock 7 6 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_7_7 : scanBlock 7 7 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_7_8 : scanBlock 7 8 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_7_9 : scanBlock 7 9 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_7_10 : scanBlock 7 10 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_7_11 : scanBlock 7 11 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_7_12 : scanBlock 7 12 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_8_0 : scanBlock 8 0 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_8_1 : scanBlock 8 1 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_8_2 : scanBlock 8 2 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_8_3 : scanBlock 8 3 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_8_4 : scanBlock 8 4 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_8_5 : scanBlock 8 5 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_8_6 : scanBlock 8 6 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_9_0 : scanBlock 9 0 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_9_1 : scanBlock 9 1 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_9_2 : scanBlock 9 2 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_9_3 : scanBlock 9 3 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_10_0 : scanBlock 10 0 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_10_1 : scanBlock 10 1 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_11_0 : scanBlock 11 0 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_12_0 : scanBlock 12 0 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_13_0 : scanBlock 13 0 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_14_0 : scanBlock 14 0 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_15_0 : scanBlock 15 0 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_16_0 : scanBlock 16 0 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_17_0 : scanBlock 17 0 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_18_0 : scanBlock 18 0 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_19_0 : scanBlock 19 0 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_20_0 : scanBlock 20 0 = true := by decide
set_option maxRecDepth 8000 in
private theorem scan_21_0 : scanBlock 21 0 = true := by decide

set_option maxRecDepth 8000 in
private theorem scan_verified (t b : ℕ) (ht : 6 ≤ t) (ht' : t ≤ 21)
    (hb : b ≤ 5000000 / 2 ^ (t + 1) / 3 / 512) : scanBlock t b = true := by
  revert hb
  interval_cases t
  all_goals
    intro hb
    norm_num at hb
    first | subst b | interval_cases b
  · exact scan_6_0
  · exact scan_6_1
  · exact scan_6_2
  · exact scan_6_3
  · exact scan_6_4
  · exact scan_6_5
  · exact scan_6_6
  · exact scan_6_7
  · exact scan_6_8
  · exact scan_6_9
  · exact scan_6_10
  · exact scan_6_11
  · exact scan_6_12
  · exact scan_6_13
  · exact scan_6_14
  · exact scan_6_15
  · exact scan_6_16
  · exact scan_6_17
  · exact scan_6_18
  · exact scan_6_19
  · exact scan_6_20
  · exact scan_6_21
  · exact scan_6_22
  · exact scan_6_23
  · exact scan_6_24
  · exact scan_6_25
  · exact scan_7_0
  · exact scan_7_1
  · exact scan_7_2
  · exact scan_7_3
  · exact scan_7_4
  · exact scan_7_5
  · exact scan_7_6
  · exact scan_7_7
  · exact scan_7_8
  · exact scan_7_9
  · exact scan_7_10
  · exact scan_7_11
  · exact scan_7_12
  · exact scan_8_0
  · exact scan_8_1
  · exact scan_8_2
  · exact scan_8_3
  · exact scan_8_4
  · exact scan_8_5
  · exact scan_8_6
  · exact scan_9_0
  · exact scan_9_1
  · exact scan_9_2
  · exact scan_9_3
  · exact scan_10_0
  · exact scan_10_1
  · exact scan_11_0
  · exact scan_12_0
  · exact scan_13_0
  · exact scan_14_0
  · exact scan_15_0
  · exact scan_16_0
  · exact scan_17_0
  · exact scan_18_0
  · exact scan_19_0
  · exact scan_20_0
  · exact scan_21_0

end

/-- The three possible small divisors in the Fermat search, without any primality assumption. -/
theorem small_fermat_candidates {t p : ℕ} (ht : 6 ≤ t)
    (hp : p < 5000000) (hcong : p % (2 ^ (t + 1)) = 1)
    (hmod : p % 3 = 2) (hdiv : p ∣ 2 ^ (2 ^ t) + 1) : SmallCandidate t p := by
  have hp0 : 0 < p := by omega
  have hp1 : 1 < p := by omega
  have ht' : t ≤ 21 := by
    by_contra h
    have hpow : 2 ^ 23 ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hlt : p < 2 ^ (t + 1) := lt_of_lt_of_le (hp.trans (by decide)) hpow
    rw [Nat.mod_eq_of_lt hlt] at hcong
    omega
  let k := p / 2 ^ (t + 1)
  have hpk : 2 ^ (t + 1) * k + 1 = p := by
    have h := Nat.mod_add_div p (2 ^ (t + 1))
    rw [hcong, add_comm] at h
    exact h
  have hk3 : k % 3 ≠ 0 := by
    intro hk0
    have hmp : (2 ^ (t + 1) * k) % 3 = 0 := by
      rw [Nat.mul_mod, hk0, Nat.mul_zero, Nat.zero_mod]
    rw [← hpk, Nat.add_mod, hmp] at hmod
    norm_num at hmod
  let j := k / 3
  let b := j / 512
  have hb : b ≤ 5000000 / 2 ^ (t + 1) / 3 / 512 :=
    Nat.div_le_div_right (Nat.div_le_div_right (Nat.div_le_div_right hp.le))
  have hi : j % 512 ∈ List.range 512 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hrem : squaredResidue 2 p t + 1 = p := by
    rw [squaredResidue_eq]
    have hz := Nat.mod_eq_zero_of_dvd hdiv
    have hl := Nat.mod_lt (2 ^ (2 ^ t)) hp0
    by_cases hlt : (2 ^ (2 ^ t)) % p + 1 < p
    · rw [Nat.add_mod, Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hlt] at hz
      omega
    · omega
  have hscan := scan_verified t b ht ht' hb
  have hpass := List.all_eq_true.mp hscan (j % 512) hi
  change (passes t (3 * (512 * b + j % 512) + 1) &&
    passes t (3 * (512 * b + j % 512) + 2)) = true at hpass
  have hj : 512 * b + j % 512 = j := by
    dsimp [b]
    rw [Nat.add_comm, Nat.mod_add_div]
  rw [hj, Bool.and_eq_true] at hpass
  have hk : k = 3 * j + 1 ∨ k = 3 * j + 2 := by
    have hsplit := Nat.mod_add_div k 3
    dsimp [j]
    omega
  have hpass : passes t k = true := by
    rcases hk with h | h
    · rw [h]
      exact hpass.1
    · rw [h]
      exact hpass.2
  dsimp [passes] at hpass
  rw [hpk] at hpass
  exact (of_decide_eq_true hpass) ⟨hp, hmod, hrem⟩

private theorem dvd_fermat_of_residue {p t : ℕ} (h : squaredResidue 2 p t + 1 = p) :
    p ∣ 2 ^ (2 ^ t) + 1 := by
  rw [squaredResidue_eq] at h
  apply Nat.dvd_of_mod_eq_zero
  calc
    (2 ^ (2 ^ t) + 1) % p = ((2 ^ (2 ^ t) % p) + 1) % p := by
      rw [Nat.add_mod (2 ^ (2 ^ t) % p) 1, Nat.mod_mod, ← Nat.add_mod]
    _ = 0 := by rw [h, Nat.mod_self]

/-- Each surviving candidate has a coprime divisor of the same Fermat number congruent to 2 mod 3. -/
theorem other_fermat_divisor {t p : ℕ} (hc : SmallCandidate t p) :
    ∃ b : ℕ, b % 3 = 2 ∧ p.Coprime b ∧ b ∣ 2 ^ (2 ^ t) + 1 := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨7455602825647884208337395736200454918783366342657, by decide, by decide,
      dvd_fermat_of_residue (by decide)⟩
  · exact ⟨3560841906445833920513, by decide, by decide, dvd_fermat_of_residue (by decide)⟩
  · exact ⟨26017793, by decide, by decide, dvd_fermat_of_residue (by decide)⟩

end Erdos1052FermatSmallCandidates

namespace Erdos1052FermatOrder

/-- The order of 2 modulo an odd prime divisor of a Fermat number is its doubled exponent. -/
theorem divisor_congruence {p t : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hdiv : p ∣ (2 : ℕ) ^ (2 ^ t) + 1) : p % 2 ^ (t + 1) = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact (2 < p) := ⟨hp2⟩
  have hsign : (2 : ZMod p) ^ (2 ^ t) = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff ((2 : ℕ) ^ (2 ^ t) + 1) p).mpr hdiv
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hnz : (2 : ZMod p) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by positivity : (2 : ℕ) ^ t ≠ 0)] at hsign
    exact (neg_ne_zero.mpr one_ne_zero) hsign.symm
  have horder : orderOf (2 : ZMod p) = 2 ^ (t + 1) := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by positivity)
    · rw [pow_succ (2 : ℕ), pow_mul, hsign]
      norm_num
    · intro q hq hqd
      have hq2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hqd)
      subst q
      rw [pow_succ (2 : ℕ), Nat.mul_div_cancel _ (by decide : 0 < 2), hsign]
      exact ZMod.neg_one_ne_one
  obtain ⟨k, hk⟩ : 2 ^ (t + 1) ∣ p - 1 := horder ▸ ZMod.orderOf_dvd_card_sub_one hnz
  have hpform : p = 2 ^ (t + 1) * k + 1 := by omega
  have hpow : 1 < (2 : ℕ) ^ (t + 1) := one_lt_pow₀ (by decide) (by omega)
  rw [hpform, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hpow]

end Erdos1052FermatOrder

open scoped BigOperators

namespace Erdos1052FermatSingleton

private theorem exists_prime_mod3_two {m : ℕ} (hm : m % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 3 = 2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ m := Nat.minFac_dvd m
    by_cases hp3 : p % 3 = 2
    · exact ⟨p, hp, hpd, hp3⟩
    obtain ⟨k, hk⟩ := hpd
    have hkpos : 0 < k := by
      by_contra! hk0
      have : k = 0 := by omega
      simp [this] at hk
      omega
    have hlt : k < m := by
      rw [hk]
      exact lt_mul_of_one_lt_left hkpos hp.one_lt
    have hmod := Nat.mul_mod p k 3
    rw [← hk, hm] at hmod
    have hprem : p % 3 = 0 ∨ p % 3 = 1 := by omega
    rcases hprem with hp0 | hp1
    · simp [hp0] at hmod
    · simp [hp1] at hmod
      obtain ⟨q, hq, hqk, hq3⟩ := ih k hlt hmod.symm
      exact ⟨q, hq, hqk.trans (hk ▸ dvd_mul_left _ _), hq3⟩

private theorem fermat_mod3_two {t : ℕ} (ht : 6 ≤ t) :
    (2 ^ (2 ^ t) + 1 : ℕ) % 3 = 2 := by
  obtain ⟨k, hk⟩ := dvd_pow_self (2 : ℕ) (by omega : t ≠ 0)
  have hpow : (2 ^ (2 ^ t) : ℕ) % 3 = 1 := by
    rw [hk, pow_mul, Nat.pow_mod]
    norm_num
  rw [Nat.add_mod, hpow]

/-- A repeated-prime kernel containing all Fermat divisors congruent to two modulo three
has at least two members under the lower abundance bound. -/
theorem kernel_card_ge_two {S : Finset ℕ} {t : ℕ} (ht : 6 ≤ t)
    (hfloor : ∀ p ∈ S, 2 < p)
    (hmass : 1000001 / 1000000 < ∏ p ∈ S, (1 + 5 / (p : ℚ)))
    (hsupplier : ∀ q : ℕ, q.Prime → q % 3 = 2 → q ∣ 2 ^ (2 ^ t) + 1 → q ∈ S) :
    2 ≤ S.card := by
  classical
  obtain ⟨p, hprime, hpdiv, hp3⟩ := exists_prime_mod3_two (fermat_mod3_two ht)
  have hpS := hsupplier p hprime hp3 hpdiv
  by_contra! hcard
  have hone : S.card = 1 := by
    have hpos := Finset.card_pos.mpr ⟨p, hpS⟩
    omega
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hone
  have hpz : p = z := Finset.mem_singleton.mp (hz ▸ hpS)
  subst z
  rw [hz, Finset.prod_singleton] at hmass
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hprime.pos
  have hsmall : (1 : ℚ) / 1000000 < 5 / (p : ℚ) := by linarith
  have hscaled := (lt_div_iff₀ hpQ).mp hsmall
  have hpmaxQ : (p : ℚ) < 5000000 := by linarith
  have hpmax : p < 5000000 := by exact_mod_cast hpmaxQ
  have hpcong := Erdos1052FermatOrder.divisor_congruence hprime (hfloor p hpS) hpdiv
  have hc := Erdos1052FermatSmallCandidates.small_fermat_candidates ht hpmax hpcong hp3 hpdiv
  obtain ⟨b, hb3, hcop, hbd⟩ := Erdos1052FermatSmallCandidates.other_fermat_divisor hc
  obtain ⟨q, hq, hqb, hq3⟩ := exists_prime_mod3_two hb3
  have hqS := hsupplier q hq hq3 (hqb.trans hbd)
  have hqp : q = p := Finset.mem_singleton.mp (hz ▸ hqS)
  subst q
  have hpd1 : p ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hqb
  exact hprime.not_dvd_one hpd1

private lemma fermat_not_five {t : ℕ} (ht : 6 ≤ t) :
    ¬ 5 ∣ (2 ^ (2 ^ t) + 1 : ℕ) := by
  have he : 4 ∣ (2 ^ t : ℕ) := by
    have hpow : (2 ^ t : ℕ) = 4 * 2 ^ (t - 2) := by
      conv_lhs => rw [show t = 2 + (t - 2) by omega, pow_add]
      norm_num
    exact ⟨2 ^ (t - 2), hpow⟩
  obtain ⟨u, hu⟩ := he
  have hpow : (2 ^ (2 ^ t) : ℕ) % 5 = 1 := by
    rw [hu, pow_mul, Nat.pow_mod]
    norm_num
  have hrem : (2 ^ (2 ^ t) + 1 : ℕ) % 5 = 2 := by
    rw [Nat.add_mod, hpow]
  intro h
  have := Nat.mod_eq_zero_of_dvd h
  omega

private lemma fac_one_of_dvd_not_sq {n p : ℕ} (hn0 : n ≠ 0) (hp : p.Prime)
    (hpd : p ∣ n) (hpnsq : ¬ p ^ 2 ∣ n) : n.factorization p = 1 := by
  have hge := (Nat.Prime.dvd_iff_one_le_factorization hp hn0).mp hpd
  have hlt : ¬ 2 ≤ n.factorization p := fun h =>
    hpnsq ((Nat.Prime.pow_dvd_iff_le_factorization hp hn0).mpr h)
  omega

private lemma pair_shifts_dvd {n p q : ℕ} (hp : p ∈ n.primeFactors)
    (hq : q ∈ n.primeFactors) (hne : p ≠ q)
    (hprod : ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) = 2 * n) :
    (1 + p ^ n.factorization p) * (1 + q ^ n.factorization q) ∣ 2 * n := by
  classical
  rw [← hprod]
  have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hp
    · exact hq
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun r => 1 + r ^ n.factorization r) hsub
  rwa [Finset.prod_pair hne] at hd

/-- The binary factor forces a nonsingleton repeated-prime kernel in the high Fermat branch. -/
theorem balance_kernel_card_ge_two {n t a : ℕ} {S : Finset ℕ} (ht : 6 ≤ t)
    (hFt : 2 ^ (2 ^ t) + 1 ∣ 2 ^ a + 1) (hd : 1 + 2 ^ a ∣ 2 * n)
    (hn0 : n ≠ 0) (h5 : 5 ∣ n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hge : ∀ p ∈ S, 25000 ≤ p)
    (hmass : 1000001 / 1000000 < ∏ p ∈ S, (1 + 5 / (p : ℚ)))
    (hbalance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    2 ≤ S.card := by
  apply kernel_card_ge_two ht (fun p hp => lt_of_lt_of_le (by decide) (hge p hp)) hmass
  intro p hp hp3 hpd
  have hp2 : p ≠ 2 := by
    rintro rfl
    have he : 2 ∣ (2 ^ (2 ^ t) : ℕ) := dvd_pow_self 2 (by positivity)
    omega
  have hp5 : p ≠ 5 := fun h => fermat_not_five ht (h ▸ hpd)
  have h2n : p ∣ 2 * n := (hpd.trans hFt).trans (by simpa [Nat.add_comm] using hd)
  have hpn : p ∣ n := (hp.dvd_mul.mp h2n).resolve_left
    (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  by_contra hnotpS
  have hpsq : ¬ p ^ 2 ∣ n := fun h => hnotpS ((hS p).mpr ⟨hp, hp2, h⟩)
  have h5sq : ¬ 5 ^ 2 ∣ n := fun h =>
    absurd (hge 5 ((hS 5).mpr ⟨by norm_num, by norm_num, h⟩)) (by norm_num)
  have hf5 := fac_one_of_dvd_not_sq hn0 (by norm_num : Nat.Prime 5) h5 h5sq
  have hfp := fac_one_of_dvd_not_sq hn0 hp hpn hpsq
  have hp5prime : Nat.Prime 5 := by norm_num
  have hpair := pair_shifts_dvd (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩)
    (Nat.mem_primeFactors.mpr ⟨hp5prime, h5, hn0⟩) hp5 hbalance
  simp only [hfp, hf5, pow_one] at hpair
  have h3p : 3 ∣ 1 + p := by omega
  have h9n : 3 ^ 2 ∣ n := by
    have h9 : 3 ^ 2 ∣ 2 * n := by
      rw [sq]
      exact (mul_dvd_mul h3p (by norm_num : 3 ∣ 1 + 5)).trans hpair
    omega
  exact absurd (hge 3 ((hS 3).mpr ⟨by norm_num, by norm_num, h9n⟩)) (by norm_num)

end Erdos1052FermatSingleton

open scoped BigOperators

namespace Erdos1052KernelCardinality

private theorem prod_scale {s : Finset ℕ} {c : ℚ} {x : ℕ → ℚ}
    (hc : 1 ≤ c) (hx : ∀ z, 0 ≤ x z) :
    1 + c * ((∏ z ∈ s, (1 + x z)) - 1) ≤ ∏ z ∈ s, (1 + c * x z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    let P : ℚ := ∏ z ∈ t, (1 + x z)
    have hP : 1 ≤ P := Finset.one_le_prod (fun z _ => by linarith [hx z])
    have hc0 : 0 ≤ c := by linarith
    have hm : 0 ≤ 1 + c * x a := by linarith [mul_nonneg hc0 (hx a)]
    have hdiff : 0 ≤ c * (c - 1) * x a * (P - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg hc0 (sub_nonneg.mpr hc)) (hx a)) (sub_nonneg.mpr hP)
    calc
      1 + c * ((1 + x a) * P - 1)
          ≤ (1 + c * x a) * (1 + c * (P - 1)) := by
            apply sub_nonneg.mp
            convert hdiff using 1
            ring
      _ ≤ (1 + c * x a) * (∏ z ∈ t, (1 + c * x z)) :=
        mul_le_mul_of_nonneg_left ih hm

/-- The two abundance bounds give a uniform cap on the number of repeated odd primes. -/
theorem card_le_9534 (S : Finset ℕ)
    (hgap : ∀ z ∈ S, S.card + 3 ≤ z)
    (hupper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hlower : 1000001 / 1000000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    S.card ≤ 9534 := by
  by_cases hk : 2 ≤ S.card
  · let c : ℚ := ((S.card : ℚ) + 3) / 5
    have hkq : (2 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hk
    have hc : 1 ≤ c := by dsimp [c]; linarith
    have hc0 : 0 < c := by linarith
    have hx (z : ℕ) : 0 ≤ (5 : ℚ) / (z : ℚ) :=
      div_nonneg (by norm_num) (Nat.cast_nonneg z)
    have hproduct :
        ∏ z ∈ S, (1 + c * (5 / (z : ℚ))) ≤
          ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
      apply Finset.prod_le_prod
      · intro z _
        linarith [mul_nonneg hc0.le (hx z)]
      · intro z hz
        have hzq : (S.card : ℚ) + 3 ≤ (z : ℚ) := by
          exact_mod_cast hgap z hz
        let d : ℚ := (z : ℚ) - 2 - (S.card : ℚ)
        have hd : 0 < d := by dsimp [d]; linarith
        have hdz : d ≤ (z : ℚ) := by dsimp [d]; linarith
        change 1 + c * (5 / (z : ℚ)) ≤ ((z : ℚ) + 1) / d
        calc
          1 + c * (5 / (z : ℚ)) = 1 + ((S.card : ℚ) + 3) / (z : ℚ) := by
            rw [← mul_div_assoc, show c * 5 = (S.card : ℚ) + 3 by dsimp [c]; ring]
          _ ≤ 1 + ((S.card : ℚ) + 3) / d := by
            exact add_le_add le_rfl (div_le_div_of_nonneg_left (by linarith) hd hdz)
          _ = ((z : ℚ) + 1) / d := by
            apply (eq_div_iff hd.ne').mpr
            rw [add_mul, one_mul, div_mul_cancel₀ _ hd.ne']
            dsimp [d]
            ring
    have hdelta : (1 : ℚ) / 1000000 < (∏ z ∈ S, (1 + 5 / (z : ℚ))) - 1 := by
      linarith
    have hscaled := prod_scale (s := S) hc hx
    have hstrict : 1 + c * (1 / 1000000) < (2101 : ℚ) / 2097 := by
      have hm := mul_lt_mul_of_pos_left hdelta hc0
      have hb := hscaled.trans (hproduct.trans hupper)
      exact (add_lt_add_of_le_of_lt le_rfl hm).trans_le hb
    have hbound : (S.card : ℚ) < 9535 := by
      dsimp [c] at hstrict
      linarith
    have hnat : S.card < 9535 := by exact_mod_cast hbound
    omega
  · omega

end Erdos1052KernelCardinality

open scoped BigOperators

namespace FermatBranch

theorem binary_divisor_lower_bound {p t u : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hd : p ∣ (2 : ℕ) ^ (2 ^ t * u) + 1) : 2 ^ (t + 1) < p := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact (2 < p) := ⟨hp2⟩
  let x : ZMod p := (2 : ZMod p) ^ u
  have hsign : x ^ (2 ^ t) = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff ((2 : ℕ) ^ (2 ^ t * u) + 1) p).mpr hd
    push_cast at hz
    rw [mul_comm (2 ^ t) u, pow_mul] at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hnz : x ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by positivity : (2 : ℕ) ^ t ≠ 0)] at hsign
    exact (neg_ne_zero.mpr one_ne_zero) hsign.symm
  have horder : orderOf x = 2 ^ (t + 1) := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by positivity)
    · rw [pow_succ (2 : ℕ), pow_mul, hsign]
      norm_num
    · intro q hq hqd
      have hq2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hqd)
      subst q
      rw [pow_succ (2 : ℕ), Nat.mul_div_cancel _ (by decide : 0 < 2), hsign]
      exact ZMod.neg_one_ne_one
  have hD : 2 ^ (t + 1) ∣ p - 1 := horder ▸ ZMod.orderOf_dvd_card_sub_one hnz
  have hle := Nat.le_of_dvd (by omega : 0 < p - 1) hD
  omega

theorem pow_dvd_other_shifts {n q k : ℕ} (hn : n ≠ 0) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqdiv : q ∣ n) (hdk : q ^ k ∣ n) (h2n : 2 ∣ n)
    (hNoBinary : ¬q ∣ 1 + 2 ^ n.factorization 2)
    (hbalance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    q ^ k ∣ ∏ p ∈ (n.primeFactors.erase 2).erase q, (1 + p ^ n.factorization p) := by
  let f (p : ℕ) := 1 + p ^ n.factorization p
  have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq, hqdiv, hn⟩
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn⟩
  have hqerase : q ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hq2, hqmem⟩
  have hd : q ^ k ∣ ∏ p ∈ n.primeFactors, f p := by
    change q ^ k ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)
    rw [hbalance]
    exact hdk.trans (dvd_mul_left n 2)
  have hs : q ^ k ∣ f 2 * (f q * ∏ p ∈ (n.primeFactors.erase 2).erase q, f p) := by
    rwa [Finset.mul_prod_erase _ _ hqerase, Finset.mul_prod_erase _ _ h2mem]
  have hc2 : (q ^ k).Coprime (f 2) :=
    ((hq.coprime_iff_not_dvd.mpr hNoBinary).pow_left k)
  have he := (hq.dvd_iff_one_le_factorization hn).mp hqdiv
  have hnq : ¬q ∣ f q := by
    intro h
    have hdvd : q ∣ q ^ n.factorization q := dvd_pow_self _ (by omega)
    have hone := Nat.dvd_sub h hdvd
    have hh : f q - q ^ n.factorization q = 1 := by simp [f]
    rw [hh] at hone
    exact hq.not_dvd_one hone
  have hcq : (q ^ k).Coprime (f q) :=
    ((hq.coprime_iff_not_dvd.mpr hnq).pow_left k)
  exact hcq.dvd_of_dvd_mul_left (hc2.dvd_of_dvd_mul_left hs)

end FermatBranch

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H2_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    64 ∣ padicValNat 2 n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    1000001 / 1000000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n → 126943 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) →
    (∃ t : ℕ, 6 ≤ t ∧ (∃ u : ℕ, Odd u ∧ padicValNat 2 n = 2 ^ t * u) ∧
      2 ^ (2 ^ t) + 1 ∣ 2 ^ padicValNat 2 n + 1 ∧
      ∃ p ∈ S, p ∣ 2 ^ (2 ^ t) + 1 ∧ p % 3 = 2) →
    (∃ q ∈ S, q < 5000005 * S.card) → (126943 ∈ S → S.card ≤ 238) →
    2 ≤ S.card → S.card ≤ 9534 →
    (∃ t ≤ 34, 6 ≤ t ∧ ∃ u : ℕ, Odd u ∧ padicValNat 2 n = 2 ^ t * u) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    64 ∣ padicValNat 2 n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    1000001 / 1000000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n → 126943 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) →
    (∃ t : ℕ, 6 ≤ t ∧ (∃ u : ℕ, Odd u ∧ padicValNat 2 n = 2 ^ t * u) ∧
      2 ^ (2 ^ t) + 1 ∣ 2 ^ padicValNat 2 n + 1 ∧
      ∃ p ∈ S, p ∣ 2 ^ (2 ^ t) + 1 ∧ p % 3 = 2) →
    (∃ q ∈ S, q < 5000005 * S.card) → (126943 ∈ S → S.card ≤ 238) →
    2 ≤ S.card → S.card ≤ 9534 →
    (∃ t ≥ 35, ∃ u : ℕ, Odd u ∧ padicValNat 2 n = 2 ^ t * u) →
    (∀ p : ℕ, p.Prime → 2 < p → p < 47670047670 →
      ¬ p ∣ 2 ^ padicValNat 2 n + 1) →
    (∃ q ∈ S, (∀ p ∈ S, q ≤ p) ∧ q < 47670047670 ∧
      q ^ n.factorization q ∣ ∏ p ∈ (n.primeFactors.erase 2).erase q,
        (1 + p ^ n.factorization p)) →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n h hsq S hS hadm1 hadm2 h3 h5 h7 h19 hres h64 h31 h223 h607 h3967
    hm64 hy1M hthin hge h8191 hn7933 h16381 hn19423 hn126 hgap1 hfermat hsmall h238
  have hn0 : n ≠ 0 := h.2.ne'
  have hprod := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2n : 2 ∣ n := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn0).mpr
    (by rw [hfac2]; exact (by decide : 1 ≤ 64).trans hm64)
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have hd_2a : 1 + 2 ^ padicValNat 2 n ∣ 2 * n := by
    rw [← hprod, ← hfac2]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have hDecomposition := hfermat
  obtain ⟨t, ht, ⟨u, hu, htu⟩, hFt, _⟩ := hDecomposition
  have hcard := Erdos1052FermatSingleton.balance_kernel_card_ge_two ht hFt hd_2a hn0 h5
    hS hge hy1M hprod
  have hcap := Erdos1052KernelCardinality.card_le_9534 S (fun z hz => (hadm1 z hz).2) hadm2 hy1M
  by_cases hlow : t ≤ 34
  · exact (hA1 n h hsq S hS hadm1 hadm2 h3 h5 h7 h19 hres h64 h31 h223 h607 h3967 hm64
      hy1M hthin hge h8191 hn7933 h16381 hn19423 hn126 hgap1 hfermat hsmall h238 hcard hcap
      ⟨t, hlow, ht, u, hu, htu⟩).trans (le_max_left _ _)
  · have ht35 : 35 ≤ t := Nat.succ_le_of_lt (Nat.lt_of_not_ge hlow)
    have hNoSmallBinary : ∀ p : ℕ, p.Prime → 2 < p → p < 47670047670 →
        ¬ p ∣ 2 ^ padicValNat 2 n + 1 := by
      intro p hp' hp2 hpl hd
      rw [htu] at hd
      have hpL := FermatBranch.binary_divisor_lower_bound hp' hp2 hd
      have hPow : (2 : ℕ) ^ 36 ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ ht35)
      have hThreshold : (47670047670 : ℕ) ≤ 2 ^ 36 := by decide
      exact (not_lt_of_ge (hThreshold.trans (hPow.trans hpL.le))) hpl
    have hSmallPrime := hsmall
    obtain ⟨q₀, hq₀, hq₀small⟩ := hSmallPrime
    have hSne : S.Nonempty := ⟨q₀, hq₀⟩
    let q := S.min' hSne
    have hq : q ∈ S := S.min'_mem hSne
    have hqmin : ∀ p ∈ S, q ≤ p := fun p hp' => S.min'_le p hp'
    have hqsmall : q < (47670047670 : ℕ) :=
      calc
        q ≤ q₀ := hqmin q₀ hq₀
        _ < 5000005 * S.card := hq₀small
        _ ≤ 5000005 * 9534 := Nat.mul_le_mul_left 5000005 hcap
        _ = 47670047670 := rfl
    obtain ⟨hqPrime, hq2, hqSq⟩ := (hS q).mp hq
    have hq2lt : 2 < q := (by decide : 2 < 25000).trans_le (hge q hq)
    have hqd : q ∣ n := (dvd_pow_self q (by decide : 2 ≠ 0)).trans hqSq
    have hqPow : q ^ n.factorization q ∣ n :=
      (hqPrime.pow_dvd_iff_le_factorization hn0).mpr le_rfl
    have hqNo : ¬q ∣ 1 + 2 ^ n.factorization 2 := by
      rw [hfac2, add_comm]
      exact hNoSmallBinary q hqPrime hq2lt hqsmall
    have hqSupply := FermatBranch.pow_dvd_other_shifts hn0 hqPrime hq2 hqd hqPow h2n hqNo hprod
    exact (hA2 n h hsq S hS hadm1 hadm2 h3 h5 h7 h19 hres h64 h31 h223 h607 h3967 hm64
      hy1M hthin hge h8191 hn7933 h16381 hn19423 hn126 hgap1 hfermat hsmall h238 hcard hcap
      ⟨t, ht35, u, hu, htu⟩ hNoSmallBinary ⟨q, hq, hqmin, hqsmall, hqSupply⟩).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H2_R1
