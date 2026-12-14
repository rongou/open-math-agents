import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1
import Mathlib

/-!
# Prime-power sieves for the even case of A076495

For a candidate with `σ(n) % n = 5`, put `P = p ^ n.factorization p`
and `m = n / P`. Then `P ∣ σ(m) + 5 * (p - 1)`, not just the
previous congruence modulo `p`. This also bounds each `P` by that
positive quantity. If `4 ∣ n`, the number of odd prime factors
`q ≡ 1 [MOD 4]` with exponent `2 [MOD 4]` is odd.

The two remaining cases distinguish an even or an odd exponent of two.
-/

open ArithmeticFunction Finset

namespace OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R2

private theorem sigma_geom_identity {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p - 1) * sigma 1 (p ^ e) + 1 = p ^ (e + 1) := by
  rw [sigma_one_apply_prime_pow hp, mul_comm]
  simpa only [Nat.sub_add_cancel hp.one_lt.le] using geom_sum_mul_add (p - 1) (e + 1)

private theorem remainder_eq_add {n : ℕ} (h : sigma 1 n % n = 5) :
    sigma 1 n = n * (sigma 1 n / n) + 5 := by
  simpa only [h] using (Nat.div_add_mod (sigma 1 n) n).symm

/-- A prime-power divisibility test on the complementary divisor sum. -/
theorem full_prime_power_congruence {n p : ℕ} (hp : p.Prime)
    (h : sigma 1 n % n = 5) :
    p ^ n.factorization p ∣
      sigma 1 (n / p ^ n.factorization p) + 5 * (p - 1) := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp at h
  let e := n.factorization p
  let m := n / p ^ e
  let j := sigma 1 n / n
  have hsplit : p ^ e * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hcop : Nat.Coprime (p ^ e) m :=
    (Nat.coprime_ordCompl hp hn).pow_left _
  have hmul : sigma 1 n = sigma 1 (p ^ e) * sigma 1 m := by
    rw [← hsplit, isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hid :
      (sigma 1 m + 5 * (p - 1)) + (p - 1) * (n * j) =
        p ^ (e + 1) * sigma 1 m := by
    calc
      _ = (p - 1) * sigma 1 n + sigma 1 m := by rw [remainder_eq_add h]; ring
      _ = ((p - 1) * sigma 1 (p ^ e) + 1) * sigma 1 m := by rw [hmul]; ring
      _ = _ := by rw [sigma_geom_identity hp]
  have hd : p ^ e ∣ (p - 1) * (n * j) := by
    have hdn : p ^ e ∣ n := ⟨m, hsplit.symm⟩
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdn _) _
  change p ^ e ∣ sigma 1 m + 5 * (p - 1)
  apply (Nat.dvd_add_iff_left hd).mpr
  rw [hid, pow_succ, mul_assoc]
  exact dvd_mul_right _ _

/-- Every prime power of a candidate is bounded by the corresponding cofactor. -/
theorem prime_power_le_complement {n p : ℕ} (hp : p.Prime)
    (h : sigma 1 n % n = 5) :
    p ^ n.factorization p ≤
      sigma 1 (n / p ^ n.factorization p) + 5 * (p - 1) :=
  Nat.le_of_dvd (by have := hp.one_lt; omega) (full_prime_power_congruence hp h)

private theorem even_pow_sigma_cast {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (k : ℕ) :
    (sigma 1 (q ^ (2 * k)) : ZMod 4) =
      1 + (k : ZMod 4) * ((q : ZMod 4) + 1) := by
  have hqodd := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  have hqodd' : (q : ZMod 4).val % 2 = 1 := by
    rw [ZMod.val_natCast]
    omega
  have hsquare : (q : ZMod 4) ^ 2 = 1 :=
    (by decide : ∀ z : ZMod 4, z.val % 2 = 1 → z ^ 2 = 1) _ hqodd'
  rw [sigma_one_apply_prime_pow hq, Nat.cast_sum]
  push_cast
  have hbase (j : ℕ) : (q : ZMod 4) ^ (2 * j) = 1 := by rw [pow_mul, hsquare, one_pow]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      show 2 * k + 1 + 1 = 2 * (k + 1) by omega, hbase (k + 1),
      pow_succ (q : ZMod 4) (2 * k), hbase k, one_mul, Nat.cast_succ]
    ring

/-- A candidate divisible by four has an odd number of prime factors
    congruent to one mod four and with exponent two mod four. -/
theorem odd_special_prime_count {n : ℕ} (h4 : 4 ∣ n)
    (ho : Odd (sigma 1 n)) (h : sigma 1 n % n = 5) :
    Odd (n.primeFactors.filter (fun q => q % 4 = 1 ∧ n.factorization q % 4 = 2)).card := by
  classical
  have hn : n ≠ 0 := by rintro rfl; simp at h
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (show 2 ∣ 4 by decide).trans h4, hn⟩
  have he2 : 2 ≤ n.factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn).mp (by simpa using h4)
  have h4σ : (sigma 1 n : ZMod 4) = 1 := by
    have hz : (n : ZMod 4) = 0 := (ZMod.natCast_eq_zero_iff n 4).2 h4
    rw [remainder_eq_add h]
    push_cast
    rw [hz, zero_mul, zero_add]
    decide
  have hσ2 : (sigma 1 (2 ^ n.factorization 2) : ZMod 4) = -1 := by
    have hg := congrArg (fun x : ℕ => (x : ZMod 4))
      (sigma_geom_identity Nat.prime_two (n.factorization 2))
    have hz : (2 : ZMod 4) ^ (n.factorization 2 + 1) = 0 := by
      rw [show n.factorization 2 + 1 = 2 + (n.factorization 2 - 1) by omega, pow_add]
      rw [show (2 : ZMod 4) ^ 2 = 0 by decide, zero_mul]
    push_cast at hg
    simp only [one_mul] at hg
    change (sigma 1 (2 ^ n.factorization 2) : ZMod 4) + 1 =
      (2 : ZMod 4) ^ (n.factorization 2 + 1) at hg
    rw [hz, ← eq_neg_iff_add_eq_zero] at hg
    exact hg
  have hfac (q : ℕ) (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2) :
      (sigma 1 (q ^ n.factorization q) : ZMod 4) =
        if q % 4 = 1 ∧ n.factorization q % 4 = 2 then -1 else 1 := by
    obtain ⟨k, hk⟩ := SigmaR2.factorizationEvenOfOddSigma ho q hq hq2
    have hke : n.factorization q = 2 * k := by omega
    rw [hke, even_pow_sigma_cast (Nat.prime_of_mem_primeFactors hq) hq2]
    have hodd := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hq).odd_of_ne_two hq2)
    have hqcast : (q : ZMod 4).val = q % 4 := ZMod.val_natCast _ _
    have hkcast : (k : ZMod 4).val = k % 4 := ZMod.val_natCast _ _
    have htable : ∀ q k : ZMod 4, q.val % 2 = 1 →
        1 + k * (q + 1) = (if q.val = 1 ∧ k.val % 2 = 1 then -1 else 1) := by decide
    simpa only [hqcast, hkcast, show (k % 4) % 2 = k % 2 by omega, show (2 * k) % 4 = 2 ↔ k % 2 = 1 by omega] using
      htable (q : ZMod 4) (k : ZMod 4) (by rw [hqcast]; omega)
  have hprod :
      (∏ q ∈ n.primeFactors.erase 2, (sigma 1 (q ^ n.factorization q) : ZMod 4)) =
        (-1 : ZMod 4) ^ (n.primeFactors.filter (fun q => q % 4 = 1 ∧ n.factorization q % 4 = 2)).card := by
    have hfilter : (n.primeFactors.erase 2).filter
        (fun q => q % 4 = 1 ∧ n.factorization q % 4 = 2) = n.primeFactors.filter (fun q => q % 4 = 1 ∧ n.factorization q % 4 = 2) := by
      ext q
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨⟨_, hmem⟩, hres, he⟩
        exact ⟨hmem, hres, he⟩
      · rintro ⟨hmem, hres, he⟩
        exact ⟨⟨by omega, hmem⟩, hres, he⟩
    have hprod' : ∀ s : Finset ℕ, (∏ q ∈ s,
        (if q % 4 = 1 ∧ n.factorization q % 4 = 2 then (-1 : ZMod 4) else 1)) =
      (-1 : ZMod 4) ^ (s.filter
        (fun q => q % 4 = 1 ∧ n.factorization q % 4 = 2)).card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert q s hq ih =>
        rw [Finset.prod_insert hq, ih]
        by_cases hs : q % 4 = 1 ∧ n.factorization q % 4 = 2
        · rw [if_pos hs, Finset.filter_insert, if_pos hs,
            Finset.card_insert_of_notMem (fun hm => hq (Finset.mem_filter.mp hm).1), pow_succ, mul_comm]
        · rw [if_neg hs, one_mul, Finset.filter_insert, if_neg hs]
    calc
      _ = ∏ q ∈ n.primeFactors.erase 2,
          (if q % 4 = 1 ∧ n.factorization q % 4 = 2 then (-1 : ZMod 4) else 1) := by
        apply Finset.prod_congr rfl
        intro q hq
        exact hfac q (Finset.mem_erase.mp hq).2 (Finset.mem_erase.mp hq).1
      _ = _ := by rw [hprod', hfilter]
  rw [isMultiplicative_sigma.multiplicative_factorization _ hn, Finsupp.prod,
    Nat.support_factorization, Nat.cast_prod,
    ← Finset.mul_prod_erase n.primeFactors _ h2, hσ2, hprod] at h4σ
  by_contra hnodd
  obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp hnodd
  rw [show (n.primeFactors.filter (fun q => q % 4 = 1 ∧ n.factorization q % 4 = 2)).card = 2 * j by omega,
    pow_mul, show (-1 : ZMod 4) ^ 2 = 1 by decide, one_pow, mul_one] at h4σ
  exact (by decide : (-1 : ZMod 4) ≠ 1) h4σ

/-- The remaining square-type case: the exponent of two is even. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 3 ≤ n.primeFactors.card → Odd (sigma 1 n) → 4 ∣ n →
    (∀ p ∈ n.primeFactors, p ^ n.factorization p ∣
      sigma 1 (n / p ^ n.factorization p) + 5 * (p - 1)) →
    Odd (n.primeFactors.filter (fun q => q % 4 = 1 ∧ n.factorization q % 4 = 2)).card → Even (n.factorization 2) → sigma 1 n % n ≠ 5

/-- The remaining twice-a-square-type case: the exponent of two is odd. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → 3 ≤ n.primeFactors.card → Odd (sigma 1 n) → 4 ∣ n →
    (∀ p ∈ n.primeFactors, p ^ n.factorization p ∣
      sigma 1 (n / p ^ n.factorization p) + 5 * (p - 1)) →
    Odd (n.primeFactors.filter (fun q => q % 4 = 1 ∧ n.factorization q % 4 = 2)).card → Odd (n.factorization 2) → sigma 1 n % n ≠ 5

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R2_H4_R1.H2 := by
  intro h1 h2 n he hc ho h4 _ h
  have hs (p : ℕ) (hp : p ∈ n.primeFactors) := full_prime_power_congruence
    (Nat.prime_of_mem_primeFactors hp) h
  have hc' := odd_special_prime_count h4 ho h
  rcases Nat.even_or_odd (n.factorization 2) with hn | hn
  · exact h1 n he hc ho h4 hs hc' hn h
  · exact h2 n he hc ho h4 hs hc' hn h

end OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R2
