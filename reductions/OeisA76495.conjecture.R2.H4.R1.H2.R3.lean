import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1
import Mathlib

/-!
# Prime-power sieves and large-support obstructions for A076495

This reduction combines prime-power divisibility, a parity test modulo four,
and quantitative abundance bounds for two progressions of valuations.
-/

open ArithmeticFunction Finset
namespace A076495StandalonePrimePower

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

end A076495StandalonePrimePower

open ArithmeticFunction Finset
namespace A076495StandaloneMersenne

private lemma residue {d a s k period : ℕ} (hm : (2 : ZMod d) ^ period = 1)
    (ha : period ∣ a + 1) (hs : Nat.Coprime 2 s)
    (h : sigma 1 (2 ^ a * s ^ 2) = k * (2 ^ a * s ^ 2) + 5) :
    (k : ZMod d) * (s : ZMod d)^2 + 10 = 0 := by
  obtain ⟨j,hj⟩ := ha
  have hp : (2 : ZMod d) ^ (a+1) = 1 := by rw [hj, pow_mul, hm, one_pow]
  have hid : sigma 1 (2 ^ a) + 1 = 2 ^ (a+1) := by
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    simpa using geom_sum_mul_add (1 : ℕ) (a+1)
  have hz : (sigma 1 (2 ^ a) : ZMod d) = 0 := by
    have hh := congrArg (fun x : ℕ => (x : ZMod d)) hid
    push_cast at hh
    rw [hp] at hh
    exact add_right_cancel (by simpa only [zero_add] using hh : _ + (1 : ZMod d) = 0 + 1)
  have hh := congrArg (fun x : ℕ => (x : ZMod d)) h
  rw [isMultiplicative_sigma.map_mul_of_coprime ((hs.pow_left a).pow_right 2)] at hh
  push_cast at hh
  rw [hz, zero_mul] at hh
  calc
    _ = ((k : ZMod d) * (s : ZMod d)^2) * ((2 : ZMod d) ^ a * 2) + 10 := by
      rw [← pow_succ, hp, mul_one]
    _ = 2 * ((k : ZMod d) * (2 ^ a * (s : ZMod d) ^ 2) + 5) := by ring
    _ = 0 := by rw [← hh, mul_zero]

private lemma nonzero_residue {d : ℕ} [NeZero d] {k s : ℕ}
    (h10 : (10 : ZMod d) ≠ 0)
    (h : (k : ZMod d) * (s : ZMod d)^2 + 10 = 0) : ¬d ∣ s := by
  intro hd
  rw [(ZMod.natCast_eq_zero_iff s d).2 hd, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, zero_add] at h
  exact h10 h

private lemma small_quotient_impossible (k s : ℕ) (hk : k < 23)
    (h3 : (k : ZMod 3) * (s : ZMod 3)^2 + 10 = 0)
    (h11 : (k : ZMod 11) * (s : ZMod 11)^2 + 10 = 0)
    (h31 : (k : ZMod 31) * (s : ZMod 31)^2 + 10 = 0) : False := by
  have check3 : ∀ x y : ZMod 3, x * y^2 + 10 = 0 → x.val = 2 := by decide
  have hkm := check3 _ _ h3
  rw [ZMod.val_natCast] at hkm
  have hcases : k = 2 ∨ k = 5 ∨ k = 8 ∨ k = 11 ∨ k = 14 ∨ k = 17 ∨ k = 20 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide : ∀ s : ZMod 11, 2 * s^2 + 10 ≠ 0) _ h11
  · exact (by decide : ∀ s : ZMod 31, 5 * s^2 + 10 ≠ 0) _ h31
  · exact (by decide : ∀ s : ZMod 11, 8 * s^2 + 10 ≠ 0) _ h11
  · exact (by decide : ∀ s : ZMod 11, 11 * s^2 + 10 ≠ 0) _ h11
  · exact (by decide : ∀ s : ZMod 31, 14 * s^2 + 10 ≠ 0) _ h31
  · exact (by decide : ∀ s : ZMod 11, 17 * s^2 + 10 ≠ 0) _ h11
  · exact (by decide : ∀ s : ZMod 31, 20 * s^2 + 10 ≠ 0) _ h31

theorem quotient_and_prime_exclusions {a s k : ℕ} (ha : 10 ∣ a+1)
    (hs : Nat.Coprime 2 s)
    (h : sigma 1 (2 ^ a * s ^ 2) = k * (2 ^ a * s ^ 2) + 5) :
    23 ≤ k ∧ ¬3 ∣ s ∧ ¬11 ∣ s ∧ ¬31 ∣ s := by
  have h3 := residue (d := 3) (by decide) ha hs h
  have h11 := residue (d := 11) (by decide) ha hs h
  have h31 := residue (d := 31) (by decide) ha hs h
  exact ⟨Nat.le_of_not_gt (fun hk => small_quotient_impossible k s hk h3 h11 h31),
    nonzero_residue (by decide) h3, nonzero_residue (by decide) h11,
    nonzero_residue (by decide) h31⟩

end A076495StandaloneMersenne

open ArithmeticFunction Finset
namespace A076495StandaloneMersenne

private def place (p : ℕ) : ℕ :=
  p / 3 - (if 11 < p then 1 else 0) - (if 31 < p then 1 else 0)

private lemma place_pos {p : ℕ} (hp : 5 ≤ p) : 1 ≤ place p := by
  unfold place
  split_ifs <;> omega

private lemma place_strict {p q : ℕ} (hp : 5 ≤ p) (hpo : p % 2 = 1) (hp3 : p % 3 ≠ 0)
    (hp11 : p ≠ 11) (hp31 : p ≠ 31)
    (hq : 5 ≤ q) (hqo : q % 2 = 1) (hq3 : q % 3 ≠ 0)
    (hq11 : q ≠ 11) (hq31 : q ≠ 31) (hpq : p < q) :
    place p < place q := by
  unfold place
  split_ifs <;> omega

private def lower (i : ℕ) : ℕ :=
  if i < 8 then [5,7,13,17,19,23,25,29][i]! else 3*i+10

private lemma place_lower {p i : ℕ} (hp : 5 ≤ p) (ho : p % 2 = 1)
    (h3 : p % 3 ≠ 0) (h11 : p ≠ 11) (h31 : p ≠ 31)
    (hi : i + 1 ≤ place p) : lower i ≤ p := by
  unfold place at hi
  unfold lower
  split_ifs with h
  · interval_cases i <;> norm_num <;> split_ifs at hi <;> omega
  · split_ifs at hi <;> omega

private lemma lower_ge (i : ℕ) : 2 ≤ lower i := by
  unfold lower
  split_ifs with h
  · interval_cases i <;> decide
  · omega

private lemma rank_lower {s : Finset ℕ}
    (hs : ∀ p ∈ s, 5 ≤ p ∧ p % 2 = 1 ∧ p % 3 ≠ 0 ∧ p ≠ 11 ∧ p ≠ 31)
    (i : Fin s.card) : lower i.val ≤ s.orderEmbOfFin rfl i := by
  let f := s.orderEmbOfFin rfl
  have hf (j : Fin s.card) := hs (f j) (Finset.orderEmbOfFin_mem _ _ _)
  have hstr : StrictMono (fun j => place (f j)) := by
    intro j k hjk
    obtain ⟨hj1, hj2, hj3, hj11, hj31⟩ := hf j
    obtain ⟨hk1, hk2, hk3, hk11, hk31⟩ := hf k
    exact place_strict hj1 hj2 hj3 hj11 hj31 hk1 hk2 hk3 hk11 hk31 (f.strictMono hjk)
  have hc : (Finset.Iic i).card ≤ (Finset.Icc 1 (place (f i))).card := by
    apply Finset.card_le_card_of_injOn (fun j => place (f j))
    · intro j hj
      exact Finset.mem_Icc.mpr ⟨place_pos (hf j).1, hstr.monotone (Finset.mem_Iic.mp hj)⟩
    · exact hstr.injective.injOn
  rw [Fin.card_Iic, Nat.card_Icc] at hc
  have hci : i.val + 1 ≤ place (f i) := by omega
  exact place_lower (hf i).1 (hf i).2.1 (hf i).2.2.1 (hf i).2.2.2.1
    (hf i).2.2.2.2 hci

private def weight (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private lemma weight_pos {p : ℕ} (hp : 2 ≤ p) : 0 < weight p := by
  unfold weight
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  exact div_pos (by linarith) (by linarith)

private lemma weight_ge_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ weight p := by
  unfold weight
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  exact (le_div_iff₀ (show (0 : ℚ) < (p : ℚ) - 1 by linarith)).mpr (by linarith : 1 * ((p:ℚ)-1) ≤ p)

private lemma weight_anti {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    weight q ≤ weight p := by
  unfold weight
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma weight_cube_upper (i : ℕ) (hi : 8 ≤ i) :
    weight (lower i)^3 ≤ (3*(i : ℚ) + 10) / (3*(i : ℚ) + 7) := by
  unfold lower weight
  rw [if_neg (by omega : ¬ i < 8)]
  push_cast
  let t : ℚ := 3 * (i : ℚ) + 10
  rw [show 3*(i : ℚ) + 7 = t - 3 by dsimp [t]; ring]
  change (t / (t - 1))^3 ≤ t / (t - 3)
  have ht : 10 ≤ t := by
    dsimp [t]
    have hiQ : (0 : ℚ) ≤ i := by positivity
    linarith
  rw [div_pow, div_le_div_iff₀ (pow_pos (by linarith) 3) (by linarith)]
  have he : t * (t - 1)^3 - t^3 * (t - 3) = t * (3*t - 1) := by ring
  have hpos : 0 ≤ t * (3*t - 1) := mul_nonneg (by linarith) (by linarith)
  linarith

private def leader : ℚ := (2450641375 : ℚ) / 1226244096

private lemma product_cube_upper (r : ℕ) (hr : 8 ≤ r) :
    (∏ i ∈ Finset.range r, weight (lower i))^3 ≤
      leader^3 * (3*(r : ℚ) + 7) / 31 := by
  induction r, hr using Nat.le_induction with
  | base =>
    norm_num [Finset.prod_range_succ, weight, lower, leader]
  | succ r hr ih =>
    rw [Finset.prod_range_succ, mul_pow]
    have hn : 0 ≤ (∏ i ∈ Finset.range r, weight (lower i))^3 :=
      pow_nonneg (Finset.prod_nonneg (fun i _ => (weight_pos (lower_ge i)).le)) _
    calc
      _ ≤ (leader^3 * (3*(r : ℚ) + 7) / 31) *
          ((3*(r : ℚ) + 10) / (3*(r : ℚ) + 7)) :=
        mul_le_mul ih (weight_cube_upper r hr) (pow_nonneg (weight_pos (lower_ge r)).le _) (by
          unfold leader; positivity)
      _ = _ := by
        push_cast
        field_simp
        <;> ring

private lemma product_bound {s : Finset ℕ} {R K : ℕ}
    (hR : 8 ≤ R)
    (hcert : 8 * (leader^3 * (3*(R : ℚ) + 7) / 31) < (K : ℚ)^3)
    (hs : ∀ p ∈ s, 5 ≤ p ∧ p % 2 = 1 ∧ p % 3 ≠ 0 ∧ p ≠ 11 ∧ p ≠ 31)
    (hsize : s.card ≤ R) :
    2 * (∏ p ∈ s, weight p) < K := by
  let f := s.orderEmbOfFin rfl
  have heq : (∏ p ∈ s, weight p) = ∏ j : Fin s.card, weight (f j) := by
    calc
      _ = ∏ p ∈ Finset.univ.map f.toEmbedding, weight p := by
        congr 1
        exact (Finset.map_orderEmbOfFin_univ s rfl).symm
      _ = _ := by rw [Finset.prod_map]; rfl
  have hle : (∏ p ∈ s, weight p) ≤ ∏ i ∈ Finset.range R, weight (lower i) := by
    rw [heq]
    calc
      _ ≤ ∏ j : Fin s.card, weight (lower j.val) :=
        prod_le_prod (fun j _ => (weight_pos ((by decide : 2 ≤ 5).trans
          (hs (f j) (Finset.orderEmbOfFin_mem _ _ _)).1)).le)
          (fun j _ => weight_anti (lower_ge j.val) (rank_lower hs j))
      _ = ∏ i ∈ Finset.range s.card, weight (lower i) := Fin.prod_univ_eq_prod_range (weight ∘ lower) s.card
      _ ≤ _ := prod_le_prod_of_subset_of_one_le (Finset.range_mono hsize)
        (fun i _ => (weight_pos (lower_ge i)).le) (fun i _ _ => weight_ge_one (lower_ge i))
  have hp : 0 ≤ ∏ i ∈ Finset.range R, weight (lower i) :=
    Finset.prod_nonneg fun i _ => (weight_pos (lower_ge i)).le
  have hc : (2 * (∏ i ∈ Finset.range R, weight (lower i)))^3 < (K : ℚ)^3 := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (product_cube_upper R hR) (by norm_num)).trans_lt
      hcert
  exact (mul_le_mul_of_nonneg_left hle (by norm_num)).trans_lt
    (lt_of_pow_lt_pow_left₀ 3 (by norm_num) hc)

end A076495StandaloneMersenne

namespace A076495StandaloneMersenne

private lemma decomposition {n : ℕ} (hn : n ≠ 0) (ho : Odd (sigma 1 n)) (h2 : 2 ∈ n.primeFactors) :
    ∃ s : ℕ, n = 2 ^ n.factorization 2 * s^2 ∧ Nat.Coprime 2 s := by
  let S := n.primeFactors.erase 2
  let s := ∏ p ∈ S, p ^ (n.factorization p / 2)
  have heq : s^2 = ∏ p ∈ S, p ^ n.factorization p := by
    dsimp [s]
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro p hp
    have hp' := Finset.mem_erase.mp hp
    rw [← pow_mul, Nat.div_two_mul_two_of_even (SigmaR2.factorizationEvenOfOddSigma ho p hp'.2 hp'.1)]
  have he : n = 2 ^ n.factorization 2 * s^2 := by
    rw [heq]
    calc
      n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Nat.prod_primeFactors_pow_factorization hn
      _ = _ := (Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2).symm
  refine ⟨s, he, ?_⟩
  have ha : 0 < 2 ^ n.factorization 2 := pow_pos (by decide : 0 < (2 : ℕ)) _
  have hord : n / 2 ^ n.factorization 2 = s^2 := by
    calc
      _ = (2 ^ n.factorization 2 * s^2) / 2 ^ n.factorization 2 :=
        congrArg (fun x => x / 2 ^ n.factorization 2) he
      _ = _ := by rw [Nat.mul_div_cancel_left _ ha]
  have hc := Nat.coprime_ordCompl Nat.prime_two hn
  rw [hord] at hc
  exact hc.coprime_dvd_right (dvd_pow_self _ (by decide))

private lemma abundancy_le_product {n : ℕ} (hn : n ≠ 0) :
    (sigma 1 n : ℚ) / n ≤ ∏ p ∈ n.primeFactors, weight p := by
  have heq :
      (sigma 1 n : ℚ) / n =
        ∏ p ∈ n.primeFactors, (sigma 1 (p ^ n.factorization p) : ℚ) / (p : ℚ)^n.factorization p := by
    rw [Finset.prod_div_distrib]
    have hprodS : sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p) := by
      rw [isMultiplicative_sigma.multiplicative_factorization _ hn, Finsupp.prod, Nat.support_factorization]
    have hprodSQ : (∏ p ∈ n.primeFactors, (sigma 1 (p ^ n.factorization p) : ℚ)) =
        (sigma 1 n : ℚ) := by exact_mod_cast hprodS.symm
    have hprodNQ : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = (n : ℚ) := by
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
    rw [hprodSQ, hprodNQ]
  rw [heq]
  refine Finset.prod_le_prod (fun p _ => by positivity) ?_
  intro p hp
  exact SigmaFive.Four.ratio_upper (Nat.prime_of_mem_primeFactors hp) _

private theorem support_of_quotient {n R K : ℕ}
    (hR : 8 ≤ R)
    (hcert : 8 * (leader^3 * (3*(R : ℚ) + 7) / 31) < (K : ℚ)^3) (he : Even n) (ho : Odd (sigma 1 n))
    (ha : 10 ∣ n.factorization 2 + 1) (h : sigma 1 n % n = 5) (hK : K ≤ sigma 1 n / n) :
    R + 2 ≤ n.primeFactors.card := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp at h
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, he.two_dvd, hn⟩
  obtain ⟨s, hns, hs⟩ := decomposition hn ho h2
  let k := sigma 1 n / n
  have hσ : sigma 1 n = k*n + 5 := by
    simpa [k, h, Nat.mul_comm] using (Nat.div_add_mod (sigma 1 n) n).symm
  have hkData := quotient_and_prime_exclusions ha hs (by simpa only [← hns] using hσ)
  have hpS (p : ℕ) (hp : p ∈ n.primeFactors.erase 2) : p ∣ s := by
    have hp' := Finset.mem_erase.mp hp
    have hpP := Nat.prime_of_mem_primeFactors hp'.2
    have hpn := Nat.dvd_of_mem_primeFactors hp'.2
    rw [hns] at hpn
    rcases hpP.dvd_mul.mp hpn with hd | hd
    · have hpp := hpP.dvd_of_dvd_pow hd
      exact False.elim ((Nat.dvd_prime Nat.prime_two).mp hpp |>.elim hpP.ne_one hp'.1)
    · exact hpP.dvd_of_dvd_pow hd
  have hsData (p : ℕ) (hp : p ∈ n.primeFactors.erase 2) :
      5 ≤ p ∧ p % 2 = 1 ∧ p % 3 ≠ 0 ∧ p ≠ 11 ∧ p ≠ 31 := by
    have hp' := Finset.mem_erase.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hp'.2
    have hdiv := hpS p hp
    have hne3 : p ≠ 3 := by rintro rfl; exact hkData.2.1 hdiv
    have hodd := Nat.odd_iff.mp (hpp.odd_of_ne_two hp'.1)
    have h3 : p % 3 ≠ 0 := by
      intro hd
      exact ((Nat.dvd_prime hpp).mp (Nat.dvd_of_mod_eq_zero hd)).elim
        (by decide) (fun h => hne3 h.symm)
    exact ⟨by have := hpp.two_le; omega, hodd, h3,
      by rintro rfl; exact hkData.2.2.1 hdiv,
      by rintro rfl; exact hkData.2.2.2 hdiv⟩
  by_contra! hsmall
  have hsmall' : (n.primeFactors.erase 2).card ≤ R := by
    rw [Finset.card_erase_of_mem h2]
    omega
  have hprod := product_bound hR hcert hsData hsmall'
  have hab := abundancy_le_product hn
  rw [← Finset.mul_prod_erase n.primeFactors weight h2, show weight 2 = 2 by norm_num [weight]] at hab
  have hkQ : (K : ℚ) ≤ k := by exact_mod_cast hK
  have hnQ : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlower : (k : ℚ) ≤ (sigma 1 n : ℚ) / n := by
    apply (le_div_iff₀ hnQ).2
    rw [hσ]
    push_cast
    linarith
  exact (not_lt_of_ge (hkQ.trans (hlower.trans hab))) hprod


private theorem quotient_base {n : ℕ} (he : Even n) (ho : Odd (sigma 1 n))
    (ha : 10 ∣ n.factorization 2 + 1) (h : sigma 1 n % n = 5) :
    23 ≤ sigma 1 n / n := by
  have hn : n ≠ 0 := by rintro rfl; simp at h
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, he.two_dvd, hn⟩
  obtain ⟨s, hns, hs⟩ := decomposition hn ho h2
  have hσ : sigma 1 n = (sigma 1 n / n)*n + 5 := by
    simpa [h, Nat.mul_comm] using (Nat.div_add_mod (sigma 1 n) n).symm
  exact (quotient_and_prime_exclusions ha hs (by simpa only [← hns] using hσ)).1

private theorem quotient_185 {n : ℕ} (he : Even n) (ho : Odd (sigma 1 n))
    (ha : 20 ∣ n.factorization 2 + 1) (hno5 : ¬ 5 ∣ n) (h : sigma 1 n % n = 5) :
    185 ≤ sigma 1 n / n := by
  let k := sigma 1 n / n
  have hn : n ≠ 0 := by rintro rfl; simp at h
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, he.two_dvd, hn⟩
  obtain ⟨s, hns, hs⟩ := decomposition hn ho h2
  have hσ : sigma 1 n = k*n + 5 := by
    simpa [k, h, Nat.mul_comm] using (Nat.div_add_mod (sigma 1 n) n).symm
  have hσ' : sigma 1 (2 ^ n.factorization 2 * s^2) = k * (2 ^ n.factorization 2 * s^2) + 5 := by
    simpa only [← hns] using hσ
  have h10 : 10 ∣ n.factorization 2 + 1 := (by decide : 10 ∣ 20).trans ha
  have h3 := residue (d := 3) (by decide) h10 hs hσ'
  have h11 := residue (d := 11) (by decide) h10 hs hσ'
  have h31 := residue (d := 31) (by decide) h10 hs hσ'
  have h41 := residue (d := 41) (by decide) ha hs hσ'
  have h5 := residue (d := 5) (by decide) ha hs hσ'
  letI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hs5 : (s : ZMod 5) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff s 5).mp hz
    apply hno5
    rw [hns]
    exact dvd_mul_of_dvd_right (dvd_pow hd (by decide : (2 : ℕ) ≠ 0)) _
  rw [show (10 : ZMod 5) = 0 by decide, add_zero] at h5
  have h5k : 5 ∣ k := (ZMod.natCast_eq_zero_iff k 5).mp
    ((mul_eq_zero.mp h5).resolve_right (pow_ne_zero _ hs5))
  have chk3 : ∀ x y : ZMod 3, x * y^2 + 10 = 0 → x.val = 2 := by decide
  have hk3 := chk3 _ _ h3
  rw [ZMod.val_natCast] at hk3
  change 185 ≤ k
  by_contra! hsmall
  clear_value k
  have hcases : k = 5 ∨ k = 20 ∨ k = 35 ∨ k = 50 ∨ k = 65 ∨ k = 80 ∨
      k = 95 ∨ k = 110 ∨ k = 125 ∨ k = 140 ∨ k = 155 ∨ k = 170 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide : ∀ s : ZMod 31, 5 * s^2 + 10 ≠ 0) _ h31
  · exact (by decide : ∀ s : ZMod 31, 20 * s^2 + 10 ≠ 0) _ h31
  · exact (by decide : ∀ s : ZMod 11, 35 * s^2 + 10 ≠ 0) _ h11
  · exact (by decide : ∀ s : ZMod 11, 50 * s^2 + 10 ≠ 0) _ h11
  · exact (by decide : ∀ s : ZMod 11, 65 * s^2 + 10 ≠ 0) _ h11
  · exact (by decide : ∀ s : ZMod 31, 80 * s^2 + 10 ≠ 0) _ h31
  · exact (by decide : ∀ s : ZMod 11, 95 * s^2 + 10 ≠ 0) _ h11
  · exact (by decide : ∀ s : ZMod 11, 110 * s^2 + 10 ≠ 0) _ h11
  · exact (by decide : ∀ s : ZMod 31, 125 * s^2 + 10 ≠ 0) _ h31
  · exact (by decide : ∀ s : ZMod 11, 140 * s^2 + 10 ≠ 0) _ h11
  · exact (by decide : ∀ s : ZMod 31, 155 * s^2 + 10 ≠ 0) _ h31
  · exact (by decide : ∀ s : ZMod 41, 170 * s^2 + 10 ≠ 0) _ h41

theorem base_bounds {n : ℕ} (he : Even n) (ho : Odd (sigma 1 n))
    (ha : 10 ∣ n.factorization 2 + 1) (h : sigma 1 n % n = 5) :
    1968 ≤ n.primeFactors.card ∧ 23 ≤ sigma 1 n / n := by
  have hk := quotient_base he ho ha h
  exact ⟨support_of_quotient (R := 1966) (by decide) (by norm_num [leader]) he ho ha h hk, hk⟩

theorem stronger_bounds {n : ℕ} (he : Even n) (ho : Odd (sigma 1 n))
    (ha : 20 ∣ n.factorization 2 + 1) (hn5 : ¬ 5 ∣ n) (h : sigma 1 n % n = 5) :
    1000000 ≤ n.primeFactors.card ∧ 185 ≤ sigma 1 n / n := by
  have hk := quotient_185 he ho ha hn5 h
  have h10 : 10 ∣ n.factorization 2 + 1 := (by decide : 10 ∣ 20).trans ha
  exact ⟨support_of_quotient (R := 999998) (by decide) (by norm_num [leader]) he ho h10 h hk, hk⟩

end A076495StandaloneMersenne

namespace OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3

/-- The remaining square-type case: the exponent of two is even. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 3 ≤ n.primeFactors.card → Odd (sigma 1 n) → 4 ∣ n →
    (∀ p ∈ n.primeFactors, p ^ n.factorization p ∣
      sigma 1 (n / p ^ n.factorization p) + 5 * (p - 1)) →
    Odd (n.primeFactors.filter (fun q => q % 4 = 1 ∧ n.factorization q % 4 = 2)).card → Even (n.factorization 2) → sigma 1 n % n ≠ 5

/-- The remaining odd valuations outside the valuation-nine progression. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → 3 ≤ n.primeFactors.card → Odd (sigma 1 n) → 4 ∣ n →
    (∀ p ∈ n.primeFactors, p ^ n.factorization p ∣
      sigma 1 (n / p ^ n.factorization p) + 5 * (p - 1)) →
    Odd (n.primeFactors.filter (fun q => q % 4 = 1 ∧ n.factorization q % 4 = 2)).card →
    Odd (n.factorization 2) → ¬ 10 ∣ n.factorization 2 + 1 → sigma 1 n % n ≠ 5

/-- In the valuation-nine class, only large prime support and a large quotient remain. -/
def H3 : Prop :=
  ∀ n : ℕ, Even n → Odd (sigma 1 n) → 4 ∣ n →
    10 ∣ n.factorization 2 + 1 → 1968 ≤ n.primeFactors.card → 23 ≤ sigma 1 n / n →
    (∀ p ∈ n.primeFactors, p ^ n.factorization p ∣
      sigma 1 (n / p ^ n.factorization p) + 5 * (p - 1)) →
    Odd (n.primeFactors.filter (fun q => q % 4 = 1 ∧ n.factorization q % 4 = 2)).card →
    ¬ (20 ∣ n.factorization 2 + 1 ∧ ¬ 5 ∣ n) → sigma 1 n % n ≠ 5

def H4 : Prop :=
  ∀ n : ℕ, Even n → Odd (sigma 1 n) → 4 ∣ n →
    20 ∣ n.factorization 2 + 1 → ¬ 5 ∣ n →
    1000000 ≤ n.primeFactors.card → 185 ≤ sigma 1 n / n →
    (∀ p ∈ n.primeFactors, p ^ n.factorization p ∣
      sigma 1 (n / p ^ n.factorization p) + 5 * (p - 1)) →
    Odd (n.primeFactors.filter (fun q => q % 4 = 1 ∧ n.factorization q % 4 = 2)).card →
    sigma 1 n % n ≠ 5


theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA76495_conjecture_R2_H4_R1.H2 := by
  intro h1 h2 h3 h4 n he hc ho hn4 _ h
  have hs (p : ℕ) (hp : p ∈ n.primeFactors) :=
    A076495StandalonePrimePower.full_prime_power_congruence (Nat.prime_of_mem_primeFactors hp) h
  have hp := A076495StandalonePrimePower.odd_special_prime_count hn4 ho h
  rcases Nat.even_or_odd (n.factorization 2) with hn | hn
  · exact h1 n he hc ho hn4 hs hp hn h
  · by_cases hv : 10 ∣ n.factorization 2 + 1
    · by_cases hv' : 20 ∣ n.factorization 2 + 1 ∧ ¬ 5 ∣ n
      · obtain ⟨hr, hk⟩ := A076495StandaloneMersenne.stronger_bounds he ho hv'.1 hv'.2 h
        exact h4 n he ho hn4 hv'.1 hv'.2 hr hk hs hp h
      · obtain ⟨hr, hk⟩ := A076495StandaloneMersenne.base_bounds he ho hv h
        exact h3 n he ho hn4 hv hr hk hs hp hv' h
    · exact h2 n he hc ho hn4 hs hp hn hv h

end OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3
