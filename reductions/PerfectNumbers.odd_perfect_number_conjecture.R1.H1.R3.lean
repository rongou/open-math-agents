import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum

/-! A finite cyclotomic factor-chain reduction of the least-prime-three branch.
The nineteen source primes only bound the location of a necessary exponent
witness. The input, its support, exponents and cofactor are unbounded.
The Euler parity argument adapts the project's merged Euler-structure step
PerfectNumbers.odd_perfect_number_conjecture.R1.H1.R1.H2.R1.H2.R1.H1.
The cofactor cancellation builds on the sibling R1.H1.R2 by @Alewawa.
Credit: @poprip. -/
namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R3
open ArithmeticFunction Finset

private theorem euler_data {n : ℕ} (hperf : n.Perfect) (hodd : Odd n) :
    ∃ q ∈ n.primeFactors, q % 4 = 1 ∧ Odd (n.factorization q) ∧
      ∀ p ∈ n.primeFactors, p ≠ q → Even (n.factorization p) := by
  let S (p a : ℕ) : ℕ := ∑ i ∈ range (a + 1), p ^ i

  have S_succ (p a : ℕ) : S p (a + 1) = p * S p a + 1 := by
    unfold S
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp [pow_succ']

  have S_mod4_one (p a : ℕ) (hp : p % 4 = 1) : S p a % 4 = (a + 1) % 4 := by
    induction a with
    | zero => simp [S]
    | succ a ih =>
      rw [S_succ]
      have h1 : (p * S p a) % 4 = S p a % 4 := by
        rw [Nat.mul_mod, hp]
        simp
      omega

  have S_mod4_three (p a : ℕ) (hp : p % 4 = 3) :
      S p a % 4 = if a % 2 = 0 then 1 else 0 := by
    induction a with
    | zero => simp [S]
    | succ a ih =>
      rw [S_succ]
      have h1 : (p * S p a) % 4 = (3 * (S p a % 4)) % 4 := by
        rw [Nat.mul_mod, hp]
      split_ifs at ih ⊢ <;> omega

  have S_parity (p a : ℕ) (hp : p % 2 = 1) : S p a % 2 = (a + 1) % 2 := by
    rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h | h
    · have := S_mod4_one p a h
      omega
    · have := S_mod4_three p a h
      split_ifs at this <;> omega

  have sigma_eq_prod {n : ℕ} (hn : n ≠ 0) :
      ∑ d ∈ n.divisors, d = ∏ q ∈ n.primeFactors, S q (n.factorization q) := by
    rw [← sigma_one_apply,
      ArithmeticFunction.IsMultiplicative.multiplicative_factorization _ isMultiplicative_sigma hn,
      Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hq)]

  have prod_mod2 (s : Finset ℕ) (f : ℕ → ℕ) (h : ∀ x ∈ s, f x % 2 = 1) :
      (∏ x ∈ s, f x) % 2 = 1 :=
    Finset.prod_induction f (fun m => m % 2 = 1)
      (fun a b ha hb => by rw [Nat.mul_mod, ha, hb]) rfl h
  have hn2 : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hn0 : n ≠ 0 := by omega
  have hpos : 0 < n := by omega
  have hsig : ∑ d ∈ n.divisors, d = 2 * n := by
    have h1 : ∑ d ∈ n.properDivisors, d = n := hperf.1
    have h2 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    omega
  have hprod := sigma_eq_prod hn0
  rw [hsig] at hprod
  have hodd_q : ∀ q ∈ n.primeFactors, q % 2 = 1 := by
    intro q hq
    exact Nat.odd_iff.mp (Odd.of_dvd_nat hodd (Nat.dvd_of_mem_primeFactors hq))
  have hex : ∃ p ∈ n.primeFactors, n.factorization p % 2 = 1 := by
    by_contra hne
    push Not at hne
    have hpm : (∏ q ∈ n.primeFactors, S q (n.factorization q)) % 2 = 1 :=
      prod_mod2 _ _ (fun q hq => by
        rw [S_parity _ _ (hodd_q q hq)]
        have := hne q hq
        omega)
    rw [← hprod] at hpm
    omega
  obtain ⟨p, hpF, hpe⟩ := hex
  have hsplit := Finset.mul_prod_erase n.primeFactors (fun q => S q (n.factorization q)) hpF
  rw [← hprod] at hsplit
  have hSp2 : S p (n.factorization p) % 2 = 0 := by
    rw [S_parity _ _ (hodd_q p hpF)]
    omega
  have hothers : ∀ q ∈ n.primeFactors.erase p, n.factorization q % 2 = 0 := by
    intro q hq
    by_contra hc
    have hqF := Finset.mem_of_mem_erase hq
    have hSq : S q (n.factorization q) % 2 = 0 := by
      rw [S_parity _ _ (hodd_q q hqF)]
      omega
    obtain ⟨c, hc'⟩ : S q (n.factorization q) ∣
        ∏ x ∈ n.primeFactors.erase p, S x (n.factorization x) :=
      Finset.dvd_prod_of_mem (fun x => S x (n.factorization x)) hq
    obtain ⟨a, ha⟩ : 2 ∣ S p (n.factorization p) := Nat.dvd_of_mod_eq_zero hSp2
    obtain ⟨b, hb⟩ : 2 ∣ S q (n.factorization q) := Nat.dvd_of_mod_eq_zero hSq
    rw [hc', ha, hb] at hsplit
    have : 2 * n = 4 * (a * b * c) := by rw [← hsplit]; ring
    omega
  have hSp4 : S p (n.factorization p) % 4 = 2 := by
    rcases (show S p (n.factorization p) % 4 = 0 ∨ S p (n.factorization p) % 4 = 2 by omega)
      with h0 | h2
    · exfalso
      obtain ⟨a, ha⟩ : 4 ∣ S p (n.factorization p) := Nat.dvd_of_mod_eq_zero h0
      rw [ha] at hsplit
      have : 2 * n = 4 * (a * ∏ x ∈ n.primeFactors.erase p, S x (n.factorization x)) := by
        rw [← hsplit]; ring
      omega
    · exact h2
  have hp4 : p % 4 = 1 := by
    have hpo := hodd_q p hpF
    rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h1 | h3
    · exact h1
    · exfalso
      have := S_mod4_three p (n.factorization p) h3
      rw [if_neg (by omega)] at this
      omega
  refine ⟨p, hpF, hp4, Nat.odd_iff.mpr hpe, ?_⟩
  intro q hq hqp
  exact Nat.even_iff.mpr (hothers q (Finset.mem_erase.mpr ⟨hqp,hq⟩))

private theorem component_budget {n q : ℕ} (hn : n.Perfect)
    (S : Finset ℕ) (hS : S ⊆ n.primeFactors)
    (hregular : ∀ p ∈ S, p ≠ q → 2 ≤ n.factorization p) :
    (∏ p ∈ S, (if p = q then ((p : ℚ) + 1) / p else ((p : ℚ)^2 + p + 1) / (p : ℚ)^2)) ≤ 2 := by
  let sigma (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

  let abundancy (n : ℕ) : ℚ := (sigma n : ℚ) / n

  let lowerComponent (p q : ℕ) : ℚ :=
    if p = q then ((p : ℚ) + 1) / (p : ℚ)
    else ((p : ℚ) ^ 2 + (p : ℚ) + 1) / (p : ℚ) ^ 2

  have sigma_eq_two_mul {n : ℕ} (h : n.Perfect) : sigma n = 2 * n := by
    dsimp only [sigma]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul h.2).mp h

  have abundancy_eq_two {n : ℕ} (h : n.Perfect) : abundancy n = 2 := by
    dsimp only [abundancy]
    rw [sigma_eq_two_mul h]
    push_cast
    field_simp [Nat.ne_of_gt h.2]

  have self_le_sigma {n : ℕ} (hn : 0 < n) : n ≤ sigma n := by
    dsimp only [sigma]
    exact Finset.single_le_sum (fun i hi ↦ Nat.zero_le i)
      (Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩)

  have one_le_abundancy {n : ℕ} (hn : 0 < n) : 1 ≤ abundancy n := by
    dsimp only [abundancy]
    rw [le_div_iff₀]
    · simpa using (show (n : ℚ) ≤ sigma n by exact_mod_cast self_le_sigma hn)
    · exact_mod_cast hn

  have abundancy_primePow_surface {p e : ℕ} (hp : p.Prime) :
      abundancy (p ^ e) =
        (p : ℚ) / ((p : ℚ) - 1) - 1 / (((p : ℚ) - 1) * (p : ℚ) ^ e) := by
    dsimp only [abundancy, sigma]
    rw [Nat.sum_divisors_prime_pow hp]
    push_cast
    rw [geom_sum_eq]
    · have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hp1 : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
      field_simp [hp0, hp1]
      ring
    · exact_mod_cast hp.ne_one

  have abundancy_primePow_mono {p lower upper : ℕ} (hp : p.Prime)
      (hlu : lower ≤ upper) :
      abundancy (p ^ lower) ≤ abundancy (p ^ upper) := by
    rw [abundancy_primePow_surface hp, abundancy_primePow_surface hp]
    have hpq : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.one_lt.le
    have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by
      have : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
      linarith
    have hp0 : (0 : ℚ) < (p : ℚ) := lt_of_lt_of_le zero_lt_one hpq
    have hpow : (p : ℚ) ^ lower ≤ (p : ℚ) ^ upper :=
      pow_le_pow_right₀ hpq hlu
    have hdenom : ((p : ℚ) - 1) * (p : ℚ) ^ lower ≤
        ((p : ℚ) - 1) * (p : ℚ) ^ upper :=
      mul_le_mul_of_nonneg_left hpow hp1.le
    have hinv := one_div_le_one_div_of_le (mul_pos hp1 (pow_pos hp0 lower)) hdenom
    linarith

  have sigma_mul_of_coprime {a b : ℕ} (h : a.Coprime b) :
      sigma (a * b) = sigma a * sigma b := by
    simpa [sigma] using h.sum_divisors_mul

  have abundancy_mul_of_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
      (hcop : a.Coprime b) :
      abundancy (a * b) = abundancy a * abundancy b := by
    dsimp only [abundancy]
    rw [sigma_mul_of_coprime hcop]
    push_cast
    field_simp

  have abundancy_factorization {n : ℕ} (hn : n ≠ 0) :
      abundancy n = n.factorization.prod fun p e ↦ abundancy (p ^ e) := by
    apply Nat.multiplicative_factorization abundancy _ _ hn
    · intro a b hab
      rcases eq_or_ne a 0 with rfl | ha
      · have hb : b = 1 := (Nat.coprime_zero_left b).mp hab
        simp [hb, abundancy, sigma]
      rcases eq_or_ne b 0 with rfl | hb
      · have ha1 : a = 1 := (Nat.coprime_zero_right a).mp hab
        simp [ha1, abundancy, sigma]
      exact abundancy_mul_of_coprime (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) hab
    · norm_num [abundancy, sigma]

  have abundancy_primeFactors_product {n : ℕ} (hn : n ≠ 0) :
      abundancy n = ∏ p ∈ n.primeFactors, abundancy (p ^ n.factorization p) := by
    simpa [Finsupp.prod] using abundancy_factorization hn

  have abundancy_prime {p : ℕ} (hp : p.Prime) :
      abundancy p = ((p : ℚ) + 1) / (p : ℚ) := by
    have hs : sigma p = p + 1 := by
      simp [sigma, hp.divisors, Finset.sum_pair hp.ne_one.symm, add_comm]
    simp only [abundancy, hs, Nat.cast_add, Nat.cast_one]

  have abundancy_prime_sq {p : ℕ} (hp : p.Prime) :
      abundancy (p ^ 2) = ((p : ℚ) ^ 2 + (p : ℚ) + 1) / (p : ℚ) ^ 2 := by
    dsimp only [abundancy, sigma]
    rw [Nat.sum_divisors_prime_pow hp]
    norm_num [Finset.sum_range_succ]
    ring

  have lowerComponent_nonneg (p q : ℕ) : 0 ≤ lowerComponent p q := by
    unfold lowerComponent
    split_ifs <;> positivity

  have lowerComponent_le_component {n p q : ℕ} (hp : p ∈ n.primeFactors)
      (hregular : p ≠ q → 2 ≤ n.factorization p) :
      lowerComponent p q ≤ abundancy (p ^ n.factorization p) := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpos : 0 < n.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hprime (Nat.mem_primeFactors.mp hp).2.2
        (Nat.dvd_of_mem_primeFactors hp)
    unfold lowerComponent
    split_ifs with heq
    · rw [← abundancy_prime hprime]
      simpa using abundancy_primePow_mono hprime (show 1 ≤ n.factorization p by omega)
    · rw [← abundancy_prime_sq hprime]
      exact abundancy_primePow_mono hprime (hregular heq)
  calc
    (∏ p ∈ S, lowerComponent p q) ≤
        ∏ p ∈ S, abundancy (p ^ n.factorization p) := by
      exact Finset.prod_le_prod (fun p _ => lowerComponent_nonneg p q)
        (fun p hp => lowerComponent_le_component (hS hp) (hregular p hp))
    _ ≤ ∏ p ∈ n.primeFactors, abundancy (p ^ n.factorization p) := by
      apply Finset.prod_le_prod_of_subset_of_one_le hS
      · intro p hp
        exact (zero_le_one : (0 : ℚ) ≤ 1).trans
          (one_le_abundancy (pow_pos (Nat.prime_of_mem_primeFactors (hS hp)).pos _))
      · intro p hp _
        exact one_le_abundancy (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
    _ = 2 := by rw [← abundancy_primeFactors_product hn.2.ne', abundancy_eq_two hn]

private theorem support_edges {n q : ℕ} (hn : n.Perfect) (hq : q ∈ n.primeFactors)
    (he : Odd (n.factorization q)) :
    (∀ r, r.Prime → Odd r → r ∣ q+1 → r ∈ n.primeFactors) ∧
    (∀ p ∈ n.primeFactors, 3 ∣ n.factorization p + 1 → ∀ r,
      r.Prime → r ∣ p^2+p+1 → r ∈ n.primeFactors) := by
  let sigma (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d
  have sigma_one : sigma 1 = 1 := by decide
  have sigma_eq_two_mul {n : ℕ} (hn : n.Perfect) : sigma n = 2 * n :=
    (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn
  have sigma_mul {a b : ℕ} (hab : a.Coprime b) :
      sigma (a * b) = sigma a * sigma b := by
    simpa [sigma] using hab.sum_divisors_mul
  have self_le_sigma {n : ℕ} (hn : 0 < n) : n ≤ sigma n := by
    exact Finset.single_le_sum (f := fun d : ℕ ↦ d) (fun d _ ↦ Nat.zero_le d)
      (Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩)

  have sigma_primeFactors_product {n : ℕ} (hn : n ≠ 0) :
      sigma n = ∏ p ∈ n.primeFactors, sigma (p ^ n.factorization p) := by
    simpa [Finsupp.prod] using
      (Nat.multiplicative_factorization sigma
        (fun _ _ hc ↦ sigma_mul hc) sigma_one hn)
  have prime_mem_of_sigma_dvd {n p r : ℕ} (hn : n.Perfect)
      (hp : p ∈ n.primeFactors) (hr : r.Prime) (hr2 : r ≠ 2)
      (hedge : r ∣ sigma (p ^ n.factorization p)) : r ∈ n.primeFactors := by
    have hd : sigma (p ^ n.factorization p) ∣ sigma n := by
      rw [sigma_primeFactors_product hn.2.ne']
      exact Finset.dvd_prod_of_mem _ hp
    have hrn : r ∣ n := by
      have htwo : r ∣ 2 * n := by simpa [sigma_eq_two_mul hn] using hedge.trans hd
      rcases hr.dvd_mul.mp htwo with hrTwo | hrN
      · have heq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp hrTwo
        exact (hr2 heq).elim
      · exact hrN
    exact Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩

  have special_successor {n q r : ℕ} (hn : n.Perfect)
      (hq : q ∈ n.primeFactors) (he : Odd (n.factorization q))
      (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ∣ q + 1) : r ∈ n.primeFactors := by
    apply prime_mem_of_sigma_dvd hn hq hr hr2
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have hqcast : (q : ZMod r) = -1 := by
      have hz : ((q + 1 : ℕ) : ZMod r) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hrq
      push_cast at hz
      linear_combination hz
    dsimp only [sigma]
    rw [Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hq)]
    push_cast
    rw [hqcast, neg_one_geom_sum, if_pos he.add_one]
  let phi3 (p : ℕ) := p^2+p+1
  have phi3_dvd_geom_sum (p k : ℕ) :
      phi3 p ∣ ∑ i ∈ Finset.range (3 * k), p ^ i := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Nat.mul_succ, Finset.sum_range_add]
        apply dvd_add ih
        simp only [pow_add]
        rw [← Finset.mul_sum]
        apply dvd_mul_of_dvd_right
        have hsum : (∑ i ∈ Finset.range 3, p ^ i) = phi3 p := by
          norm_num [Finset.sum_range_succ, phi3]
          ring
        rw [hsum]

  have phi3_dvd_sigma_primePow {p a : ℕ} (hp : p.Prime) (ha : 3 ∣ a + 1) :
      phi3 p ∣ sigma (p ^ a) := by
    obtain ⟨k, hk⟩ := ha
    dsimp only [sigma]
    rw [Nat.sum_divisors_prime_pow hp, hk]
    exact phi3_dvd_geom_sum p k
  constructor
  · intro r hr ho hdiv
    exact special_successor hn hq he hr (fun h => by subst r; exact (by decide : ¬ Odd 2) ho) hdiv
  · intro p hp hlevel r hr hd
    have ho : Odd (p^2+p+1) := by
      have hh : Even (p^2+p) := by
        convert Nat.even_mul_succ_self p using 1 <;> ring
      exact hh.add_one
    have hor := Odd.of_dvd_nat ho hd
    exact prime_mem_of_sigma_dvd hn hp hr (fun h => by subst r; exact (by decide : ¬ Odd 2) hor)
      (hd.trans (phi3_dvd_sigma_primePow (Nat.prime_of_mem_primeFactors hp) hlevel))

private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_31 : Nat.Prime 31 := by norm_num
private theorem prime_43 : Nat.Prime 43 := by norm_num
private theorem prime_61 : Nat.Prime 61 := by norm_num
private theorem prime_79 : Nat.Prime 79 := by norm_num
private theorem prime_97 : Nat.Prime 97 := by norm_num
private theorem prime_127 : Nat.Prime 127 := by norm_num
private theorem prime_181 : Nat.Prime 181 := by norm_num
private theorem prime_313 : Nat.Prime 313 := by norm_num
private theorem prime_331 : Nat.Prime 331 := by norm_num
private theorem prime_3169 : Nat.Prime 3169 := by norm_num
private theorem prime_5419 : Nat.Prime 5419 := by norm_num
private theorem prime_1674289 : Nat.Prime 1674289 := by norm_num
private theorem prime_3348577 : Nat.Prime 3348577 := by norm_num
private theorem prime_934415109937 : Nat.Prime 934415109937 := by
  apply lucas_primality 934415109937 (15 : ZMod 934415109937)
  · reduce_mod_char
  · intro r hr hd
    have hf : 934415109937 - 1 = 2 ^ 4 * 3 ^ 2 * 7 ^ 1 * 11 ^ 1 * 43 ^ 1 * 151 ^ 1 * 12979 ^ 1 := by norm_num
    rw [hf] at hd
    simp only [hr.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd
    · have heq : r = 2 := Nat.prime_eq_prime_of_dvd_pow hr (by norm_num) hd
      subst r
      reduce_mod_char
      decide
    · have heq : r = 3 := Nat.prime_eq_prime_of_dvd_pow hr (by norm_num) hd
      subst r
      reduce_mod_char
      decide
    · have heq : r = 7 := Nat.prime_eq_prime_of_dvd_pow hr (by norm_num) hd
      subst r
      reduce_mod_char
      decide
    · have heq : r = 11 := Nat.prime_eq_prime_of_dvd_pow hr (by norm_num) hd
      subst r
      reduce_mod_char
      decide
    · have heq : r = 43 := Nat.prime_eq_prime_of_dvd_pow hr (by norm_num) hd
      subst r
      reduce_mod_char
      decide
    · have heq : r = 151 := Nat.prime_eq_prime_of_dvd_pow hr (by norm_num) hd
      subst r
      reduce_mod_char
      decide
    · have heq : r = 12979 := Nat.prime_eq_prime_of_dvd_pow hr (by norm_num) hd
      subst r
      reduce_mod_char
      decide
private theorem prime_3737657091169 : Nat.Prime 3737657091169 := by
  apply lucas_primality 3737657091169 (37 : ZMod 3737657091169)
  · reduce_mod_char
  · intro r hr hd
    have hf : 3737657091169 - 1 = 2 ^ 5 * 3 ^ 2 * 7 ^ 1 * 11 ^ 1 * 13 ^ 1 * 19 ^ 1 * 151 ^ 1 * 4519 ^ 1 := by norm_num
    rw [hf] at hd
    simp only [hr.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd | hd
    · have heq : r = 2 := Nat.prime_eq_prime_of_dvd_pow hr (by norm_num) hd
      subst r
      reduce_mod_char
      decide
    · have heq : r = 3 := Nat.prime_eq_prime_of_dvd_pow hr (by norm_num) hd
      subst r
      reduce_mod_char
      decide
    · have heq : r = 7 := Nat.prime_eq_prime_of_dvd_pow hr (by norm_num) hd
      subst r
      reduce_mod_char
      decide
    · have heq : r = 11 := Nat.prime_eq_prime_of_dvd_pow hr (by norm_num) hd
      subst r
      reduce_mod_char
      decide
    · have heq : r = 13 := Nat.prime_eq_prime_of_dvd_pow hr (by norm_num) hd
      subst r
      reduce_mod_char
      decide
    · have heq : r = 19 := Nat.prime_eq_prime_of_dvd_pow hr (by norm_num) hd
      subst r
      reduce_mod_char
      decide
    · have heq : r = 151 := Nat.prime_eq_prime_of_dvd_pow hr (by norm_num) hd
      subst r
      reduce_mod_char
      decide
    · have heq : r = 4519 := Nat.prime_eq_prime_of_dvd_pow hr (by norm_num) hd
      subst r
      reduce_mod_char
      decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
private theorem named_switch {n : ℕ} (hn : n.Perfect) (hodd : Odd n) (h3 : 3 ∣ n) :
    ∃ p ∈ ({3, 5, 7, 13, 19, 31, 61, 79, 97, 127, 181, 313, 331, 3169, 5419, 1674289, 3348577, 934415109937, 3737657091169} : Finset ℕ), p ∈ n.primeFactors ∧
      Even (n.factorization p) ∧ ¬ 3 ∣ n.factorization p + 1 := by
  classical
  obtain ⟨q,hq,hq4,heq,heven⟩ := euler_data hn hodd
  let P (p : ℕ) := p ∈ n.primeFactors
  let finiteSourcePrimes : Finset ℕ := {3, 5, 7, 13, 19, 31, 61, 79, 97, 127, 181, 313, 331, 3169, 5419, 1674289, 3348577, 934415109937, 3737657091169}
  let lowerComponent (p q : ℕ) : ℚ := (if p = q then ((p : ℚ) + 1) / p else ((p : ℚ)^2 + p + 1) / (p : ℚ)^2)
  by_contra hnone
  obtain ⟨hplus, hedges⟩ := support_edges hn hq heq
  have hphi : ∀ p, p ∈ finiteSourcePrimes → p.Prime → P p → p ≠ q → ∀ r,
      r.Prime → r ∣ p^2+p+1 → P r := by
    intro p hnamed _ hp hpq
    apply hedges p hp
    by_contra h
    exact hnone ⟨p,hnamed,hp,heven p hp hpq,h⟩
  have hbudget (S : Finset ℕ) (hs : ∀ p ∈ S, P p) :
      (∏ p ∈ S, lowerComponent p q) ≤ 2 := by
    apply component_budget hn S (fun p hp => hs p hp)
    intro p hpm hpq
    have hp := hs p hpm
    have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
      hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    have hpar := Nat.even_iff.mp (heven p hp hpq)
    omega
  have h3 : P 3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3,hn.2.ne'⟩
  change P q at hq
  by_cases hq13 : q = 13
  · subst q
    have hp7 : P 7 := hplus 7 prime_7 (by decide) (by norm_num)
    have hp19 : P 19 := hphi 7 (by norm_num [finiteSourcePrimes]) prime_7 hp7 (by norm_num) 19 prime_19 (by norm_num)
    have hp127 : P 127 := hphi 19 (by norm_num [finiteSourcePrimes]) prime_19 hp19 (by norm_num) 127 prime_127 (by norm_num)
    have hp5419 : P 5419 := hphi 127 (by norm_num [finiteSourcePrimes]) prime_127 hp127 (by norm_num) 5419 prime_5419 (by norm_num)
    have hp31 : P 31 := hphi 5419 (by norm_num [finiteSourcePrimes]) prime_5419 hp5419 (by norm_num) 31 prime_31 (by norm_num)
    have hp313 : P 313 := hphi 5419 (by norm_num [finiteSourcePrimes]) prime_5419 hp5419 (by norm_num) 313 prime_313 (by norm_num)
    have hp181 : P 181 := hphi 313 (by norm_num [finiteSourcePrimes]) prime_313 hp313 (by norm_num) 181 prime_181 (by norm_num)
    have hS : ∀ p ∈ ({3, 13, 7, 19, 127, 5419, 31, 313, 181} : Finset ℕ), P p := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hb := hbudget ({3, 13, 7, 19, 127, 5419, 31, 313, 181} : Finset ℕ) hS
    norm_num [lowerComponent] at hb
  have hne13 : 13 ≠ q := Ne.symm hq13
  by_cases hq61 : q = 61
  · subst q
    have hp13 : P 13 := hphi 3 (by norm_num [finiteSourcePrimes]) prime_3 h3 (by norm_num) 13 prime_13 (by norm_num)
    have hp31 : P 31 := hplus 31 prime_31 (by decide) (by norm_num)
    have hp331 : P 331 := hphi 31 (by norm_num [finiteSourcePrimes]) prime_31 hp31 (by norm_num) 331 prime_331 (by norm_num)
    have hp7 : P 7 := hphi 331 (by norm_num [finiteSourcePrimes]) prime_331 hp331 (by norm_num) 7 prime_7 (by norm_num)
    have hp19 : P 19 := hphi 7 (by norm_num [finiteSourcePrimes]) prime_7 hp7 (by norm_num) 19 prime_19 (by norm_num)
    have hS : ∀ p ∈ ({3, 13, 61, 31, 331, 7, 19} : Finset ℕ), P p := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hb := hbudget ({3, 13, 61, 31, 331, 7, 19} : Finset ℕ) hS
    norm_num [lowerComponent] at hb
  have hne61 : 61 ≠ q := Ne.symm hq61
  by_cases hq97 : q = 97
  · subst q
    have hp13 : P 13 := hphi 3 (by norm_num [finiteSourcePrimes]) prime_3 h3 (by norm_num) 13 prime_13 (by norm_num)
    have hp61 : P 61 := hphi 13 (by norm_num [finiteSourcePrimes]) prime_13 hp13 (by norm_num) 61 prime_61 (by norm_num)
    have hp7 : P 7 := hplus 7 prime_7 (by decide) (by norm_num)
    have hp19 : P 19 := hphi 7 (by norm_num [finiteSourcePrimes]) prime_7 hp7 (by norm_num) 19 prime_19 (by norm_num)
    have hp127 : P 127 := hphi 19 (by norm_num [finiteSourcePrimes]) prime_19 hp19 (by norm_num) 127 prime_127 (by norm_num)
    have hp5419 : P 5419 := hphi 127 (by norm_num [finiteSourcePrimes]) prime_127 hp127 (by norm_num) 5419 prime_5419 (by norm_num)
    have hp31 : P 31 := hphi 5419 (by norm_num [finiteSourcePrimes]) prime_5419 hp5419 (by norm_num) 31 prime_31 (by norm_num)
    have hS : ∀ p ∈ ({3, 13, 61, 97, 7, 19, 127, 5419, 31} : Finset ℕ), P p := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hb := hbudget ({3, 13, 61, 97, 7, 19, 127, 5419, 31} : Finset ℕ) hS
    norm_num [lowerComponent] at hb
  have hne97 : 97 ≠ q := Ne.symm hq97
  by_cases hq3169 : q = 3169
  · subst q
    have hp13 : P 13 := hphi 3 (by norm_num [finiteSourcePrimes]) prime_3 h3 (by norm_num) 13 prime_13 (by norm_num)
    have hp61 : P 61 := hphi 13 (by norm_num [finiteSourcePrimes]) prime_13 hp13 (by norm_num) 61 prime_61 (by norm_num)
    have hp97 : P 97 := hphi 61 (by norm_num [finiteSourcePrimes]) prime_61 hp61 (by norm_num) 97 prime_97 (by norm_num)
    have hp5 : P 5 := hplus 5 prime_5 (by decide) (by norm_num)
    have hp31 : P 31 := hphi 5 (by norm_num [finiteSourcePrimes]) prime_5 hp5 (by norm_num) 31 prime_31 (by norm_num)
    have hS : ∀ p ∈ ({3, 13, 61, 97, 3169, 5, 31} : Finset ℕ), P p := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hb := hbudget ({3, 13, 61, 97, 3169, 5, 31} : Finset ℕ) hS
    norm_num [lowerComponent] at hb
  have hne3169 : 3169 ≠ q := Ne.symm hq3169
  by_cases hq3348577 : q = 3348577
  · subst q
    have hp13 : P 13 := hphi 3 (by norm_num [finiteSourcePrimes]) prime_3 h3 (by norm_num) 13 prime_13 (by norm_num)
    have hp61 : P 61 := hphi 13 (by norm_num [finiteSourcePrimes]) prime_13 hp13 (by norm_num) 61 prime_61 (by norm_num)
    have hp97 : P 97 := hphi 61 (by norm_num [finiteSourcePrimes]) prime_61 hp61 (by norm_num) 97 prime_97 (by norm_num)
    have hp3169 : P 3169 := hphi 97 (by norm_num [finiteSourcePrimes]) prime_97 hp97 (by norm_num) 3169 prime_3169 (by norm_num)
    have hp1674289 : P 1674289 := hplus 1674289 prime_1674289 (by decide) (by norm_num)
    have hp934415109937 : P 934415109937 := hphi 1674289 (by norm_num [finiteSourcePrimes]) prime_1674289 hp1674289 (by norm_num) 934415109937 prime_934415109937 (by norm_num)
    have hp79 : P 79 := hphi 934415109937 (by norm_num [finiteSourcePrimes]) prime_934415109937 hp934415109937 (by norm_num) 79 prime_79 (by norm_num)
    have hp7 : P 7 := hphi 79 (by norm_num [finiteSourcePrimes]) prime_79 hp79 (by norm_num) 7 prime_7 (by norm_num)
    have hp19 : P 19 := hphi 7 (by norm_num [finiteSourcePrimes]) prime_7 hp7 (by norm_num) 19 prime_19 (by norm_num)
    have hp43 : P 43 := hphi 79 (by norm_num [finiteSourcePrimes]) prime_79 hp79 (by norm_num) 43 prime_43 (by norm_num)
    have hS : ∀ p ∈ ({3, 13, 61, 97, 3169, 3348577, 1674289, 934415109937, 79, 7, 19, 43} : Finset ℕ), P p := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hb := hbudget ({3, 13, 61, 97, 3169, 3348577, 1674289, 934415109937, 79, 7, 19, 43} : Finset ℕ) hS
    norm_num [lowerComponent] at hb
  have hne3348577 : 3348577 ≠ q := Ne.symm hq3348577
  by_cases hq3737657091169 : q = 3737657091169
  · subst q
    have hp13 : P 13 := hphi 3 (by norm_num [finiteSourcePrimes]) prime_3 h3 (by norm_num) 13 prime_13 (by norm_num)
    have hp61 : P 61 := hphi 13 (by norm_num [finiteSourcePrimes]) prime_13 hp13 (by norm_num) 61 prime_61 (by norm_num)
    have hp97 : P 97 := hphi 61 (by norm_num [finiteSourcePrimes]) prime_61 hp61 (by norm_num) 97 prime_97 (by norm_num)
    have hp3169 : P 3169 := hphi 97 (by norm_num [finiteSourcePrimes]) prime_97 hp97 (by norm_num) 3169 prime_3169 (by norm_num)
    have hp3348577 : P 3348577 := hphi 3169 (by norm_num [finiteSourcePrimes]) prime_3169 hp3169 (by norm_num) 3348577 prime_3348577 (by norm_num)
    have hp5 : P 5 := hplus 5 prime_5 (by decide) (by norm_num)
    have hp31 : P 31 := hphi 5 (by norm_num [finiteSourcePrimes]) prime_5 hp5 (by norm_num) 31 prime_31 (by norm_num)
    have hS : ∀ p ∈ ({3, 13, 61, 97, 3169, 3348577, 3737657091169, 5, 31} : Finset ℕ), P p := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hb := hbudget ({3, 13, 61, 97, 3169, 3348577, 3737657091169, 5, 31} : Finset ℕ) hS
    norm_num [lowerComponent] at hb
  have hne3737657091169 : 3737657091169 ≠ q := Ne.symm hq3737657091169
  by_cases hq181 : q = 181
  · subst q
    have hp13 : P 13 := hphi 3 (by norm_num [finiteSourcePrimes]) prime_3 h3 (by norm_num) 13 prime_13 (by norm_num)
    have hp61 : P 61 := hphi 13 (by norm_num [finiteSourcePrimes]) prime_13 hp13 (by norm_num) 61 prime_61 (by norm_num)
    have hp97 : P 97 := hphi 61 (by norm_num [finiteSourcePrimes]) prime_61 hp61 (by norm_num) 97 prime_97 (by norm_num)
    have hp7 : P 7 := hplus 7 prime_7 (by decide) (by norm_num)
    have hp19 : P 19 := hphi 7 (by norm_num [finiteSourcePrimes]) prime_7 hp7 (by norm_num) 19 prime_19 (by norm_num)
    have hp127 : P 127 := hphi 19 (by norm_num [finiteSourcePrimes]) prime_19 hp19 (by norm_num) 127 prime_127 (by norm_num)
    have hp3169 : P 3169 := hphi 97 (by norm_num [finiteSourcePrimes]) prime_97 hp97 (by norm_num) 3169 prime_3169 (by norm_num)
    have hp5419 : P 5419 := hphi 127 (by norm_num [finiteSourcePrimes]) prime_127 hp127 (by norm_num) 5419 prime_5419 (by norm_num)
    have hS : ∀ p ∈ ({3, 13, 61, 97, 181, 7, 19, 127, 3169, 5419} : Finset ℕ), P p := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hb := hbudget ({3, 13, 61, 97, 181, 7, 19, 127, 3169, 5419} : Finset ℕ) hS
    norm_num [lowerComponent] at hb
  have hne181 : 181 ≠ q := Ne.symm hq181
  have hne3 : 3 ≠ q := by intro heq; subst q; norm_num at hq4
  have hne79 : 79 ≠ q := by intro heq; subst q; norm_num at hq4
  have hne7 : 7 ≠ q := by intro heq; subst q; norm_num at hq4
  have hne19 : 19 ≠ q := by intro heq; subst q; norm_num at hq4
  have hp13 : P 13 := hphi 3 (by norm_num [finiteSourcePrimes]) prime_3 h3 hne3 13 prime_13 (by norm_num)
  have hp61 : P 61 := hphi 13 (by norm_num [finiteSourcePrimes]) prime_13 hp13 hne13 61 prime_61 (by norm_num)
  have hp97 : P 97 := hphi 61 (by norm_num [finiteSourcePrimes]) prime_61 hp61 hne61 97 prime_97 (by norm_num)
  have hp3169 : P 3169 := hphi 97 (by norm_num [finiteSourcePrimes]) prime_97 hp97 hne97 3169 prime_3169 (by norm_num)
  have hp3348577 : P 3348577 := hphi 3169 (by norm_num [finiteSourcePrimes]) prime_3169 hp3169 hne3169 3348577 prime_3348577 (by norm_num)
  have hp3737657091169 : P 3737657091169 := hphi 3348577 (by norm_num [finiteSourcePrimes]) prime_3348577 hp3348577 hne3348577 3737657091169 prime_3737657091169 (by norm_num)
  have hp181 : P 181 := hphi 3737657091169 (by norm_num [finiteSourcePrimes]) prime_3737657091169 hp3737657091169 hne3737657091169 181 prime_181 (by norm_num)
  have hp79 : P 79 := hphi 181 (by norm_num [finiteSourcePrimes]) prime_181 hp181 hne181 79 prime_79 (by norm_num)
  have hp7 : P 7 := hphi 79 (by norm_num [finiteSourcePrimes]) prime_79 hp79 hne79 7 prime_7 (by norm_num)
  have hp19 : P 19 := hphi 7 (by norm_num [finiteSourcePrimes]) prime_7 hp7 hne7 19 prime_19 (by norm_num)
  have hS : ∀ p ∈ ({3, 13, 61, 97, 3169, 3348577, 3737657091169, 181, 79, 7, 19} : Finset ℕ), P p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hb := hbudget ({3, 13, 61, 97, 3169, 3348577, 3737657091169, 181, 79, 7, 19} : Finset ℕ) hS
  norm_num [lowerComponent, hne3, hne13, hne61, hne97, hne3169, hne3348577, hne3737657091169, hne181, hne79, hne7, hne19] at hb

/-- A witness at 3 has an even exponent congruent to zero or four modulo six. -/
def H1 : Prop := ∀ e t : ℕ, let s := sigma 1 (3^e)
  0 < e → Even e → ¬ 3 ∣ e+1 → Odd t → ¬ 3 ∣ s*t →
    sigma 1 (s*t) ≠ (2*3^e)*t

/-- At every other named source retain the condition that 3 divides the cofactor. -/
def H2 : Prop := ∀ p ∈ ({3, 5, 7, 13, 19, 31, 61, 79, 97, 127, 181, 313, 331, 3169, 5419, 1674289, 3348577, 934415109937, 3737657091169} : Finset ℕ), p ≠ 3 → ∀ e t : ℕ,
  let s := sigma 1 (p^e)
  0 < e → Even e → ¬ 3 ∣ e+1 → Odd t → ¬ p ∣ s*t → 3 ∣ s*t →
    sigma 1 (s*t) ≠ (2*p^e)*t

theorem main : H1 → H2 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1.H1 := by
  intro h1 h2 n hn hodd hmin
  have h3 : 3 ∣ n := hmin ▸ Nat.minFac_dvd n
  obtain ⟨p, hnamed, hpn, heven, hshift⟩ := named_switch hn hodd h3
  have hp := Nat.prime_of_mem_primeFactors hpn
  have hn0 := hn.2.ne'
  let e := n.factorization p
  let m := n / p^e
  let s := sigma 1 (p^e)
  have he : 0 < e := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hpn)
  have hnm : p^e * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hcop := (Nat.coprime_ordCompl hp hn0).pow_left e
  have hm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
  have hmul : s * sigma 1 m = (2 * p^e) * m := by
    change sigma 1 (p^e) * sigma 1 m = _
    rw [← isMultiplicative_sigma.map_mul_of_coprime hcop, hnm, sigma_one_apply,
      (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn, Nat.mul_assoc, hnm]
  have hrec (a : ℕ) : sigma 1 (p^(a+1)) = p * sigma 1 (p^a) + 1 := by
    rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
      Finset.sum_range_succ', Finset.mul_sum]
    simp [pow_succ']
  have hpodd := Nat.odd_iff.mp (Odd.of_dvd_nat hodd (Nat.dvd_of_mem_primeFactors hpn))
  have hpar (a : ℕ) : sigma 1 (p^a) % 2 = (a+1) % 2 := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [hrec, Nat.add_mod, Nat.mul_mod, hpodd, one_mul, ih]
      omega
  have hs2 : ¬ 2 ∣ s := by
    have hh := hpar e
    change Even e at heven
    change ¬ 2 ∣ sigma 1 (p^e)
    have := Nat.even_iff.mp heven
    omega
  have hsp : ¬ p ∣ s := by
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    change ¬ p ∣ sigma 1 (p^e)
    rw [ha, hrec]
    exact fun hh => hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_right p _)).mpr hh)
  have hsc := ((Nat.prime_two.coprime_iff_not_dvd.mpr hs2).symm).mul_right
    ((hp.coprime_iff_not_dvd.mpr hsp).symm.pow_right e)
  obtain ⟨t, ht⟩ := hsc.dvd_of_dvd_mul_left (hmul ▸ dvd_mul_right s (sigma 1 m))
  have htodd := hodd.of_dvd_nat ((show t ∣ m from ht ▸ dvd_mul_left t s).trans
    (show m ∣ n from hnm ▸ dvd_mul_left m _))
  have hspos : 0 < s := by
    by_contra! h
    have := hnm
    have := hn.2
    have hz : s = 0 := by omega
    rw [hz, zero_mul] at hmul
    have hmpos : 0 < m := Nat.pos_of_ne_zero (fun hh => by simp [hh] at hnm; omega)
    exact (Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hp.pos _)) hmpos)) hmul.symm
  have eqn : sigma 1 (s*t) = (2*p^e)*t := by
    rw [ht] at hmul
    apply Nat.mul_left_cancel hspos
    calc
      s * sigma 1 (s*t) = (2*p^e)*(s*t) := hmul
      _ = s*((2*p^e)*t) := by ac_rfl
  rw [ht] at hm
  by_cases h : p = 3
  · subst p
    exact h1 e t he heven hshift htodd hm eqn
  · have hnot : ¬ 3 ∣ p^e := fun hh =>
      h ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.prime_three.dvd_of_dvd_pow hh)).symm
    rw [← hnm, ht] at h3
    exact h2 p hnamed h e t he heven hshift htodd hm ((Nat.prime_three.dvd_mul.mp h3).resolve_left hnot) eqn

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R3
