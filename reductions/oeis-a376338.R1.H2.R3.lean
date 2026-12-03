import OMAReductions.R_oeis_a376338_R1
import Mathlib

namespace OMA.R_oeis_a376338_R1_H2_R3

open OMA.S_oeis_a376338 Finset

theorem term_equation {number : ℕ} (term : IsTerm number) :
    number.totient = 2 * ((number + 1).totient + 1) := by
  have equation := term.2
  exact_mod_cast (show (number.totient : ℚ) = 2 * ((number + 1).totient + 1 : ℚ) by linarith)

theorem scale_totient (base factor : ℕ) :
    (factor * base).totient ≤ factor * base.totient := by
  refine induction_on_primes (motive := fun value => (value * base).totient ≤ value * base.totient)
    (by simp) (by simp) ?_ factor
  intro prime count primality prior
  rw [mul_assoc, mul_assoc]
  by_cases divides : prime ∣ count * base
  · rw [Nat.totient_mul_of_prime_of_dvd primality divides]
    exact Nat.mul_le_mul_left _ prior
  · rw [Nat.totient_mul_of_prime_of_not_dvd primality divides]
    exact Nat.mul_le_mul (by omega) prior

theorem odd_part_shape {number part : ℕ} (term : IsTerm number) (large : 2 < number)
    (odd : Odd part) (nontrivial : 1 < part) (divides : part ∣ number) :
    ∃ prime exponent : ℕ, prime.Prime ∧ prime % 4 = 3 ∧ 0 < exponent ∧ part = prime ^ exponent := by
  have equation := term_equation term
  have even := Nat.even_iff.mp (Nat.totient_even (n := number + 1) (by omega))
  have notFour : ¬ 4 ∣ number.totient := by omega
  let prime := part.minFac
  have primality : prime.Prime := Nat.minFac_prime (by omega)
  have divisor : prime ∣ part := Nat.minFac_dvd _
  have distinct : prime ≠ 2 := fun equal => odd.not_two_dvd_nat (equal ▸ divisor)
  have phiDiv := Nat.totient_dvd_of_dvd (divisor.trans divides)
  rw [Nat.totient_prime primality] at phiDiv
  have residue : prime % 4 = 3 := by
    have parity := Nat.odd_iff.mp (primality.odd_of_ne_two distinct)
    have bad : ¬ 4 ∣ prime - 1 := fun h => notFour (h.trans phiDiv)
    omega
  have unique {other : ℕ} (isPrime : other.Prime) (factor : other ∣ part) : other = prime := by
    by_contra unequal
    have co := (Nat.coprime_primes isPrime primality).mpr unequal
    have product := Nat.totient_dvd_of_dvd ((co.mul_dvd_of_dvd_of_dvd factor divisor).trans divides)
    rw [Nat.totient_mul co, Nat.totient_prime isPrime, Nat.totient_prime primality] at product
    have otherOdd := Nat.odd_iff.mp (isPrime.odd_of_ne_two (fun equal => odd.not_two_dvd_nat (equal ▸ factor)))
    exact notFour ((show 2 * 2 ∣ (other - 1) * (prime - 1) from
      Nat.mul_dvd_mul (by omega) (by omega)).trans product)
  have power := Nat.eq_prime_pow_of_unique_prime_dvd (show part ≠ 0 by omega) @unique
  refine ⟨prime, _, primality, residue, ?_, power⟩
  by_contra! zero
  rw [show part.primeFactorsList.length = 0 by omega, pow_zero] at power
  omega

-- uses note #609411

theorem even_power_equation {prime exponent : ℕ} (primality : prime.Prime) (odd : prime ≠ 2)
    (term : IsTerm (2 * prime ^ (exponent + 1))) :
    prime ^ exponent * (prime - 1) = 2 * ((2 * prime ^ (exponent + 1) + 1).totient + 1) := by
  have result := term_equation term
  rwa [Nat.totient_two_mul_of_odd (show Odd (prime ^ (exponent + 1)) from (primality.odd_of_ne_two odd).pow),
    Nat.totient_prime_pow_succ primality] at result

theorem two_power_divides_totient {number : ℕ} (odd : Odd number) :
    2 ^ number.primeFactors.card ∣ number.totient := by
  have product := Finset.prod_dvd_prod_of_dvd (s := number.primeFactors) (fun _ : ℕ => 2)
    (fun divisor : ℕ => divisor - 1) (by
      intro divisor belongs
      have prime := Nat.prime_of_mem_primeFactors belongs
      have distinct : divisor ≠ 2 := fun equal => odd.not_two_dvd_nat (equal ▸ Nat.dvd_of_mem_primeFactors belongs)
      have parity := Nat.odd_iff.mp (prime.odd_of_ne_two distinct)
      omega)
  rw [Nat.totient_eq_div_primeFactors_mul]
  exact (show 2 ^ number.primeFactors.card ∣ ∏ divisor ∈ number.primeFactors, (divisor - 1) by simpa using product).trans
    (dvd_mul_left _ _)

theorem square_exponent_restrictions {prime halfExponent : ℕ} (primality : prime.Prime) (odd : prime ≠ 2)
    (positive : 0 < halfExponent) (term : IsTerm (2 * prime ^ (2 * halfExponent))) :
    (∀ divisor ∈ (2 * prime ^ (2 * halfExponent) + 1).primeFactors,
      divisor % 8 = 1 ∨ divisor % 8 = 3) ∧
    2 ^ ((2 * prime ^ (2 * halfExponent) + 1).primeFactors.card + 1) ∣ prime + 1 := by
  let number := 2 * prime ^ (2 * halfExponent) + 1
  have numberOdd : Odd number := ⟨_, rfl⟩
  constructor
  · intro divisor belongs
    have other := Nat.prime_of_mem_primeFactors belongs
    let : Fact divisor.Prime := ⟨other⟩
    have divides := Nat.dvd_of_mem_primeFactors belongs
    have distinct : divisor ≠ 2 := fun equal => numberOdd.not_two_dvd_nat (equal ▸ divides)
    apply (ZMod.exists_sq_eq_neg_two_iff distinct).mp
    have vanish := (ZMod.natCast_eq_zero_iff _ divisor).2 divides
    push_cast at vanish
    rw [show 2 * halfExponent = halfExponent * 2 by omega, pow_mul] at vanish
    refine ⟨2 * (prime : ZMod divisor) ^ halfExponent, ?_⟩
    linear_combination -2 * vanish
  · let previous := 2 * (halfExponent - 1) + 1
    have successor : 2 * halfExponent = previous + 1 := by dsimp [previous]; omega
    have equation : prime ^ previous * (prime - 1) = 2 * (number.totient + 1) := by
      simpa [number, successor] using even_power_equation primality odd (show IsTerm (2 * prime ^ (previous + 1)) by rwa [← successor])
    have oddPrevious : Odd previous := ⟨halfExponent - 1, rfl⟩
    obtain ⟨count, split⟩ : prime + 1 ∣ prime ^ previous + 1 := by
      simpa using oddPrevious.nat_add_dvd_pow_add_pow prime 1
    have multiplied := congrArg (fun value : ℕ => value * (prime - 1)) split
    change (prime ^ previous + 1) * (prime - 1) = ((prime + 1) * count) * (prime - 1) at multiplied
    have decomposition : 2 * number.totient = (prime + 1) * (count * (prime - 1) - 1) := by
      rw [Nat.mul_sub, Nat.mul_one]
      have expanded : (prime + 1) * (count * (prime - 1)) = prime + 1 + 2 * number.totient := by
        zify [primality.one_le] at multiplied equation ⊢
        linarith only [multiplied, equation]
      omega
    have primeOdd := Nat.odd_iff.mp (primality.odd_of_ne_two odd)
    have countEven : 2 ∣ count * (prime - 1) := dvd_mul_of_dvd_right (by omega) _
    have factorPos : 0 < count * (prime - 1) := by
      have nonzero : count ≠ 0 := by rintro rfl; simp at split
      exact Nat.mul_pos (by omega) (by have := primality.two_le; omega)
    have coprime := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (show (count * (prime - 1) - 1) % 2 = 1 by omega))).pow_left
      (number.primeFactors.card + 1)
    apply coprime.dvd_of_dvd_mul_right
    rw [← decomposition, pow_succ']
    exact Nat.mul_dvd_mul_left 2 (two_power_divides_totient numberOdd)

theorem odd_exponent_restrictions {prime halfExponent : ℕ} (primality : prime.Prime) (odd : prime ≠ 2)
    (term : IsTerm (2 * prime ^ (2 * halfExponent + 1))) :
    ∀ divisor ∈ (2 * prime ^ (2 * halfExponent + 1) + 1).primeFactors, divisor = 3 ∨ divisor % 3 = 2 := by
  let number := 2 * prime ^ (2 * halfExponent + 1) + 1
  have eqn : prime ^ (2 * halfExponent) * (prime - 1) = 2 * (number.totient + 1) := even_power_equation primality odd term
  have notThree : ¬ 3 ∣ number.totient := by
    intro divides
    have large := primality.two_le
    by_cases zero : prime % 3 = 0
    · have eqPrime : prime = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three primality).mp (by omega)).symm
      subst prime
      cases halfExponent with
      | zero => norm_num [number, show Nat.totient 7 = 6 by decide] at eqn
      | succ height =>
        have factor : 3 ∣ 3 ^ (2 * (height + 1)) := dvd_pow_self 3 (by omega)
        norm_num at eqn; omega
    have bound := Nat.mod_lt prime (by decide : 0 < 3)
    have square : prime ^ 2 % 3 = 1 := by
      rw [pow_two, Nat.mul_mod]; interval_cases remainder : prime % 3 <;> omega
    have power : prime ^ (2 * halfExponent) % 3 = 1 := by rw [pow_mul, Nat.pow_mod, square, one_pow]; decide
    have residue := congrArg (fun value : ℕ => value % 3) eqn
    change (prime ^ (2 * halfExponent) * (prime - 1)) % 3 = (2 * (number.totient + 1)) % 3 at residue
    rw [Nat.mul_mod, power, one_mul, Nat.mod_mod] at residue
    omega
  intro divisor belongs
  have other := Nat.prime_of_mem_primeFactors belongs
  have factor := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors belongs)
  rw [Nat.totient_prime other] at factor
  by_cases three : 3 ∣ divisor
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_three other).mp three).symm
  · have notOne : ¬ 3 ∣ divisor - 1 := fun d => notThree (d.trans factor)
    exact Or.inr (by omega)

theorem odd_exponent_base {prime height : ℕ} (primality : prime.Prime) (odd : prime ≠ 2)
    (term : IsTerm (2 * prime ^ (2 * height + 1))) (size : 3 ≤ (2 * prime ^ (2 * height + 1) + 1).primeFactors.card) :
    prime % 16 = 3 ∧ (height = 0 → 2 ^ ((2 * prime ^ (2 * height + 1) + 1).primeFactors.card + 1) ∣ prime - 3) := by
  let number := 2 * prime ^ (2 * height + 1) + 1
  have equation : prime ^ (2 * height) * (prime - 1) = 2 * (number.totient + 1) := even_power_equation primality odd term
  have total := two_power_divides_totient (show Odd number from ⟨_, rfl⟩)
  obtain ⟨offset, parity⟩ := primality.odd_of_ne_two odd
  have eight : 8 ∣ number.totient := (Nat.pow_dvd_pow 2 size).trans total
  constructor
  · have bound := Nat.mod_lt prime (by decide : 0 < 8)
    have square : prime ^ 2 % 8 = 1 := by rw [pow_two, Nat.mul_mod]; interval_cases remainder : prime % 8 <;> omega
    have power : prime ^ (2 * height) % 8 = 1 := by rw [pow_mul, Nat.pow_mod, square, one_pow]; decide
    have split : prime ^ (2 * height) = 8 * (prime ^ (2 * height) / 8) + 1 := by omega
    have expanded : prime ^ (2 * height) * (prime - 1) = 16 * ((prime ^ (2 * height) / 8) * offset) + (prime - 1) := calc
      _ = (8 * (prime ^ (2 * height) / 8) + 1) * (2 * offset) := by rw [← split]; congr 1; omega
      _ = _ := by rw [show prime - 1 = 2 * offset by omega]; ring
    omega
  · rintro rfl
    rw [mul_zero, pow_zero, one_mul] at equation
    change 2 ^ (number.primeFactors.card + 1) ∣ prime - 3
    rw [show prime - 3 = 2 * number.totient by omega, pow_succ']
    exact Nat.mul_dvd_mul_left 2 total

theorem quarter_certificate {number slack : ℕ} (initial : Finset ℕ) (positive : 0 < number)
    (small : ∀ divisor ∈ initial, divisor.Prime ∧ divisor ≤ 199)
    (outside : ∀ divisor ∈ number.primeFactors, divisor ∉ initial → 199 ≤ divisor)
    (size : number.primeFactors.card ≤ initial.card + slack)
    (certificate : (∏ divisor ∈ initial, divisor) * 199 ^ slack <
      4 * (∏ divisor ∈ initial, (divisor - 1)) * 198 ^ slack) : number < 4 * number.totient := by
  let weight := fun divisor : ℕ => 1 - (divisor : ℚ)⁻¹
  let cutoff : ℚ := 198 / 199
  have cross : (∏ divisor ∈ initial, weight divisor) * (∏ divisor ∈ initial, (divisor : ℚ)) =
      ∏ divisor ∈ initial, ((divisor - 1 : ℕ) : ℚ) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro divisor belongs
    have prime := (small divisor belongs).1
    dsimp [weight]; rw [Nat.cast_sub prime.one_le, Nat.cast_one, sub_mul, one_mul,
      inv_mul_cancel₀ (by exact_mod_cast prime.ne_zero : (divisor : ℚ) ≠ 0)]
  have converted : (∏ divisor ∈ initial, (divisor : ℚ)) * 199 ^ slack <
      4 * (∏ divisor ∈ initial, ((divisor - 1 : ℕ) : ℚ)) * 198 ^ slack := by
    simpa only [Nat.cast_prod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := ℚ)).mpr certificate
  have exactLower : 1 / 4 < (∏ divisor ∈ initial, weight divisor) * cutoff ^ slack := by
    have positiveProd : (0 : ℚ) < ∏ divisor ∈ initial, (divisor : ℚ) := prod_pos fun divisor belongs => by
      exact_mod_cast (small divisor belongs).1.pos
    apply (mul_lt_mul_iff_left₀ (show (0 : ℚ) < (∏ divisor ∈ initial, (divisor : ℚ)) * 199 ^ slack by positivity)).mp
    have regroup : ((∏ divisor ∈ initial, weight divisor) * cutoff ^ slack) * ((∏ divisor ∈ initial, (divisor : ℚ)) * 199 ^ slack) =
        ((∏ divisor ∈ initial, weight divisor) * ∏ divisor ∈ initial, (divisor : ℚ)) * (cutoff ^ slack * 199 ^ slack) := by ring
    rw [regroup, cross, ← mul_pow, show cutoff * 199 = 198 by norm_num [cutoff]]
    linarith only [converted]
  have mono {first second : ℕ} (above : 0 < first) (ordered : first ≤ second) : weight first ≤ weight second := by
    dsimp [weight]; apply sub_le_sub_left
    simpa [one_div] using one_div_le_one_div_of_le (by exact_mod_cast above : 0 < (first : ℚ))
      (by exact_mod_cast ordered : (first : ℚ) ≤ second)
  have nonneg {divisor : ℕ} (pos : 0 < divisor) : 0 ≤ weight divisor := by
    simpa [weight] using mono (by decide : 0 < 1) pos
  have extraSize : (number.primeFactors \ initial).card ≤ (initial \ number.primeFactors).card + slack := by
    have left := card_sdiff_add_card_inter initial number.primeFactors
    have right := card_sdiff_add_card_inter number.primeFactors initial
    rw [inter_comm] at right; omega
  have missingBound : (∏ divisor ∈ initial \ number.primeFactors, weight divisor) ≤ cutoff ^ (initial \ number.primeFactors).card := by
    calc
      _ ≤ ∏ _divisor ∈ initial \ number.primeFactors, cutoff := by
        apply prod_le_prod
        · intro divisor mem; exact nonneg (small divisor (mem_sdiff.mp mem).1).1.pos
        · intro divisor mem
          obtain ⟨prime, bound⟩ := small divisor (mem_sdiff.mp mem).1
          exact (mono prime.pos bound).trans_eq (by norm_num [cutoff, weight])
      _ = _ := by simp
  have lowerDiff : (∏ divisor ∈ initial \ number.primeFactors, weight divisor) * cutoff ^ slack ≤
      ∏ divisor ∈ number.primeFactors \ initial, weight divisor := calc
    _ ≤ cutoff ^ (initial \ number.primeFactors).card * cutoff ^ slack :=
      mul_le_mul_of_nonneg_right missingBound (pow_nonneg (by norm_num [cutoff]) slack)
    _ = cutoff ^ ((initial \ number.primeFactors).card + slack) := by rw [pow_add]
    _ ≤ cutoff ^ (number.primeFactors \ initial).card :=
      pow_le_pow_of_le_one (by norm_num [cutoff]) (by norm_num [cutoff]) extraSize
    _ = ∏ _divisor ∈ number.primeFactors \ initial, cutoff := by simp
    _ ≤ _ := by
      apply prod_le_prod (fun _ _ => by norm_num [cutoff])
      intro divisor mem
      have bound := outside divisor (mem_sdiff.mp mem).1 (mem_sdiff.mp mem).2
      exact (show cutoff = weight 199 by norm_num [cutoff, weight]).trans_le (mono (by decide) bound)
  have lower : (∏ divisor ∈ initial, weight divisor) * cutoff ^ slack ≤ ∏ divisor ∈ number.primeFactors, weight divisor := by
    rw [← prod_inter_mul_prod_sdiff initial number.primeFactors, ← prod_inter_mul_prod_sdiff number.primeFactors initial,
      inter_comm number.primeFactors initial, mul_assoc]
    exact mul_le_mul_of_nonneg_left lowerDiff (prod_nonneg fun divisor mem =>
      nonneg (Nat.pos_of_mem_primeFactors (mem_inter.mp mem).2))
  have product := exactLower.trans_le lower
  have formula := Nat.totient_eq_mul_prod_factors number
  change (number.totient : ℚ) = number * ∏ divisor ∈ number.primeFactors, weight divisor at formula
  have multiplied := mul_lt_mul_of_pos_left product (by exact_mod_cast positive : (0 : ℚ) < number)
  exact_mod_cast (show (number : ℚ) < 4 * number.totient by linarith only [formula, multiplied])

theorem many_factors {half slack : ℕ} (allowed : ℕ → Prop) [DecidablePred allowed]
    (term : IsTerm (2 * half)) (restrictions : ∀ divisor ∈ (2 * half + 1).primeFactors, allowed divisor)
    (certificate : let initial := (range 200).filter fun divisor => divisor.Prime ∧ divisor ≠ 2 ∧ allowed divisor
      (∏ divisor ∈ initial, divisor) * 199 ^ slack < 4 * (∏ divisor ∈ initial, (divisor - 1)) * 198 ^ slack) :
    ((range 200).filter fun divisor => divisor.Prime ∧ divisor ≠ 2 ∧ allowed divisor).card + slack < (2 * half + 1).primeFactors.card := by
  by_contra! few
  let initial := (range 200).filter fun divisor => divisor.Prime ∧ divisor ≠ 2 ∧ allowed divisor
  have lower := quarter_certificate initial (by omega : 0 < 2 * half + 1) (fun divisor mem =>
    ⟨(mem_filter.mp mem).2.1, by have := mem_range.mp (mem_filter.mp mem).1; omega⟩) (by
      intro divisor belongs missed
      by_contra! smaller
      apply missed
      have distinct : divisor ≠ 2 := by
        intro equal
        have divides := Nat.dvd_of_mem_primeFactors belongs
        rw [equal] at divides; omega
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_of_mem_primeFactors belongs, distinct, restrictions divisor belongs⟩)
    few certificate
  have upper := scale_totient 2 half
  rw [mul_comm half, Nat.totient_two, mul_one] at upper
  have equation := term_equation term
  omega

set_option maxRecDepth 4096 in
theorem even_class_count {half : ℕ} (term : IsTerm (2 * half))
    (restrictions : ∀ divisor ∈ (2 * half + 1).primeFactors, divisor % 8 = 1 ∨ divisor % 8 = 3) :
    137 ≤ (2 * half + 1).primeFactors.card := by
  have bound := many_factors (slack := 116) (fun divisor => divisor % 8 = 1 ∨ divisor % 8 = 3) term restrictions (by decide)
  have count : ((range 200).filter fun divisor => divisor.Prime ∧ divisor ≠ 2 ∧ (divisor % 8 = 1 ∨ divisor % 8 = 3)).card = 20 := by decide
  rw [count] at bound; omega

set_option maxRecDepth 4096 in
theorem odd_class_count {half : ℕ} (term : IsTerm (2 * half))
    (restrictions : ∀ divisor ∈ (2 * half + 1).primeFactors, divisor = 3 ∨ divisor % 3 = 2) :
    89 ≤ (2 * half + 1).primeFactors.card := by
  have bound := many_factors (slack := 64) (fun divisor => divisor = 3 ∨ divisor % 3 = 2) term restrictions (by decide)
  have count : ((range 200).filter fun divisor => divisor.Prime ∧ divisor ≠ 2 ∧ (divisor = 3 ∨ divisor % 3 = 2)).card = 24 := by decide
  rw [count] at bound; omega

def H1 : Prop := ∀ prime exponent : ℕ, prime.Prime → prime % 4 = 3 → 2 ≤ exponent →
  IsTerm (prime ^ exponent) → prime ^ exponent = 49

def H2 : Prop := ∀ prime height : ℕ, prime.Prime → 0 < height →
  137 ≤ (2 * prime ^ (2 * height) + 1).primeFactors.card →
  2 ^ ((2 * prime ^ (2 * height) + 1).primeFactors.card + 1) ∣ prime + 1 →
  (∀ divisor ∈ (2 * prime ^ (2 * height) + 1).primeFactors, divisor % 8 = 1 ∨ divisor % 8 = 3) →
  ¬ IsTerm (2 * prime ^ (2 * height))

def H3 : Prop := ∀ prime height : ℕ, prime.Prime → prime % 16 = 3 →
  89 ≤ (2 * prime ^ (2 * height + 1) + 1).primeFactors.card →
  (height = 0 → 2 ^ ((2 * prime ^ (2 * height + 1) + 1).primeFactors.card + 1) ∣ prime - 3) →
  (∀ divisor ∈ (2 * prime ^ (2 * height + 1) + 1).primeFactors, divisor = 3 ∨ divisor % 3 = 2) →
  ¬ IsTerm (2 * prime ^ (2 * height + 1))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a376338_R1.H2 := by
  intro oddCase evenPower oddPower number composite term
  have large : 4 < number := by
    by_contra! small
    have finite : ∀ index : Fin 5, index.val.totient ≠ 2 * ((index.val + 1).totient + 1) := by decide
    exact finite ⟨number, by omega⟩ (term_equation term)
  by_cases twice : 2 ∣ number
  · obtain ⟨half, rfl⟩ := twice
    have odd : Odd half := by
      by_contra notOdd
      have even : Even half := Nat.not_odd_iff_even.mp notOdd
      have equation := term_equation term
      rw [Nat.totient_two_mul_of_even even] at equation
      have evenHalf := Nat.even_iff.mp (Nat.totient_even (n := half) (by omega))
      have evenNext := Nat.even_iff.mp (Nat.totient_even (n := 2 * half + 1) (by omega))
      omega
    obtain ⟨prime, exponent, primality, residue, positive, rfl⟩ :=
      odd_part_shape term (by omega) odd (by omega) (dvd_mul_left _ _)
    have distinct : prime ≠ 2 := by omega
    rcases Nat.even_or_odd exponent with parity | parity
    · obtain ⟨height, doubled⟩ := parity
      have shape : exponent = 2 * height := by omega
      rw [shape] at term
      have restrictions := square_exponent_restrictions primality distinct (by omega) term
      exact (evenPower prime height primality (by omega) (even_class_count term restrictions.1) restrictions.2 restrictions.1 term).elim
    · obtain ⟨height, rfl⟩ := parity
      have restrictions := odd_exponent_restrictions primality distinct term
      have bound := odd_class_count term restrictions
      have base := odd_exponent_base primality distinct term (by omega)
      exact (oddPower prime height primality base.1 (by omega) base.2 restrictions term).elim
  · have odd : Odd number := Nat.odd_iff.mpr (by omega)
    obtain ⟨prime, exponent, primality, residue, positive, rfl⟩ :=
      odd_part_shape term (by omega) odd (by omega) (dvd_refl _)
    have nontrivial : 2 ≤ exponent := by
      by_contra! small
      exact composite (by simpa [show exponent = 1 by omega] using primality)
    exact oddCase prime exponent primality residue nontrivial term

end OMA.R_oeis_a376338_R1_H2_R3
