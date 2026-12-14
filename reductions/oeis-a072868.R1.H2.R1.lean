import OMAReductions.R_oeis_a072868_R1

namespace OMA.R_oeis_a072868_R1_H2_R1

open Finset ArithmeticFunction

private theorem sigma_ge (number : ℕ) : number ≤ sigma 1 number := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega

private theorem sigma_gt (number : ℕ) (positive : 1 < number) : number < sigma 1 number := by
  have lower : 1 ≤ ∑ element ∈ number.properDivisors, element :=
    single_le_sum (fun element _ => Nat.zero_le element) (Nat.one_mem_properDivisors_iff_one_lt.mpr positive)
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega

private theorem sigma_two (exponent : ℕ) : sigma 1 (2^exponent)+1 = 2*2^exponent := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  simpa only [pow_succ, Nat.mul_comm] using OMA.R_oeis_a072868_R1.geom_two exponent

private theorem three_divisors (factor scale : ℕ) (factorLarge : 2 < factor) (scalePositive : 0 < scale) :
    (factor+3)*scale ≤ sigma 1 (2*factor*scale) - 2*factor*scale := by
  have small : scale < 2*scale := by omega
  have medium : 2*scale < factor*scale := Nat.mul_lt_mul_of_pos_right factorLarge scalePositive
  have large : factor*scale < 2*factor*scale := by rw [Nat.mul_assoc]; omega
  have inside : ({scale,2*scale,factor*scale} : Finset ℕ) ⊆ (2*factor*scale).properDivisors := by
    intro element mem
    simp only [mem_insert, mem_singleton] at mem
    rcases mem with rfl | rfl | rfl
    · exact Nat.mem_properDivisors.mpr ⟨⟨2*factor, by ring⟩, lt_trans small (lt_trans medium large)⟩
    · exact Nat.mem_properDivisors.mpr ⟨⟨factor, by ring⟩, lt_trans medium large⟩
    · exact Nat.mem_properDivisors.mpr ⟨⟨2, by ring⟩, large⟩
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, Nat.add_sub_cancel]
  calc
    (factor+3)*scale = ∑ element ∈ ({scale,2*scale,factor*scale} : Finset ℕ), element := by
      simp [small.ne, medium.ne, (lt_trans small medium).ne]; ring
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inside (fun element _ _ => Nat.zero_le element)

private theorem odd_intermediate (number : ℕ) (positive : 0 < number) (evenNumber : Even number)
    (equation : sigma 1 (sigma 1 number-number)=number) : Odd (sigma 1 number-number) := by
  let partner := sigma 1 number-number
  change sigma 1 partner=number at equation
  change Odd partner
  by_contra absent
  have evenPartner := Nat.not_odd_iff_even.mp absent
  have nonzero : partner ≠ 0 := by intro zero; rw [zero] at equation; simp at equation; omega
  obtain ⟨exponent,core,oddCore,decomposition⟩ := Nat.exists_eq_two_pow_mul_odd nonzero
  have exponentPositive : 0 < exponent := by
    by_contra! zero
    have same : partner=core := by simpa [Nat.eq_zero_of_le_zero zero] using decomposition
    exact (Nat.not_even_iff_odd.mpr oddCore) (same ▸ evenPartner)
  let factor := sigma 1 (2^exponent)
  have factorSize : factor+1=2*2^exponent := sigma_two exponent
  have factorLarge : 2 < factor := by have := Nat.pow_le_pow_right (by decide : 0<2) exponentPositive; omega
  have factorOdd : Odd factor := Nat.odd_iff.mpr (by omega)
  have factored : number=factor*sigma 1 core := by
    rw [← equation, decomposition, isMultiplicative_sigma.map_mul_of_coprime (oddCore.coprime_two_left.pow_left exponent)]
  have evenSum : Even (sigma 1 core) := by
    by_contra miss
    have both := Nat.odd_mul.mpr ⟨factorOdd,Nat.not_even_iff_odd.mp miss⟩
    rw [← factored] at both; exact (Nat.not_even_iff_odd.mpr both) evenNumber
  obtain ⟨scale, sumEq⟩ := evenSum
  have numberEq : number=2*factor*scale := by rw [factored,sumEq]; ring
  have scalePositive : 0 < scale := by by_contra! zero; rw [Nat.eq_zero_of_le_zero zero] at numberEq; simp at numberEq; omega
  have lower := three_divisors factor scale factorLarge scalePositive
  rw [← numberEq] at lower
  change (factor+3)*scale ≤ partner at lower
  have upper : partner ≤ (factor+1)*scale := by
    rw [decomposition, factorSize]
    have coreBound := sigma_ge core
    rw [sumEq] at coreBound
    calc
      2^exponent*core ≤ 2^exponent*(scale+scale) := Nat.mul_le_mul_left _ coreBound
      _ = 2*2^exponent*scale := by ring
  nlinarith

private theorem odd_sigma_square (number : ℕ) : Odd number → Odd (sigma 1 number) → ∃ root : ℕ, number=root^2 := by
  refine Nat.recOnPrimeCoprime (motive:=fun value => Odd value → Odd (sigma 1 value) → ∃ root : ℕ, value=root^2) ?_ ?_ ?_ number
  · intro odd; have impossible := Nat.odd_iff.mp odd; omega
  · intro prime exponent primality odd sumOdd
    by_cases zero : exponent=0
    · exact ⟨1,by simp [zero]⟩
    have primeOdd := (Nat.odd_pow_iff zero).mp odd
    have parity (length : ℕ) : (∑ index ∈ range length, prime^index)%2 = length%2 := by
      induction length with
      | zero => simp
      | succ length ih => rw [sum_range_succ,Nat.add_mod,ih,Nat.odd_iff.mp (primeOdd.pow : Odd (prime^length))]; omega
    have residue := Nat.odd_iff.mp sumOdd
    rw [sigma_one_apply_prime_pow primality, parity] at residue
    obtain ⟨half, split⟩ : Even exponent := Nat.even_iff.mpr (by omega)
    exact ⟨prime^half,by rw [split,pow_add,pow_two]⟩
  · intro left right _ _ coprime leftStep rightStep odd sumOdd
    rw [isMultiplicative_sigma.map_mul_of_coprime coprime] at sumOdd
    obtain ⟨first,second⟩ := Nat.odd_mul.mp odd
    obtain ⟨firstSum,secondSum⟩ := Nat.odd_mul.mp sumOdd
    obtain ⟨root,rootEq⟩ := leftStep first firstSum
    obtain ⟨other,otherEq⟩ := rightStep second secondSum
    exact ⟨root*other,by rw [rootEq,otherEq,mul_pow]⟩

private theorem square_predecessor (root : ℕ) (large : 2 < root) : ¬ (root^2-1).Prime := by
  cases root with
  | zero => omega
  | succ rest =>
    rw [show (rest+1)^2=rest*(rest+2)+1 by ring, Nat.add_sub_cancel]
    exact Nat.not_prime_mul (by omega) (by omega)

private theorem large_core_primes (exponent core : ℕ) (oddCore : Odd core)
    (deficient : sigma 1 (2^exponent*core) < 2*(2^exponent*core)) :
    ∀ prime : ℕ, prime.Prime → prime ∣ core → 2^(exponent+1)-1 < prime := by
  intro prime primality divides
  let factor := sigma 1 (2^exponent)
  have size : factor+1=2*2^exponent := sigma_two exponent
  have same : 2^(exponent+1)-1=factor := by rw [pow_succ]; omega
  rw [same]
  rw [isMultiplicative_sigma.map_mul_of_coprime (oddCore.coprime_two_left.pow_left exponent)] at deficient
  rw [sigma_one_apply core, Nat.sum_divisors_eq_sum_properDivisors_add_self] at deficient
  let extra := ∑ element ∈ core.properDivisors, element
  change factor*(extra+core) < 2*(2^exponent*core) at deficient
  have gap : factor*extra < core := by rw [← Nat.mul_assoc,← size] at deficient; nlinarith
  obtain ⟨quotient, representation⟩ := divides
  have nonzero : core ≠ 0 := fun zero => by rw [zero] at oddCore; simp at oddCore
  have positive : 0 < quotient := by by_contra! h; rw [Nat.eq_zero_of_le_zero h] at representation; simp at representation; contradiction
  have less : quotient < core := by rw [representation]; simpa using Nat.mul_lt_mul_of_pos_right primality.one_lt positive
  have member := Nat.mem_properDivisors.mpr ⟨show quotient ∣ core from ⟨prime, by simpa [Nat.mul_comm] using representation⟩,less⟩
  have below : quotient ≤ extra := single_le_sum (fun element _ => Nat.zero_le element) member
  by_contra! tooSmall
  have bad := Nat.mul_le_mul tooSmall below
  rw [← representation] at bad; omega

private theorem no_single_odd_prime (exponent prime degree : ℕ) (primality : prime.Prime)
    (oddPrime : Odd prime) (positive : 0 < degree)
    (twoSum : sigma 1 (2^exponent)+1=2*2^exponent)
    (almost : sigma 1 (2^exponent*prime^degree)+1=2*(2^exponent*prime^degree)) : False := by
  let total := ∑ index ∈ range degree, prime^index
  have nonzero : 0 < total := by
    have first : prime^0 ≤ total := single_le_sum (fun index _ => Nat.zero_le (prime^index)) (mem_range.mpr positive)
    simp only [pow_zero] at first; omega
  have geometric : total*(prime-1)+1=prime^degree := by
    simpa only [Nat.sub_add_cancel primality.one_le] using geom_sum_mul_add (prime-1) degree
  have oddPower : Odd (prime^degree) := oddPrime.pow
  rw [isMultiplicative_sigma.map_mul_of_coprime (oddPower.coprime_two_left.pow_left exponent),
    sigma_one_apply_prime_pow primality, sum_range_succ, ← Nat.mul_assoc, ← twoSum] at almost
  change sigma 1 (2^exponent)*(total+prime^degree)+1=(sigma 1 (2^exponent)+1)*prime^degree at almost
  have matching : total*(prime-1)=total*sigma 1 (2^exponent) := by nlinarith
  have equal := Nat.eq_of_mul_eq_mul_left nonzero matching
  have parity := Nat.odd_iff.mp oddPrime
  have lower := primality.two_le
  omega

def H1 : Prop := ∀ half root : ℕ, Odd root → 1 < root →
  (∀ prime power : ℕ, prime.Prime → root ≠ prime^power) →
  (∀ prime : ℕ, prime.Prime → prime ∣ root → 2^(2*half+2)-1 < prime) →
  let number := 2^(2*half+1)*root^2;
  (number-1).Prime → sigma 1 number ≠ 2*number-1

def H2 : Prop := ∀ exponent root : ℕ, 0 < exponent → Odd root → 1 < root →
  (∀ prime : ℕ, prime.Prime → prime ∣ root → 2^(exponent+1)-1 < prime) →
  let number := 2^exponent*root^2; let partner := sigma 1 number-number;
  1 < partner → Odd partner → ¬ partner.Prime → partner < number → sigma 1 partner ≠ number

theorem main : H1 → H2 → OMA.R_oeis_a072868_R1.H2 := by
  intro primeCase compositeCase number positive evenNumber notPower equation
  let partner := sigma 1 number-number
  change sigma 1 partner=number at equation
  have partnerOdd : Odd partner := odd_intermediate number positive evenNumber equation
  have largeNumber : 1 < number := by have := Nat.even_iff.mp evenNumber; omega
  have partnerLarge : 1 < partner := by
    by_contra! small
    rcases (show partner=0 ∨ partner=1 by omega) with zero | one <;> simp [*] at equation <;> omega
  have partnerSmall : partner < number := by simpa only [equation] using sigma_gt partner partnerLarge
  have total : sigma 1 number=number+partner := by have := sigma_ge number; dsimp [partner]; omega
  have deficient : sigma 1 number < 2*number := by omega
  have oddSigma : Odd (sigma 1 number) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp partnerOdd; have := Nat.even_iff.mp evenNumber; omega)
  obtain ⟨exponent,core,coreOdd,shape⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : number ≠ 0)
  have exponentPositive : 0 < exponent := by
    by_contra! zero
    have equality : number=core := by simpa [Nat.eq_zero_of_le_zero zero] using shape
    exact (Nat.not_even_iff_odd.mpr coreOdd) (equality ▸ evenNumber)
  have coreOddSum : Odd (sigma 1 core) := by
    rw [shape, isMultiplicative_sigma.map_mul_of_coprime (coreOdd.coprime_two_left.pow_left exponent)] at oddSigma
    exact (Nat.odd_mul.mp oddSigma).2
  obtain ⟨root,rootEq⟩ := odd_sigma_square core coreOdd coreOddSum
  have rootOdd : Odd root := (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp (rootEq ▸ coreOdd)
  have rootLarge : 1 < root := by
    by_contra! small
    have one : root=1 := by have := Nat.odd_iff.mp rootOdd; omega
    exact notPower exponent (by simpa only [rootEq,one,one_pow,mul_one] using shape)
  have cutoff : ∀ prime : ℕ, prime.Prime → prime ∣ root → 2^(exponent+1)-1 < prime := by
    intro prime primality divides
    apply large_core_primes exponent core coreOdd (shape ▸ deficient) prime primality
    rw [rootEq,pow_two]; exact dvd_mul_of_dvd_left divides _
  by_cases primePartner : partner.Prime
  · have next : sigma 1 partner=1+partner := by rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,Nat.sum_properDivisors_eq_one_iff_prime.mpr primePartner]
    have prev : partner=number-1 := by omega
    have coreShape : number=2^exponent*root^2 := by simpa only [rootEq] using shape
    have almost : sigma 1 number+1=2*number := by omega
    have notPrimePower : ∀ prime power : ℕ, prime.Prime → root ≠ prime^power := by
      intro prime power primality representation
      have powerPositive : 0 < power := by by_contra! zero; rw [Nat.eq_zero_of_le_zero zero,pow_zero] at representation; omega
      have oddPrime := (Nat.odd_pow_iff powerPositive.ne').mp (representation ▸ rootOdd)
      have single : number=2^exponent*prime^(power*2) := by rw [coreShape,representation,pow_mul]
      exact no_single_odd_prime exponent prime (power*2) primality oddPrime (by omega) (sigma_two exponent) (single ▸ almost)
    rcases Nat.even_or_odd exponent with ⟨half, split⟩ | ⟨half, split⟩
    · let full := 2^half*root
      have bigger : root ≤ full := by simpa [full] using Nat.mul_le_mul_right root (Nat.one_le_two_pow (n:=half))
      have high : 2 < full := by have := Nat.odd_iff.mp rootOdd; omega
      have sq : number=full^2 := by rw [coreShape,split,pow_add]; dsimp [full]; ring
      exact square_predecessor full high (by simpa only [prev,sq] using primePartner)
    · have twice : number=2^(2*half+1)*root^2 := by simpa only [split] using coreShape
      apply primeCase half root rootOdd rootLarge notPrimePower
      · simpa only [split,Nat.add_assoc] using cutoff
      · simpa only [prev,twice] using primePartner
      · rw [← twice]; omega
  · apply compositeCase exponent root exponentPositive rootOdd rootLarge cutoff
    all_goals rw [← rootEq,← shape]
    · exact partnerLarge
    · exact partnerOdd
    · exact primePartner
    · exact partnerSmall
    · exact equation

end OMA.R_oeis_a072868_R1_H2_R1
