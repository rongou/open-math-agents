import OMAReductions.R_oeis_a064708_R1

-- Credit: @ordinarybob

namespace OMA.R_oeis_a064708_R1_H2_R2

private theorem smooth_factor {value twos threes : ℕ} (divides : value ∣ 2^twos*3^threes) :
    ∃ left right : ℕ, value = 2^left*3^right := by
  obtain ⟨first, second, hfirst, hsecond, eq⟩ := exists_dvd_and_dvd_of_dvd_mul divides
  obtain ⟨left, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hfirst
  obtain ⟨right, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hsecond
  exact ⟨left, right, eq⟩

private theorem consecutive_smooth {value twos threes : ℕ} (first : value ∣ 2^twos*3^threes)
    (second : value+1 ∣ 2^twos*3^threes) : value ≤ 8 := by
  obtain ⟨left, right, eq⟩ := smooth_factor first
  obtain ⟨nextLeft, nextRight, nextEq⟩ := smooth_factor second
  have mulSix (j k : ℕ) : 2^(j+1)*3^(k+1) = 6*(2^j*3^k) := by rw [pow_succ, pow_succ]; ring
  have step : 2^(left+1)*3^(right+1)+6 = 2^(nextLeft+1)*3^(nextRight+1) := by
    rw [mulSix, mulSix, ← eq, ← nextEq]; ring
  have bound := OMA.R_oeis_a064708_R1.small_of_two_mult (by omega) (by omega) (by omega) (by omega) step
  rw [mulSix, ← eq] at bound; omega

private theorem small_cubic_factor {value twos threes : ℕ} (divides : value*(value+1)+1 ∣ 2^twos*3^threes) :
    value ≤ 1 := by
  let factor := value*(value+1)+1
  have evenProduct := (Nat.even_mul_succ_self value).two_dvd
  have oddFactor : ¬ 2 ∣ factor := by dsimp [factor]; omega
  have onlyThree : factor ∣ 3^threes := ((Nat.prime_two.coprime_iff_not_dvd.mpr oddFactor).pow_left twos).symm.dvd_of_dvd_mul_left divides
  obtain ⟨degree, _, power⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp onlyThree
  have modNine := Nat.mod_modEq value 9
  have same := (modNine.mul (modNine.add_right 1)).add_right 1
  have table : ∀ r ∈ Finset.range 9, (r*(r+1)+1)%9 ≠ 0 := by decide
  have wrong : ¬ 9 ∣ factor := fun hd => table _ (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
    (same.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  have degreeSmall : degree ≤ 1 := by
    by_contra large
    apply wrong; rw [power]; exact pow_dvd_pow 3 (show 2 ≤ degree by omega)
  have low := Nat.pow_le_pow_right (by decide : 0 < 3) degreeSmall
  dsimp [factor] at power
  nlinarith [Nat.zero_le value]

private theorem no_square_neighbour {base twos threes : ℕ} (hu : 5 ≤ twos) (hv : 5 ≤ threes)
    (near : base^2+1 = 2^twos*3^threes ∨ 2^twos*3^threes+1 = base^2) : False := by
  let smooth := 2^twos*3^threes
  have four : 4 ∣ smooth := (pow_dvd_pow 2 (show 2 ≤ twos by omega)).trans (dvd_mul_right _ _)
  have lower : 7776 ≤ smooth := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hu) (Nat.pow_le_pow_right (by decide : 0 < 3) hv)
  rcases near with plus | minus
  · have zero : (smooth : ZMod 4) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr four
    have eq := congrArg (fun n : ℕ => (n : ZMod 4)) (show base^2+1 = smooth from plus)
    have bad : (base : ZMod 4)^2+1 = 0 := by simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, zero] using eq
    exact (by decide : ∀ r : ZMod 4, r^2+1 ≠ 0) _ bad
  · change smooth+1 = base^2 at minus
    have oddBase : Odd base := Nat.not_even_iff_odd.mp (by
      intro evenBase
      have evenSquare := evenBase.two_dvd.trans (dvd_pow_self base (by decide : 2 ≠ 0))
      omega)
    obtain ⟨half, spec⟩ := oddBase
    have product : smooth = 4*half*(half+1) := by nlinarith [minus, spec]
    have first : half ∣ smooth := ⟨4*(half+1), by rw [product]; ring⟩
    have second : half+1 ∣ smooth := ⟨4*half, by rw [product]; ring⟩
    have high := consecutive_smooth first second
    have limit : smooth ≤ 288 := product ▸ Nat.mul_le_mul (Nat.mul_le_mul_left 4 high) (Nat.succ_le_succ high)
    omega

private theorem no_cube_neighbour {base twos threes : ℕ} (hu : 5 ≤ twos) (hv : 5 ≤ threes)
    (near : base^3+1 = 2^twos*3^threes ∨ 2^twos*3^threes+1 = base^3) : False := by
  let smooth := 2^twos*3^threes
  have lower : 7776 ≤ smooth := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hu) (Nat.pow_le_pow_right (by decide : 0 < 3) hv)
  cases base with
  | zero => change 0^3+1 = smooth ∨ smooth+1 = 0^3 at near; omega
  | succ prev =>
    rcases near with plus | minus
    · change (prev+1)^3+1 = smooth at plus
      have factor : prev*(prev+1)+1 ∣ smooth := ⟨prev+2, by rw [← plus]; ring⟩
      have bound := small_cubic_factor factor
      have upper := Nat.pow_le_pow_left (show prev+1 ≤ 2 by omega) 3
      omega
    · change smooth+1 = (prev+1)^3 at minus
      have factor : (prev+1)*(prev+1+1)+1 ∣ smooth := ⟨prev, by nlinarith [minus]⟩
      have bound := small_cubic_factor factor
      have upper := Nat.pow_le_pow_left bound 3
      omega

private theorem no_larger_power {base exponent twos threes : ℕ} (baseLarge : 1 < base)
    (prime : exponent.Prime) (degree : 3 < exponent) (hu : 5 ≤ twos) (hv : 5 ≤ threes)
    (near : base^exponent+1 = 2^twos*3^threes ∨ 2^twos*3^threes+1 = base^exponent) : False := by
  let modulus := 2^twos*3^threes
  let elt := (base : ZMod modulus)^2
  have zero : (modulus : ZMod modulus) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr dvd_rfl
  have root : elt^exponent = 1 := by
    dsimp only [elt]; rw [← pow_mul, Nat.mul_comm 2 exponent, pow_mul]
    rcases near with plus | minus
    · have eq := congrArg (fun n : ℕ => (n : ZMod modulus)) (show base^exponent+1 = modulus from plus)
      have signed : (base : ZMod modulus)^exponent = -1 := eq_neg_iff_add_eq_zero.mpr (by
        simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, zero] using eq)
      simp [signed]
    · have eq := congrArg (fun n : ℕ => (n : ZMod modulus)) (show modulus+1 = base^exponent from minus)
      have signed : (base : ZMod modulus)^exponent = 1 := by simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, zero, zero_add] using eq.symm
      simp [signed]
  have finite := isOfFinOrder_iff_pow_eq_one.mpr ⟨exponent, prime.pos, root⟩
  have euler : elt^modulus.totient = 1 := by
    exact (show (finite.unit : ZMod modulus)^modulus.totient = 1 by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
        congrArg (fun unit : (ZMod modulus)ˣ => (unit : ZMod modulus)) (ZMod.pow_totient finite.unit))
  have phi : modulus.totient = 2^twos*3^(threes-1) := by
    obtain ⟨left, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show twos ≠ 0 by omega)
    obtain ⟨right, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show threes ≠ 0 by omega)
    rw [show modulus = 2^(left+1)*3^(right+1) by rfl, Nat.totient_mul (((by decide : Nat.Coprime 2 3).pow_left _).pow_right _),
      Nat.totient_prime_pow_succ Nat.prime_two, Nat.totient_prime_pow_succ Nat.prime_three, pow_succ 2]
    simp; ring
  rcases (Nat.dvd_prime prime).mp (orderOf_dvd_of_pow_eq_one root) with trivial | full
  · have eq : ((base^2 : ℕ) : ZMod modulus) = (1 : ℕ) := by simpa [elt] using orderOf_eq_one_iff.mp trivial
    have div := (Nat.modEq_iff_dvd' (Nat.one_le_pow 2 base (by omega))).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq).symm
    have pos : 0 < base^2-1 := Nat.sub_pos_of_lt (one_lt_pow₀ baseLarge (by decide))
    have upper := Nat.le_of_dvd pos div
    have growth := Nat.pow_lt_pow_of_lt baseLarge (show 2 < exponent by omega)
    change base^exponent+1 = modulus ∨ modulus+1 = base^exponent at near; omega
  · have div := orderOf_dvd_of_pow_eq_one euler
    rw [full, phi] at div
    exact OMA.R_oeis_a064708_R1.not_dvd_23 prime (by omega) (by omega) _ _ div

theorem smooth_neighbour_prime {value twos threes : ℕ} (hu : 5 ≤ twos) (hv : 5 ≤ threes)
    (near : value+1 = 2^twos*3^threes ∨ 2^twos*3^threes+1 = value)
    (power : IsPrimePow value) : value.Prime := by
  obtain ⟨base, degree, prime, positive, rfl⟩ := (isPrimePow_nat_iff _).mp power
  by_cases one : degree = 1
  · simpa [one] using prime
  obtain ⟨exponent, exponentPrime, factor⟩ := Nat.exists_prime_and_dvd one
  obtain ⟨multiple, split⟩ := factor
  have nonzero : multiple ≠ 0 := by rintro rfl; simp at split; omega
  rw [split, Nat.mul_comm exponent multiple, pow_mul] at near
  by_cases two : exponent = 2
  · subst exponent; exact (no_square_neighbour hu hv near).elim
  by_cases three : exponent = 3
  · subst exponent; exact (no_cube_neighbour hu hv near).elim
  have low := exponentPrime.two_le
  exact (no_larger_power (one_lt_pow₀ prime.one_lt nonzero) exponentPrime (by omega) hu hv near).elim

private theorem part_is_prime {twos threes divisor exponent value : ℕ} (hu : 5 ≤ twos) (hv : 5 ≤ threes)
    (near : value+1 = 2^twos*3^threes ∨ 2^twos*3^threes+1 = value)
    (base : divisor = 2 ∨ divisor = 3) (positive : 0 < exponent)
    (twoFactors : (divisor^exponent*value).primeFactors.card = 2) : value.Prime := by
  have excludes : ¬ divisor ∣ value := by
    have a : 2 ∣ 2^twos*3^threes := (dvd_pow_self 2 (show twos ≠ 0 by omega)).trans (dvd_mul_right _ _)
    have b : 3 ∣ 2^twos*3^threes := (dvd_pow_self 3 (show threes ≠ 0 by omega)).trans (dvd_mul_left _ _)
    rcases base with rfl|rfl <;> omega
  have valueNz : value ≠ 0 := by rintro rfl; exact excludes (dvd_zero _)
  have prime : divisor.Prime := by rcases base with rfl|rfl <;> decide
  have absent : divisor ∉ value.primeFactors := fun h => excludes (Nat.dvd_of_mem_primeFactors h)
  rw [Nat.primeFactors_mul (pow_ne_zero _ prime.ne_zero) valueNz, Nat.primeFactors_prime_pow positive.ne' prime,
    Finset.singleton_union, Finset.card_insert_of_notMem absent] at twoFactors
  exact smooth_neighbour_prime hu hv near (isPrimePow_iff_card_primeFactors_eq_one.mpr (by omega))

private theorem peel {base degree cut : ℕ} (le : cut ≤ degree) : base^degree = base^cut*base^(degree-cut) := by
  rw [← pow_add]; congr 1; omega

theorem five_primes {twos threes : ℕ} (hu : 7 ≤ twos) (hv : 7 ≤ threes)
    (window : ∀ index < 9, (2^twos*3^threes-5+index).primeFactors.card = 2) :
    (2^(twos-2)*3^threes-1).Prime ∧ (2^(twos-1)*3^threes-1).Prime ∧
    (2^twos*3^(threes-1)-1).Prime ∧ (2^(twos-1)*3^threes+1).Prime ∧ (2^twos*3^(threes-1)+1).Prime := by
  let center := 2^twos*3^threes
  let quarter := 2^(twos-2)*3^threes
  let half := 2^(twos-1)*3^threes
  let third := 2^twos*3^(threes-1)
  have cq : center = 4*quarter := by dsimp [center,quarter]; rw [peel (base:=2) (show 2 ≤ twos by omega)]; ring
  have ch : center = 2*half := by dsimp [center,half]; rw [peel (base:=2) (show 1 ≤ twos by omega)]; ring
  have ct : center = 3*third := by dsimp [center,third]; rw [peel (base:=3) (show 1 ≤ threes by omega)]; ring
  have qp : 0 < quarter := by dsimp [quarter]; positivity
  have hp : 0 < half := by dsimp [half]; positivity
  have tp : 0 < third := by dsimp [third]; positivity
  have high : 7776 ≤ center := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ twos by omega))
    (Nat.pow_le_pow_right (by decide : 0 < 3) (show 5 ≤ threes by omega))
  change ∀ index < 9, (center-5+index).primeFactors.card = 2 at window
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply part_is_prime (twos:=twos-2) (threes:=threes) (divisor:=2) (exponent:=2) (by omega) (by omega)
      (Or.inl (show quarter-1+1=quarter by omega)) (Or.inl rfl) (by decide)
    rw [show 2^2*(quarter-1)=center-5+1 by omega]; exact window 1 (by decide)
  · apply part_is_prime (twos:=twos-1) (threes:=threes) (divisor:=2) (exponent:=1) (by omega) (by omega)
      (Or.inl (show half-1+1=half by omega)) (Or.inl rfl) (by decide)
    rw [show 2^1*(half-1)=center-5+3 by omega]; exact window 3 (by decide)
  · apply part_is_prime (twos:=twos) (threes:=threes-1) (divisor:=3) (exponent:=1) (by omega) (by omega)
      (Or.inl (show third-1+1=third by omega)) (Or.inr rfl) (by decide)
    rw [show 3^1*(third-1)=center-5+2 by omega]; exact window 2 (by decide)
  · apply part_is_prime (twos:=twos-1) (threes:=threes) (divisor:=2) (exponent:=1) (by omega) (by omega)
      (Or.inr (show half+1=half+1 from rfl)) (Or.inl rfl) (by decide)
    rw [show 2^1*(half+1)=center-5+7 by omega]; exact window 7 (by decide)
  · apply part_is_prime (twos:=twos) (threes:=threes-1) (divisor:=3) (exponent:=1) (by omega) (by omega)
      (Or.inr (show third+1=third+1 from rfl)) (Or.inr rfl) (by decide)
    rw [show 3^1*(third+1)=center-5+8 by omega]; exact window 8 (by decide)

set_option maxRecDepth 4096 in
theorem surviving_classes {twos threes : ℕ} (firstClass : twos%12=7) (secondClass : threes%12=7)
    (window : ∀ index < 9, (2^twos*3^threes-5+index).primeFactors.card = 2) :
    (twos%60, threes%60) ∈ ({(7,31),(7,55),(19,31),(31,31),(31,43),(43,7),(55,19),(55,43),(55,55)} : Finset (ℕ × ℕ)) := by
  let choices : Finset ℕ := {7,19,31,43,55}
  let survivors : Finset (ℕ × ℕ) := {(7,31),(7,55),(19,31),(31,31),(31,43),(43,7),(55,19),(55,43),(55,55)}
  have table : ∀ a ∈ choices, ∀ b ∈ choices, (a,b) ∈ survivors ∨
      ∃ p ∈ ({11,31,61}:Finset ℕ), ∃ j ∈ ({1,2,3,7,8}:Finset ℕ), p ∣ 2^a*3^b-5+j := by
    unfold choices survivors; decide +kernel
  have residue (n : ℕ) (cls : n%12=7) : n%60 ∈ choices := by
    have sub : n%60%12 = 7 := (Nat.mod_mod_of_dvd n (by decide : 12 ∣ 60)).trans cls
    have bound := Nat.mod_lt n (by decide : 0 < 60)
    simp only [choices, Finset.mem_insert, Finset.mem_singleton]; omega
  rcases table _ (residue _ firstClass) _ (residue _ secondClass) with allowed | ⟨prime, smallPrime, index, slot, div⟩
  · exact allowed
  exfalso
  have facts : prime.Prime ∧ 4 < prime ∧ prime ≤ 61 ∧ 2^60%prime=1 ∧ 3^60%prime=1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at smallPrime
    rcases smallPrime with rfl|rfl|rfl <;> decide
  let center := 2^twos*3^threes
  let reduced := 2^(twos%60)*3^(threes%60)
  let quarter := 2^(twos-2)*3^threes
  let half := 2^(twos-1)*3^threes
  let third := 2^twos*3^(threes-1)
  have hu : 7 ≤ twos := by omega
  have hv : 7 ≤ threes := by omega
  have cq : center = 4*quarter := by dsimp [center,quarter]; rw [peel (base:=2) (show 2 ≤ twos by omega)]; ring
  have ch : center = 2*half := by dsimp [center,half]; rw [peel (base:=2) (show 1 ≤ twos by omega)]; ring
  have ct : center = 3*third := by dsimp [center,third]; rw [peel (base:=3) (show 1 ≤ threes by omega)]; ring
  have high : 279936 ≤ center := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hu) (Nat.pow_le_pow_right (by decide : 0 < 3) hv)
  have residueLow (n : ℕ) (cls : n%12=7) : 7 ≤ n%60 := by
    have sub : n%60%12 = 7 := (Nat.mod_mod_of_dvd n (by decide : 12 ∣ 60)).trans cls; omega
  have reducedHigh : 279936 ≤ reduced := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (residueLow _ firstClass))
    (Nat.pow_le_pow_right (by decide : 0 < 3) (residueLow _ secondClass))
  have twoEq : 2^twos ≡ 2^(twos%60) [MOD prime] := OMA.R_oeis_a064708_R1.pow_mod_period _ _ _ _ facts.2.2.2.1
  have threeEq : 3^threes ≡ 3^(threes%60) [MOD prime] := OMA.R_oeis_a064708_R1.pow_mod_period _ _ _ _ facts.2.2.2.2
  have same : center ≡ reduced [MOD prime] := twoEq.mul threeEq
  have shifted : center-5+index ≡ reduced-5+index [MOD prime] := (same.sub (by omega) (by omega) (Nat.ModEq.refl 5)).add_right index
  have full : prime ∣ center-5+index := (shifted.dvd_iff dvd_rfl).mpr div
  obtain ⟨q, hm, tm, hp, tp⟩ := five_primes hu hv window
  have exclude (scale val : ℕ) (scaleLow : 0 < scale) (scaleHigh : scale ≤ 4) (size : 61 < val) (primality : val.Prime) : ¬ prime ∣ scale*val := by
    intro hd
    rcases facts.1.dvd_mul.mp hd with hs | hv
    · have low := Nat.le_of_dvd scaleLow hs; omega
    · have eq := (Nat.prime_dvd_prime_iff_eq facts.1 primality).mp hv; omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at slot
  rcases slot with rfl|rfl|rfl|rfl|rfl
  · exact exclude 4 (quarter-1) (by decide) (by decide) (by omega) q (by rwa [show 4*(quarter-1)=center-5+1 by omega])
  · exact exclude 3 (third-1) (by decide) (by decide) (by omega) tm (by rwa [show 3*(third-1)=center-5+2 by omega])
  · exact exclude 2 (half-1) (by decide) (by decide) (by omega) hm (by rwa [show 2*(half-1)=center-5+3 by omega])
  · exact exclude 2 (half+1) (by decide) (by decide) (by omega) hp (by rwa [show 2*(half+1)=center-5+7 by omega])
  · exact exclude 3 (third+1) (by decide) (by decide) (by omega) tp (by rwa [show 3*(third+1)=center-5+8 by omega])

private theorem inherit_power_divisor {base small large : ℕ} (positive : 0 < base) (divides : small ∣ large) :
    base^small-1 ∣ base^large-1 := by
  obtain ⟨multiple, rfl⟩ := divides
  have eq : 1 ≡ base^small [MOD base^small-1] := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ positive)).mpr dvd_rfl
  have next := eq.pow multiple
  rw [one_pow, ← pow_mul] at next
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ positive)).mp next

private theorem new_factor {base degree : ℕ} (baseLarge : 1 < base) (prime : degree.Prime) (different : ¬ degree ∣ base-1) :
    ∃ factor : ℕ, factor.Prime ∧ factor ∣ base^degree-1 ∧ ¬ factor ∣ base-1 := by
  let series := ∑ index ∈ Finset.range degree, base^index
  have bound : base^1 ≤ series := Finset.single_le_sum (fun i _ => Nat.zero_le (base^i)) (Finset.mem_range.mpr prime.one_lt)
  rw [pow_one] at bound
  obtain ⟨factor, primality, divides⟩ := Nat.exists_prime_and_dvd (show series ≠ 1 by omega)
  have product : series*(base-1) = base^degree-1 := geom_sum_mul_of_one_le baseLarge.le degree
  refine ⟨factor, primality, product ▸ divides.trans (dvd_mul_right _ _), ?_⟩
  intro old
  have congruence := ((Nat.modEq_iff_dvd' baseLarge.le).mpr old).symm
  have unit : (base : ZMod factor) = 1 := by simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr congruence
  have residue : (series : ZMod factor) = degree := by simp [series, unit]
  have zero := (ZMod.natCast_eq_zero_iff series factor).mpr divides
  rw [residue] at zero
  have equal := (Nat.prime_dvd_prime_iff_eq primality prime).mp ((ZMod.natCast_eq_zero_iff _ _).mp zero)
  exact different (equal ▸ old)

private theorem no_smaller_prime {small large : ℕ} (primality : small.Prime) (higher : large.Prime)
    (bound : 5 < small) (ordered : small ≤ large) : ¬ small ∣ 6^large-1 := by
  let _ : Fact small.Prime := ⟨primality⟩
  intro div
  have nonzero : (6 : ZMod small) ≠ 0 := by
    intro zero
    have d : small ∣ 6 := (ZMod.natCast_eq_zero_iff 6 small).mp (by simpa using zero)
    rcases (show small ∣ 2*3 from d) |> primality.dvd_mul.mp with d|d
    · have := Nat.le_of_dvd (by decide : 0 < 2) d; omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) d; omega
  have root : (6 : ZMod small)^large = 1 := by
    have modEq := ((Nat.modEq_iff_dvd' (Nat.one_le_pow large 6 (by decide))).mpr div).symm
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr modEq
  have order := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nonzero)
  rcases (Nat.dvd_prime higher).mp (orderOf_dvd_of_pow_eq_one root) with trivial | full
  · have eq : ((6:ℕ):ZMod small) = (1:ℕ) := by simpa using orderOf_eq_one_iff.mp trivial
    have d : small ∣ 5 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 6)).mp ((ZMod.natCast_eq_natCast_iff 6 1 small).mp eq).symm
    exact bound.not_ge (Nat.le_of_dvd (by decide) d)
  · rw [full] at order
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt primality.one_lt) order; omega

theorem diagonal_prime {exponent : ℕ} (cls : exponent%60=31) (count : (6^exponent-1).primeFactors.card=2) : exponent.Prime := by
  by_contra composite
  obtain ⟨left, divides, notOne, proper⟩ := Nat.exists_dvd_of_not_prime (show 2 ≤ exponent by omega) composite
  obtain ⟨right, eq⟩ := divides
  have nontrivial : right ≠ 1 := by rintro rfl; simp_all
  obtain ⟨first, primeFirst, df⟩ := Nat.exists_prime_and_dvd notOne
  obtain ⟨second, primeSecond, ds⟩ := Nat.exists_prime_and_dvd nontrivial
  have both : first*second ∣ exponent := eq ▸ Nat.mul_dvd_mul df ds
  have noTiny {p : ℕ} (hp : p.Prime) (hd : p ∣ exponent) : 5 < p := by
    by_contra large
    have bound : p ≤ 5 := by omega
    interval_cases p <;> norm_num at hp <;> omega
  have layers {small large : ℕ} (primality : small.Prime) (higher : large.Prime) (ordered : small ≤ large) (sub : large*small ∣ exponent) : False := by
    have low := noTiny primality ((dvd_mul_left small large).trans sub)
    have five : 5 ∣ 6^large-1 := by simpa using inherit_power_divisor (base:=6) (small:=1) (by decide) (one_dvd large)
    obtain ⟨factor, hp, oneDiv, notFive⟩ := new_factor (base:=6) (by decide) higher (by
      intro h; have hle := Nat.le_of_dvd (by decide : 0 < 6-1) h; omega)
    obtain ⟨last, hlast, bigDiv, newOne⟩ := new_factor (base:=6^large) (one_lt_pow₀ (by decide) higher.ne_zero) primality
      (no_smaller_prime primality higher low ordered)
    rw [← pow_mul] at bigDiv
    have middle : 6^large-1 ∣ 6^exponent-1 := inherit_power_divisor (by decide) ((dvd_mul_right large small).trans sub)
    have endDiv := inherit_power_divisor (base:=6) (by decide) sub
    have ne5 : factor ≠ 5 := fun h => notFive (h ▸ (by decide : 5 ∣ 6-1))
    have neLast5 : last ≠ 5 := fun h => newOne (h ▸ five)
    have distinct : last ≠ factor := fun h => newOne (h ▸ oneDiv)
    have nonzero : 6^exponent-1 ≠ 0 := (Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (show exponent ≠ 0 by omega))).ne'
    have subset : ({5,factor,last} : Finset ℕ) ⊆ (6^exponent-1).primeFactors := by
      intro value mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at mem
      rcases mem with rfl|rfl|rfl
      · exact Nat.mem_primeFactors.mpr ⟨by decide, five.trans middle, nonzero⟩
      · exact Nat.mem_primeFactors.mpr ⟨hp, oneDiv.trans middle, nonzero⟩
      · exact Nat.mem_primeFactors.mpr ⟨hlast, bigDiv.trans endDiv, nonzero⟩
    have size : ({5,factor,last} : Finset ℕ).card = 3 := by simp [ne5.symm, neLast5.symm, distinct.symm]
    have bound := Finset.card_le_card subset; omega
  by_cases ordered : first ≤ second
  · exact layers primeFirst primeSecond ordered (Nat.mul_comm first second ▸ both)
  · exact layers primeSecond primeFirst (by omega) both

theorem diagonal_not_fifty_five {exponent : ℕ} (cls : exponent%60=55) : (6^exponent+1).primeFactors.card ≠ 2 := by
  let index := 12*(exponent/60)+11
  have decomposition : exponent=5*index := by dsimp [index]; omega
  have oddIndex : Odd index := ⟨6*(exponent/60)+5, by dsimp [index]; omega⟩
  have div : 7777 ∣ 6^exponent+1 := by
    rw [show (7777:ℕ)=6^5+1 by decide, decomposition, pow_mul]; simpa only [one_pow] using oddIndex.nat_add_dvd_pow_add_pow (x:=6^5) (y:=1)
  have bound := Finset.card_le_card (Nat.primeFactors_mono div (by positivity))
  have count : (7777:ℕ).primeFactors.card=3 := by
    rw [show (7777:ℕ)=7*(11*101) by decide, Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_mul (by decide) (by decide),
      (by decide : Nat.Prime 7).primeFactors, (by decide : Nat.Prime 11).primeFactors, (by decide : Nat.Prime 101).primeFactors]
    decide
  omega

def H1 : Prop := ∀ exponent : ℕ, exponent.Prime → exponent%60=31 →
  (2^(exponent-2)*3^exponent-1).Prime → (2^(exponent-1)*3^exponent-1).Prime → (2^exponent*3^(exponent-1)-1).Prime →
  (2^(exponent-1)*3^exponent+1).Prime → (2^exponent*3^(exponent-1)+1).Prime →
  (6^exponent-5).primeFactors.card ≠ 2 ∨ (6^exponent-1).primeFactors.card ≠ 2 ∨ (6^exponent+1).primeFactors.card ≠ 2

def H2 : Prop := ∀ twos threes : ℕ, twos ≠ threes → twos % 12 = 7 → threes % 12 = 7 →
  (twos%60, threes%60) ∈ ({(7,31),(7,55),(19,31),(31,31),(31,43),(43,7),(55,19),(55,43),(55,55)} : Finset (ℕ × ℕ)) →
  (2^(twos-2)*3^threes-1).Prime → (2^(twos-1)*3^threes-1).Prime → (2^twos*3^(threes-1)-1).Prime →
  (2^(twos-1)*3^threes+1).Prime → (2^twos*3^(threes-1)+1).Prime →
  let center := 2^twos*3^threes
  (center-5).primeFactors.card ≠ 2 ∨ (center-1).primeFactors.card ≠ 2 ∨ (center+1).primeFactors.card ≠ 2

theorem main : H1 → H2 → OMA.R_oeis_a064708_R1.H2 := by
  intro diagonal offDiagonal twos threes firstClass secondClass window
  have hu : 7 ≤ twos := by omega
  have hv : 7 ≤ threes := by omega
  have allowed := surviving_classes firstClass secondClass window
  obtain ⟨quarter, halfMinus, thirdMinus, halfPlus, thirdPlus⟩ := five_primes hu hv window
  let center := 2^twos*3^threes
  have low : 5 ≤ center := (show 5 ≤ 2^7*3^7 by decide).trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) hu) (Nat.pow_le_pow_right (by decide) hv))
  change ∀ index < 9, (center-5+index).primeFactors.card = 2 at window
  have left := window 0 (by decide)
  have middle := window 4 (by decide)
  have right := window 6 (by decide)
  rw [Nat.add_zero] at left
  rw [show center-5+4=center-1 by omega] at middle
  rw [show center-5+6=center+1 by omega] at right
  have contradiction : (center-5).primeFactors.card ≠ 2 ∨ (center-1).primeFactors.card ≠ 2 ∨ (center+1).primeFactors.card ≠ 2 := by
    by_cases equal : twos = threes
    · subst threes
      have eq : center = 6^twos := by dsimp [center]; rw [← mul_pow]; rfl
      have bound : twos%60=31 ∨ twos%60=55 := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at allowed; omega
      rw [eq] at middle right ⊢
      rcases bound with thirtyOne | fiftyFive
      · exact diagonal twos (diagonal_prime thirtyOne middle) thirtyOne quarter halfMinus thirdMinus halfPlus thirdPlus
      · exact Or.inr (Or.inr (diagonal_not_fifty_five fiftyFive))
    · exact offDiagonal twos threes equal firstClass secondClass allowed quarter halfMinus thirdMinus halfPlus thirdPlus
  rcases contradiction with fail | fail | fail
  · exact fail left
  · exact fail middle
  · exact fail right

end OMA.R_oeis_a064708_R1_H2_R2
