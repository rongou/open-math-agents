import OMAReductions.R_mo_111422_R1

-- Credit: @ordinarybob

namespace OMA.R_mo_111422_R1_H1_R1

private theorem root_iff {modulus exponent : ℕ} :
    (2 : ZMod modulus)^exponent = 1 ↔ modulus ∣ 2^exponent-1 := by
  have bridge := ZMod.natCast_eq_natCast_iff (2^exponent) 1 modulus
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
    bridge.trans (Nat.ModEq.comm.trans (Nat.modEq_iff_dvd' Nat.one_le_two_pow))

theorem lift_at_divisor {prime period : ℕ} (primality : prime.Prime)
    (divides : period ∣ prime-1) (first : prime ∣ 2^period-1)
    (repeated : prime^2 ∣ 2^(prime-1)-1) : prime^2 ∣ 2^period-1 := by
  obtain ⟨multiplier, split⟩ := divides
  have predecessor : 0 < prime-1 := Nat.sub_pos_of_lt primality.one_lt
  have positiveMultiplier : 0 < multiplier := by
    by_contra unexpected
    rw [show multiplier = 0 by omega, Nat.mul_zero] at split
    omega
  have small : multiplier < prime :=
    (Nat.le_of_dvd predecessor ⟨period, split.trans (Nat.mul_comm _ _)⟩).trans_lt (by omega)
  let cofactor := ∑ index ∈ Finset.range multiplier, (2^period)^index
  have root := root_iff.mpr first
  have value : (cofactor : ZMod prime) = multiplier := by simp [cofactor, root]
  have coprime : Nat.Coprime prime cofactor := primality.coprime_iff_not_dvd.mpr (by
    intro dividesCofactor
    have zero := (ZMod.natCast_eq_zero_iff cofactor prime).mpr dividesCofactor
    rw [value] at zero
    exact small.not_ge (Nat.le_of_dvd positiveMultiplier ((ZMod.natCast_eq_zero_iff _ _).mp zero)))
  have product : cofactor * (2^period-1) = 2^(prime-1)-1 := by
    rw [split, pow_mul]; exact geom_sum_mul_of_one_le Nat.one_le_two_pow multiplier
  exact (coprime.pow_left 2).dvd_of_dvd_mul_left (product ▸ repeated)

theorem order_preserved {prime : ℕ} (primality : prime.Prime) (oddPrime : 2 < prime) :
    prime^2 ∣ 2^(prime-1)-1 ↔ orderOf (2 : ZMod (prime^2)) = orderOf (2 : ZMod prime) := by
  let _ : Fact prime.Prime := ⟨primality⟩
  have twoNonzero : (2 : ZMod prime) ≠ 0 := by
    intro zero
    have div : prime ∣ 2 := (ZMod.natCast_eq_zero_iff 2 prime).mp (by simpa using zero)
    exact oddPrime.not_ge (Nat.le_of_dvd (by decide) div)
  have periodDiv := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one twoNonzero)
  constructor
  · intro repeated
    apply Nat.dvd_antisymm
    · exact orderOf_dvd_of_pow_eq_one (root_iff.mpr (lift_at_divisor primality periodDiv
        (root_iff.mp (pow_orderOf_eq_one _)) repeated))
    · exact orderOf_dvd_of_pow_eq_one (root_iff.mpr ((dvd_pow_self prime (by decide : 2 ≠ 0)).trans
        (root_iff.mp (pow_orderOf_eq_one (2 : ZMod (prime^2))))))
  · intro same
    exact root_iff.mp (orderOf_dvd_iff_pow_eq_one.mp (same ▸ periodDiv))

theorem sophie_factor {exponent : ℕ} (large : 5 ≤ exponent) (classThree : exponent % 4 = 3)
    (prime : (2*exponent+1).Prime) : ¬ (2^exponent-1).Prime := by
  let modulus := 2*exponent+1
  let _ : Fact modulus.Prime := ⟨prime⟩
  have oddClass : modulus % 8 = 7 := by dsimp [modulus]; omega
  obtain ⟨squareRoot, square⟩ := (ZMod.exists_sq_eq_two_iff (p := modulus) (by dsimp [modulus]; omega)).mpr
    (Or.inr oddClass)
  have nonzero : squareRoot ≠ 0 := by
    intro zero
    have twoZero : (2 : ZMod modulus) = 0 := by simpa [zero] using square
    have divides : modulus ∣ 2 := (ZMod.natCast_eq_zero_iff 2 modulus).mp (by simpa using twoZero)
    have bound := Nat.le_of_dvd (by decide : 0 < 2) divides
    dsimp [modulus] at bound; omega
  have root : (2 : ZMod modulus)^exponent = 1 := calc
    _ = (squareRoot^2)^exponent := by rw [pow_two, square]
    _ = squareRoot^(modulus-1) := by rw [← pow_mul]; rfl
    _ = 1 := ZMod.pow_card_sub_one_eq_one nonzero
  have split : 2^exponent = 2^(exponent-2)*4 := by
    calc 2^exponent = 2^((exponent-2)+2) := by congr 1; omega
         _ = _ := by rw [pow_add]; norm_num
  have lower : exponent-2 < 2^(exponent-2) := Nat.lt_pow_self (by decide)
  intro mersenne
  have cases := (Nat.dvd_prime mersenne).mp (root_iff.mp root)
  dsimp [modulus] at cases; omega

private theorem large_index {prime index : ℕ} (large : 200000 < prime) (bound : prime^2 ≤ 2^index+1) :
    35 < index := by
  by_contra small
  have lower := Nat.pow_le_pow_left (show 200001 ≤ prime by omega) 2
  have upper := Nat.pow_le_pow_right (by decide : 0 < 2) (show index ≤ 35 by omega)
  norm_num at lower upper
  omega

def H1 : Prop := ∀ index prime : ℕ, 35 < index → Odd index → prime.Prime → 200000 < prime →
  2*index ∣ prime-1 → prime^2 ∣ 2^index-1 →
  (∀ earlier : ℕ, 0 < earlier → earlier < index → ¬ prime ∣ 2^earlier-1) →
  (prime % 4 = 3 → ¬ (2*prime+1).Prime) →
  ∃ factor : ℕ, 1 < factor ∧ factor < 2^prime-1 ∧ factor ∣ 2^prime-1

def H2 : Prop := ∀ index prime : ℕ, 35 < index → prime.Prime → 200000 < prime →
  2*index ∣ prime-1 → prime^2 ∣ 2^index+1 →
  (∀ earlier : ℕ, 0 < earlier → earlier < 2*index → ¬ prime ∣ 2^earlier-1) →
  (prime % 4 = 3 → ¬ (2*prime+1).Prime) →
  ∃ factor : ℕ, 1 < factor ∧ factor < 2^prime-1 ∧ factor ∣ 2^prime-1

theorem main : H1 → H2 → OMA.R_mo_111422_R1.H1 := by
  intro negative positive prime primality large repeated mersenne
  let _ : Fact prime.Prime := ⟨primality⟩
  let period := orderOf (2 : ZMod prime)
  have twoNonzero : (2 : ZMod prime) ≠ 0 := by
    intro zero
    have div : prime ∣ 2 := (ZMod.natCast_eq_zero_iff 2 prime).mp (by simpa using zero)
    have := Nat.le_of_dvd (by decide : 0 < 2) div
    omega
  have periodDiv : period ∣ prime-1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one twoNonzero)
  have periodPos := Nat.pos_of_dvd_of_pos periodDiv (Nat.sub_pos_of_lt primality.one_lt)
  have first : prime ∣ 2^period-1 := root_iff.mp (pow_orderOf_eq_one _)
  have twice := lift_at_divisor primality periodDiv first repeated
  have minimal (earlier : ℕ) (nonzero : 0 < earlier) (less : earlier < period) : ¬ prime ∣ 2^earlier-1 := by
    intro root
    exact less.not_ge (Nat.le_of_dvd nonzero (orderOf_dvd_of_pow_eq_one (root_iff.mpr root)))
  have noSophie (cls : prime % 4 = 3) (safe : (2*prime+1).Prime) : False :=
    sophie_factor (by omega) cls safe mersenne
  have impossible {factor : ℕ} (one : 1 < factor) (small : factor < 2^prime-1) (div : factor ∣ 2^prime-1) : False := by
    have alternatives := (Nat.dvd_prime mersenne).mp div
    omega
  by_cases evenPeriod : Even period
  · obtain ⟨index, double⟩ := even_iff_exists_two_mul.mp evenPeriod
    have indexPos : 0 < index := by omega
    have noPrior := minimal index indexPos (by omega)
    have prod : (2^index-1)*(2^index+1) = 2^period-1 := by
      rw [double, Nat.mul_comm 2 index, pow_mul]
      calc (2^index-1)*(2^index+1) = (2^index+1)*(2^index-1) := Nat.mul_comm _ _
           _ = _ := by simpa only [one_pow] using (sq_tsub_sq (2^index) (1:ℕ)).symm
    have signed := ((primality.coprime_iff_not_dvd.mpr noPrior).pow_left 2).dvd_of_dvd_mul_left (prod ▸ twice)
    have largeIndex := large_index large (Nat.le_of_dvd (by positivity) signed)
    obtain ⟨factor, one, small, div⟩ := positive index prime largeIndex primality large
      (double ▸ periodDiv) signed (double ▸ minimal) noSophie
    exact impossible one small div
  · have oddPeriod := Nat.not_even_iff_odd.mp evenPeriod
    obtain ⟨multiplier, split⟩ := periodDiv
    have evenProduct : Even (period*multiplier) := split ▸ primality.even_sub_one (by omega)
    obtain ⟨half, halfSpec⟩ := even_iff_exists_two_mul.mp ((Nat.even_mul.mp evenProduct).resolve_left evenPeriod)
    have twicePeriod : 2*period ∣ prime-1 := ⟨half, by rw [split, halfSpec]; ring⟩
    have bigPower : 1 < 2^period := one_lt_pow₀ (by decide) periodPos.ne'
    have low := Nat.le_of_dvd (Nat.sub_pos_of_lt bigPower) twice
    have largeIndex := large_index (index := period) large (by omega)
    obtain ⟨factor, one, small, div⟩ := negative period prime largeIndex oddPeriod primality large twicePeriod twice minimal noSophie
    exact impossible one small div

end OMA.R_mo_111422_R1_H1_R1
