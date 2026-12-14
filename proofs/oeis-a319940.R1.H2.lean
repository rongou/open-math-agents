import OMAReductions.R_oeis_a319940_R1

namespace A319940Even

private theorem positive_binary_digit_sum {n : ℕ} (hn : 0 < n) :
    0 < (Nat.digits 2 n).sum := by
  have hn' : n ≠ 0 := Nat.ne_of_gt hn
  have hnonempty : Nat.digits 2 n ≠ [] :=
    Nat.digits_ne_nil_iff_ne_zero.mpr hn'
  exact List.sum_pos_iff_exists_pos_nat.mpr
    ⟨_, List.getLast_mem hnonempty, Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 2 hn')⟩

theorem power_of_two_of_digit_sum_one {n : ℕ} (h : (Nat.digits 2 n).sum = 1) :
    ∃ j : ℕ, n = 2 ^ j := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn : 0 < n := by
      by_contra! hnot
      have hz : n = 0 := Nat.eq_zero_of_le_zero hnot
      simp [hz] at h
    have hdiv : n / 2 < n := Nat.div_lt_self hn (by decide)
    rw [Nat.digits_def' (by decide : 1 < (2 : ℕ)) hn, List.sum_cons] at h
    by_cases hm : n % 2 = 0
    · have htail : (Nat.digits 2 (n / 2)).sum = 1 := by omega
      obtain ⟨j, hj⟩ := ih (n / 2) hdiv htail
      refine ⟨j + 1, ?_⟩
      rw [pow_succ, ← hj]
      omega
    · have hz : n / 2 = 0 := by
        by_contra hq
        have hpositive := positive_binary_digit_sum (Nat.pos_of_ne_zero hq)
        omega
      refine ⟨0, ?_⟩
      simp only [pow_zero]
      omega

local instance EvenParityArithmeticPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem factorial_two_valuation_lt {k : ℕ} (hk : 0 < k) :
    padicValNat 2 k.factorial < k :=
  padicValNat_factorial_lt_of_ne_zero 2 (Nat.ne_of_gt hk)

theorem power_of_two_of_factorial_valuation {k : ℕ} (hk : 0 < k)
    (h : padicValNat 2 k.factorial = k - 1) : ∃ j : ℕ, k = 2 ^ j := by
  apply power_of_two_of_digit_sum_one
  have hleg := sub_one_mul_padicValNat_factorial (p := 2) k
  change 1 * padicValNat 2 k.factorial = k - (Nat.digits 2 k).sum at hleg
  have hpositive := positive_binary_digit_sum hk
  have hsum_le : (Nat.digits 2 k).sum ≤ k := Nat.digit_sum_le 2 k
  omega

theorem factorial_valuation_lt_of_two_le {k v : ℕ} (hk : 1 < k) (hv : 2 ≤ v) :
    padicValNat 2 k.factorial < (k - 1) * v := by
  have hkk : k ≤ (k - 1) * 2 := by omega
  have hvv : (k - 1) * 2 ≤ (k - 1) * v := Nat.mul_le_mul_left (k - 1) hv
  exact (factorial_two_valuation_lt (by omega : 0 < k)).trans_le (hkk.trans hvv)

/-!
For the even induction step, set E = exp(-n A) and F = (1 - nX)^n. The nonconstant
coefficients of F are multiples of n², including the linear coefficient -n². The same
holds for F⁻¹ - 1 by the unit identity. Therefore after dividing the defining
coefficient by n and reducing modulo 2 in the 2-adic integers, only (E - 1)/n matters.

The k-th power term in (E - 1)/n has weight (±1) n^(k-1)/k!. The lemmas below show
that this weight is integral at 2; for k ≥ 2 it can survive reduction only when
k is a power of two and n has exactly one factor of 2. Over F₂ the Frobenius then
replaces A^k by A(X^k). The only possible k ≥ 2 dividing this n is 2. Its contribution
is the earlier coefficient a(n/2), which is even by the induction hypothesis because
n > 2 and n/2 is odd. The surviving linear term gives the desired parity of a(n).
-/

theorem exp_weight_valuation {n k : ℕ} (hn : 0 < n) :
    padicValRat 2 ((n : ℚ) ^ (k - 1) / (k.factorial : ℚ)) =
      ((k - 1 : ℕ) : ℤ) * (padicValNat 2 n : ℤ) -
        (padicValNat 2 k.factorial : ℤ) := by
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hkq : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [padicValRat.div (pow_ne_zero _ hnq) hkq, padicValRat.pow,
    padicValRat.of_nat, padicValRat.of_nat]

theorem exp_weight_integral_at_two {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hv : 0 < padicValNat 2 n) :
    0 ≤ padicValRat 2 ((n : ℚ) ^ (k - 1) / (k.factorial : ℚ)) := by
  rw [exp_weight_valuation hn]
  have hfirst : padicValNat 2 k.factorial ≤ k - 1 := by
    have := factorial_two_valuation_lt hk
    omega
  have hsecond : k - 1 ≤ (k - 1) * padicValNat 2 n := by
    simpa only [mul_one] using Nat.mul_le_mul_left (k - 1) (show 1 ≤ padicValNat 2 n by omega)
  have hc : (padicValNat 2 k.factorial : ℤ) ≤
      ((k - 1 : ℕ) : ℤ) * (padicValNat 2 n : ℤ) := by
    exact_mod_cast hfirst.trans hsecond
  omega

theorem exp_weight_nonzero_mod_two_only_at_powers {n k : ℕ} (hn : 0 < n) (hk : 1 < k)
    (hv : 0 < padicValNat 2 n)
    (h : padicValRat 2 ((n : ℚ) ^ (k - 1) / (k.factorial : ℚ)) = 0) :
    padicValNat 2 n = 1 ∧ ∃ j : ℕ, k = 2 ^ j := by
  rw [exp_weight_valuation hn] at h
  have heq : padicValNat 2 k.factorial = (k - 1) * padicValNat 2 n := by
    exact_mod_cast (show (padicValNat 2 k.factorial : ℤ) =
      ((k - 1 : ℕ) : ℤ) * (padicValNat 2 n : ℤ) by omega)
  have hvone : padicValNat 2 n = 1 := by
    by_contra hvn
    have hlt := factorial_valuation_lt_of_two_le hk (show 2 ≤ padicValNat 2 n by omega)
    rw [heq] at hlt
    exact (lt_irrefl _ hlt)
  refine ⟨hvone, power_of_two_of_factorial_valuation (by omega : 0 < k) ?_⟩
  simpa only [hvone, mul_one] using heq


theorem valuation_two_positive_of_even {n : ℕ} (hn : 0 < n) (he : Even n) :
    0 < padicValNat 2 n := by
  have hd : (2 : ℕ) ^ 1 ∣ n := by simpa using even_iff_two_dvd.mp he
  exact (padicValNat_dvd_iff_le (p := 2) (Nat.ne_of_gt hn)).mp hd

theorem mod_four_eq_two_of_even_valuation_one {n : ℕ}
    (hn : 0 < n) (he : Even n) (hval : padicValNat 2 n = 1) : n % 4 = 2 := by
  have hnot := pow_succ_padicValNat_not_dvd (p := 2) (Nat.ne_of_gt hn)
  have h4 : ¬ (4 : ℕ) ∣ n := by simpa [hval] using hnot
  have h2 : (2 : ℕ) ∣ n := even_iff_two_dvd.mp he
  omega


end A319940Even

namespace A319940Even

local instance EvenParityFrobeniusPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem iterate_frobenius_two_eq_id (r : ℕ) :
    iterateFrobenius (ZMod 2) 2 r = RingHom.id _ := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp [iterateFrobenius_add, iterateFrobenius_one, ih, ZMod.frobenius_zmod]

theorem coeff_two_power (A : PowerSeries (ZMod 2)) (r n : ℕ) :
    PowerSeries.coeff n (A ^ 2 ^ r) =
      if 2 ^ r ∣ n then PowerSeries.coeff (n / 2 ^ r) A else 0 := by
  have ht : (2 : ℕ) ^ r ≠ 0 := pow_ne_zero r (by decide)
  have he : PowerSeries.expand (2 ^ r) ht A = A ^ 2 ^ r := by
    change MvPowerSeries.expand (2 ^ r) ht A = A ^ 2 ^ r
    simpa only [iterate_frobenius_two_eq_id, MvPowerSeries.map_id, RingHom.id_apply] using
      (MvPowerSeries.map_iterateFrobenius_expand (R := ZMod 2) 2 (by decide) A r)
  rw [← he, PowerSeries.coeff_expand]

theorem coeff_two_power_eq_zero_of_mod_four_two
    (A : PowerSeries (ZMod 2)) {r n : ℕ}
    (hr : 0 < r) (hn : 2 < n) (hmod : n % 4 = 2)
    (hprev : ∀ j : ℕ, 2 < j → j < n → PowerSeries.coeff j A = 0) :
    PowerSeries.coeff n (A ^ 2 ^ r) = 0 := by
  rw [coeff_two_power]
  split
  next hd =>
    obtain ⟨q, hq⟩ := hd
    cases r with
    | zero => omega
    | succ r =>
      cases r with
      | zero =>
        norm_num at hq ⊢
        have hqo : q % 2 = 1 := by omega
        have hqgt : 2 < q := by omega
        have hqdiv : n / 2 = q := by omega
        rw [hqdiv]
        exact hprev q hqgt (by omega)
      | succ r =>
        simp only [pow_succ] at hq
        have hq' : n = 4 * (2 ^ r * q) := by
          calc
            n = (2 ^ r * 2 * 2) * q := hq
            _ = (2 * 2) * (2 ^ r * q) := by ac_rfl
            _ = 4 * (2 ^ r * q) := by norm_num
        omega
  next => rfl

end A319940Even

namespace A319940Even

open PowerSeries

theorem coeff_subst_exp_of_const_zero
    (A : PowerSeries ℚ) (hA : constantCoeff A = 0) (m : ℕ) :
    coeff m (subst A (exp ℚ)) =
      ∑ k ∈ Finset.range (m + 1), (1 / (k.factorial : ℚ)) * coeff m (A ^ k) := by
  classical
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero hA),
    finsum_eq_sum_of_support_subset (s := Finset.range (m + 1))]
  · simp [coeff_exp, smul_eq_mul]
  · intro k hk
    by_contra hk'
    have hmk : ¬ k ≤ m := by
      simpa only [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff] using hk'
    have hpower : coeff m (A ^ k) = 0 := by
      obtain ⟨B, rfl⟩ := X_dvd_iff.mpr hA
      rw [mul_pow, coeff_X_pow_mul', if_neg hmk]
    exact hk (by simp [hpower])

noncomputable def normalizedExpPS (n : ℕ) (A : PowerSeries ℚ) : PowerSeries ℚ :=
  C ((n : ℚ)⁻¹) * (subst (C (-(n : ℚ)) * A) (exp ℚ) - 1)

theorem coeff_normalizedExpPS (n : ℕ) (hn : 0 < n)
    (A : PowerSeries ℚ) (hA : constantCoeff A = 0) {m : ℕ} (hm : 0 < m) :
    coeff m (normalizedExpPS n A) =
      ∑ k ∈ Finset.range m,
        (((-1 : ℚ) ^ (k + 1) * (n : ℚ) ^ k) / ((k + 1).factorial : ℚ)) *
          coeff m (A ^ (k + 1)) := by
  classical
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hscaled : constantCoeff (C (-(n : ℚ)) * A) = 0 := by simp [hA]
  simp only [normalizedExpPS, coeff_C_mul, map_sub, coeff_one, if_neg (Nat.ne_of_gt hm),
    sub_zero, coeff_subst_exp_of_const_zero _ hscaled, Finset.sum_range_succ']
  simp only [pow_zero, coeff_one, if_neg (Nat.ne_of_gt hm), mul_zero, add_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [mul_pow, ← map_pow, coeff_C_mul]
  have hfk : ((k + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k + 1)
  rw [show -(n : ℚ) = (-1 : ℚ) * n by ring, mul_pow, pow_succ (n : ℚ)]
  field_simp

theorem coeff_residue_zero_of_product
    {R S : Type*} [CommRing R] [IsDomain R] [CharZero R] [CommRing S]
    (residue : R →+* S) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (B Q D : PowerSeries R)
    (hQ : Q - 1 = (C (n : R)) ^ 2 * D)
    (hz : residue (n : R) = 0)
    (hprod : coeff m ((1 + C (n : R) * B) * Q) = 0) :
    residue (coeff m B) = 0 := by
  have hQ' : Q = 1 + (C (n : R)) ^ 2 * D := by
    calc
      Q = (Q - 1) + 1 := (sub_add_cancel Q 1).symm
      _ = 1 + (C (n : R)) ^ 2 * D := by rw [hQ, add_comm]
  have hfactor :
      (1 + C (n : R) * B) * Q =
        1 + C (n : R) * (B + C (n : R) * ((1 + C (n : R) * B) * D)) := by
    rw [hQ']
    ring
  have hcoeff : (n : R) * coeff m (B + C (n : R) * ((1 + C (n : R) * B) * D)) = 0 := by
    simpa only [hfactor, map_add, coeff_one, if_neg (Nat.ne_of_gt hm), zero_add,
      coeff_C_mul] using hprod
  have hnR : (n : R) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have htail := congrArg residue ((mul_eq_zero.mp hcoeff).resolve_left hnR)
  simpa only [map_add, coeff_C_mul, map_mul, hz, zero_mul, add_zero, map_zero] using htail


end A319940Even

namespace A319940Even

open PowerSeries

theorem normalizedExpPS_constantCoeff (n : ℕ) (A : PowerSeries ℚ)
    (hA : constantCoeff A = 0) : constantCoeff (normalizedExpPS n A) = 0 := by
  have hscaled : constantCoeff (C (-(n : ℚ)) * A) = 0 := by simp [hA]
  have hsubst : constantCoeff (subst (C (-(n : ℚ)) * A) (exp ℚ)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,
      coeff_subst' (HasSubst.of_constantCoeff_zero hscaled), finsum_eq_single _ 0]
    · simp
    · intro k hk
      rw [coeff_zero_eq_constantCoeff_apply, map_pow, hscaled, zero_pow hk, smul_zero]
  rw [normalizedExpPS, map_mul, map_sub, hsubst, map_one, sub_self, mul_zero]

theorem normalizedExpPS_reconstruct (n : ℕ) (hn : 0 < n) (A : PowerSeries ℚ) :
    1 + C (n : ℚ) * normalizedExpPS n A = subst (C (-(n : ℚ)) * A) (exp ℚ) := by
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hc : C (n : ℚ) * C ((n : ℚ)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hnq, map_one]
  rw [normalizedExpPS, ← mul_assoc, hc, one_mul, add_comm 1, sub_add_cancel]

end A319940Even

namespace A319940Even

open PowerSeries

private theorem power_sub_expansion {R : Type*} [CommRing R] (a x : R) (m : ℕ) :
    ∃ r : R, (1 - a * x) ^ m = 1 - (m : R) * a * x + a ^ 2 * r := by
  induction m with
  | zero =>
    exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨(m : R) * x ^ 2 + r * (1 - a * x), ?_⟩
    rw [pow_succ, hr, Nat.cast_succ]
    ring

private theorem natCast_sq_dvd_sub_pow {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (n : R) ^ 2 ∣ (1 - (n : R) * x) ^ n - 1 := by
  obtain ⟨r, hr⟩ := power_sub_expansion (n : R) x n
  refine ⟨r - x, ?_⟩
  rw [hr]
  ring

private theorem dvd_sub_one_of_inverse {R : Type*} [CommRing R] {a F Q : R}
    (hF : a ∣ F - 1) (hmul : F * Q = 1) : a ∣ Q - 1 := by
  obtain ⟨r, hr⟩ := hF
  refine ⟨-r * Q, ?_⟩
  calc
    Q - 1 = Q - F * Q := by rw [hmul]
    _ = -(F - 1) * Q := by ring
    _ = a * (-r * Q) := by rw [hr]; ring

/-- The denominator of the A319940 diagonal recurrence. -/
noncomputable def denominatorPS (R : Type*) [CommRing R] (n : ℕ) : PowerSeries R :=
  (1 - C (n : R) * X) ^ n

/-- The inverse defined using the unit constant term of the denominator. -/
noncomputable def denominatorInvPS (R : Type*) [CommRing R] (n : ℕ) : PowerSeries R :=
  invOfUnit (denominatorPS R n) 1

@[simp] theorem denominatorPS_const (R : Type*) [CommRing R] (n : ℕ) :
    constantCoeff (denominatorPS R n) = 1 := by
  simp [denominatorPS]

@[simp] theorem denominatorInvPS_const (R : Type*) [CommRing R] (n : ℕ) :
    constantCoeff (denominatorInvPS R n) = 1 := by
  simp [denominatorInvPS]

theorem denominator_mul_inverse (R : Type*) [CommRing R] (n : ℕ) :
    denominatorPS R n * denominatorInvPS R n = 1 :=
  mul_invOfUnit _ 1 (by simpa using denominatorPS_const R n)

theorem denominator_sub_one_dvd (R : Type*) [CommRing R] (n : ℕ) :
    (C (n : R)) ^ 2 ∣ denominatorPS R n - 1 := by
  simpa only [denominatorPS, map_natCast] using
    (natCast_sq_dvd_sub_pow (R := PowerSeries R) n X)

theorem denominator_inverse_sub_one_dvd (R : Type*) [CommRing R] (n : ℕ) :
    (C (n : R)) ^ 2 ∣ denominatorInvPS R n - 1 :=
  dvd_sub_one_of_inverse (denominator_sub_one_dvd R n) (denominator_mul_inverse R n)

theorem denominatorInvPS_eq_inv (K : Type*) [Field K] (n : ℕ) :
    denominatorInvPS K n = (denominatorPS K n)⁻¹ :=
  invOfUnit_eq' _ 1 (by simpa using denominatorPS_const K n)

theorem map_denominatorPS {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (n : ℕ) :
    PowerSeries.map f (denominatorPS R n) = denominatorPS S n := by
  simp [denominatorPS]

theorem map_denominatorInvPS {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (n : ℕ) :
    PowerSeries.map f (denominatorInvPS R n) = denominatorInvPS S n := by
  have h := congrArg (PowerSeries.map f) (denominator_mul_inverse R n)
  rw [map_mul, map_one, map_denominatorPS] at h
  have hmul : denominatorInvPS S n * denominatorPS S n = 1 := by
    rw [mul_comm, denominator_mul_inverse]
  calc
    _ = (denominatorInvPS S n * denominatorPS S n) *
        PowerSeries.map f (denominatorInvPS R n) := by rw [hmul, one_mul]
    _ = denominatorInvPS S n *
        (denominatorPS S n * PowerSeries.map f (denominatorInvPS R n)) := by rw [mul_assoc]
    _ = _ := by rw [h, mul_one]

end A319940Even

namespace A319940Even

noncomputable section

local instance padicBridgePrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Embed a rational integral at 2 in the 2-adic integers. -/
def padicLift (q : ℚ) (hq : 0 ≤ padicValRat 2 q) : ℤ_[2] :=
  ⟨(q : ℚ_[2]), (Padic.norm_le_one_iff_val_nonneg _).mpr (by
    simpa only [Padic.valuation_ratCast] using hq)⟩

@[simp] theorem coe_padicLift (q : ℚ) (hq : 0 ≤ padicValRat 2 q) :
    ((padicLift q hq : ℤ_[2]) : ℚ_[2]) = (q : ℚ_[2]) := rfl

theorem toZMod_padicLift_eq_zero {q : ℚ} (hq : 0 < padicValRat 2 q) :
    PadicInt.toZMod (padicLift q hq.le) = 0 := by
  have hn : q ≠ 0 := by
    rintro rfl
    simp at hq
  have hnorm : ‖padicLift q hq.le‖ < 1 := by
    rw [PadicInt.norm_def, coe_padicLift,
      Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hn), Padic.valuation_ratCast]
    exact zpow_lt_one_of_neg₀ (by norm_num) (neg_lt_zero.mpr hq)
  obtain ⟨z, hz⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp hnorm
  rw [hz, map_mul, map_natCast, ZMod.natCast_self, zero_mul]

@[simp] theorem padicLift_intCast (z : ℤ) (hz : 0 ≤ padicValRat 2 (z : ℚ)) :
    padicLift z hz = (z : ℤ_[2]) := by
  apply Subtype.ext
  change ((z : ℚ) : ℚ_[2]) = (z : ℚ_[2])
  exact Rat.cast_intCast z

/-- Integral rational coefficients give a canonical series of 2-adic integers. -/
def padicSeries (A : PowerSeries ℚ) : PowerSeries ℤ_[2] :=
  PowerSeries.mk (fun j => (((PowerSeries.coeff j A).num : ℤ) : ℤ_[2]))

@[simp] theorem coeff_padicSeries (A : PowerSeries ℚ) (j : ℕ) :
    PowerSeries.coeff j (padicSeries A) = ((PowerSeries.coeff j A).num : ℤ_[2]) :=
  PowerSeries.coeff_mk _ _

theorem map_padicSeries_toField (A : PowerSeries ℚ)
    (h : ∀ j, (PowerSeries.coeff j A).den = 1) :
    PowerSeries.map (PadicInt.Coe.ringHom : ℤ_[2] →+* ℚ_[2]) (padicSeries A) =
      PowerSeries.map (Rat.castHom ℚ_[2]) A := by
  apply PowerSeries.ext
  intro j
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_padicSeries, map_intCast]
  change ((PowerSeries.coeff j A).num : ℚ_[2]) = ((PowerSeries.coeff j A : ℚ) : ℚ_[2])
  simpa only [Rat.cast_intCast] using
    congrArg (fun r : ℚ => (r : ℚ_[2])) (Rat.coe_int_num_of_den_eq_one (h j))

@[simp] theorem coeff_map_padicSeries_toZMod (A : PowerSeries ℚ) (j : ℕ) :
    PowerSeries.coeff j (PowerSeries.map PadicInt.toZMod (padicSeries A)) =
      ((PowerSeries.coeff j A).num : ZMod 2) := by
  rw [PowerSeries.coeff_map, coeff_padicSeries, map_intCast]

theorem coe_coeff_padicSeries_pow (A : PowerSeries ℚ)
    (h : ∀ j, (PowerSeries.coeff j A).den = 1) (k j : ℕ) :
    ((PowerSeries.coeff j (padicSeries A ^ k) : ℤ_[2]) : ℚ_[2]) =
      ((PowerSeries.coeff j (A ^ k) : ℚ) : ℚ_[2]) := by
  change PadicInt.Coe.ringHom (PowerSeries.coeff j (padicSeries A ^ k)) =
    (Rat.castHom ℚ_[2]) (PowerSeries.coeff j (A ^ k))
  rw [← PowerSeries.coeff_map, ← PowerSeries.coeff_map,
    map_pow (PowerSeries.map (PadicInt.Coe.ringHom : ℤ_[2] →+* ℚ_[2])),
    map_pow (PowerSeries.map (Rat.castHom ℚ_[2])), map_padicSeries_toField A h]

theorem reduce_coeff_padicSeries_pow (A : PowerSeries ℚ) (k j : ℕ) :
    PadicInt.toZMod (PowerSeries.coeff j (padicSeries A ^ k)) =
      PowerSeries.coeff j ((PowerSeries.map PadicInt.toZMod (padicSeries A)) ^ k) := by
  rw [← PowerSeries.coeff_map, map_pow]

end

end A319940Even

/-
This draft follows the verified scalar-valuation, Frobenius, and denominator
lemmas, plus the 2-adic coefficient bridge. It is assembled after those modules.
-/

namespace A319940Even

open PowerSeries

local instance EvenParityAssemblyDraftPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem normalized_weight_integral (n k : ℕ) (hn : 0 < n)
    (hv : 0 < padicValNat 2 n) :
    0 ≤ padicValRat 2 ((n : ℚ) ^ k / ((k + 1).factorial : ℚ)) := by
  simpa only [Nat.add_sub_cancel] using
    (exp_weight_integral_at_two (n := n) (k := k + 1) hn (by omega) hv)

noncomputable def liftedNormalizedExp (n : ℕ) (hn : 0 < n)
    (hv : 0 < padicValNat 2 n) (A : PowerSeries ℚ) : PowerSeries ℤ_[2] :=
  mk fun m =>
    ∑ k ∈ Finset.range m,
      (((-1 : ℤ_[2]) ^ (k + 1)) *
        padicLift ((n : ℚ) ^ k / ((k + 1).factorial : ℚ))
          (normalized_weight_integral n k hn hv)) *
        coeff m (padicSeries A ^ (k + 1))

theorem residue_coeff_liftedNormalizedExp (n : ℕ) (hn : 2 < n) (he : Even n)
    (A : PowerSeries ℚ)
    (hprev : ∀ j : ℕ, 2 < j → j < n → (coeff j A).num % 2 = 0) :
    PadicInt.toZMod (coeff n
      (liftedNormalizedExp n (by omega) (valuation_two_positive_of_even (by omega) he) A)) =
    ((coeff n A).num : ZMod 2) := by
  classical
  have hn0 : 0 < n := by omega
  have hv := valuation_two_positive_of_even hn0 he
  have hminus : (-1 : ZMod 2) = 1 := by decide
  rw [liftedNormalizedExp, coeff_mk, map_sum, Finset.sum_eq_single 0]
  · have hLift :
        padicLift ((n : ℚ) ^ (0 : ℕ) / ((0 + 1 : ℕ).factorial : ℚ))
          (normalized_weight_integral n 0 hn0 hv) = 1 := by
        apply Subtype.ext
        norm_num [padicLift]
    rw [map_mul, map_mul, hLift, map_one, mul_one]
    simp [hminus]
  · intro k hk hk0
    rw [map_mul, map_mul, reduce_coeff_padicSeries_pow]
    by_cases hw : 0 < padicValRat 2 ((n : ℚ) ^ k / ((k + 1).factorial : ℚ))
    · rw [toZMod_padicLift_eq_zero hw, mul_zero, zero_mul]
    · have hzero : padicValRat 2 ((n : ℚ) ^ k / ((k + 1).factorial : ℚ)) = 0 :=
        le_antisymm (le_of_not_gt hw) (normalized_weight_integral n k hn0 hv)
      have hs : padicValRat 2 ((n : ℚ) ^ ((k + 1) - 1) / ((k + 1).factorial : ℚ)) = 0 := by
        simpa only [Nat.add_sub_cancel] using hzero
      obtain ⟨hvone, r, hr⟩ :=
        exp_weight_nonzero_mod_two_only_at_powers (n := n) (k := k + 1) hn0 (by omega) hv hs
      have hr0 : 0 < r := by
        by_contra! h
        have h0 : r = 0 := by omega
        simp [h0] at hr
        omega
      apply mul_eq_zero_of_right
      rw [hr]
      apply coeff_two_power_eq_zero_of_mod_four_two _ hr0 hn
        (mod_four_eq_two_of_even_valuation_one hn0 he hvone)
      intro j hj hjn
      rw [coeff_map_padicSeries_toZMod, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.dvd_iff_emod_eq_zero.mpr (hprev j hj hjn)
  · intro h
    exact (h (Finset.mem_range.mpr hn0)).elim

theorem map_liftedNormalizedExp_toField (n : ℕ) (hn : 0 < n)
    (hv : 0 < padicValNat 2 n) (A : PowerSeries ℚ)
    (hA : constantCoeff A = 0) (hInt : ∀ j, (coeff j A).den = 1) :
    PowerSeries.map (PadicInt.Coe.ringHom : ℤ_[2] →+* ℚ_[2])
        (liftedNormalizedExp n hn hv A) =
      PowerSeries.map (Rat.castHom ℚ_[2]) (normalizedExpPS n A) := by
  apply PowerSeries.ext
  intro m
  rw [coeff_map, coeff_map, liftedNormalizedExp, coeff_mk, map_sum]
  by_cases hm : m = 0
  · subst m
    simp only [Finset.range_zero, Finset.sum_empty, coeff_zero_eq_constantCoeff,
      normalizedExpPS_constantCoeff _ _ hA, map_zero]
  · rw [coeff_normalizedExpPS n hn A hA (Nat.pos_of_ne_zero hm), map_sum]
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [map_mul, map_mul, map_pow, map_neg, map_one]
    change (-1 : ℚ_[2]) ^ (k + 1) *
        (((padicLift ((n : ℚ) ^ k / ((k + 1).factorial : ℚ))
          (normalized_weight_integral n k hn hv)) : ℤ_[2]) : ℚ_[2]) *
        ((coeff m (padicSeries A ^ (k + 1)) : ℤ_[2]) : ℚ_[2]) =
      (Rat.castHom ℚ_[2])
        ((((-1 : ℚ) ^ (k + 1) * (n : ℚ) ^ k) / ((k + 1).factorial : ℚ)) *
          coeff m (A ^ (k + 1)))
    rw [coe_padicLift, coe_coeff_padicSeries_pow A hInt]
    change _ = (((((-1 : ℚ) ^ (k + 1) * (n : ℚ) ^ k) / ((k + 1).factorial : ℚ)) *
      coeff m (A ^ (k + 1)) : ℚ) : ℚ_[2])
    push_cast
    ring

theorem exact_even_row (A : PowerSeries ℚ)
    (hA : constantCoeff A = 0) (hInt : ∀ j, (coeff j A).den = 1)
    (n : ℕ) (hn : 2 < n) (he : Even n)
    (hprev : ∀ j : ℕ, 2 < j → j < n → (coeff j A).num % 2 = 0)
    (hrow : coeff n
      (subst (C (-(n : ℚ)) * A) (exp ℚ) * (denominatorPS ℚ n)⁻¹) = 0) :
    (coeff n A).num % 2 = 0 := by
  have hn0 : 0 < n := by omega
  have hv := valuation_two_positive_of_even hn0 he
  let B := liftedNormalizedExp n hn0 hv A
  let Q := denominatorInvPS ℤ_[2] n
  let f : ℤ_[2] →+* ℚ_[2] := PadicInt.Coe.ringHom
  let g : ℚ →+* ℚ_[2] := Rat.castHom ℚ_[2]
  have hmap :
      PowerSeries.map f ((1 + C (n : ℤ_[2]) * B) * Q) =
        PowerSeries.map g ((1 + C (n : ℚ) * normalizedExpPS n A) *
          denominatorInvPS ℚ n) := by
    simp only [map_mul, map_add, map_one, map_natCast,
      B, Q, f, g, map_liftedNormalizedExp_toField n hn0 hv A hA hInt,
      map_denominatorInvPS]
  have hrow' :
      coeff n ((1 + C (n : ℚ) * normalizedExpPS n A) * denominatorInvPS ℚ n) = 0 := by
    rw [normalizedExpPS_reconstruct n hn0 A, denominatorInvPS_eq_inv]
    exact hrow
  have hprod : coeff n ((1 + C (n : ℤ_[2]) * B) * Q) = 0 := by
    have hc := congrArg (fun F : PowerSeries ℚ_[2] => coeff n F) hmap
    change coeff n (PowerSeries.map f ((1 + C (n : ℤ_[2]) * B) * Q)) =
      coeff n (PowerSeries.map g ((1 + C (n : ℚ) * normalizedExpPS n A) *
        denominatorInvPS ℚ n)) at hc
    rw [coeff_map, coeff_map, hrow', map_zero] at hc
    apply Subtype.ext
    change f (coeff n ((1 + C (n : ℤ_[2]) * B) * Q)) = f 0
    rw [map_zero]
    exact hc
  obtain ⟨D, hD⟩ := denominator_inverse_sub_one_dvd ℤ_[2] n
  have hEvenCast : PadicInt.toZMod (n : ℤ_[2]) = 0 := by
    rw [map_natCast, ZMod.natCast_eq_zero_iff]
    exact even_iff_two_dvd.mp he
  have hzero := coeff_residue_zero_of_product PadicInt.toZMod hn0 hn0 B Q D
    (by simpa only [Q] using hD) hEvenCast hprod
  have hres := residue_coeff_liftedNormalizedExp n hn he A hprev
  change PadicInt.toZMod (coeff n B) = ((coeff n A).num : ZMod 2) at hres
  have hz : ((coeff n A).num : ZMod 2) = 0 := hres.symm.trans hzero
  exact Int.dvd_iff_emod_eq_zero.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz)


end A319940Even

theorem OMA.solution : OMA.R_oeis_a319940_R1.H2 := by
  intro A hA hInt n hn he hprev
  exact A319940Even.exact_even_row A hA.1 hInt n hn he hprev (hA.2 n (by omega))
