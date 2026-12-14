import OMAStatements.S_mo_366787

-- Crux: For every a q : ℤ, write A for the inverse formal power series of
-- 1 - C a * X + C q * X^2, and S for the inverse formal power series of
-- (1 - C q * X) * (1 - C (a^2 - 2*q) * X + C (q^2) * X^2).
-- For every n : ℕ, the square of coeff n A equals coeff n ((1 + C q * X) * S).

namespace OMA
namespace RankinSelberg37

open PowerSeries

private noncomputable def goodDenominator (a q : ℤ) : PowerSeries ℤ :=
  (1 - C q * X) * (1 - C (a ^ 2 - 2 * q) * X + C (q ^ 2) * X ^ 2)

private theorem good_square_series (a q : ℤ) :
    (mk fun n => coeff n (invOfUnit (1 - C a * X + C q * X ^ 2) 1) ^ 2) =
      (1 + C q * X) * invOfUnit (goodDenominator a q) 1 := by
  let A := invOfUnit (1 - C a * X + C q * X ^ 2) 1
  let B := mk fun n => coeff n A ^ 2
  change B = _
  have hA : (1 - C a * X + C q * X ^ 2) * A = 1 :=
    mul_invOfUnit _ _ (by simp)
  have hA₀ : coeff 0 A = 1 := by simp [A, constantCoeff_invOfUnit]
  have hA₁ : coeff 1 A = a := by
    have h := congrArg (coeff 1) hA
    simp only [add_mul, sub_mul, one_mul, map_add, map_sub, mul_assoc, coeff_C_mul,
      coeff_X_pow_mul', coeff_one] at h
    have ht : coeff 1 (X * A) = 1 := (coeff_succ_X_mul 0 A).trans hA₀
    rw [ht] at h
    norm_num at h
    omega
  have hArec (n : ℕ) : coeff (n + 2) A = a * coeff (n + 1) A - q * coeff n A := by
    have h := congrArg (coeff (n + 2)) hA
    simp only [add_mul, sub_mul, one_mul, map_add, map_sub, mul_assoc, coeff_C_mul,
      show n + 2 = (n + 1) + 1 by rfl, coeff_succ_X_mul] at h
    rw [coeff_X_pow_mul', if_pos (by omega), show n + 1 + 1 - 2 = n by omega] at h
    simp only [coeff_one, Nat.succ_ne_zero, if_false] at h
    linarith
  have hexpand : goodDenominator a q =
      1 - C (a ^ 2 - q) * X + C (q * (a ^ 2 - q)) * X ^ 2 - C (q ^ 3) * X ^ 3 := by
    unfold goodDenominator
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    ring
  have hB : goodDenominator a q * B = 1 + C q * X := by
    rw [hexpand]
    ext n
    simp only [add_mul, sub_mul, one_mul, map_sub, map_add, mul_assoc, coeff_C_mul,
      coeff_X_pow_mul', coeff_one, coeff_X, B, coeff_mk]
    rcases n with _ | _ | _ | n
    · simp [hA₀]
    · simp [hA₀, hA₁]
    · simp [hA₀, hA₁, hArec 0]
      ring
    · have h₁ : coeff (n + 1 + 1) A =
          a * coeff (n + 1) A - q * coeff n A := hArec n
      have h₂ : coeff (n + 1 + 1 + 1) A =
          a * coeff (n + 1 + 1) A - q * coeff (n + 1) A := hArec (n + 1)
      rw [if_pos (show 2 ≤ n + 1 + 1 + 1 by omega),
        if_pos (show 3 ≤ n + 1 + 1 + 1 by omega)]
      simp only [Nat.succ_ne_zero, if_false, coeff_succ_X_mul, Nat.reduceAdd,
        show n + 1 + 1 + 1 - 2 = n + 1 by omega,
        show n + 1 + 1 + 1 - 3 = n by omega,
        show n + 1 + 1 + 1 ≠ 1 by omega]
      simp only [coeff_mk, add_zero, mul_zero]
      rw [h₂, h₁]
      ring
  calc
    B = B * (goodDenominator a q * invOfUnit (goodDenominator a q) 1) := by
      rw [mul_invOfUnit _ _ (by simp [goodDenominator]), mul_one]
    _ = (goodDenominator a q * B) * invOfUnit (goodDenominator a q) 1 := by ring
    _ = _ := by rw [hB]


private noncomputable def geometric (a : ℤ) : PowerSeries ℤ :=
  mk fun n => a ^ n

private theorem geometric_mul (a : ℤ) : (1 - C a * X) * geometric a = 1 := by
  ext n
  cases n with
  | zero => simp [geometric]
  | succ n =>
    simp only [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_succ_X_mul,
      geometric, coeff_mk, coeff_one, Nat.succ_ne_zero, if_false]
    rw [pow_succ', sub_self]

private theorem inv_linear (a : ℤ) : invOfUnit (1 - C a * X) 1 = geometric a := by
  calc
    _ = invOfUnit (1 - C a * X) 1 * ((1 - C a * X) * geometric a) := by
      rw [geometric_mul, mul_one]
    _ = geometric a := by
      rw [← mul_assoc, invOfUnit_mul _ _ (by simp), one_mul]

private theorem bad_square_series (a : ℤ) (ha : a ^ 2 = 1) :
    (mk fun n => coeff n (invOfUnit (1 - C a * X) 1) ^ 2) =
      invOfUnit (1 - X) 1 := by
  rw [inv_linear, show (1 - X : PowerSeries ℤ) = 1 - C 1 * X by simp, inv_linear]
  ext n
  simp only [geometric, coeff_mk]
  rw [← pow_mul, mul_comm n 2, pow_mul, ha, one_pow]

open ArithmeticFunction

private noncomputable def primeSeries (p : Nat.Primes) :
    ArithmeticFunction ℤ →* PowerSeries ℤ where
  toFun f := mk fun n => f ((p : ℕ) ^ n)
  map_one' := by
    ext n
    have h : (p : ℕ) ^ n = 1 ↔ n = 0 :=
      (Nat.pow_right_injective p.property.one_lt).eq_iff' (pow_zero _)
    simp only [coeff_mk, coeff_one, ArithmeticFunction.one_apply, h]
  map_mul' f g := by
    ext n
    let e : ℕ ↪ ℕ := ⟨fun i => (p : ℕ) ^ i, Nat.pow_right_injective p.property.one_lt⟩
    have h : (Finset.HasAntidiagonal.antidiagonal n).map (e.prodMap e) = ((p : ℕ) ^ n).divisorsAntidiagonal := by
      apply Finset.Subset.antisymm (Nat.antidiagonal_map_subset_divisorsAntidiagonal_pow
        p.property.one_lt n)
      intro ⟨u, v⟩ huv
      obtain ⟨he, -⟩ := Nat.mem_divisorsAntidiagonal.mp huv
      obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow p.property).mp ⟨v, he.symm⟩
      obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow p.property).mp ⟨(p : ℕ) ^ i, by simpa [mul_comm] using he.symm⟩
      refine Finset.mem_map.mpr ⟨(i, j), Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_, rfl⟩
      exact Nat.pow_right_injective p.property.one_lt ((pow_add _ _ _).trans he)
    change coeff n (mk fun k => (f * g) ((p : ℕ) ^ k)) =
      coeff n ((mk fun k => f ((p : ℕ) ^ k)) * (mk fun k => g ((p : ℕ) ^ k)))
    simp only [coeff_mk, ArithmeticFunction.mul_apply, coeff_mul, ← h, Finset.sum_map]
    rfl

private theorem primeSeries_coeff (p : Nat.Primes) (f : ArithmeticFunction ℤ) (n : ℕ) :
    coeff n (primeSeries p f) = f ((p : ℕ) ^ n) := by
  change coeff n (mk fun k => f ((p : ℕ) ^ k)) = _
  rw [coeff_mk]

private theorem primeSeries_local (p q : Nat.Primes) (F : PowerSeries ℤ)
    (hF : F.constantCoeff = 1) :
    primeSeries p (ofPowerSeries (q : ℕ) F) = if p = q then F else 1 := by
  classical
  by_cases hpq : p = q
  · subst q
    ext n
    simp [primeSeries_coeff, ofPowerSeries_apply_pow p.property.one_lt]
  · rw [if_neg hpq]
    ext n
    cases n with
    | zero => simpa [primeSeries_coeff] using hF
    | succ n =>
      rw [primeSeries_coeff, coeff_one, if_neg (Nat.succ_ne_zero _),
        ofPowerSeries_apply q.property.one_lt, Function.extend_apply', Pi.zero_apply]
      rintro ⟨k, hk⟩
      have hkpos : k ≠ 0 := by
        rintro rfl
        exact (one_lt_pow' p.property.one_lt (Nat.succ_ne_zero n)).ne hk
      have hdiv : (q : ℕ) ∣ (p : ℕ) ^ (n + 1) := hk ▸ dvd_pow_self _ hkpos
      exact hpq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property p.property).mp
        (q.property.dvd_of_dvd_pow hdiv)).symm)

private theorem primeSeries_euler (F : Nat.Primes → PowerSeries ℤ)
    (hF : ∀ q, (F q).constantCoeff = 1) (p : Nat.Primes) :
    primeSeries p (eulerProduct fun q : Nat.Primes => ofPowerSeries (q : ℕ) (F q)) = F p := by
  classical
  letI : Northcott (fun q : Nat.Primes => (q : ℕ)) :=
    ⟨fun b => (Set.finite_Iic b).preimage Subtype.val_injective.injOn⟩
  ext n
  have h := tendsTo_eulerProduct_ofPowerSeries (fun q : Nat.Primes => (q : ℕ)) F hF ((p : ℕ) ^ n)
  have hp : ∀ᶠ s : Finset Nat.Primes in Filter.atTop, p ∈ s :=
    Filter.eventually_atTop.mpr ⟨{p}, fun s hs => hs (Finset.mem_singleton_self p)⟩
  obtain ⟨s, hs, hps⟩ := (h.and hp).exists
  rw [primeSeries_coeff, ← hs, ← primeSeries_coeff, map_prod]
  rw [Finset.prod_eq_single p]
  · simp [primeSeries_local, hF]
  · intro q _ hqp
    simp [primeSeries_local, hF, Ne.symm hqp]
  · exact fun hn => (hn hps).elim

private theorem euler_multiplicative (F : Nat.Primes → PowerSeries ℤ)
    (hF : ∀ q, (F q).constantCoeff = 1) :
    IsMultiplicative (eulerProduct fun q : Nat.Primes => ofPowerSeries (q : ℕ) (F q)) :=
  isMultiplicative_eulerProduct _ fun q =>
    isMultiplicative_ofPowerSeries_of_isPrimePow _ q.property.isPrimePow _ (hF q)


open OMA.S_mo_366787

private theorem elliptic_poly_good (E : WeierstrassCurve ℚ) (hc : HasConductor37 E)
    (p : Nat.Primes) (hp : (p : ℕ) ≠ 37) :
    ellipticLocalPolynomial E p =
      1 - Polynomial.C (-(ellipticLocalPolynomial E p).coeff 1) * Polynomial.X +
        Polynomial.C ((p : ℕ) : ℤ) * Polynomial.X ^ 2 := by
  letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  let W := (E.baseChange (Padic (p : ℕ))).minimal (PadicInt (p : ℕ))
  have hg : W.HasGoodReduction (PadicInt (p : ℕ)) := by
    simpa only [hp, if_false] using hc p
  have hcard : Nat.card (IsLocalRing.ResidueField (PadicInt (p : ℕ))) = (p : ℕ) :=
    (Nat.card_congr (PadicInt.residueField (p := (p : ℕ))).toEquiv).trans (Nat.card_zmod _)
  simp only [ellipticLocalPolynomial, WeierstrassCurve.localPolynomial]
  rw [if_pos hg, hcard]
  simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_one]

private theorem elliptic_poly_bad (E : WeierstrassCurve ℚ) (hc : HasConductor37 E)
    (p : Nat.Primes) (hp : (p : ℕ) = 37) :
    ellipticLocalPolynomial E p = 1 - Polynomial.X ∨
      ellipticLocalPolynomial E p = 1 + Polynomial.X := by
  letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  let W := (E.baseChange (Padic (p : ℕ))).minimal (PadicInt (p : ℕ))
  have hm : W.HasMultiplicativeReduction (PadicInt (p : ℕ)) := by
    simpa only [hp, if_true] using hc p
  have hng := hm.not_hasGoodReduction
  simp only [ellipticLocalPolynomial, WeierstrassCurve.localPolynomial]
  rw [if_neg hng]
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem square_elliptic_local (E : WeierstrassCurve ℚ) (hc : HasConductor37 E)
    (p : Nat.Primes) :
    (mk fun n => coeff n (invOfUnit (ellipticLocalPolynomial E p) 1) ^ 2) =
      (if (p : ℕ) = 37 then 1 else 1 + C ((p : ℕ) : ℤ) * X) *
        invOfUnit (symmetricSquareLocalPolynomial E p) 1 := by
  by_cases hp : (p : ℕ) = 37
  · simp only [symmetricSquareLocalPolynomial, hp, if_true, one_mul,
      Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
    rcases elliptic_poly_bad E hc p hp with h | h
    · rw [h]
      simpa using bad_square_series 1 (by norm_num)
    · rw [h]
      simpa using bad_square_series (-1) (by norm_num)
  · let a := -(ellipticLocalPolynomial E p).coeff 1
    have hs : (symmetricSquareLocalPolynomial E p : PowerSeries ℤ) =
        goodDenominator a (p : ℕ) := by
      simp only [symmetricSquareLocalPolynomial, if_neg hp, a, goodDenominator,
        Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_one,
        Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]
    have he : (ellipticLocalPolynomial E p : PowerSeries ℤ) =
        1 - C a * X + C ((p : ℕ) : ℤ) * X ^ 2 := by
      simpa only [a, Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_mul,
        Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow] using
        congrArg (fun f : Polynomial ℤ => (f : PowerSeries ℤ)) (elliptic_poly_good E hc p hp)
    rw [he, hs, if_neg hp]
    exact good_square_series a (p : ℕ)


private theorem eq_of_primeSeries {f g : ArithmeticFunction ℤ}
    (hf : f.IsMultiplicative) (hg : g.IsMultiplicative)
    (h : ∀ p : Nat.Primes, primeSeries p f = primeSeries p g) : f = g := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers f hf g hg).mpr
  intro p n hp
  let q : Nat.Primes := ⟨p, hp⟩
  change f ((q : ℕ) ^ n) = g ((q : ℕ) ^ n)
  rw [← primeSeries_coeff q f n, ← primeSeries_coeff q g n, h q]

private noncomputable def goodFactor (p : Nat.Primes) : PowerSeries ℤ :=
  if (p : ℕ) = 37 then 1 else 1 + C ((p : ℕ) : ℤ) * X

private theorem goodFactor_constant (p : Nat.Primes) : (goodFactor p).constantCoeff = 1 := by
  unfold goodFactor
  split <;> simp

private noncomputable def goodCorrection : ArithmeticFunction ℤ :=
  eulerProduct fun p : Nat.Primes => ofPowerSeries (p : ℕ) (goodFactor p)

private theorem goodCorrection_mult : goodCorrection.IsMultiplicative :=
  euler_multiplicative goodFactor goodFactor_constant

private theorem goodCorrection_prime (p : Nat.Primes) : primeSeries p goodCorrection = goodFactor p :=
  primeSeries_euler goodFactor goodFactor_constant p

private noncomputable def badCorrection : ArithmeticFunction ℤ :=
  ofPowerSeries 37 (1 + C 37 * X)

private theorem prime37 : Nat.Prime 37 := by norm_num

private theorem badCorrection_mult : badCorrection.IsMultiplicative :=
  isMultiplicative_ofPowerSeries_of_isPrimePow 37 prime37.isPrimePow _ (by simp)

private theorem correction_prime (p : Nat.Primes) :
    primeSeries p (badCorrection * goodCorrection) = 1 + C ((p : ℕ) : ℤ) * X := by
  rw [map_mul, goodCorrection_prime, badCorrection,
    primeSeries_local p ⟨37, prime37⟩ _ (by simp)]
  by_cases hp : (p : ℕ) = 37
  · have h : p = ⟨37, prime37⟩ := Subtype.ext hp
    rw [if_pos h, goodFactor, if_pos hp, mul_one]
    rw [hp]
    rfl
  · have h : p ≠ ⟨37, prime37⟩ := fun h => hp (congrArg Subtype.val h)
    simp [goodFactor, hp, h]

private theorem square_coefficients (E : WeierstrassCurve ℚ) (hc : HasConductor37 E) :
    (ellipticCoefficients E).ppow 2 = goodCorrection * symmetricSquareCoefficients E := by
  have ha : ∀ p, (invOfUnit (ellipticLocalPolynomial E p : PowerSeries ℤ) 1).constantCoeff = 1 :=
    fun p => by simp [constantCoeff_invOfUnit]
  have hb : ∀ p, (invOfUnit (symmetricSquareLocalPolynomial E p : PowerSeries ℤ) 1).constantCoeff = 1 :=
    fun p => by simp [constantCoeff_invOfUnit]
  apply eq_of_primeSeries ((euler_multiplicative _ ha).ppow)
    (goodCorrection_mult.mul (euler_multiplicative _ hb))
  intro p
  change primeSeries p ((ellipticCoefficients E).ppow 2) =
    primeSeries p (goodCorrection * symmetricSquareCoefficients E)
  have hs : primeSeries p (symmetricSquareCoefficients E) =
      invOfUnit (symmetricSquareLocalPolynomial E p) 1 := primeSeries_euler _ hb p
  rw [map_mul, goodCorrection_prime, hs,
    ← show (mk fun n => coeff n (invOfUnit (ellipticLocalPolynomial E p) 1) ^ 2) =
      goodFactor p * invOfUnit (symmetricSquareLocalPolynomial E p) 1 from
        square_elliptic_local E hc p]
  ext n
  simp only [primeSeries_coeff, coeff_mk, ppow_apply (by decide : 0 < (2 : ℕ))]
  congr 1
  have hp : primeSeries p (ellipticCoefficients E) =
      invOfUnit (ellipticLocalPolynomial E p) 1 := primeSeries_euler _ ha p
  rw [← primeSeries_coeff p (ellipticCoefficients E) n, hp]

private noncomputable def zetaWeight : ArithmeticFunction ℤ :=
  (ArithmeticFunction.id : ArithmeticFunction ℕ)

private theorem zetaWeight_eval (n : ℕ) : zetaWeight n = (n : ℤ) := rfl

private theorem zetaWeight_prime (p : Nat.Primes) :
    primeSeries p zetaWeight = geometric ((p : ℕ) : ℤ) := by
  ext n
  simp [primeSeries_coeff, zetaWeight_eval, geometric]

private noncomputable def squareFactor (p : Nat.Primes) : PowerSeries ℤ :=
  (geometric (((p : ℕ) : ℤ) ^ 2)).subst (X ^ 2)

private theorem geometric_constant (a : ℤ) : (geometric a).constantCoeff = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, geometric, coeff_mk, pow_zero]

private theorem squareFactor_constant (p : Nat.Primes) : (squareFactor p).constantCoeff = 1 := by
  simp [squareFactor, geometric_constant]

private theorem squareFactor_coeff (p : Nat.Primes) (n : ℕ) :
    coeff n (squareFactor p) = if 2 ∣ n then (((p : ℕ) : ℤ) ^ n) else 0 := by
  rw [squareFactor, coeff_subst_X_pow (by decide : (2 : ℕ) ≠ 0)]
  split_ifs with h
  · simp [geometric, ← pow_mul, Nat.mul_div_cancel' h]
  · rfl

private theorem squareFactor_mul (p : Nat.Primes) :
    (1 - C (((p : ℕ) : ℤ) ^ 2) * X ^ 2) * squareFactor p = 1 := by
  have hx : HasSubst (X ^ 2 : PowerSeries ℤ) := HasSubst.X_pow (by decide)
  let σ : PowerSeries ℤ →ₐ[ℤ] PowerSeries ℤ := substAlgHom hx
  have hC (a : ℤ) : σ (C a) = C a := σ.commutes a
  have hX : σ X = X ^ 2 := substAlgHom_X hx
  have hG : σ (geometric (((p : ℕ) : ℤ) ^ 2)) = squareFactor p := by
    exact congrFun (coe_substAlgHom hx) _
  rw [← hG, ← hX, ← hC, ← map_mul, ← map_one σ, ← map_sub, ← map_mul, geometric_mul]

private noncomputable def squareZeta : ArithmeticFunction ℤ :=
  eulerProduct fun p : Nat.Primes => ofPowerSeries (p : ℕ) (squareFactor p)

private theorem squareZeta_mult : squareZeta.IsMultiplicative :=
  euler_multiplicative squareFactor squareFactor_constant

private theorem squareZeta_prime (p : Nat.Primes) : primeSeries p squareZeta = squareFactor p :=
  primeSeries_euler squareFactor squareFactor_constant p

private theorem zeta_factorization :
    (badCorrection * goodCorrection) * squareZeta = zetaWeight := by
  apply eq_of_primeSeries ((badCorrection_mult.mul goodCorrection_mult).mul squareZeta_mult)
    (show zetaWeight.IsMultiplicative from isMultiplicative_id.natCast)
  intro p
  rw [map_mul, correction_prime, squareZeta_prime, zetaWeight_prime]
  let q : ℤ := (p : ℕ)
  change (1 + C q * X) * squareFactor p = geometric q
  calc
    _ = ((1 + C q * X) * squareFactor p) * ((1 - C q * X) * geometric q) := by
      rw [geometric_mul, mul_one]
    _ = ((1 - C (q ^ 2) * X ^ 2) * squareFactor p) * geometric q := by
      rw [map_pow]
      ring
    _ = _ := by rw [squareFactor_mul, one_mul]


private theorem isSquare_iff_even_factors {n : ℕ} (hn : n ≠ 0) :
    IsSquare n ↔ ∀ p ∈ n.primeFactors, 2 ∣ n.factorization p := by
  rw [isSquare_iff_exists_sq]
  constructor
  · rintro ⟨m, rfl⟩ p _
    rw [Nat.factorization_pow]
    simp
  · intro h
    refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
    calc
      n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Nat.prod_primeFactors_pow_factorization hn
      _ = ∏ p ∈ n.primeFactors, (p ^ (n.factorization p / 2)) ^ 2 := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [← pow_mul, mul_comm _ 2, Nat.mul_div_cancel' (h p hp)]
      _ = _ := Finset.prod_pow _ _ _

private theorem squareZeta_eval {n : ℕ} (hn : n ≠ 0) :
    squareZeta n = if IsSquare n then (n : ℤ) else 0 := by
  classical
  have hlocal (p : ℕ) (hp : p ∈ n.primeFactors) :
      squareZeta (p ^ n.factorization p) =
        if 2 ∣ n.factorization p then (p : ℤ) ^ n.factorization p else 0 := by
    let q : Nat.Primes := ⟨p, Nat.prime_of_mem_primeFactors hp⟩
    rw [← primeSeries_coeff q, squareZeta_prime, squareFactor_coeff]
  rw [squareZeta_mult.multiplicative_factorization squareZeta hn,
    Nat.prod_factorization_eq_prod_primeFactors]
  by_cases h : IsSquare n
  · rw [if_pos h]
    have heven := (isSquare_iff_even_factors hn).mp h
    calc
      _ = ∏ p ∈ n.primeFactors, (p : ℤ) ^ n.factorization p := by
        exact Finset.prod_congr rfl fun p hp => (hlocal p hp).trans (if_pos (heven p hp))
      _ = (n : ℤ) := by
        exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  · rw [if_neg h]
    have h' := mt (isSquare_iff_even_factors hn).mpr h
    push Not at h'
    obtain ⟨p, hp, hodd⟩ := h'
    exact Finset.prod_eq_zero hp ((hlocal p hp).trans (if_neg hodd))

private theorem goodCorrection_eval (n : ℕ) (hn : n ≠ 0) :
    goodCorrection n = 0 ∨ goodCorrection n = (n : ℤ) := by
  classical
  rw [goodCorrection_mult.multiplicative_factorization goodCorrection hn,
    Nat.prod_factorization_eq_prod_primeFactors]
  have hlocal (p : ℕ) (hp : p ∈ n.primeFactors) (k : ℕ) :
      goodCorrection (p ^ k) = 0 ∨ goodCorrection (p ^ k) = (p : ℤ) ^ k := by
    let q : Nat.Primes := ⟨p, Nat.prime_of_mem_primeFactors hp⟩
    rw [← primeSeries_coeff q, goodCorrection_prime, goodFactor]
    change coeff k (if p = 37 then 1 else 1 + C (p : ℤ) * X) = 0 ∨ _
    split_ifs
    · cases k <;> simp
    · simp only [map_add, coeff_C_mul, coeff_one, coeff_X]
      rcases k with _ | _ | k
      · simp
      · simp [q]
      · left
        simp [show k + 1 + 1 ≠ 1 by omega]
  by_cases h : ∀ p ∈ n.primeFactors, goodCorrection (p ^ n.factorization p) = (p : ℤ) ^ n.factorization p
  · right
    rw [Finset.prod_congr rfl h]
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  · left
    push Not at h
    obtain ⟨p, hp, hneq⟩ := h
    exact Finset.prod_eq_zero hp ((hlocal p hp _).resolve_right hneq)

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

private noncomputable def weighted (f : ArithmeticFunction ℤ) : ArithmeticFunction ℤ :=
  zetaWeight.pmul f

private theorem weighted_mul (f g : ArithmeticFunction ℤ) :
    weighted (f * g) = weighted f * weighted g := by
  ext n
  simp only [weighted, pmul_apply, ArithmeticFunction.mul_apply, zetaWeight_eval, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1, Nat.cast_mul]
  ring

private theorem weighted_zeta : weighted (ζ : ArithmeticFunction ℤ) = zetaWeight := by
  ext n
  by_cases hn : n = 0
  · subst n
    simp
  · simp [weighted, hn]

private theorem weighted_one : weighted 1 = 1 := by
  ext n
  by_cases hn : n = 1
  · subst n
    simp [weighted, zetaWeight_eval]
  · simp [weighted, ArithmeticFunction.one_apply_ne hn]

private theorem weighted_inverse : weighted μ * zetaWeight = 1 := by
  calc
    _ = weighted (μ * ζ) := by rw [weighted_mul, weighted_zeta]
    _ = 1 := by rw [moebius_mul_coe_zeta, weighted_one]


private theorem nat_div_cpow (s : ℂ) (n : ℕ) (hn : n ≠ 0) :
    (n : ℂ) / (n : ℂ) ^ s = 1 / (n : ℂ) ^ (s - 1) := by
  rw [Complex.cpow_sub _ _ (Nat.cast_ne_zero.mpr hn), Complex.cpow_one, one_div_div]

private theorem zetaWeight_hasSum (s : ℂ) (hs : 2 < s.re) :
    LSeriesHasSum (zetaWeight : ArithmeticFunction ℂ) s (riemannZeta (s - 1)) := by
  have hs' : 1 < (s - 1).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have ht : LSeries.term (zetaWeight : ArithmeticFunction ℂ) s =
      LSeries.term 1 (s - 1) := by
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simpa only [LSeries.term_of_ne_zero hn, intCoe_apply, zetaWeight_eval, Int.cast_natCast,
        Pi.one_apply] using nat_div_cpow s n hn
  change HasSum (LSeries.term (zetaWeight : ArithmeticFunction ℂ) s) _
  rw [ht]
  exact LSeriesHasSum_one hs'

private theorem squareZeta_hasSum (s : ℂ) (hs : 2 < s.re) :
    LSeriesHasSum (squareZeta : ArithmeticFunction ℂ) s (riemannZeta (2 * s - 2)) := by
  have hs' : 1 < (2 * s - 2).re := by
    norm_num [Complex.sub_re, Complex.mul_re] <;> linarith
  let g : ℕ → ℕ := fun n => n ^ 2
  have hig : Function.Injective g := Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0)
  let F := LSeries.term (squareZeta : ArithmeticFunction ℂ) s
  have hsupport (n : ℕ) (hn : n ∉ Set.range g) : F n = 0 := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [F]
    · have hns : ¬IsSquare n := by
        rw [isSquare_iff_exists_sq]
        rintro ⟨k, hk⟩
        exact hn ⟨k, hk.symm⟩
      simp [F, hn0, squareZeta_eval hn0, hns]
  have hterm : F ∘ g = LSeries.term 1 (2 * s - 2) := by
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [g, F]
    · have hn2 : n ^ 2 ≠ 0 := pow_ne_zero _ hn
      simp only [Function.comp_apply, F, g, LSeries.term_of_ne_zero hn2,
        LSeries.term_of_ne_zero hn, intCoe_apply, squareZeta_eval hn2, IsSquare.sq, if_true,
        Int.cast_natCast, Pi.one_apply]
      rw [nat_div_cpow s _ hn2, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul n 2]
      congr 2
      push_cast
      ring
  change HasSum F _
  apply (hig.hasSum_iff hsupport).mp
  rw [hterm]
  exact LSeriesHasSum_one hs'

private theorem badCorrection_eval (n : ℕ) :
    badCorrection n = (if n = 1 then 1 else 0) + (if n = 37 then 37 else 0) := by
  by_cases h : ∃ k : ℕ, (37 : ℕ) ^ k = n
  · obtain ⟨k, rfl⟩ := h
    have hinj := Nat.pow_right_injective (by decide : 1 < (37 : ℕ))
    have h0 : (37 : ℕ) ^ k = 1 ↔ k = 0 := hinj.eq_iff' (pow_zero _)
    have h1 : (37 : ℕ) ^ k = 37 ↔ k = 1 := hinj.eq_iff' (pow_one _)
    rw [badCorrection, ofPowerSeries_apply_pow (by decide : 1 < (37 : ℕ))]
    simp only [map_add, coeff_C_mul, coeff_X, coeff_one, h0, h1]
    split_ifs <;> ring
  · rw [badCorrection, ofPowerSeries_apply (by decide : 1 < (37 : ℕ)),
      Function.extend_apply' _ _ _ h, Pi.zero_apply]
    have h0 : n ≠ 1 := fun hn => h ⟨0, hn.symm⟩
    have h1 : n ≠ 37 := fun hn => h ⟨1, by simpa only [pow_one] using hn.symm⟩
    simp [h0, h1]

private theorem badCorrection_hasSum (s : ℂ) :
    LSeriesHasSum (badCorrection : ArithmeticFunction ℂ) s (1 + (37 : ℂ) ^ (1 - s)) := by
  have h37 : (37 : ℂ) / (37 : ℂ) ^ s = (37 : ℂ) ^ (1 - s) := by
    simpa only [Nat.cast_ofNat, show 1 - s = -(s - 1) by ring, Complex.cpow_neg, one_div] using
      nat_div_cpow s 37 (by decide)
  change HasSum (LSeries.term (badCorrection : ArithmeticFunction ℂ) s) _
  convert (hasSum_ite_eq (1 : ℕ) (1 : ℂ)).add
    (hasSum_ite_eq (37 : ℕ) ((37 : ℂ) ^ (1 - s))) using 1
  funext n
  by_cases hn0 : n = 0
  · simp [hn0]
  · by_cases hn1 : n = 1
    · simp [hn1, LSeries.term, badCorrection_eval]
    · by_cases hn37 : n = 37
      · simpa [hn37, LSeries.term, badCorrection_eval] using h37
      · simp [Pi.add_apply, LSeries.term, hn0, hn1, hn37, badCorrection_eval]

private theorem summable_of_weight_bound (f : ArithmeticFunction ℤ) (s : ℂ) (hs : 2 < s.re)
    (hf : ∀ n : ℕ, n ≠ 0 → |(f n : ℝ)| ≤ (n : ℝ)) :
    LSeriesSummable (f : ArithmeticFunction ℂ) s := by
  apply LSeriesSummable_of_le_const_mul_rpow hs
  refine ⟨1, fun n hn => ?_⟩
  simpa only [intCoe_apply, Complex.norm_intCast, show (2 : ℝ) - 1 = 1 by norm_num,
    Real.rpow_one, one_mul] using hf n hn

private theorem goodCorrection_summable (s : ℂ) (hs : 2 < s.re) :
    LSeriesSummable (goodCorrection : ArithmeticFunction ℂ) s := by
  apply summable_of_weight_bound goodCorrection s hs
  intro n hn
  rcases goodCorrection_eval n hn with h | h <;> simp [h]

private theorem weighted_moebius_summable (s : ℂ) (hs : 2 < s.re) :
    LSeriesSummable (weighted μ : ArithmeticFunction ℂ) s := by
  apply summable_of_weight_bound _ s hs
  intro n _
  simp only [weighted, pmul_apply, zetaWeight_eval, Int.cast_mul, Int.cast_natCast, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := n))
  simpa using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n : (0 : ℝ) ≤ n)

private theorem series_identity (E : WeierstrassCurve ℚ) (hc : HasConductor37 E)
    (s : ℂ) (hs : 2 < s.re) :
    riemannZeta (s - 1) * LSeries (symmetricSquareCoefficients E : ArithmeticFunction ℂ) s =
      (1 + (37 : ℂ) ^ (1 - s)) * riemannZeta (2 * s - 2) *
        LSeries ((ellipticCoefficients E).ppow 2 : ArithmeticFunction ℂ) s := by
  let S : ArithmeticFunction ℂ := symmetricSquareCoefficients E
  let B : ArithmeticFunction ℂ := (ellipticCoefficients E).ppow 2
  let G : ArithmeticFunction ℂ := goodCorrection
  let C₃₇ : ArithmeticFunction ℂ := badCorrection
  let Q : ArithmeticFunction ℂ := squareZeta
  let Z : ArithmeticFunction ℂ := zetaWeight
  let M : ArithmeticFunction ℂ := weighted μ
  have hB : B = G * S := by
    simpa only [intCoe_mul] using congrArg (fun f : ArithmeticFunction ℤ =>
      (f : ArithmeticFunction ℂ)) (square_coefficients E hc)
  have hZ : (C₃₇ * G) * Q = Z := by
    simpa only [intCoe_mul] using congrArg (fun f : ArithmeticFunction ℤ =>
      (f : ArithmeticFunction ℂ)) zeta_factorization
  have hM : M * Z = 1 := by
    simpa only [intCoe_mul, intCoe_one] using congrArg (fun f : ArithmeticFunction ℤ =>
      (f : ArithmeticFunction ℂ)) weighted_inverse
  have hcoeff : Z * S = (C₃₇ * Q) * B := by
    rw [← hZ, hB]
    ring
  have hZsum : LSeriesHasSum Z s (riemannZeta (s - 1)) := zetaWeight_hasSum s hs
  have hQsum : LSeriesHasSum Q s (riemannZeta (2 * s - 2)) := squareZeta_hasSum s hs
  have hCsum : LSeriesHasSum C₃₇ s (1 + (37 : ℂ) ^ (1 - s)) := badCorrection_hasSum s
  have hCQ := LSeriesHasSum_mul hCsum hQsum
  change riemannZeta (s - 1) * LSeries S s =
    (1 + (37 : ℂ) ^ (1 - s)) * riemannZeta (2 * s - 2) * LSeries B s
  by_cases hS : LSeriesSummable S s
  · have hBs : LSeriesSummable B s := hB ▸ LSeriesSummable_mul
      (goodCorrection_summable s hs) hS
    have h := congrArg (fun f : ArithmeticFunction ℂ => LSeries f s) hcoeff
    change LSeries (Z * S : ArithmeticFunction ℂ) s =
      LSeries ((C₃₇ * Q) * B : ArithmeticFunction ℂ) s at h
    rw [LSeries_mul' hZsum.LSeriesSummable hS, hZsum.LSeries_eq,
      LSeries_mul' hCQ.LSeriesSummable hBs, hCQ.LSeries_eq] at h
    exact h
  · have hBs : ¬LSeriesSummable B s := by
      intro hBs
      have h := LSeriesSummable_mul (weighted_moebius_summable s hs)
        (LSeriesSummable_mul hCQ.LSeriesSummable hBs)
      change LSeriesSummable (M * ((C₃₇ * Q) * B) : ArithmeticFunction ℂ) s at h
      rw [← hcoeff, ← mul_assoc, hM, one_mul] at h
      exact hS h
    rw [LSeries.eq_zero_of_not_LSeriesSummable _ _ hS,
      LSeries.eq_zero_of_not_LSeriesSummable _ _ hBs, mul_zero, mul_zero]

end RankinSelberg37

end OMA

open OMA.S_mo_366787 ArithmeticFunction

theorem OMA.solution : type_of% @OMA.S_mo_366787.main := by
  intro E _ hc f hf s hs
  have heq : LSeries (fun n => fourierCoeff f n ^ 2) s =
      LSeries ((ellipticCoefficients E).ppow 2 : ArithmeticFunction ℂ) s := by
    apply LSeries_congr _ s
    intro n hn
    rw [hf n (Nat.pos_of_ne_zero hn)]
    simp [ppow_apply (by decide : 0 < (2 : ℕ))]
  rw [heq]
  exact OMA.RankinSelberg37.series_identity E hc s hs
