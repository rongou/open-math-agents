import OMAStatements.S_mo_223510

/- Crux. For every number field L, with p₃ the ideal (3) in ℤ, and every
height-one prime q of 𝓞 L lying over p₃, if y² = x³ − 9 has good reduction
at q, then 3 divides the ramification index of q over p₃. The valuation of
its starting discriminant is 7 times the ramification index, and the
valuation of a discriminant changes by a multiple of 12. -/

open NumberField IsDedekindDomain OMA.S_mo_223510
open scoped NumberField Polynomial
open WeierstrassCurve.Affine Polynomial
open WithZero

noncomputable section

universe u

private def E : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, -9⟩

private theorem disc_E : E.Δ = -16 * 3 ^ 7 := by
  norm_num [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private instance : E.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, disc_E, isUnit_iff_ne_zero]
  norm_num

private def v3 : HeightOneSpectrum ℤ :=
  ⟨Ideal.span {(3 : ℤ)},
    (PrincipalIdealRing.isMaximal_of_irreducible
      (((Int.prime_iff_natAbs_prime (k := 3)).mpr Nat.prime_three).irreducible)).isPrime,
    by simp⟩

private theorem v3_three : v3.valuation ℚ 3 = exp (-1 : ℤ) := by
  rw [show (3 : ℚ) = algebraMap ℤ ℚ 3 by norm_num, HeightOneSpectrum.valuation_of_algebraMap]
  exact v3.intValuation_singleton (by norm_num) rfl

private theorem v3_disc : v3.valuation ℚ E.Δ = exp (-7 : ℤ) := by
  have h16 : v3.valuation ℚ (-16) = 1 := by
    rw [show (-16 : ℚ) = algebraMap ℤ ℚ (-16) by norm_num]
    apply (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := ℚ) v3).mpr
    change (-16 : ℤ) ∉ Ideal.span {(3 : ℤ)}
    rw [Ideal.mem_span_singleton]
    decide
  rw [disc_E, map_mul, h16, one_mul, map_pow, v3_three, ← exp_nsmul]
  norm_num

private theorem obstruction {L : Type*} [Field L] [NumberField L]
    (q : HeightOneSpectrum (𝓞 L)) (hq : q.asIdeal.LiesOver v3.asIdeal)
    (hg : GoodAt q (E.baseChange L)) :
    3 ∣ v3.asIdeal.ramificationIdx' q.asIdeal := by
  letI := hq
  obtain ⟨C, W, hW, hCW⟩ := hg
  have hv : q.valuation L (algebraMap (q.valuationSubringAtPrime L) L W.Δ) = 1 := by
    have hi : (q.valuation L).Integers (q.valuationSubringAtPrime L) := by
      rw [q.valuationSubringAtPrime_eq_valuationSubring (K := L)]
      exact Valuation.valuationSubring.integers _
    exact hi.isUnit_iff_valuation_eq_one.mp hW.1
  have hh := congrArg WeierstrassCurve.Δ hCW
  rw [WeierstrassCurve.variableChange_Δ, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ,
    WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] at hh
  rw [← hh, map_mul, map_pow, ← HeightOneSpectrum.valuation_liesOver L v3 q, v3_disc] at hv
  have nz : q.valuation L (↑C.u⁻¹ : L) ≠ 0 := by simp
  have hh := congrArg WithZero.log hv
  rw [log_mul (pow_ne_zero _ nz) (pow_ne_zero _ exp_ne_zero),
    log_pow, log_pow, log_exp, log_one] at hh
  change (12 : ℤ) * log (q.valuation L (↑C.u⁻¹ : L)) +
    (v3.asIdeal.ramificationIdx' q.asIdeal : ℤ) * (-7) = 0 at hh
  omega

private theorem no_extension {K L : Type*} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (hK : Module.finrank ℚ K = 2)
    (v : HeightOneSpectrum (𝓞 K)) (hv : v.asIdeal.LiesOver v3.asIdeal)
    (hg : ∀ q : HeightOneSpectrum (𝓞 L), q.asIdeal.LiesOver v.asIdeal →
      GoodAt q (E.baseChange L)) :
    3 ∣ Module.finrank K L := by
  classical
  letI := hv
  have he : v3.asIdeal.ramificationIdx' v.asIdeal ≤ 2 := by
    rw [← hK]
    exact Ideal.ramificationIdx_le_finrank (𝓞 K) ℚ K v.asIdeal
  rw [← Ideal.sum_ramification_inertia (𝓞 L) K L v.ne_bot]
  apply Finset.dvd_sum
  intro P hP
  obtain ⟨hprime, hover⟩ := (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 L)).mp hP
  letI := hover
  let q : HeightOneSpectrum (𝓞 L) :=
    ⟨P, hprime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  have hP3 : P.LiesOver v3.asIdeal := Ideal.LiesOver.trans P v.asIdeal v3.asIdeal
  have hd := obstruction q hP3 (hg q hover)
  change 3 ∣ v3.asIdeal.ramificationIdx' P at hd
  letI := hprime
  rw [Ideal.ramificationIdx'_algebra_tower' v3.asIdeal v.asIdeal P] at hd
  rcases Nat.prime_three.dvd_mul.mp hd with h | h
  · have hpos := Nat.pos_of_ne_zero
      (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver v.asIdeal v3.ne_bot)
    omega
  · exact dvd_mul_of_dvd_left h _

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private theorem padic_norm_pow {p : ℕ} [Fact p.Prime] (x : ℚ) (n : ℕ) :
    padicNorm p (x ^ n) = padicNorm p x ^ n := by
  induction n with
  | zero => simp [padicNorm.one]
  | succ n ih => rw [pow_succ, padicNorm.mul, ih, pow_succ]

private theorem norm_two : padicNorm 2 (2 : ℚ) = 1 / 2 := by
  simpa [one_div] using (padicNorm.padicNorm_p_of_prime (p := 2))

private theorem norm_neg_nine : padicNorm 2 (-9 : ℚ) = 1 := by
  exact (padicNorm.int_eq_one_iff (-9 : ℤ)).2 (by decide)

private theorem norm_le_half {x : ℚ} (h : padicNorm 2 x < 1) :
    padicNorm 2 x ≤ 1 / 2 := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  obtain ⟨z, hz⟩ := padicNorm.values_discrete (p := 2) hx
  rw [hz] at h ⊢
  norm_num only [Nat.cast_ofNat] at h ⊢
  have hz' : -z < 0 := by
    rw [← zpow_lt_zpow_iff_right₀ (show (1 : ℚ) < 2 by norm_num)]
    simpa using h
  rw [show (1 / 2 : ℚ) = 2 ^ (-1 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

-- If the norm of x were less than one, clearing the denominator of y would
-- give a sum of two squares divisible by four with coprime inputs.
private theorem norm_x_ge_one {x y : ℚ} (h : y ^ 2 = x ^ 3 - 9) :
    1 ≤ padicNorm 2 x := by
  by_contra! hx
  have hden : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
  have hfrac : (((y.num ^ 2 + 9 * (y.den : ℤ) ^ 2 : ℤ) : ℚ)) =
      x ^ 3 * (y.den : ℚ) ^ 2 := by
    push_cast
    have hh := Rat.num_div_den y
    have hh' := (div_eq_iff hden).mp hh
    calc
      (y.num : ℚ) ^ 2 + 9 * (y.den : ℚ) ^ 2 =
          (y ^ 2 + 9) * (y.den : ℚ) ^ 2 := by rw [hh']; ring
      _ = _ := by rw [h]; ring
  have hnorm : padicNorm 2 (((y.num ^ 2 + 9 * (y.den : ℤ) ^ 2 : ℤ) : ℚ)) ≤
      (2 : ℚ) ^ (-(2 : ℕ) : ℤ) := by
    rw [hfrac, padicNorm.mul, padic_norm_pow, padic_norm_pow]
    have h₁ := pow_le_pow_left₀ (padicNorm.nonneg (p := 2) x) (norm_le_half hx) 3
    have h₂ := pow_le_pow_left₀ (padicNorm.nonneg (p := 2) (y.den : ℚ))
      (padicNorm.of_nat (p := 2) y.den) 2
    calc
      _ ≤ (1 / 2 : ℚ) ^ 3 * 1 ^ 2 :=
        mul_le_mul h₁ h₂ (pow_nonneg (padicNorm.nonneg _) _) (by norm_num)
      _ ≤ _ := by norm_num
  have hdvd : (4 : ℤ) ∣ y.num ^ 2 + 9 * (y.den : ℤ) ^ 2 := by
    simpa using (padicNorm.dvd_iff_norm_le (p := 2) (n := 2)).2 hnorm
  let red : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide) _
  have hmod : ∀ a b : ZMod 4, a ^ 2 + 9 * b ^ 2 = 0 → red a = 0 ∧ red b = 0 := by
    dsimp [red]
    decide
  have hzero : (y.num : ZMod 4) ^ 2 + 9 * (y.den : ZMod 4) ^ 2 = 0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 hdvd
  obtain ⟨hn, hd⟩ := hmod _ _ hzero
  have hn' : (2 : ℤ) ∣ y.num := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (by simpa [red] using hn)
  have hd' : 2 ∣ y.den := by
    have hh : (2 : ℤ) ∣ (y.den : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (by simpa [red] using hd)
    exact_mod_cast hh
  have hg : 2 ∣ Nat.gcd y.num.natAbs y.den := Nat.dvd_gcd (by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hn') hd'
  rw [y.reduced] at hg
  omega

private theorem y_ne_zero {x y : ℚ} (h : y ^ 2 = x ^ 3 - 9) : y ≠ 0 := by
  intro hy
  have hh : x ^ 3 = 3 ^ 2 := by rw [hy] at h; norm_num at h ⊢; linarith
  have hv := congrArg (padicValRat 3) hh
  rw [padicValRat.pow, padicValRat.pow] at hv
  have ht : padicValRat 3 (3 : ℚ) = 1 := by simpa using padicValRat.self (p := 3) (by decide)
  rw [ht] at hv
  omega

private theorem double_x_growth {x y : ℚ} (h : y ^ 2 = x ^ 3 - 9) (hy : y ≠ 0) :
    padicNorm 2 x < padicNorm 2 ((x ^ 4 + 72 * x) / (4 * y ^ 2)) := by
  have hx := norm_x_ge_one h
  have h72 : padicNorm 2 (72 : ℚ) = 1 / 8 := by
    rw [show (72 : ℚ) = 2 ^ 3 * 9 by norm_num, padicNorm.mul, padic_norm_pow, norm_two]
    have h9 : padicNorm 2 (9 : ℚ) = 1 := (padicNorm.int_eq_one_iff (9 : ℤ)).2 (by decide)
    rw [h9]
    norm_num
  have h4 : padicNorm 2 (4 : ℚ) = 1 / 4 := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, padic_norm_pow, norm_two]
    norm_num
  have hpow : padicNorm 2 x ≤ padicNorm 2 x ^ 4 := by
    simpa using pow_le_pow_right₀ hx (show 1 ≤ (4 : ℕ) by decide)
  have hlt : padicNorm 2 (72 * x) < padicNorm 2 (x ^ 4) := by
    rw [padicNorm.mul, h72, padic_norm_pow]
    linarith
  have hy3 : padicNorm 2 (y ^ 2) ≤ padicNorm 2 x ^ 3 := by
    rw [h, sub_eq_add_neg]
    calc
      _ ≤ max (padicNorm 2 (x ^ 3)) (padicNorm 2 (-9)) := padicNorm.nonarchimedean
      _ = _ := by
        rw [norm_neg_nine, padic_norm_pow, max_eq_left (one_le_pow₀ hx)]
  have hden : 0 < padicNorm 2 (4 * y ^ 2) :=
    lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.nonzero (by positivity)))
  rw [padicNorm.div, padicNorm.add_eq_max_of_ne hlt.ne.symm, max_eq_left hlt.le, padic_norm_pow,
    lt_div_iff₀ hden, padicNorm.mul, h4]
  have hpos : 0 < padicNorm 2 x := by linarith
  calc
    _ ≤ padicNorm 2 x * (1 / 4 * (padicNorm 2 x ^ 3)) := by gcongr
    _ = (1 / 4 : ℚ) * padicNorm 2 x ^ 4 := by ring
    _ < _ := by nlinarith [pow_pos hpos 4]

private def pointNorm : E.toAffine.Point → ℚ
  | .zero => 0
  | .some x _ _ => padicNorm 2 x

private theorem double_point (P : E.toAffine.Point) (hp : P ≠ 0) :
    P + P ≠ 0 ∧ pointNorm P < pointNorm (P + P) := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    have he : y ^ 2 = x ^ 3 - 9 := by
      simpa [E, sub_eq_add_neg] using (equation_iff x y).mp h.1
    have hy := y_ne_zero he
    have hn : y ≠ E.toAffine.negY x y := by
      simp [WeierstrassCurve.Affine.negY, E]
      intro hh
      exact hy (by linarith)
    rw [Point.add_self_of_Y_ne hn]
    constructor
    · intro hh
      cases hh
    · change padicNorm 2 x < padicNorm 2 (E.toAffine.addX x x (E.toAffine.slope x x y y))
      have hx : E.toAffine.addX x x (E.toAffine.slope x x y y) =
          (x ^ 4 + 72 * x) / (4 * y ^ 2) := by
        rw [slope_of_Y_ne rfl hn]
        simp only [addX, E, WeierstrassCurve.toAffine, negY, mul_zero, zero_mul, add_zero, sub_zero]
        rw [show y - -y = 2*y by ring]
        calc
          _ = (9*x^4 - 8*x*y^2) / (4*y^2) := by field_simp; ring
          _ = _ := by rw [he]; ring
      rw [hx]
      exact double_x_growth he hy

-- The norms of the x-coordinates along the doubling orbit strictly increase.
private theorem no_rational_prime_torsion (P : E.toAffine.Point) :
    ¬ (addOrderOf P).Prime := by
  intro hp
  have hP : P ≠ 0 := by
    rintro rfl
    exact Nat.not_prime_one (by simpa only [addOrderOf_zero] using hp)
  let Q (n : ℕ) := (2 ^ n : ℕ) • P
  have hsucc (n : ℕ) : Q (n + 1) = Q n + Q n := by
    dsimp [Q]
    rw [pow_succ, mul_nsmul, two_nsmul]
  have hQ (n : ℕ) : Q n ≠ 0 := by
    induction n with
    | zero => simpa [Q] using hP
    | succ n ih => rw [hsucc]; exact (double_point _ ih).1
  have hi : StrictMono (pointNorm ∘ Q) :=
    strictMono_nat_of_lt_succ fun n => by
      simpa only [Function.comp_apply, hsucc] using (double_point _ (hQ n)).2
  let F (n : ℕ) : Fin (addOrderOf P) := ⟨2 ^ n % addOrderOf P, Nat.mod_lt _ hp.pos⟩
  obtain ⟨i, j, hij, hF⟩ := Finite.exists_ne_map_eq_of_infinite F
  have hv := congrArg Fin.val hF
  change 2 ^ i % addOrderOf P = 2 ^ j % addOrderOf P at hv
  apply hij
  apply hi.injective
  change pointNorm (Q i) = pointNorm (Q j)
  unfold Q
  rw [← mod_addOrderOf_nsmul P (2 ^ i), ← mod_addOrderOf_nsmul P (2 ^ j), hv]

private def f : ℚ[X] := X ^ 2 - C (-1)

private theorem f_irred : Irreducible f := by
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  intro x h
  nlinarith [sq_nonneg x]

private instance : Fact (Irreducible f) := ⟨f_irred⟩

private abbrev K := ULift.{u} (AdjoinRoot f)

private instance : NumberField K where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  to_finiteDimensional := by
    letI : Module.Finite ℚ (AdjoinRoot f) := (AdjoinRoot.powerBasis f_irred.ne_zero).finite
    infer_instance

private theorem degree_K : Module.finrank ℚ K = 2 := by
  rw [show Module.finrank ℚ K = Module.finrank ℚ (AdjoinRoot f) from
    (ULift.algEquiv (R := ℚ)).toLinearEquiv.finrank_eq]
  change Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {f}) = 2
  rw [finrank_quotient_span_eq_natDegree, f, natDegree_X_pow_sub_C]

private theorem j_E : E.j = 0 := by
  simp [WeierstrassCurve.j, E, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄]

private theorem torsion_K :
    letI : DecidableEq K := Classical.decEq K
    ∃ P : (E.baseChange K).toAffine.Point,
      addOrderOf P = 3 ∨ addOrderOf P = 5 ∨ addOrderOf P = 7 := by
  classical
  letI : DecidableEq K := Classical.decEq K
  let i : K := ULift.up (AdjoinRoot.root f)
  have hi : i ^ 2 = -1 := by
    apply ULift.down_injective
    change AdjoinRoot.root f ^ 2 = (-1 : AdjoinRoot f)
    have h := AdjoinRoot.eval₂_root f
    change (X ^ 2 - C (-1) : ℚ[X]).eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f) = 0 at h
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h
    exact h.trans ((AdjoinRoot.of f).map_neg 1 |>.trans
      (congrArg Neg.neg (AdjoinRoot.of f).map_one))
  let y : K := 3 * i
  have hy : y ^ 2 = -9 := by
    dsimp [y]
    rw [mul_pow, hi]
    norm_num
  have hn : y ≠ -y := by
    intro h
    have hy0 : y = 0 := by linear_combination (1/2 : K) * h
    rw [hy0] at hy
    norm_num at hy
  let W := (E.baseChange K).toAffine
  have hw : W = (⟨0, 0, 0, 0, -9⟩ : WeierstrassCurve K).toAffine := by
    simp [W, WeierstrassCurve.baseChange, WeierstrassCurve.map, E]
  have hP : W.Nonsingular 0 y := by
    rw [hw, nonsingular_iff, equation_iff]
    simp [WeierstrassCurve.toAffine, hy, hn]
  let P : W.Point := .some 0 y hP
  have hny : y ≠ W.negY 0 y := by
    simpa [hw, negY] using hn
  have hd : P + P = -P := by
    dsimp only [P]
    rw [Point.add_self_of_Y_ne hny, Point.neg_some]
    congr 1 <;> simp [hw, WeierstrassCurve.Affine.slope, negY, hn, addY, negAddY]
  have h3 : (3 : ℕ) • P = 0 := by
    rw [show (3 : ℕ) = 2 + 1 by decide, add_nsmul, two_nsmul, one_nsmul, hd]
    exact neg_add_cancel P
  have h3d := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h3
  have hnP : P ≠ 0 := Point.some_ne_zero hP
  refine ⟨P, Or.inl ?_⟩
  rcases (Nat.dvd_prime Nat.prime_three).mp h3d with h | h
  · exact (hnP (AddMonoid.addOrderOf_eq_one_iff.mp h)).elim
  · exact h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_223510.main) := by
  classical
  intro H
  have HK := H K
  obtain ⟨P, hP, hPl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 K) v3.asIdeal
  letI := hPl
  let v : HeightOneSpectrum (𝓞 K) :=
    ⟨P, hP.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v3.ne_bot P⟩
  have hj : v.valuation K (algebraMap ℚ K E.j) ≤ 1 := by simp [j_E]
  obtain ⟨L, hL, _, hcop, hg⟩ :=
    HK degree_K 3 Nat.prime_three (by decide) v hPl E hj no_rational_prime_torsion torsion_K
  letI := hL
  letI : NumberField L := NumberField.of_module_finite K L
  exact (Nat.prime_three.coprime_iff_not_dvd.mp hcop) (no_extension degree_K v hPl hg)
