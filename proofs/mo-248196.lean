import OMAStatements.S_mo_248196

/-
Crux. For every field K with (3 : K) = 0 and every nonsingular affine
point P on the Weierstrass curve with coefficients (0, 0, 0, -1, 0) over K,
including the point at infinity, if 3 • P = 0 then P = 0.
-/

noncomputable section

open IsDedekindDomain WeierstrassCurve WeierstrassCurve.Affine
open OMA.S_mo_248196
open scoped Classical

private def curve (R : Type*) [CommRing R] : WeierstrassCurve R :=
  ⟨0, 0, 0, -1, 0⟩

private lemma curve_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (curve R).map f = curve S := by
  simp [curve, WeierstrassCurve.map]

private lemma curve_Δ (R : Type*) [CommRing R] : (curve R).Δ = 64 := by
  norm_num [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private lemma curve_elliptic (K : Type*) [Field K] (h : (64 : K) ≠ 0) :
    (curve K).IsElliptic :=
  ⟨by simpa only [curve_Δ, isUnit_iff_ne_zero] using h⟩

private lemma curve_eq {K : Type*} [Field K] {x y : K} :
    (curve K).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - x := by
  rw [equation_iff]
  simp [curve, toAffine, sub_eq_add_neg]

private lemma three_eq {A : Type*} [AddGroup A] (P : A) :
    3 • P = 0 ↔ P + P = -P := by
  rw [show 3 • P = (P + P) + P by simp [succ_nsmul], add_eq_zero_iff_eq_neg]

private lemma point_three_iff {K : Type*} [Field K] {x y : K}
    (h : (curve K).toAffine.Nonsingular x y) (hy : y ≠ -y) :
    3 • (Point.some x y h) = 0 ↔ ((3 * x ^ 2 - 1) / (y - (-y))) ^ 2 = 3 * x := by
  classical
  let W := (curve K).toAffine
  have hy' : y ≠ W.negY x y := by simpa [W, curve, toAffine, negY] using hy
  let l := W.slope x x y y
  have hl : l = (3 * x ^ 2 - 1) / (y - (-y)) := by
    rw [show l = W.slope x x y y from rfl, W.slope_of_Y_ne rfl hy']
    simp [W, curve, toAffine, negY, sub_eq_add_neg]
  have hx : W.addX x x l = l ^ 2 - x - x := by
    simp [W, curve, toAffine, addX]
  rw [← hl, three_eq, Point.add_self_of_Y_ne' hy', neg_inj]
  constructor
  · intro hEq
    have hxEq := congrArg (fun Q : W.Point => Q.xRep 0) hEq
    simp only [Point.xRep_some, Matrix.cons_val_zero] at hxEq
    change W.addX x x l = x at hxEq
    rw [hx] at hxEq
    linear_combination hxEq
  · intro hSq
    have hxEq : W.addX x x l = x := by rw [hx, hSq]; ring
    have hyEq : W.negAddY x x y l = y := by
      rw [negAddY, hxEq, sub_self, mul_zero, zero_add]
    simp only [Point.some.injEq]
    exact ⟨hxEq, hyEq⟩

private lemma reduction_three_torsion (K : Type*) [Field K] (h3 : (3 : K) = 0) :
    ∀ P : (curve K).toAffine.Point, 3 • P = 0 → P = 0 := by
  rintro (_ | ⟨x, y, h⟩) hp
  · rfl
  by_cases hy : y = -y
  · have hy' : y = (curve K).toAffine.negY x y := by
      simpa [curve, toAffine, negY] using hy
    have hdouble := Point.add_self_of_Y_eq (h₁ := h) hy'
    rw [three_eq, hdouble] at hp
    exact neg_eq_zero.mp hp.symm
  · have hsq := (point_three_iff h hy).mp hp
    rw [h3, zero_mul, zero_sub, zero_mul] at hsq
    exact False.elim ((pow_ne_zero 2 (div_ne_zero (neg_ne_zero.mpr one_ne_zero)
      (sub_ne_zero.mpr hy))) hsq)


private lemma exists_place (F : Type*) [Field F] [NumberField F] :
    ∃ v : HeightOneSpectrum (NumberField.RingOfIntegers F), (3 : NumberField.RingOfIntegers F) ∈ v.asIdeal := by
  let I : Ideal ℤ := Ideal.span {(3 : ℤ)}
  haveI : I.IsPrime := Ideal.isPrime_span_singleton_of_prime (by norm_num : Prime (3 : ℤ))
  haveI : I.IsMaximal := Ring.DimensionLEOne.maximalOfPrime (p := I) (by simp [I, Ideal.span_singleton_eq_bot]) inferInstance
  obtain ⟨J, hJ, hOver⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := NumberField.RingOfIntegers F) I
  letI := hJ
  letI := hOver
  have h3 : (3 : NumberField.RingOfIntegers F) ∈ J := by
    have hm : (3 : ℤ) ∈ I := Ideal.subset_span (by simp)
    simpa using (Ideal.mem_of_liesOver J I (3 : ℤ)).mp hm
  exact ⟨⟨J, hJ.isPrime, fun hj => (by norm_num : (3 : NumberField.RingOfIntegers F) ≠ 0)
    (by simpa [hj] using h3)⟩, h3⟩

private lemma supersingular (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (NumberField.RingOfIntegers F)) (hv : (3 : NumberField.RingOfIntegers F) ∈ v.asIdeal) :
    HasSupersingularReductionAt (curve F) 3 v := by
  refine ⟨hv, ?_⟩
  let R := (v.valuation F).integer
  let k := IsLocalRing.ResidueField R
  have hlt := (v.valuation_lt_one_iff_mem (K := F) (3 : NumberField.RingOfIntegers F)).mpr hv
  have h3 : (3 : k) = 0 := by
    rw [← map_ofNat (IsLocalRing.residue R), IsLocalRing.residue_eq_zero_iff]
    exact (Valuation.mem_maximalIdeal_iff F (v.valuation F)).mpr (by exact_mod_cast hlt)
  refine ⟨curve R, 1, by rw [one_smul, curve_map], ?_⟩
  rw [curve_map]
  have h64 : (64 : k) ≠ 0 := by
    have he : (64 : k) = 1 := by
      linear_combination 21 * h3
    rw [he]
    exact one_ne_zero
  refine ⟨curve_elliptic k h64, ?_⟩
  change ∀ P : (((curve k).map (algebraMap k (AlgebraicClosure k))).toAffine.Point),
    3 • P = 0 → P = 0
  rw [curve_map]
  exact reduction_three_torsion (AlgebraicClosure k) (by
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap k (AlgebraicClosure k)) h3)

private lemma exists_coords (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    ∃ x y : K, 3 * x ^ 4 - 6 * x ^ 2 - 1 = 0 ∧ y ^ 2 = x ^ 3 - x := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (4 / 3 : K) zero_lt_two
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (r + 1) zero_lt_two
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 - x) zero_lt_two
  have hr' : 3 * r ^ 2 = 4 := by rw [hr]; norm_num
  refine ⟨x, y, ?_, hy⟩
  linear_combination 3 * (x ^ 2 + r - 1) * hx + hr'

universe u

private lemma exists_number_field :
    ∃ (F : Type u) (_ : Field F) (_ : NumberField F),
      ∃ x y i : F, 3 * x ^ 4 - 6 * x ^ 2 - 1 = 0 ∧ y ^ 2 = x ^ 3 - x ∧ i ^ 2 = -1 := by
  let K := AlgebraicClosure ℚ
  obtain ⟨x, y, hx, hy⟩ := exists_coords K
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) zero_lt_two
  letI : Algebra ℚ K := AlgebraicClosure.instAlgebra ℚ
  have hAlg : Algebra.IsAlgebraic ℚ K := AlgebraicClosure.isAlgebraic ℚ
  let S : Finset K := {x, y, i}
  let F₀ := IntermediateField.adjoin ℚ (S : Set K)
  letI : FiniteDimensional ℚ F₀ :=
    IntermediateField.finiteDimensional_adjoin fun z _ => (hAlg.isAlgebraic z).isIntegral
  -- Use the same number field in the universe of the quantified statement.
  let F := ULift.{u} F₀
  letI : FiniteDimensional ℚ F :=
    (ULift.algEquiv (R := ℚ) (A := F₀)).symm.toLinearEquiv.finiteDimensional
  letI : NumberField F := NumberField.of_module_finite (K := ℚ) F
  let xf : F₀ := ⟨x, IntermediateField.subset_adjoin _ _ (by simp [S])⟩
  let yf : F₀ := ⟨y, IntermediateField.subset_adjoin _ _ (by simp [S])⟩
  let ifld : F₀ := ⟨i, IntermediateField.subset_adjoin _ _ (by simp [S])⟩
  refine ⟨F, inferInstance, inferInstance, ULift.up xf, ULift.up yf, ULift.up ifld, ?_, ?_, ?_⟩
  · apply ULift.down_injective
    apply Subtype.ext
    exact hx
  · apply ULift.down_injective
    apply Subtype.ext
    exact hy
  · apply ULift.down_injective
    apply Subtype.ext
    exact hi

private lemma affine_three_torsion {K : Type*} [Field K] [CharZero K]
    {x y : K} (hx : 3 * x ^ 4 - 6 * x ^ 2 - 1 = 0) (hy : y ^ 2 = x ^ 3 - x) :
    ∃ h : (curve K).toAffine.Nonsingular x y, 3 • (Point.some x y h) = 0 := by
  letI := curve_elliptic K (by norm_num)
  have hn : (curve K).toAffine.Nonsingular x y :=
    equation_iff_nonsingular.mp (curve_eq.mpr hy)
  have hx0 : x ≠ 0 := by
    intro hz
    norm_num [hz] at hx
  have hy0 : y ≠ 0 := by
    intro hz
    rw [hz] at hy
    have hmul : x * (x ^ 2 - 1) = 0 := by
      linear_combination -hy
    have hx2 : x ^ 2 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hx0)
    rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx2] at hx
    norm_num at hx
  have hsign : y ≠ -y := by
    intro he
    have hm : 2 * y = 0 := by linear_combination he
    exact hy0 ((mul_eq_zero.mp hm).resolve_left (by norm_num))
  refine ⟨hn, (point_three_iff hn hsign).mpr ?_⟩
  rw [div_pow, div_eq_iff (pow_ne_zero 2 (sub_ne_zero.mpr hsign))]
  linear_combination -hx - 12 * x * hy

private lemma zmultiples_three {A : Type*} [AddGroup A] {P : A}
    (hP0 : P ≠ 0) (hP3 : 3 • P = 0) (n : ℤ) :
    n • P = 0 ∨ n • P = P ∨ n • P = -P := by
  letI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have ho : addOrderOf P = 3 := addOrderOf_eq_prime hP3 hP0
  rw [← mod_addOrderOf_zsmul, ho]
  change (n % 3) • P = 0 ∨ (n % 3) • P = P ∨ (n % 3) • P = -P
  have hc : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hc with h | h | h
  · exact Or.inl (by simp [h])
  · exact Or.inr (Or.inl (by simp [h]))
  · exact Or.inr (Or.inr (by simpa [h, two_zsmul] using (three_eq P).mp hP3))

private lemma reducible (F : Type*) [Field F] [CharZero F] {x y i : F}
    (hx : 3 * x ^ 4 - 6 * x ^ 2 - 1 = 0) (hy : y ^ 2 = x ^ 3 - x) (hi : i ^ 2 = -1) :
    ¬ IsIrreduciblePTorsion (curve F) 3 := by
  obtain ⟨hP, hP3⟩ := affine_three_torsion hx hy
  have hx' : 3 * (-x) ^ 4 - 6 * (-x) ^ 2 - 1 = 0 := by linear_combination hx
  have hy' : (i * y) ^ 2 = (-x) ^ 3 - (-x) := by linear_combination y ^ 2 * hi - hy
  obtain ⟨hQ, hQ3⟩ := affine_three_torsion hx' hy'
  let P : (curve F).toAffine.Point := Point.some x y hP
  let Q : (curve F).toAffine.Point := Point.some (-x) (i * y) hQ
  have hP0 : P ≠ 0 := Point.some_ne_zero hP
  have hQ0 : Q ≠ 0 := Point.some_ne_zero hQ
  have hdiff : Q.xRep 0 ≠ P.xRep 0 := by
    intro he
    have he' : -x = x := by simpa [P, Q] using he
    have hmul : 2 * x = 0 := by linear_combination -he'
    have hzero : x = 0 := (mul_eq_zero.mp hmul).resolve_left (by norm_num)
    norm_num [hzero] at hx
  let f : (curve F).toAffine.Point →+ GeometricPoints (curve F) :=
    Point.map (W' := (curve F).toAffine) (Algebra.ofId F (AlgebraicClosure F))
  have hf : Function.Injective f := Point.map_injective _
  have hfixed (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
      Point.map (W' := (curve F).toAffine) σ.toAlgHom (f P) = f P := by
    change Point.some (σ (algebraMap F (AlgebraicClosure F) x))
      (σ (algebraMap F (AlgebraicClosure F) y)) _ =
      Point.some (algebraMap F (AlgebraicClosure F) x) (algebraMap F (AlgebraicClosure F) y) _
    simp only [AlgEquiv.commutes]
  -- The rational point generates a subgroup fixed by every Galois element.
  let H := AddSubgroup.zmultiples (f P)
  intro hIrred
  have hle : H ≤ (nsmulAddMonoidHom 3).ker :=
    AddSubgroup.zmultiples_le.mpr (by simpa [P] using congrArg f hP3)
  have hstable (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
      (T : GeometricPoints (curve F)) (hT : T ∈ H) :
      Point.map (W' := (curve F).toAffine) σ.toAlgHom T ∈ H := by
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hT
    rw [map_zsmul, hfixed σ]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨n, rfl⟩
  rcases hIrred.2 H hle hstable with hbot | htop
  · exact (AddSubgroup.zmultiples_ne_bot.mpr (fun he => hP0 (hf (he.trans f.map_zero.symm)))) hbot
  · have hmem : f Q ∈ H := by
      rw [htop]
      simpa [Q] using congrArg f hQ3
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
    have hn' : n • P = Q := hf (by simpa only [map_zsmul] using hn)
    rcases zmultiples_three hP0 hP3 n with h | h | h
    · exact hQ0 (hn'.symm.trans h)
    · exact hdiff (congrArg (fun T : (curve F).toAffine.Point => T.xRep 0) (hn'.symm.trans h))
    · apply hdiff
      rw [hn'.symm.trans h, Point.xRep_neg]


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_248196.main) := by
  intro hall
  obtain ⟨F, hF, hNF, x, y, i, hx, hy, hi⟩ := exists_number_field
  letI : Field F := hF
  letI : NumberField F := hNF
  letI : (curve F).IsElliptic := curve_elliptic F (by norm_num)
  obtain ⟨v, hv⟩ := exists_place F
  exact (reducible F hx hy hi)
    (hall F (curve F) 3 v (by norm_num) (by decide) (supersingular F v hv))
