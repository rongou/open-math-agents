import OMAStatements.S_mo_412191

/-
Crux. For every universe u, let K = ULift.{u} ℝ and let A be
universalInvertibleMatrix K 2. Let g₀₀ : quotientCoordinateRing K 2
have underlying value (A * A.transpose) 0 0. Then
  ∀ q : quotientCoordinateRing K 2, q ≠ 0 →
    ∃ p : quotientCoordinateRing K 2 →+* K,
      p q ≠ 0 ∧ (p g₀₀).down < 0.

For a real matrix B, the complex matrix i B has oriented Gram data
(-(B * B.transpose), -B.det). The imaginary axis is infinite, so a
nonzero polynomial cannot vanish on all such matrices. This lets us
specialize in any nonempty principal open of the quotient.
-/

open AlgebraicGeometry CategoryTheory OMA.S_mo_412191

universe u

private abbrev RealField := ULift.{u} ℝ
private abbrev Indices := Fin 2 × Fin 2
private abbrev Polys := MatrixCoordinates RealField.{u} 2
private abbrev GLRing := GeneralLinearCoordinateRing RealField.{u} 2
private noncomputable abbrev GramRing := quotientCoordinateRing RealField.{u} 2

private noncomputable abbrev detPoly : Polys.{u} :=
  (coordinateMatrix RealField.{u} 2).det

private noncomputable abbrev A : Matrix (Fin 2) (Fin 2) GLRing.{u} :=
  universalInvertibleMatrix RealField.{u} 2

private noncomputable def gramEntry (ij : Indices) : GramRing.{u} :=
  ⟨(A * A.transpose) ij.1 ij.2,
    Algebra.subset_adjoin (Or.inl ⟨ij, rfl⟩)⟩

private noncomputable def toComplex : RealField.{u} →+* ℂ :=
  Complex.ofRealHom.comp ULift.ringEquiv.toRingHom

private lemma detPoly_ne_zero : detPoly.{u} ≠ 0 := by
  let B : Matrix (Fin 2) (Fin 2) RealField.{u} := 1
  let e : Polys.{u} →+* RealField.{u} := MvPolynomial.eval (fun ij => B ij.1 ij.2)
  have he : (coordinateMatrix RealField.{u} 2).map e = B := by
    ext i j
    simp [e, coordinateMatrix]
  have hdet : e detPoly = 1 := by
    rw [RingHom.map_det]
    change ((coordinateMatrix RealField.{u} 2).map e).det = 1
    rw [he, Matrix.det_one]
  intro h
  rw [h, map_zero] at hdet
  exact zero_ne_one hdet

private noncomputable def imagEval (B : Matrix (Fin 2) (Fin 2) ℝ) : Polys.{u} →+* ℂ :=
  MvPolynomial.eval₂Hom toComplex (fun ij => (B ij.1 ij.2 : ℂ) * Complex.I)

private lemma imaginary_evaluation_nonzero (f : Polys.{u}) (hf : f ≠ 0) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ, imagEval B f ≠ 0 := by
  classical
  by_contra! h
  let axis : Set ℂ := Set.range (fun x : ℝ => (x : ℂ) * Complex.I)
  have hi : axis.Infinite := by
    apply Set.infinite_range_of_injective
    intro x y hxy
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hxy)
  have hz : MvPolynomial.map toComplex f = 0 := by
    apply MvPolynomial.funext_set (fun _ => axis) (fun _ => hi)
    intro x hx
    have hx' : ∀ ij, ∃ t : ℝ, (t : ℂ) * Complex.I = x ij :=
      fun ij => hx ij (Set.mem_univ ij)
    choose b hb using hx'
    have he : (fun ij : Indices => (b ij : ℂ) * Complex.I) = x := funext hb
    rw [map_zero, MvPolynomial.eval_map, ← he]
    exact h (fun i j => b (i, j))
  exact hf (MvPolynomial.map_injective toComplex toComplex.injective (by simpa using hz))

private lemma negativeGram_specialization (q : GramRing.{u}) (hq : q ≠ 0) :
    ∃ p : GramRing.{u} →+* RealField.{u},
      p q ≠ 0 ∧ (p (gramEntry (0, 0))).down < 0 := by
  classical
  obtain ⟨r, s, hrs⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers detPoly)
    (q : GLRing.{u})
  have hr : r ≠ 0 := by
    intro h
    rw [h, IsLocalization.mk'_zero] at hrs
    exact hq (Subtype.ext hrs.symm)
  obtain ⟨B, hB⟩ := imaginary_evaluation_nonzero
    (r * detPoly * MvPolynomial.X (0, 0))
    (mul_ne_zero (mul_ne_zero hr detPoly_ne_zero) (MvPolynomial.X_ne_zero _))
  simp only [map_mul, mul_ne_zero_iff] at hB
  obtain ⟨⟨hrB, hdB⟩, hb₀⟩ := hB
  have hb : B 0 0 ≠ 0 := by
    intro h
    apply hb₀
    simp [imagEval, h]
  let F : GLRing.{u} →+* ℂ :=
    IsLocalization.Away.lift detPoly (isUnit_iff_ne_zero.mpr hdB)
  have hF (a : Polys.{u}) : F (algebraMap Polys GLRing a) = imagEval B a :=
    IsLocalization.Away.lift_eq _ _ _
  have hA (i j : Fin 2) : F (A i j) = (B i j : ℂ) * Complex.I := by
    change F (algebraMap Polys GLRing (MvPolynomial.X (i,j))) = _
    rw [hF]
    simp [imagEval]
  have hmul (i j : Fin 2) :
      F ((A * A.transpose) i j) = (-(B i 0 * B j 0 + B i 1 * B j 1) : ℝ) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      map_add, map_mul, hA, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul]
    calc
      _ = ((B i 0 : ℂ) * B j 0 + (B i 1 : ℂ) * B j 1) *
          (Complex.I * Complex.I) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  have hdet : F A.det = (-B.det : ℝ) := by
    simp only [Matrix.det_fin_two, map_sub, map_mul, hA, Complex.ofReal_neg,
      Complex.ofReal_sub, Complex.ofReal_mul]
    calc
      _ = ((B 0 0 : ℂ) * B 1 1 - (B 0 1 : ℂ) * B 1 0) *
          (Complex.I * Complex.I) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  have hdetMap : algebraMap Polys GLRing detPoly = A.det :=
    (algebraMap Polys GLRing).map_det _
  have hinv :
      F (IsLocalization.Away.invSelf (S := GLRing) detPoly) =
        ((-B.det)⁻¹ : ℝ) := by
    have hh := congrArg F (IsLocalization.Away.mul_invSelf (S := GLRing) detPoly)
    rw [map_mul, map_one, hdetMap, hdet] at hh
    rw [Complex.ofReal_inv]
    exact eq_inv_of_mul_eq_one_right hh
  have hreal (x : GramRing.{u}) : F (x : GLRing.{u}) ∈ toComplex.range := by
    have hx := x.property
    unfold quotientCoordinateRing at hx
    refine Algebra.adjoin_induction (p := fun a _ => F a ∈ toComplex.range)
      ?_ ?_ ?_ ?_ hx
    · rintro a (⟨⟨i,j⟩, rfl⟩ | h)
      · exact ⟨ULift.up (-(B i 0 * B j 0 + B i 1 * B j 1)), (hmul i j).symm⟩
      · rcases h with (rfl | h)
        · exact ⟨ULift.up (-B.det), hdet.symm⟩
        · have he : a = IsLocalization.Away.invSelf (S := GLRing) detPoly := h
          subst a
          exact ⟨ULift.up ((-B.det)⁻¹), hinv.symm⟩
    · intro k
      refine ⟨k, ?_⟩
      rw [IsScalarTower.algebraMap_apply RealField Polys GLRing, hF]
      change toComplex k = imagEval B (MvPolynomial.C k)
      simp [imagEval]
    · intro x y _ _ hx hy
      rw [map_add]
      exact toComplex.range.add_mem hx hy
    · intro x y _ _ hx hy
      rw [map_mul]
      exact toComplex.range.mul_mem hx hy
  let restricted : GramRing.{u} →+* toComplex.range :=
    (F.comp (quotientCoordinateRing RealField.{u} 2).val.toRingHom).codRestrict
      toComplex.range hreal
  let e : RealField.{u} ≃+* toComplex.range :=
    RingEquiv.ofLeftInverse (g := fun z : ℂ => ULift.up z.re) (fun _ => rfl)
  let p : GramRing.{u} →+* RealField.{u} := e.symm.toRingHom.comp restricted
  have hp (x : GramRing.{u}) : toComplex (p x) = F x := by
    exact congrArg Subtype.val (e.apply_symm_apply (restricted x))
  refine ⟨p, ?_, ?_⟩
  · intro h
    have hz : F (q : GLRing.{u}) = 0 := by rw [← hp, h, map_zero]
    have he := congrArg F (IsLocalization.mk'_spec (S := GLRing) r s)
    rw [hrs, map_mul, hz, zero_mul, hF] at he
    exact hrB he.symm
  · have he := hp (gramEntry (0,0))
    change ((p (gramEntry (0, 0))).down : ℂ) = F ((A * A.transpose) 0 0) at he
    rw [hmul] at he
    rw [Complex.ofReal_injective he]
    nlinarith [sq_pos_of_ne_zero hb, sq_nonneg (B 0 1)]

private theorem noRealSection :
    ¬ ∃ s : (specialOrthogonalQuotient RealField.{u} 2).RationalMap
        (generalLinearVariety RealField.{u} 2),
      s.compHom (quotientProjection RealField.{u} 2) =
        Scheme.RationalMap.id (specialOrthogonalQuotient RealField.{u} 2) := by
  rintro ⟨s, hs⟩
  obtain ⟨f, rfl⟩ := s.exists_rep
  rw [← Scheme.RationalMap.compHom_toRationalMap, Scheme.RationalMap.id,
    Scheme.PartialMap.toRationalMap_eq_iff] at hs
  obtain ⟨W, hW, hleft, hright, hmaps⟩ := hs
  let X := specialOrthogonalQuotient RealField.{u} 2
  have hleft' : W ≤ f.domain := hleft
  let fOnW := X.homOfLE hleft' ≫ f.hom
  have hfac : fOnW ≫ quotientProjection RealField.{u} 2 = W.ι := by
    dsimp only [fOnW]
    rw [Category.assoc]
    have hright' : W ≤ (⊤ : X.Opens) := hright
    change X.homOfLE hleft' ≫ (f.hom ≫ quotientProjection RealField.{u} 2) =
      X.homOfLE hright' ≫ ((⊤ : X.Opens).ι ≫ 𝟙 X) at hmaps
    rw [Category.comp_id, X.homOfLE_ι hright'] at hmaps
    exact hmaps
  letI : IsDomain GLRing.{u} := Localization.Away.isDomain detPoly_ne_zero
  letI : Nonempty X := (inferInstance : Nonempty (PrimeSpectrum ↥GramRing.{u}))
  let U : Set (PrimeSpectrum ↥GramRing.{u}) := (W : Set X)
  have hUopen : IsOpen U := W.2
  obtain ⟨w, hw⟩ := hW.nonempty
  have hw' : w ∈ U := hw
  obtain ⟨_, ⟨q, rfl⟩, hqw, hqW⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hUopen w hw'
  have hq : q ≠ 0 := by
    intro h
    change q ∉ w.asIdeal at hqw
    rw [h] at hqw
    exact hqw w.asIdeal.zero_mem
  obtain ⟨p, hpq, hpneg⟩ := negativeGram_specialization q hq
  let φ : Spec (CommRingCat.of RealField.{u}) ⟶ specialOrthogonalQuotient RealField.{u} 2 :=
    Spec.map (CommRingCat.ofHom p)
  have hφ : Set.range φ ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    apply hqW
    change PrimeSpectrum RealField.{u} at y
    change p q ∉ y.asIdeal
    rw [show y = ⊥ from Subsingleton.elim _ _, PrimeSpectrum.asIdeal_bot, Ideal.mem_bot]
    exact hpq
  let gScheme := IsOpenImmersion.lift W.ι φ hφ ≫ fOnW
  have hgScheme : gScheme ≫ quotientProjection RealField.{u} 2 = φ := by
    dsimp only [gScheme]
    rw [Category.assoc, hfac, IsOpenImmersion.lift_fac]
  obtain ⟨g, hg⟩ := Spec.map_surjective
    (show Spec (CommRingCat.of RealField.{u}) ⟶ Spec (CommRingCat.of GLRing.{u}) from gScheme)
  have hcomp : CommRingCat.ofHom (quotientCoordinateRing RealField.{u} 2).val.toRingHom ≫ g =
      CommRingCat.ofHom p := by
    apply Spec.map_injective
    rw [Spec.map_comp, hg]
    exact hgScheme
  have hval : g.hom ((A * A.transpose) 0 0) = p (gramEntry (0, 0)) := by
    exact congrArg (fun k : CommRingCat.of GramRing.{u} ⟶ CommRingCat.of RealField.{u} =>
      k.hom (gramEntry (0, 0))) hcomp
  let evalReal : GLRing.{u} →+* ℝ := ULift.ringEquiv.toRingHom.comp g.hom
  have hnonneg : 0 ≤ evalReal ((A * A.transpose) 0 0) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, map_add, map_mul]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  apply not_lt_of_ge hnonneg
  change (g.hom ((A * A.transpose) 0 0)).down < 0
  rw [hval]
  exact hpneg

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412191.main) := by
  intro H
  exact noRealSection (@H RealField inferInstance ⟨fun h => by
    have he : (2 : ℝ) = 0 := congrArg ULift.down h
    norm_num at he⟩ 2)
