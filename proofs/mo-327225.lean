import OMAStatements.S_mo_327225

/-
For every field k, every line bundle on the gluing of the two opposite
small resolutions along the inverse images of the punctured cone, and every
choice of frames on its four standard affine charts, consider the ratio of
the false-chart frame to the true-chart frame on each resolution's standard
overlap. For every choice of nonzero constants c₀, c₁ and natural numbers
m₀, m₁, n₀, n₁ such that the ratio on overlap t times the slope to the
power nₜ equals cₜ times the slope to the power mₜ, the signed exponent
differences satisfy (m₀ - n₀) + (m₁ - n₁) = 0 in the integers.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OMA.S_mo_327225
open LaurentPolynomial
open scoped TensorProduct nonZeroDivisors

universe u

noncomputable section

private theorem unibranch_of_normal_stalks (Y : Scheme.{u})
    (hD : ∀ y : Y, IsDomain (Y.presheaf.stalk y))
    (hN : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) :
    GeometricallyUnibranch Y := by
  intro y
  let R := Y.presheaf.stalk y
  let K := AlgebraicClosure (Y.residueField y)
  letI : Algebra R K := ((algebraMap (Y.residueField y) K).comp (Y.residue y).hom).toAlgebra
  change ∃! _p : PrimeSpectrum (integralClosure R (FractionRing R) ⊗[R] K), True
  letI : IsDomain R := hD y
  letI : IsIntegrallyClosed R := hN y
  let e : integralClosure R (FractionRing R) ≃ₐ[R] R :=
    (Subalgebra.equivOfEq _ _ (IsIntegrallyClosed.integralClosure_eq_bot R _)).trans
      (Algebra.botEquivOfInjective (IsFractionRing.injective R (FractionRing R)))
  let E : integralClosure R (FractionRing R) ⊗[R] K ≃ₐ[R] K :=
    (Algebra.TensorProduct.congr e (AlgEquiv.refl : K ≃ₐ[R] K)).trans
      (Algebra.TensorProduct.lid R K)
  let eSpec := PrimeSpectrum.comapEquiv E.toRingEquiv
  exact ⟨eSpec.symm (IsLocalRing.closedPoint K), trivial, fun z _ =>
    eSpec.injective (Subsingleton.elim _ _)⟩

private theorem unibranch_of_normal_cover (Y : Scheme.{u}) (𝒰 : Y.OpenCover)
    (hD : ∀ i (z : 𝒰.X i), IsDomain ((𝒰.X i).presheaf.stalk z))
    (hN : ∀ i (z : 𝒰.X i), IsIntegrallyClosed ((𝒰.X i).presheaf.stalk z)) :
    GeometricallyUnibranch Y := by
  apply unibranch_of_normal_stalks
  · intro y
    obtain ⟨i, z, rfl⟩ := 𝒰.exists_eq y
    letI := hD i z
    let e := (asIso ((𝒰.f i).stalkMap z)).commRingCatIsoToRingEquiv
    exact e.injective.isDomain e.toRingHom
  · intro y
    obtain ⟨i, z, rfl⟩ := 𝒰.exists_eq y
    letI := hN i z
    exact IsIntegrallyClosed.of_equiv
      (asIso ((𝒰.f i).stalkMap z)).commRingCatIsoToRingEquiv.symm

private theorem isAffine_of_fiber_in_affineOpen {X Y : Scheme.{u}} (f : X ⟶ Y)
    (y : Y) (hy : IsClosed ({y} : Set Y)) (U : X.Opens) (hU : IsAffineOpen U)
    (h : ∀ x : f.fiber y, f.fiberι y x ∈ U) : IsAffine (f.fiber y) := by
  haveI : IsClosedImmersion (f.fiberι y) := by
    apply IsClosedImmersion.of_isPreimmersion
    rw [f.range_fiberι]
    exact hy.preimage f.continuous
  have hr : Set.range (f.fiberι y) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact h x
  let g := IsOpenImmersion.lift U.ι (f.fiberι y) hr
  haveI : IsClosedImmersion (g ≫ U.ι) := by
    rw [IsOpenImmersion.lift_fac]
    infer_instance
  haveI : IsClosedImmersion g := IsClosedImmersion.of_comp g U.ι
  letI : IsAffine U.toScheme := hU
  exact isAffine_of_isAffineHom g

private theorem not_relativelyAmple_of_constant_nonvanishing
    {X Y : Scheme.{u}} (f : X ⟶ Y) (L : LineBundle X) (y : Y)
    (hy : IsClosed ({y} : Set Y)) (V : Y.Opens) (hV : IsAffineOpen V)
    (hyV : y ∈ V) (z : f.fiber y) (hNA : ¬ IsAffine (f.fiber y))
    (hconstant : ∀ (n : ℕ) (s : PowerSection L (f ⁻¹ᵁ V) n),
      f.fiberι y z ∈ (⋃ i : X, (X.basicOpen (s.coeff i) : Set X)) →
        ∀ w : f.fiber y,
          f.fiberι y w ∈ (⋃ i : X, (X.basicOpen (s.coeff i) : Set X))) :
    ¬ RelativelyAmple f L := by
  intro hL
  have hz : f.fiberι y z ∈ f ⁻¹ᵁ V := by
    have hz' : f.fiberι y z ∈ f ⁻¹' ({y} : Set Y) :=
      f.range_fiberι y ▸ Set.mem_range_self z
    change f (f.fiberι y z) ∈ V
    rwa [Set.mem_singleton_iff.mp hz']
  obtain ⟨n, _, s, U, hU, hzU, hEq⟩ := hL V hV _ hz
  apply hNA (isAffine_of_fiber_in_affineOpen f y hy U hU ?_)
  intro w
  rw [← SetLike.mem_coe, hEq]
  exact hconstant n s (hEq ▸ hzU) w

private theorem not_affine_of_proper_over_field {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [IsProper f] [IrreducibleSpace X] [Nontrivial X] : ¬ IsAffine X := by
  intro h
  letI := h
  haveI : IsFinite f := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
  let y : Spec (CommRingCat.of k) := IsLocalRing.closedPoint k
  have hy : f ⁻¹' {y} = (Set.univ : Set X) := by
    ext x
    exact ⟨fun _ => Set.mem_univ _, fun _ => Subsingleton.elim (f x) y⟩
  have hd := f.isDiscrete_preimage_singleton y
  rw [hy] at hd
  have hs := hd.subsingleton_of_isPreirreducible (IrreducibleSpace.isIrreducible_univ X).2
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  exact hab (hs (Set.mem_univ a) (Set.mem_univ b))

private theorem coeff_toLaurent_of_neg {k : Type*} [CommRing k]
    (p : Polynomial k) (i : ℤ) (hi : i < 0) : p.toLaurent.coeff i = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent, Finsupp.mapDomain_of_notMem_range]
  rintro ⟨n, rfl⟩
  exact (not_lt_of_ge (Int.natCast_nonneg n)) hi

private theorem coeff_toLaurent_of_nat {k : Type*} [CommRing k]
    (p : Polynomial k) (n : ℕ) : p.toLaurent.coeff (n : ℤ) = p.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  change (p.toFinsupp.coeff.mapDomain Nat.castEmbedding) (Nat.castEmbedding n) = p.coeff n
  rw [Finsupp.mapDomain_apply Nat.castEmbedding.injective, Polynomial.toFinsupp_apply]

private theorem polynomial_transition_of_nonpositive {k : Type*} [CommRing k] [IsDomain k]
    (p q : Polynomial k) (c : k) (hc : c ≠ 0) (d : ℤ) (hd : d ≤ 0)
    (h : p.toLaurent = invert q.toLaurent * (C c * T d)) :
    p = Polynomial.C (p.coeff 0) ∧ q = Polynomial.C (q.coeff 0) := by
  have hcoeff (i : ℤ) : p.toLaurent.coeff i = q.toLaurent.coeff (d - i) * c := by
    rw [h, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_mul_single_apply, invert_apply]
    congr 2
    change -(i - d) = d - i
    omega
  refine ⟨Polynomial.ext (fun n => ?_), Polynomial.ext (fun n => ?_)⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Polynomial.coeff_C, if_neg (Nat.ne_of_gt hn), ← coeff_toLaurent_of_nat,
        hcoeff, coeff_toLaurent_of_neg _ _ (by omega), zero_mul]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hzero := hcoeff (d - n)
      have heq : d - (d - n) = (n : ℤ) := by omega
      rw [coeff_toLaurent_of_neg _ _ (by omega), heq, coeff_toLaurent_of_nat] at hzero
      rw [Polynomial.coeff_C, if_neg (Nat.ne_of_gt hn)]
      exact (mul_eq_zero.mp hzero.symm).resolve_right hc

private theorem laurent_unit_monomial {k : Type*} [CommRing k] [IsDomain k]
    (u : (LaurentPolynomial k)ˣ) :
    ∃ (c : k) (d : ℤ), IsUnit c ∧ (u : LaurentPolynomial k) = C c * T d := by
  obtain ⟨n, p, hp⟩ := exists_T_pow (u : LaurentPolynomial k)
  obtain ⟨m, q, hq⟩ := exists_T_pow ((u⁻¹ : (LaurentPolynomial k)ˣ) : LaurentPolynomial k)
  have hpq : p * q = Polynomial.X ^ (n + m) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hp, hq, Polynomial.toLaurent_X_pow, Nat.cast_add, T_add]
    calc
      _ = ((u : LaurentPolynomial k) * ↑(u⁻¹)) * (T (n : ℤ) * T (m : ℤ)) := by ring
      _ = _ := by rw [Units.mul_inv, one_mul]
  obtain ⟨j, -, hj⟩ :=
    (dvd_prime_pow (Polynomial.prime_X (R := k)) (n+m)).mp ⟨q, hpq.symm⟩
  obtain ⟨a, ha⟩ := hj.symm
  obtain ⟨c, hc, heq⟩ := Polynomial.isUnit_iff.mp a.isUnit
  refine ⟨c, (j : ℤ) - n, hc, ?_⟩
  calc
    (u : LaurentPolynomial k) = p.toLaurent * T (-(n : ℤ)) := by
      rw [hp, mul_T_assoc, add_neg_cancel, T_zero, mul_one]
    _ = C c * T ((j : ℤ) - n) := by
      rw [← ha, ← heq, map_mul, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C,
        mul_comm (T (j : ℤ)), mul_T_assoc, sub_eq_add_neg]

private theorem opposite_transition_exponents {k : Type*} [CommRing k] [IsDomain k]
    (p q m n t : ℤ) (a b c d e : k)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (h₁ : (AddMonoidAlgebra.single (p, 0, 0) a : AddMonoidAlgebra k (ℤ × ℤ × ℤ)) *
      AddMonoidAlgebra.single (m, m, 0) b = AddMonoidAlgebra.single (0, n, 0) c)
    (h₂ : (AddMonoidAlgebra.single (0, n, 0) c : AddMonoidAlgebra k (ℤ × ℤ × ℤ)) *
      AddMonoidAlgebra.single (0, -q, q) d = AddMonoidAlgebra.single (0, 0, t) e) :
    p + q = 0 := by
  rw [AddMonoidAlgebra.single_mul_single] at h₁ h₂
  have key {g h : ℤ × ℤ × ℤ} {r s : k} (hr : r ≠ 0) (hs : s ≠ 0)
      (hEq : (AddMonoidAlgebra.single g r : AddMonoidAlgebra k (ℤ × ℤ × ℤ)) =
        AddMonoidAlgebra.single h s) : g = h := by
    have hSupport := congrArg (fun z : AddMonoidAlgebra k (ℤ × ℤ × ℤ) => z.coeff.support) hEq
    simpa [Finsupp.support_single _ hr, Finsupp.support_single _ hs] using hSupport
  have hx := key (mul_ne_zero ha hb) hc h₁
  have hy := key (mul_ne_zero hc hd) he h₂
  have e₀ := congrArg Prod.fst hx
  have e₁ := congrArg (fun g : ℤ × ℤ × ℤ => g.2.1) hx
  have e₂ := congrArg (fun g : ℤ × ℤ × ℤ => g.2.1) hy
  change p + m = 0 at e₀
  change 0 + m = n at e₁
  change n + -q = 0 at e₂
  omega

private def trivialLineBundle (X : Scheme.{u}) : LineBundle X where
  trivializingOpen _ := ⊤
  mem_trivializingOpen _ := by trivial
  transition _ _ := 1
  cocycle _ _ _ := by simp [restrictSection]

private theorem projective_of_proper_affine {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsProper f] [IsAffineHom f] : ProjectiveMorphism f := by
  refine ⟨inferInstance, trivialLineBundle X, ?_⟩
  intro V hV x hx
  let s : PowerSection (trivialLineBundle X) (f ⁻¹ᵁ V) 1 :=
    ⟨fun _ => 1, by
      intro i j
      change (X.presheaf.map _).hom 1 =
        ((X.presheaf.map _).hom 1) ^ 1 * (X.presheaf.map _).hom 1
      simp⟩
  have hBasic (i : X) : X.basicOpen (s.coeff i) = f ⁻¹ᵁ V := by
    change X.basicOpen (1 : Γ(X, f ⁻¹ᵁ V ⊓ ⊤)) = f ⁻¹ᵁ V
    rw [X.basicOpen_one, inf_top_eq]
  refine ⟨1, Nat.zero_lt_one, s, f ⁻¹ᵁ V, hV.preimage f, hx, ?_⟩
  ext z
  simp only [Set.mem_iUnion, hBasic]
  exact ⟨fun hz => ⟨z, hz⟩, fun ⟨_, hz⟩ => hz⟩

private theorem isIntegrallyClosed_eqLocus {A B : Type*} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing B] [IsDomain B]
    (f g : A →+* B) (hf : Function.Injective f) :
    IsIntegrallyClosed (f.eqLocus g) := by
  let R := f.eqLocus g
  let F := FractionRing R
  let K := FractionRing A
  let incl : R →+* K := (algebraMap A K).comp R.subtype
  have hincl : Function.Injective incl :=
    (IsFractionRing.injective A K).comp Subtype.val_injective
  let j : F →+* K := IsFractionRing.lift hincl
  have hj (x : R) : j (algebraMap R F x) = algebraMap A K x.val :=
    IsFractionRing.lift_algebraMap hincl x
  apply (isIntegrallyClosed_iff F).mpr
  intro x hx
  have hInt : IsIntegral A (j x) :=
    hx.map_of_comp_eq R.subtype j (RingHom.ext fun a => (hj a).symm)
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hInt
  obtain ⟨r, s, hs, hxs⟩ := IsFractionRing.div_surjective R x
  have hs₀ : s.val ≠ 0 := by
    intro hs₀
    exact nonZeroDivisors.ne_zero hs (Subtype.ext hs₀)
  have hzr : z * s.val = r.val := by
    have eq := congrArg j hxs
    rw [map_div₀, hj, hj, ← hz] at eq
    apply IsFractionRing.injective A K
    rw [map_mul]
    have hsK : algebraMap A K s.val ≠ 0 := fun he =>
      hs₀ ((IsFractionRing.injective A K) (he.trans (map_zero (algebraMap A K)).symm))
    exact ((div_eq_iff hsK).mp eq).symm
  have hzR : z ∈ R := by
    change f z = g z
    apply mul_right_cancel₀ (show f s.val ≠ 0 from fun hz => hs₀ (hf (hz.trans (map_zero f).symm)))
    have hr' : f r.val = g r.val := r.property
    have hs' : f s.val = g s.val := s.property
    calc
      f z * f s.val = f r.val := by rw [← map_mul, hzr]
      _ = g r.val := hr'
      _ = g z * f s.val := by rw [hs', ← map_mul, hzr]
  exact ⟨⟨z, hzR⟩, j.injective ((hj ⟨z, hzR⟩).trans hz)⟩

private theorem spec_stalk_integrallyClosed (R : CommRingCat.{u}) [IsDomain R]
    [IsIntegrallyClosed R] (x : Spec R) : IsIntegrallyClosed ((Spec R).presheaf.stalk x) := by
  change PrimeSpectrum R at x
  letI : x.asIdeal.IsPrime := x.isPrime
  letI : IsIntegrallyClosed (Localization.AtPrime x.asIdeal) :=
    isIntegrallyClosed_of_isLocalization (Localization.AtPrime x.asIdeal) x.asIdeal.primeCompl
      (fun a ha => by
        change a ∉ x.asIdeal at ha
        exact mem_nonZeroDivisors_of_ne_zero (fun he => ha (he ▸ x.asIdeal.zero_mem)))
  exact IsIntegrallyClosed.of_equiv (Spec.stalkIso R x).commRingCatIsoToRingEquiv.symm

private abbrev ConeVars := Bool ⊕ Bool

private abbrev ConeExponents := ConeVars →₀ ℕ

private def rowWeight (m : ConeExponents) : ℕ := m (.inl false) + m (.inl true)

private def colWeight (m : ConeExponents) : ℕ := m (.inr false) + m (.inr true)

private def rowEmbedding : ConeExponents →+ (ConeExponents × ℕ) where
  toFun m := (m, rowWeight m)
  map_zero' := by simp [rowWeight]
  map_add' a b := by simp [rowWeight]; omega

private def colEmbedding : ConeExponents →+ (ConeExponents × ℕ) where
  toFun m := (m, colWeight m)
  map_zero' := by simp [colWeight]
  map_add' a b := by simp [colWeight]; omega

private abbrev rowMap (k : Type u) [Field k] :=
  AddMonoidAlgebra.mapDomainRingHom k rowEmbedding

private abbrev colMap (k : Type u) [Field k] :=
  AddMonoidAlgebra.mapDomainRingHom k colEmbedding

private abbrev coneRing (k : Type u) [Field k] := (rowMap k).eqLocus (colMap k)

private theorem coneRing_integrallyClosed (k : Type u) [Field k] :
    IsIntegrallyClosed (coneRing k) :=
  isIntegrallyClosed_eqLocus (A := MvPolynomial ConeVars k) (rowMap k) (colMap k)
    (AddMonoidAlgebra.mapDomain_injective (fun _ _ h => congrArg Prod.fst h))

private theorem balanced_of_mem_support {k : Type u} [Field k] (f : coneRing k)
    {m : ConeExponents} (hm : m ∈ (MvPolynomial.support f.val)) :
    rowWeight m = colWeight m := by
  classical
  by_contra hne
  have h := congrArg (fun p => AddMonoidAlgebra.coeff p (rowEmbedding m)) f.property
  change (Finsupp.mapDomain rowEmbedding f.val.coeff) (rowEmbedding m) =
    (Finsupp.mapDomain colEmbedding f.val.coeff) (rowEmbedding m) at h
  rw [Finsupp.mapDomain_apply (fun _ _ h => congrArg Prod.fst h),
    Finsupp.mapDomain_of_notMem_range] at h
  · exact MvPolynomial.mem_support_iff.mp hm h
  · rintro ⟨j, hj⟩
    have hjm : j = m := congrArg Prod.fst hj
    subst j
    exact hne (congrArg Prod.snd hj).symm

private def coneMonomial {k : Type u} [Field k] (m : ConeExponents)
    (hm : rowWeight m = colWeight m) (c : k) : coneRing k :=
  ⟨MvPolynomial.monomial m c, by
    change AddMonoidAlgebra.mapDomain rowEmbedding (.single m c) =
      AddMonoidAlgebra.mapDomain colEmbedding (.single m c)
    rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single]
    exact congrArg (fun j => AddMonoidAlgebra.single j c) (Prod.ext rfl hm)⟩

private def entryExponent (i j : Bool) : ConeExponents :=
  Finsupp.single (.inl i) 1 + Finsupp.single (.inr j) 1

private def coneEntry (k : Type u) [Field k] (i j : Bool) : coneRing k :=
  coneMonomial (entryExponent i j) (by cases i <;> cases j <;>
    simp [rowWeight, colWeight, entryExponent, Finsupp.single_apply]) 1

private def coneConstants (k : Type u) [Field k] : k →+* coneRing k where
  toFun c := coneMonomial 0 (by simp [rowWeight, colWeight]) c
  map_one' := rfl
  map_mul' a b := Subtype.ext (by simp [coneMonomial, MvPolynomial.monomial_mul])
  map_zero' := Subtype.ext (by simp [coneMonomial])
  map_add' a b := Subtype.ext (by simp [coneMonomial])

private theorem coneConstants_val (k : Type u) [Field k] (c : k) :
    (coneConstants k c).val = MvPolynomial.monomial 0 c := rfl

private theorem coneEntry_val (k : Type u) [Field k] (i j : Bool) :
    (coneEntry k i j).val = MvPolynomial.monomial (entryExponent i j) 1 := rfl

private theorem coneEntry_val_mul (k : Type u) [Field k] (i j : Bool) :
    (coneEntry k i j).val = MvPolynomial.X (.inl i) * MvPolynomial.X (.inr j) := by
  rw [coneEntry_val]
  simp [entryExponent, MvPolynomial.X, MvPolynomial.monomial_mul]

private def conePresentation (k : Type u) [Field k] :
    MvPolynomial (Bool × Bool) k →+* coneRing k :=
  MvPolynomial.eval₂Hom (coneConstants k) (fun ij => coneEntry k ij.1 ij.2)

private theorem balanced_exponents_generated (m : ConeExponents)
    (hm : rowWeight m = colWeight m) :
    ∃ a b c d : ℕ, m =
      a • entryExponent false false + b • entryExponent false true +
      c • entryExponent true false + d • entryExponent true true := by
  let a := min (m (.inl false)) (m (.inr false))
  let b := m (.inl false) - a
  let c := m (.inr false) - a
  let d := m (.inl true) - c
  refine ⟨a, b, c, d, ?_⟩
  simp only [rowWeight, colWeight] at hm
  ext i
  rcases i with i | i <;> cases i <;>
    simp [entryExponent, Finsupp.single_apply, Finsupp.smul_apply, nsmul_eq_mul,
      a, b, c, d] <;> omega

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem conePresentation_surjective (k : Type u) [Field k] :
    Function.Surjective (conePresentation k) := by
  classical
  intro f
  let mpoly (r : k) (a b c d : ℕ) :
      MvPolynomial (Bool × Bool) k :=
    MvPolynomial.C r * MvPolynomial.X (false, false) ^ a *
      MvPolynomial.X (false, true) ^ b * MvPolynomial.X (true, false) ^ c *
      MvPolynomial.X (true, true) ^ d
  have termPreimage (m : ConeExponents) (hm : m ∈ (MvPolynomial.support f.val)) :
      ∃ g, (conePresentation k g).val = MvPolynomial.monomial m (MvPolynomial.coeff m f.val) := by
    obtain ⟨a, b, c, d, h⟩ := balanced_exponents_generated m (balanced_of_mem_support f hm)
    refine ⟨mpoly (MvPolynomial.coeff m f.val) a b c d, ?_⟩
    simp only [mpoly, map_mul, map_pow, conePresentation, MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂Hom_X', Subring.coe_mul, Subring.coe_pow, coneConstants_val,
      coneEntry_val]
    simp only [MvPolynomial.monomial_pow, one_pow, MvPolynomial.monomial_mul, zero_add, mul_one]
    exact congrArg (fun m' => MvPolynomial.monomial m' (MvPolynomial.coeff m f.val)) h.symm
  choose g hg using termPreimage
  refine ⟨∑ m ∈ (MvPolynomial.support f.val).attach, g m.val m.property, ?_⟩
  apply Subtype.ext
  change (((coneRing k).subtype.comp (conePresentation k)) _) = f.val
  rw [map_sum]
  calc
    _ = ∑ m ∈ (MvPolynomial.support f.val).attach, MvPolynomial.monomial m.val
        (MvPolynomial.coeff m.val f.val) :=
      Finset.sum_congr rfl (fun m _ => hg m.val m.property)
    _ = f.val := (Finset.sum_attach (MvPolynomial.support f.val)
      (fun m => MvPolynomial.monomial m (MvPolynomial.coeff m f.val))).trans
      (MvPolynomial.as_sum f.val).symm

private theorem coneRing_noetherian (k : Type u) [Field k] :
    IsNoetherianRing (coneRing k) :=
  isNoetherianRing_of_surjective _ _ _ (conePresentation_surjective k)

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 120000 in
private def gluingCover {W X Y : Scheme.{u}} (a : W ⟶ X) (b : W ⟶ Y)
    [IsOpenImmersion a] [IsOpenImmersion b] : (pushout a b).OpenCover where
  I₀ := Bool
  X i := if i then Y else X
  f i := by
    cases i
    · exact pushout.inl a b
    · exact pushout.inr a b
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    constructor
    · intro x
      obtain ⟨i, z, hz⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span a b) x
      cases i with
      | none =>
        change W at z
        have hw : a ≫ pushout.inl a b = (pushout.cocone a b).ι.app WalkingSpan.zero :=
          (pushout.cocone a b).condition_zero.symm
        change (pushout.cocone a b).ι.app WalkingSpan.zero z = x at hz
        exact ⟨false, a z, by
          change (pushout.inl a b) (a z) = x
          rw [← Scheme.Hom.comp_apply, hw]
          exact hz⟩
      | some i =>
        cases i
        · exact ⟨false, z, hz⟩
        · exact ⟨true, z, hz⟩
    · intro i
      cases i
      · exact inferInstanceAs (IsOpenImmersion (colimit.ι (span a b) WalkingSpan.left))
      · exact inferInstanceAs (IsOpenImmersion (colimit.ι (span a b) WalkingSpan.right))

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem irreducible_gluing {W X Y : Scheme.{u}} (a : W ⟶ X) (b : W ⟶ Y)
    [IsOpenImmersion a] [IsOpenImmersion b] [Nonempty W]
    [IrreducibleSpace X] [IrreducibleSpace Y] : IrreducibleSpace (↥(pushout a b) : Type u) := by
  have hb : DenseRange b := b.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace b
  have hr : (pushout.inr a b) '' Set.range b ⊆ Set.range (pushout.inl a b) := by
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨a w, congrFun (congrArg (fun g : W ⟶ pushout a b => (g : W → ↥(pushout a b)))
      (pushout.condition (f := a) (g := b))) w⟩
  have h : closure (Set.range (pushout.inl a b)) = Set.univ := by
    refine Set.eq_univ_of_forall fun z => ?_
    obtain ⟨i, x, rfl⟩ := (gluingCover a b).exists_eq z
    cases i
    · exact subset_closure ⟨x, rfl⟩
    · have hs := image_closure_subset_closure_image (pushout.inr a b).continuous
        (s := Set.range b)
      rw [hb.closure_range, Set.image_univ] at hs
      exact closure_mono hr (hs ⟨x, rfl⟩)
  apply (irreducibleSpace_def _).mpr
  change IsIrreducible (Set.univ : Set ↥(pushout a b))
  rw [← h]
  have hh := (IrreducibleSpace.isIrreducible_univ X).image (pushout.inl a b)
      (pushout.inl a b).continuous.continuousOn
  rw [Set.image_univ] at hh
  exact hh.closure

private abbrev cone (k : Type u) [Field k] := Spec (CommRingCat.of (coneRing k))

private def coneResidue (k : Type u) [Field k] : coneRing k →+* k :=
  (MvPolynomial.eval fun _ : ConeVars => 0).comp (coneRing k).subtype

private theorem coneResidue_surjective (k : Type u) [Field k] :
    Function.Surjective (coneResidue k) := by
  intro a
  use coneConstants k a
  change MvPolynomial.eval (fun _ : ConeVars => 0) (MvPolynomial.C a) = a
  simp

private def coneVertex (k : Type u) [Field k] : cone k :=
  PrimeSpectrum.comap (coneResidue k) (IsLocalRing.closedPoint k)

private theorem coneVertex_closed (k : Type u) [Field k] :
    IsClosed ({coneVertex k} : Set (cone k)) :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
    (Ideal.comap_isMaximal_of_surjective (coneResidue k) (coneResidue_surjective k))

private def puncturedCone (k : Type u) [Field k] : (cone k).Opens :=
  ⟨{coneVertex k}ᶜ, (coneVertex_closed k).isOpen_compl⟩

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 120000 in
private abbrev doubledCone (k : Type u) [Field k] :=
  pushout (puncturedCone k).ι (puncturedCone k).ι

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 120000 in
private def doubledConeCover (k : Type u) [Field k] : (doubledCone k).OpenCover :=
  gluingCover (puncturedCone k).ι (puncturedCone k).ι

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem doubledCone_unibranch (k : Type u) [Field k] :
    GeometricallyUnibranch (doubledCone k) := by
  letI := coneRing_integrallyClosed k
  apply unibranch_of_normal_cover _ (doubledConeCover k)
  · intro i z
    suffices ∀ z : cone k, IsDomain ((cone k).presheaf.stalk z) by
      cases i <;> exact this z
    intro z
    change PrimeSpectrum (coneRing k) at z
    haveI : z.asIdeal.IsPrime := z.isPrime
    let e := (Spec.stalkIso (CommRingCat.of (coneRing k)) z).commRingCatIsoToRingEquiv
    exact e.injective.isDomain e.toRingHom
  · intro i z
    cases i <;> exact spec_stalk_integrallyClosed (CommRingCat.of (coneRing k)) z

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem doubledCone_reduced (k : Type u) [Field k] :
    IsReduced (doubledCone k) := by
  letI (i : (doubledConeCover k).I₀) : IsReduced ((doubledConeCover k).X i) := by
    cases i <;> exact inferInstanceAs (IsReduced (cone k))
  exact IsReduced.of_openCover _ (doubledConeCover k)

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem doubledCone_noetherian (k : Type u) [Field k] :
    IsNoetherian (doubledCone k) := by
  letI : Finite (doubledConeCover k).I₀ := inferInstanceAs (Finite Bool)
  letI (i : (doubledConeCover k).I₀) : IsAffine ((doubledConeCover k).X i) := by
    cases i <;> exact inferInstanceAs (IsAffine (cone k))
  letI := coneRing_noetherian k
  apply (isNoetherian_iff_of_finite_affine_openCover (𝒰 := doubledConeCover k)).mpr
  intro i
  cases i <;> exact isNoetherianRing_of_ringEquiv _
    (Scheme.ΓSpecIso (CommRingCat.of (coneRing k))).commRingCatIsoToRingEquiv.symm

private theorem puncturedCone_nonempty (k : Type u) [Field k] :
    Nonempty (puncturedCone k).toScheme := by
  have hmem : coneEntry k false false ∈ (coneVertex k).asIdeal := by
    change coneResidue k (coneEntry k false false) ∈ (IsLocalRing.closedPoint k).asIdeal
    suffices coneResidue k (coneEntry k false false) = 0 by rw [this]; exact Ideal.zero_mem _
    change MvPolynomial.eval (fun _ : ConeVars => 0) (coneEntry k false false).val = 0
    rw [coneEntry_val_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X, zero_mul]
  have hne : coneEntry k false false ≠ 0 := by
    intro h
    have h' := congrArg (fun x : coneRing k => x.val) h
    exact one_ne_zero (MvPolynomial.monomial_eq_zero.mp h')
  let p : PrimeSpectrum (coneRing k) := ⟨⊥, Ideal.bot_prime⟩
  refine ⟨⟨p, ?_⟩⟩
  intro h
  change p = coneVertex k at h
  exact hne (Ideal.mem_bot.mp (h ▸ hmem : coneEntry k false false ∈ p.asIdeal))

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem doubledCone_irreducible (k : Type u) [Field k] :
    IrreducibleSpace (↥(doubledCone k) : Type u) := by
  letI := puncturedCone_nonempty k
  exact irreducible_gluing (puncturedCone k).ι (puncturedCone k).ι

private abbrev resolutionChart (k : Type u) [Field k] := MvPolynomial (Option Bool) k

private abbrev chartSlope (k : Type u) [Field k] : resolutionChart k := MvPolynomial.X none

private abbrev overlapRing (k : Type u) [Field k] := Localization.Away (chartSlope k)

private abbrev overlapIncl (k : Type u) [Field k] :
    resolutionChart k →+* overlapRing k := algebraMap _ _

private abbrev inverseSlope (k : Type u) [Field k] : overlapRing k :=
  IsLocalization.Away.invSelf (chartSlope k)

private theorem slope_mul_inverse (k : Type u) [Field k] :
    overlapIncl k (chartSlope k) * inverseSlope k = 1 :=
  IsLocalization.Away.mul_invSelf (chartSlope k)

private def overlapSwapChart (k : Type u) [Field k] :
    resolutionChart k →+* overlapRing k :=
  MvPolynomial.eval₂Hom ((overlapIncl k).comp MvPolynomial.C)
    (fun i => match i with
      | none => inverseSlope k
      | some j => overlapIncl k (chartSlope k) * overlapIncl k (MvPolynomial.X (some j)))

private theorem overlapSwapChart_unit (k : Type u) [Field k] :
    IsUnit (overlapSwapChart k (chartSlope k)) := by
  rw [overlapSwapChart, MvPolynomial.eval₂Hom_X']
  exact isUnit_iff_exists_inv.mpr ⟨overlapIncl k (chartSlope k), by
    rw [mul_comm]
    exact slope_mul_inverse k⟩

private def overlapSwap (k : Type u) [Field k] : overlapRing k →+* overlapRing k :=
  IsLocalization.Away.lift (chartSlope k) (overlapSwapChart_unit k)

private theorem overlapSwap_apply (k : Type u) [Field k] (x : resolutionChart k) :
    overlapSwap k (overlapIncl k x) = overlapSwapChart k x :=
  IsLocalization.Away.lift_eq (chartSlope k) (overlapSwapChart_unit k) x

private theorem overlapSwap_inverse (k : Type u) [Field k] :
    overlapSwap k (inverseSlope k) = overlapIncl k (chartSlope k) := by
  have h := congrArg (overlapSwap k) (slope_mul_inverse k)
  rw [map_mul, map_one, overlapSwap_apply, overlapSwapChart, MvPolynomial.eval₂Hom_X'] at h
  have hu := slope_mul_inverse k
  calc
    overlapSwap k (inverseSlope k) = 1 * overlapSwap k (inverseSlope k) := (one_mul _).symm
    _ = (overlapIncl k (chartSlope k) * inverseSlope k) * overlapSwap k (inverseSlope k) := by rw [hu]
    _ = overlapIncl k (chartSlope k) := by rw [mul_assoc, h, mul_one]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem overlapSwap_involutive (k : Type u) [Field k] :
    Function.Involutive (overlapSwap k) := by
  have h : (overlapSwap k).comp (overlapSwap k) = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (chartSlope k))
    apply MvPolynomial.ringHom_ext
    · intro a
      change overlapSwap k (overlapSwap k (overlapIncl k (MvPolynomial.C a))) = _
      simp [overlapSwap_apply, overlapSwapChart]
    · intro i
      change overlapSwap k (overlapSwap k (overlapIncl k (MvPolynomial.X i))) =
        overlapIncl k (MvPolynomial.X i)
      cases i with
      | none =>
        rw [overlapSwap_apply, overlapSwapChart, MvPolynomial.eval₂Hom_X']
        exact overlapSwap_inverse k
      | some j =>
        rw [overlapSwap_apply, overlapSwapChart, MvPolynomial.eval₂Hom_X']
        change overlapSwap k (overlapIncl k (chartSlope k) *
          overlapIncl k (MvPolynomial.X (some j))) = _
        rw [map_mul, overlapSwap_apply, overlapSwap_apply]
        simp only [overlapSwapChart, MvPolynomial.eval₂Hom_X']
        rw [← mul_assoc, mul_comm (inverseSlope k), slope_mul_inverse, one_mul]
  intro x
  exact DFunLike.congr_fun h x

private def overlapEquiv (k : Type u) [Field k] : overlapRing k ≃+* overlapRing k :=
  RingEquiv.ofBijective (overlapSwap k) (overlapSwap_involutive k).bijective

private abbrev chartInl (k : Type u) [Field k] :
    Spec (CommRingCat.of (overlapRing k)) ⟶ Spec (CommRingCat.of (resolutionChart k)) :=
  Spec.map (CommRingCat.ofHom (overlapIncl k))

private abbrev chartInr (k : Type u) [Field k] :
    Spec (CommRingCat.of (overlapRing k)) ⟶ Spec (CommRingCat.of (resolutionChart k)) :=
  (Scheme.Spec.mapIso (overlapEquiv k).toCommRingCatIso.op).hom ≫ chartInl k

private abbrev resolutionSpace (k : Type u) [Field k] :=
  pushout (chartInl k) (chartInr k)

private def chartMap (k : Type u) [Field k] (transpose i : Bool) :
    coneRing k →+* resolutionChart k :=
  (MvPolynomial.eval₂Hom MvPolynomial.C (fun v : ConeVars =>
    match (if transpose then v.swap else v) with
    | .inl j => if i = j then 1 else chartSlope k
    | .inr j => MvPolynomial.X (some j))).comp (coneRing k).subtype

private theorem chartMap_entry (k : Type u) [Field k] (t i j l : Bool) :
    chartMap k t i (coneEntry k j l) =
      (if i = (if t then l else j) then 1 else chartSlope k) *
        MvPolynomial.X (some (if t then j else l)) := by
  unfold chartMap
  rw [RingHom.comp_apply]
  change (MvPolynomial.eval₂Hom MvPolynomial.C (fun v : ConeVars =>
    match (if t then v.swap else v) with
    | .inl b => if i = b then 1 else chartSlope k
    | .inr b => MvPolynomial.X (some b))) (coneEntry k j l).val = _
  rw [coneEntry_val_mul, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
  cases t <;> simp [mul_comm]

private theorem chartMap_constants (k : Type u) [Field k] (t i : Bool) (r : k) :
    chartMap k t i (coneConstants k r) = MvPolynomial.C r := by
  change (MvPolynomial.eval₂Hom MvPolynomial.C (fun v : ConeVars =>
    match (if t then v.swap else v) with
    | .inl b => if i = b then 1 else chartSlope k
    | .inr b => MvPolynomial.X (some b))) (MvPolynomial.C r) = _
  rw [MvPolynomial.eval₂Hom_C]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem overlap_chartMap (k : Type u) [Field k] (t : Bool) :
    (overlapIncl k).comp (chartMap k t false) =
      (overlapSwapChart k).comp (chartMap k t true) := by
  apply RingHom.ext
  intro r
  obtain ⟨p, rfl⟩ := conePresentation_surjective k r
  suffices ((overlapIncl k).comp (chartMap k t false)).comp (conePresentation k) =
      ((overlapSwapChart k).comp (chartMap k t true)).comp (conePresentation k) from
    DFunLike.congr_fun this p
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [conePresentation, chartMap_constants, overlapSwapChart]
  · rintro ⟨i, j⟩
    have cancel (x : overlapRing k) : overlapIncl k (chartSlope k) * x * inverseSlope k = x := by
      rw [mul_right_comm, slope_mul_inverse, one_mul]
    simp only [conePresentation, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', chartMap_entry]
    cases t <;> cases i <;> cases j <;>
      simp [overlapSwapChart, cancel, ← mul_assoc, mul_comm (inverseSlope k), slope_mul_inverse]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 120000 in
private def resolutionMap (k : Type u) [Field k] (t : Bool) :
    resolutionSpace k ⟶ cone k :=
  pushout.desc (Spec.map (CommRingCat.ofHom (chartMap k t false)))
    (Spec.map (CommRingCat.ofHom (chartMap k t true))) (by
      change Spec.map _ ≫ Spec.map _ =
        (Spec.map (CommRingCat.ofHom (overlapSwap k)) ≫ Spec.map _) ≫ Spec.map _
      rw [Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      change (overlapIncl k).comp (chartMap k t false) =
        ((overlapSwap k).comp (overlapIncl k)).comp (chartMap k t true)
      rw [overlapSwap, IsLocalization.Away.lift_comp]
      exact overlap_chartMap k t)

private def orientedEntry (k : Type u) [Field k] (t i j : Bool) : coneRing k :=
  if t then coneEntry k j i else coneEntry k i j

private theorem orientedEntry_minor (k : Type u) [Field k] (t i j i' j' : Bool) :
    orientedEntry k t i j * orientedEntry k t i' j' =
      orientedEntry k t i j' * orientedEntry k t i' j := by
  apply Subtype.ext
  simp only [Subring.coe_mul]
  cases t <;> simp only [orientedEntry, Bool.false_eq_true, if_false, if_true, coneEntry_val_mul] <;>
    ring

private theorem chartMap_orientedEntry (k : Type u) [Field k] (t i j l : Bool) :
    chartMap k t i (orientedEntry k t j l) =
      (if i = j then 1 else chartSlope k) * MvPolynomial.X (some l) := by
  cases t <;> simp [orientedEntry, chartMap_entry]

private def chartZeroSection (k : Type u) [Field k] : resolutionChart k →+* Polynomial k :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => match i with
    | none => Polynomial.X
    | some _ => 0)

private theorem chartZeroSection_surjective (k : Type u) [Field k] :
    Function.Surjective (chartZeroSection k) := by
  let e := Polynomial.eval₂RingHom MvPolynomial.C (chartSlope k)
  have h : (chartZeroSection k).comp e = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [chartZeroSection, e]
    · simp [chartZeroSection, e]
  intro z
  exact ⟨e z, DFunLike.congr_fun h z⟩

private theorem coneResidue_entry (k : Type u) [Field k] (i j : Bool) :
    coneResidue k (coneEntry k i j) = 0 := by
  change MvPolynomial.eval (fun _ : ConeVars => 0) (coneEntry k i j).val = 0
  rw [coneEntry_val_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X, zero_mul]

private theorem coneResidue_constants (k : Type u) [Field k] (r : k) :
    coneResidue k (coneConstants k r) = r := by
  change MvPolynomial.eval (fun _ : ConeVars => 0) (MvPolynomial.C r) = r
  simp

private theorem zeroSection_chartMap (k : Type u) [Field k] (t i : Bool) :
    (chartZeroSection k).comp (chartMap k t i) = Polynomial.C.comp (coneResidue k) := by
  apply RingHom.ext
  intro z
  obtain ⟨p, rfl⟩ := conePresentation_surjective k z
  suffices ((chartZeroSection k).comp (chartMap k t i)).comp (conePresentation k) =
      (Polynomial.C.comp (coneResidue k)).comp (conePresentation k) from
    DFunLike.congr_fun this p
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [conePresentation, chartMap_constants, coneResidue_constants, chartZeroSection]
  · rintro ⟨j, l⟩
    by_cases h : i = (if t then l else j) <;>
      simp [conePresentation, chartMap_entry, coneResidue_entry, h, chartZeroSection]

private theorem chartZeroSection_isPushout (k : Type u) [Field k] (t i : Bool) :
    IsPushout (CommRingCat.ofHom (chartMap k t i)) (CommRingCat.ofHom (coneResidue k))
      (CommRingCat.ofHom (chartZeroSection k)) (CommRingCat.ofHom (Polynomial.C (R := k))) := by
  have h : CommRingCat.ofHom (chartMap k t i) ≫ CommRingCat.ofHom (chartZeroSection k) =
      CommRingCat.ofHom (coneResidue k) ≫ CommRingCat.ofHom (Polynomial.C (R := k)) :=
    CommRingCat.hom_ext (zeroSection_chartMap k t i)
  refine ⟨⟨h⟩, ⟨?_⟩⟩
  let c := PushoutCocone.mk _ _ h
  change IsColimit c
  let desc (s : PushoutCocone (CommRingCat.ofHom (chartMap k t i))
      (CommRingCat.ofHom (coneResidue k))) : c.pt ⟶ s.pt :=
    CommRingCat.ofHom (Polynomial.eval₂RingHom s.inr.hom (s.inl (chartSlope k)))
  have facLeft (s : PushoutCocone (CommRingCat.ofHom (chartMap k t i))
      (CommRingCat.ofHom (coneResidue k))) : c.inl ≫ desc s = s.inl := by
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      change Polynomial.eval₂RingHom s.inr.hom (s.inl (chartSlope k))
        (chartZeroSection k (MvPolynomial.C r)) = s.inl (MvPolynomial.C r)
      have hr := congrArg (fun f => (CommRingCat.Hom.hom f) (coneConstants k r)) s.condition
      change s.inl (chartMap k t i (coneConstants k r)) = s.inr (coneResidue k (coneConstants k r)) at hr
      rw [chartMap_constants, coneResidue_constants] at hr
      simpa [c, desc, chartZeroSection] using hr.symm
    · intro j
      change Polynomial.eval₂RingHom s.inr.hom (s.inl (chartSlope k))
        (chartZeroSection k (MvPolynomial.X j)) = s.inl (MvPolynomial.X j)
      cases j with
      | none => simp [c, desc, chartZeroSection]
      | some j =>
        have hj := congrArg (fun f => (CommRingCat.Hom.hom f) (orientedEntry k t i j)) s.condition
        change s.inl (chartMap k t i (orientedEntry k t i j)) =
          s.inr (coneResidue k (orientedEntry k t i j)) at hj
        have hz : coneResidue k (orientedEntry k t i j) = 0 := by
          cases t <;> simp [orientedEntry, coneResidue_entry]
        rw [chartMap_orientedEntry, if_pos rfl, one_mul, hz, map_zero] at hj
        simpa [c, desc, chartZeroSection] using hj.symm
  refine PushoutCocone.isColimitAux c desc facLeft ?_ ?_
  · intro s
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change Polynomial.eval₂RingHom s.inr.hom (s.inl (chartSlope k)) (Polynomial.C x) = s.inr x
    simp
  · intro s m hm
    letI : Epi c.inl := ConcreteCategory.epi_of_surjective _ (chartZeroSection_surjective k)
    apply (cancel_epi c.inl).mp
    exact (hm WalkingSpan.left).trans (facLeft s).symm

private theorem chartZeroSection_isPullback (k : Type u) [Field k] (t i : Bool) :
    IsPullback (Spec.map (CommRingCat.ofHom (chartZeroSection k)))
      (Spec.map (CommRingCat.ofHom (Polynomial.C (R := k))))
      (Spec.map (CommRingCat.ofHom (chartMap k t i)))
      (Spec.map (CommRingCat.ofHom (coneResidue k))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (chartZeroSection_isPushout k t i)

private theorem coneResidue_presentation (k : Type u) [Field k] :
    (coneResidue k).comp (conePresentation k) = MvPolynomial.constantCoeff := by
  rw [← MvPolynomial.eval_zero']
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [conePresentation, coneResidue_constants]
  · rintro ⟨i, j⟩
    simp [conePresentation, coneResidue_entry]

private theorem coneResidue_ker (k : Type u) [Field k] :
    RingHom.ker (coneResidue k) = Ideal.span (Set.range
      (fun ij : Bool × Bool => coneEntry k ij.1 ij.2)) := by
  apply le_antisymm
  · intro z hz
    obtain ⟨p, rfl⟩ := conePresentation_surjective k z
    have hp : MvPolynomial.constantCoeff p = 0 := by
      rw [← coneResidue_presentation k]
      exact hz
    have hm : p ∈ Ideal.span (MvPolynomial.X '' (Set.univ : Set (Bool × Bool)) :
        Set (MvPolynomial (Bool × Bool) k)) := by
      apply MvPolynomial.mem_ideal_span_X_image.mpr
      intro m hs
      by_contra! hall
      have he : m = 0 := by ext i; exact hall i (Set.mem_univ i)
      subst m
      exact (MvPolynomial.mem_support_iff.mp hs) hp
    have him := Ideal.mem_map_of_mem (conePresentation k) hm
    rw [Ideal.map_span, Set.image_image, Set.image_univ] at him
    simpa only [conePresentation, MvPolynomial.eval₂Hom_X'] using him
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact coneResidue_entry k i j


set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem vertex_asIdeal (k : Type u) [Field k] :
    (coneVertex k).asIdeal = RingHom.ker (coneResidue k) := by
  ext a
  change coneResidue k a ∈ IsLocalRing.maximalIdeal k ↔ coneResidue k a = 0
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem punctured_exists_pivot (k : Type u) [Field k] (t : Bool)
    (p : cone k) (hp : p ∈ puncturedCone k) :
    ∃ i j, p ∈ PrimeSpectrum.basicOpen (orientedEntry k t i j) := by
  by_contra! h
  have hincl : (coneVertex k).asIdeal ≤ p.asIdeal := by
    rw [vertex_asIdeal, coneResidue_ker]
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨i, j⟩, rfl⟩
    cases t
    · exact not_not.mp (h i j)
    · exact not_not.mp (h j i)
  exact hp (PrimeSpectrum.ext ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp
    (coneVertex_closed k) |>.eq_of_le p.isPrime.ne_top hincl).symm)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem coneRing_hom_ext (k : Type u) [Field k] (t : Bool)
    {R : Type*} [CommRing R] {f g : coneRing k →+* R}
    (hc : ∀ a, f (coneConstants k a) = g (coneConstants k a))
    (he : ∀ i j, f (orientedEntry k t i j) = g (orientedEntry k t i j)) : f = g := by
  have h : f.comp (conePresentation k) = g.comp (conePresentation k) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa only [conePresentation, RingHom.comp_apply, MvPolynomial.eval₂Hom_C] using hc a
    · rintro ⟨i,j⟩
      cases t
      · simpa only [conePresentation, RingHom.comp_apply, MvPolynomial.eval₂Hom_X',
          orientedEntry, Bool.false_eq_true, if_false] using he i j
      · simpa only [conePresentation, RingHom.comp_apply, MvPolynomial.eval₂Hom_X',
          orientedEntry, if_true] using he j i
  apply RingHom.ext
  intro z
  obtain ⟨q, rfl⟩ := conePresentation_surjective k z
  exact DFunLike.congr_fun h q

private abbrev chartPivot (k : Type u) [Field k] (t i l : Bool) :=
  Localization.Away (chartMap k t i (orientedEntry k t i l))

private abbrev conePivot (k : Type u) [Field k] (t i l : Bool) :=
  Localization.Away (orientedEntry k t i l)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private def pivotInverseBase (k : Type u) [Field k] (t i l : Bool) :
    resolutionChart k →+* conePivot k t i l :=
  MvPolynomial.eval₂Hom ((algebraMap _ _).comp (coneConstants k))
    (fun j => match j with
    | none => algebraMap _ _ (orientedEntry k t (!i) l) *
        IsLocalization.Away.invSelf (S := conePivot k t i l) (orientedEntry k t i l)
    | some j => algebraMap _ _ (orientedEntry k t i j))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem pivotInverseBase_comp (k : Type u) [Field k] (t i l : Bool) :
    (pivotInverseBase k t i l).comp (chartMap k t i) = algebraMap _ _ := by
  let a := algebraMap (coneRing k) (conePivot k t i l)
  let v := IsLocalization.Away.invSelf (S := conePivot k t i l) (orientedEntry k t i l)
  have ha : a (orientedEntry k t i l) * v = 1 := by
    exact IsLocalization.Away.mul_invSelf _
  apply coneRing_hom_ext k t
  · intro c
    simp [chartMap_constants, pivotInverseBase]
  · intro j h
    change pivotInverseBase k t i l (chartMap k t i (orientedEntry k t j h)) =
      a (orientedEntry k t j h)
    rw [chartMap_orientedEntry]
    by_cases hij : i = j
    · subst j
      simp [pivotInverseBase, a]
    · have hj : (!i) = j := by cases i <;> cases j <;> simp_all
      rw [if_neg hij, map_mul]
      simp only [pivotInverseBase, chartSlope, MvPolynomial.eval₂Hom_X']
      change (a (orientedEntry k t (!i) l) * v) * a (orientedEntry k t i h) =
        a (orientedEntry k t j h)
      rw [hj, mul_right_comm, ← map_mul, orientedEntry_minor k t j l i h,
        map_mul, mul_assoc, ha, mul_one]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem pivotInverseBase_unit (k : Type u) [Field k] (t i l : Bool) :
    IsUnit (pivotInverseBase k t i l (chartMap k t i (orientedEntry k t i l))) := by
  change IsUnit (((pivotInverseBase k t i l).comp (chartMap k t i)) _)
  rw [pivotInverseBase_comp]
  exact IsLocalization.map_units (M := Submonoid.powers (orientedEntry k t i l))
    (conePivot k t i l) ⟨_, ⟨1, pow_one _⟩⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private def pivotInverse (k : Type u) [Field k] (t i l : Bool) :
    chartPivot k t i l →+* conePivot k t i l :=
  IsLocalization.Away.lift _ (pivotInverseBase_unit k t i l)

private abbrev pivotForward (k : Type u) [Field k] (t i l : Bool) :
    conePivot k t i l →+* chartPivot k t i l :=
  Localization.awayMap (chartMap k t i) (orientedEntry k t i l)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem pivotForward_apply (k : Type u) [Field k] (t i l : Bool) (z : coneRing k) :
    pivotForward k t i l (algebraMap _ _ z) = algebraMap _ _ (chartMap k t i z) := by
  simp [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem pivotForward_bijective (k : Type u) [Field k] (t i l : Bool) :
    Function.Bijective (pivotForward k t i l) := by
  let a := algebraMap (coneRing k) (conePivot k t i l)
  let b := algebraMap (resolutionChart k) (chartPivot k t i l)
  have hi (x : resolutionChart k) : pivotInverse k t i l (b x) = pivotInverseBase k t i l x :=
    IsLocalization.Away.lift_eq _ _ x
  have hf (x : coneRing k) : pivotForward k t i l (a x) = b (chartMap k t i x) :=
    pivotForward_apply k t i l x
  have hrow (j : Bool) : chartMap k t i (orientedEntry k t i j) = MvPolynomial.X (some j) := by
    rw [chartMap_orientedEntry, if_pos rfl, one_mul]
  have hinv : (pivotInverse k t i l).comp (pivotForward k t i l) = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (orientedEntry k t i l))
    ext x
    change pivotInverse k t i l (pivotForward k t i l (a x)) = a x
    rw [hf, hi]
    exact DFunLike.congr_fun (pivotInverseBase_comp k t i l) x
  have hcomp : (pivotForward k t i l).comp (pivotInverse k t i l) = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (chartMap k t i (orientedEntry k t i l)))
    apply MvPolynomial.ringHom_ext
    · intro c
      change pivotForward k t i l (pivotInverse k t i l (b (MvPolynomial.C c))) = _
      rw [hi]
      simpa only [pivotInverseBase, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
        RingHom.id_apply] using (hf (coneConstants k c)).trans
          (congrArg b (chartMap_constants k t i c))
    · intro j
      change pivotForward k t i l (pivotInverse k t i l (b (MvPolynomial.X j))) =
        b (MvPolynomial.X j)
      rw [hi]
      cases j with
      | some j =>
        simp only [pivotInverseBase, MvPolynomial.eval₂Hom_X']
        change pivotForward k t i l (a (orientedEntry k t i j)) = _
        exact (hf _).trans (congrArg b (hrow j))
      | none =>
        simp only [pivotInverseBase, MvPolynomial.eval₂Hom_X']
        let e := orientedEntry k t i l
        let v := IsLocalization.Away.invSelf (S := conePivot k t i l) e
        change pivotForward k t i l (a (orientedEntry k t (!i) l) * v) =
          b (chartSlope k)
        have hev : a e * v = 1 := IsLocalization.Away.mul_invSelf _
        have hb : b (MvPolynomial.X (some l)) * pivotForward k t i l v = 1 := by
          have h := congrArg (pivotForward k t i l) hev
          change pivotForward k t i l (a (orientedEntry k t i l) * v) = _ at h
          simpa only [map_mul, map_one, hf, hrow] using h
        have hne : i ≠ (!i) := by cases i <;> decide
        have hother : chartMap k t i (orientedEntry k t (!i) l) =
            chartSlope k * MvPolynomial.X (some l) := by
          rw [chartMap_orientedEntry, if_neg hne]
        simp only [map_mul, hf, hother, mul_assoc, hb, mul_one]
  exact ⟨(show Function.LeftInverse (pivotInverse k t i l) (pivotForward k t i l)
    from fun x => DFunLike.congr_fun hinv x).injective,
    (show Function.RightInverse (pivotInverse k t i l) (pivotForward k t i l)
      from fun x => DFunLike.congr_fun hcomp x).surjective⟩

private abbrev constantGluingCover {W X : Scheme.{u}} (a b : W ⟶ X)
    [IsOpenImmersion a] [IsOpenImmersion b] : (pushout a b).OpenCover where
  I₀ := Bool
  X _ := X
  f i := by
    cases i
    · exact pushout.inl a b
    · exact pushout.inr a b
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    constructor
    · intro z
      obtain ⟨i, x, hx⟩ := (gluingCover a b).exists_eq z
      cases i
      · exact ⟨false, x, hx⟩
      · exact ⟨true, x, hx⟩
    · intro i
      cases i
      · exact inferInstanceAs (IsOpenImmersion (colimit.ι (span a b) WalkingSpan.left))
      · exact inferInstanceAs (IsOpenImmersion (colimit.ι (span a b) WalkingSpan.right))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem constantGluingCover_open {W X : Scheme.{u}} (a b : W ⟶ X)
    [IsOpenImmersion a] [IsOpenImmersion b] (i : Bool) :
    IsOpenImmersion ((constantGluingCover a b).f i) := by
  cases i
  · exact inferInstanceAs (IsOpenImmersion (colimit.ι (span a b) WalkingSpan.left))
  · exact inferInstanceAs (IsOpenImmersion (colimit.ι (span a b) WalkingSpan.right))

private abbrev resolutionCover (k : Type u) [Field k] : (resolutionSpace k).OpenCover :=
  constantGluingCover (chartInl k) (chartInr k)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem resolutionCover_map (k : Type u) [Field k] (t i : Bool) :
    (resolutionCover k).f i ≫ resolutionMap k t =
      Spec.map (CommRingCat.ofHom (chartMap k t i)) := by
  cases i
  · change pushout.inl (chartInl k) (chartInr k) ≫ resolutionMap k t = _
    rw [resolutionMap, pushout.inl_desc]
  · change pushout.inr (chartInl k) (chartInr k) ≫ resolutionMap k t = _
    rw [resolutionMap, pushout.inr_desc]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private def resolutionOverlap (k : Type u) [Field k] (i : Bool) :
    Spec (CommRingCat.of (overlapRing k)) ⟶ (resolutionCover k).X i := by
  cases i
  · exact chartInl k
  · exact chartInr k

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem resolutionOverlap_comm (k : Type u) [Field k] (i j : Bool) :
    resolutionOverlap k i ≫ (resolutionCover k).f i =
      resolutionOverlap k j ≫ (resolutionCover k).f j := by
  cases i <;> cases j
  · rfl
  · exact pushout.condition (f := chartInl k) (g := chartInr k)
  · exact (pushout.condition (f := chartInl k) (g := chartInr k)).symm
  · rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem resolutionOverlap_range (k : Type u) [Field k] (i : Bool) :
    Set.range (resolutionOverlap k i) =
      ((PrimeSpectrum.basicOpen (chartSlope k)).1 : Set ((resolutionCover k).X i)) := by
  have h : Set.range (chartInl k) =
      ((PrimeSpectrum.basicOpen (chartSlope k)).1 : Set (Spec (CommRingCat.of (resolutionChart k)))) :=
    PrimeSpectrum.localization_away_comap_range _ _
  cases i
  · exact h
  · change Set.range (chartInr k) = _
    let e := Scheme.Spec.mapIso (overlapEquiv k).toCommRingCatIso.op
    have he : Set.range e.hom = Set.univ := by
      rw [Set.range_eq_univ]
      intro z
      exact ⟨e.inv z, congrFun (congrArg (fun g : _ ⟶ _ => (g : _ → _))
        e.inv_hom_id) z⟩
    change Set.range (chartInl k ∘ e.hom) = _
    rw [Set.range_comp, he, Set.image_univ]
    exact h

private abbrev chartPivotLoc (k : Type u) [Field k] (t i l : Bool) :
    Spec (CommRingCat.of (chartPivot k t i l)) ⟶ (resolutionCover k).X i :=
  Spec.map (CommRingCat.ofHom (algebraMap _ _))

private abbrev conePivotLoc (k : Type u) [Field k] (t i l : Bool) :
    Spec (CommRingCat.of (conePivot k t i l)) ⟶ cone k :=
  Spec.map (CommRingCat.ofHom (algebraMap _ _))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private def pivotSpecIso (k : Type u) [Field k] (t i l : Bool) :
    Spec (CommRingCat.of (chartPivot k t i l)) ≅ Spec (CommRingCat.of (conePivot k t i l)) :=
  Scheme.Spec.mapIso (RingEquiv.ofBijective (pivotForward k t i l)
    (pivotForward_bijective k t i l)).toCommRingCatIso.op

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private def pivotToResolution (k : Type u) [Field k] (t i l : Bool) :
    Spec (CommRingCat.of (conePivot k t i l)) ⟶ resolutionSpace k :=
  (pivotSpecIso k t i l).inv ≫ chartPivotLoc k t i l ≫ (resolutionCover k).f i

private instance pivotToResolution_open (k : Type u) [Field k] (t i l : Bool) :
    IsOpenImmersion (pivotToResolution k t i l) := by
  letI : IsOpenImmersion (chartPivotLoc k t i l) :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of (resolutionChart k))
      (chartMap k t i (orientedEntry k t i l))
  letI : IsOpenImmersion ((resolutionCover k).f i) :=
    constantGluingCover_open (chartInl k) (chartInr k) i
  letI : IsOpenImmersion ((pivotSpecIso k t i l).inv) := inferInstance
  change IsOpenImmersion
    ((pivotSpecIso k t i l).inv ≫ chartPivotLoc k t i l ≫ (resolutionCover k).f i)
  infer_instance

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem chartPivot_square (k : Type u) [Field k] (t i l : Bool) :
    chartPivotLoc k t i l ≫ Spec.map (CommRingCat.ofHom (chartMap k t i)) =
      (pivotSpecIso k t i l).hom ≫ conePivotLoc k t i l := by
  change Spec.map (CommRingCat.ofHom (algebraMap (resolutionChart k) (chartPivot k t i l))) ≫
    Spec.map (CommRingCat.ofHom (chartMap k t i)) =
      Spec.map (CommRingCat.ofHom (pivotForward k t i l)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (coneRing k) (conePivot k t i l)))
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact (pivotForward_apply k t i l x).symm

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem pivotToResolution_fac (k : Type u) [Field k] (t i l : Bool) :
    pivotToResolution k t i l ≫ resolutionMap k t = conePivotLoc k t i l := by
  rw [pivotToResolution, Category.assoc, Category.assoc, resolutionCover_map, chartPivot_square,
    Iso.inv_hom_id_assoc]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem pivot_belongs_to_chart (k : Type u) [Field k] (t i l : Bool)
    (z : resolutionSpace k)
    (hz : resolutionMap k t z ∈ PrimeSpectrum.basicOpen (orientedEntry k t i l)) :
    z ∈ Set.range ((resolutionCover k).f i) := by
  obtain ⟨j, x, rfl⟩ := (resolutionCover k).exists_eq z
  by_cases h : i = j
  · subst j
    exact Set.mem_range_self x
  · change orientedEntry k t i l ∉
      (show PrimeSpectrum (coneRing k) from
        resolutionMap k t ((resolutionCover k).f j x)).asIdeal at hz
    erw [← Scheme.Hom.comp_apply, resolutionCover_map k t j] at hz
    change chartMap k t j (orientedEntry k t i l) ∉
      (show PrimeSpectrum (resolutionChart k) from x).asIdeal at hz
    have h' : j ≠ i := Ne.symm h
    erw [chartMap_orientedEntry k t j i l, if_neg h'] at hz
    have hx : x ∈ ((PrimeSpectrum.basicOpen (chartSlope k)).1 :
        Set ((resolutionCover k).X j)) := by
      intro hs
      exact hz (Ideal.mul_mem_right _ _ hs)
    obtain ⟨w, rfl⟩ := (Set.ext_iff.mp (resolutionOverlap_range k j) x).mpr hx
    refine ⟨resolutionOverlap k i w, ?_⟩
    rw [← Scheme.Hom.comp_apply, resolutionOverlap_comm k i j, Scheme.Hom.comp_apply]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem pivotToResolution_range (k : Type u) [Field k] (t i l : Bool) :
    Set.range (pivotToResolution k t i l) =
      (resolutionMap k t) ⁻¹' ((PrimeSpectrum.basicOpen (orientedEntry k t i l)).1 : Set (cone k)) := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    change orientedEntry k t i l ∉
      (show PrimeSpectrum (coneRing k) from resolutionMap k t (pivotToResolution k t i l w)).asIdeal
    erw [← Scheme.Hom.comp_apply, pivotToResolution_fac k t i l]
    have hloc : Set.range (conePivotLoc k t i l) =
        ((PrimeSpectrum.basicOpen (orientedEntry k t i l)).1 : Set (cone k)) :=
      PrimeSpectrum.localization_away_comap_range _ _
    exact (Set.ext_iff.mp hloc _).mp (Set.mem_range_self w)
  · intro hz
    obtain ⟨x, rfl⟩ := pivot_belongs_to_chart k t i l z hz
    change orientedEntry k t i l ∉
      (show PrimeSpectrum (coneRing k) from
        resolutionMap k t ((resolutionCover k).f i x)).asIdeal at hz
    erw [← Scheme.Hom.comp_apply, resolutionCover_map k t i] at hz
    have hbig : Set.range (chartPivotLoc k t i l) =
        ((PrimeSpectrum.basicOpen (chartMap k t i (orientedEntry k t i l))).1 :
          Set ((resolutionCover k).X i)) :=
      PrimeSpectrum.localization_away_comap_range _ _
    obtain ⟨w, rfl⟩ := (Set.ext_iff.mp hbig x).mpr hz
    refine ⟨(pivotSpecIso k t i l).hom w, ?_⟩
    change ((pivotSpecIso k t i l).hom ≫ pivotToResolution k t i l) w = _
    rw [pivotToResolution, Iso.hom_inv_id_assoc]
    rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem conePivotRange (k : Type u) [Field k] (t i l : Bool) :
    Set.range (conePivotLoc k t i l) =
      ((PrimeSpectrum.basicOpen (orientedEntry k t i l)).1 : Set (cone k)) :=
  PrimeSpectrum.localization_away_comap_range _ _

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem conePivot_in_puncture (k : Type u) [Field k] (t i l : Bool) :
    Set.range (conePivotLoc k t i l) ⊆ Set.range (puncturedCone k).ι := by
  rw [conePivotRange, Scheme.Opens.range_ι]
  intro y hy hv
  change y = coneVertex k at hv
  subst y
  apply hy
  change orientedEntry k t i l ∈ (coneVertex k).asIdeal
  rw [vertex_asIdeal]
  cases t <;> exact coneResidue_entry k _ _

private instance conePivotLoc_open (k : Type u) [Field k] (t i l : Bool) :
    IsOpenImmersion (conePivotLoc k t i l) :=
  Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of (coneRing k))
    (orientedEntry k t i l)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private def pivotToPuncture (k : Type u) [Field k] (t i l : Bool) :
    Spec (CommRingCat.of (conePivot k t i l)) ⟶ (puncturedCone k).toScheme :=
  IsOpenImmersion.lift (puncturedCone k).ι (conePivotLoc k t i l)
    (conePivot_in_puncture k t i l)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem pivotToPuncture_fac (k : Type u) [Field k] (t i l : Bool) :
    pivotToPuncture k t i l ≫ (puncturedCone k).ι = conePivotLoc k t i l :=
  IsOpenImmersion.lift_fac _ _ _

private instance pivotToPuncture_open (k : Type u) [Field k] (t i l : Bool) :
    IsOpenImmersion (pivotToPuncture k t i l) := by
  letI : IsOpenImmersion (pivotToPuncture k t i l ≫ (puncturedCone k).ι) := by
    rw [pivotToPuncture_fac]
    infer_instance
  exact IsOpenImmersion.of_comp _ (puncturedCone k).ι

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private def punctureCover (k : Type u) [Field k] (t : Bool) :
    (puncturedCone k).toScheme.OpenCover where
  I₀ := Bool × Bool
  X p := Spec (CommRingCat.of (conePivot k t p.1 p.2))
  f p := pivotToPuncture k t p.1 p.2
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    constructor
    · intro z
      obtain ⟨i, l, hs⟩ := punctured_exists_pivot k t ((puncturedCone k).ι z) z.2
      obtain ⟨w, hw⟩ := (Set.ext_iff.mp (conePivotRange k t i l) _).mpr hs
      refine ⟨(i,l), w, (puncturedCone k).ι.isOpenEmbedding.injective ?_⟩
      change (puncturedCone k).ι (pivotToPuncture k t i l w) = _
      rwa [← Scheme.Hom.comp_apply, pivotToPuncture_fac]
    · intro p
      exact pivotToPuncture_open k t p.1 p.2

private abbrev resolutionOnPuncture (k : Type u) [Field k] (t : Bool) :=
  pullback (resolutionMap k t) (puncturedCone k).ι

private abbrev resolutionPunctureMap (k : Type u) [Field k] (t : Bool) :
    resolutionOnPuncture k t ⟶ (puncturedCone k).toScheme :=
  pullback.snd (resolutionMap k t) (puncturedCone k).ι

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private def pivotToResolutionOnPuncture (k : Type u) [Field k] (t i l : Bool) :
    Spec (CommRingCat.of (conePivot k t i l)) ⟶ resolutionOnPuncture k t :=
  pullback.lift (pivotToResolution k t i l) (pivotToPuncture k t i l)
    ((pivotToResolution_fac k t i l).trans (pivotToPuncture_fac k t i l).symm)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem pivot_isPullback (k : Type u) [Field k] (t i l : Bool) :
    IsPullback (𝟙 _) (pivotToResolution k t i l) (conePivotLoc k t i l) (resolutionMap k t) := by
  apply IsOpenImmersion.isPullback
  · rw [Category.id_comp, pivotToResolution_fac]
  · ext z
    change resolutionMap k t z ∈ Set.range (conePivotLoc k t i l) ↔
      z ∈ Set.range (pivotToResolution k t i l)
    rw [conePivotRange, pivotToResolution_range]
    rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem pivot_puncture_isPullback (k : Type u) [Field k] (t i l : Bool) :
    IsPullback (𝟙 _) (pivotToResolutionOnPuncture k t i l) (pivotToPuncture k t i l)
      (resolutionPunctureMap k t) := by
  let p := IsPullback.of_hasPullback (resolutionMap k t) (puncturedCone k).ι
  apply IsPullback.of_bot (v₂₁ := pullback.fst (resolutionMap k t) (puncturedCone k).ι)
    (v₂₂ := (puncturedCone k).ι) (h₃₁ := resolutionMap k t) _ _ p.flip
  · unfold pivotToResolutionOnPuncture
    rw [pullback.lift_fst, pivotToPuncture_fac]
    exact pivot_isPullback k t i l
  · rw [Category.id_comp, pivotToResolutionOnPuncture, pullback.lift_snd]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem resolutionPunctureMap_isIso (k : Type u) [Field k] (t : Bool) :
    IsIso (resolutionPunctureMap k t) := by
  change MorphismProperty.isomorphisms Scheme (resolutionPunctureMap k t)
  apply (IsZariskiLocalAtTarget.iff_of_openCover (punctureCover k t)).mpr
  intro p
  let h := (pivot_puncture_isPullback k t p.1 p.2).flip
  change IsIso (pullback.snd (resolutionPunctureMap k t) (pivotToPuncture k t p.1 p.2))
  have he : h.isoPullback.hom ≫ pullback.snd _ _ = 𝟙 _ := h.isoPullback_hom_snd
  letI : IsIso (h.isoPullback.hom ≫ pullback.snd _ _) := by
    rw [he]
    infer_instance
  exact IsIso.of_isIso_comp_left h.isoPullback.hom _

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private def punctureToResolution (k : Type u) [Field k] (t : Bool) :
    (puncturedCone k).toScheme ⟶ resolutionSpace k :=
  letI := resolutionPunctureMap_isIso k t
  inv (resolutionPunctureMap k t) ≫ pullback.fst _ _

private instance punctureToResolution_open (k : Type u) [Field k] (t : Bool) :
    IsOpenImmersion (punctureToResolution k t) := by
  letI := resolutionPunctureMap_isIso k t
  change IsOpenImmersion (inv (resolutionPunctureMap k t) ≫
    pullback.fst (resolutionMap k t) (puncturedCone k).ι)
  infer_instance

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem punctureToResolution_fac (k : Type u) [Field k] (t : Bool) :
    punctureToResolution k t ≫ resolutionMap k t = (puncturedCone k).ι := by
  letI := resolutionPunctureMap_isIso k t
  unfold punctureToResolution
  rw [Category.assoc, pullback.condition]
  exact IsIso.inv_hom_id_assoc _ _

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem punctureToResolution_range (k : Type u) [Field k] (t : Bool) :
    Set.range (punctureToResolution k t) = (resolutionMap k t) ⁻¹' (puncturedCone k).1 := by
  letI := resolutionPunctureMap_isIso k t
  let a := resolutionPunctureMap k t
  have hr : Set.range (inv a) = Set.univ := by
    rw [Set.range_eq_univ]
    intro z
    exact ⟨a z, congrFun (congrArg (fun g : _ ⟶ _ => (g : _ → _)) (IsIso.hom_inv_id a)) z⟩
  change Set.range ((pullback.fst (resolutionMap k t) (puncturedCone k).ι) ∘
    (inv a : _ → _)) = _
  rw [Set.range_comp, hr, Set.image_univ, IsOpenImmersion.range_pullbackFst,
    Scheme.Opens.opensRange_ι]
  rfl

private abbrev counterexampleSpace (k : Type u) [Field k] :=
  pushout (punctureToResolution k false) (punctureToResolution k true)

private abbrev counterexampleCover (k : Type u) [Field k] : (counterexampleSpace k).OpenCover :=
  constantGluingCover (punctureToResolution k false) (punctureToResolution k true)

private abbrev constantDoubledCover (k : Type u) [Field k] : (doubledCone k).OpenCover :=
  constantGluingCover (puncturedCone k).ι (puncturedCone k).ι

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private def counterexampleMap (k : Type u) [Field k] : counterexampleSpace k ⟶ doubledCone k :=
  pushout.desc (resolutionMap k false ≫ (constantDoubledCover k).f false)
    (resolutionMap k true ≫ (constantDoubledCover k).f true) (by
      rw [← Category.assoc, ← Category.assoc, punctureToResolution_fac, punctureToResolution_fac]
      exact pushout.condition (f := (puncturedCone k).ι) (g := (puncturedCone k).ι))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem counterexampleCover_map (k : Type u) [Field k] (t : Bool) :
    (counterexampleCover k).f t ≫ counterexampleMap k =
      resolutionMap k t ≫ (constantDoubledCover k).f t := by
  cases t
  · change pushout.inl (punctureToResolution k false) (punctureToResolution k true) ≫
      counterexampleMap k = _
    rw [counterexampleMap, pushout.inl_desc]
  · change pushout.inr (punctureToResolution k false) (punctureToResolution k true) ≫
      counterexampleMap k = _
    rw [counterexampleMap, pushout.inr_desc]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem gluing_eq_iff {W X : Scheme.{u}} (a b : W ⟶ X)
    [IsOpenImmersion a] [IsOpenImmersion b] (x y : X) :
    pushout.inl a b x = pushout.inr a b y ↔ ∃ z : W, a z = x ∧ b z = y := by
  constructor
  · intro h
    change (colimit.ι (span a b) WalkingSpan.left) x =
      (colimit.ι (span a b) WalkingSpan.right) y at h
    obtain ⟨o, f, g, z, hf, hg⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (span a b)).mp h
    cases o with
    | none =>
      have h₁ : f = WalkingSpan.Hom.fst := Subsingleton.elim _ _
      have h₂ : g = WalkingSpan.Hom.snd := Subsingleton.elim _ _
      subst f
      subst g
      exact ⟨z, hf, hg⟩
    | some i =>
      cases i
      · change WalkingSpan.left ⟶ WalkingSpan.right at g
        exact nomatch g
      · change WalkingSpan.right ⟶ WalkingSpan.left at f
        exact nomatch f
  · rintro ⟨z, rfl, rfl⟩
    exact congrFun (congrArg (fun h : W ⟶ pushout a b => (h : W → _))
      (pushout.condition (f := a) (g := b))) z

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem gluing_cross_range {W X : Scheme.{u}} (a b : W ⟶ X)
    [IsOpenImmersion a] [IsOpenImmersion b] (i j : Bool) (h : i ≠ j) (x : X) :
    (constantGluingCover a b).f j x ∈ Set.range ((constantGluingCover a b).f i) ↔
      x ∈ Set.range (if j then b else a) := by
  cases i <;> cases j
  · exact (h rfl).elim
  · change (∃ y : X, pushout.inl a b y = pushout.inr a b x) ↔ ∃ z : W, b z = x
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, _, hz⟩ := (gluing_eq_iff a b y x).mp hy
      exact ⟨z, hz⟩
    · rintro ⟨z, hz⟩
      exact ⟨a z, (gluing_eq_iff a b (a z) x).mpr ⟨z, rfl, hz⟩⟩
  · change (∃ y : X, pushout.inr a b y = pushout.inl a b x) ↔ ∃ z : W, a z = x
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, hz, _⟩ := (gluing_eq_iff a b x y).mp hy.symm
      exact ⟨z, hz⟩
    · rintro ⟨z, hz⟩
      exact ⟨b z, ((gluing_eq_iff a b x (b z)).mpr ⟨z, hz, rfl⟩).symm⟩
  · exact (h rfl).elim

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem counterexample_pullback (k : Type u) [Field k] (t : Bool) :
    IsPullback ((counterexampleCover k).f t) (resolutionMap k t)
      (counterexampleMap k) ((constantDoubledCover k).f t) := by
  letI : IsOpenImmersion ((constantDoubledCover k).f t) :=
    constantGluingCover_open (puncturedCone k).ι (puncturedCone k).ι t
  letI : IsOpenImmersion ((counterexampleCover k).f t) :=
    constantGluingCover_open (punctureToResolution k false) (punctureToResolution k true) t
  apply IsPullback.flip
  apply IsOpenImmersion.isPullback
  · exact counterexampleCover_map k t
  · ext z
    obtain ⟨i, x, rfl⟩ := (counterexampleCover k).exists_eq z
    change counterexampleMap k ((counterexampleCover k).f i x) ∈
      Set.range ((constantDoubledCover k).f t) ↔
      (counterexampleCover k).f i x ∈ Set.range ((counterexampleCover k).f t)
    rw [← Scheme.Hom.comp_apply, counterexampleCover_map k i, Scheme.Hom.comp_apply]
    by_cases h : t = i
    · subst i
      exact ⟨fun _ => Set.mem_range_self _, fun _ => Set.mem_range_self _⟩
    · rw [gluing_cross_range _ _ _ _ h, gluing_cross_range _ _ _ _ h]
      cases i <;> simp only [Bool.false_eq_true, if_false, if_true, punctureToResolution_range,
        Scheme.Opens.range_ι, Set.mem_preimage]
      all_goals rfl

private theorem resolutionOverlap_nonempty (k : Type u) [Field k] :
    Nonempty (Spec (CommRingCat.of (overlapRing k))) := by
  let p : PrimeSpectrum (resolutionChart k) := ⟨⊥, Ideal.bot_prime⟩
  have hp : p ∈ Set.range (chartInl k) := by
    change p ∈ Set.range (PrimeSpectrum.comap (overlapIncl k))
    rw [PrimeSpectrum.localization_away_comap_range (overlapRing k) (chartSlope k)]
    change chartSlope k ∉ (⊥ : Ideal (resolutionChart k))
    rw [Ideal.mem_bot]
    exact MvPolynomial.X_ne_zero _
  obtain ⟨z, _⟩ := hp
  exact ⟨z⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem resolution_irreducible (k : Type u) [Field k] :
    IrreducibleSpace (↥(resolutionSpace k) : Type u) := by
  letI := resolutionOverlap_nonempty k
  exact irreducible_gluing (chartInl k) (chartInr k)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem counterexample_irreducible (k : Type u) [Field k] :
    IrreducibleSpace (↥(counterexampleSpace k) : Type u) := by
  letI := resolution_irreducible k
  letI := puncturedCone_nonempty k
  exact irreducible_gluing (punctureToResolution k false) (punctureToResolution k true)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem noetherian_of_resolutionCharts {X : Scheme.{u}} (k : Type u) [Field k]
    (𝒰 : X.OpenCover) [Finite 𝒰.I₀]
    (h : ∀ i, 𝒰.X i = Spec (CommRingCat.of (resolutionChart k))) : IsNoetherian X := by
  letI (i : 𝒰.I₀) : IsAffine (𝒰.X i) := by rw [h]; infer_instance
  apply (isNoetherian_iff_of_finite_affine_openCover (𝒰 := 𝒰)).mpr
  intro i
  rw [h]
  exact isNoetherianRing_of_ringEquiv _
    (Scheme.ΓSpecIso (CommRingCat.of (resolutionChart k))).commRingCatIsoToRingEquiv.symm

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem resolution_noetherian (k : Type u) [Field k] : IsNoetherian (resolutionSpace k) :=
  noetherian_of_resolutionCharts k (resolutionCover k) (fun _ => rfl)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem counterexample_noetherian (k : Type u) [Field k] :
    IsNoetherian (counterexampleSpace k) := by
  let 𝒰 := (counterexampleCover k).bind fun _ => resolutionCover k
  letI : Finite 𝒰.I₀ := inferInstanceAs (Finite (Σ _ : Bool, Bool))
  exact noetherian_of_resolutionCharts k 𝒰 (fun _ => rfl)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem resolution_locallyOfFiniteType (k : Type u) [Field k] (t : Bool) :
    LocallyOfFiniteType (resolutionMap k t) := by
  letI (i : (resolutionCover k).I₀) : IsAffine ((resolutionCover k).X i) :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (resolutionChart k))))
  apply HasRingHomProperty.of_source_openCover (P := @LocallyOfFiniteType) (resolutionCover k)
  intro i
  apply HasRingHomProperty.appTop (P := @LocallyOfFiniteType)
  rw [resolutionCover_map, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  apply RingHom.FiniteType.of_comp_finiteType (f := coneConstants k)
  have h : (chartMap k t i).comp (coneConstants k) = MvPolynomial.C :=
    RingHom.ext (chartMap_constants k t i)
  change ((chartMap k t i).comp (coneConstants k)).FiniteType
  rw [h]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem chart_extension (k : Type u) [Field k] (t i : Bool)
    {R K : Type u} [CommRing R] [Field K] (a : R →+* K) (ha : Function.Injective a)
    (β : coneRing k →+* R) (φ : resolutionChart k →+* K)
    (hφ : φ.comp (chartMap k t i) = a.comp β) (s : R) (hs : a s = φ (chartSlope k)) :
    ∃ ψ : resolutionChart k →+* R, a.comp ψ = φ ∧ ψ.comp (chartMap k t i) = β := by
  let ψ : resolutionChart k →+* R := MvPolynomial.eval₂Hom (β.comp (coneConstants k))
    (fun l => match l with
      | none => s
      | some j => β (orientedEntry k t i j))
  have hψ : a.comp ψ = φ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have h := DFunLike.congr_fun hφ (coneConstants k c)
      simp only [RingHom.comp_apply, chartMap_constants] at h
      simpa only [ψ, RingHom.comp_apply, MvPolynomial.eval₂Hom_C] using h.symm
    · intro l
      cases l with
      | none => simpa only [ψ, RingHom.comp_apply, MvPolynomial.eval₂Hom_X'] using hs
      | some j =>
        have h := DFunLike.congr_fun hφ (orientedEntry k t i j)
        have hentry : chartMap k t i (orientedEntry k t i j) = MvPolynomial.X (some j) := by
          rw [chartMap_orientedEntry, if_pos rfl, one_mul]
        simp only [RingHom.comp_apply, hentry] at h
        simpa only [ψ, RingHom.comp_apply, MvPolynomial.eval₂Hom_X'] using h.symm
  refine ⟨ψ, hψ, RingHom.ext fun r => ha ?_⟩
  exact ((DFunLike.congr_fun hψ (chartMap k t i r)).trans (DFunLike.congr_fun hφ r))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem spec_field_factors {K : Type u} [Field K] {X : Scheme.{u}} (𝒰 : X.OpenCover)
    (f : Spec (CommRingCat.of K) ⟶ X) : ∃ i, ∃ g : Spec (CommRingCat.of K) ⟶ 𝒰.X i,
      g ≫ 𝒰.f i = f := by
  let x : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K
  obtain ⟨i, y, hy⟩ := 𝒰.exists_eq (f x)
  have h : Set.range f ⊆ Set.range (𝒰.f i) := by
    rintro z ⟨w, rfl⟩
    rw [Subsingleton.elim w x]
    exact ⟨y, hy⟩
  exact ⟨i, IsOpenImmersion.lift (𝒰.f i) f h, IsOpenImmersion.lift_fac _ _ _⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem specMap_ring_injective {R S : Type u} [CommRing R] [CommRing S]
    {a b : R →+* S} (h : Spec.map (CommRingCat.ofHom a) = Spec.map (CommRingCat.ofHom b)) :
    a = b := by
  have e : (CommRingCat.ofHom a).op = (CommRingCat.ofHom b).op :=
    Scheme.Spec.map_injective h
  exact congrArg (fun f => f.unop.hom) e

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem chartSwap_spec (k : Type u) [Field k] :
    Spec.map (CommRingCat.ofHom (overlapSwapChart k)) = chartInr k := by
  change Spec.map (CommRingCat.ofHom (overlapSwapChart k)) =
    Spec.map (CommRingCat.ofHom (overlapSwap k)) ≫ chartInl k
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  change overlapSwapChart k = (overlapSwap k).comp (overlapIncl k)
  rw [overlapSwap, IsLocalization.Away.lift_comp]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem chart_swap_gluing (k : Type u) [Field k] (i : Bool) :
    chartInl k ≫ (resolutionCover k).f i =
      Spec.map (CommRingCat.ofHom (overlapSwapChart k)) ≫ (resolutionCover k).f (!i) := by
  rw [chartSwap_spec]
  cases i
  · exact resolutionOverlap_comm k false true
  · let e := Scheme.Spec.mapIso (overlapEquiv k).toCommRingCatIso.op
    have hs : e.hom ≫ e.hom = 𝟙 _ := by
      change Spec.map (CommRingCat.ofHom (overlapSwap k)) ≫
        Spec.map (CommRingCat.ofHom (overlapSwap k)) = 𝟙 _
      rw [← Spec.map_comp, ← Spec.map_id]
      congr 1
      exact CommRingCat.hom_ext (RingHom.ext (overlapSwap_involutive k))
    change chartInl k ≫ (resolutionCover k).f true =
      (e.hom ≫ chartInl k) ≫ (resolutionCover k).f false
    have hc := congrArg (fun g => e.hom ≫ g) (resolutionOverlap_comm k true false)
    change e.hom ≫ (e.hom ≫ chartInl k) ≫ (resolutionCover k).f true =
      e.hom ≫ chartInl k ≫ (resolutionCover k).f false at hc
    simpa only [Category.assoc, ← Category.assoc e.hom e.hom, hs, Category.id_comp] using hc

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem chart_unit_switch (k : Type u) [Field k] (i : Bool)
    {R : Type u} [CommRing R] (φ : resolutionChart k →+* R) (h : IsUnit (φ (chartSlope k))) :
    ∃ φ' : resolutionChart k →+* R,
      φ (chartSlope k) * φ' (chartSlope k) = 1 ∧
      Spec.map (CommRingCat.ofHom φ') ≫ (resolutionCover k).f (!i) =
        Spec.map (CommRingCat.ofHom φ) ≫ (resolutionCover k).f i := by
  let F : overlapRing k →+* R := IsLocalization.Away.lift (chartSlope k) h
  have hf : F.comp (overlapIncl k) = φ := IsLocalization.Away.lift_comp _ _
  refine ⟨F.comp (overlapSwapChart k), ?_, ?_⟩
  · change φ (chartSlope k) * F (overlapSwapChart k (chartSlope k)) = _
    rw [overlapSwapChart, MvPolynomial.eval₂Hom_X']
    have he : φ (chartSlope k) * F (inverseSlope k) = 1 := by
      have he := congrArg F (slope_mul_inverse k)
      simpa only [map_mul, map_one, ← RingHom.comp_apply, hf] using he
    exact he
  · change Spec.map (CommRingCat.ofHom (F.comp (overlapSwapChart k))) ≫ _ = _
    have hc := congrArg (fun g => Spec.map (CommRingCat.ofHom F) ≫ g) (chart_swap_gluing k i)
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp] at hc
    change Spec.map (CommRingCat.ofHom (F.comp (overlapIncl k))) ≫ _ = _ at hc
    rw [hf] at hc
    exact hc.symm

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem chart_extension_switch (k : Type u) [Field k] (i : Bool)
    {K : Type u} [Field K] (φ : resolutionChart k →+* K) (h : φ (chartSlope k) ≠ 0) :
    ∃ φ' : resolutionChart k →+* K,
      φ' (chartSlope k) = (φ (chartSlope k))⁻¹ ∧
      Spec.map (CommRingCat.ofHom φ') ≫ (resolutionCover k).f (!i) =
        Spec.map (CommRingCat.ofHom φ) ≫ (resolutionCover k).f i := by
  obtain ⟨φ', hφ', hg⟩ := chart_unit_switch k i φ (isUnit_iff_ne_zero.mpr h)
  refine ⟨φ', ?_, hg⟩
  apply mul_left_cancel₀ h
  rw [hφ', mul_inv_cancel₀ h]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem resolution_valuative_exists (k : Type u) [Field k] (t : Bool) :
    ValuativeCriterion.Existence (resolutionMap k t) := by
  intro S
  obtain ⟨i, f, hf⟩ := spec_field_factors (resolutionCover k) S.i₁
  let β := (Scheme.Spec.preimage S.i₂).unop.hom
  let φ := (Scheme.Spec.preimage f).unop.hom
  have hβ : Spec.map (CommRingCat.ofHom β) = S.i₂ := Scheme.Spec.map_preimage _
  have hφ : Spec.map (CommRingCat.ofHom φ) ≫ (resolutionCover k).f i = S.i₁ := by
    change Scheme.Spec.map (Scheme.Spec.preimage f) ≫ _ = _
    rw [Scheme.Spec.map_preimage, hf]
  have liftOfInteger (j : Bool) (θ : resolutionChart k →+* S.K)
      (hθ : Spec.map (CommRingCat.ofHom θ) ≫ (resolutionCover k).f j = S.i₁)
      (hInt : IsLocalization.IsInteger S.R (θ (chartSlope k))) : S.commSq.HasLift := by
    obtain ⟨s, hs⟩ := hInt
    have he := S.commSq.w
    rw [← hθ, Category.assoc, resolutionCover_map, ← hβ, ← Spec.map_comp, ← Spec.map_comp] at he
    have hm : θ.comp (chartMap k t j) = (algebraMap S.R S.K).comp β :=
      specMap_ring_injective he
    obtain ⟨ψ, hψ, hc⟩ := chart_extension k t j _ (IsFractionRing.injective S.R S.K) β θ hm s hs
    refine ⟨⟨Spec.map (CommRingCat.ofHom ψ) ≫ (resolutionCover k).f j, ?_, ?_⟩⟩
    · rw [← Category.assoc, ← Spec.map_comp]
      change Spec.map (CommRingCat.ofHom ((algebraMap S.R S.K).comp ψ)) ≫ _ = _
      rw [hψ, hθ]
    · rw [Category.assoc, resolutionCover_map, ← Spec.map_comp]
      change Spec.map (CommRingCat.ofHom (ψ.comp (chartMap k t j))) = _
      rw [hc, hβ]
  by_cases h : φ (chartSlope k) = 0
  · exact liftOfInteger i φ hφ ⟨0, (map_zero _).trans h.symm⟩
  obtain hi | hi := ValuationRing.isInteger_or_isInteger S.R (φ (chartSlope k))
  · exact liftOfInteger i φ hφ hi
  · obtain ⟨φ', hs, hφ'⟩ := chart_extension_switch k i φ h
    exact liftOfInteger (!i) φ' (hφ'.trans hφ) (hs.symm ▸ hi)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem spec_local_factors {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (𝒰 : X.OpenCover) (f : Spec (CommRingCat.of R) ⟶ X) :
    ∃ i, ∃ g : Spec (CommRingCat.of R) ⟶ 𝒰.X i, g ≫ 𝒰.f i = f := by
  let x : Spec (CommRingCat.of R) := IsLocalRing.closedPoint R
  obtain ⟨i, y, hy⟩ := 𝒰.exists_eq (f x)
  have h : Set.range f ⊆ Set.range (𝒰.f i) := by
    rintro z ⟨w, rfl⟩
    have hs : f w ⤳ f x := (IsLocalRing.specializes_closedPoint w).map f.continuous
    exact hs.mem_open (𝒰.f i).isOpenEmbedding.isOpen_range ⟨y, hy⟩
  exact ⟨i, IsOpenImmersion.lift (𝒰.f i) f h, IsOpenImmersion.lift_fac _ _ _⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem chart_generic_slope_ne_zero (k : Type u) [Field k] (i j : Bool)
    (hij : i ≠ j) {K : Type u} [Field K] (a b : resolutionChart k →+* K)
    (h : Spec.map (CommRingCat.ofHom a) ≫ (resolutionCover k).f i =
      Spec.map (CommRingCat.ofHom b) ≫ (resolutionCover k).f j) : a (chartSlope k) ≠ 0 := by
  let x : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K
  have hp : (resolutionCover k).f i (Spec.map (CommRingCat.ofHom a) x) ∈
      Set.range ((resolutionCover k).f j) := by
    refine ⟨Spec.map (CommRingCat.ofHom b) x, ?_⟩
    exact (congrFun (congrArg (fun g : Spec (CommRingCat.of K) ⟶ resolutionSpace k =>
      (g : _ → _)) h) x).symm
  have hn := (gluing_cross_range (chartInl k) (chartInr k) j i (Ne.symm hij) _).mp hp
  have hRange : Set.range (if i then chartInr k else chartInl k) =
      (PrimeSpectrum.basicOpen (chartSlope k)).1 := by
    cases i
    · rw [if_neg Bool.false_ne_true]
      exact resolutionOverlap_range k false
    · rw [if_pos rfl]
      exact resolutionOverlap_range k true
  rw [hRange] at hn
  change a (chartSlope k) ∉ x.asIdeal at hn
  exact fun he => hn (he ▸ x.asIdeal.zero_mem)

private theorem resolution_local_hom_ext (k : Type u) [Field k]
    {R K : Type u} [CommRing R] [IsLocalRing R] [Field K]
    (a : R →+* K) (ha : Function.Injective a)
    (f g : Spec (CommRingCat.of R) ⟶ resolutionSpace k)
    (h : Spec.map (CommRingCat.ofHom a) ≫ f = Spec.map (CommRingCat.ofHom a) ≫ g) : f = g := by
  letI (i : Bool) : IsOpenImmersion ((resolutionCover k).f i) :=
    constantGluingCover_open (chartInl k) (chartInr k) i
  obtain ⟨i, f', hf⟩ := spec_local_factors (resolutionCover k) f
  obtain ⟨j, g', hg⟩ := spec_local_factors (resolutionCover k) g
  let ψ := (Scheme.Spec.preimage f').unop.hom
  let θ := (Scheme.Spec.preimage g').unop.hom
  have hf' : Spec.map (CommRingCat.ofHom ψ) ≫ (resolutionCover k).f i = f := by
    change Scheme.Spec.map (Scheme.Spec.preimage f') ≫ _ = _
    rw [Scheme.Spec.map_preimage, hf]
  have hg' : Spec.map (CommRingCat.ofHom θ) ≫ (resolutionCover k).f j = g := by
    change Scheme.Spec.map (Scheme.Spec.preimage g') ≫ _ = _
    rw [Scheme.Spec.map_preimage, hg]
  have hK : Spec.map (CommRingCat.ofHom (a.comp ψ)) ≫ (resolutionCover k).f i =
      Spec.map (CommRingCat.ofHom (a.comp θ)) ≫ (resolutionCover k).f j := by
    rw [← hf', ← hg', ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp] at h
    exact h
  have sameChart (l : Bool) (p q : resolutionChart k →+* R)
      (he : Spec.map (CommRingCat.ofHom (a.comp p)) ≫ (resolutionCover k).f l =
        Spec.map (CommRingCat.ofHom (a.comp q)) ≫ (resolutionCover k).f l) : p = q := by
    have hpq := specMap_ring_injective ((cancel_mono ((resolutionCover k).f l)).1 he)
    exact RingHom.ext fun z => ha (DFunLike.congr_fun hpq z)
  by_cases hij : i = j
  · subst j
    have hpq := sameChart i ψ θ hK
    exact hf'.symm.trans (hpq ▸ hg')
  have hne := chart_generic_slope_ne_zero k i j hij (a.comp ψ) (a.comp θ) hK
  have he : (!i) = j := by cases i <;> cases j <;> simp_all
  obtain ⟨φ, hφ, hs⟩ := chart_unit_switch k i (a.comp ψ) (isUnit_iff_ne_zero.mpr hne)
  rw [he] at hs
  have hφθ := specMap_ring_injective ((cancel_mono ((resolutionCover k).f j)).1 (hs.trans hK))
  rw [hφθ] at hφ
  have hunit : IsUnit (ψ (chartSlope k)) := by
    have hm : ψ (chartSlope k) * θ (chartSlope k) = 1 := by
      apply ha
      rw [map_mul, map_one]
      exact hφ
    exact ⟨⟨ψ (chartSlope k), θ (chartSlope k), hm, by rwa [mul_comm]⟩, rfl⟩
  obtain ⟨ψ', _, hψ'⟩ := chart_unit_switch k i ψ hunit
  rw [he] at hψ'
  have hψ'K := congrArg (fun b => Spec.map (CommRingCat.ofHom a) ≫ b) hψ'
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp] at hψ'K
  have hψ'θ := sameChart j ψ' θ (hψ'K.trans hK)
  rw [hψ'θ] at hψ'
  exact hf'.symm.trans (hψ'.symm.trans hg')

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem resolution_valuative_unique (k : Type u) [Field k] (t : Bool) :
    ValuativeCriterion.Uniqueness (resolutionMap k t) := by
  intro S
  constructor
  intro f g
  ext
  exact resolution_local_hom_ext k (algebraMap S.R S.K) (IsFractionRing.injective S.R S.K)
    f.l g.l (f.fac_left.trans g.fac_left.symm)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem resolution_proper (k : Type u) [Field k] (t : Bool) :
    IsProper (resolutionMap k t) := by
  letI := resolution_noetherian k
  letI := resolution_locallyOfFiniteType k t
  have h : ValuativeCriterion.Existence (resolutionMap k t) := resolution_valuative_exists k t
  have h' : ValuativeCriterion.Uniqueness (resolutionMap k t) := resolution_valuative_unique k t
  letI := UniversallyClosed.of_valuativeCriterion _ h
  letI := IsSeparated.of_valuativeCriterion _ h'
  exact ⟨⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem counterexample_proper (k : Type u) [Field k] :
    IsProper (counterexampleMap k) := by
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @IsProper) (constantDoubledCover k)]
  intro t
  have h := counterexample_pullback k t
  change IsProper (pullback.snd (counterexampleMap k) ((constantDoubledCover k).f t))
  apply (MorphismProperty.cancel_left_of_respectsIso (P := @IsProper) h.isoPullback.hom _).1
  rw [h.isoPullback_hom_snd]
  exact resolution_proper k t

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem counterexample_puncture_isPullback (k : Type u) [Field k] (t : Bool) :
    IsPullback (punctureToResolution k t ≫ (counterexampleCover k).f t) (𝟙 _)
      (counterexampleMap k) ((puncturedCone k).ι ≫ (constantDoubledCover k).f t) := by
  have h : IsPullback (punctureToResolution k t) (𝟙 _) (resolutionMap k t)
      (puncturedCone k).ι := by
    apply IsPullback.flip
    apply IsOpenImmersion.isPullback
    · rw [punctureToResolution_fac, Category.id_comp]
    · ext x
      change resolutionMap k t x ∈ Set.range (puncturedCone k).ι ↔
        x ∈ Set.range (punctureToResolution k t)
      rw [punctureToResolution_range, Scheme.Opens.range_ι]
      rfl
  exact h.paste_horiz (counterexample_pullback k t)

private theorem spec_surjective_residue_isIso {R k : Type u} [CommRing R] [Field k]
    (β : R →+* k) (hβ : Function.Surjective β) :
    IsIso (Spec.map (Scheme.descResidueField
      (Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom β))))) := by
  let f := Spec.map (CommRingCat.ofHom β)
  let x := f (IsLocalRing.closedPoint k)
  let q := Scheme.descResidueField (Scheme.stalkClosedPointTo f)
  have hg := Scheme.germ_stalkClosedPointTo_Spec (CommRingCat.ofHom β)
  have hs : Function.Surjective (Scheme.stalkClosedPointTo f) := by
    intro a
    obtain ⟨b, rfl⟩ := hβ a
    let c := (Scheme.ΓSpecIso (CommRingCat.of R)).inv b
    refine ⟨(Spec (CommRingCat.of R)).presheaf.germ ⊤ x trivial c, ?_⟩
    have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hg) c
    change Scheme.stalkClosedPointTo f ((Spec (CommRingCat.of R)).presheaf.germ ⊤ x trivial c) =
      β ((Scheme.ΓSpecIso (CommRingCat.of R)).hom c) at h
    rw [h]
    congr 1
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv_hom_id) b
  have hq : Function.Surjective q := by
    intro a
    obtain ⟨b, rfl⟩ := hs a
    refine ⟨(Spec (CommRingCat.of R)).residue x b, ?_⟩
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.residue_descResidueField
      (Scheme.stalkClosedPointTo f))) b
  let e := RingEquiv.ofBijective q.hom ⟨q.hom.injective, hq⟩
  change IsIso (Scheme.Spec.map e.toCommRingCatIso.op.hom)
  infer_instance

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem overlap_unit_monomial (k : Type u) [Field k] (u : (overlapRing k)ˣ) :
    ∃ (c : k) (m n : ℕ), IsUnit c ∧
      ↑u * overlapIncl k (chartSlope k) ^ n =
        overlapIncl k (MvPolynomial.C c) * overlapIncl k (chartSlope k) ^ m := by
  let a := overlapIncl k
  let s := chartSlope k
  obtain ⟨⟨p, r⟩, hp⟩ := IsLocalization.surj (Submonoid.powers s) (u : overlapRing k)
  obtain ⟨⟨q, r'⟩, hq⟩ := IsLocalization.surj (Submonoid.powers s)
    ((u⁻¹ : (overlapRing k)ˣ) : overlapRing k)
  obtain ⟨n, hn⟩ := r.property
  obtain ⟨n', hn'⟩ := r'.property
  change (u : overlapRing k) * a r.val = a p at hp
  change ((u⁻¹ : (overlapRing k)ˣ) : overlapRing k) * a r'.val = a q at hq
  rw [← hn, map_pow] at hp
  rw [← hn', map_pow] at hq
  have hinj : Function.Injective a := IsLocalization.injective (overlapRing k)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (MvPolynomial.X_ne_zero none))
  have hpq : p * q = s ^ (n + n') := by
    apply hinj
    rw [map_mul, ← hp, ← hq, map_pow, pow_add]
    calc
      _ = (↑u * ↑(u⁻¹) : overlapRing k) * (a s ^ n * a s ^ n') := by ring
      _ = _ := by rw [Units.mul_inv, one_mul]
  obtain ⟨m, _, hm⟩ := (dvd_prime_pow (MvPolynomial.X_prime (R := k) (i := (none : Option Bool)))
    (n + n')).mp ⟨q, hpq.symm⟩
  obtain ⟨v, hv⟩ := hm.symm
  obtain ⟨c, hc, hc'⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp v.isUnit
  refine ⟨c, m, n, hc, ?_⟩
  change (u : overlapRing k) * a s ^ n = a (MvPolynomial.C c) * a s ^ m
  rw [hp, ← hv, hc', map_mul, map_pow, mul_comm]

private abbrev vertexMap (k : Type u) [Field k] : Spec (CommRingCat.of k) ⟶ cone k :=
  Spec.map (CommRingCat.ofHom (coneResidue k))

private abbrev vertexFiber (k : Type u) [Field k] (t : Bool) :=
  pullback (resolutionMap k t) (vertexMap k)

private abbrev polyChart (k : Type u) [Field k] := Spec (CommRingCat.of (Polynomial k))

private abbrev polyStructuralMap (k : Type u) [Field k] : polyChart k ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (Polynomial.C (R := k)))

private abbrev chartZeroImmersion (k : Type u) [Field k] :
    polyChart k ⟶ Spec (CommRingCat.of (resolutionChart k)) :=
  Spec.map (CommRingCat.ofHom (chartZeroSection k))

private def vertexFiberChart (k : Type u) [Field k] (t i : Bool) :
    polyChart k ⟶ vertexFiber k t :=
  pullback.lift (chartZeroImmersion k ≫ (resolutionCover k).f i) (polyStructuralMap k) (by
    rw [Category.assoc, resolutionCover_map]
    exact (chartZeroSection_isPullback k t i).w)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem vertexFiberChart_isPullback (k : Type u) [Field k] (t i : Bool) :
    IsPullback (vertexFiberChart k t i) (chartZeroImmersion k)
      (pullback.fst (resolutionMap k t) (vertexMap k)) ((resolutionCover k).f i) := by
  apply IsPullback.of_right (h₁₂ := pullback.snd (resolutionMap k t) (vertexMap k))
    (h₂₂ := resolutionMap k t) (v₁₃ := vertexMap k)
  · have hc : vertexFiberChart k t i ≫ pullback.snd (resolutionMap k t) (vertexMap k) =
        polyStructuralMap k := pullback.lift_snd _ _ _
    rw [hc, resolutionCover_map]
    exact (chartZeroSection_isPullback k t i).flip
  · exact pullback.lift_fst _ _ _
  · exact (IsPullback.of_hasPullback (resolutionMap k t) (vertexMap k)).flip

private def vertexFiberCover (k : Type u) [Field k] (t : Bool) : (vertexFiber k t).OpenCover where
  I₀ := Bool
  X _ := polyChart k
  f := vertexFiberChart k t
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    constructor
    · intro z
      obtain ⟨i, x, hx⟩ := (resolutionCover k).exists_eq
        (pullback.fst (resolutionMap k t) (vertexMap k) z)
      obtain ⟨w, hw, _⟩ := Scheme.exists_preimage_of_isPullback
        (vertexFiberChart_isPullback k t i) z x hx.symm
      exact ⟨i, w, hw⟩
    · intro i
      letI : IsOpenImmersion ((resolutionCover k).f i) :=
        constantGluingCover_open (chartInl k) (chartInr k) i
      exact IsOpenImmersion.of_isPullback (vertexFiberChart_isPullback k t i).flip inferInstance

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem vertexFiber_smooth (k : Type u) [Field k] (t : Bool) :
    Smooth (pullback.snd (resolutionMap k t) (vertexMap k)) := by
  let 𝒰 := vertexFiberCover k t
  letI (i : 𝒰.I₀) : IsAffine (𝒰.X i) := inferInstanceAs (IsAffine (polyChart k))
  apply HasRingHomProperty.of_source_openCover (P := @Smooth) 𝒰
  intro i
  apply HasRingHomProperty.appTop (P := @Smooth)
  change Smooth (vertexFiberChart k t i ≫ pullback.snd (resolutionMap k t) (vertexMap k))
  have hc : vertexFiberChart k t i ≫ pullback.snd (resolutionMap k t) (vertexMap k) =
      polyStructuralMap k := pullback.lift_snd _ _ _
  rw [hc, HasRingHomProperty.Spec_iff (P := @Smooth)]
  change (algebraMap k (Polynomial k)).Smooth
  apply RingHom.smooth_algebraMap.mpr
  exact Algebra.Smooth.mk

private theorem open_residue_isIso {X Y : Scheme.{u}} {f : X ⟶ Y}
    (hf : IsOpenImmersion f) (x : X) : IsIso (f.residueFieldMap x) := by
  letI := hf
  infer_instance

private theorem smooth_of_source_iso {A B C : Scheme.{u}} (e : A ≅ B) (f : B ⟶ C)
    (h : Smooth (e.hom ≫ f)) : Smooth f := by
  letI := h
  have h' : Smooth (e.inv ≫ (e.hom ≫ f)) := inferInstance
  simpa using h'

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem counterexample_regular_fiber_isIso (k : Type u) [Field k] (t : Bool)
    (y : cone k) (hy : y ≠ coneVertex k) :
    IsIso ((counterexampleMap k).fiberToSpecResidueField ((constantDoubledCover k).f t y)) := by
  letI : IsOpenImmersion ((constantDoubledCover k).f t) :=
    constantGluingCover_open (puncturedCone k).ι (puncturedCone k).ι t
  let i := (puncturedCone k).ι ≫ (constantDoubledCover k).f t
  letI : IsOpenImmersion i := by dsimp [i]; infer_instance
  let z := (constantDoubledCover k).f t y
  let g := (doubledCone k).fromSpecResidueField z
  let w : (puncturedCone k).toScheme := ⟨y, hy⟩
  letI : IsIso (i.residueFieldMap w) := open_residue_isIso (f := i) (by infer_instance) w
  let e : Spec ((puncturedCone k).toScheme.residueField w) ⟶
      Spec ((doubledCone k).residueField z) := Spec.map (i.residueFieldMap w)
  letI : IsIso e := by
    dsimp only [e]
    change IsIso (Scheme.Spec.map (i.residueFieldMap w).op)
    infer_instance
  let l : Spec ((doubledCone k).residueField z) ⟶ (puncturedCone k).toScheme :=
    inv e ≫ (puncturedCone k).toScheme.fromSpecResidueField w
  have h := (IsPullback.id_vert l).paste_horiz (counterexample_puncture_isPullback k t)
  change IsPullback _ (𝟙 _) (counterexampleMap k) (l ≫ i) at h
  have hl : l ≫ i = g := by
    change (inv e ≫ (puncturedCone k).toScheme.fromSpecResidueField w) ≫ i = g
    rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    exact IsIso.inv_hom_id_assoc e g
  rw [hl] at h
  change IsIso (pullback.snd (counterexampleMap k) g)
  letI : IsIso (h.isoPullback.hom ≫ pullback.snd (counterexampleMap k) g) := by
    rw [h.isoPullback_hom_snd]
    infer_instance
  exact IsIso.of_isIso_comp_left h.isoPullback.hom _

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem counterexample_regular_fiber_properties (k : Type u) [Field k] (t : Bool)
    (y : cone k) (hy : y ≠ coneVertex k) :
    let f := (counterexampleMap k).fiberToSpecResidueField ((constantDoubledCover k).f t y)
    Smooth f ∧ ProjectiveMorphism f := by
  intro f
  letI : IsIso f := counterexample_regular_fiber_isIso k t y hy
  exact ⟨inferInstance, projective_of_proper_affine f⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem counterexample_vertex_fiber_smooth (k : Type u) [Field k] (t : Bool) :
    Smooth ((counterexampleMap k).fiberToSpecResidueField
      ((constantDoubledCover k).f t (coneVertex k))) := by
  let b : cone k ⟶ doubledCone k := (constantDoubledCover k).f t
  letI : IsOpenImmersion b := constantGluingCover_open (puncturedCone k).ι (puncturedCone k).ι t
  let x : cone k := (vertexMap k) (IsLocalRing.closedPoint k)
  let z := b x
  let q : Spec (CommRingCat.of k) ⟶ Spec ((cone k).residueField x) :=
    Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo (vertexMap k)))
  letI : IsIso q := spec_surjective_residue_isIso _ (coneResidue_surjective k)
  let r : Spec ((cone k).residueField x) ⟶ Spec ((doubledCone k).residueField z) :=
    Spec.map (b.residueFieldMap x)
  letI : IsIso (b.residueFieldMap x) := open_residue_isIso (f := b) (by infer_instance) x
  letI : IsIso r := by
    dsimp only [r]
    change IsIso (Scheme.Spec.map (b.residueFieldMap x).op)
    infer_instance
  let e : Spec (CommRingCat.of k) ≅ Spec ((doubledCone k).residueField z) :=
    (asIso q) ≪≫ (asIso r)
  have he : e.hom ≫ (doubledCone k).fromSpecResidueField z = vertexMap k ≫ b := by
    change (q ≫ Spec.map (b.residueFieldMap x)) ≫ _ = _
    rw [Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← Category.assoc]
    rw [Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField]
  let h := (IsPullback.of_hasPullback (resolutionMap k t) (vertexMap k)).paste_horiz
    (counterexample_pullback k t)
  let p := pullback.snd (resolutionMap k t) (vertexMap k)
  have hp : IsPullback (pullback.fst (resolutionMap k t) (vertexMap k) ≫ (counterexampleCover k).f t)
      (p ≫ e.hom) (counterexampleMap k) ((doubledCone k).fromSpecResidueField z) := by
    exact h.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _) (by simp) (by simp [p])
      (by simp) (by simpa only [Iso.refl_hom, Category.comp_id] using he.symm)
  change Smooth (pullback.snd (counterexampleMap k) ((doubledCone k).fromSpecResidueField z))
  apply smooth_of_source_iso hp.isoPullback
  rw [hp.isoPullback_hom_snd]
  letI : Smooth p := vertexFiber_smooth k t
  infer_instance

section SpecEvaluation

private def evalSpec {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : Spec (CommRingCat.of R) ⟶ X) {U : X.Opens} (h : ⊤ ≤ f ⁻¹ᵁ U) :
    Γ(X, U) →+* R :=
  (f.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom).hom

private theorem evalSpec_restrict {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : Spec (CommRingCat.of R) ⟶ X) {U V : X.Opens} (h : ⊤ ≤ f ⁻¹ᵁ U)
    (hUV : U ≤ V) (s : Γ(X, V)) :
    evalSpec f h (restrictSection hUV s) =
      evalSpec f (h.trans (f.preimage_mono hUV)) s := by
  change (((X.presheaf.map (homOfLE hUV).op) ≫ f.appLE U ⊤ h) ≫
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom) s = _
  rw [Scheme.Hom.map_appLE]
  rfl

private theorem evalSpec_comp {R S : Type u} [CommRing R] [CommRing S] {X : Scheme.{u}}
    (f : Spec (CommRingCat.of R) ⟶ X) (g : R →+* S) {U : X.Opens}
    (h : ⊤ ≤ f ⁻¹ᵁ U) (h' : ⊤ ≤ (Spec.map (CommRingCat.ofHom g) ≫ f) ⁻¹ᵁ U)
    (s : Γ(X, U)) :
    evalSpec (Spec.map (CommRingCat.ofHom g) ≫ f) h' s = g (evalSpec f h s) := by
  let a := CommRingCat.ofHom g
  change (((Spec.map a ≫ f).appLE U ⊤ h') ≫ (Scheme.ΓSpecIso _).hom) s =
    ((f.appLE U ⊤ h ≫ (Scheme.ΓSpecIso _).hom) ≫ a) s
  have hc : f.appLE U ⊤ h ≫ (Spec.map a).appTop = (Spec.map a ≫ f).appLE U ⊤ h' := by
    have hh : (⊤ : (Spec (CommRingCat.of S)).Opens) ≤ (Spec.map a) ⁻¹ᵁ ⊤ :=
      fun _ _ => trivial
    change f.appLE U ⊤ h ≫ (Spec.map a).appLE ⊤ ⊤ hh = _
    exact Scheme.Hom.appLE_comp_appLE (Spec.map a) f U ⊤ ⊤ h hh
  rw [← hc, Category.assoc, Scheme.ΓSpecIso_naturality, Category.assoc]

private theorem top_le_preimage_of_closedPoint {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (f : Spec (CommRingCat.of R) ⟶ X) (U : X.Opens)
    (h : f (IsLocalRing.closedPoint R) ∈ U) : ⊤ ≤ f ⁻¹ᵁ U :=
  ((IsLocalRing.closedPoint_mem_iff (f ⁻¹ᵁ U)).mp h).ge

private theorem evalSpec_basicOpen {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (f : Spec (CommRingCat.of R) ⟶ X) {U : X.Opens} (h : ⊤ ≤ f ⁻¹ᵁ U)
    (s : Γ(X, U)) :
    f (IsLocalRing.closedPoint R) ∈ X.basicOpen s ↔ IsUnit (evalSpec f h s) := by
  have hx : f (IsLocalRing.closedPoint R) ∈ U := h trivial
  rw [X.mem_basicOpen s _ hx]
  have he := Scheme.germ_stalkClosedPointTo f U hx
  have es : Scheme.stalkClosedPointTo f (X.presheaf.germ U _ hx s) = evalSpec f h s := by
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) s
  rw [← es]
  exact (isUnit_map_iff (Scheme.stalkClosedPointTo f).hom _).symm

private abbrev atPrimeToSpec {R : Type u} [CommRing R] (x : PrimeSpectrum R) :
    Spec (CommRingCat.of (Localization.AtPrime x.asIdeal)) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Localization.AtPrime x.asIdeal)))

private theorem atPrimeToSpec_point {R : Type u} [CommRing R] (x : PrimeSpectrum R) :
    atPrimeToSpec x (IsLocalRing.closedPoint _) = x := by
  apply PrimeSpectrum.ext
  ext r
  exact IsLocalization.AtPrime.to_map_mem_maximal_iff _ x.asIdeal r

private abbrev genericToSpec (R : Type u) [CommRing R] [IsDomain R] :
    Spec (CommRingCat.of (FractionRing R)) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))

private theorem genericToSpec_point (R : Type u) [CommRing R] [IsDomain R] :
    genericToSpec R (IsLocalRing.closedPoint _) = (⊥ : PrimeSpectrum R) := by
  apply PrimeSpectrum.ext
  rw [PrimeSpectrum.asIdeal_bot]
  ext r
  change algebraMap R (FractionRing R) r ∈ IsLocalRing.maximalIdeal (FractionRing R) ↔ r = 0
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
  exact map_eq_zero_iff _ (IsFractionRing.injective R _)

private theorem generic_mem_of_mem {R : Type u} [CommRing R] [IsDomain R]
    {X : Scheme.{u}} (f : Spec (CommRingCat.of R) ⟶ X)
    {U : X.Opens} (x : PrimeSpectrum R) (h : f x ∈ U) : f (⊥ : PrimeSpectrum R) ∈ U :=
  (((PrimeSpectrum.le_iff_specializes _ x).mp bot_le).map f.continuous).mem_open U.2 h

private theorem generic_eval_mem {R : Type u} [CommRing R] [IsDomain R] {X : Scheme.{u}}
    (f : Spec (CommRingCat.of R) ⟶ X) (U : X.Opens) (h : f (⊥ : PrimeSpectrum R) ∈ U) :
    ⊤ ≤ (genericToSpec R ≫ f) ⁻¹ᵁ U := by
  apply top_le_preimage_of_closedPoint
  change f (genericToSpec R (IsLocalRing.closedPoint _)) ∈ U
  rwa [genericToSpec_point]

private theorem local_eval_mem {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : Spec (CommRingCat.of R) ⟶ X) (U : X.Opens) (x : PrimeSpectrum R) (h : f x ∈ U) :
    ⊤ ≤ (atPrimeToSpec x ≫ f) ⁻¹ᵁ U := by
  apply top_le_preimage_of_closedPoint
  change f (atPrimeToSpec x (IsLocalRing.closedPoint _)) ∈ U
  rwa [atPrimeToSpec_point]

private theorem range_inf {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : Spec (CommRingCat.of R) ⟶ X) {U V : X.Opens}
    (hU : ⊤ ≤ f ⁻¹ᵁ U) (hV : ⊤ ≤ f ⁻¹ᵁ V) : ⊤ ≤ f ⁻¹ᵁ (U ⊓ V) :=
  fun _ hx => ⟨hU hx, hV hx⟩

private def evalTransition {R : Type u} [CommRing R] {X : Scheme.{u}}
    (L : OMA.S_mo_327225.LineBundle X) (f : Spec (CommRingCat.of R) ⟶ X)
    (i j : X) (hi : ⊤ ≤ f ⁻¹ᵁ L.trivializingOpen i) (hj : ⊤ ≤ f ⁻¹ᵁ L.trivializingOpen j) :
    Rˣ :=
  Units.map (evalSpec f (range_inf f hi hj)).toMonoidHom (L.transition i j)

private theorem evalTransition_cocycle {R : Type u} [CommRing R] {X : Scheme.{u}}
    (L : OMA.S_mo_327225.LineBundle X) (f : Spec (CommRingCat.of R) ⟶ X)
    (i j k : X) (hi : ⊤ ≤ f ⁻¹ᵁ L.trivializingOpen i) (hj : ⊤ ≤ f ⁻¹ᵁ L.trivializingOpen j)
    (hk : ⊤ ≤ f ⁻¹ᵁ L.trivializingOpen k) :
    evalTransition L f i j hi hj * evalTransition L f j k hj hk =
      evalTransition L f i k hi hk := by
  let W := (L.trivializingOpen i ⊓ L.trivializingOpen j) ⊓ L.trivializingOpen k
  let hW : ⊤ ≤ f ⁻¹ᵁ W := range_inf f (range_inf f hi hj) hk
  apply Units.ext
  change evalSpec f (range_inf f hi hj) (L.transition i j).val *
    evalSpec f (range_inf f hj hk) (L.transition j k).val =
    evalSpec f (range_inf f hi hk) (L.transition i k).val
  have h := congrArg (evalSpec f hW) (L.cocycle i j k)
  simpa only [map_mul, evalSpec_restrict] using h

end SpecEvaluation
section FactorOrders

open UniqueFactorizationMonoid
open scoped BigOperators nonZeroDivisors

variable {R : Type*} [CommRing R] [IsDomain R] [NormalizationMonoid R]
  [UniqueFactorizationMonoid R]

local instance : DecidableEq R := Classical.decEq R

private abbrev FracUnit (R : Type*) [CommRing R] := (FractionRing R)ˣ

private def fractionUnit (a : R) (ha : a ≠ 0) : FracUnit R :=
  Units.mk0 (algebraMap R (FractionRing R) a)
    (fun h => ha ((IsFractionRing.injective R _) (h.trans (map_zero _).symm)))

private theorem fractionUnit_mul (a b : R) (ha : a ≠ 0) (hb : b ≠ 0) :
    fractionUnit (a * b) (mul_ne_zero ha hb) = fractionUnit a ha * fractionUnit b hb := by
  ext
  exact map_mul _ _ _

private theorem fractionUnit_fraction (z : FracUnit R) :
    ∃ (a b : R) (ha : a ≠ 0) (hb : b ≠ 0), z = fractionUnit a ha / fractionUnit b hb := by
  obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective R (z : FractionRing R)
  have ha : a ≠ 0 := by
    intro ha
    simp [ha] at h
    exact z.ne_zero h.symm
  exact ⟨a, b, ha, nonZeroDivisors.ne_zero hb, Units.ext h.symm⟩

private def factorOrder (p : R) (z : FracUnit R) : ℤ := by
  let a := (fractionUnit_fraction z).choose
  let b := (fractionUnit_fraction z).choose_spec.choose
  exact (Multiset.count p (normalizedFactors a) : ℤ) - Multiset.count p (normalizedFactors b)

private theorem factorOrder_div (p a b : R) (ha : a ≠ 0) (hb : b ≠ 0) :
    factorOrder p (fractionUnit a ha / fractionUnit b hb) =
      (Multiset.count p (normalizedFactors a) : ℤ) - Multiset.count p (normalizedFactors b) := by
  let z := fractionUnit a ha / fractionUnit b hb
  let x := (fractionUnit_fraction z).choose
  let y := (fractionUnit_fraction z).choose_spec.choose
  obtain ⟨hx, hy, h⟩ := (fractionUnit_fraction z).choose_spec.choose_spec
  change (Multiset.count p (normalizedFactors x) : ℤ) - Multiset.count p (normalizedFactors y) = _
  change z = fractionUnit x hx / fractionUnit y hy at h
  have he : a * y = x * b := by
    apply IsFractionRing.injective R (FractionRing R)
    rw [map_mul, map_mul]
    have e := congrArg (fun u : FracUnit R => (u : FractionRing R)) h
    change algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b =
      algebraMap R (FractionRing R) x / algebraMap R (FractionRing R) y at e
    exact (div_eq_div_iff (fractionUnit b hb).ne_zero (fractionUnit y hy).ne_zero).mp e
  have e := congrArg (fun r : R => Multiset.count p (normalizedFactors r)) he
  rw [normalizedFactors_mul ha hy, normalizedFactors_mul hx hb,
    Multiset.count_add, Multiset.count_add] at e
  change (Multiset.count p (normalizedFactors x) : ℤ) - Multiset.count p (normalizedFactors y) =
    (Multiset.count p (normalizedFactors a) : ℤ) - Multiset.count p (normalizedFactors b)
  apply sub_eq_sub_iff_add_eq_add.mpr
  exact_mod_cast e.symm

private theorem factorOrder_apply (p a : R) (ha : a ≠ 0) :
    factorOrder p (fractionUnit a ha) = Multiset.count p (normalizedFactors a) := by
  have h := factorOrder_div p a 1 ha one_ne_zero
  simpa [fractionUnit, Units.ext_iff] using h

private theorem factorOrder_mul (p : R) (x y : FracUnit R) :
    factorOrder p (x * y) = factorOrder p x + factorOrder p y := by
  obtain ⟨a, b, ha, hb, rfl⟩ := fractionUnit_fraction x
  obtain ⟨c, d, hc, hd, rfl⟩ := fractionUnit_fraction y
  rw [div_mul_div_comm, ← fractionUnit_mul, ← fractionUnit_mul,
    factorOrder_div, factorOrder_div, factorOrder_div,
    normalizedFactors_mul ha hc, normalizedFactors_mul hb hd]
  simp only [Multiset.count_add, Nat.cast_add]
  omega

private def factorOrderHom (p : R) : FracUnit R →* Multiplicative ℤ where
  toFun z := Multiplicative.ofAdd (factorOrder p z)
  map_one' := by
    have h := factorOrder_mul p 1 1
    rw [one_mul] at h
    exact Multiplicative.toAdd.injective (by change factorOrder p 1 = 0; omega)
  map_mul' x y := Multiplicative.toAdd.injective (factorOrder_mul p x y)

private theorem factorOrder_quotient (p : R) (a b : FracUnit R) :
    factorOrder p (a / b) = factorOrder p a - factorOrder p b :=
  congrArg Multiplicative.toAdd (map_div (factorOrderHom p) a b)

private def primeFractionMap (P : Ideal R) [P.IsPrime] :
    Localization.AtPrime P →+* FractionRing R :=
  IsLocalization.lift (M := P.primeCompl) (g := algebraMap R (FractionRing R)) (by
    intro x
    exact (fractionUnit x.val (fun h => x.property (h ▸ P.zero_mem))).isUnit)

omit [NormalizationMonoid R] [UniqueFactorizationMonoid R] in
private theorem primeFractionMap_algebraMap (P : Ideal R) [P.IsPrime] (r : R) :
    primeFractionMap P (algebraMap R (Localization.AtPrime P) r) =
      algebraMap R (FractionRing R) r := IsLocalization.lift_eq _ _

omit [NormalizationMonoid R] [UniqueFactorizationMonoid R] in
private theorem mapped_fraction_mk (P : Ideal R) [P.IsPrime]
    (a : R) (b : P.primeCompl) :
    primeFractionMap P (IsLocalization.mk' (Localization.AtPrime P) a b) =
      algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b := by
  apply (eq_div_iff (fractionUnit b.val (fun h => b.property (h ▸ P.zero_mem))).ne_zero).mpr
  have h := congrArg (primeFractionMap P) (IsLocalization.mk'_spec (Localization.AtPrime P) a b)
  change _ * algebraMap R (FractionRing R) b.val = _
  simpa only [map_mul, primeFractionMap_algebraMap] using h

private theorem factorCount_eq_zero_of_outside (P : Ideal R) (p a : R) (hp : p ∈ P)
    (ha : a ∉ P) : Multiset.count p (normalizedFactors a) = 0 := by
  apply Multiset.count_eq_zero.mpr
  intro hm
  obtain ⟨r, hr⟩ := dvd_of_mem_normalizedFactors hm
  exact ha (hr ▸ P.mul_mem_right r hp)

private theorem factorOrder_of_local_unit (P : Ideal R) [P.IsPrime]
    (z : FracUnit R) (p : R) (hp : p ∈ P)
    (hz : ∃ w : (Localization.AtPrime P)ˣ, Units.map (primeFractionMap P).toMonoidHom w = z) :
    factorOrder p z = 0 := by
  obtain ⟨w, rfl⟩ := hz
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.mk'_surjective (S := Localization.AtPrime P) P.primeCompl
    (w : Localization.AtPrime P)
  change IsLocalization.mk' (Localization.AtPrime P) a b = ↑w at hab
  have hau : IsUnit (algebraMap R (Localization.AtPrime P) a) := by
    rw [← IsLocalization.mk'_spec (Localization.AtPrime P) a b, hab]
    exact w.isUnit.mul ((IsLocalization.AtPrime.isUnit_to_map_iff _ P _).mpr b.property)
  have ha : a ∉ P := (IsLocalization.AtPrime.isUnit_to_map_iff _ P _).mp hau
  have he : Units.map (primeFractionMap P).toMonoidHom w =
      fractionUnit a (fun h => ha (h ▸ P.zero_mem)) /
        fractionUnit b.val (fun h => b.property (h ▸ P.zero_mem)) := by
    ext
    change primeFractionMap P (w : Localization.AtPrime P) = _
    rw [← hab, mapped_fraction_mk]
    rfl
  rw [he, factorOrder_div, factorCount_eq_zero_of_outside P p a hp ha,
    factorCount_eq_zero_of_outside P p b.val hp b.property]
  simp

private theorem local_unit_of_factorOrder (P : Ideal R) [P.IsPrime]
    (z : FracUnit R) (hz : ∀ p ∈ P, factorOrder p z = 0) :
    ∃ w : (Localization.AtPrime P)ˣ, Units.map (primeFractionMap P).toMonoidHom w = z := by
  classical
  obtain ⟨a, b, ha, hb, rfl⟩ := fractionUnit_fraction z
  let fa := normalizedFactors a
  let fb := normalizedFactors b
  let ia := fa.filter (· ∈ P)
  let ib := fb.filter (· ∈ P)
  let oa := fa.filter (· ∉ P)
  let ob := fb.filter (· ∉ P)
  have hi : ia = ib := by
    apply Multiset.ext.mpr
    intro p
    by_cases hp : p ∈ P
    · have e := hz p hp
      rw [factorOrder_div] at e
      simp only [ia, ib, Multiset.count_filter, hp, if_true]
      change Multiset.count p (normalizedFactors a) = Multiset.count p (normalizedFactors b)
      exact_mod_cast sub_eq_zero.mp e
    · simp [ia, ib, Multiset.count_filter, hp]
  have hoa : oa.prod ∉ P := by
    intro h
    obtain ⟨r, hr, hr'⟩ := (Ideal.IsPrime.multiset_prod_mem_iff_exists_mem ‹P.IsPrime› oa).mp h
    exact (Multiset.mem_filter.mp hr).2 hr'
  have hob : ob.prod ∉ P := by
    intro h
    obtain ⟨r, hr, hr'⟩ := (Ideal.IsPrime.multiset_prod_mem_iff_exists_mem ‹P.IsPrime› ob).mp h
    exact (Multiset.mem_filter.mp hr).2 hr'
  obtain ⟨u, hu⟩ := prod_normalizedFactors ha
  obtain ⟨v, hv⟩ := prod_normalizedFactors hb
  change fa.prod * ↑u = a at hu
  change fb.prod * ↑v = b at hv
  have hpa : ia.prod * oa.prod = fa.prod := by
    rw [← Multiset.prod_add]
    exact congrArg Multiset.prod (Multiset.filter_add_not (· ∈ P) _)
  have hpb : ib.prod * ob.prod = fb.prod := by
    rw [← Multiset.prod_add]
    exact congrArg Multiset.prod (Multiset.filter_add_not (· ∈ P) _)
  let A : R := oa.prod * ↑u
  let B : R := ob.prod * ↑v
  have huP : (u : R) ∉ P := fun h =>
    (Ideal.IsPrime.ne_top ‹P.IsPrime›) (P.eq_top_of_isUnit_mem h u.isUnit)
  have hvP : (v : R) ∉ P := fun h =>
    (Ideal.IsPrime.ne_top ‹P.IsPrime›) (P.eq_top_of_isUnit_mem h v.isUnit)
  have hA : A ∉ P := ‹P.IsPrime›.mul_notMem hoa huP
  have hB : B ∉ P := ‹P.IsPrime›.mul_notMem hob hvP
  let uA := ((IsLocalization.AtPrime.isUnit_to_map_iff
    (Localization.AtPrime P) P A).mpr hA).unit
  let uB := ((IsLocalization.AtPrime.isUnit_to_map_iff
    (Localization.AtPrime P) P B).mpr hB).unit
  refine ⟨uA / uB, ?_⟩
  apply Units.ext
  rw [map_div, Units.val_div_eq_div_val, Units.val_div_eq_div_val]
  change primeFractionMap P (↑uA) / primeFractionMap P (↑uB) =
    algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b
  rw [IsUnit.unit_spec, IsUnit.unit_spec, primeFractionMap_algebraMap,
    primeFractionMap_algebraMap]
  have hna : ia.prod * A = a := by rw [← mul_assoc, hpa, hu]
  have hnb : ia.prod * B = b := by rw [hi, ← mul_assoc, hpb, hv]
  have hneq := (fractionUnit B (fun h => hB (h ▸ P.zero_mem))).ne_zero
  apply (div_eq_div_iff hneq (fractionUnit b hb).ne_zero).mpr
  change algebraMap R (FractionRing R) A * algebraMap R (FractionRing R) b =
    algebraMap R (FractionRing R) a * algebraMap R (FractionRing R) B
  rw [← map_mul, ← map_mul, ← hna, ← hnb]
  ac_rfl

private theorem factorOrder_prod (p : R) {ι : Type*} (s : Finset ι) (f : ι → FracUnit R) :
    factorOrder p (∏ i ∈ s, f i) = ∑ i ∈ s, factorOrder p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (factorOrderHom p).map_one' |> congrArg Multiplicative.toAdd
  | insert i s h ih => rw [Finset.prod_insert h, Finset.sum_insert h, factorOrder_mul, ih]

private theorem factorOrder_zpow (p : R) (z : FracUnit R) (n : ℤ) :
    factorOrder p (z ^ n) = n * factorOrder p z := by
  have h := congrArg Multiplicative.toAdd (map_zpow (factorOrderHom p) z n)
  change factorOrder p (z ^ n) = n • factorOrder p z at h
  simpa [zsmul_eq_mul] using h

private theorem exists_fraction_with_orders (S : Finset R)
    (hS : ∀ p ∈ S, Irreducible p ∧ normalize p = p) (d : R → ℤ) :
    ∃ z : FracUnit R, ∀ p : R, factorOrder p z = if p ∈ S then d p else 0 := by
  let z : FracUnit R := ∏ q ∈ S.attach, fractionUnit q.val (hS q.val q.property).1.ne_zero ^ d q
  refine ⟨z, fun p => ?_⟩
  dsimp only [z]
  rw [factorOrder_prod]
  have hterm (q : S) : factorOrder p (fractionUnit q.val (hS q.val q.property).1.ne_zero ^ d q) =
      d q * if p = q.val then 1 else 0 := by
    rw [factorOrder_zpow, factorOrder_apply, normalizedFactors_irreducible (hS _ q.property).1,
      (hS _ q.property).2]
    simp [Multiset.count_singleton, eq_comm]
  simp only [hterm]
  by_cases hp : p ∈ S
  · rw [if_pos hp, Finset.sum_eq_single ⟨p, hp⟩]
    · simp
    · intro q _ hq
      have hne : p ≠ q.val := fun e => hq (Subtype.ext e.symm)
      simp [hne, Ne.symm hne]
    · simp
  · rw [if_neg hp]
    apply Finset.sum_eq_zero
    intro q _
    have hne : p ≠ q.val := fun e => hp (e ▸ q.property)
    simp [hne, Ne.symm hne]


private theorem factorOrder_zero_of_not_normalized_prime (p : R)
    (hp : ¬ (Irreducible p ∧ normalize p = p)) (z : FracUnit R) :
    factorOrder p z = 0 := by
  obtain ⟨a, b, ha, hb, rfl⟩ := fractionUnit_fraction z
  have aux (r : R) : Multiset.count p (normalizedFactors r) = 0 := by
    apply Multiset.count_eq_zero.mpr
    intro hr
    exact hp ⟨irreducible_of_normalized_factor p hr, normalize_normalized_factor p hr⟩
  rw [factorOrder_div, aux, aux]
  rfl

private def principalPrime (p : R) (hp : Irreducible p) : PrimeSpectrum R :=
  ⟨Ideal.span {p}, (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime⟩

private theorem adjust_affine_frames (r : PrimeSpectrum R → FracUnit R) (a : R) (ha : a ≠ 0)
    (haUnit : ∀ p : PrimeSpectrum R, a ∉ p.asIdeal →
      ∃ w : (Localization.AtPrime p.asIdeal)ˣ,
        Units.map (primeFractionMap p.asIdeal).toMonoidHom w = r p)
    (hUnit : ∀ p q : PrimeSpectrum R, p ≤ q →
      ∃ w : (Localization.AtPrime p.asIdeal)ˣ,
        Units.map (primeFractionMap p.asIdeal).toMonoidHom w = r q / r p) :
    ∃ b : FracUnit R, ∀ q : PrimeSpectrum R,
      ∃ w : (Localization.AtPrime q.asIdeal)ˣ,
        Units.map (primeFractionMap q.asIdeal).toMonoidHom w = r q / b := by
  classical
  let S := (normalizedFactors a).toFinset
  have hS (p : R) (hp : p ∈ S) : Irreducible p ∧ normalize p = p := by
    have h := Multiset.mem_toFinset.mp hp
    exact ⟨irreducible_of_normalized_factor p h, normalize_normalized_factor p h⟩
  let d (p : R) : ℤ := if hp : Irreducible p then
    factorOrder p (r (principalPrime p hp)) else 0
  obtain ⟨b, hb⟩ := exists_fraction_with_orders S hS d
  refine ⟨b, fun q => local_unit_of_factorOrder q.asIdeal _ fun p hpq => ?_⟩
  rw [factorOrder_quotient, sub_eq_zero]
  by_cases hp : Irreducible p ∧ normalize p = p
  · let P := principalPrime p hp.1
    have hpP : p ∈ P.asIdeal := Ideal.subset_span (Set.mem_singleton p)
    have hPq : P ≤ q := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpq)
    have he := factorOrder_of_local_unit P.asIdeal (r q / r P) p hpP (hUnit P q hPq)
    have heq : factorOrder p (r q) = factorOrder p (r P) := by
      rwa [factorOrder_quotient, sub_eq_zero] at he
    rw [heq, hb]
    by_cases hPS : p ∈ S
    · rw [if_pos hPS]
      change _ = d p
      rw [show d p = factorOrder p (r P) from dif_pos hp.1]
    · rw [if_neg hPS]
      have haP : a ∉ P.asIdeal := by
        intro h
        apply hPS
        apply Multiset.mem_toFinset.mpr
        exact (mem_normalizedFactors_iff' ha).mpr ⟨hp.1, hp.2, Ideal.mem_span_singleton.mp h⟩
      exact factorOrder_of_local_unit P.asIdeal (r P) p hpP (haUnit P haP)
  · rw [factorOrder_zero_of_not_normalized_prime p hp, factorOrder_zero_of_not_normalized_prime p hp]

end FactorOrders

section AffineFrames

variable {R : Type u} [CommRing R] [IsDomain R] {X : Scheme.{u}}

private theorem atPrime_generic_comp (x : PrimeSpectrum R) :
    Spec.map (CommRingCat.ofHom (primeFractionMap x.asIdeal)) ≫ atPrimeToSpec x =
      genericToSpec R := by
  rw [← Spec.map_comp]
  congr 1
  ext r
  exact primeFractionMap_algebraMap _ r

private def genericTransition (L : LineBundle X) (f : Spec (CommRingCat.of R) ⟶ X)
    (i j : X) (hi : f (⊥ : PrimeSpectrum R) ∈ L.trivializingOpen i)
    (hj : f (⊥ : PrimeSpectrum R) ∈ L.trivializingOpen j) : FracUnit R :=
  evalTransition L (genericToSpec R ≫ f) i j (generic_eval_mem f _ hi) (generic_eval_mem f _ hj)

private def genericFrameValue (L : LineBundle X) (f : Spec (CommRingCat.of R) ⟶ X)
    (i : X) (hi : f (⊥ : PrimeSpectrum R) ∈ L.trivializingOpen i) : FracUnit R :=
  genericTransition L f i (f (⊥ : PrimeSpectrum R)) hi (L.mem_trivializingOpen _)

private theorem evalSpec_congr {F : Type u} [CommRing F]
    {f g : Spec (CommRingCat.of F) ⟶ X} (e : f = g) (U : X.Opens)
    (hf : ⊤ ≤ f ⁻¹ᵁ U) (hg : ⊤ ≤ g ⁻¹ᵁ U) (s : Γ(X,U)) :
    evalSpec f hf s = evalSpec g hg s := by
  subst g
  rfl

private theorem genericTransition_is_local (L : LineBundle X)
    (f : Spec (CommRingCat.of R) ⟶ X) (p : PrimeSpectrum R) (i j : X)
    (hi : f p ∈ L.trivializingOpen i) (hj : f p ∈ L.trivializingOpen j) :
    ∃ w : (Localization.AtPrime p.asIdeal)ˣ,
      Units.map (primeFractionMap p.asIdeal).toMonoidHom w =
        genericTransition L f i j (generic_mem_of_mem f p hi) (generic_mem_of_mem f p hj) := by
  let a := primeFractionMap p.asIdeal
  let g := atPrimeToSpec p ≫ f
  let hi' := local_eval_mem f _ p hi
  let hj' := local_eval_mem f _ p hj
  refine ⟨evalTransition L g i j hi' hj', Units.ext ?_⟩
  change a (evalSpec g (range_inf g hi' hj') (L.transition i j).val) = _
  let g' := Spec.map (CommRingCat.ofHom a) ≫ g
  have hgg : g' = genericToSpec R ≫ f := by
    dsimp only [g', g, a]
    rw [← Category.assoc, atPrime_generic_comp]
  have hcover : ⊤ ≤ g' ⁻¹ᵁ (L.trivializingOpen i ⊓ L.trivializingOpen j) := by
    rw [hgg]
    exact generic_eval_mem f _ ⟨generic_mem_of_mem f p hi, generic_mem_of_mem f p hj⟩
  rw [← evalSpec_comp g a (range_inf g hi' hj') hcover]
  exact evalSpec_congr hgg _ _ _ _

private theorem genericFrameValue_relation (L : LineBundle X)
    (f : Spec (CommRingCat.of R) ⟶ X) (i j : X)
    (hi : f (⊥ : PrimeSpectrum R) ∈ L.trivializingOpen i)
    (hj : f (⊥ : PrimeSpectrum R) ∈ L.trivializingOpen j) :
    genericFrameValue L f i hi / genericFrameValue L f j hj =
      genericTransition L f i j hi hj := by
  apply (div_eq_iff_eq_mul).mpr
  exact (evalTransition_cocycle L (genericToSpec R ≫ f) i j _
    (generic_eval_mem f _ hi) (generic_eval_mem f _ hj)
    (generic_eval_mem f _ (L.mem_trivializingOpen _))).symm

private theorem affine_frame_exists [NormalizationMonoid R] [UniqueFactorizationMonoid R]
    (L : LineBundle X) (f : Spec (CommRingCat.of R) ⟶ X) :
    ∃ b : FracUnit R, ∀ (p : PrimeSpectrum R) (i : X) (hi : f p ∈ L.trivializingOpen i),
      ∃ w : (Localization.AtPrime p.asIdeal)ˣ,
        Units.map (primeFractionMap p.asIdeal).toMonoidHom w =
          genericFrameValue L f i (generic_mem_of_mem f p hi) / b := by
  let g := f (⊥ : PrimeSpectrum R)
  let r (q : PrimeSpectrum R) : FracUnit R :=
    genericFrameValue L f (f q) (generic_mem_of_mem f q (L.mem_trivializingOpen _))
  obtain ⟨_, ⟨a, rfl⟩, hga, ha⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    (PrimeSpectrum.isBasis_basic_opens (R := R))
    (U := f ⁻¹ᵁ L.trivializingOpen g) (x := (⊥ : PrimeSpectrum R)) (L.mem_trivializingOpen g)
  have ha₀ : a ≠ 0 := by
    simpa [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.asIdeal_bot] using hga
  have h₁ (p : PrimeSpectrum R) (hp : a ∉ p.asIdeal) :
      ∃ w : (Localization.AtPrime p.asIdeal)ˣ,
        Units.map (primeFractionMap p.asIdeal).toMonoidHom w = r p :=
    genericTransition_is_local L f p (f p) g (L.mem_trivializingOpen _)
      (ha ((PrimeSpectrum.mem_basicOpen _ _).mpr hp))
  have h₂ (p q : PrimeSpectrum R) (hpq : p ≤ q) :
      ∃ w : (Localization.AtPrime p.asIdeal)ˣ,
        Units.map (primeFractionMap p.asIdeal).toMonoidHom w = r q / r p := by
    have hqp : f p ∈ L.trivializingOpen (f q) :=
      (((PrimeSpectrum.le_iff_specializes _ _).mp hpq).map f.continuous).mem_open
        (L.trivializingOpen (f q)).2 (L.mem_trivializingOpen _)
    rw [show r q / r p = genericTransition L f (f q) (f p)
        (generic_mem_of_mem f p hqp)
        (generic_mem_of_mem f p (L.mem_trivializingOpen _)) from
      genericFrameValue_relation ..]
    exact genericTransition_is_local L f p (f q) (f p) hqp (L.mem_trivializingOpen _)
  obtain ⟨b, hb⟩ := adjust_affine_frames r a ha₀ h₁ h₂
  refine ⟨b, fun p i hi => ?_⟩
  obtain ⟨w, hw⟩ := genericTransition_is_local L f p i (f p) hi (L.mem_trivializingOpen _)
  obtain ⟨v, hv⟩ := hb p
  refine ⟨w * v, ?_⟩
  rw [map_mul, hw, hv, ← genericFrameValue_relation, div_mul_div_cancel]

end AffineFrames

private theorem restrict_restrict {X : Scheme.{u}} {U V W : X.Opens}
    (hUV : U ≤ V) (hVW : V ≤ W) (s : Γ(X, W)) :
    restrictSection hUV (restrictSection hVW s) = restrictSection (hUV.trans hVW) s := by
  change ((X.presheaf.map (homOfLE hVW).op ≫ X.presheaf.map (homOfLE hUV).op) : _ ⟶ _) s = _
  rw [← Functor.map_comp]
  rfl

private theorem restrict_mul {X : Scheme.{u}} {U V : X.Opens}
    (h : U ≤ V) (r s : Γ(X,V)) :
    restrictSection h (r * s) = restrictSection h r * restrictSection h s :=
  map_mul (X.presheaf.map (homOfLE h).op).hom _ _

private theorem restrict_one {X : Scheme.{u}} {U V : X.Opens}
    (h : U ≤ V) : restrictSection h (1 : Γ(X,V)) = 1 :=
  map_one (X.presheaf.map (homOfLE h).op).hom

private theorem flipInf {X : Scheme.{u}} (U : Bool → X.Opens) :
    U true ⊓ U false ≤ U false ⊓ U true :=
  le_inf inf_le_right inf_le_left

private def twoOpenTransition {X : Scheme.{u}} (U : Bool → X.Opens)
    (e : Γ(X, U false ⊓ U true)ˣ) (i j : Bool) : Γ(X, U i ⊓ U j)ˣ :=
  match i, j with
  | false, false => 1
  | false, true => e
  | true, false => Units.map (X.presheaf.map (homOfLE (flipInf U)).op).hom.toMonoidHom e⁻¹
  | true, true => 1

private theorem twoOpenTransition_cocycle {X : Scheme.{u}} (U : Bool → X.Opens)
    (e : Γ(X, U false ⊓ U true)ˣ) (i j k : Bool) :
    restrictSection (U := (U i ⊓ U j) ⊓ U k) inf_le_left (twoOpenTransition U e i j).val *
    restrictSection (inf_le_inf inf_le_right le_rfl) (twoOpenTransition U e j k).val =
    restrictSection (inf_le_inf inf_le_left le_rfl) (twoOpenTransition U e i k).val := by
  cases i <;> cases j <;> cases k <;>
    simp only [twoOpenTransition, Units.val_one, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_coe, restrict_one, one_mul, mul_one]
  · change restrictSection _ e.val * restrictSection _ (restrictSection _ (↑e⁻¹ : Γ(X, U false ⊓ U true))) = 1
    rw [restrict_restrict, ← restrict_mul, Units.mul_inv, restrict_one]
  · change restrictSection _ (restrictSection _ (↑e⁻¹ : Γ(X, U false ⊓ U true))) * restrictSection _ e.val = 1
    rw [restrict_restrict, ← restrict_mul, Units.inv_mul, restrict_one]

private theorem twoOpenSection_compatible {X : Scheme.{u}} (U : Bool → X.Opens)
    (e : Γ(X, U false ⊓ U true)ˣ) (a : ∀ i, Γ(X,U i))
    (ha : restrictSection inf_le_left (a false) =
      e.val * restrictSection inf_le_right (a true)) (i j : Bool) :
    restrictSection (U := U i ⊓ U j) inf_le_left (a i) =
      (twoOpenTransition U e i j).val * restrictSection inf_le_right (a j) := by
  cases i <;> cases j
  · simp only [twoOpenTransition, Units.val_one, one_mul]
  · exact ha
  · let W := U true ⊓ U false
    have h := congrArg (restrictSection (U := W) (flipInf U)) ha
    rw [restrict_mul, restrict_restrict, restrict_restrict] at h
    change restrictSection (U := W) inf_le_right (a false) =
      restrictSection (flipInf U) e.val * restrictSection inf_le_left (a true) at h
    change restrictSection (U := W) inf_le_left (a true) =
      restrictSection (flipInf U) (↑e⁻¹ : Γ(X, U false ⊓ U true)) * restrictSection inf_le_right (a false)
    rw [h, ← mul_assoc, ← restrict_mul, Units.inv_mul, restrict_one, one_mul]
  · simp only [twoOpenTransition, Units.val_one, one_mul]

private theorem projective_of_two_affine_opens {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsProper f] [Subsingleton Y]
    (U : Bool → X.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (hcover : ∀ x : X, x ∈ U false ∨ x ∈ U true)
    (e : Γ(X, U false ⊓ U true)ˣ)
    (a : ∀ (i j : Bool), Γ(X,U j))
    (ha : ∀ i, restrictSection inf_le_left (a i false) =
      e.val * restrictSection inf_le_right (a i true))
    (hbasic : ∀ i j, X.basicOpen (a i j) = U i ⊓ U j) :
    ProjectiveMorphism f := by
  classical
  let c (x : X) := if x ∈ U false then false else true
  have hc (x : X) : x ∈ U (c x) := by
    dsimp only [c]
    split
    · assumption
    · exact (hcover x).resolve_left (by assumption)
  let L : LineBundle X := {
    trivializingOpen := fun x => U (c x)
    mem_trivializingOpen := hc
    transition := fun x y => twoOpenTransition U e (c x) (c y)
    cocycle := fun x y z => twoOpenTransition_cocycle U e (c x) (c y) (c z) }
  refine ⟨inferInstance, L, ?_⟩
  intro V _ x hx
  have htop : V = ⊤ := by
    apply top_unique
    intro y _
    exact (Subsingleton.elim (f x) y) ▸ hx
  let W := f ⁻¹ᵁ V
  have hW : W = ⊤ := by simp [W, htop]
  let s : PowerSection L W 1 := {
    coeff := fun y => restrictSection inf_le_right (a (c x) (c y))
    compatible := by
      intro i j
      change restrictSection _ (restrictSection _ (a (c x) (c i))) =
        (restrictSection _ (twoOpenTransition U e (c i) (c j)).val) ^ 1 *
          restrictSection _ (restrictSection _ (a (c x) (c j)))
      rw [pow_one, restrict_restrict, restrict_restrict]
      have hh := congrArg (restrictSection (U := W ⊓ (U (c i) ⊓ U (c j))) inf_le_right)
        (twoOpenSection_compatible U e (a (c x)) (ha (c x)) (c i) (c j))
      rw [restrict_mul, restrict_restrict, restrict_restrict] at hh
      exact hh }
  refine ⟨1, Nat.zero_lt_one, s, U (c x), hU _, hc x, ?_⟩
  have hcoeff (y : X) : X.basicOpen (s.coeff y) = U (c x) ⊓ U (c y) := by
    change X.basicOpen ((X.presheaf.map (homOfLE inf_le_right).op) (a (c x) (c y))) = _
    rw [Scheme.basicOpen_res, hbasic, hW, top_inf_eq]
    exact inf_eq_right.mpr (inf_le_right : U (c x) ⊓ U (c y) ≤ U (c y))
  ext y
  simp only [Set.mem_iUnion, hcoeff]
  exact ⟨fun h => ⟨y, h, hc y⟩, fun ⟨_, h, _⟩ => h⟩

section RegularFractions

variable {R : Type u} [CommRing R] [IsDomain R] {X : Scheme.{u}}

private theorem primeFractionMap_injective (P : Ideal R) [P.IsPrime] :
    Function.Injective (primeFractionMap P) := by
  apply (IsLocalization.lift_injective_iff (M := P.primeCompl) _).mpr
  intro a b
  have hQ : Function.Injective (algebraMap R (Localization.AtPrime P)) :=
    IsLocalization.injective (M := P.primeCompl) _ (by
      intro x hx
      exact mem_nonZeroDivisors_of_ne_zero (fun h => (show x ∉ P from hx) (h.symm ▸ P.zero_mem)))
  exact ⟨fun e => congrArg _ (hQ e), fun e => congrArg _ ((IsFractionRing.injective R _) e)⟩

private theorem regular_fraction (z : FractionRing R)
    (h : ∀ p : PrimeSpectrum R, z ∈ Set.range (primeFractionMap p.asIdeal)) :
    ∃ r : R, algebraMap R (FractionRing R) r = z := by
  obtain ⟨a, b, hb, hz⟩ := IsFractionRing.div_surjective R z
  have hbf : algebraMap R (FractionRing R) b ≠ 0 :=
    (fractionUnit b (nonZeroDivisors.ne_zero hb)).ne_zero
  have hab : a ∈ Ideal.span ({b} : Set R) := by
    apply Ideal.mem_of_localization_maximal
    intro P hP
    letI : P.IsMaximal := hP
    obtain ⟨w, hw⟩ := h ⟨P, inferInstance⟩
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
    refine ⟨w, (primeFractionMap_injective P) ?_⟩
    rw [map_mul, primeFractionMap_algebraMap, primeFractionMap_algebraMap]
    change algebraMap R (FractionRing R) a =
      algebraMap R (FractionRing R) b * primeFractionMap P w
    rw [hw, ← hz, mul_comm]
    exact (div_mul_cancel₀ _ hbf).symm
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hab
  refine ⟨r, ?_⟩
  rw [← hz, hr, map_mul, mul_comm, mul_div_cancel_right₀ _ hbf]

private theorem regular_unit (z : FracUnit R)
    (h : ∀ p : PrimeSpectrum R, ∃ w : (Localization.AtPrime p.asIdeal)ˣ,
      Units.map (primeFractionMap p.asIdeal).toMonoidHom w = z) :
    ∃ r : Rˣ, Units.map (algebraMap R (FractionRing R)).toMonoidHom r = z := by
  obtain ⟨a, ha⟩ := regular_fraction (z : FractionRing R) (fun p => by
    obtain ⟨w, hw⟩ := h p
    exact ⟨w, congrArg Units.val hw⟩)
  obtain ⟨b, hb⟩ := regular_fraction ((z⁻¹ : FracUnit R) : FractionRing R) (fun p => by
    obtain ⟨w, hw⟩ := h p
    have hv : Units.map (primeFractionMap p.asIdeal).toMonoidHom w⁻¹ = z⁻¹ := by
      rw [map_inv, hw]
    exact ⟨↑w⁻¹, congrArg Units.val hv⟩)
  have hab : a * b = 1 := by
    apply IsFractionRing.injective R (FractionRing R)
    rw [map_mul, map_one, ha, hb, Units.mul_inv]
  exact ⟨⟨a, b, hab, (mul_comm _ _).trans hab⟩, Units.ext ha⟩

end RegularFractions

section FrameComparison

variable {R S : Type u} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] {X : Scheme.{u}}

private def mapFraction (g : R →+* S) (h : Function.Injective g) :
    FractionRing R →+* FractionRing S :=
  IsFractionRing.lift (g := (algebraMap S (FractionRing S)).comp g)
    ((IsFractionRing.injective S _).comp h)

private theorem mapFraction_apply (g : R →+* S) (h : Function.Injective g) (r : R) :
    mapFraction g h (algebraMap R (FractionRing R) r) =
      algebraMap S (FractionRing S) (g r) := IsFractionRing.lift_algebraMap _ _

private def mapAtPrime (g : R →+* S) (q : PrimeSpectrum S) :
    Localization.AtPrime (PrimeSpectrum.comap g q).asIdeal →+* Localization.AtPrime q.asIdeal :=
  IsLocalization.lift (M := (PrimeSpectrum.comap g q).asIdeal.primeCompl)
    (g := (algebraMap S (Localization.AtPrime q.asIdeal)).comp g)
    (fun r => (IsLocalization.AtPrime.isUnit_to_map_iff
      (Localization.AtPrime q.asIdeal) q.asIdeal (g r)).mpr r.property)

private theorem mapAtPrime_fraction (g : R →+* S) (h : Function.Injective g) (q : PrimeSpectrum S) :
    (primeFractionMap q.asIdeal).comp (mapAtPrime g q) =
      (mapFraction g h).comp (primeFractionMap (PrimeSpectrum.comap g q).asIdeal) := by
  apply IsLocalization.ringHom_ext ((PrimeSpectrum.comap g q).asIdeal.primeCompl)
  ext r
  change primeFractionMap q.asIdeal (mapAtPrime g q (algebraMap R _ r)) =
    mapFraction g h (primeFractionMap (PrimeSpectrum.comap g q).asIdeal (algebraMap R _ r))
  have he : mapAtPrime g q (algebraMap R _ r) = algebraMap S _ (g r) :=
    IsLocalization.lift_eq _ _
  rw [he, primeFractionMap_algebraMap, primeFractionMap_algebraMap, mapFraction_apply]

private theorem mapFraction_generic (g : R →+* S) (h : Function.Injective g) :
    Spec.map (CommRingCat.ofHom (mapFraction g h)) ≫ genericToSpec R =
      genericToSpec S ≫ Spec.map (CommRingCat.ofHom g) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext (mapFraction_apply g h))

private theorem specMap_genericPoint (g : R →+* S) (h : Function.Injective g) :
    Spec.map (CommRingCat.ofHom g) (⊥ : PrimeSpectrum S) = (⊥ : PrimeSpectrum R) := by
  apply PrimeSpectrum.ext
  change Ideal.comap g (⊥ : PrimeSpectrum S).asIdeal = (⊥ : PrimeSpectrum R).asIdeal
  rw [PrimeSpectrum.asIdeal_bot, PrimeSpectrum.asIdeal_bot, Ideal.comap_bot_of_injective g h]

private theorem genericFrameValue_map (L : LineBundle X) (g : R →+* S)
    (hg : Function.Injective g) (f : Spec (CommRingCat.of R) ⟶ X)
    (i : X) (hi : f (⊥ : PrimeSpectrum R) ∈ L.trivializingOpen i)
    (hj : (Spec.map (CommRingCat.ofHom g) ≫ f) (⊥ : PrimeSpectrum S) ∈ L.trivializingOpen i) :
    Units.map (mapFraction g hg).toMonoidHom (genericFrameValue L f i hi) =
      genericFrameValue L (Spec.map (CommRingCat.ofHom g) ≫ f) i hj := by
  let j := f (⊥ : PrimeSpectrum R)
  have e : (Spec.map (CommRingCat.ofHom g) ≫ f) (⊥ : PrimeSpectrum S) = j :=
    congrArg f (specMap_genericPoint g hg)
  let U := L.trivializingOpen i ⊓ L.trivializingOpen j
  let a := mapFraction g hg
  let f₀ := genericToSpec R ≫ f
  let f₁ := genericToSpec S ≫ (Spec.map (CommRingCat.ofHom g) ≫ f)
  have hf : Spec.map (CommRingCat.ofHom a) ≫ f₀ = f₁ := by
    dsimp only [a, f₀, f₁]
    rw [← Category.assoc, mapFraction_generic, Category.assoc]
  have h₀ : ⊤ ≤ f₀ ⁻¹ᵁ U := generic_eval_mem f _ ⟨hi, L.mem_trivializingOpen j⟩
  have h₁ : ⊤ ≤ f₁ ⁻¹ᵁ U := generic_eval_mem (Spec.map (CommRingCat.ofHom g) ≫ f) _
    ⟨hj, e ▸ L.mem_trivializingOpen _⟩
  apply Units.ext
  have he (j' : X) (h : j' = j) (hh : ⊤ ≤ f₁ ⁻¹ᵁ (L.trivializingOpen i ⊓ L.trivializingOpen j')) :
      evalSpec f₁ hh (L.transition i j').val = evalSpec f₁ h₁ (L.transition i j).val := by
    subst j'
    rfl
  let j' := (Spec.map (CommRingCat.ofHom g) ≫ f) (⊥ : PrimeSpectrum S)
  change a (evalSpec f₀ h₀ (L.transition i j).val) =
    evalSpec f₁ (range_inf f₁ (generic_eval_mem _ _ hj)
      (generic_eval_mem _ _ (L.mem_trivializingOpen j'))) (L.transition i j').val
  rw [he j' e _]
  let h₂ : ⊤ ≤ (Spec.map (CommRingCat.ofHom a) ≫ f₀) ⁻¹ᵁ U := hf.symm ▸ h₁
  rw [← evalSpec_comp f₀ a h₀ h₂]
  exact evalSpec_congr hf U h₂ h₁ _

private def IsAffineFrame (L : LineBundle X) (f : Spec (CommRingCat.of R) ⟶ X)
    (b : FracUnit R) : Prop :=
  ∀ (p : PrimeSpectrum R) (i : X) (hi : f p ∈ L.trivializingOpen i),
    ∃ w : (Localization.AtPrime p.asIdeal)ˣ,
      Units.map (primeFractionMap p.asIdeal).toMonoidHom w =
        genericFrameValue L f i (generic_mem_of_mem f p hi) / b

private theorem localized_frame (L : LineBundle X) (g : R →+* S)
    (hg : Function.Injective g) (f : Spec (CommRingCat.of R) ⟶ X)
    (b : FracUnit R) (hb : IsAffineFrame L f b) :
    IsAffineFrame L (Spec.map (CommRingCat.ofHom g) ≫ f)
      (Units.map (mapFraction g hg).toMonoidHom b) := by
  intro q i hi
  let p := PrimeSpectrum.comap g q
  obtain ⟨w, hw⟩ := hb p i hi
  refine ⟨Units.map (mapAtPrime g q).toMonoidHom w, ?_⟩
  have he := congrArg (fun k : _ →+* _ => Units.map k.toMonoidHom w)
    (mapAtPrime_fraction g hg q)
  change Units.map (primeFractionMap q.asIdeal).toMonoidHom
    (Units.map (mapAtPrime g q).toMonoidHom w) =
      Units.map (mapFraction g hg).toMonoidHom
      (Units.map (primeFractionMap p.asIdeal).toMonoidHom w) at he
  rw [he, hw, map_div, genericFrameValue_map]

private theorem affine_frame_ratio (L : LineBundle X) (f : Spec (CommRingCat.of R) ⟶ X)
    (b c : FracUnit R) (hb : IsAffineFrame L f b) (hc : IsAffineFrame L f c) :
    ∃ v : Rˣ, Units.map (algebraMap R (FractionRing R)).toMonoidHom v = b / c := by
  apply regular_unit
  intro q
  obtain ⟨w, hw⟩ := hb q (f q) (L.mem_trivializingOpen _)
  obtain ⟨z, hz⟩ := hc q (f q) (L.mem_trivializingOpen _)
  refine ⟨z / w, ?_⟩
  rw [map_div, hw, hz]
  exact div_div_div_cancel_left _ _ _

end FrameComparison

private abbrev doubledVertex (k : Type u) [Field k] (t : Bool) : doubledCone k :=
  (constantDoubledCover k).f t (coneVertex k)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private def counterexample_vertex_fiber_iso (k : Type u) [Field k] (t : Bool) :
    vertexFiber k t ≅ (counterexampleMap k).fiber (doubledVertex k t) := by
  let b : cone k ⟶ doubledCone k := (constantDoubledCover k).f t
  letI : IsOpenImmersion b := constantGluingCover_open (puncturedCone k).ι (puncturedCone k).ι t
  let x : cone k := (vertexMap k) (IsLocalRing.closedPoint k)
  let z := b x
  let q : Spec (CommRingCat.of k) ⟶ Spec ((cone k).residueField x) :=
    Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo (vertexMap k)))
  letI : IsIso q := spec_surjective_residue_isIso _ (coneResidue_surjective k)
  let r : Spec ((cone k).residueField x) ⟶ Spec ((doubledCone k).residueField z) :=
    Spec.map (b.residueFieldMap x)
  letI : IsIso (b.residueFieldMap x) := open_residue_isIso (f := b) (by infer_instance) x
  letI : IsIso r := by
    dsimp only [r]
    change IsIso (Scheme.Spec.map (b.residueFieldMap x).op)
    infer_instance
  let e : Spec (CommRingCat.of k) ≅ Spec ((doubledCone k).residueField z) :=
    (asIso q) ≪≫ (asIso r)
  have he : e.hom ≫ (doubledCone k).fromSpecResidueField z = vertexMap k ≫ b := by
    change (q ≫ Spec.map (b.residueFieldMap x)) ≫ _ = _
    rw [Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← Category.assoc]
    rw [Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField]
  let h := (IsPullback.of_hasPullback (resolutionMap k t) (vertexMap k)).paste_horiz
    (counterexample_pullback k t)
  let p := pullback.snd (resolutionMap k t) (vertexMap k)
  have hp : IsPullback (pullback.fst (resolutionMap k t) (vertexMap k) ≫ (counterexampleCover k).f t)
      (p ≫ e.hom) (counterexampleMap k) ((doubledCone k).fromSpecResidueField z) := by
    exact h.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _) (by simp) (by simp [p])
      (by simp) (by simpa only [Iso.refl_hom, Category.comp_id] using he.symm)
  exact hp.isoPullback


private abbrev lineOverlapRing (k : Type u) [Field k] :=
  Localization.Away (Polynomial.X : Polynomial k)

private abbrev lineOverlapIncl (k : Type u) [Field k] :
    Polynomial k →+* lineOverlapRing k := algebraMap _ _

private abbrev lineOverlapInv (k : Type u) [Field k] : lineOverlapRing k :=
  IsLocalization.Away.invSelf (Polynomial.X : Polynomial k)

private theorem lineOverlap_mul_inv (k : Type u) [Field k] :
    lineOverlapIncl k Polynomial.X * lineOverlapInv k = 1 :=
  IsLocalization.Away.mul_invSelf _

private def lineOverlapMaps (k : Type u) [Field k] : Bool → Polynomial k →+* lineOverlapRing k
  | false => lineOverlapIncl k
  | true => Polynomial.eval₂RingHom ((lineOverlapIncl k).comp Polynomial.C) (lineOverlapInv k)

private def lineOverlapFromResolution (k : Type u) [Field k] :
    overlapRing k →+* lineOverlapRing k :=
  IsLocalization.Away.lift (chartSlope k)
    (g := (lineOverlapIncl k).comp (chartZeroSection k))
    (by change IsUnit (lineOverlapIncl k (chartZeroSection k (chartSlope k)))
        rw [show chartZeroSection k (chartSlope k) = Polynomial.X by simp [chartZeroSection]]
        exact isUnit_iff_exists_inv.mpr ⟨_, lineOverlap_mul_inv k⟩)

private theorem lineOverlapFromResolution_apply (k : Type u) [Field k] (r : resolutionChart k) :
    lineOverlapFromResolution k (overlapIncl k r) = lineOverlapIncl k (chartZeroSection k r) :=
  IsLocalization.Away.lift_eq _ _ _

private theorem lineOverlapFromResolution_inv (k : Type u) [Field k] :
    lineOverlapFromResolution k (inverseSlope k) = lineOverlapInv k := by
  have h := congrArg (lineOverlapFromResolution k) (slope_mul_inverse k)
  rw [map_mul, map_one, lineOverlapFromResolution_apply] at h
  rw [show chartZeroSection k (chartSlope k) = Polynomial.X by simp [chartZeroSection]] at h
  calc
    _ = (lineOverlapInv k * lineOverlapIncl k Polynomial.X) *
        lineOverlapFromResolution k (inverseSlope k) := by rw [mul_comm (lineOverlapInv k), lineOverlap_mul_inv, one_mul]
    _ = _ := by rw [mul_assoc, h, mul_one]

private theorem lineOverlap_chart_comm (k : Type u) [Field k] (i : Bool) :
    Spec.map (CommRingCat.ofHom (lineOverlapMaps k i)) ≫ chartZeroImmersion k =
      Spec.map (CommRingCat.ofHom (lineOverlapFromResolution k)) ≫ resolutionOverlap k i := by
  cases i
  · rw [← Spec.map_comp]
    change _ = Spec.map (CommRingCat.ofHom (lineOverlapFromResolution k)) ≫ chartInl k
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext (fun r => (lineOverlapFromResolution_apply k r).symm)
  · rw [← Spec.map_comp]
    change _ = Spec.map (CommRingCat.ofHom (lineOverlapFromResolution k)) ≫
      (Spec.map (CommRingCat.ofHom (overlapSwap k)) ≫ chartInl k)
    rw [← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      change (lineOverlapMaps k true) (chartZeroSection k (MvPolynomial.C r)) =
        lineOverlapFromResolution k (overlapSwap k (overlapIncl k (MvPolynomial.C r)))
      rw [overlapSwap_apply, overlapSwapChart, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
        lineOverlapFromResolution_apply]
      simp [chartZeroSection, lineOverlapMaps]
    · intro j
      change (lineOverlapMaps k true) (chartZeroSection k (MvPolynomial.X j)) =
        lineOverlapFromResolution k (overlapSwap k (overlapIncl k (MvPolynomial.X j)))
      rw [overlapSwap_apply, overlapSwapChart, MvPolynomial.eval₂Hom_X']
      cases j with
      | none =>
        rw [lineOverlapFromResolution_inv]
        simp [chartZeroSection, lineOverlapMaps]
      | some j =>
        rw [map_mul, lineOverlapFromResolution_apply, lineOverlapFromResolution_apply]
        simp [chartZeroSection, lineOverlapMaps]

private theorem lineOverlap_fiber_comm (k : Type u) [Field k] (t : Bool) :
    Spec.map (CommRingCat.ofHom (lineOverlapMaps k false)) ≫ vertexFiberChart k t false =
      Spec.map (CommRingCat.ofHom (lineOverlapMaps k true)) ≫ vertexFiberChart k t true := by
  apply pullback.hom_ext
  · simp only [Category.assoc, vertexFiberChart, pullback.lift_fst]
    rw [← Category.assoc, ← Category.assoc (Spec.map (CommRingCat.ofHom (lineOverlapMaps k true))),
      lineOverlap_chart_comm, lineOverlap_chart_comm, Category.assoc, Category.assoc,
      resolutionOverlap_comm k false true]
  · simp only [Category.assoc, vertexFiberChart, pullback.lift_snd]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext r
    change lineOverlapMaps k false (Polynomial.C r) = lineOverlapMaps k true (Polynomial.C r)
    simp [lineOverlapMaps]

private instance vertexFiberChart_open (k : Type u) [Field k] (t i : Bool) :
    IsOpenImmersion (vertexFiberChart k t i) :=
  (vertexFiberCover k t).map_prop i

private theorem vertexFiberChart_cross_preimage (k : Type u) [Field k] (t i j : Bool)
    (hij : i ≠ j) :
    (vertexFiberChart k t i) ⁻¹ᵁ (vertexFiberChart k t j).opensRange =
      PrimeSpectrum.basicOpen (Polynomial.X : Polynomial k) := by
  ext x
  change vertexFiberChart k t i x ∈ Set.range (vertexFiberChart k t j) ↔ _
  have h := (vertexFiberChart_isPullback k t i).w
  have hf : pullback.fst (resolutionMap k t) (vertexMap k) (vertexFiberChart k t i x) =
      (resolutionCover k).f i (chartZeroImmersion k x) :=
    congrFun (congrArg (fun f : _ ⟶ _ => (f : _ → _)) h) x
  have hr : vertexFiberChart k t i x ∈ Set.range (vertexFiberChart k t j) ↔
      (resolutionCover k).f i (chartZeroImmersion k x) ∈ Set.range ((resolutionCover k).f j) := by
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨chartZeroImmersion k z, ?_⟩
      have hh := congrFun (congrArg (fun f : _ ⟶ _ => (f : _ → _))
        (vertexFiberChart_isPullback k t j).w) z
      exact hh.symm.trans ((congrArg (pullback.fst (resolutionMap k t) (vertexMap k)) hz).trans hf)
    · rintro ⟨z, hz⟩
      obtain ⟨w, hw, _⟩ := Scheme.exists_preimage_of_isPullback
        (vertexFiberChart_isPullback k t j) (vertexFiberChart k t i x) z (hf.trans hz.symm)
      exact ⟨w, hw⟩
  rw [hr, gluing_cross_range _ _ _ _ hij.symm]
  have hh : Set.range (if i then chartInr k else chartInl k) =
      ((PrimeSpectrum.basicOpen (chartSlope k)).1 : Set (Spec (CommRingCat.of (resolutionChart k)))) := by
    cases i
    · exact resolutionOverlap_range k false
    · exact resolutionOverlap_range k true
  rw [hh]
  change chartZeroSection k (chartSlope k) ∉ x.asIdeal ↔ Polynomial.X ∉ x.asIdeal
  simp [chartZeroSection]

private theorem lineOverlapMap_X (k : Type u) [Field k] :
    lineOverlapMaps k true Polynomial.X = lineOverlapInv k := by simp [lineOverlapMaps]

private def lineOverlapSwap (k : Type u) [Field k] : lineOverlapRing k →+* lineOverlapRing k :=
  IsLocalization.Away.lift (Polynomial.X : Polynomial k) (g := lineOverlapMaps k true) (by
    rw [lineOverlapMap_X]
    exact isUnit_iff_exists_inv.mpr ⟨lineOverlapIncl k Polynomial.X,
      (mul_comm _ _).trans (lineOverlap_mul_inv k)⟩)

private theorem lineOverlapSwap_apply (k : Type u) [Field k] (p : Polynomial k) :
    lineOverlapSwap k (lineOverlapIncl k p) = lineOverlapMaps k true p :=
  IsLocalization.Away.lift_eq _ _ _

private theorem lineOverlapSwap_inverse (k : Type u) [Field k] :
    lineOverlapSwap k (lineOverlapInv k) = lineOverlapIncl k Polynomial.X := by
  have h := congrArg (lineOverlapSwap k) (lineOverlap_mul_inv k)
  rw [map_mul, map_one, lineOverlapSwap_apply, lineOverlapMap_X] at h
  calc
    _ = (lineOverlapIncl k Polynomial.X * lineOverlapInv k) * lineOverlapSwap k (lineOverlapInv k) := by
      rw [lineOverlap_mul_inv, one_mul]
    _ = _ := by rw [mul_assoc, h, mul_one]

private def lineOverlapSwapEquiv (k : Type u) [Field k] : lineOverlapRing k ≃+* lineOverlapRing k :=
  RingEquiv.ofBijective (lineOverlapSwap k) (show Function.Involutive (lineOverlapSwap k) from by
    have h : (lineOverlapSwap k).comp (lineOverlapSwap k) = RingHom.id _ := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial k))
      apply Polynomial.ringHom_ext
      · intro r
        change lineOverlapSwap k (lineOverlapSwap k (lineOverlapIncl k (Polynomial.C r))) =
          lineOverlapIncl k (Polynomial.C r)
        simp [lineOverlapSwap_apply, lineOverlapMaps]
      · change lineOverlapSwap k (lineOverlapSwap k (lineOverlapIncl k Polynomial.X)) =
          lineOverlapIncl k Polynomial.X
        rw [lineOverlapSwap_apply, lineOverlapMap_X, lineOverlapSwap_inverse]
    intro z
    exact DFunLike.congr_fun h z).bijective

private theorem lineOverlapMap_true_comp (k : Type u) [Field k] :
    Spec.map (CommRingCat.ofHom (lineOverlapMaps k true)) =
      (Scheme.Spec.mapIso (lineOverlapSwapEquiv k).toCommRingCatIso.op).hom ≫
        Spec.map (CommRingCat.ofHom (lineOverlapMaps k false)) := by
  change _ = Spec.map (CommRingCat.ofHom (lineOverlapSwap k)) ≫
    Spec.map (CommRingCat.ofHom (lineOverlapMaps k false))
  rw [← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext (fun r => (lineOverlapSwap_apply k r).symm))

private instance lineOverlapMaps_open (k : Type u) [Field k] (i : Bool) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (lineOverlapMaps k i))) := by
  cases i
  · exact Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of (Polynomial k))
      Polynomial.X
  · rw [lineOverlapMap_true_comp]
    letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (lineOverlapMaps k false))) :=
      Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of (Polynomial k)) Polynomial.X
    infer_instance

private theorem lineOverlapMaps_range (k : Type u) [Field k] (i : Bool) :
    (Spec.map (CommRingCat.ofHom (lineOverlapMaps k i))).opensRange =
      PrimeSpectrum.basicOpen (Polynomial.X : Polynomial k) := by
  have h : (Spec.map (CommRingCat.ofHom (lineOverlapMaps k false))).opensRange =
      PrimeSpectrum.basicOpen (Polynomial.X : Polynomial k) :=
    TopologicalSpace.Opens.ext (PrimeSpectrum.localization_away_comap_range _ _)
  cases i
  · exact h
  · have e := lineOverlapMap_true_comp k
    let I := Scheme.Spec.mapIso (lineOverlapSwapEquiv k).toCommRingCatIso.op
    change (Spec.map (CommRingCat.ofHom (lineOverlapMaps k true))).opensRange = _
    exact TopologicalSpace.Opens.ext (by
      change Set.range (Spec.map (CommRingCat.ofHom (lineOverlapMaps k true))) = _
      rw [e]
      change Set.range ((Spec.map (CommRingCat.ofHom (lineOverlapMaps k false))) ∘ I.hom) = _
      have hI : Set.range I.hom = Set.univ := by
        rw [Set.range_eq_univ]
        intro z
        exact ⟨I.inv z, congrFun (congrArg (fun g : _ ⟶ _ => (g : _ → _)) I.inv_hom_id) z⟩
      rw [Set.range_comp, hI, Set.image_univ]
      exact congrArg SetLike.coe h)

private theorem vertexFiber_irreducible (k : Type u) [Field k] (t : Bool) :
    IrreducibleSpace (vertexFiber k t) := by
  let d := Spec.map (CommRingCat.ofHom (lineOverlapMaps k true))
  let a := lineOverlapIncl k
  have hinj : Function.Injective a := IsLocalization.injective (lineOverlapRing k)
    (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero)
  letI : Nontrivial (lineOverlapRing k) := hinj.nontrivial
  letI : Nonempty (Spec (CommRingCat.of (lineOverlapRing k))) := by
    obtain ⟨P, hP⟩ := Ideal.exists_maximal (lineOverlapRing k)
    letI := hP
    exact ⟨⟨P, inferInstance⟩⟩
  have hd : DenseRange d := d.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace d
  have hr : vertexFiberChart k t true '' Set.range d ⊆ Set.range (vertexFiberChart k t false) := by
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨Spec.map (CommRingCat.ofHom (lineOverlapMaps k false)) w,
      congrFun (congrArg (fun g : _ ⟶ _ => (g : _ → _)) (lineOverlap_fiber_comm k t)) w⟩
  have h : closure (Set.range (vertexFiberChart k t false)) = Set.univ := by
    refine Set.eq_univ_of_forall fun z => ?_
    obtain ⟨i, x, rfl⟩ := (vertexFiberCover k t).exists_eq z
    cases i
    · exact subset_closure ⟨x, rfl⟩
    · have hs := image_closure_subset_closure_image (vertexFiberChart k t true).continuous
        (s := Set.range d)
      rw [hd.closure_range, Set.image_univ] at hs
      exact closure_mono hr (hs ⟨x, rfl⟩)
  apply (irreducibleSpace_def _).mpr
  change IsIrreducible (Set.univ : Set (vertexFiber k t))
  rw [← h]
  have hh := (IrreducibleSpace.isIrreducible_univ (polyChart k)).image
    (vertexFiberChart k t false) (vertexFiberChart k t false).continuous.continuousOn
  rw [Set.image_univ] at hh
  exact hh.closure

private theorem vertexFiber_nontrivial (k : Type u) [Field k] (t : Bool) :
    Nontrivial (vertexFiber k t) := by
  let p : PrimeSpectrum (Polynomial k) :=
    ⟨Ideal.span {Polynomial.X}, (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X⟩
  refine ⟨⟨vertexFiberChart k t false p, vertexFiberChart k t false (⊥ : PrimeSpectrum (Polynomial k)), fun h => ?_⟩⟩
  have e := (vertexFiberChart k t false).isOpenEmbedding.injective h
  have hx : Polynomial.X ∈ p.asIdeal := Ideal.subset_span (Set.mem_singleton _)
  exact Polynomial.X_ne_zero (Ideal.mem_bot.mp (e ▸ hx))

private theorem vertexFiber_not_affine (k : Type u) [Field k] (t : Bool) :
    ¬ IsAffine (vertexFiber k t) := by
  letI := resolution_proper k t
  letI := vertexFiber_irreducible k t
  letI := vertexFiber_nontrivial k t
  exact not_affine_of_proper_over_field (pullback.snd (resolutionMap k t) (vertexMap k))

private theorem evalSpec_range_bijective {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion f]
    (U : X.Opens) (hU : U = f.opensRange) (h : ⊤ ≤ f ⁻¹ᵁ U) :
    Function.Bijective (evalSpec f h) := by
  rw [← f.image_top_eq_opensRange] at hU
  subst U
  have hh : (f.appIso ⊤).hom = f.appLE (f ''ᵁ ⊤) ⊤ h := f.appIso_hom' _
  unfold evalSpec
  rw [← hh]
  exact (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.bijective.comp
    ((f.appIso ⊤).commRingCatIsoToRingEquiv.bijective)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem basicOpen_evalSpec {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : Spec (CommRingCat.of R) ⟶ X) {U : X.Opens} (h : ⊤ ≤ f ⁻¹ᵁ U) (r : Γ(X,U)) :
    f ⁻¹ᵁ X.basicOpen r = PrimeSpectrum.basicOpen (evalSpec f h r) := by
  ext p
  change PrimeSpectrum R at p
  letI : p.asIdeal.IsPrime := p.isPrime
  change f p ∈ X.basicOpen r ↔ evalSpec f h r ∉ p.asIdeal
  let g := atPrimeToSpec p ≫ f
  have hp : g (IsLocalRing.closedPoint _) = f p := congrArg f (atPrimeToSpec_point p)
  have hg : ⊤ ≤ g ⁻¹ᵁ U := fun _ _ => h trivial
  rw [← hp, evalSpec_basicOpen g hg]
  have he := evalSpec_comp f (algebraMap R (Localization.AtPrime p.asIdeal)) h hg r
  rw [show evalSpec g hg r = _ from he]
  exact IsLocalization.AtPrime.isUnit_to_map_iff _ p.asIdeal _

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem projective_of_spec_charts {R S : Type u} [CommRing R] [CommRing S]
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] [Subsingleton Y]
    (c : Bool → (Spec (CommRingCat.of R) ⟶ X)) [∀ i, IsOpenImmersion (c i)]
    (hc : ∀ x : X, x ∈ (c false).opensRange ∨ x ∈ (c true).opensRange)
    (x : R) (a : Bool → R →+* S)
    (hd : ∀ i, IsOpenImmersion (Spec.map (CommRingCat.ofHom (a i))))
    (hr : ∀ i, (Spec.map (CommRingCat.ofHom (a i))).opensRange = PrimeSpectrum.basicOpen x)
    (hcross : ∀ i j, i ≠ j → (c i) ⁻¹ᵁ (c j).opensRange = PrimeSpectrum.basicOpen x)
    (hcomm : Spec.map (CommRingCat.ofHom (a false)) ≫ c false =
      Spec.map (CommRingCat.ofHom (a true)) ≫ c true)
    (hu : a false x * a true x = 1) :
    ProjectiveMorphism f := by
  let U (i : Bool) := (c i).opensRange
  have hU (i : Bool) : IsAffineOpen (U i) := by
    change IsAffineOpen (c i).opensRange
    rw [← (c i).image_top_eq_opensRange, (c i).isAffineOpen_iff_of_isOpenImmersion]
    exact isAffineOpen_top _
  have hci (i : Bool) : ⊤ ≤ (c i) ⁻¹ᵁ U i := fun q _ => ⟨q, rfl⟩
  let E (i : Bool) := evalSpec (c i) (hci i)
  have hE (i : Bool) : Function.Bijective (E i) := evalSpec_range_bijective _ _ rfl _
  choose z hz using fun i => (hE i).2 x
  have hzOpen (i j : Bool) (hij : i ≠ j) : X.basicOpen (z i) = U i ⊓ U j := by
    have he : (c i) ⁻¹ᵁ X.basicOpen (z i) = PrimeSpectrum.basicOpen x := by
      rw [basicOpen_evalSpec (c i) (hci i), show evalSpec (c i) (hci i) (z i) = x from hz i]
    have himg := (c i).image_preimage_eq_opensRange_inf (X.basicOpen (z i))
    have hle : X.basicOpen (z i) ≤ U i := X.basicOpen_le _
    rw [inf_eq_right.mpr hle, he] at himg
    rw [← himg, ← hcross i j hij, (c i).image_preimage_eq_opensRange_inf]
  let W := U false ⊓ U true
  let d (i : Bool) := Spec.map (CommRingCat.ofHom (a i))
  let g := d false ≫ c false
  letI (i : Bool) : IsOpenImmersion (d i) := hd i
  have hg : g.opensRange = W := by
    change (d false ≫ c false).opensRange = W
    rw [Scheme.Hom.opensRange_comp, show (d false).opensRange = _ from hr false,
      ← hcross false true (by decide), (c false).image_preimage_eq_opensRange_inf]
  have hgw : ⊤ ≤ g ⁻¹ᵁ W := fun q _ => hg ▸ ⟨q, rfl⟩
  have he (i : Bool) (h : W ≤ U i) : evalSpec g hgw (restrictSection h (z i)) = a i x := by
    rw [evalSpec_restrict]
    have e : g = d i ≫ c i := by cases i <;> first | rfl | exact hcomm
    let hh : ⊤ ≤ (d i ≫ c i) ⁻¹ᵁ U i := fun p _ => ⟨d i p, rfl⟩
    rw [evalSpec_congr e _ _ hh, evalSpec_comp (c i) (a i) (hci i) hh]
    exact congrArg (a i) (hz i)
  let z₀ := restrictSection (U := W) inf_le_left (z false)
  let z₁ := restrictSection (U := W) inf_le_right (z true)
  have hzprod : z₀ * z₁ = 1 := by
    apply (evalSpec_range_bijective g W hg.symm hgw).1
    rw [map_mul, map_one, he false inf_le_left, he true inf_le_right]
    exact hu
  let e : Γ(X,W)ˣ := ⟨z₀, z₁, hzprod, (mul_comm z₁ z₀).trans hzprod⟩
  let b (i j : Bool) : Γ(X,U j) := if i = j then 1 else z j
  apply projective_of_two_affine_opens f U hU hc e b
  · intro i
    cases i
    · change restrictSection inf_le_left (1 : Γ(X,U false)) = z₀ * z₁
      rw [restrict_one, hzprod]
    · change z₀ = z₀ * restrictSection inf_le_right (1 : Γ(X,U true))
      rw [restrict_one, mul_one]
  · intro i j
    by_cases h : i = j
    · subst j
      simp [b, Scheme.basicOpen_one]
    · change X.basicOpen (if i = j then 1 else z j) = _
      rw [if_neg h, hzOpen j i (Ne.symm h), inf_comm]


set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem counterexample_vertex_fiber_projective (k : Type u) [Field k] (t : Bool) :
    ProjectiveMorphism ((counterexampleMap k).fiberToSpecResidueField (doubledVertex k t)) := by
  letI := counterexample_proper k
  letI : IsProper ((counterexampleMap k).fiberToSpecResidueField (doubledVertex k t)) := by
    change IsProper (pullback.snd (counterexampleMap k)
      ((doubledCone k).fromSpecResidueField (doubledVertex k t)))
    infer_instance
  let e := counterexample_vertex_fiber_iso k t
  let c (i : Bool) := vertexFiberChart k t i ≫ e.hom
  letI (i : Bool) : IsOpenImmersion (c i) := by
    dsimp only [c]
    infer_instance
  refine projective_of_spec_charts _ c ?_ (Polynomial.X : Polynomial k) (lineOverlapMaps k)
    (lineOverlapMaps_open k) (lineOverlapMaps_range k) ?_ ?_ ?_
  · intro z
    obtain ⟨i, p, hp⟩ := (vertexFiberCover k t).exists_eq (e.inv z)
    have hz : c i p = z := by
      change e.hom (vertexFiberChart k t i p) = z
      change vertexFiberChart k t i p = e.inv z at hp
      rw [hp]
      exact congrFun (congrArg (fun g : _ ⟶ _ => (g : _ → _)) e.inv_hom_id) z
    cases i
    · exact Or.inl ⟨p, hz⟩
    · exact Or.inr ⟨p, hz⟩
  · intro i j hij
    rw [← vertexFiberChart_cross_preimage k t i j hij]
    ext p
    change e.hom (vertexFiberChart k t i p) ∈ Set.range (c j) ↔
      vertexFiberChart k t i p ∈ Set.range (vertexFiberChart k t j)
    exact ⟨fun ⟨q, hq⟩ => ⟨q, e.hom.isOpenEmbedding.injective hq⟩,
      fun ⟨q, hq⟩ => ⟨q, congrArg e.hom hq⟩⟩
  · change _ ≫ vertexFiberChart k t false ≫ e.hom = _ ≫ vertexFiberChart k t true ≫ e.hom
    rw [← Category.assoc, ← Category.assoc, lineOverlap_fiber_comm]
  · rw [lineOverlapMap_X]
    exact lineOverlap_mul_inv k

private theorem counterexample_vertex_fiber_not_affine (k : Type u) [Field k] (t : Bool) :
    ¬ IsAffine ((counterexampleMap k).fiber (doubledVertex k t)) := by
  intro h
  letI := h
  exact vertexFiber_not_affine k t (isAffine_of_isAffineHom
    (counterexample_vertex_fiber_iso k t).hom)

private theorem doubledVertex_outside_other (k : Type u) [Field k] (t i : Bool) (h : i ≠ t) :
    doubledVertex k t ∉ Set.range ((constantDoubledCover k).f i) := by
  intro hn
  have hp := (gluing_cross_range (puncturedCone k).ι (puncturedCone k).ι i t h (coneVertex k)).mp hn
  simp only [ite_self, Scheme.Opens.range_ι] at hp
  exact hp rfl

private theorem doubledVertex_closed (k : Type u) [Field k] (t : Bool) :
    IsClosed ({doubledVertex k t} : Set (doubledCone k)) := by
  let b (i : Bool) := (constantDoubledCover k).f i
  letI (i : Bool) : IsOpenImmersion (b i) :=
    constantGluingCover_open (puncturedCone k).ι (puncturedCone k).ι i
  let W := (b t) ''ᵁ (puncturedCone k) ⊔ (b (!t)).opensRange
  have hnt : (!t) ≠ t := by cases t <;> decide
  have hW : (W : Set (doubledCone k)) = {doubledVertex k t}ᶜ := by
    ext z
    change z ∈ ((b t) '' (puncturedCone k) : Set (doubledCone k)) ∨
        z ∈ Set.range (b (!t)) ↔ z ≠ doubledVertex k t
    constructor
    · intro hz e
      subst z
      rcases hz with ⟨p, hp, h⟩ | h
      · have hh := (b t).isOpenEmbedding.injective h
        exact hp hh
      · exact doubledVertex_outside_other k t (!t) hnt h
    · intro hz
      obtain ⟨i, p, rfl⟩ := (constantDoubledCover k).exists_eq z
      by_cases hit : i = t
      · subst i
        exact Or.inl ⟨p, fun h => hz (congrArg (b t) h), rfl⟩
      · have hi : i = !t := by cases i <;> cases t <;> first | rfl | contradiction
        subst i
        exact Or.inr ⟨p, rfl⟩
  exact isOpen_compl_iff.mp (hW ▸ W.2)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem counterexample_fiber_properties (k : Type u) [Field k] (y : doubledCone k) :
    Smooth ((counterexampleMap k).fiberToSpecResidueField y) ∧
      ProjectiveMorphism ((counterexampleMap k).fiberToSpecResidueField y) := by
  obtain ⟨t, p, rfl⟩ := (constantDoubledCover k).exists_eq y
  by_cases h : p = coneVertex k
  · subst p
    exact ⟨counterexample_vertex_fiber_smooth k t, counterexample_vertex_fiber_projective k t⟩
  · exact counterexample_regular_fiber_properties k t p h

section NormalizedCoefficients

variable {R : Type u} [CommRing R] [IsDomain R] {X : Scheme.{u}}

private def normalizedCoefficientAt {L : LineBundle X} {W : X.Opens} {n : ℕ}
    (s : PowerSection L W n) (f : Spec (CommRingCat.of R) ⟶ X)
    (hf : ⊤ ≤ f ⁻¹ᵁ W) (b : FracUnit R)
    (i : X) (hi : f (⊥ : PrimeSpectrum R) ∈ L.trivializingOpen i) : FractionRing R :=
  evalSpec (genericToSpec R ≫ f) (range_inf _ (fun _ _ => hf trivial)
    (generic_eval_mem f _ hi)) (s.coeff i) *
    ↑((b / genericFrameValue L f i hi) ^ n)

private theorem normalizedCoefficientAt_eq {L : LineBundle X} {W : X.Opens} {n : ℕ}
    (s : PowerSection L W n) (f : Spec (CommRingCat.of R) ⟶ X)
    (hf : ⊤ ≤ f ⁻¹ᵁ W) (b : FracUnit R) (i j : X)
    (hi : f (⊥ : PrimeSpectrum R) ∈ L.trivializingOpen i)
    (hj : f (⊥ : PrimeSpectrum R) ∈ L.trivializingOpen j) :
    normalizedCoefficientAt s f hf b i hi = normalizedCoefficientAt s f hf b j hj := by
  let g := genericToSpec R ≫ f
  let V := W ⊓ (L.trivializingOpen i ⊓ L.trivializingOpen j)
  have hV : ⊤ ≤ g ⁻¹ᵁ V := range_inf g (fun _ _ => hf trivial)
    (generic_eval_mem f _ ⟨hi, hj⟩)
  have e := congrArg (evalSpec g hV) (s.compatible i j)
  simp only [map_mul, map_pow, evalSpec_restrict] at e
  have hu : genericTransition L f i j hi hj * (b / genericFrameValue L f i hi) =
      b / genericFrameValue L f j hj := by
    rw [← genericFrameValue_relation, mul_comm _ (b / _), div_mul_div_cancel]
  have hu' := congrArg (fun v : FracUnit R => (v : FractionRing R)) hu
  change evalSpec g _ (L.transition i j).val * ↑(b / genericFrameValue L f i hi) =
    ↑(b / genericFrameValue L f j hj) at hu'
  unfold normalizedCoefficientAt
  rw [e]
  simp only [Units.val_pow_eq_pow_val]
  rw [mul_right_comm, ← mul_pow, hu', mul_comm]

private def normalizedCoefficient {L : LineBundle X} {W : X.Opens} {n : ℕ}
    (s : PowerSection L W n) (f : Spec (CommRingCat.of R) ⟶ X)
    (hf : ⊤ ≤ f ⁻¹ᵁ W) (b : FracUnit R) : FractionRing R :=
  normalizedCoefficientAt s f hf b (f (⊥ : PrimeSpectrum R)) (L.mem_trivializingOpen _)

private theorem normalizedCoefficient_local {L : LineBundle X} {W : X.Opens} {n : ℕ}
    (s : PowerSection L W n) (f : Spec (CommRingCat.of R) ⟶ X)
    (hf : ⊤ ≤ f ⁻¹ᵁ W) (b : FracUnit R) (p : PrimeSpectrum R) (i : X)
    (hi : f p ∈ L.trivializingOpen i) (v : (Localization.AtPrime p.asIdeal)ˣ)
    (hv : Units.map (primeFractionMap p.asIdeal).toMonoidHom v =
      genericFrameValue L f i (generic_mem_of_mem f p hi) / b) :
    primeFractionMap p.asIdeal
        (evalSpec (atPrimeToSpec p ≫ f)
          (range_inf _ (fun _ _ => hf trivial) (local_eval_mem f _ p hi)) (s.coeff i) *
            ↑(v⁻¹ ^ n)) =
      normalizedCoefficient s f hf b := by
  rw [normalizedCoefficient, normalizedCoefficientAt_eq s f hf b _ i _
    (generic_mem_of_mem f p hi), normalizedCoefficientAt]
  let φ := primeFractionMap p.asIdeal
  let g := atPrimeToSpec p ≫ f
  let U := W ⊓ L.trivializingOpen i
  let hg : ⊤ ≤ g ⁻¹ᵁ U := range_inf _ (fun _ _ => hf trivial) (local_eval_mem f _ p hi)
  have e : Spec.map (CommRingCat.ofHom φ) ≫ g = genericToSpec R ≫ f := by
    dsimp only [φ, g]
    rw [← Category.assoc, atPrime_generic_comp]
  let hg' : ⊤ ≤ (Spec.map (CommRingCat.ofHom φ) ≫ g) ⁻¹ᵁ U := e.symm ▸
    range_inf _ (fun _ _ => hf trivial) (generic_eval_mem f _ (generic_mem_of_mem f p hi))
  have hcoef : φ (evalSpec g hg (s.coeff i)) =
      evalSpec (genericToSpec R ≫ f) (e ▸ hg') (s.coeff i) :=
    (evalSpec_comp g φ hg hg' _).symm.trans (evalSpec_congr e U hg' _ _)
  have hpow : φ (↑(v⁻¹ ^ n)) = ↑((b / genericFrameValue L f i (generic_mem_of_mem f p hi)) ^ n) := by
    have hunit : Units.map φ.toMonoidHom (v⁻¹ ^ n) =
        (b / genericFrameValue L f i (generic_mem_of_mem f p hi)) ^ n := by
      rw [map_pow, map_inv, hv, inv_div]
    exact congrArg Units.val hunit
  rw [map_mul, hcoef, hpow]

private theorem normalizedCoefficient_regular {L : LineBundle X} {W : X.Opens} {n : ℕ}
    (s : PowerSection L W n) (f : Spec (CommRingCat.of R) ⟶ X)
    (hf : ⊤ ≤ f ⁻¹ᵁ W) (b : FracUnit R)
    (hb : ∀ (p : PrimeSpectrum R) (i : X) (hi : f p ∈ L.trivializingOpen i),
      ∃ w : (Localization.AtPrime p.asIdeal)ˣ,
        Units.map (primeFractionMap p.asIdeal).toMonoidHom w =
          genericFrameValue L f i (generic_mem_of_mem f p hi) / b) :
    ∃ r : R, algebraMap R (FractionRing R) r = normalizedCoefficient s f hf b ∧
      ∀ p : PrimeSpectrum R, f p ∈ (⋃ i : X, (X.basicOpen (s.coeff i) : Set X)) ↔
        r ∉ p.asIdeal := by
  have hloc (p : PrimeSpectrum R) (i : X) (hi : f p ∈ L.trivializingOpen i) :=
    normalizedCoefficient_local s f hf b p i hi
  obtain ⟨r, hr⟩ := regular_fraction (normalizedCoefficient s f hf b) (fun p => by
    let hi := L.mem_trivializingOpen (f p)
    obtain ⟨v, hv⟩ := hb p (f p) hi
    exact ⟨_, hloc p (f p) hi v hv⟩)
  refine ⟨r, hr, fun p => ?_⟩
  have eqv (i : X) (hi : f p ∈ L.trivializingOpen i) :
      f p ∈ X.basicOpen (s.coeff i) ↔ r ∉ p.asIdeal := by
    obtain ⟨v, hv⟩ := hb p i hi
    let g := atPrimeToSpec p ≫ f
    let h : ⊤ ≤ g ⁻¹ᵁ (W ⊓ L.trivializingOpen i) :=
      range_inf _ (fun _ _ => hf trivial) (local_eval_mem f _ p hi)
    have he := hloc p i hi v hv
    have hh : evalSpec g h (s.coeff i) * ↑(v⁻¹ ^ n) =
        algebraMap R (Localization.AtPrime p.asIdeal) r := by
      apply primeFractionMap_injective p.asIdeal
      exact he.trans (hr.symm.trans (primeFractionMap_algebraMap p.asIdeal r).symm)
    rw [← (show g (IsLocalRing.closedPoint _) = f p from congrArg f (atPrimeToSpec_point p)),
      evalSpec_basicOpen g h]
    change IsUnit (evalSpec g h (s.coeff i)) ↔ r ∈ p.asIdeal.primeCompl
    rw [← IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p.asIdeal) p.asIdeal,
      ← hh, IsUnit.mul_iff]
    exact ⟨fun hz => ⟨hz, Units.isUnit _⟩, And.left⟩
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact (eqv i ((X.basicOpen_le _ hi).2)).mp hi
  · intro h
    exact ⟨f p, (eqv _ (L.mem_trivializingOpen _)).mpr h⟩

end NormalizedCoefficients

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem variable_overlap_unit_monomial (k : Type u) [Field k] (i : Option Bool)
    (u : (Localization.Away (MvPolynomial.X i : resolutionChart k))ˣ) :
    ∃ (c : k) (m n : ℕ), IsUnit c ∧
      ↑u * algebraMap (resolutionChart k) (Localization.Away (MvPolynomial.X i : resolutionChart k)) (MvPolynomial.X i) ^ n =
        algebraMap (resolutionChart k) (Localization.Away (MvPolynomial.X i : resolutionChart k)) (MvPolynomial.C c) * algebraMap (resolutionChart k) (Localization.Away (MvPolynomial.X i : resolutionChart k)) (MvPolynomial.X i) ^ m := by
  let s : resolutionChart k := MvPolynomial.X i
  let a : resolutionChart k →+* Localization.Away s := algebraMap _ _
  obtain ⟨⟨p, r⟩, hp⟩ := IsLocalization.surj (Submonoid.powers s) (u : Localization.Away s)
  obtain ⟨⟨q, r'⟩, hq⟩ := IsLocalization.surj (Submonoid.powers s)
    ((u⁻¹ : (Localization.Away s)ˣ) : Localization.Away s)
  obtain ⟨n, hn⟩ := r.property
  obtain ⟨n', hn'⟩ := r'.property
  change (u : Localization.Away s) * a r.val = a p at hp
  change ((u⁻¹ : (Localization.Away s)ˣ) : Localization.Away s) * a r'.val = a q at hq
  rw [← hn, map_pow] at hp
  rw [← hn', map_pow] at hq
  have hinj : Function.Injective a := IsLocalization.injective (Localization.Away s)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (MvPolynomial.X_ne_zero i))
  have hpq : p * q = s ^ (n + n') := by
    apply hinj
    rw [map_mul, ← hp, ← hq, map_pow, pow_add]
    calc
      _ = (↑u * ↑(u⁻¹) : Localization.Away s) * (a s ^ n * a s ^ n') := by ring
      _ = _ := by rw [Units.mul_inv, one_mul]
  obtain ⟨m, _, hm⟩ := (dvd_prime_pow (MvPolynomial.X_prime (R := k) (i := i))
    (n + n')).mp ⟨q, hpq.symm⟩
  obtain ⟨v, hv⟩ := hm.symm
  obtain ⟨c, hc, hc'⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp v.isUnit
  refine ⟨c, m, n, hc, ?_⟩
  change (u : Localization.Away s) * a s ^ n = a (MvPolynomial.C c) * a s ^ m
  rw [hp, ← hv, hc', map_mul, map_pow, mul_comm]



private theorem pivotToPuncture_resolution (k : Type u) [Field k] (t i j : Bool) :
    pivotToPuncture k t i j ≫ punctureToResolution k t = pivotToResolution k t i j := by
  let m := pullback.lift (pivotToResolution k t i j) (pivotToPuncture k t i j) (by
    rw [pivotToResolution_fac, pivotToPuncture_fac])
  have hm : m ≫ resolutionPunctureMap k t = pivotToPuncture k t i j := pullback.lift_snd _ _ _
  letI := resolutionPunctureMap_isIso k t
  rw [punctureToResolution, ← hm, Category.assoc, IsIso.hom_inv_id_assoc]
  exact pullback.lift_fst _ _ _

private abbrev totalChart (k : Type u) [Field k] (t i : Bool) :
    Spec (CommRingCat.of (resolutionChart k)) ⟶ counterexampleSpace k :=
  (resolutionCover k).f i ≫ (counterexampleCover k).f t

set_option maxHeartbeats 1000000 in
private theorem pivotToResolution_cross (k : Type u) [Field k] (i j : Bool) :
    pivotToResolution k false i j ≫ (counterexampleCover k).f false =
      pivotToResolution k true j i ≫ (counterexampleCover k).f true := by
  have h : pivotToPuncture k false i j = pivotToPuncture k true j i := by
    apply (cancel_mono (puncturedCone k).ι).mp
    exact (pivotToPuncture_fac k false i j).trans (pivotToPuncture_fac k true j i).symm
  rw [← pivotToPuncture_resolution, ← pivotToPuncture_resolution,
    Category.assoc, Category.assoc, h]
  exact congrArg (pivotToPuncture k true j i ≫ ·)
    (pushout.condition (f := punctureToResolution k false) (g := punctureToResolution k true))

private theorem pivotInverse_left (k : Type u) [Field k] (t i j : Bool) :
    (pivotInverse k t i j).comp (pivotForward k t i j) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (orientedEntry k t i j))
  ext x
  change pivotInverse k t i j (pivotForward k t i j (algebraMap _ _ x)) = algebraMap _ _ x
  rw [pivotForward_apply]
  exact (IsLocalization.Away.lift_eq _ _ _).trans
    (DFunLike.congr_fun (pivotInverseBase_comp k t i j) x)

set_option maxHeartbeats 1000000 in
private theorem pivotToResolution_spec (k : Type u) [Field k] (t i j : Bool) :
    pivotToResolution k t i j ≫ (counterexampleCover k).f t =
      Spec.map (CommRingCat.ofHom (pivotInverseBase k t i j)) ≫ totalChart k t i := by
  apply (cancel_epi (pivotSpecIso k t i j).hom).mp
  rw [pivotToResolution, ← Category.assoc (pivotSpecIso k t i j).hom, Iso.hom_inv_id_assoc,
    Category.assoc, ← Category.assoc (pivotSpecIso k t i j).hom]
  have hh : (pivotSpecIso k t i j).hom ≫
      Spec.map (CommRingCat.ofHom (pivotInverseBase k t i j)) = chartPivotLoc k t i j := by
    change Spec.map (CommRingCat.ofHom (pivotForward k t i j)) ≫
      Spec.map (CommRingCat.ofHom (pivotInverseBase k t i j)) = _
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    change pivotForward k t i j (pivotInverseBase k t i j r) = algebraMap _ _ r
    rw [← IsLocalization.Away.lift_eq (S := chartPivot k t i j)
      _ (pivotInverseBase_unit k t i j)]
    obtain ⟨z, hz⟩ := (pivotForward_bijective k t i j).2 (algebraMap _ _ r)
    rw [← hz]
    exact congrArg (pivotForward k t i j) (DFunLike.congr_fun (pivotInverse_left k t i j) z)
  rw [hh]

private theorem chart_var_pivot (k : Type u) [Field k] (t i j : Bool) :
    chartMap k t i (orientedEntry k t i j) = (MvPolynomial.X (some j) : resolutionChart k) := by
  rw [chartMap_orientedEntry, if_pos rfl, one_mul]

private theorem coneEntry_ne_zero (k : Type u) [Field k] (t i j : Bool) :
    orientedEntry k t i j ≠ 0 := by
  intro h
  have e := chart_var_pivot k t i j
  rw [h, map_zero] at e
  exact MvPolynomial.X_ne_zero _ e.symm

private theorem away_map_injective {R : Type u} [CommRing R] [IsDomain R] {a : R}
    (ha : a ≠ 0) : Function.Injective (algebraMap R (Localization.Away a)) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors ha)

private theorem chartMap_injective (k : Type u) [Field k] (t i : Bool) :
    Function.Injective (chartMap k t i) := by
  intro a b hab
  apply away_map_injective (coneEntry_ne_zero k t i false)
  exact (DFunLike.congr_fun (pivotInverseBase_comp k t i false) a).symm.trans
    ((congrArg (pivotInverseBase k t i false) hab).trans
      (DFunLike.congr_fun (pivotInverseBase_comp k t i false) b))

private theorem pivotInverseBase_injective (k : Type u) [Field k] (t i j : Bool) :
    Function.Injective (pivotInverseBase k t i j) := by
  have h := pivotInverse_left k t i j
  have hi : Function.Injective (pivotInverse k t i j) := by
    intro a b hab
    obtain ⟨a, rfl⟩ := (pivotForward_bijective k t i j).2 a
    obtain ⟨b, rfl⟩ := (pivotForward_bijective k t i j).2 b
    exact congrArg (pivotForward k t i j) ((DFunLike.congr_fun h a).symm.trans
      (hab.trans (DFunLike.congr_fun h b)))
  intro a b hab
  apply away_map_injective (show chartMap k t i (orientedEntry k t i j) ≠ 0 by
    rw [chart_var_pivot]; exact MvPolynomial.X_ne_zero _)
  apply hi
  exact (IsLocalization.Away.lift_eq _ _ _).trans (hab.trans
    (IsLocalization.Away.lift_eq _ _ _).symm)

private abbrev chartField (k : Type u) [Field k] := FractionRing (resolutionChart k)

private abbrev coneInField (k : Type u) [Field k] : coneRing k →+* chartField k :=
  (algebraMap _ _).comp (chartMap k false false)

private theorem coneInField_injective (k : Type u) [Field k] :
    Function.Injective (coneInField k) :=
  (IsFractionRing.injective _ _).comp (chartMap_injective k false false)

private def conePivotInField (k : Type u) [Field k] (t i j : Bool) :
    conePivot k t i j →+* chartField k :=
  IsLocalization.Away.lift (orientedEntry k t i j) (g := coneInField k)
    (isUnit_iff_ne_zero.mpr (fun h => coneEntry_ne_zero k t i j
      (coneInField_injective k (h.trans (map_zero _).symm))))

private theorem conePivotInField_apply (k : Type u) [Field k] (t i j : Bool) (r : coneRing k) :
    conePivotInField k t i j (algebraMap _ _ r) = coneInField k r :=
  IsLocalization.Away.lift_eq _ _ _

private theorem chartField_hom_ext (k : Type u) [Field k] (t i : Bool)
    (g h : resolutionChart k →+* chartField k)
    (e : g.comp (chartMap k t i) = h.comp (chartMap k t i))
    (hn : g (MvPolynomial.X (some false)) ≠ 0) : g = h := by
  have ec (r : coneRing k) : g (chartMap k t i r) = h (chartMap k t i r) :=
    DFunLike.congr_fun e r
  have ev (j : Bool) : g (MvPolynomial.X (some j)) = h (MvPolynomial.X (some j)) := by
    simpa only [chart_var_pivot] using ec (orientedEntry k t i j)
  apply MvPolynomial.ringHom_ext
  · intro c
    simpa only [chartMap_constants] using ec (coneConstants k c)
  · rintro (_ | j)
    · have hne : i ≠ !i := by cases i <;> decide
      have he := ec (orientedEntry k t (!i) false)
      rw [chartMap_orientedEntry, if_neg hne, map_mul, map_mul, ← ev] at he
      exact mul_right_cancel₀ hn he
    · exact ev j

private def chartInField (k : Type u) [Field k] (t i : Bool) :
    resolutionChart k →+* chartField k :=
  (conePivotInField k t i false).comp (pivotInverseBase k t i false)

private theorem pivotInField_chartMap (k : Type u) [Field k] (t i j : Bool) :
    ((conePivotInField k t i j).comp (pivotInverseBase k t i j)).comp (chartMap k t i) =
      coneInField k := by
  rw [RingHom.comp_assoc, pivotInverseBase_comp]
  exact RingHom.ext (conePivotInField_apply k t i j)

private theorem chartInField_comp (k : Type u) [Field k] (t i : Bool) :
    (chartInField k t i).comp (chartMap k t i) = coneInField k :=
  pivotInField_chartMap k t i false

private theorem chartInField_pivot (k : Type u) [Field k] (t i j : Bool) :
    (conePivotInField k t i j).comp (pivotInverseBase k t i j) = chartInField k t i := by
  apply chartField_hom_ext k t i
  · rw [pivotInField_chartMap, chartInField_comp]
  · rw [← chart_var_pivot k t i false]
    change (((conePivotInField k t i j).comp (pivotInverseBase k t i j)).comp
      (chartMap k t i)) _ ≠ 0
    rw [pivotInField_chartMap]
    exact fun h => coneEntry_ne_zero k t i false
      (coneInField_injective k (h.trans (map_zero _).symm))

section CommonField

variable {R S K : Type u} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Field K]

private def fieldLift (g : R →+* K) (hg : Function.Injective g) : FractionRing R →+* K :=
  IsFractionRing.lift hg

private abbrev fieldFrame (g : R →+* K) (hg : Function.Injective g) (b : FracUnit R) : Kˣ :=
  Units.map (fieldLift g hg).toMonoidHom b

private theorem fieldLift_apply (g : R →+* K) (hg : Function.Injective g) (r : R) :
    fieldLift g hg (algebraMap R (FractionRing R) r) = g r :=
  IsFractionRing.lift_algebraMap _ _

private theorem fieldFrame_comp (a : R →+* S) (ha : Function.Injective a)
    (g : S →+* K) (hg : Function.Injective g) (b : FracUnit R) :
    fieldFrame g hg (Units.map (mapFraction a ha).toMonoidHom b) =
      fieldFrame (g.comp a) (hg.comp ha) b := by
  have e : (fieldLift g hg).comp (mapFraction a ha) = fieldLift (g.comp a) (hg.comp ha) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors R)
    ext r
    change fieldLift g hg (mapFraction a ha (algebraMap R (FractionRing R) r)) =
      fieldLift (g.comp a) (hg.comp ha) (algebraMap R (FractionRing R) r)
    rw [mapFraction_apply, fieldLift_apply, fieldLift_apply, RingHom.comp_apply]
  exact Units.ext (DFunLike.congr_fun e b.val)

private theorem fieldFrame_congr (g h : R →+* K) (e : g = h)
    (hg : Function.Injective g) (hh : Function.Injective h) (b : FracUnit R) :
    fieldFrame g hg b = fieldFrame h hh b := by subst h; rfl

private theorem compare_frames {X : Scheme.{u}} (L : LineBundle X)
    (f f' : Spec (CommRingCat.of R) ⟶ X) (a a' : R →+* S)
    (ha : Function.Injective a) (ha' : Function.Injective a')
    (e : Spec.map (CommRingCat.ofHom a) ≫ f = Spec.map (CommRingCat.ofHom a') ≫ f')
    (b b' : FracUnit R) (hb : IsAffineFrame L f b) (hb' : IsAffineFrame L f' b') :
    ∃ v : Sˣ, Units.map (algebraMap S (FractionRing S)).toMonoidHom v =
      Units.map (mapFraction a ha).toMonoidHom b / Units.map (mapFraction a' ha').toMonoidHom b' :=
  affine_frame_ratio L _ _ _ (localized_frame L a ha f b hb)
    (e.symm ▸ localized_frame L a' ha' f' b' hb')

private theorem compare_frames_in_field {a a' : R →+* S}
    (ha : Function.Injective a) (ha' : Function.Injective a')
    (b b' : FracUnit R) (v : Sˣ)
    (hv : Units.map (algebraMap S (FractionRing S)).toMonoidHom v =
      Units.map (mapFraction a ha).toMonoidHom b / Units.map (mapFraction a' ha').toMonoidHom b')
    (g : S →+* K) (hg : Function.Injective g) :
    fieldFrame (g.comp a) (hg.comp ha) b / fieldFrame (g.comp a') (hg.comp ha') b' =
      Units.map g.toMonoidHom v := by
  have h := congrArg (fieldFrame g hg) hv
  change _ = Units.map (fieldLift g hg).toMonoidHom (_ / _) at h
  rw [map_div] at h
  change _ = fieldFrame g hg (Units.map (mapFraction a ha).toMonoidHom b) /
    fieldFrame g hg (Units.map (mapFraction a' ha').toMonoidHom b') at h
  rw [fieldFrame_comp, fieldFrame_comp] at h
  exact h.symm.trans (Units.ext (fieldLift_apply _ _ _))

private theorem awayLift_injective {a : R} (g : R →+* K) (hg : Function.Injective g)
    (h : IsUnit (g a)) :
    Function.Injective (IsLocalization.Away.lift (S := Localization.Away a) a h) := by
  apply (IsLocalization.lift_injective_iff _).2
  intro x y
  have ha : a ≠ 0 := by
    intro e
    rw [e, map_zero] at h
    exact h.ne_zero rfl
  exact ⟨fun e => congrArg g (away_map_injective ha e), fun e => congrArg _ (hg e)⟩

end CommonField

private instance conePivot_domain (k : Type u) [Field k] (t i j : Bool) :
    IsDomain (conePivot k t i j) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers (orientedEntry k t i j))
    _ (powers_le_nonZeroDivisors_of_noZeroDivisors (coneEntry_ne_zero k t i j))

private instance overlapRing_domain (k : Type u) [Field k] : IsDomain (overlapRing k) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors
    (M := Submonoid.powers (chartSlope k)) _
    (powers_le_nonZeroDivisors_of_noZeroDivisors (MvPolynomial.X_ne_zero _))

private theorem conePivotInField_injective (k : Type u) [Field k] (t i j : Bool) :
    Function.Injective (conePivotInField k t i j) :=
  awayLift_injective _ (coneInField_injective k) _

private theorem chartInField_injective (k : Type u) [Field k] (t i : Bool) :
    Function.Injective (chartInField k t i) :=
  (conePivotInField_injective k t i false).comp (pivotInverseBase_injective k t i false)

private abbrev totalFrame (k : Type u) [Field k] (t i : Bool)
    (b : FracUnit (resolutionChart k)) : (chartField k)ˣ :=
  fieldFrame (chartInField k t i) (chartInField_injective k t i) b

private theorem slopeIncl_injective (k : Type u) [Field k] :
    Function.Injective (overlapIncl k) :=
  away_map_injective (MvPolynomial.X_ne_zero _)

private theorem slopeSwap_injective (k : Type u) [Field k] :
    Function.Injective (overlapSwapChart k) := by
  have e : overlapSwapChart k = (overlapSwap k).comp (overlapIncl k) :=
    (IsLocalization.Away.lift_comp _ _).symm
  rw [e]
  exact (overlapEquiv k).injective.comp (slopeIncl_injective k)

private def overlapInField (k : Type u) [Field k] (t : Bool) :
    overlapRing k →+* chartField k :=
  IsLocalization.Away.lift (chartSlope k) (g := chartInField k t false)
    (isUnit_iff_ne_zero.mpr (fun h => MvPolynomial.X_ne_zero _
      (chartInField_injective k t false (h.trans (map_zero _).symm))))

private theorem overlapInField_injective (k : Type u) [Field k] (t : Bool) :
    Function.Injective (overlapInField k t) :=
  awayLift_injective _ (chartInField_injective k t false) _

private theorem overlapInField_left (k : Type u) [Field k] (t : Bool) :
    (overlapInField k t).comp (overlapIncl k) = chartInField k t false :=
  IsLocalization.Away.lift_comp _ _

private theorem overlapInField_right (k : Type u) [Field k] (t : Bool) :
    (overlapInField k t).comp (overlapSwapChart k) = chartInField k t true := by
  apply chartField_hom_ext k t true
  · rw [RingHom.comp_assoc, ← overlap_chartMap, ← RingHom.comp_assoc,
      overlapInField_left, chartInField_comp, chartInField_comp]
  · exact fun h => MvPolynomial.X_ne_zero _ (((overlapInField_injective k t).comp
      (slopeSwap_injective k)) (h.trans (map_zero _).symm))

private theorem totalChart_slope_overlap (k : Type u) [Field k] (t : Bool) :
    Spec.map (CommRingCat.ofHom (overlapIncl k)) ≫ totalChart k t false =
      Spec.map (CommRingCat.ofHom (overlapSwapChart k)) ≫ totalChart k t true := by
  have e : Spec.map (CommRingCat.ofHom (overlapSwapChart k)) = chartInr k := by
    change _ = Spec.map (CommRingCat.ofHom (overlapSwap k)) ≫
      Spec.map (CommRingCat.ofHom (overlapIncl k))
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext
      (IsLocalization.Away.lift_comp (chartSlope k) (overlapSwapChart_unit k)).symm
  rw [e, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ (counterexampleCover k).f t) (resolutionOverlap_comm k false true)

private theorem totalChart_pivot_overlap (k : Type u) [Field k] (i j : Bool) :
    Spec.map (CommRingCat.ofHom (pivotInverseBase k false i j)) ≫ totalChart k false i =
      Spec.map (CommRingCat.ofHom (pivotInverseBase k true j i)) ≫ totalChart k true j := by
  rw [← pivotToResolution_spec, ← pivotToResolution_spec]
  exact pivotToResolution_cross k i j

private theorem slope_frame (k : Type u) [Field k] (L : LineBundle (counterexampleSpace k))
    (t : Bool) (b b' : FracUnit (resolutionChart k))
    (hb : IsAffineFrame L (totalChart k t false) b)
    (hb' : IsAffineFrame L (totalChart k t true) b') :
    ∃ v : (overlapRing k)ˣ,
      Units.map (algebraMap (overlapRing k) (FractionRing (overlapRing k))).toMonoidHom v =
        Units.map (mapFraction (overlapIncl k) (slopeIncl_injective k)).toMonoidHom b /
        Units.map (mapFraction (overlapSwapChart k) (slopeSwap_injective k)).toMonoidHom b' ∧
      totalFrame k t false b / totalFrame k t true b' =
        Units.map (overlapInField k t).toMonoidHom v := by
  obtain ⟨v, hv⟩ := compare_frames L _ _ _ _ (slopeIncl_injective k) (slopeSwap_injective k)
    (totalChart_slope_overlap k t) b b' hb hb'
  refine ⟨v, hv, ?_⟩
  have h := compare_frames_in_field (slopeIncl_injective k) (slopeSwap_injective k)
    b b' v hv (overlapInField k t) (overlapInField_injective k t)
  rw [fieldFrame_congr _ _ (overlapInField_left k t) _ (chartInField_injective k t false) b,
    fieldFrame_congr _ _ (overlapInField_right k t) _ (chartInField_injective k t true) b'] at h
  exact h

private theorem pivot_frame (k : Type u) [Field k] (L : LineBundle (counterexampleSpace k))
    (i j : Bool) (b b' : FracUnit (resolutionChart k))
    (hb : IsAffineFrame L (totalChart k false i) b)
    (hb' : IsAffineFrame L (totalChart k true j) b') :
    ∃ v : (conePivot k false i j)ˣ,
      totalFrame k false i b / totalFrame k true j b' =
        Units.map (conePivotInField k false i j).toMonoidHom v := by
  obtain ⟨v, hv⟩ := compare_frames L _ _ _ _ (pivotInverseBase_injective k false i j)
    (pivotInverseBase_injective k true j i) (totalChart_pivot_overlap k i j) b b' hb hb'
  refine ⟨v, ?_⟩
  have h := compare_frames_in_field (pivotInverseBase_injective k false i j)
    (pivotInverseBase_injective k true j i) b b' v hv (conePivotInField k false i j)
    (conePivotInField_injective k false i j)
  have e : conePivotInField k false i j = conePivotInField k true j i := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (orientedEntry k false i j))
    apply RingHom.ext
    intro r
    exact (conePivotInField_apply k false i j r).trans (conePivotInField_apply k true j i r).symm
  have ef : (conePivotInField k false i j).comp (pivotInverseBase k true j i) =
      chartInField k true j := (congrArg (·.comp (pivotInverseBase k true j i)) e).trans
        (chartInField_pivot k true j i)
  rw [fieldFrame_congr _ _ (chartInField_pivot k false i j) _
      (chartInField_injective k false i) b,
    fieldFrame_congr _ _ ef _
      (chartInField_injective k true j) b'] at h
  exact h


private theorem pivot_unit_monomial (k : Type u) [Field k] (i j : Bool)
    (v : (conePivot k false i j)ˣ) :
    ∃ (c : k) (m n : ℕ), IsUnit c ∧
      ↑v * algebraMap (coneRing k) (conePivot k false i j) (coneEntry k i j) ^ n =
        algebraMap (coneRing k) (conePivot k false i j) (coneConstants k c) *
          algebraMap (coneRing k) (conePivot k false i j) (coneEntry k i j) ^ m := by
  let F := pivotForward k false i j
  let s := chartMap k false i (orientedEntry k false i j)
  have e : s = MvPolynomial.X (some j) := chart_var_pivot k false i j
  have H (s : resolutionChart k) (h : s = MvPolynomial.X (some j))
      (u : (Localization.Away s)ˣ) :
      ∃ (c : k) (m n : ℕ), IsUnit c ∧
        ↑u * algebraMap (resolutionChart k) (Localization.Away s) s ^ n =
          algebraMap (resolutionChart k) (Localization.Away s) (MvPolynomial.C c) *
            algebraMap (resolutionChart k) (Localization.Away s) s ^ m := by
    subst s
    exact variable_overlap_unit_monomial k (some j) u
  obtain ⟨c, m, n, hc, h⟩ := H s e (Units.map F.toMonoidHom v)
  refine ⟨c, m, n, hc, (pivotForward_bijective k false i j).1 ?_⟩
  change F _ = F _
  simp only [F, map_mul, map_pow, pivotForward_apply, chartMap_constants]
  exact h

open UniqueFactorizationMonoid

local instance chartNormalization (k : Type u) [Field k] :
    NormalizationMonoid (resolutionChart k) :=
  (UniqueFactorizationMonoid.strongNormalizationMonoid (α := resolutionChart k)).toNormalizationMonoid

private abbrev chartOrder (k : Type u) [Field k] (a : Option Bool) (z : (chartField k)ˣ) : ℤ :=
  factorOrder (normalize (MvPolynomial.X a : resolutionChart k)) z

private theorem chartOrder_C (k : Type u) [Field k] (a : Option Bool) (c : k) (hc : IsUnit c) :
    chartOrder k a (fractionUnit (MvPolynomial.C c) (by simpa using hc.ne_zero)) = 0 := by
  rw [chartOrder, factorOrder_apply, normalizedFactors_of_isUnit (hc.map MvPolynomial.C)]
  rfl

private theorem normalized_variables_eq (k : Type u) [Field k] (a b : Option Bool) :
    normalize (MvPolynomial.X a : resolutionChart k) = normalize (MvPolynomial.X b) ↔ a = b := by
  constructor
  · intro h
    by_contra hab
    have hd : (MvPolynomial.X a : resolutionChart k) ∣ MvPolynomial.X b :=
      (normalize_eq_normalize_iff_associated.mp h).dvd
    obtain ⟨z, hz⟩ := hd
    let f : resolutionChart k →+* resolutionChart k :=
      MvPolynomial.eval₂Hom MvPolynomial.C (fun j => if j = a then 0 else MvPolynomial.X j)
    have he := congrArg f hz
    simp only [map_mul, f, MvPolynomial.eval₂Hom_X', if_pos rfl,
      if_neg (Ne.symm hab), zero_mul] at he
    exact MvPolynomial.X_ne_zero b he
  · rintro rfl
    rfl

private theorem chartOrder_X (k : Type u) [Field k] (a b : Option Bool) :
    chartOrder k a (fractionUnit (MvPolynomial.X b) (MvPolynomial.X_ne_zero b)) =
      if a = b then 1 else 0 := by
  classical
  rw [chartOrder, factorOrder_apply,
    normalizedFactors_irreducible (MvPolynomial.X_prime (R := k) (i := b)).irreducible]
  simp [Multiset.count_singleton, normalized_variables_eq]

private theorem factorOrder_pow_nat (R : Type u) [CommRing R] [IsDomain R]
    [NormalizationMonoid R] [UniqueFactorizationMonoid R]
    (p : R) (v : FracUnit R) (n : ℕ) :
    factorOrder p (v ^ n) = (n : ℤ) * factorOrder p v := by
  simpa using factorOrder_zpow p v (n : ℤ)

private theorem chartOrder_monomial (k : Type u) [Field k]
    (a : Option Bool) (v b : (chartField k)ˣ) (c : k) (hc : IsUnit c) (m n : ℕ)
    (h : (v : chartField k) * (b : chartField k) ^ n =
      algebraMap (resolutionChart k) (chartField k) (MvPolynomial.C c) * (b : chartField k) ^ m) :
    chartOrder k a v = ((m : ℤ) - n) * chartOrder k a b := by
  let q : (chartField k)ˣ := fractionUnit (MvPolynomial.C c) (by simpa using hc.ne_zero)
  have e : v * b ^ n = q * b ^ m := Units.ext h
  have he := congrArg (chartOrder k a) e
  simp only [chartOrder, factorOrder_mul, factorOrder_pow_nat] at he
  have hq : chartOrder k a q = 0 := chartOrder_C k a c hc
  change chartOrder k a v + (n : ℤ) * chartOrder k a b =
    chartOrder k a q + (m : ℤ) * chartOrder k a b at he
  rw [hq, zero_add] at he
  rw [sub_mul]
  omega

private def coneEntryUnit (k : Type u) [Field k] (i j : Bool) : (chartField k)ˣ :=
  Units.mk0 (coneInField k (coneEntry k i j)) (fun h => coneEntry_ne_zero k false i j
    (coneInField_injective k (h.trans (map_zero _).symm)))

private theorem chartOrder_entry (k : Type u) [Field k] (a : Option Bool) (i j : Bool) :
    chartOrder k a (coneEntryUnit k i j) =
      (if i = true ∧ a = none then 1 else 0) + (if a = some j then 1 else 0) := by
  cases i
  · have h : coneEntryUnit k false j =
        fractionUnit (MvPolynomial.X (some j)) (MvPolynomial.X_ne_zero _) := by
      apply Units.ext
      change algebraMap (resolutionChart k) (chartField k) (chartMap k false false
        (orientedEntry k false false j)) = _
      rw [chart_var_pivot k false false j]
      rfl
    rw [h, chartOrder_X]
    simp
  · have h : coneEntryUnit k true j =
        fractionUnit (MvPolynomial.X none) (MvPolynomial.X_ne_zero _) *
        fractionUnit (MvPolynomial.X (some j)) (MvPolynomial.X_ne_zero _) := by
      apply Units.ext
      change algebraMap (resolutionChart k) (chartField k) (chartMap k false false
        (coneEntry k true j)) = _
      have he : chartMap k false false (coneEntry k true j) =
          chartSlope k * MvPolynomial.X (some j) := by
        change chartMap k false false (orientedEntry k false true j) = _
        rw [chartMap_orientedEntry, if_neg Bool.false_ne_true]
      rw [he, map_mul]
      rfl
    rw [h, chartOrder, factorOrder_mul]
    change chartOrder k a _ + chartOrder k a _ = _
    rw [chartOrder_X, chartOrder_X]
    simp

private def slopeFieldUnit (k : Type u) [Field k] (t : Bool) : (chartField k)ˣ :=
  Units.mk0 (chartInField k t false (chartSlope k)) (fun h => MvPolynomial.X_ne_zero _
    (chartInField_injective k t false (h.trans (map_zero _).symm)))

private theorem chartOrder_slope (k : Type u) [Field k] (a : Option Bool) (t : Bool) :
    chartOrder k a (slopeFieldUnit k t) =
      if t then (if a = some true then 1 else 0) - (if a = some false then 1 else 0)
      else if a = none then 1 else 0 := by
  let g := chartInField k t false
  have hh (i j : Bool) : g (chartMap k t false (orientedEntry k t i j)) =
      coneInField k (orientedEntry k t i j) := DFunLike.congr_fun (chartInField_comp k t false) _
  have h0 := hh false false
  have h1 := hh true false
  rw [chart_var_pivot] at h0
  rw [chartMap_orientedEntry, if_neg Bool.false_ne_true, map_mul, h0] at h1
  have h : slopeFieldUnit k t =
      (if t then coneEntryUnit k false true else coneEntryUnit k true false) /
        coneEntryUnit k false false := by
    apply Units.ext
    rw [Units.val_div_eq_div_val, eq_div_iff (coneEntryUnit k false false).ne_zero]
    cases t
    · exact h1
    · exact h1
  rw [h, chartOrder, factorOrder_quotient]
  change chartOrder k a _ - chartOrder k a _ = _
  cases t <;> simp only [Bool.false_eq_true, Bool.true_eq, if_true, if_false, chartOrder_entry,
    false_and, true_and, zero_add, add_sub_cancel_right]

private theorem pivot_frame_orders (k : Type u) [Field k] (L : LineBundle (counterexampleSpace k))
    (i j : Bool) (b b' : FracUnit (resolutionChart k))
    (hb : IsAffineFrame L (totalChart k false i) b)
    (hb' : IsAffineFrame L (totalChart k true j) b') :
    ∃ d : ℤ, ∀ a : Option Bool,
      chartOrder k a (totalFrame k false i b / totalFrame k true j b') =
        d * chartOrder k a (coneEntryUnit k i j) := by
  obtain ⟨v, hv⟩ := pivot_frame k L i j b b' hb hb'
  obtain ⟨c, m, n, hc, h⟩ := pivot_unit_monomial k i j v
  refine ⟨(m : ℤ) - n, fun a => chartOrder_monomial k a _ _ c hc m n ?_⟩
  rw [hv]
  have he := congrArg (conePivotInField k false i j) h
  simp only [map_mul, map_pow, conePivotInField_apply] at he
  have hec : coneInField k (coneConstants k c) =
      algebraMap (resolutionChart k) (chartField k) (MvPolynomial.C c) :=
    congrArg (algebraMap (resolutionChart k) (chartField k)) (chartMap_constants k false false c)
  rw [hec] at he
  exact he

private theorem slope_frame_order (k : Type u) [Field k] (t : Bool) (v : (overlapRing k)ˣ)
    (c : k) (m n : ℕ) (hc : IsUnit c)
    (h : ↑v * overlapIncl k (chartSlope k) ^ n =
      overlapIncl k (MvPolynomial.C c) * overlapIncl k (chartSlope k) ^ m)
    (a : Option Bool) :
    chartOrder k a (Units.map (overlapInField k t).toMonoidHom v) =
      ((m : ℤ) - n) * chartOrder k a (slopeFieldUnit k t) := by
  apply chartOrder_monomial k a _ _ c hc m n
  have he := congrArg (overlapInField k t) h
  have hx (r : resolutionChart k) : overlapInField k t (overlapIncl k r) =
      chartInField k t false r := DFunLike.congr_fun (overlapInField_left k t) r
  have hC : chartInField k t false (MvPolynomial.C c) =
      algebraMap (resolutionChart k) (chartField k) (MvPolynomial.C c) := by
    have h' := DFunLike.congr_fun (chartInField_comp k t false) (coneConstants k c)
    simpa only [RingHom.comp_apply, chartMap_constants] using h'
  change overlapInField k t (v : overlapRing k) * chartInField k t false (chartSlope k) ^ n =
    algebraMap (resolutionChart k) (chartField k) (MvPolynomial.C c) *
      chartInField k t false (chartSlope k) ^ m
  simpa only [map_mul, map_pow, hx, hC] using he

private theorem opposite_slope_orders (k : Type u) [Field k] (L : LineBundle (counterexampleSpace k))
    (b : Bool → Bool → FracUnit (resolutionChart k))
    (hb : ∀ t i, IsAffineFrame L (totalChart k t i) (b t i))
    (v : Bool → (overlapRing k)ˣ) (c : Bool → k) (m n : Bool → ℕ)
    (hc : ∀ t, IsUnit (c t))
    (hv : ∀ t, totalFrame k t false (b t false) / totalFrame k t true (b t true) =
      Units.map (overlapInField k t).toMonoidHom (v t))
    (hm : ∀ t, ↑(v t) * overlapIncl k (chartSlope k) ^ n t =
      overlapIncl k (MvPolynomial.C (c t)) * overlapIncl k (chartSlope k) ^ m t) :
    ((m false : ℤ) - n false) + ((m true : ℤ) - n true) = 0 := by
  obtain ⟨p, hp⟩ := pivot_frame_orders k L false false _ _ (hb false false) (hb true false)
  obtain ⟨q, hq⟩ := pivot_frame_orders k L true false _ _ (hb false true) (hb true false)
  obtain ⟨r, hr⟩ := pivot_frame_orders k L false true _ _ (hb false false) (hb true true)
  let F (t i : Bool) := totalFrame k t i (b t i)
  have hs (t : Bool) (a : Option Bool) :
      chartOrder k a (F t false / F t true) =
        ((m t : ℤ) - n t) * chartOrder k a (slopeFieldUnit k t) := by
    change chartOrder k a (totalFrame k t false (b t false) / totalFrame k t true (b t true)) = _
    rw [hv]
    exact slope_frame_order k t _ _ _ _ (hc t) (hm t) a
  have e1 (a : Option Bool) : chartOrder k a (F false false / F false true) +
      chartOrder k a (F false true / F true false) = chartOrder k a (F false false / F true false) := by
    simp only [chartOrder, factorOrder_quotient]
    omega
  have e2 (a : Option Bool) : chartOrder k a (F false false / F true false) +
      chartOrder k a (F true false / F true true) = chartOrder k a (F false false / F true true) := by
    simp only [chartOrder, factorOrder_quotient]
    omega
  change ∀ a, chartOrder k a (F false false / F true false) = _ at hp
  change ∀ a, chartOrder k a (F false true / F true false) = _ at hq
  change ∀ a, chartOrder k a (F false false / F true true) = _ at hr
  have eS := e1 none
  have eX := e1 (some false)
  have eY := e2 (some false)
  rw [hs, hq, hp] at eS eX
  rw [hp, hs, hr] at eY
  simp [chartOrder_entry, chartOrder_slope] at eS eX eY
  omega

private theorem normalizedCoefficient_map {R S : Type u} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] {X : Scheme.{u}} {L : LineBundle X} {W : X.Opens} {n : ℕ}
    (s : PowerSection L W n) (f : Spec (CommRingCat.of R) ⟶ X)
    (hf : ⊤ ≤ f ⁻¹ᵁ W) (b : FracUnit R)
    (a : R →+* S) (ha : Function.Injective a)
    (hf' : ⊤ ≤ (Spec.map (CommRingCat.ofHom a) ≫ f) ⁻¹ᵁ W) :
    mapFraction a ha (normalizedCoefficient s f hf b) =
      normalizedCoefficient s (Spec.map (CommRingCat.ofHom a) ≫ f) hf'
        (Units.map (mapFraction a ha).toMonoidHom b) := by
  let f' := Spec.map (CommRingCat.ofHom a) ≫ f
  let φ := mapFraction a ha
  let i := f (⊥ : PrimeSpectrum R)
  have hi : f' (⊥ : PrimeSpectrum S) ∈ L.trivializingOpen i :=
    (congrArg f (specMap_genericPoint a ha)).symm ▸ L.mem_trivializingOpen i
  rw [show normalizedCoefficient s f' hf' (Units.map φ.toMonoidHom b) =
      normalizedCoefficientAt s f' hf' (Units.map φ.toMonoidHom b) i hi from
    normalizedCoefficientAt_eq s f' hf' _ _ i _ hi]
  let g := genericToSpec R ≫ f
  let g' := genericToSpec S ≫ f'
  let U := W ⊓ L.trivializingOpen i
  let hg : ⊤ ≤ g ⁻¹ᵁ U := range_inf g (fun _ _ => hf trivial)
    (generic_eval_mem f _ (L.mem_trivializingOpen i))
  let hg' : ⊤ ≤ g' ⁻¹ᵁ U := range_inf g' (fun _ _ => hf' trivial)
    (generic_eval_mem f' _ hi)
  have e : Spec.map (CommRingCat.ofHom φ) ≫ g = g' := by
    dsimp only [φ, g, g', f']
    rw [← Category.assoc, mapFraction_generic, Category.assoc]
  let h := e.symm ▸ hg'
  have he : φ (evalSpec g hg (s.coeff i)) = evalSpec g' hg' (s.coeff i) :=
    (evalSpec_comp g φ hg h _).symm.trans (evalSpec_congr e U h hg' _)
  have hu : Units.map φ.toMonoidHom ((b / genericFrameValue L f i (L.mem_trivializingOpen i)) ^ n) =
      (Units.map φ.toMonoidHom b / genericFrameValue L f' i hi) ^ n := by
    rw [map_pow, map_div, genericFrameValue_map L a]
  unfold normalizedCoefficient normalizedCoefficientAt
  rw [map_mul, he]
  exact congrArg (fun v : FracUnit S => evalSpec g' hg' (s.coeff i) * v.val) hu

private theorem normalizedCoefficient_scale {R : Type u} [CommRing R] [IsDomain R]
    {X : Scheme.{u}} {L : LineBundle X} {W : X.Opens} {n : ℕ}
    (s : PowerSection L W n) (f : Spec (CommRingCat.of R) ⟶ X)
    (hf : ⊤ ≤ f ⁻¹ᵁ W) (b c v : FracUnit R) (h : b / c = v) :
    normalizedCoefficient s f hf b = normalizedCoefficient s f hf c * (v : FractionRing R) ^ n := by
  have hbc : b = v * c := div_eq_iff_eq_mul.mp h
  unfold normalizedCoefficient normalizedCoefficientAt
  rw [hbc, mul_div_assoc, mul_pow]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val]
  ac_rfl


private theorem coefficient_overlap {k : Type u} [Field k]
    {L : LineBundle (counterexampleSpace k)} {W : (counterexampleSpace k).Opens} {n : ℕ}
    (s : PowerSection L W n) (t : Bool) (b : Bool → FracUnit (resolutionChart k))
    (hW : ∀ i, ⊤ ≤ (totalChart k t i) ⁻¹ᵁ W)
    (v : (overlapRing k)ˣ)
    (hv : Units.map (algebraMap (overlapRing k) (FractionRing (overlapRing k))).toMonoidHom v =
      Units.map (mapFraction (overlapIncl k) (slopeIncl_injective k)).toMonoidHom (b false) /
      Units.map (mapFraction (overlapSwapChart k) (slopeSwap_injective k)).toMonoidHom (b true))
    (r : Bool → resolutionChart k)
    (hr : ∀ i, algebraMap (resolutionChart k) (chartField k) (r i) =
      normalizedCoefficient s (totalChart k t i) (hW i) (b i)) :
    overlapIncl k (r false) = overlapSwapChart k (r true) * ↑v ^ n := by
  let f := Spec.map (CommRingCat.ofHom (overlapIncl k)) ≫ totalChart k t false
  let g := Spec.map (CommRingCat.ofHom (overlapSwapChart k)) ≫ totalChart k t true
  have e : f = g := totalChart_slope_overlap k t
  have hf : ⊤ ≤ f ⁻¹ᵁ W := fun _ _ => hW false trivial
  have hg : ⊤ ≤ g ⁻¹ᵁ W := fun _ _ => hW true trivial
  have h0 := normalizedCoefficient_map s _ (hW false) (b false) _ (slopeIncl_injective k) hf
  have h1 := normalizedCoefficient_map s _ (hW true) (b true) _ (slopeSwap_injective k) hg
  rw [← hr, mapFraction_apply] at h0 h1
  let B := Units.map (mapFraction (overlapIncl k) (slopeIncl_injective k)).toMonoidHom (b false)
  let C' := Units.map (mapFraction (overlapSwapChart k) (slopeSwap_injective k)).toMonoidHom (b true)
  have he (f g : Spec (CommRingCat.of (overlapRing k)) ⟶ counterexampleSpace k)
      (e : f = g) (hf : ⊤ ≤ f ⁻¹ᵁ W) (hg : ⊤ ≤ g ⁻¹ᵁ W) :
      normalizedCoefficient s f hf C' = normalizedCoefficient s g hg C' := by subst g; rfl
  have h := normalizedCoefficient_scale s f hf B C' _ hv.symm
  apply IsFractionRing.injective (overlapRing k) (FractionRing (overlapRing k))
  rw [map_mul, map_pow]
  exact h0.trans (h.trans (congrArg (· * _) ((he f g e hf hg).trans h1.symm)))

private abbrev chartToLaurent (k : Type u) [Field k] : resolutionChart k →+* LaurentPolynomial k :=
  Polynomial.toLaurent.comp (chartZeroSection k)

private def overlapToLaurent (k : Type u) [Field k] : overlapRing k →+* LaurentPolynomial k :=
  IsLocalization.Away.lift (chartSlope k) (g := chartToLaurent k)
    (by change IsUnit ((chartZeroSection k (chartSlope k)).toLaurent)
        rw [show chartZeroSection k (chartSlope k) = Polynomial.X by simp [chartZeroSection],
          Polynomial.toLaurent_X]
        exact isUnit_T 1)

private theorem overlapToLaurent_apply (k : Type u) [Field k] (r : resolutionChart k) :
    overlapToLaurent k (overlapIncl k r) = (chartZeroSection k r).toLaurent :=
  IsLocalization.Away.lift_eq _ _ _

private theorem overlapToLaurent_inv (k : Type u) [Field k] :
    overlapToLaurent k (inverseSlope k) = T (-1) := by
  have h := congrArg (overlapToLaurent k) (slope_mul_inverse k)
  rw [map_mul, map_one, overlapToLaurent_apply,
    show chartZeroSection k (chartSlope k) = Polynomial.X by simp [chartZeroSection],
    Polynomial.toLaurent_X] at h
  apply (IsUnit.mul_right_inj (isUnit_T (R := k) 1)).mp
  simpa only [← T_add, show (1 : ℤ) + -1 = 0 by omega, T_zero] using h

private theorem overlapToLaurent_swap (k : Type u) [Field k] (r : resolutionChart k) :
    overlapToLaurent k (overlapSwapChart k r) = invert (chartZeroSection k r).toLaurent := by
  suffices h : (overlapToLaurent k).comp (overlapSwapChart k) =
      invert.toRingEquiv.toRingHom.comp (chartToLaurent k) from DFunLike.congr_fun h r
  apply MvPolynomial.ringHom_ext
  · intro c
    change overlapToLaurent k (overlapSwapChart k (MvPolynomial.C c)) =
      invert (chartZeroSection k (MvPolynomial.C c)).toLaurent
    rw [overlapSwapChart, MvPolynomial.eval₂Hom_C]
    simp [overlapToLaurent_apply, chartZeroSection]
  · intro i
    change overlapToLaurent k (overlapSwapChart k (MvPolynomial.X i)) =
      invert (chartZeroSection k (MvPolynomial.X i)).toLaurent
    rw [overlapSwapChart, MvPolynomial.eval₂Hom_X']
    cases i with
    | none => simp [overlapToLaurent_inv, chartZeroSection, Polynomial.toLaurent_X]
    | some i => simp [map_mul, overlapToLaurent_apply, chartZeroSection]

private theorem overlapToLaurent_unit (k : Type u) [Field k] (v : (overlapRing k)ˣ)
    (c : k) (m n : ℕ) (h : ↑v * overlapIncl k (chartSlope k) ^ n =
      overlapIncl k (MvPolynomial.C c) * overlapIncl k (chartSlope k) ^ m) :
    overlapToLaurent k ↑v = C c * T ((m : ℤ) - n) := by
  have e := congrArg (overlapToLaurent k) h
  rw [map_mul, map_mul, map_pow, map_pow, overlapToLaurent_apply, overlapToLaurent_apply,
    show chartZeroSection k (chartSlope k) = Polynomial.X by simp [chartZeroSection],
    Polynomial.toLaurent_X, T_pow, T_pow, mul_one, mul_one] at e
  rw [show chartZeroSection k (MvPolynomial.C c) = Polynomial.C c by simp [chartZeroSection],
    Polynomial.toLaurent_C] at e
  apply (IsUnit.mul_left_inj (isUnit_T (R := k) (n : ℤ))).mp
  rw [mul_T_assoc, sub_add_cancel]
  exact e

private theorem laurent_monomial_pow {k : Type u} [Field k] (c : k) (d : ℤ) (n : ℕ) :
    (C c * T d : LaurentPolynomial k) ^ n = C (c ^ n) * T ((n : ℤ) * d) := by
  rw [mul_pow, map_pow, T_pow]

private theorem counterexample_vertex_fiber_iso_fst (k : Type u) [Field k] (t : Bool) :
    (counterexample_vertex_fiber_iso k t).hom ≫ (counterexampleMap k).fiberι (doubledVertex k t) =
      pullback.fst (resolutionMap k t) (vertexMap k) ≫ (counterexampleCover k).f t := by
  unfold counterexample_vertex_fiber_iso
  exact IsPullback.isoPullback_hom_fst _

private theorem totalChart_fiber_point (k : Type u) [Field k] (t i : Bool) (p : polyChart k) :
    (counterexampleMap k).fiberι (doubledVertex k t)
      ((counterexample_vertex_fiber_iso k t).hom (vertexFiberChart k t i p)) =
      totalChart k t i (chartZeroImmersion k p) := by
  have h : vertexFiberChart k t i ≫ (counterexample_vertex_fiber_iso k t).hom ≫
      (counterexampleMap k).fiberι (doubledVertex k t) =
        chartZeroImmersion k ≫ totalChart k t i := by
    rw [counterexample_vertex_fiber_iso_fst, ← Category.assoc, vertexFiberChart, pullback.lift_fst,
      Category.assoc]
  exact congrFun (congrArg (fun f : _ ⟶ _ => (f : _ → _)) h) p

set_option maxHeartbeats 1000000 in
private theorem vertex_nonvanishing_constant {k : Type u} [Field k]
    {L : LineBundle (counterexampleSpace k)} {W : (counterexampleSpace k).Opens} {n : ℕ}
    (s : PowerSection L W n) (t : Bool) (b : Bool → FracUnit (resolutionChart k))
    (hb : ∀ i, IsAffineFrame L (totalChart k t i) (b i))
    (hW : ∀ i, ⊤ ≤ (totalChart k t i) ⁻¹ᵁ W)
    (v : (overlapRing k)ˣ)
    (hv : Units.map (algebraMap (overlapRing k) (FractionRing (overlapRing k))).toMonoidHom v =
      Units.map (mapFraction (overlapIncl k) (slopeIncl_injective k)).toMonoidHom (b false) /
      Units.map (mapFraction (overlapSwapChart k) (slopeSwap_injective k)).toMonoidHom (b true))
    (c : k) (m l : ℕ) (hc : IsUnit c) (hle : m ≤ l)
    (hm : ↑v * overlapIncl k (chartSlope k) ^ l =
      overlapIncl k (MvPolynomial.C c) * overlapIncl k (chartSlope k) ^ m) :
    ∀ (z w : (counterexampleMap k).fiber (doubledVertex k t)),
      (counterexampleMap k).fiberι (doubledVertex k t) z ∈
        (⋃ i : counterexampleSpace k, ((counterexampleSpace k).basicOpen (s.coeff i) :
          Set (counterexampleSpace k))) →
      (counterexampleMap k).fiberι (doubledVertex k t) w ∈
        (⋃ i : counterexampleSpace k, ((counterexampleSpace k).basicOpen (s.coeff i) :
          Set (counterexampleSpace k))) := by
  choose r hr hs using fun i => normalizedCoefficient_regular s (totalChart k t i)
    (hW i) (b i) (hb i)
  let p (i : Bool) := chartZeroSection k (r i)
  let d : ℤ := (n : ℤ) * ((m : ℤ) - l)
  have hc' : IsUnit (c ^ n) := hc.pow _
  have hd : d ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) (by omega)
  have h := congrArg (overlapToLaurent k) (coefficient_overlap s t b hW v hv r hr)
  rw [map_mul, map_pow, overlapToLaurent_apply, overlapToLaurent_swap,
    overlapToLaurent_unit k v c m l hm, laurent_monomial_pow] at h
  change (p false).toLaurent = invert (p true).toLaurent * (C (c ^ n) * T d) at h
  obtain ⟨hp0, hp1⟩ := polynomial_transition_of_nonpositive _ _ _ hc'.ne_zero d hd h
  have hzero : p false = 0 ↔ p true = 0 := by
    constructor
    · intro h0
      have hu : IsUnit (C (c ^ n) * T d : LaurentPolynomial k) :=
        (hc'.map C).mul (isUnit_T d)
      have h1 : invert (p true).toLaurent = 0 := by
        apply (IsUnit.mul_left_inj hu).mp
        rw [zero_mul, ← h, h0, map_zero]
      apply Polynomial.toLaurent_injective
      apply (invert : LaurentPolynomial k ≃ₐ[k] LaurentPolynomial k).injective
      simpa only [map_zero] using h1
    · intro h1
      apply Polynomial.toLaurent_injective
      simp [h, h1]
  have hconst (i : Bool) : p i = Polynomial.C ((p i).coeff 0) := by
    cases i
    · exact hp0
    · exact hp1
  have hnonvanishing (z : (counterexampleMap k).fiber (doubledVertex k t)) :
      (counterexampleMap k).fiberι (doubledVertex k t) z ∈
          (⋃ i : counterexampleSpace k, ((counterexampleSpace k).basicOpen (s.coeff i) :
            Set (counterexampleSpace k))) ↔ p false ≠ 0 := by
    let e := counterexample_vertex_fiber_iso k t
    obtain ⟨i, x, hx⟩ := (vertexFiberCover k t).exists_eq (e.inv z)
    have hz : e.hom (vertexFiberChart k t i x) = z := by
      change vertexFiberChart k t i x = e.inv z at hx
      rw [hx]
      exact congrFun (congrArg (fun f : _ ⟶ _ => (f : _ → _)) e.inv_hom_id) z
    have hz' : (counterexampleMap k).fiberι (doubledVertex k t) z =
        totalChart k t i (chartZeroImmersion k x) :=
      (congrArg ((counterexampleMap k).fiberι (doubledVertex k t)) hz).symm.trans
        (totalChart_fiber_point k t i x)
    rw [hz', hs i (chartZeroImmersion k x)]
    let q : PrimeSpectrum (Polynomial k) := x
    change p i ∉ q.asIdeal ↔ p false ≠ 0
    have hn : p i ∉ q.asIdeal ↔ p i ≠ 0 := by
      rw [hconst i]
      by_cases h0 : (p i).coeff 0 = 0
      · simp [h0]
      · have hu := (isUnit_iff_ne_zero.mpr h0).map (Polynomial.C (R := k))
        exact ⟨fun _ => hu.ne_zero, fun _ hmem =>
          q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hu)⟩
    rw [hn]
    cases i
    · rfl
    · exact not_congr hzero.symm
  exact fun z w hz => (hnonvanishing w).mpr ((hnonvanishing z).mp hz)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem counterexample_not_relativelyAmple (k : Type u) [Field k]
    (L : LineBundle (counterexampleSpace k)) : ¬ RelativelyAmple (counterexampleMap k) L := by
  choose b hb using fun (t i : Bool) => affine_frame_exists L (totalChart k t i)
  choose v hv hF using fun t => slope_frame k L t (b t false) (b t true) (hb t false) (hb t true)
  choose c m l hc hm using fun t => overlap_unit_monomial k (v t)
  have h := opposite_slope_orders k L b hb v c m l hc hF hm
  have ht : ∃ t, m t ≤ l t := by
    by_cases hf : m false ≤ l false
    · exact ⟨false, hf⟩
    · exact ⟨true, by omega⟩
  obtain ⟨t, ht⟩ := ht
  let f := counterexampleMap k
  let j : cone k ⟶ doubledCone k := (constantDoubledCover k).f t
  let hj : IsOpenImmersion j := constantGluingCover_open (puncturedCone k).ι (puncturedCone k).ι t
  let V : (doubledCone k).Opens := @Scheme.Hom.opensRange (cone k) (doubledCone k) j hj
  have hV : IsAffineOpen V :=
    @isAffineOpen_opensRange (cone k) (doubledCone k) inferInstance j hj
  have hyV : doubledVertex k t ∈ V := ⟨coneVertex k, rfl⟩
  let z := (counterexample_vertex_fiber_iso k t).hom (vertexFiberChart k t false
    (⊥ : PrimeSpectrum (Polynomial k)))
  refine not_relativelyAmple_of_constant_nonvanishing f L (doubledVertex k t)
    (doubledVertex_closed k t) V hV hyV z (counterexample_vertex_fiber_not_affine k t) ?_
  intro n s hz w
  have hW (i : Bool) : ⊤ ≤ (totalChart k t i) ⁻¹ᵁ (f ⁻¹ᵁ V) := by
    intro x _
    change f (totalChart k t i x) ∈ Set.range j
    have hcomp : totalChart k t i ≫ f =
        (resolutionCover k).f i ≫ resolutionMap k t ≫ j := by
      rw [totalChart, Category.assoc, counterexampleCover_map]
    exact ⟨resolutionMap k t ((resolutionCover k).f i x),
      (congrFun (congrArg (fun a : _ ⟶ _ => (a : _ → _)) hcomp) x).symm⟩
  exact vertex_nonvanishing_constant s t (b t) (hb t) hW (v t) (hv t) (c t) (m t) (l t)
    (hc t) ht (hm t) z w hz

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327225.main) := by
  intro h
  let k := ULift ℚ
  letI : IrreducibleSpace (counterexampleSpace k) := counterexample_irreducible k
  letI : IrreducibleSpace (doubledCone k) := doubledCone_irreducible k
  letI : IsNoetherian (counterexampleSpace k) := counterexample_noetherian k
  letI : IsNoetherian (doubledCone k) := doubledCone_noetherian k
  letI : IsReduced (doubledCone k) := doubledCone_reduced k
  letI : IsProper (counterexampleMap k) := counterexample_proper k
  obtain ⟨_, L, hL⟩ := h (counterexampleSpace k) (doubledCone k)
    (doubledCone_unibranch k) (counterexampleMap k) (counterexample_fiber_properties k)
  exact counterexample_not_relativelyAmple k L hL
