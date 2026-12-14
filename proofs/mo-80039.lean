import OMAStatements.S_mo_80039

/-
Crux. For every {R : Type u} [CommRing R],
    {S D E k : Type u}
    [CommRing S] [Algebra R S] [CommRing D] [IsDomain D] [CommRing E] [IsDomain E]
    [CommRing k] [Nontrivial k]
    (f : S →+* D) (g : S →+* E) (p : D →+* k) (q : E →+* k)
    (hpq : ∀ s, p (f s) = q (g s)) (x y : R)
    (hx : f (algebraMap R S x) ≠ 0) (hy : g (algebraMap R S y) ≠ 0)
    (hg : g (algebraMap R S x) = 0) (hp : p (f (algebraMap R S x)) = 0)
    (C L : CochainComplex (ModuleCat.{u} R) ℤ)
    (c₀ : C.X 0 →ₗ[R] S) (c₁ : C.X (-1) →ₗ[R] S)
    (hd : ∀ t, c₀ (C.d (-1) 0 t) = (algebraMap R S x)^2 * c₁ t)
    (hz₂ : ∀ t : C.X (-2), c₁ (C.d (-2) (-1) t) = 0)
    (w : C.cycles 0) (hw : c₀ (C.iCycles 0 w) = 1)
    (hLx : ∀ t : L.X 0, x^2 • t = 0) (hLy : ∀ t : L.X 0, (x*y) • t = 0)
    [HasDerivedCategory (ModuleCat.{u} R)] :
    ¬ Nonempty (DerivedCategory.Q.obj C ≅ DerivedCategory.Q.obj L)
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite TopCat.Presheaf TopologicalSpace
open OMA.S_mo_80039
open scoped ZeroObject
universe u
noncomputable section
section


private lemma residue_zero {S D E k : Type u}
    [CommRing S] [CommRing D] [IsDomain D] [CommRing E] [IsDomain E] [CommRing k]
    (f : S →+* D) (g : S →+* E) (p : D →+* k) (q : E →+* k)
    (hpq : ∀ s, p (f s) = q (g s)) (x y v a b : S)
    (hx : f x ≠ 0) (hy : g y ≠ 0) (hg : g x = 0)
    (h₁ : x ^ 2 * a = x ^ 2 * v) (h₂ : y * a = x * b) :
    p (f v) = 0 := by
  have h₁' := congrArg f h₁
  simp only [map_mul, map_pow] at h₁'
  have h₂' := congrArg g h₂
  simp only [map_mul, hg, zero_mul] at h₂'
  have ha : f a = f v := mul_left_cancel₀ (pow_ne_zero 2 hx) h₁'
  have hb : g a = 0 := (mul_eq_zero.mp h₂').resolve_left hy
  rw [← ha]
  rw [hpq]
  exact show q (g a) = 0 by rw [hb, map_zero]

variable {R : Type u} [CommRing R]

private abbrev FreeOne (R : Type u) [CommRing R] := ModuleCat.of R R
private abbrev FreeTwo (R : Type u) [CommRing R] := ModuleCat.of R (R × R)

private def row (x y : R) : FreeTwo R ⟶ FreeOne R := ModuleCat.ofHom
  { toFun := fun z => x ^ 2 * z.1 + (x * y) * z.2
    map_add' := fun a b => by dsimp; ring
    map_smul' := fun r a => by dsimp; ring }

private def column (x y : R) : FreeOne R ⟶ FreeTwo R := ModuleCat.ofHom
  { toFun := fun z => (y * z, -(x * z))
    map_add' := fun a b => by ext <;> dsimp <;> ring
    map_smul' := fun r a => by ext <;> dsimp <;> ring }

private def probeX (R : Type u) [CommRing R] (n : ℤ) : ModuleCat.{u} R :=
  if n = -2 then FreeOne R else if n = -1 then FreeTwo R else if n = 0 then FreeOne R else 0

private def probeD (x y : R) (n : ℤ) : probeX R n ⟶ probeX R (n + 1) :=
  if h : n = -2 then
    eqToHom (by subst n; rfl) ≫ column x y ≫ eqToHom (by subst n; rfl)
  else if h : n = -1 then
    eqToHom (by subst n; rfl) ≫ row x y ≫ eqToHom (by subst n; rfl)
  else 0

private def probe (x y : R) : CochainComplex (ModuleCat.{u} R) ℤ :=
  CochainComplex.of (probeX R) (probeD x y) (by
    intro n
    by_cases h : n = -2
    · subst n
      change column x y ≫ row x y = 0
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      change x ^ 2 * (y * z) + (x * y) * -(x * z) = 0
      ring
    · by_cases h' : n = -1
      · subst n; change row x y ≫ (0 : FreeOne R ⟶ _) = 0; simp
      · simp [probeD, h, h'])

private instance (x y : R) : (probe x y).IsStrictlyLE 0 := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro n hn
  change IsZero (probeX R n)
  simpa [probeX, show n ≠ -2 by omega, show n ≠ -1 by omega, show n ≠ 0 by omega]
    using (isZero_zero (ModuleCat.{u} R))

private instance (x y : R) (n : ℤ) : Projective ((probe x y).X n) := by
  change Projective (probeX R n)
  unfold probeX
  split_ifs
  · infer_instance
  · apply ModuleCat.projective_of_free (Module.Free.chooseBasis R (R × R))
  · infer_instance
  · infer_instance

private def elementHom {M : ModuleCat.{u} R} (z : M) : FreeOne R ⟶ M := ModuleCat.ofHom
  { toFun := fun r => r • z
    map_add' := fun a b => add_smul a b z
    map_smul' := fun a b => mul_smul a b z }

private def probeMap (x y : R) (L : CochainComplex (ModuleCat.{u} R) ℤ)
    (z : L.cycles 0) (hx : ∀ w : L.X 0, x ^ 2 • w = 0)
    (hy : ∀ w : L.X 0, (x * y) • w = 0) : probe x y ⟶ L :=
  CochainComplex.ofHom (fun n => if h : n = 0 then
    eqToHom (by subst n; rfl) ≫ elementHom (L.iCycles 0 z) ≫ eqToHom (by rw [h]) else 0)
    (by
      intro n
      by_cases h₀ : n = 0
      · subst n
        change elementHom (L.iCycles 0 z) ≫ L.d 0 1 = 0 ≫ 0
        simp only [zero_comp]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro r
        change (L.d 0 1).hom (r • L.iCycles 0 z) = 0
        rw [map_smul, show L.d 0 1 (L.iCycles 0 z) = 0 from
          ConcreteCategory.congr_hom (L.iCycles_d 0 1) z, smul_zero]
      · by_cases h₁ : n = -1
        · subst n
          change 0 ≫ L.d (-1) 0 = row x y ≫ elementHom (L.iCycles 0 z)
          simp only [zero_comp]
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro r
          change 0 = (x ^ 2 * r.1 + (x * y) * r.2) • L.iCycles 0 z
          rw [add_smul, mul_comm (x ^ 2), mul_comm (x * y), mul_smul, mul_smul, hx, hy]
          simp
        · simp [h₀, show n + 1 ≠ 0 by omega])

private lemma lift_derived {P L : CochainComplex (ModuleCat.{u} R) ℤ}
    [P.IsKProjective] [HasDerivedCategory (ModuleCat.{u} R)]
    (g : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj L) :
    ∃ f : P ⟶ L, DerivedCategory.Q.map f = g := by
  let e := DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)
  obtain ⟨f, hf⟩ := (CochainComplex.IsKProjective.Qh_map_bijective P
    ((HomotopyCategory.quotient _ _).obj L)).surjective (e.hom.app P ≫ g ≫ e.inv.app L)
  obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).map_surjective f
  refine ⟨f, ?_⟩
  have hn := DerivedCategory.quotientCompQhIso_hom_naturality f
  change DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map f) ≫ e.hom.app L =
    e.hom.app P ≫ DerivedCategory.Q.map f at hn
  rw [hf] at hn
  exact (cancel_epi (e.hom.app P)).mp (by simpa using hn.symm)

private lemma homology_obstruction {S D E k : Type u}
    [CommRing S] [Algebra R S] [CommRing D] [IsDomain D] [CommRing E] [IsDomain E]
    [CommRing k] [Nontrivial k]
    (f : S →+* D) (g : S →+* E) (p : D →+* k) (q : E →+* k)
    (hpq : ∀ s, p (f s) = q (g s)) (x y : R)
    (hx : f (algebraMap R S x) ≠ 0) (hy : g (algebraMap R S y) ≠ 0)
    (hg : g (algebraMap R S x) = 0) (hp : p (f (algebraMap R S x)) = 0)
    (C L : CochainComplex (ModuleCat.{u} R) ℤ)
    (c₀ : C.X 0 →ₗ[R] S) (c₁ : C.X (-1) →ₗ[R] S)
    (hd : ∀ t, c₀ (C.d (-1) 0 t) = (algebraMap R S x)^2 * c₁ t)
    (hz₂ : ∀ t : C.X (-2), c₁ (C.d (-2) (-1) t) = 0)
    (w : C.cycles 0) (hw : c₀ (C.iCycles 0 w) = 1)
    (hLx : ∀ t : L.X 0, x^2 • t = 0) (hLy : ∀ t : L.X 0, (x*y) • t = 0)
    [HasDerivedCategory (ModuleCat.{u} R)] :
    ¬ Nonempty (DerivedCategory.Q.obj C ≅ DerivedCategory.Q.obj L) := by
  rintro ⟨e⟩
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0
  let h := DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) 0
  let i : C.homology 0 ≅ L.homology 0 := (h.app C).symm ≪≫ H.mapIso e ≪≫ h.app L
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (L.homologyπ 0)).mp inferInstance
    (i.hom (C.homologyπ 0 w))
  let F := probeMap x y L z hLx hLy
  let P := probe x y
  letI : P.IsKProjective := CochainComplex.isKProjective_of_projective _ 0
  obtain ⟨a, ha⟩ := lift_derived (DerivedCategory.Q.map F ≫ e.inv)
  have hn : (ComplexShape.up ℤ).next 0 = 1 := by simp
  have hd0 : P.d 0 1 = 0 := by
    change (0 : FreeOne R ⟶ _) = 0
    rfl
  have hs0 : 𝟙 (P.X 0) ≫ P.d 0 1 = 0 := by rw [hd0, comp_zero]
  let s : P.cycles 0 := (P.liftCycles (𝟙 (P.X 0)) 1 hn hs0) (1 : R)
  have hs : P.iCycles 0 s = (1 : R) := by
    change (P.liftCycles (𝟙 (P.X 0)) 1 hn hs0 ≫ P.iCycles 0) (1 : R) = _
    rw [liftCycles_i]
    rfl
  have hF : cyclesMap F 0 s = z := by
    apply (ModuleCat.mono_iff_injective (L.iCycles 0)).mp inferInstance
    rw [← ConcreteCategory.comp_apply, cyclesMap_i, ConcreteCategory.comp_apply, hs]
    exact one_smul R _
  have hi : homologyMap a 0 ≫ i.hom = homologyMap F 0 := by
    have na := DerivedCategory.homologyFunctorFactors_hom_naturality a (n := 0)
    have nf := DerivedCategory.homologyFunctorFactors_hom_naturality F (n := 0)
    change H.map (DerivedCategory.Q.map a) ≫ h.hom.app C = h.hom.app P ≫ homologyMap a 0 at na
    change H.map (DerivedCategory.Q.map F) ≫ h.hom.app L = h.hom.app P ≫ homologyMap F 0 at nf
    apply (cancel_epi (h.hom.app P)).mp
    change h.hom.app P ≫ (homologyMap a 0 ≫ i.hom) = h.hom.app P ≫ homologyMap F 0
    calc
      _ = (h.hom.app P ≫ homologyMap a 0) ≫ i.hom := (Category.assoc _ _ _).symm
      _ = _ := by
        rw [← na, ← nf, ha]
        erw [Category.assoc]
        change H.map (DerivedCategory.Q.map F ≫ e.inv) ≫ h.hom.app C ≫
            h.inv.app C ≫ H.map e.hom ≫ h.hom.app L =
          H.map (DerivedCategory.Q.map F) ≫ h.hom.app L
        have hh : h.hom.app C ≫ h.inv.app C ≫ H.map e.hom ≫ h.hom.app L =
            H.map e.hom ≫ h.hom.app L := (h.app C).hom_inv_id_assoc _
        rw [hh, ← H.map_comp_assoc, Category.assoc, e.inv_hom_id, Category.comp_id]
  let v := cyclesMap a 0 s
  have hv : C.homologyπ 0 v = C.homologyπ 0 w := by
    apply (ModuleCat.mono_iff_injective i.hom).mp inferInstance
    rw [← hz, ← hF]
    change _ = (cyclesMap F 0 ≫ L.homologyπ 0) s
    rw [← homologyπ_naturality]
    change ((cyclesMap a 0 ≫ C.homologyπ 0) ≫ i.hom) s = _
    rw [← homologyπ_naturality, Category.assoc, hi]
  let V := c₀ (C.iCycles 0 v)
  let A := c₁ (a.f (-1) (1, 0))
  let B := c₁ (a.f (-1) (0, 1))
  have hVa : V = c₀ (a.f 0 (1 : R)) := by
    change c₀ ((cyclesMap a 0 ≫ C.iCycles 0) s) = _
    rw [cyclesMap_i, ConcreteCategory.comp_apply, hs]
  have he₁ : (algebraMap R S x)^2 * A = (algebraMap R S x)^2 * V := by
    have hc := ConcreteCategory.congr_hom (a.comm (-1) 0) (1, 0)
    change C.d (-1) 0 (a.f (-1) (1, 0)) = a.f 0 (x^2 * 1 + (x*y)*0) at hc
    have hh := congrArg c₀ hc
    rw [hd] at hh
    let φ : R →ₗ[R] S := c₀.comp (a.f 0).hom
    change _ = φ (x^2 * 1 + (x*y)*0) at hh
    have hscalar : x^2 * 1 + (x*y)*0 = x^2 • (1 : R) := by simp
    rw [hscalar, map_smul, Algebra.smul_def, map_pow] at hh
    rw [hVa]
    exact hh
  have he₂ : (algebraMap R S y) * A = (algebraMap R S x) * B := by
    have hc := ConcreteCategory.congr_hom (a.comm (-2) (-1)) (1 : R)
    change C.d (-2) (-1) (a.f (-2) (1 : R)) = a.f (-1) (y * 1, -(x * 1)) at hc
    have hh := (congrArg c₁ hc).symm
    rw [hz₂, mul_one, mul_one] at hh
    have hpair : (y, -x) = y • ((1, 0) : R × R) + (-x) • ((0, 1) : R × R) := by ext <;> simp
    let φ : (R × R) →ₗ[R] S := c₁.comp (a.f (-1)).hom
    change φ (y, -x) = 0 at hh
    rw [hpair, map_add, map_smul, map_smul] at hh
    simp only [Algebra.smul_def, map_neg, neg_mul, ← sub_eq_add_neg, sub_eq_zero] at hh
    exact hh
  have hrs := residue_zero f g p q hpq (algebraMap R S x) (algebraMap R S y) V A B
    hx hy hg he₁ he₂
  let J := ShortComplex.mk (C.toCycles (-1) 0) (C.homologyπ 0) (C.toCycles_comp_homologyπ _ _)
  have hJ : J.Exact := J.exact_of_g_is_cokernel (C.homologyIsCokernel (-1) 0 (by simp))
  obtain ⟨t, ht⟩ := (J.moduleCat_exact_iff.mp hJ) (v - w) (by
    change C.homologyπ 0 (v - w) = 0
    rw [map_sub, hv, sub_self])
  change C.toCycles (-1) 0 t = v - w at ht
  have ht' := congrArg (fun b => c₀ (C.iCycles 0 b)) ht
  change c₀ ((C.toCycles (-1) 0 ≫ C.iCycles 0) t) = _ at ht'
  rw [toCycles_i, hd, map_sub, map_sub, hw] at ht'
  change _ = V - 1 at ht'
  have hbad := congrArg (p.comp f) ht'
  simp [hrs, hp, map_mul, map_pow] at hbad

end

section


private abbrev plane (k : Type u) [CommRing k] := MvPolynomial (Fin 2) k
private abbrev coordX (k : Type u) [CommRing k] : plane k := MvPolynomial.X 0
private abbrev coordY (k : Type u) [CommRing k] : plane k := MvPolynomial.X 1
private abbrev axisIdeal (k : Type u) [CommRing k] : Ideal (plane k) :=
  Ideal.span {coordX k * coordY k}
private abbrev axes (k : Type u) [CommRing k] := plane k ⧸ axisIdeal k

variable (k : Type u) [Field k]

private def lineMap (t : Fin 2) : axes k →+* Polynomial k :=
  Ideal.Quotient.lift (axisIdeal k)
    (MvPolynomial.aeval (fun j : Fin 2 => if j = t then Polynomial.X else 0)).toRingHom
    (by
      intro z hz
      change z ∈ RingHom.ker _ 
      refine (Ideal.span_le.mpr ?_) hz
      rintro w (rfl : w = _)
      fin_cases t <;> simp [RingHom.mem_ker, coordX, coordY])

private def axisOrigin : axes k →+* k := Polynomial.constantCoeff.comp (lineMap k 0)

private lemma lineOrigin (t : Fin 2) :
    Polynomial.constantCoeff.comp (lineMap k t) = axisOrigin k := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [lineMap, axisOrigin]
  · intro i
    simp [lineMap, axisOrigin, apply_ite]

private abbrev originIdeal : Ideal (axes k) := RingHom.ker (axisOrigin k)
private abbrev lineIdeal : Ideal (Polynomial k) := RingHom.ker Polynomial.constantCoeff

private instance : (originIdeal k).IsPrime := RingHom.ker_isPrime _
private instance : (lineIdeal k).IsPrime := RingHom.ker_isPrime _

private abbrev axisLocal := Localization.AtPrime (originIdeal k)
private abbrev lineLocal := Localization.AtPrime (lineIdeal k)

private def localLineMap (t : Fin 2) : axisLocal k →+* lineLocal k :=
  IsLocalization.map (M := (originIdeal k).primeCompl) (T := (lineIdeal k).primeCompl)
    (lineLocal k) (lineMap k t) (by
    intro a ha
    change Polynomial.constantCoeff ((lineMap k t) a) ≠ 0
    change axisOrigin k a ≠ 0 at ha
    rw [← RingHom.comp_apply, lineOrigin]
    exact ha)

private def lineResidue : lineLocal k →+* k :=
  IsLocalization.lift (M := (lineIdeal k).primeCompl) (g := Polynomial.constantCoeff)
    (fun a => isUnit_iff_ne_zero.mpr a.property)

private lemma localLineResidue :
    (lineResidue k).comp (localLineMap k 0) = (lineResidue k).comp (localLineMap k 1) := by
  apply IsLocalization.ringHom_ext (originIdeal k).primeCompl
  apply RingHom.ext
  intro a
  change lineResidue k (localLineMap k 0 (algebraMap (axes k) (axisLocal k) a)) =
    lineResidue k (localLineMap k 1 (algebraMap (axes k) (axisLocal k) a))
  simp only [localLineMap, IsLocalization.map_eq, lineResidue, IsLocalization.lift_eq]
  change (Polynomial.constantCoeff.comp (lineMap k 0)) a =
    (Polynomial.constantCoeff.comp (lineMap k 1)) a
  rw [lineOrigin, lineOrigin]

private lemma localLine_nonzero (t : Fin 2) :
    localLineMap k t (algebraMap (plane k) (axisLocal k) (MvPolynomial.X t)) ≠ 0 := by
  rw [IsScalarTower.algebraMap_apply (plane k) (axes k)]
  rw [localLineMap, IsLocalization.map_eq]
  rw [← (algebraMap (Polynomial k) (lineLocal k)).map_zero]
  apply (FaithfulSMul.algebraMap_injective (Polynomial k) (lineLocal k)).ne
  change (lineMap k t) (Ideal.Quotient.mk _ (MvPolynomial.X t)) ≠ 0
  simp [lineMap]

private lemma localLine_zero :
    localLineMap k 1 (algebraMap (plane k) (axisLocal k) (coordX k)) = 0 := by
  rw [IsScalarTower.algebraMap_apply (plane k) (axes k)]
  simp [localLineMap, IsLocalization.map_eq, coordX, lineMap]

private lemma residue_coordX :
    lineResidue k (localLineMap k 0
      (algebraMap (plane k) (axisLocal k) (coordX k))) = 0 := by
  rw [IsScalarTower.algebraMap_apply (plane k) (axes k)]
  simp [localLineMap, IsLocalization.map_eq, lineResidue, IsLocalization.lift_eq, coordX, lineMap]

end

section


private abbrev sheafAb (X : Scheme.{u}) : X.Modules ⥤ TopCat.Sheaf Ab.{u} X.carrier :=
  SheafOfModules.toSheaf X.ringCatSheaf

private instance toSheaf_preservesFiniteColimits (X : Scheme.{u}) :
    PreservesFiniteColimits (SheafOfModules.toSheaf.{u} X.ringCatSheaf) := by
  constructor
  intro J _ _
  constructor
  intro F
  let R := X.ringCatSheaf
  let G := SheafOfModules.forget.{u} R
  let L := PresheafOfModules.sheafification.{u} (𝟙 R.obj)
  let a := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.obj)
  have ha : IsIso a.counit := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro M
    rw [← isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf.{u} R)]
    simp only [a, PresheafOfModules.toSheaf_map_sheafificationAdjunction_counit_app]
    infer_instance
  let e₀ := @asIso _ _ _ _ a.counit ha
  let e : G ⋙ L ≅ 𝟭 _ := e₀
  letI : PreservesColimit (F ⋙ G) (L ⋙ SheafOfModules.toSheaf R) := by
    change PreservesColimit (F ⋙ G)
      (PresheafOfModules.toPresheaf.{u} R.obj ⋙ presheafToSheaf _ Ab.{u})
    infer_instance
  let hc := colimit.isColimit (F ⋙ G)
  letI hp : PreservesColimit ((F ⋙ G) ⋙ L) (SheafOfModules.toSheaf R) := by
    apply preservesColimit_of_preserves_colimit_cocone (F := SheafOfModules.toSheaf R)
      (isColimitOfPreserves L hc)
    exact isColimitOfPreserves (L ⋙ SheafOfModules.toSheaf R) hc
  exact preservesColimit_of_iso_diagram (SheafOfModules.toSheaf R)
    (Functor.associator F G L ≪≫ Functor.isoWhiskerLeft F e ≪≫ Functor.rightUnitor F)

private abbrev underlyingM {X : Scheme.{u}} (M : X.Modules) :
    PresheafOfModules (X.presheaf ⋙ forget₂ CommRingCat RingCat) := M.val

private abbrev abStalk {X : Scheme.{u}} (M : X.Modules) (o : X) :=
  TopCat.Presheaf.stalk (underlyingM M).presheaf o

private abbrev globalGerm {X : Scheme.{u}} (o : X) : Γ(X, ⊤) →+* X.presheaf.stalk o :=
  (X.presheaf.germ ⊤ o (by simp)).hom

private abbrev restr {X : Scheme.{u}} (U : X.Opens) : Γ(X, ⊤) →+* Γ(X, U) :=
  (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom

private lemma germ_smul_global {R : Type u} [CommRing R] {X : Scheme.{u}}
    (α : R →+* Γ(X, ⊤)) (o : X) (M : X.Modules) (U : X.Opens) (ho : o ∈ U)
    (r : R) (m : (underlyingM M).obj (op U)) :
    TopCat.Presheaf.germ (underlyingM M).presheaf U o ho
      ((restr U (α r) : (X.presheaf ⋙ forget₂ CommRingCat RingCat).obj (op U)) • m) =
      globalGerm o (α r) • TopCat.Presheaf.germ (underlyingM M).presheaf U o ho m := by
  rw [PresheafOfModules.germ_smul]
  have h := X.presheaf.germ_res_apply (homOfLE (le_top : U ≤ ⊤)) o ho (α r)
  change X.presheaf.germ U o ho (restr U (α r)) = _ at h
  rw [h]

private def moduleStalk {R : Type u} [CommRing R] {X : Scheme.{u}}
    (α : R →+* Γ(X, ⊤)) (o : X) : X.Modules ⥤ ModuleCat.{u} R where
  obj M :=
    letI := Module.compHom (abStalk M o) ((globalGerm o).comp α)
    ModuleCat.of R (abStalk M o)
  map {M N} f := ModuleCat.homMk
      ((TopCat.Presheaf.stalkFunctor Ab.{u} o).map ((Scheme.Modules.toPresheaf X).map f)) (by
    intro r
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro t
    obtain ⟨U, ho, s, rfl⟩ := M.presheaf.exists_germ_eq t
    let T : abStalk M o ⟶ abStalk N o :=
      (TopCat.Presheaf.stalkFunctor Ab.{u} o).map ((Scheme.Modules.toPresheaf X).map f)
    change globalGerm o (α r) • T (TopCat.Presheaf.germ (underlyingM M).presheaf U o ho s) =
      T (globalGerm o (α r) • TopCat.Presheaf.germ (underlyingM M).presheaf U o ho s)
    dsimp only [T]
    erw [← germ_smul_global α o M U ho, TopCat.Presheaf.stalkFunctor_map_germ_apply,
      TopCat.Presheaf.stalkFunctor_map_germ_apply, ← germ_smul_global α o N U ho]
    congr 1
    exact ((f.val.app (op U)).hom.map_smul _ _).symm)
  map_id M := by
    apply (forget₂ (ModuleCat.{u} R) Ab.{u}).map_injective
    change ((Scheme.Modules.toPresheaf X) ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} o).map (𝟙 M) = 𝟙 _
    exact ((Scheme.Modules.toPresheaf X) ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} o).map_id M
  map_comp f g := by
    apply (forget₂ (ModuleCat.{u} R) Ab.{u}).map_injective
    exact ((Scheme.Modules.toPresheaf X) ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} o).map_comp f g

private instance {R : Type u} [CommRing R] {X : Scheme.{u}} (α : R →+* Γ(X, ⊤)) (o : X) :
    (moduleStalk α o).Additive where
  map_add := by
    intro M N f g
    apply (forget₂ (ModuleCat.{u} R) Ab.{u}).map_injective
    let G := Scheme.Modules.toPresheaf X
    letI : G.Additive := ⟨fun {_ _} _ _ => rfl⟩
    change (G ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} o).map (f + g) =
      (G ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} o).map f +
        (G ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} o).map g
    exact Functor.map_add _

private instance {R : Type u} [CommRing R] {X : Scheme.{u}} (α : R →+* Γ(X, ⊤)) (o : X) :
    PreservesFiniteLimits (moduleStalk α o) := by
  let U := forget₂ (ModuleCat.{u} R) Ab.{u}
  let F := moduleStalk α o
  let E := sheafAb X ⋙ (TopCat.Sheaf.forget Ab.{u} X.carrier ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} o)
  have hE : F ⋙ U = E := rfl
  letI hG : PreservesFiniteLimits (TopCat.Sheaf.forget Ab.{u} X.carrier ⋙
      TopCat.Presheaf.stalkFunctor Ab.{u} o) :=
    TopCat.Sheaf.instPreservesFiniteLimitsCompPresheafForgetStalkFunctor o
  letI : PreservesFiniteLimits (F ⋙ U) := by
    rw [hE]
    exact @comp_preservesFiniteLimits _ _ _ _ _ _ (SheafOfModules.toSheaf.{u} X.ringCatSheaf)
      _ inferInstance hG
  exact preservesFiniteLimits_of_reflects_of_preserves F U

private instance {R : Type u} [CommRing R] {X : Scheme.{u}} (α : R →+* Γ(X, ⊤)) (o : X) :
    PreservesFiniteColimits (moduleStalk α o) := by
  let U := forget₂ (ModuleCat.{u} R) Ab.{u}
  let F := moduleStalk α o
  let E := sheafAb X ⋙ (TopCat.Sheaf.forget Ab.{u} X.carrier ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} o)
  have hE : F ⋙ U = E := rfl
  letI hG : PreservesFiniteColimits (TopCat.Sheaf.forget Ab.{u} X.carrier ⋙
      TopCat.Presheaf.stalkFunctor Ab.{u} o) := by
    infer_instance
  letI : PreservesFiniteColimits (F ⋙ U) := by
    rw [hE]
    exact @comp_preservesFiniteColimits _ _ _ _ _ _ (SheafOfModules.toSheaf.{u} X.ringCatSheaf)
      _ inferInstance hG
  exact preservesFiniteColimits_of_reflects_of_preserves F U

private def stalkDerivedIso {R : Type u} [CommRing R] {X : Scheme.{u}}
    (α : R →+* Γ(X, ⊤)) (o : X) {C L : CochainComplex X.Modules ℤ}
    [HasDerivedCategory X.Modules] [HasDerivedCategory (ModuleCat.{u} R)]
    (e : DerivedCategory.Q.obj C ≅ DerivedCategory.Q.obj L) :
    DerivedCategory.Q.obj (((moduleStalk α o).mapHomologicalComplex _).obj C) ≅
      DerivedCategory.Q.obj (((moduleStalk α o).mapHomologicalComplex _).obj L) :=
  ((moduleStalk α o).mapDerivedCategoryFactors.app C).symm ≪≫
    (moduleStalk α o).mapDerivedCategory.mapIso e ≪≫ (moduleStalk α o).mapDerivedCategoryFactors.app L

end

section


private abbrev unitModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

private abbrev ringToAb := forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} Ab.{u}

private def unitStalkIso (X : Scheme.{u}) (o : X) :
    abStalk (unitModule X) o ≅ ringToAb.obj (X.presheaf.stalk o) :=
  colimit.isoColimitCocone ⟨_, isColimitOfPreserves ringToAb
    (colimit.isColimit ((OpenNhds.inclusion o).op ⋙ X.presheaf))⟩

private lemma unitStalkIso_germ {X : Scheme.{u}} (o : X) (U : X.Opens) (ho : o ∈ U)
    (s : Γ(X, U)) :
    (unitStalkIso X o).hom (TopCat.Presheaf.germ (unitModule X).presheaf U o ho s) =
      X.presheaf.germ U o ho s := by
  have he : TopCat.Presheaf.germ (unitModule X).presheaf U o ho ≫ (unitStalkIso X o).hom =
      ringToAb.map (X.presheaf.germ U o ho) := colimit.isoColimitCocone_ι_hom ..
  exact ConcreteCategory.congr_hom he s

private def unitStalkLinear {X : Scheme.{u}} (o : X) :
    abStalk (unitModule X) o ≃ₗ[X.presheaf.stalk o] X.presheaf.stalk o where
  __ := (unitStalkIso X o).addCommGroupIsoToAddEquiv
  map_smul' r m := by
    obtain ⟨U, ho, a, rfl⟩ := X.presheaf.exists_germ_eq r
    obtain ⟨V, hv, b, rfl⟩ := (unitModule X).presheaf.exists_germ_eq m
    let W := U ⊓ V
    have hw : o ∈ W := ⟨ho, hv⟩
    let i : W ⟶ U := homOfLE inf_le_left
    let j : W ⟶ V := homOfLE inf_le_right
    let a' := X.presheaf.map i.op a
    let b' := (unitModule X).presheaf.map j.op b
    rw [← X.presheaf.germ_res_apply i o hw a,
      ← (unitModule X).presheaf.germ_res_apply j o hw b]
    let b'' : abStalk (unitModule X) o := TopCat.Presheaf.germ (unitModule X).presheaf W o hw b'
    change (unitStalkIso X o).hom
        (X.presheaf.germ W o hw a' • b'') =
      X.presheaf.germ W o hw a' * (show X.presheaf.stalk o from (unitStalkIso X o).hom b'')
    dsimp only [b'']
    erw [← PresheafOfModules.germ_smul (M := underlyingM (unitModule X)) o W hw a' b',
      unitStalkIso_germ, unitStalkIso_germ]
    exact (X.presheaf.germ W o hw).hom.map_mul _ _

private lemma unitFlat {X : Scheme.{u}} : StalkwiseFlat (unitModule X) := by
  intro o
  change Module.Flat (X.presheaf.stalk o) (abStalk (unitModule X) o)
  exact Module.Flat.of_linearEquiv (unitStalkLinear o)

private lemma zeroFlat (X : Scheme.{u}) : StalkwiseFlat (0 : X.Modules) := by
  intro o
  letI : (Scheme.Modules.toPresheaf X).Additive := ⟨fun {_ _} _ _ => rfl⟩
  have hz : IsZero (abStalk (0 : X.Modules) o) :=
    (TopCat.Presheaf.stalkFunctor Ab.{u} o).map_isZero
      ((Scheme.Modules.toPresheaf X).map_isZero (isZero_zero _))
  letI : Subsingleton (abStalk (0 : X.Modules) o) := AddCommGrpCat.subsingleton_of_isZero hz
  letI := Module.Free.of_subsingleton (X.presheaf.stalk o) (abStalk (0 : X.Modules) o)
  infer_instance

end

section


private lemma negOneRel : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
private lemma negOneNe : (-1 : ℤ) ≠ 0 := by decide

private abbrev twoTerm {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    {U V : C} (d : U ⟶ V) : CochainComplex C ℤ := double d negOneRel

private def twoTermX₀ {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    {U V : C} (d : U ⟶ V) : (twoTerm d).X (-1) ≅ U := doubleXIso₀ d negOneRel

private def twoTermX₁ {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    {U V : C} (d : U ⟶ V) : (twoTerm d).X 0 ≅ V := doubleXIso₁ d negOneRel negOneNe

private lemma twoTermD {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    {U V : C} (d : U ⟶ V) :
    (twoTerm d).d (-1) 0 = (twoTermX₀ d).hom ≫ d ≫ (twoTermX₁ d).inv :=
  double_d d negOneRel negOneNe

private def twoTermAug {C : Type*} [Category C] [Abelian C]
    {U V W : C} (d : U ⟶ V) (π : V ⟶ W) (h : d ≫ π = 0) :
    twoTerm d ⟶ (single C (ComplexShape.up ℤ) 0).obj W :=
  mkHomToSingle ((twoTermX₁ d).hom ≫ π) (by
    intro i hi
    change i + 1 = (0 : ℤ) at hi
    have he : i = -1 := by omega
    subst i
    rw [twoTermD]
    simp [h])

private lemma twoTermStrict {C : Type*} [Category C] [Abelian C]
    {U V : C} (d : U ⟶ V) : (twoTerm d).IsStrictlyLE 0 := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  exact isZero_double_X d negOneRel i (by omega) (by omega)

private lemma twoTermAug_quasiIso {C : Type*} [Category C] [Abelian C]
    {U V W : C} (d : U ⟶ V) [Mono d] (π : V ⟶ W) (h : d ≫ π = 0)
    (hc : IsColimit (CokernelCofork.ofπ π h)) : QuasiIso (twoTermAug d π h) := by
  rw [quasiIso_iff]
  intro i
  by_cases hi : i = 0
  · subst i
    let M := twoTerm d
    let S := (single C (ComplexShape.up ℤ) 0).obj W
    let f := twoTermAug d π h
    have hd : M.d 0 1 = 0 := double_d_eq_zero₀ d negOneRel _ _ (by decide)
    let e : M.cycles 0 ≅ V := M.iCyclesIso 0 1 (by simp) hd ≪≫ twoTermX₁ d
    have he : e.hom = M.iCycles 0 ≫ (twoTermX₁ d).hom := rfl
    let ar : Arrow.mk (M.toCycles (-1) 0) ≅ Arrow.mk d :=
      Arrow.isoMk (twoTermX₀ d) e (by
        change (twoTermX₀ d).hom ≫ d = M.toCycles (-1) 0 ≫ e.hom
        rw [he, ← Category.assoc, toCycles_i, twoTermD]
        simp)
    let eh := CokernelCofork.mapIsoOfIsColimit (M.homologyIsCokernel (-1) 0 (by simp)) hc ar
    let es := singleObjHomologySelfIso (ComplexShape.up ℤ) 0 W
    have hf : homologyMap f 0 ≫ es.hom = eh.hom := by
      apply (cancel_epi (M.homologyπ 0)).mp
      change M.homologyπ 0 ≫ homologyMap f 0 ≫ es.hom = M.homologyπ 0 ≫ eh.hom
      rw [homologyπ_naturality_assoc, homologyπ_singleObjHomologySelfIso_hom,
        singleObjCyclesSelfIso_hom, cyclesMap_i_assoc]
      rw [show f.f 0 = ((twoTermX₁ d).hom ≫ π) ≫
        (singleObjXSelf (ComplexShape.up ℤ) 0 W).inv from mkHomToSingle_f _ _]
      have hπ : M.homologyπ 0 ≫ eh.hom = e.hom ≫ π :=
        CokernelCofork.π_mapOfIsColimit (M.homologyIsCokernel (-1) 0 (by simp))
          (CokernelCofork.ofπ π h) ar.hom
      rw [hπ]
      simp [ar, he]
    apply (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
    change IsIso (homologyMap f 0)
    haveI : IsIso (homologyMap f 0 ≫ es.hom) := hf.symm ▸ inferInstanceAs (IsIso eh.hom)
    exact IsIso.of_isIso_comp_right (homologyMap f 0) es.hom
  · apply (quasiIsoAt_iff_exactAt' _ _ (exactAt_single_obj _ _ _ _ hi)).mpr
    by_cases hj : i = -1
    · subst i
      rw [exactAt_iff]
      have hi' : (ComplexShape.up ℤ).prev (-1) = (-2) := by simp
      have hj' : (ComplexShape.up ℤ).next (-1) = 0 := by simp
      apply (ShortComplex.exact_iff_mono _ ?_).mpr
      · change Mono ((twoTerm d).d _ _)
        rw [hj', twoTermD]
        infer_instance
      · change (twoTerm d).d _ _ = 0
        rw [hi']
        exact double_d_eq_zero₀ d negOneRel _ _ (by decide)
    · exact ExactAt.of_isZero (isZero_double_X d negOneRel i hj hi)

private def ringMul {R : Type u} [CommRing R] (r : R) :
    ModuleCat.of R R ⟶ ModuleCat.of R R :=
  ModuleCat.ofHom (LinearMap.mulLeft R r)

private lemma ringMul_mono {R : Type u} [CommRing R] [IsDomain R] {r : R} (hr : r ≠ 0) :
    Mono (ringMul r) := by
  rw [ModuleCat.mono_iff_injective]
  intro a b hab
  exact mul_left_cancel₀ hr hab

private def affineMul {R : Type u} [CommRing R] (r : R) :
    SheafOfModules.unit (Spec (CommRingCat.of R)).ringCatSheaf ⟶
      SheafOfModules.unit (Spec (CommRingCat.of R)).ringCatSheaf :=
  (tildeSelf (R := CommRingCat.of R)).inv ≫ tilde.map (ringMul r) ≫
    (tildeSelf (R := CommRingCat.of R)).hom

private lemma affineMul_app {R : Type u} [CommRing R] (r : R)
    (U : (Spec (CommRingCat.of R)).Opens) (s : Γ(Spec (CommRingCat.of R), U)) :
    (affineMul r).val.app (op U) s =
      ((Spec (CommRingCat.of R)).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op)
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) * s := by
  let S := Γ(Spec (CommRingCat.of R), U)
  letI : Algebra R S := StructureSheaf.openAlgebra (CommRingCat.of R) (op U)
  let f := (affineMul r).val.app (op U)
  have h := ConcreteCategory.congr_hom (tilde.toOpen_map_app (ringMul r) U) (1 : R)
  change f (algebraMap R S 1) = algebraMap R S (r * 1) at h
  rw [map_one, mul_one] at h
  let one : (unitModule (Spec (CommRingCat.of R))).val.obj (op U) := (1 : S)
  have hs := f.hom.map_smul (s : (Spec (CommRingCat.of R)).ringCatSheaf.obj.obj (op U)) one
  change f (s * (1 : S)) = s * (show S from f one) at hs
  change f (s * (1 : S)) = s * (show S from f (1 : S)) at hs
  rw [mul_one, h, mul_comm] at hs
  exact hs

private lemma affineMul_mono {R : Type u} [CommRing R] [IsDomain R] {r : R} (hr : r ≠ 0) :
    Mono (affineMul r) := by
  constructor
  intro T f g hfg
  let X := Spec (CommRingCat.of R)
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  change (f.val.app U) t = (g.val.app U) t
  obtain ⟨V, rfl⟩ := Opposite.op_surjective U
  let a : Γ(X, V) := f.val.app (op V) t
  let b : Γ(X, V) := g.val.app (op V) t
  change a = b
  have h := congrArg (fun h : T ⟶ unitModule X => h.val.app (op V) t) hfg
  change (affineMul r).val.app (op V) a = (affineMul r).val.app (op V) b at h
  rw [affineMul_app, affineMul_app] at h
  apply TopCat.Presheaf.section_ext X.sheaf
  intro x hx
  let G := X.presheaf.germ V x hx
  have hh := congrArg (fun s : Γ(X, V) => G s) h
  rw [G.hom.map_mul, G.hom.map_mul] at hh
  let x' : PrimeSpectrum R := x
  letI : x'.asIdeal.IsPrime := x'.isPrime
  letI : Algebra R (X.presheaf.stalk x) := StructureSheaf.stalkAlgebra (CommRingCat.of R) x
  letI hxloc : IsLocalization x'.asIdeal.primeCompl (X.presheaf.stalk x) :=
    StructureSheaf.IsLocalization.to_stalk (CommRingCat.of R) x'
  letI : IsDomain (X.presheaf.stalk x) := IsLocalization.isDomain_of_le_nonZeroDivisors
    (X.presheaf.stalk x) x'.asIdeal.primeCompl_le_nonZeroDivisors
  have hn : G (restr V ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) ≠ 0 := by
    rw [X.presheaf.germ_res_apply (homOfLE (le_top : V ≤ ⊤)) x hx]
    change algebraMap R (X.presheaf.stalk x) r ≠ 0
    exact fun h => hr ((IsLocalization.injective (X.presheaf.stalk x)
      x'.asIdeal.primeCompl_le_nonZeroDivisors) (h.trans (map_zero _).symm))
  change G a = G b
  exact mul_left_cancel₀ hn hh

end

section


private abbrev counterField := ULift.{u} ℚ

private abbrev thickIdeal (k : Type u) [Field k] : Ideal (plane k) :=
  Ideal.span {coordX k ^ 2}

private abbrev ambient (k : Type u) [Field k] := Spec (CommRingCat.of (plane k))
private abbrev divisorA (k : Type u) [Field k] := Spec (CommRingCat.of (plane k ⧸ thickIdeal k))
private abbrev divisorB (k : Type u) [Field k] := Spec (CommRingCat.of (axes k))
private abbrev incA (k : Type u) [Field k] : divisorA k ⟶ ambient k :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (thickIdeal k)))
private abbrev incB (k : Type u) [Field k] : divisorB k ⟶ ambient k :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (axisIdeal k)))

private abbrev pointB (k : Type u) [Field k] : divisorB k :=
  ⟨originIdeal k, inferInstance⟩

private abbrev pointX (k : Type u) [Field k] : ambient k := incB k (pointB k)

private abbrev stalkAtOrigin (k : Type u) [Field k] :
    (ambient k).Modules ⥤ ModuleCat.{u} (plane k) :=
  moduleStalk (Scheme.ΓSpecIso (CommRingCat.of (plane k))).inv.hom (pointX k)

private abbrev stalkComplex (k : Type u) [Field k] (C : Cochains (ambient k)) :=
  ((stalkAtOrigin k).mapHomologicalComplex (ComplexShape.up ℤ)).obj C

private lemma push_stalk_smul_zero {R : Type u} [CommRing R] {X Y : Scheme.{u}}
    (j : Y ⟶ X) (α : R →+* Γ(X, ⊤)) (o : X) (M : Y.Modules) (r : R)
    (hr : j.appTop (α r) = 0) (t : (moduleStalk α o).obj ((Scheme.Modules.pushforward j).obj M)) :
    r • t = 0 := by
  let N := (Scheme.Modules.pushforward j).obj M
  change abStalk N o at t
  obtain ⟨U, ho, s, rfl⟩ := N.presheaf.exists_germ_eq t
  change globalGerm o (α r) • TopCat.Presheaf.germ (underlyingM N).presheaf U o ho s = 0
  erw [← germ_smul_global α o N U ho]
  have hU : j.app U (restr U (α r)) = 0 := by
    have hh := ConcreteCategory.congr_hom (j.naturality (homOfLE (le_top : U ≤ ⊤)).op) (α r)
    change j.app U (restr U (α r)) =
      Y.presheaf.map ((Opens.map j.base).op.map (homOfLE (le_top : U ≤ ⊤)).op)
        (j.appTop (α r)) at hh
    rw [hh, hr]
    exact (Y.presheaf.map _).hom.map_zero
  let s' : (underlyingM N).obj (op U) := s
  let m : (underlyingM M).obj (op ((Opens.map j.base).obj U)) := s
  have hs : (restr U (α r) : (X.presheaf ⋙ forget₂ CommRingCat RingCat).obj (op U)) • s' = 0 := by
    change (j.app U (restr U (α r)) :
      (Y.presheaf ⋙ forget₂ CommRingCat RingCat).obj (op ((Opens.map j.base).obj U))) • m = 0
    exact (congrArg (fun a : (Y.presheaf ⋙ forget₂ CommRingCat RingCat).obj
      (op ((Opens.map j.base).obj U)) => a • m) hU).trans (zero_smul _ _)
  exact (congrArg (fun a : (underlyingM N).obj (op U) =>
    TopCat.Presheaf.germ (underlyingM N).presheaf U o ho a) hs).trans (map_zero _)

private lemma appTop_quotient_zero {R : Type u} [CommRing R] (I : Ideal R) (r : R)
    (hr : r ∈ I) :
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) = 0 := by
  have hh := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Ideal.Quotient.mk I))) r
  change _ = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).appTop
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) at hh
  rw [← hh]
  change (Scheme.ΓSpecIso (CommRingCat.of (R ⧸ I))).inv (Ideal.Quotient.mk I r) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]

private lemma app_restrict_zero {X Y : Scheme.{u}} (j : Y ⟶ X) (U : X.Opens)
    (a : Γ(X, ⊤)) (h : j.appTop a = 0) : j.app U (restr U a) = 0 := by
  have hh := ConcreteCategory.congr_hom (j.naturality (homOfLE (le_top : U ≤ ⊤)).op) a
  change j.app U (restr U a) =
    Y.presheaf.map ((Opens.map j.base).op.map (homOfLE (le_top : U ≤ ⊤)).op) (j.appTop a) at hh
  rw [hh, h]
  exact (Y.presheaf.map _).hom.map_zero

private lemma affineAug_zero {R : Type u} [CommRing R] (r : R) :
    let I : Ideal R := Ideal.span {r}
    let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    affineMul r ≫ SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom = 0 := by
  dsimp only
  let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {r} : Ideal R)))
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  obtain ⟨V, rfl⟩ := Opposite.op_surjective U
  change j.app V ((affineMul r).val.app (op V) s) = 0
  have h := app_restrict_zero j V _
    (appTop_quotient_zero (Ideal.span {r}) r (Ideal.subset_span (Set.mem_singleton _)))
  erw [affineMul_app, (j.app V).hom.map_mul, h, zero_mul]

private lemma appTop_specMap {R S : Type u} [CommRing R] [CommRing S]
    (q : R →+* S) (r : R) :
    (Spec.map (CommRingCat.ofHom q)).appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) =
      (Scheme.ΓSpecIso (CommRingCat.of S)).inv (q r) := by
  exact (ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom q)) r).symm

set_option maxHeartbeats 700000 in
private def affineAug_cokernel {R : Type u} [CommRing R] (r : R) :
    let I : Ideal R := Ideal.span {r}
    let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    let π := SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom
    IsColimit (CokernelCofork.ofπ π (affineAug_zero r)) := by
  dsimp only
  let I : Ideal R := Ideal.span {r}
  let q := Ideal.Quotient.mk I
  let X := Spec (CommRingCat.of R)
  let Y := Spec (CommRingCat.of (R ⧸ I))
  let j : Y ⟶ X := Spec.map (CommRingCat.ofHom q)
  let W := (Scheme.Modules.pushforward j).obj (unitModule Y)
  let π : unitModule X ⟶ W := SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom
  let a := tilde.adjunction (R := CommRingCat.of R)
  let U := ModuleCat.of R R
  let e : (tilde.functor (CommRingCat.of R)).obj U ≅ unitModule X := tildeSelf
  let g : U ⟶ (moduleSpecΓFunctor (R := CommRingCat.of R)).obj W := a.homEquiv U W (e.hom ≫ π)
  have hg (x : R) : g x = (Scheme.ΓSpecIso (CommRingCat.of (R ⧸ I))).inv (q x) := by
    dsimp only [g]
    rw [Adjunction.homEquiv_unit]
    change j.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv x) = _
    exact appTop_specMap q x
  have hzero (x : R) : g x = 0 ↔ q x = 0 := by
    rw [hg]
    let i := Scheme.ΓSpecIso (CommRingCat.of (R ⧸ I))
    change i.inv (q x) = 0 ↔ q x = 0
    rw [← i.inv.hom.map_zero]
    exact (ConcreteCategory.bijective_of_isIso i.inv).injective.eq_iff
  have he : Function.Exact (ringMul r).hom g.hom := by
    intro x
    change g x = 0 ↔ ∃ y : R, r * y = x
    rw [hzero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    simp only [dvd_def, eq_comm]
  have hs : Function.Surjective g.hom := by
    intro x
    let i := Scheme.ΓSpecIso (CommRingCat.of (R ⧸ I))
    obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (i.hom x)
    refine ⟨t, ?_⟩
    change g t = x
    rw [hg, ht]
    exact ConcreteCategory.congr_hom i.hom_inv_id x
  let G := tilde.functor (CommRingCat.of R)
  letI : G.Additive := ⟨fun {_ _} f g => tilde.map_add f g⟩
  letI : PreservesColimits G := a.leftAdjoint_preservesColimits
  let hc := ModuleCat.isColimitCokernelCofork (ringMul r) g he hs
  let h := CokernelCofork.mapIsColimit _ hc G
  let R₀ := CommRingCat.of R
  let S₀ := CommRingCat.of (R ⧸ I)
  have hY : IsIso (Scheme.Modules.fromTildeΓ (R := S₀) (unitModule Y)) :=
    (isIso_fromTildeΓ_iff (R := S₀) (M := unitModule Y)).mpr
      ⟨ModuleCat.of (R ⧸ I) (R ⧸ I), ⟨tildeSelf (R := S₀)⟩⟩
  have hW : IsIso (Scheme.Modules.fromTildeΓ (R := R₀) W) :=
    isIso_fromTildeΓ_pushforward (R := R₀) (S := S₀) (CommRingCat.ofHom q) (unitModule Y) (h := hY)
  let ew := @asIso _ _ _ _ (Scheme.Modules.fromTildeΓ (R := R₀) W) hW
  refine IsCokernel.ofIso (G.map (ringMul r)) h (CokernelCofork.ofπ π (affineAug_zero r)) e e ew ?_ ?_
  · change e.hom ≫ (e.inv ≫ tilde.map (ringMul r) ≫ e.hom) = _
    exact e.hom_inv_id_assoc ((tilde.functor (CommRingCat.of R)).map (ringMul r) ≫ e.hom)
  · change e.hom ≫ π = (tilde.functor (CommRingCat.of R)).map g ≫ Scheme.Modules.fromTildeΓ (R := R₀) W
    symm
    calc
      _ = (a.homEquiv U W).symm g := (a.homEquiv_counit U W g).symm
      _ = e.hom ≫ π := (a.homEquiv U W).symm_apply_apply _

private def affineResolution (k : Type u) [Field k] : FlatResolution (incA k) := by
  let d := affineMul (coordX k ^ 2)
  let π := SheafOfModules.unitToPushforwardObjUnit (incA k).toRingCatSheafHom
  have hz : d ≫ π = 0 := affineAug_zero _
  letI hm : Mono d := affineMul_mono (pow_ne_zero 2 (MvPolynomial.X_ne_zero (R := k) 0))
  have hc : IsColimit (CokernelCofork.ofπ π hz) := affineAug_cokernel _
  refine ⟨twoTerm d, twoTermStrict d, ?_, twoTermAug d π hz, twoTermAug_quasiIso d π hz hc⟩
  intro n
  classical
  by_cases h₀ : n = -1
  · simpa [twoTerm, double, h₀] using (unitFlat (X := ambient k))
  · by_cases h₁ : n = 0
    · simpa [twoTerm, double, h₀, h₁] using (unitFlat (X := ambient k))
    · simpa [twoTerm, double, h₀, h₁] using (zeroFlat (ambient k))

private lemma app_restrict_spec {R S : Type u} [CommRing R] [CommRing S]
    (q : R →+* S) (r : R) (U : (Spec (CommRingCat.of R)).Opens) :
    let j := Spec.map (CommRingCat.ofHom q)
    j.app U (restr U ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) =
      restr ((Opens.map j.base).obj U) ((Scheme.ΓSpecIso (CommRingCat.of S)).inv (q r)) := by
  dsimp only
  let j := Spec.map (CommRingCat.ofHom q)
  have h := ConcreteCategory.congr_hom (j.naturality (homOfLE (le_top : U ≤ ⊤)).op)
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)
  change j.app U (restr U _) = restr ((Opens.map j.base).obj U) (j.appTop _) at h
  rw [appTop_specMap] at h
  exact h

private def pullbackUnitMap {X Y : Scheme.{u}} (j : Y ⟶ X) :
    (Scheme.Modules.pullback j).obj (unitModule X) ⟶ unitModule Y :=
  ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _).symm
    (SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom)

private lemma pullbackUnitMap_adj {X Y : Scheme.{u}} (j : Y ⟶ X) :
    (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _ (pullbackUnitMap j) =
      SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom :=
  Equiv.apply_symm_apply _ _

set_option maxHeartbeats 300000 in
private lemma pullback_affineMul {R S : Type u} [CommRing R] [CommRing S]
    (q : R →+* S) (r : R) :
    let j := Spec.map (CommRingCat.ofHom q)
    let e := pullbackUnitMap j
    (Scheme.Modules.pullback j).map (affineMul r) ≫ e = e ≫ affineMul (q r) := by
  dsimp only
  let j := Spec.map (CommRingCat.ofHom q)
  let π := SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom
  let e := pullbackUnitMap j
  let a := Scheme.Modules.pullbackPushforwardAdjunction j
  have he : a.homEquiv _ _ e = π := pullbackUnitMap_adj j
  change (Scheme.Modules.pullback j).map (affineMul r) ≫ e = e ≫ affineMul (q r)
  apply (a.homEquiv _ _).injective
  have hl := a.homEquiv_naturality_left (affineMul r) e
  have hr := a.homEquiv_naturality_right e (affineMul (q r))
  refine hl.trans (Eq.trans ?_ hr.symm)
  change affineMul r ≫ a.homEquiv _ _ e = a.homEquiv _ _ e ≫
    (Scheme.Modules.pushforward j).map (affineMul (q r))
  erw [he]
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  obtain ⟨U, rfl⟩ := Opposite.op_surjective U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  let V := (Opens.map j.base).obj U
  change j.app U ((affineMul r).val.app (op U) s) =
    (affineMul (q r)).val.app (op V) (j.app U s)
  erw [affineMul_app, affineMul_app, (j.app U).hom.map_mul, app_restrict_spec]

private abbrev axesQuot (k : Type u) [Field k] : plane k →+* axes k :=
  Ideal.Quotient.mk (axisIdeal k)

private abbrev pushedAxisUnit (k : Type u) [Field k] : (ambient k).Modules :=
  (Scheme.Modules.pushforward (incB k)).obj (unitModule (divisorB k))

private abbrev axisStalkAlgebra (k : Type u) [Field k] :
    Algebra (axes k) ((divisorB k).presheaf.stalk (pointB k)) :=
  StructureSheaf.stalkAlgebra (CommRingCat.of (axes k)) (pointB k)

private def axisStalkAlgIso (k : Type u) [Field k] :
    letI := axisStalkAlgebra k
    (divisorB k).presheaf.stalk (pointB k) ≃ₐ[axes k] axisLocal k := by
  letI := axisStalkAlgebra k
  letI : IsLocalization (originIdeal k).primeCompl ((divisorB k).presheaf.stalk (pointB k)) :=
    StructureSheaf.IsLocalization.to_stalk (CommRingCat.of (axes k)) (pointB k)
  exact IsLocalization.algEquiv (originIdeal k).primeCompl _ _

private abbrev axisStalkRing (k : Type u) [Field k] :
    (divisorB k).presheaf.stalk (pointB k) ≃+* axisLocal k := by
  letI : Algebra (axes k) ((divisorB k).presheaf.stalk (pointB k)) := axisStalkAlgebra k
  exact (axisStalkAlgIso k).toRingEquiv

private def axisStalkAdd (k : Type u) [Field k] :
    abStalk (pushedAxisUnit k) (pointX k) →+ axisLocal k :=
  (axisStalkRing k).toRingHom.toAddMonoidHom.comp
    ((TopCat.Presheaf.stalkPushforward Ab (incB k).base
      (unitModule (divisorB k)).presheaf (pointB k)) ≫ (unitStalkIso _ _).hom).hom

private lemma axisStalkAdd_germ (k : Type u) [Field k] (U : (ambient k).Opens)
    (ho : pointX k ∈ U) (s : Γ(divisorB k, (Opens.map (incB k).base).obj U)) :
    axisStalkAdd k (TopCat.Presheaf.germ (pushedAxisUnit k).presheaf U (pointX k) ho s) =
      axisStalkRing k ((divisorB k).presheaf.germ ((Opens.map (incB k).base).obj U)
        (pointB k) ho s) := by
  let F := (unitModule (divisorB k)).presheaf
  let p := F.stalkPushforward Ab (incB k).base (pointB k)
  have h := ConcreteCategory.congr_hom
    (TopCat.Presheaf.stalkPushforward_germ Ab (incB k).base F U (pointB k) ho) s
  change p (TopCat.Presheaf.germ (pushedAxisUnit k).presheaf U (pointX k) ho s) =
    F.germ ((Opens.map (incB k).base).obj U) (pointB k) ho s at h
  change axisStalkRing k ((unitStalkIso _ _).hom
    (p (TopCat.Presheaf.germ (pushedAxisUnit k).presheaf U (pointX k) ho s))) = _
  rw [h]
  exact congrArg (axisStalkRing k)
    (unitStalkIso_germ (pointB k) ((Opens.map (incB k).base).obj U) ho s)

private lemma axisStalkRing_global (k : Type u) [Field k] (a : axes k) :
    axisStalkRing k (globalGerm (pointB k) ((Scheme.ΓSpecIso (CommRingCat.of (axes k))).inv a)) =
      algebraMap (axes k) (axisLocal k) a := by
  letI : Algebra (axes k) ((divisorB k).presheaf.stalk (pointB k)) := axisStalkAlgebra k
  change (axisStalkAlgIso k) (algebraMap (axes k) ((divisorB k).presheaf.stalk (pointB k)) a) = _
  exact (axisStalkAlgIso k).commutes a

set_option maxHeartbeats 750000 in
private def axisStalkLinear (k : Type u) [Field k] :
    (stalkAtOrigin k).obj (pushedAxisUnit k) →ₗ[plane k] axisLocal k where
  __ := axisStalkAdd k
  map_smul' r t := by
    let N := pushedAxisUnit k
    change abStalk N (pointX k) at t
    obtain ⟨U, ho, s, rfl⟩ := N.presheaf.exists_germ_eq t
    let α := (Scheme.ΓSpecIso (CommRingCat.of (plane k))).inv.hom
    let V := (Opens.map (incB k).base).obj U
    let g := (divisorB k).presheaf.germ V (pointB k) ho
    change Γ(divisorB k, V) at s
    change axisStalkAdd k (globalGerm (pointX k) (α r) •
      TopCat.Presheaf.germ (underlyingM N).presheaf U (pointX k) ho s) = _
    let f := axisStalkAdd k
    let t : Γ(divisorB k, V) := (incB k).app U (restr U (α r))
    have hm : f (globalGerm (pointX k) (α r) •
        TopCat.Presheaf.germ (underlyingM N).presheaf U (pointX k) ho s) =
        f (TopCat.Presheaf.germ (underlyingM N).presheaf U (pointX k) ho (t * s)) :=
      congrArg f (germ_smul_global α (pointX k) N U ho r s).symm
    have ha : f (TopCat.Presheaf.germ (underlyingM N).presheaf U (pointX k) ho (t * s)) =
        axisStalkRing k (g (t * s)) := axisStalkAdd_germ k U ho (t * s)
    have hb : f (TopCat.Presheaf.germ (underlyingM N).presheaf U (pointX k) ho s) =
        axisStalkRing k (g s) := axisStalkAdd_germ k U ho s
    refine hm.trans (ha.trans (Eq.trans ?_ (congrArg (r • ·) hb).symm))
    change axisStalkRing k (g ((incB k).app U (restr U (α r)) * s)) =
      r • axisStalkRing k (g s)
    have hq := app_restrict_spec (axesQuot k) r U
    change (incB k).app U (restr U (α r)) =
      restr V ((Scheme.ΓSpecIso (CommRingCat.of (axes k))).inv (axesQuot k r)) at hq
    let a : Γ(divisorB k, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of (axes k))).inv (axesQuot k r)
    have hg : g (restr V a) = globalGerm (pointB k) a :=
      (divisorB k).presheaf.germ_res_apply (homOfLE (le_top : V ≤ ⊤)) (pointB k) ho a
    have ht : axisStalkRing k (g t) = algebraMap (plane k) (axisLocal k) r :=
      (congrArg (fun b => axisStalkRing k (g b)) hq).trans
        ((congrArg (axisStalkRing k) hg).trans (axisStalkRing_global k (axesQuot k r)))
    change axisStalkRing k (g (t * s)) = r • axisStalkRing k (g s)
    calc
      _ = axisStalkRing k (g t * g s) := congrArg (axisStalkRing k) (g.hom.map_mul t s)
      _ = axisStalkRing k (g t) * axisStalkRing k (g s) := map_mul _ _ _
      _ = _ := congrArg (· * axisStalkRing k (g s)) ht
      _ = _ := (Algebra.smul_def r (axisStalkRing k (g s))).symm

private lemma moduleStalk_map_germ {R : Type u} [CommRing R] {X : Scheme.{u}}
    (α : R →+* Γ(X, ⊤)) (o : X) {M N : X.Modules} (f : M ⟶ N)
    (U : X.Opens) (ho : o ∈ U) (s : M.val.obj (op U)) :
    (moduleStalk α o).map f (TopCat.Presheaf.germ M.presheaf U o ho s) =
      TopCat.Presheaf.germ N.presheaf U o ho (f.val.app (op U) s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U o ho ((Scheme.Modules.toPresheaf X).map f) s

private lemma axisStalkLinear_map_mul (k : Type u) [Field k] (r : plane k)
    (t : (stalkAtOrigin k).obj (pushedAxisUnit k)) :
    axisStalkLinear k ((stalkAtOrigin k).map ((Scheme.Modules.pushforward (incB k)).map
      (affineMul (axesQuot k r))) t) = algebraMap (plane k) (axisLocal k) r * axisStalkLinear k t := by
  suffices h : (stalkAtOrigin k).map ((Scheme.Modules.pushforward (incB k)).map
      (affineMul (axesQuot k r))) t = r • t by
    rw [h, map_smul, Algebra.smul_def]
  let α := (Scheme.ΓSpecIso (CommRingCat.of (plane k))).inv.hom
  let N := pushedAxisUnit k
  change abStalk N (pointX k) at t
  obtain ⟨U, ho, s, rfl⟩ := N.presheaf.exists_germ_eq t
  erw [moduleStalk_map_germ α (pointX k)]
  change _ = globalGerm (pointX k) (α r) •
    TopCat.Presheaf.germ (underlyingM N).presheaf U (pointX k) ho s
  erw [← germ_smul_global α (pointX k) N U ho r s]
  congr 1
  let V := (Opens.map (incB k).base).obj U
  change Γ(divisorB k, V) at s
  change (affineMul (axesQuot k r)).val.app (op V) s = (incB k).app U (restr U (α r)) * s
  rw [affineMul_app]
  exact congrArg (fun a : Γ(divisorB k, V) => a * s) (app_restrict_spec (axesQuot k) r U).symm

private structure TensorStalkData (k : Type u) [Field k]
    (C : CochainComplex (ModuleCat.{u} (plane k)) ℤ) where
  c₀ : C.X 0 →ₗ[plane k] axisLocal k
  c₁ : C.X (-1) →ₗ[plane k] axisLocal k
  differential : ∀ t, c₀ (C.d (-1) 0 t) =
    (algebraMap (plane k) (axisLocal k) (coordX k))^2 * c₁ t
  vanishing : ∀ t : C.X (-2), c₁ (C.d (-2) (-1) t) = 0
  cycle : C.cycles 0
  cycle_value : c₀ (C.iCycles 0 cycle) = 1

private lemma axisUnitPullback_cycle (k : Type u) [Field k] :
    let j := incB k
    let G := stalkAtOrigin k
    let a := Scheme.Modules.pullbackPushforwardAdjunction j
    let e := pullbackUnitMap j
    ∃ z : G.obj ((Scheme.Modules.pushforward j).obj ((Scheme.Modules.pullback j).obj
      (unitModule (ambient k)))),
      axisStalkLinear k (G.map ((Scheme.Modules.pushforward j).map e) z) = 1 := by
  dsimp only
  let j := incB k
  let G := stalkAtOrigin k
  let a := Scheme.Modules.pullbackPushforwardAdjunction j
  let e := pullbackUnitMap j
  let π := SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom
  let t : G.obj (unitModule (ambient k)) :=
    (unitModule (ambient k)).presheaf.germ ⊤ (pointX k) (by simp) (1 : Γ(ambient k, ⊤))
  refine ⟨G.map (a.unit.app (unitModule (ambient k))) t, ?_⟩
  have h : a.unit.app (unitModule (ambient k)) ≫ (Scheme.Modules.pushforward j).map e = π :=
    (a.homEquiv_unit (unitModule (ambient k)) (unitModule (divisorB k)) e).symm.trans
      (pullbackUnitMap_adj j)
  change axisStalkLinear k ((G.map (a.unit.app (unitModule (ambient k))) ≫
    G.map ((Scheme.Modules.pushforward j).map e)) t) = 1
  erw [← G.map_comp, h]
  dsimp only [t, G, stalkAtOrigin]
  erw [moduleStalk_map_germ]
  change axisStalkAdd k ((pushedAxisUnit k).presheaf.germ ⊤ (pointX k) (by simp)
    (j.appTop (1 : Γ(ambient k, ⊤)))) = 1
  erw [map_one, axisStalkAdd_germ, map_one, map_one]

set_option maxHeartbeats 2000000 in
private def tensorStalkData (k : Type u) [Field k] :
    TensorStalkData k (stalkComplex k (tensorRepresentative (incB k) (affineResolution k))) := by
  let j := incB k
  let P := Scheme.Modules.pullback j
  let H := Scheme.Modules.pushforward j ⋙ stalkAtOrigin k
  let F := P ⋙ H
  let d := affineMul (coordX k ^ 2)
  let M := twoTerm d
  let C := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M
  let e := pullbackUnitMap j
  let m := H.map e
  let u₀ : C.X 0 ≅ F.obj (unitModule (ambient k)) := F.mapIso (twoTermX₁ d)
  let u₁ : C.X (-1) ≅ F.obj (unitModule (ambient k)) := F.mapIso (twoTermX₀ d)
  let c₀ := (axisStalkLinear k).comp (u₀.hom ≫ m).hom
  let c₁ := (axisStalkLinear k).comp (u₁.hom ≫ m).hom
  have hm : F.map d ≫ m = m ≫ H.map (affineMul (axesQuot k (coordX k ^ 2))) := by
    change H.map (P.map d) ≫ H.map e = H.map e ≫ H.map (affineMul _)
    erw [← H.map_comp, ← H.map_comp]
    exact congrArg H.map (pullback_affineMul (axesQuot k) (coordX k ^ 2))
  have hd : C.d (-1) 0 ≫ u₀.hom ≫ m =
      u₁.hom ≫ m ≫ H.map (affineMul (axesQuot k (coordX k ^ 2))) := by
    change F.map (M.d (-1) 0) ≫ _ = _
    have hh : F.map (M.d (-1) 0) = u₁.hom ≫ F.map d ≫ u₀.inv :=
      (congrArg F.map (twoTermD d)).trans
        ((F.map_comp (twoTermX₀ d).hom (d ≫ (twoTermX₁ d).inv)).trans
          (congrArg (u₁.hom ≫ ·) (F.map_comp d (twoTermX₁ d).inv)))
    calc
      _ = (u₁.hom ≫ F.map d ≫ u₀.inv) ≫ u₀.hom ≫ m :=
        congrArg (· ≫ u₀.hom ≫ m) hh
      _ = u₁.hom ≫ F.map d ≫ m := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
      _ = _ := congrArg (u₁.hom ≫ ·) hm
  have hzero : C.d (-2) (-1) = 0 := by
    change F.map (M.d (-2) (-1)) = 0
    erw [double_d_eq_zero₀ d negOneRel _ _ (by decide)]
    exact F.map_zero _ _
  have hzero' : C.d 0 1 = 0 := by
    change F.map (M.d 0 1) = 0
    erw [double_d_eq_zero₀ d negOneRel _ _ (by decide)]
    exact F.map_zero _ _
  let i := C.iCyclesIso 0 1 (by simp) hzero'
  let z := (axisUnitPullback_cycle k).choose
  have hz := (axisUnitPullback_cycle k).choose_spec
  change axisStalkLinear k (m z) = 1 at hz
  let w : C.cycles 0 := i.inv (u₀.inv z)
  change TensorStalkData k C
  refine ⟨c₀, c₁, ?_, ?_, w, ?_⟩
  · intro t
    change axisStalkLinear k ((C.d (-1) 0 ≫ u₀.hom ≫ m) t) = _
    rw [hd]
    change axisStalkLinear k (H.map (affineMul (axesQuot k (coordX k ^ 2))) (m (u₁.hom t))) =
      _ * axisStalkLinear k (m (u₁.hom t))
    exact (axisStalkLinear_map_mul k (coordX k ^ 2) (m (u₁.hom t))).trans
      (congrArg (· * axisStalkLinear k (m (u₁.hom t))) (map_pow _ _ _))
  · intro t
    rw [hzero]
    change c₁ 0 = 0
    exact map_zero c₁
  · have hi : i.inv ≫ C.iCycles 0 = 𝟙 (C.X 0) := i.inv_hom_id
    have hw : C.iCycles 0 w = u₀.inv z :=
      ConcreteCategory.congr_hom hi (u₀.inv z)
    have hu : u₀.hom (u₀.inv z) = z := ConcreteCategory.congr_hom u₀.inv_hom_id z
    change axisStalkLinear k (m (u₀.hom (C.iCycles 0 w))) = 1
    exact (congrArg (fun t : C.X 0 => axisStalkLinear k (m (u₀.hom t))) hw).trans
      ((congrArg (fun t : F.obj (unitModule (ambient k)) => axisStalkLinear k (m t)) hu).trans hz)

private lemma intersection_annihilates (k : Type u) [Field k]
    (K : Cochains (pullback (incA k) (incB k))) :
    let j := pullback.fst (incA k) (incB k) ≫ incA k
    let L := stalkComplex k (pushComplex j K)
    (∀ t : L.X 0, coordX k ^ 2 • t = 0) ∧
      (∀ t : L.X 0, (coordX k * coordY k) • t = 0) := by
  dsimp only
  constructor <;> intro t
  · apply push_stalk_smul_zero
    rw [Scheme.Hom.comp_appTop]
    change (pullback.fst (incA k) (incB k)).appTop
      ((incA k).appTop ((Scheme.ΓSpecIso (CommRingCat.of (plane k))).inv (coordX k ^ 2))) = 0
    rw [appTop_quotient_zero _ _ (Ideal.subset_span (Set.mem_singleton _)), map_zero]
  · apply push_stalk_smul_zero
    rw [show pullback.fst (incA k) (incB k) ≫ incA k =
      pullback.snd (incA k) (incB k) ≫ incB k from pullback.condition]
    rw [Scheme.Hom.comp_appTop]
    change (pullback.snd (incA k) (incB k)).appTop
      ((incB k).appTop ((Scheme.ΓSpecIso (CommRingCat.of (plane k))).inv
        (coordX k * coordY k))) = 0
    rw [appTop_quotient_zero _ _ (Ideal.subset_span (Set.mem_singleton _)), map_zero]

set_option maxHeartbeats 350000 in
private lemma axes_obstruction (k : Type u) [Field k]
    (C L : CochainComplex (ModuleCat.{u} (plane k)) ℤ)
    (T : TensorStalkData k C)
    (ha : ∀ t : L.X 0, coordX k ^ 2 • t = 0)
    (hb : ∀ t : L.X 0, (coordX k * coordY k) • t = 0)
    [HasDerivedCategory (ModuleCat.{u} (plane k))]
    (de : DerivedCategory.Q.obj C ≅ DerivedCategory.Q.obj L) : False := by
  have hc (s : axisLocal k) : lineResidue k (localLineMap k 0 s) =
      lineResidue k (localLineMap k 1 s) :=
    DFunLike.congr_fun (localLineResidue k) s
  let h := @homology_obstruction (plane k) (inferInstanceAs (CommRing (plane k)))
    (axisLocal k) (lineLocal k) (lineLocal k) k
    (inferInstanceAs (CommRing (axisLocal k))) (inferInstanceAs (Algebra (plane k) (axisLocal k)))
    (inferInstanceAs (CommRing (lineLocal k))) (inferInstanceAs (IsDomain (lineLocal k)))
    (inferInstanceAs (CommRing (lineLocal k))) (inferInstanceAs (IsDomain (lineLocal k)))
    (inferInstanceAs (CommRing k)) (inferInstanceAs (Nontrivial k))
  let h := h (localLineMap k 0) (localLineMap k 1) (lineResidue k) (lineResidue k)
  let h := h hc (coordX k) (coordY k) (localLine_nonzero k 0) (localLine_nonzero k 1)
    (localLine_zero k) (residue_coordX k)
  exact h C L T.c₀ T.c₁ T.differential T.vanishing T.cycle T.cycle_value ha hb ⟨de⟩

private lemma counterexample (k : Type u) [Field k]
    (K : Cochains (pullback (incA k) (incB k)))
    (hK : IsomorphicInDerivedCategory (tensorRepresentative (incB k) (affineResolution k))
      (pushComplex (pullback.fst (incA k) (incB k) ≫ incA k) K)) : False := by
  let U := tensorRepresentative (incB k) (affineResolution k)
  let V := pushComplex (pullback.fst (incA k) (incB k) ≫ incA k) K
  let C := stalkComplex k U
  let L := stalkComplex k V
  letI := HasDerivedCategory.standard (ambient k).Modules
  letI := HasDerivedCategory.standard (ModuleCat (plane k))
  obtain ⟨e⟩ := hK
  have de : DerivedCategory.Q.obj C ≅ DerivedCategory.Q.obj L :=
    stalkDerivedIso (Scheme.ΓSpecIso (CommRingCat.of (plane k))).inv.hom (pointX k) e
  have ⟨ha, hb⟩ := intersection_annihilates k K
  let T : TensorStalkData k C := tensorStalkData k
  exact axes_obstruction k C L T ha hb de

set_option maxHeartbeats 150000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_80039.main) := by
  intro h
  let k := counterField
  have h := @h k
  let p : ambient k ⟶ Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k (plane k)))
  letI : Smooth p := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    change (algebraMap k (plane k)).Smooth
    exact RingHom.smooth_algebraMap.mpr
      ⟨inferInstanceAs (Algebra.FormallySmooth k (MvPolynomial (Fin 2) k)),
        inferInstanceAs (Algebra.FinitePresentation k (MvPolynomial (Fin 2) k))⟩
  haveI : IsIntegral (ambient k) := inferInstance
  letI : IsClosedImmersion (incA k) :=
    IsClosedImmersion.spec_of_quotient_mk (R := CommRingCat.of (plane k)) (thickIdeal k)
  letI : IsClosedImmersion (incB k) :=
    IsClosedImmersion.spec_of_quotient_mk (R := CommRingCat.of (plane k)) (axisIdeal k)
  obtain ⟨K, _, hK⟩ := h (ambient k) (divisorA k) (divisorB k) p (incA k) (incB k)
    (affineResolution k)
  exact counterexample k K hK

end
