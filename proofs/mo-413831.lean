import OMAStatements.S_mo_413831

/-
Crux. Realize the following data on the product with the projective line of
the smooth completion of y² = x⁶ − x. Here Chart is the quadratic algebra
over ℂ[z][x] with y² = x⁶ − x, and chartX is its element x. The Higgs bundle is O ⊕ O, with
off-diagonal entries xω and ω, where ω = dx/(2y).
On the x-chart use the vector field sending x to 2y and y to 6x⁵ − 1.

    ∃ (X : Scheme) (hX : IsIntegral X) (f : X ⟶ ComplexPoint) (_ : Smooth f),
      letI : IsIntegral X := hX
      IsComplexProjective f ∧ 2 ≤ topologicalKrullDim X ∧
        ∃ (E : ModuleSheaf X) (_ : E.IsFinitePresentation) (_ : E.IsLocallyFree)
          (F : RankTwoFrame E) (a b : Contraction f),
          (∀ (U : X.Opens) (D₁ D₂ : VectorField f U),
            a.eval U D₁ * b.eval U D₂ = a.eval U D₂ * b.eval U D₁) ∧
          sheafRank E = 2 ∧
          ∃ (U : X.Opens) (hx : genericPoint X ∈ U) (D : VectorField f U)
            (_ : IsAffineOpen U) (e : Functions U ≃+* Chart),
            a.eval U D = e.symm chartX ∧ b.eval U D = 1
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace
open OMA.S_mo_413831
open Polynomial
open scoped nonZeroDivisors

namespace OMA

noncomputable section

private abbrev StalkAt {X : Scheme} (E : ModuleSheaf X) (x : X) :=
  TopCat.Presheaf.stalk E.val.presheaf x

local instance {X : Scheme} (E : ModuleSheaf X) (x : X) :
    Module (X.presheaf.stalk x) (StalkAt E x) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := X.presheaf) E.val x

private abbrev mgerm {X : Scheme} (E : ModuleSheaf X) (U : X.Opens) {x : X}
    (hx : x ∈ U) := TopCat.Presheaf.germ E.val.presheaf U x hx

private def stalkLinear {X : Scheme} {E Q : ModuleSheaf X} (q : E ⟶ Q) (x : X) :
    StalkAt E x →ₗ[X.presheaf.stalk x] StalkAt Q x where
  toFun := (TopCat.Presheaf.stalkFunctor Ab x).map
    ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map q.val)
  map_add' := map_add _
  map_smul' r m := by
    obtain ⟨U, hxU, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf r
    obtain ⟨V, hVU, hxV, s, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq E.val.presheaf m hxU
    let g : E.val.presheaf ⟶ Q.val.presheaf :=
      (PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map q.val
    let F := TopCat.Presheaf.stalkFunctor Ab x
    let g' : StalkAt E x → StalkAt Q x := F.map g
    change g' (X.presheaf.germ U x hxU a • mgerm E V hxV s) =
      X.presheaf.germ U x hxU a • g' (mgerm E V hxV s)
    rw [← TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hVU) x hxV a]
    erw [← PresheafOfModules.germ_smul (R := X.presheaf) E.val x V hxV _ s]
    have hg (m : Sections E V) :
        g' (mgerm E V hxV m) = mgerm Q V hxV (q.val.app (op V) m) :=
      TopCat.Presheaf.stalkFunctor_map_germ_apply V x hxV g m
    erw [hg, hg, map_smul, PresheafOfModules.germ_smul (R := X.presheaf) Q.val x V hxV]
    rfl

private lemma stalkLinear_germ {X : Scheme} {E Q : ModuleSheaf X} (q : E ⟶ Q)
    {x : X} {U : X.Opens} (hx : x ∈ U) (s : Sections E U) :
    stalkLinear q x (mgerm E U hx s) = mgerm Q U hx (q.val.app (op U) s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx
    ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map q.val) s

private lemma germ_act_eq {X : Scheme} {f : X ⟶ ComplexPoint} {E : ModuleSheaf X}
    (φ : HiggsField f E) {x : X} {U V W : X.Opens} (D : VectorField f U)
    (vU : V ≤ U) (wU : W ≤ U) (hxV : x ∈ V) (hxW : x ∈ W)
    (s : Sections E V) (t : Sections E W)
    (h : mgerm E V hxV s = mgerm E W hxW t) :
    mgerm E V hxV (φ.act V (D.restrict vU) s) =
      mgerm E W hxW (φ.act W (D.restrict wU) t) := by
  obtain ⟨Z, hxZ, i, j, hij⟩ := TopCat.Presheaf.germ_eq E.val.presheaf x hxV hxW s t h
  apply TopCat.Presheaf.germ_ext E.val.presheaf Z hxZ i j
  change E.val.map i.op (φ.act V (D.restrict vU) s) =
    E.val.map j.op (φ.act W (D.restrict wU) t)
  change E.val.map i.op s = E.val.map j.op t at hij
  rw [show i = homOfLE i.le from Subsingleton.elim _ _,
    show j = homOfLE j.le from Subsingleton.elim _ _, φ.naturality, φ.naturality]
  rw [← show i = homOfLE i.le from Subsingleton.elim _ _,
    ← show j = homOfLE j.le from Subsingleton.elim _ _, hij]
  rfl

private def actGerm {X : Scheme} {f : X ⟶ ComplexPoint} {E : ModuleSheaf X}
    (φ : HiggsField f E) {x : X} {U : X.Opens} (hxU : x ∈ U)
    (D : VectorField f U) (m : StalkAt E x) : StalkAt E x :=
  let h := TopCat.Presheaf.exists_le_germ_eq E.val.presheaf m hxU
  let V := h.choose
  let vU := h.choose_spec.1
  let hxV := h.choose_spec.2.choose
  let s := h.choose_spec.2.choose_spec.choose
  mgerm E V hxV (φ.act V (D.restrict vU) s)

private lemma actGerm_germ {X : Scheme} {f : X ⟶ ComplexPoint} {E : ModuleSheaf X}
    (φ : HiggsField f E) {x : X} {U V : X.Opens} (hxU : x ∈ U)
    (D : VectorField f U) (vU : V ≤ U) (hxV : x ∈ V) (s : Sections E V) :
    actGerm φ hxU D (mgerm E V hxV s) = mgerm E V hxV (φ.act V (D.restrict vU) s) := by
  unfold actGerm
  exact germ_act_eq φ D _ vU _ hxV _ s
    (TopCat.Presheaf.exists_le_germ_eq E.val.presheaf (mgerm E V hxV s) hxU).choose_spec.2.choose_spec.choose_spec

private lemma actGerm_smul {X : Scheme} {f : X ⟶ ComplexPoint} {E : ModuleSheaf X}
    (φ : HiggsField f E) {x : X} {U : X.Opens} (hxU : x ∈ U)
    (D : VectorField f U) (a : X.presheaf.stalk x) (m : StalkAt E x) :
    actGerm φ hxU D (a • m) = a • actGerm φ hxU D m := by
  obtain ⟨V, vU, hxV, r, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq X.presheaf a hxU
  obtain ⟨W, wV, hxW, s, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq E.val.presheaf m hxV
  rw [← TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE wV) x hxW r]
  erw [← PresheafOfModules.germ_smul (R := X.presheaf) E.val x W hxW _ s]
  let t : Sections E W := @HSMul.hSMul (Functions W) (Sections E W) (Sections E W)
    inferInstance (X.presheaf.map (homOfLE wV).op r) s
  erw [actGerm_germ φ hxU D (wV.trans vU) hxW t,
    actGerm_germ φ hxU D (wV.trans vU) hxW s]
  dsimp only [t]
  erw [map_smul, PresheafOfModules.germ_smul (R := X.presheaf) E.val x W hxW]
  rfl

private lemma actGerm_square {X : Scheme} {f : X ⟶ ComplexPoint} {E : ModuleSheaf X}
    (φ : HiggsField f E) {x : X} {U : X.Opens} (hxU : x ∈ U)
    (D : VectorField f U) (b : Functions U)
    (h : ∀ (V : X.Opens) (vU : V ≤ U) (s : Sections E V),
      φ.act V (D.restrict vU) (φ.act V (D.restrict vU) s) =
        X.presheaf.map (homOfLE vU).op b • s) (m : StalkAt E x) :
    actGerm φ hxU D (actGerm φ hxU D m) = X.presheaf.germ U x hxU b • m := by
  obtain ⟨V, vU, hxV, s, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq E.val.presheaf m hxU
  erw [actGerm_germ φ hxU D vU hxV s,
    actGerm_germ φ hxU D vU hxV (φ.act V (D.restrict vU) s), h V vU s,
    PresheafOfModules.germ_smul (R := X.presheaf) E.val x V hxV,
    TopCat.Presheaf.germ_res_apply]
  rfl

private lemma actGerm_invariant {X : Scheme} {f : X ⟶ ComplexPoint} {E Q : ModuleSheaf X}
    (φ : HiggsField f E) (q : E ⟶ Q) (hq : HasInvariantKernel φ q)
    {x : X} {U : X.Opens} (hxU : x ∈ U) (D : VectorField f U)
    (m : StalkAt E x) (hm : stalkLinear q x m = 0) :
    stalkLinear q x (actGerm φ hxU D m) = 0 := by
  obtain ⟨V, vU, hxV, s, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq E.val.presheaf m hxU
  have hz : mgerm Q V hxV (0 : Sections Q V) = 0 :=
    (AddCommGrpCat.Hom.hom (mgerm Q V hxV)).map_zero
  erw [stalkLinear_germ q hxV s, ← hz] at hm
  obtain ⟨W, hxW, i, j, he⟩ := TopCat.Presheaf.germ_eq Q.val.presheaf x hxV hxV
    (q.val.app (op V) s : Sections Q V) (0 : Sections Q V) hm
  have hs : q.val.app (op W) (E.val.map i.op s) = 0 := by
    change Q.val.map i.op (q.val.app (op V) s) = Q.val.map j.op 0 at he
    exact (PresheafOfModules.naturality_apply q.val i.op s).trans (he.trans (map_zero _))
  erw [← TopCat.Presheaf.germ_res_apply E.val.presheaf i x hxW s]
  erw [actGerm_germ φ hxU D (i.le.trans vU) hxW (E.val.map i.op s),
    stalkLinear_germ q hxW, hq W _ _ hs]
  exact (AddCommGrpCat.Hom.hom (mgerm Q W hxW)).map_zero

private lemma module_stalk_surjective {X : Scheme} {E Q : ModuleSheaf X}
    (q : E ⟶ Q) [Epi q] (x : X) :
    Function.Surjective ((TopCat.Presheaf.stalkFunctor Ab x).map
      ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map q.val)) := by
  classical
  let R := X.ringCatSheaf
  let S := PresheafOfModules.sheafification (𝟙 R.obj)
  let T := SheafOfModules.toSheaf R
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)
  haveI : PreservesColimitsOfShape WalkingSpan (S ⋙ T) :=
    preservesColimitsOfShape_of_natIso
      (PresheafOfModules.sheafificationCompToSheaf (𝟙 R.obj)).symm
  haveI : PreservesColimitsOfShape WalkingSpan T := by
    constructor
    intro D
    let D' := D ⋙ (SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj))
    let e : D' ⋙ S ≅ D :=
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft D (asIso adj.counit) ≪≫ D.rightUnitor
    haveI : PreservesColimit (D' ⋙ S) T := preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves S (colimit.isColimit D'))
      (isColimitOfPreserves (S ⋙ T) (colimit.isColimit D'))
    exact preservesColimit_of_iso_diagram T e
  let G := TopCat.Sheaf.forget Ab X.carrier ⋙ TopCat.Presheaf.stalkFunctor Ab x
  haveI : PreservesColimits G := (stalkSkyscraperSheafAdjunction (C := Ab) x).leftAdjoint_preservesColimits
  have hT : Epi (T.map q) := CategoryTheory.preserves_epi_of_preservesColimit T q
  exact (AddCommGrpCat.epi_iff_surjective (G.map (T.map q))).mp
    (@CategoryTheory.preserves_epi_of_preservesColimit _ _ _ _ G _ _ (T.map q) inferInstance hT)

private def curvePolynomial (k : Type*) [Field k] : Polynomial k := X ^ 6 - X

private lemma curvePolynomial_ne_zero (k : Type*) [Field k] : curvePolynomial k ≠ 0 := by
  intro h
  have := congrArg (fun p : Polynomial k => p.coeff 1) h
  simpa [curvePolynomial, coeff_X_pow] using this

private lemma curvePolynomial_trailing (k : Type*) [Field k] :
    (curvePolynomial k).natTrailingDegree = 1 := by
  have h : (X ^ 5 - 1 : Polynomial k).coeff 0 ≠ 0 := by simp [coeff_X_pow]
  have h' : (X ^ 5 - 1 : Polynomial k) ≠ 0 := fun e => h (by rw [e, coeff_zero])
  have he : curvePolynomial k = (X ^ 5 - 1) * X := by unfold curvePolynomial; ring
  rw [he, natTrailingDegree_mul h' X_ne_zero, natTrailingDegree_X,
    natTrailingDegree_eq_zero.2 (.inr h), zero_add]

private def curveParameter (k : Type*) [Field k] : RatFunc k :=
  algebraMap (Polynomial k) (RatFunc k) (curvePolynomial k)

private lemma curveParameter_ne_zero (k : Type*) [Field k] : curveParameter k ≠ 0 :=
  RatFunc.algebraMap_ne_zero (curvePolynomial_ne_zero k)

private lemma curveParameter_degree (k : Type*) [Field k] :
    (curveParameter k).intDegree = 6 := by
  rw [curveParameter, RatFunc.intDegree_polynomial, curvePolynomial,
    natDegree_sub_eq_left_of_natDegree_lt (by simp : natDegree (X : Polynomial k) < natDegree (X ^ 6 : Polynomial k))]
  simp

private lemma curveParameter_nonsquare (k : Type*) [Field k] (u : RatFunc k) :
    u ^ 2 ≠ curveParameter k := by
  intro h
  have hu : u ≠ 0 := by
    intro e
    exact curveParameter_ne_zero k (by simpa [e] using h.symm)
  have hnum := RatFunc.num_ne_zero hu
  have hden := u.denom_ne_zero
  have hk : u.num * u.num = curvePolynomial k * (u.denom * u.denom) := by
    rw [← (RatFunc.algebraMap_injective k).eq_iff, map_mul, map_mul, map_mul,
      ← curveParameter, ← h]
    conv_rhs => rw [pow_two]; lhs; rw [← u.num_div_denom, div_mul_div_comm]
    exact (div_mul_cancel₀ _ (mul_ne_zero (RatFunc.algebraMap_ne_zero hden)
      (RatFunc.algebraMap_ne_zero hden))).symm
  have hd := congrArg Polynomial.natTrailingDegree hk
  rw [natTrailingDegree_mul hnum hnum,
    natTrailingDegree_mul (curvePolynomial_ne_zero k) (mul_ne_zero hden hden),
    natTrailingDegree_mul hden hden, curvePolynomial_trailing] at hd
  omega

private theorem curve_coordinate_nonsquare (k : Type*) [Field k] [CharZero k]
    (u : QuadraticAlgebra (RatFunc k) (curveParameter k) 0) :
    u ^ 2 ≠ algebraMap (RatFunc k) _ RatFunc.X := by
  intro h
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  simp only [pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.algebraMap_re] at hre
  simp only [pow_two, QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_im,
    zero_mul, add_zero, mul_comm u.im u.re, ← two_mul, mul_assoc, mul_eq_zero,
    OfNat.ofNat_ne_zero, false_or] at him
  rcases him with hr | hi
  · have hi : u.im ≠ 0 := by
      intro e
      exact RatFunc.X_ne_zero (by simpa [hr, e] using hre.symm)
    have hp := curveParameter_ne_zero k
    have he := congrArg RatFunc.intDegree hre
    rw [hr, zero_mul, zero_add, RatFunc.intDegree_X,
      RatFunc.intDegree_mul (mul_ne_zero hp hi) hi, RatFunc.intDegree_mul hp hi,
      curveParameter_degree] at he
    omega
  · have hr : u.re ≠ 0 := by
      intro e
      exact RatFunc.X_ne_zero (by simpa [hi, e] using hre.symm)
    have he := congrArg RatFunc.intDegree hre
    rw [hi, mul_zero, add_zero, RatFunc.intDegree_X,
      RatFunc.intDegree_mul hr hr] at he
    omega

private abbrev ChartBase := Polynomial (Polynomial ℂ)

private abbrev Chart := QuadraticAlgebra ChartBase
  ((X : ChartBase) ^ 6 - X) 0

private abbrev ModelField := QuadraticAlgebra (RatFunc (RatFunc ℂ))
  (curveParameter (RatFunc ℂ)) 0

private instance : Fact (∀ u : RatFunc (RatFunc ℂ),
    u ^ 2 ≠ curveParameter (RatFunc ℂ) + 0 * u) :=
  ⟨fun u => by simpa using curveParameter_nonsquare (RatFunc ℂ) u⟩

private def chartBaseToRatFunc : ChartBase →+* RatFunc (RatFunc ℂ) :=
  (algebraMap (Polynomial (RatFunc ℂ)) (RatFunc (RatFunc ℂ))).comp
    (Polynomial.mapRingHom (algebraMap (Polynomial ℂ) (RatFunc ℂ)))

private lemma chartBaseToRatFunc_injective : Function.Injective chartBaseToRatFunc :=
  (RatFunc.algebraMap_injective _).comp (Polynomial.map_injective _ (RatFunc.algebraMap_injective _))

private lemma chartBaseToRatFunc_x : chartBaseToRatFunc X = RatFunc.X := by
  change algebraMap (Polynomial (RatFunc ℂ)) (RatFunc (RatFunc ℂ))
    (Polynomial.map (algebraMap (Polynomial ℂ) (RatFunc ℂ)) X) = RatFunc.X
  rw [Polynomial.map_X]
  rfl

private lemma chartBaseToRatFunc_parameter :
    chartBaseToRatFunc (X ^ 6 - X) = curveParameter (RatFunc ℂ) := by
  simp only [map_sub, map_pow, chartBaseToRatFunc_x, curveParameter, curvePolynomial, RatFunc.X]

private def chartToModelField : Chart →+* ModelField where
  toFun a := ⟨chartBaseToRatFunc a.re, chartBaseToRatFunc a.im⟩
  map_one' := by
    apply QuadraticAlgebra.ext
    · exact map_one _
    · exact map_zero _
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp
  map_mul' a b := by
    ext <;> simp [chartBaseToRatFunc_parameter]

private lemma chartToModelField_injective : Function.Injective chartToModelField := by
  intro a b h
  apply QuadraticAlgebra.ext
  · exact chartBaseToRatFunc_injective (congrArg QuadraticAlgebra.re h)
  · exact chartBaseToRatFunc_injective (congrArg QuadraticAlgebra.im h)

private instance : IsDomain Chart :=
  chartToModelField_injective.isDomain chartToModelField

private def chartX : Chart := algebraMap ChartBase Chart X

private lemma chartToModelField_x :
    chartToModelField chartX = algebraMap (RatFunc (RatFunc ℂ)) ModelField RatFunc.X := by
  ext <;> simp [chartToModelField, chartX, chartBaseToRatFunc_x]

private lemma chart_function_field {S : Scheme} [IsIntegral S] {U : S.Opens}
    (hU : IsAffineOpen U) (hx : genericPoint S ∈ U) (e : Γ(S, U) ≃+* Chart) :
    ∃ f : S.functionField →+* ModelField,
      f (S.presheaf.germ U (genericPoint S) hx (e.symm chartX)) =
        algebraMap (RatFunc (RatFunc ℂ)) ModelField RatFunc.X := by
  letI : Nonempty U := ⟨⟨_, hx⟩⟩
  letI : IsFractionRing Γ(S, U) S.functionField :=
    functionField_isFractionRing_of_isAffineOpen S U hU
  let j : Γ(S, U) →+* ModelField := chartToModelField.comp e.toRingHom
  have hj : Function.Injective j := chartToModelField_injective.comp e.injective
  letI : Field ModelField := inferInstanceAs (Field (QuadraticAlgebra (RatFunc (RatFunc ℂ))
    (curveParameter (RatFunc ℂ)) 0))
  let F : S.functionField →+* ModelField :=
    IsFractionRing.lift (A := Γ(S, U)) (K := S.functionField) (L := ModelField) (g := j) hj
  refine ⟨F, ?_⟩
  change F (algebraMap Γ(S, U) S.functionField (e.symm chartX)) = _
  dsimp only [F]
  rw [IsFractionRing.lift_algebraMap]
  exact (congrArg chartToModelField (e.apply_symm_apply chartX)).trans chartToModelField_x

private lemma no_rank_one_quotient {X : Scheme} [IsIntegral X]
    {f : X ⟶ ComplexPoint} {E Q : ModuleSheaf X} (φ : HiggsField f E)
    (q : E ⟶ Q) [Epi q] (hq : HasInvariantKernel φ q)
    (hE : sheafRank E = 2) (hQ : sheafRank Q = 1)
    {U : X.Opens} (hx : genericPoint X ∈ U) (D : VectorField f U)
    (b : Functions U)
    (hb : ∀ a : X.functionField, a ^ 2 ≠ X.presheaf.germ U (genericPoint X) hx b)
    (hsq : ∀ (V : X.Opens) (hVU : V ≤ U) (s : Sections E V),
      φ.act V (D.restrict hVU) (φ.act V (D.restrict hVU) s) =
        X.presheaf.map (homOfLE hVU).op b • s) : False := by
  let x : X := genericPoint X
  let g : StalkAt E x →ₗ[X.functionField] StalkAt Q x := stalkLinear q x
  change Module.finrank X.functionField (StalkAt E x) = 2 at hE
  change Module.finrank X.functionField (StalkAt Q x) = 1 at hQ
  haveI : FiniteDimensional X.functionField (StalkAt E x) :=
    Module.finite_of_finrank_pos (by rw [hE]; omega)
  have hsurj : Function.Surjective g := module_stalk_surjective q x
  have hker : Module.finrank X.functionField g.ker = 1 := by
    have h := g.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, hE, hQ] at h
    omega
  haveI : Nontrivial g.ker := by
    by_contra h
    haveI := not_nontrivial_iff_subsingleton.mp h
    rw [Module.finrank_eq_zero_of_subsingleton] at hker
    omega
  obtain ⟨v, hv⟩ := exists_ne (0 : g.ker)
  let w : g.ker :=
    ⟨actGerm φ hx D v, actGerm_invariant φ q hq hx D v v.property⟩
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp hker w
  have hAct : actGerm φ hx D (v : StalkAt E x) = a • (v : StalkAt E x) :=
    (congrArg Subtype.val ha).symm
  have heq := actGerm_square φ hx D b hsq (v : StalkAt E x)
  nth_rw 1 [hAct] at heq
  rw [actGerm_smul, hAct, smul_smul, ← pow_two] at heq
  have hv' : (v : StalkAt E x) ≠ 0 := fun hv' => hv (Subtype.ext hv')
  exact hb a ((smul_left_injective _ hv') heq)

private structure RankTwoFrame {X : Scheme} (E : ModuleSheaf X) where
  coordinates (U : X.Opens) : Sections E U ≃ₗ[Functions U] (Functions U × Functions U)
  naturality (U V : X.Opens) (k : V ≤ U) (s : Sections E U) :
    coordinates V (E.val.map (homOfLE k).op s) =
      (X.presheaf.map (homOfLE k).op (coordinates U s).1,
        X.presheaf.map (homOfLE k).op (coordinates U s).2)

private structure Contraction {X : Scheme} (f : X ⟶ ComplexPoint) where
  eval (U : X.Opens) (D : VectorField f U) : Functions U
  linear (U : X.Opens) (a : Functions U) (D₁ D₂ D₃ : VectorField f U)
      (h : ∀ (V : X.Opens) (k : V ≤ U) (s : Functions V),
        (D₃.derivation V k).d s =
          X.presheaf.map (homOfLE k).op a * (D₁.derivation V k).d s + (D₂.derivation V k).d s) :
    eval U D₃ = a * eval U D₁ + eval U D₂
  naturality (U V : X.Opens) (k : V ≤ U) (D : VectorField f U) :
    X.presheaf.map (homOfLE k).op (eval U D) = eval V (D.restrict k)

private def offDiagonal {R : Type*} [CommRing R] (a b : R) :
    R × R →ₗ[R] R × R where
  toFun s := (a * s.2, b * s.1)
  map_add' s t := Prod.ext (mul_add _ _ _) (mul_add _ _ _)
  map_smul' c s := Prod.ext
    (by change a * (c * s.2) = c * (a * s.2); ring)
    (by change b * (c * s.1) = c * (b * s.1); ring)

private def companionAction {X : Scheme} {f : X ⟶ ComplexPoint} {E : ModuleSheaf X}
    (F : RankTwoFrame E) (a b : Contraction f) (U : X.Opens) (D : VectorField f U) :
    Sections E U →ₗ[Functions U] Sections E U :=
  (F.coordinates U).symm.toLinearMap.comp
    ((offDiagonal (a.eval U D) (b.eval U D)).comp (F.coordinates U).toLinearMap)

private lemma companion_coordinates {X : Scheme} {f : X ⟶ ComplexPoint} {E : ModuleSheaf X}
    (F : RankTwoFrame E) (a b : Contraction f) (U : X.Opens) (D : VectorField f U)
    (s : Sections E U) :
    F.coordinates U (companionAction F a b U D s) =
      (a.eval U D * (F.coordinates U s).2, b.eval U D * (F.coordinates U s).1) :=
  (F.coordinates U).apply_symm_apply _

private def companionHiggs {X : Scheme} {f : X ⟶ ComplexPoint} {E : ModuleSheaf X}
    (F : RankTwoFrame E) (a b : Contraction f)
    (h : ∀ (U : X.Opens) (D₁ D₂ : VectorField f U),
      a.eval U D₁ * b.eval U D₂ = a.eval U D₂ * b.eval U D₁) : HiggsField f E where
  act := companionAction F a b
  linear U c D₁ D₂ D₃ hD := by
    ext s : 1
    apply (F.coordinates U).injective
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_smul, map_add,
      companion_coordinates, a.linear U c D₁ D₂ D₃ hD, b.linear U c D₁ D₂ D₃ hD]
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> ring
  naturality U V k D s := by
    apply (F.coordinates V).injective
    rw [F.naturality U V k (companionAction F a b U D s), companion_coordinates]
    erw [companion_coordinates F a b V (D.restrict k) (E.val.map (homOfLE k).op s),
      F.naturality U V k s]
    dsimp only
    simp only [map_mul, a.naturality, b.naturality]
  integrable U D₁ D₂ s := by
    apply (F.coordinates U).injective
    simp only [companion_coordinates]
    apply Prod.ext
    · dsimp only
      linear_combination (F.coordinates U s).1 * h U D₁ D₂
    · dsimp only
      linear_combination -(F.coordinates U s).2 * h U D₁ D₂

private lemma companion_square {X : Scheme} {f : X ⟶ ComplexPoint} {E : ModuleSheaf X}
    (F : RankTwoFrame E) (a b : Contraction f)
    (h : ∀ (U : X.Opens) (D₁ D₂ : VectorField f U),
      a.eval U D₁ * b.eval U D₂ = a.eval U D₂ * b.eval U D₁)
    (U : X.Opens) (D : VectorField f U) (s : Sections E U) :
    let T := (companionHiggs F a b h).act U D
    T (T s) = (a.eval U D * b.eval U D) • s := by
  apply (F.coordinates U).injective
  change F.coordinates U (companionAction F a b U D (companionAction F a b U D s)) = _
  simp only [companion_coordinates, map_smul]
  apply Prod.ext <;>
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

private abbrev freeTwo (X : Scheme) : ModuleSheaf X :=
  SheafOfModules.free (R := X.ringCatSheaf) (Fin 2)

set_option maxHeartbeats 400000 in
private def freeTwoFrame (X : Scheme) : RankTwoFrame (freeTwo X) := by
  let L := SheafOfModules.unit X.ringCatSheaf
  let G : Fin 2 → ModuleSheaf X := fun _ => L
  letI : HasFiniteBiproducts (ModuleSheaf X) := HasFiniteBiproducts.of_hasFiniteProducts
  let e : freeTwo X ≅ ⨁ G := (biproduct.isoCoproduct G).symm
  let p : freeTwo X ⟶ L := e.hom ≫ biproduct.π G 0
  let q : freeTwo X ⟶ L := e.hom ≫ biproduct.π G 1
  let i : L ⟶ freeTwo X := biproduct.ι G 0 ≫ e.inv
  let j : L ⟶ freeTwo X := biproduct.ι G 1 ≫ e.inv
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hip : i ≫ p = 𝟙 L := by simp [i, p, G]
  have hjp : j ≫ p = 0 := by simp [j, p, biproduct.ι_π_ne G h10]
  have hiq : i ≫ q = 0 := by simp [i, q, biproduct.ι_π_ne G h01]
  have hjq : j ≫ q = 𝟙 L := by simp [j, q, G]
  have htot : p ≫ i + q ≫ j = 𝟙 (freeTwo X) := by
    simpa only [Fin.sum_univ_two, Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      Category.id_comp, Iso.hom_inv_id, p, q, i, j] using
      congrArg (fun a => e.hom ≫ a ≫ e.inv) (biproduct.total (f := G))
  have eval (U : X.Opens) (s : Sections (freeTwo X) U) :
      i.val.app (op U) (p.val.app (op U) s) +
        j.val.app (op U) (q.val.app (op U) s) = s := by
    have h := congrArg (fun a : freeTwo X ⟶ freeTwo X => a.val.app (op U) s) htot
    exact h
  have comp (U : X.Opens) (a b : Functions U) :
      (p.val.app (op U) (i.val.app (op U) a + j.val.app (op U) b),
        q.val.app (op U) (i.val.app (op U) a + j.val.app (op U) b)) = (a, b) := by
    apply Prod.ext
    · simp only [map_add, Prod.fst]
      rw [show p.val.app (op U) (i.val.app (op U) a) = a from
        congrArg (fun t : L ⟶ L => t.val.app (op U) a) hip,
        show p.val.app (op U) (j.val.app (op U) b) = 0 from
        congrArg (fun t : L ⟶ L => t.val.app (op U) b) hjp]
      exact add_zero a
    · simp only [map_add, Prod.snd]
      rw [show q.val.app (op U) (i.val.app (op U) a) = 0 from
        congrArg (fun t : L ⟶ L => t.val.app (op U) a) hiq,
        show q.val.app (op U) (j.val.app (op U) b) = b from
        congrArg (fun t : L ⟶ L => t.val.app (op U) b) hjq]
      exact zero_add b
  refine ⟨fun U =>
    { toFun := fun s => (p.val.app (op U) s, q.val.app (op U) s)
      invFun := fun s => i.val.app (op U) s.1 + j.val.app (op U) s.2
      left_inv := eval U
      right_inv := fun s => comp U s.1 s.2
      map_add' := fun s t => Prod.ext (map_add _ _ _) (map_add _ _ _)
      map_smul' := fun a s => Prod.ext (map_smul _ _ _) (map_smul _ _ _) }, ?_⟩
  intro U V k s
  apply Prod.ext
  · exact PresheafOfModules.naturality_apply p.val (homOfLE k).op s
  · exact PresheafOfModules.naturality_apply q.val (homOfLE k).op s

private lemma RankTwoFrame.rank {X : Scheme} [IsIntegral X] {E : ModuleSheaf X}
    (F : RankTwoFrame E) : sheafRank E = 2 := by
  let x : X := genericPoint X
  let hx : x ∈ (⊤ : X.Opens) := by trivial
  let s := (F.coordinates ⊤).symm (1, 0)
  let t := (F.coordinates ⊤).symm (0, 1)
  let S : StalkAt E x := mgerm E ⊤ hx s
  let T : StalkAt E x := mgerm E ⊤ hx t
  let L : X.functionField × X.functionField →ₗ[X.functionField] StalkAt E x :=
    (LinearMap.toSpanSingleton _ _ S).coprod (LinearMap.toSpanSingleton _ _ T)
  have hg (U : X.Opens) (hU : x ∈ U) (a b : Functions U) :
      L (X.presheaf.germ U x hU a, X.presheaf.germ U x hU b) =
        mgerm E U hU ((F.coordinates U).symm (a, b)) := by
    let k : U ≤ (⊤ : X.Opens) := le_top
    have hs : F.coordinates U (E.val.map (homOfLE k).op s) = (1, 0) := by
      rw [F.naturality, show F.coordinates ⊤ s = (1, 0) from (F.coordinates ⊤).apply_symm_apply _]
      exact Prod.ext (map_one _) (map_zero _)
    have ht : F.coordinates U (E.val.map (homOfLE k).op t) = (0, 1) := by
      rw [F.naturality, show F.coordinates ⊤ t = (0, 1) from (F.coordinates ⊤).apply_symm_apply _]
      exact Prod.ext (map_zero _) (map_one _)
    change X.presheaf.germ U x hU a • S + X.presheaf.germ U x hU b • T = _
    dsimp only [S, T]
    rw [← TopCat.Presheaf.germ_res_apply E.val.presheaf (homOfLE k) x hU s,
      ← TopCat.Presheaf.germ_res_apply E.val.presheaf (homOfLE k) x hU t]
    erw [← PresheafOfModules.germ_smul (R := X.presheaf) E.val x U hU,
      ← PresheafOfModules.germ_smul (R := X.presheaf) E.val x U hU, ← map_add]
    congr 1
    apply (F.coordinates U).injective
    let su : Sections E U := E.val.map (homOfLE k).op s
    let tu : Sections E U := E.val.map (homOfLE k).op t
    change F.coordinates U (a • su + b • tu) = _
    change F.coordinates U su = (1, 0) at hs
    change F.coordinates U tu = (0, 1) at ht
    simp only [map_add, LinearEquiv.map_smul, hs, ht, LinearEquiv.apply_symm_apply]
    exact Prod.ext (by change a * 1 + b * 0 = a; simp) (by change a * 0 + b * 1 = b; simp)
  have hsurj : Function.Surjective L := by
    intro m
    obtain ⟨U, hU, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq E.val.presheaf m
    let p := F.coordinates U a
    exact ⟨(X.presheaf.germ U x hU p.1, X.presheaf.germ U x hU p.2),
      (hg U hU p.1 p.2).trans (congrArg (mgerm E U hU) ((F.coordinates U).symm_apply_apply a))⟩
  have hinj : Function.Injective L := by
    apply (LinearMap.ker_eq_bot (f := L)).mp
    rw [Submodule.eq_bot_iff]
    rintro ⟨a, b⟩ hab
    obtain ⟨U, hxU, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf a
    obtain ⟨V, hVU, hxV, b, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq X.presheaf b hxU
    rw [← TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hVU) x hxV a] at hab ⊢
    let a' := X.presheaf.map (homOfLE hVU).op a
    let s' := (F.coordinates V).symm (a', b)
    change L (X.presheaf.germ V x hxV a', X.presheaf.germ V x hxV b) = 0 at hab
    rw [hg, ← (AddCommGrpCat.Hom.hom (mgerm E V hxV)).map_zero] at hab
    obtain ⟨W, hxW, i, j, h⟩ := TopCat.Presheaf.germ_eq E.val.presheaf x hxV hxV s' 0 hab
    change E.val.map i.op s' = E.val.map j.op 0 at h
    rw [map_zero] at h
    have hh := F.naturality V W i.le s'
    rw [show homOfLE i.le = i from Subsingleton.elim _ _, h,
      show F.coordinates V s' = (a', b) from (F.coordinates V).apply_symm_apply _] at hh
    change F.coordinates W (0 : Sections E W) = _ at hh
    rw [(F.coordinates W).map_zero] at hh
    apply Prod.ext
    · rw [← TopCat.Presheaf.germ_res_apply X.presheaf i x hxW a']
      simpa using congrArg (fun p : Functions W × Functions W => X.presheaf.germ W x hxW p.1) hh.symm
    · rw [← TopCat.Presheaf.germ_res_apply X.presheaf i x hxW b]
      simpa using congrArg (fun p : Functions W × Functions W => X.presheaf.germ W x hxW p.2) hh.symm
  change Module.finrank X.functionField (StalkAt E x) = 2
  rw [← (LinearEquiv.ofBijective L ⟨hinj, hsurj⟩).finrank_eq,
    Module.finrank_prod, Module.finrank_self]


private lemma freeTwo_finitePresentation (X : Scheme) : (freeTwo X).IsFinitePresentation := by
  let g := (SheafOfModules.free.generatingSections (R := X.ringCatSheaf) (Fin 2)).localGeneratorsData
  refine ⟨g.quasiCoherentData, ⟨fun i => ?_⟩⟩
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · change Finite (Fin 2)
    infer_instance
  · change Finite (ULift Empty)
    infer_instance

private lemma constants_restrict {X : Scheme} (f : X ⟶ ComplexPoint)
    {U V : X.Opens} (h : V ≤ U) (c : ℂ) :
    X.presheaf.map (homOfLE h).op (constantsOn f U c) = constantsOn f V c := by
  change (constantsOn f U ≫ X.presheaf.map (homOfLE h).op) c = _
  unfold constantsOn
  rw [Category.assoc]
  exact ConcreteCategory.congr_hom
    (congrArg (fun k : Γ(ComplexPoint, ⊤) ⟶ Functions V => (Scheme.ΓSpecIso _).inv ≫ k)
      (f.appLE_map (U := ⊤) (V := U) (V' := V) (by simp) (homOfLE h).op)) c

private lemma generic_mem {X : Scheme} [IsIntegral X] (U : X.Opens) [Nonempty U] :
    genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using (inferInstance : Nonempty U))

private def derivationJet {A B : CommRingCat} {f : A ⟶ B}
    (D : (ModuleCat.of B B).Derivation f) {S : Type*} [CommRing S] (j : B →+* S) :
    B →+* TrivSqZeroExt S S where
  toFun b := ⟨j b, j (D.d b)⟩
  map_one' := by
    have h := D.d_map 1
    rw [f.hom.map_one] at h
    exact Prod.ext (map_one j) (by change j (D.d 1) = 0; simp [h])
  map_zero' := by
    have h := D.d_map 0
    rw [f.hom.map_zero] at h
    exact Prod.ext (map_zero j) (by change j (D.d 0) = 0; simp [h])
  map_add' b c := by
    refine Prod.ext (map_add j b c) ?_
    change j (D.d (b + c)) = j (D.d b) + j (D.d c)
    rw [D.d_add, map_add]
  map_mul' b c := by
    refine Prod.ext (map_mul j b c) ?_
    change j (D.d (b * c)) = j b * j (D.d c) + j (D.d b) * j c
    rw [D.d_mul]
    change j (b * D.d c + c * D.d b) = _
    simp [mul_comm]

private def affineJet {X : Scheme} [IsIntegral X] {f : X ⟶ ComplexPoint}
    {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)
    (D : (ModuleCat.of (Functions U) (Functions U)).Derivation (constantsOn f U)) :
    X.functionField →+* TrivSqZeroExt X.functionField X.functionField := by
  letI := functionField_isFractionRing_of_isAffineOpen X U hU
  exact IsLocalization.lift (M := (Functions U)⁰) (S := X.functionField)
    (g := derivationJet D (X.germToFunctionField U).hom) fun s =>
      TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr <|
        ((map_ne_zero_iff _ (X.germToFunctionField_injective U)).mpr
          (nonZeroDivisors.ne_zero s.property)).isUnit

private lemma affineJet_base {X : Scheme} [IsIntegral X] {f : X ⟶ ComplexPoint}
    {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)
    (D : (ModuleCat.of (Functions U) (Functions U)).Derivation (constantsOn f U)) (s : Functions U) :
    affineJet hU D (X.germToFunctionField U s) = derivationJet D (X.germToFunctionField U).hom s := by
  letI := functionField_isFractionRing_of_isAffineOpen X U hU
  exact IsLocalization.lift_eq (M := (Functions U)⁰) _ _

private lemma affineJet_fst {X : Scheme} [IsIntegral X] {f : X ⟶ ComplexPoint}
    {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)
    (D : (ModuleCat.of (Functions U) (Functions U)).Derivation (constantsOn f U)) (s : X.functionField) :
    (affineJet hU D s).fst = s := by
  letI := functionField_isFractionRing_of_isAffineOpen X U hU
  have h : (TrivSqZeroExt.fstHom (S := X.functionField) (R := X.functionField)
      (M := X.functionField)).toRingHom.comp (affineJet hU D) = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (M := (Functions U)⁰)
    apply RingHom.ext
    intro a
    change (affineJet hU D (X.germToFunctionField U a)).fst = X.germToFunctionField U a
    rw [affineJet_base]
    rfl
  exact DFunLike.congr_fun h s

private lemma affineJet_regular_basic {X : Scheme} [IsIntegral X] {f : X ⟶ ComplexPoint}
    {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)
    (D : (ModuleCat.of (Functions U) (Functions U)).Derivation (constantsOn f U))
    (t : Functions U) [Nonempty (X.basicOpen t)] (s : Functions (X.basicOpen t)) :
    ∃ a : Functions (X.basicOpen t), X.germToFunctionField _ a =
      (affineJet hU D (X.germToFunctionField _ s)).snd := by
  let V := X.basicOpen t
  letI := hU.isLocalization_basicOpen t
  let j : Functions U →+* Functions V := algebraMap _ _
  let J : Functions V →+* TrivSqZeroExt (Functions V) (Functions V) :=
    IsLocalization.Away.lift (g := derivationJet D j) t <|
      TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr <|
        IsLocalization.Away.algebraMap_isUnit t
  let k : Functions V →+* X.functionField := (X.germToFunctionField V).hom
  let k' : TrivSqZeroExt (Functions V) (Functions V) →+*
      TrivSqZeroExt X.functionField X.functionField :=
    { toFun := fun z => ⟨k z.fst, k z.snd⟩
      map_one' := Prod.ext (map_one k) (map_zero k)
      map_zero' := Prod.ext (map_zero k) (map_zero k)
      map_add' := fun a b => Prod.ext (map_add k _ _) (map_add k _ _)
      map_mul' := fun a b => Prod.ext (map_mul k _ _) (by
        change k (a.fst * b.snd + a.snd * b.fst) =
          k a.fst * k b.snd + k a.snd * k b.fst
        simp only [map_add, map_mul]) }
  have hj (a : Functions U) : k (j a) = X.germToFunctionField U a :=
    X.presheaf.germ_res_apply (homOfLE (X.basicOpen_le t)) (genericPoint X) (generic_mem V) a
  have h : k'.comp J = (affineJet hU D).comp k := by
    apply IsLocalization.ringHom_ext (M := Submonoid.powers t)
    apply RingHom.ext
    intro a
    change k' (J (j a)) = affineJet hU D (k (j a))
    have hJ : J (j a) = derivationJet D j a := IsLocalization.Away.lift_eq t _ _
    rw [hJ, hj, affineJet_base]
    exact Prod.ext (hj a) (hj (D.d a))
  exact ⟨(J s).snd, congrArg TrivSqZeroExt.snd (DFunLike.congr_fun h s)⟩

private lemma section_of_generic_local {X : Scheme} [IsIntegral X] {V : X.Opens}
    [Nonempty V] (c : X.functionField)
    (h : ∀ x : V, ∃ (W : X.Opens) (_ : W ≤ V) (hx : x.1 ∈ W) (s : Functions W),
      X.presheaf.germ W (genericPoint X) (letI : Nonempty W := ⟨⟨x, hx⟩⟩; generic_mem W) s = c) :
    ∃ s : Functions V, X.germToFunctionField V s = c := by
  classical
  choose W k hx a ha using h
  have hw (x : V) : genericPoint X ∈ W x :=
    letI : Nonempty (W x) := ⟨⟨x, hx x⟩⟩; generic_mem (W x)
  have hcover : V ≤ ⨆ x, W x := fun x e => Opens.mem_iSup.mpr ⟨⟨x, e⟩, hx ⟨x, e⟩⟩
  have hc : Presheaf.IsCompatible X.presheaf W a := by
    intro i j
    let Z := W i ⊓ W j
    have hz : genericPoint X ∈ Z := ⟨hw i, hw j⟩
    apply germ_injective_of_isIntegral X (genericPoint X) hz
    rw [X.presheaf.germ_res_apply, X.presheaf.germ_res_apply, ha i, ha j]
  obtain ⟨s, hs, _⟩ := X.sheaf.existsUnique_gluing' W V (fun x => homOfLE (k x)) hcover a hc
  let x : V := ⟨genericPoint X, generic_mem V⟩
  refine ⟨s, ?_⟩
  have he := congrArg (X.presheaf.germ (W x) (genericPoint X) (hw x)) (hs x)
  exact (X.presheaf.germ_res_apply (homOfLE (k x)) (genericPoint X) (hw x) s).symm.trans
    (he.trans (ha x))

private lemma affineJet_regular {X : Scheme} [IsIntegral X] {f : X ⟶ ComplexPoint}
    {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)
    (D : (ModuleCat.of (Functions U) (Functions U)).Derivation (constantsOn f U))
    {V : X.Opens} [Nonempty V] (h : V ≤ U) (s : Functions V) :
    ∃ a : Functions V, X.germToFunctionField V a =
      (affineJet hU D (X.germToFunctionField V s)).snd := by
  apply section_of_generic_local
  intro x
  obtain ⟨t, ht, hxt⟩ := hU.exists_basicOpen_le x (h x.property)
  letI : Nonempty (X.basicOpen t) := ⟨⟨x, hxt⟩⟩
  obtain ⟨a, ha⟩ := affineJet_regular_basic hU D t (X.presheaf.map (homOfLE ht).op s)
  refine ⟨_, ht, hxt, a, ?_⟩
  rwa [X.presheaf.germ_res_apply] at ha

private def affineDerivative {X : Scheme} [IsIntegral X] {f : X ⟶ ComplexPoint}
    {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)
    (D : (ModuleCat.of (Functions U) (Functions U)).Derivation (constantsOn f U))
    {V : X.Opens} (h : V ≤ U) (s : Functions V) : Functions V := by
  classical
  exact if hn : Nonempty V then letI := hn; (affineJet_regular hU D h s).choose else 0

private lemma affineDerivative_germ {X : Scheme} [IsIntegral X] {f : X ⟶ ComplexPoint}
    {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)
    (D : (ModuleCat.of (Functions U) (Functions U)).Derivation (constantsOn f U))
    {V : X.Opens} [Nonempty V] (h : V ≤ U) (s : Functions V) :
    X.germToFunctionField V (affineDerivative hU D h s) =
      (affineJet hU D (X.germToFunctionField V s)).snd := by
  classical
  unfold affineDerivative
  rw [dif_pos (inferInstance : Nonempty V)]
  exact (affineJet_regular hU D h s).choose_spec

private lemma sections_eq_of_germ {X : Scheme} [IsIntegral X] {V : X.Opens}
    {s t : Functions V} (h : ∀ [Nonempty V], X.germToFunctionField V s =
      X.germToFunctionField V t) : s = t := by
  by_cases hn : Nonempty V
  · exact X.germToFunctionField_injective V h
  · apply TopCat.Presheaf.IsSheaf.section_ext X.sheaf.2
    intro x hx
    exact (hn ⟨⟨x, hx⟩⟩).elim

private lemma functionField_restrict {X : Scheme} [IsIntegral X] {V W : X.Opens}
    [Nonempty V] [Nonempty W] (k : W ≤ V) (s : Functions V) :
    X.germToFunctionField W (X.presheaf.map (homOfLE k).op s) = X.germToFunctionField V s :=
  X.presheaf.germ_res_apply (homOfLE k) _ (generic_mem W) s

set_option maxHeartbeats 1200000 in
private def affineVectorField {X : Scheme} [IsIntegral X] {f : X ⟶ ComplexPoint}
    {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)
    (D : (ModuleCat.of (Functions U) (Functions U)).Derivation (constantsOn f U)) : VectorField f U where
  derivation V h := ModuleCat.Derivation.mk (affineDerivative hU D h)
    (fun a b => by
      apply sections_eq_of_germ
      intro
      simp only [map_add, affineDerivative_germ, TrivSqZeroExt.snd_add])
    (fun a b => by
      change affineDerivative hU D h (a * b) =
        a * affineDerivative hU D h b + b * affineDerivative hU D h a
      apply sections_eq_of_germ
      intro
      simp only [map_mul, map_add, affineDerivative_germ, TrivSqZeroExt.snd_mul,
        affineJet_fst, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
        mul_comm])
    (fun a => by
      apply sections_eq_of_germ
      intro hn
      have hconst : X.germToFunctionField V (constantsOn f V a) =
          X.germToFunctionField U (constantsOn f U a) := by
        rw [← constants_restrict f h, functionField_restrict]
      rw [map_zero, affineDerivative_germ, hconst, affineJet_base]
      change X.germToFunctionField U (D.d (constantsOn f U a)) = 0
      rw [D.d_map, map_zero])
  naturality V W h k s := by
    change X.presheaf.map (homOfLE k).op (affineDerivative hU D h s) =
      affineDerivative hU D (k.trans h) (X.presheaf.map (homOfLE k).op s)
    apply sections_eq_of_germ
    intro hn
    haveI : Nonempty V := ⟨⟨genericPoint X, k (generic_mem W)⟩⟩
    rw [functionField_restrict, affineDerivative_germ, affineDerivative_germ,
      functionField_restrict]

private lemma affineVectorField_base {X : Scheme} [IsIntegral X] {f : X ⟶ ComplexPoint}
    {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)
    (D : (ModuleCat.of (Functions U) (Functions U)).Derivation (constantsOn f U)) (s : Functions U) :
    ((affineVectorField hU D).derivation U le_rfl).d s = D.d s := by
  apply X.germToFunctionField_injective U
  change X.germToFunctionField U (affineDerivative hU D le_rfl s) = _
  rw [affineDerivative_germ, affineJet_base]
  rfl


section ModelGrading

universe u
variable {A B σ τ : Type u} [CommRing A] [CommRing B]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

abbrev RangeRing (f : 𝒜 →+*ᵍ ℬ) := f.toRingHom.range

def rangeGrade (f : 𝒜 →+*ᵍ ℬ) (i : ℕ) : AddSubgroup (RangeRing f) where
  carrier := {x | (x : B) ∈ ℬ i}
  zero_mem' := zero_mem _
  add_mem' := add_mem
  neg_mem' := neg_mem

instance rangeGradeMonoid (f : 𝒜 →+*ᵍ ℬ) : SetLike.GradedMonoid (rangeGrade f) where
  one_mem := SetLike.one_mem_graded ℬ
  mul_mem := by
    intro i j x y hx hy
    exact SetLike.mul_mem_graded (A := ℬ) hx hy

def rangeInclusion (f : 𝒜 →+*ᵍ ℬ) : rangeGrade f →+*ᵍ ℬ where
  __ := f.toRingHom.range.subtype
  map_mem h := h

def rangeFactor (f : 𝒜 →+*ᵍ ℬ) : 𝒜 →+*ᵍ rangeGrade f where
  __ := f.toRingHom.rangeRestrict
  map_mem h := f.map_mem h

lemma rangeGrade_surj (f : 𝒜 →+*ᵍ ℬ) (n : ℕ) (y : RangeRing f) (hy : y ∈ rangeGrade f n) :
    ∃ x : A, x ∈ 𝒜 n ∧ rangeFactor f x = y := by
  obtain ⟨x, hx⟩ := y.property
  change f x = (y : B) at hx
  refine ⟨DirectSum.decompose 𝒜 x n, (DirectSum.decompose 𝒜 x n).property, ?_⟩
  apply Subtype.ext
  change f (DirectSum.decompose 𝒜 x n) = _
  rw [f.map_directSumDecompose, hx]
  exact DirectSum.decompose_of_mem_same ℬ hy

instance rangeGradeRing (f : 𝒜 →+*ᵍ ℬ) : GradedRing (rangeGrade f) := by
  classical
  let inc := rangeInclusion f
  let lift := rangeFactor f
  let M := DirectSum.map inc.gradedAddHom
  have hM : Function.Injective M :=
    (DirectSum.map_injective inc.gradedAddHom).mpr fun n a b hab =>
      Subtype.ext (Subtype.ext (congrArg (fun c : ℬ n => (c : B)) hab))
  let S := DirectSum.coeAddMonoidHom (rangeGrade f)
  let T := DirectSum.coeAddMonoidHom ℬ
  have hi : T.comp M = inc.toRingHom.toAddMonoidHom.comp S := by
    apply DirectSum.addHom_ext
    intro j x
    simp only [AddMonoidHom.comp_apply, DirectSum.map_of, DirectSum.coeAddMonoidHom_of]
    rfl
  have hS : Function.Injective S := by
    intro x y hxy
    apply hM
    apply (DirectSum.Decomposition.isInternal ℬ).1
    exact (DFunLike.congr_fun hi x).trans ((congrArg inc hxy).trans (DFunLike.congr_fun hi y).symm)
  have hs : Function.Surjective S := by
    rintro ⟨y, ⟨x, rfl⟩⟩
    let m := DirectSum.map lift.gradedAddHom
    refine ⟨m (DirectSum.decompose 𝒜 x), ?_⟩
    have hm : S.comp m = lift.toRingHom.toAddMonoidHom.comp (DirectSum.coeAddMonoidHom 𝒜) := by
      apply DirectSum.addHom_ext
      intro j z
      simp only [m, S, AddMonoidHom.comp_apply, DirectSum.map_of, DirectSum.coeAddMonoidHom_of]
      rfl
    exact (DFunLike.congr_fun hm (DirectSum.decompose 𝒜 x)).trans
      (congrArg lift ((DirectSum.decompose 𝒜).symm_apply_apply x))
  exact
    { rangeGradeMonoid f, DirectSum.IsInternal.chooseDecomposition (ℳ := rangeGrade f)
        ⟨hS, hs⟩ with }

lemma rangeFactor_irrelevant (f : 𝒜 →+*ᵍ ℬ) :
    HomogeneousIdeal.irrelevant (rangeGrade f) ≤
      (HomogeneousIdeal.irrelevant 𝒜).map (rangeFactor f) := by
  change (HomogeneousIdeal.irrelevant (rangeGrade f)).toIdeal ≤ _
  rw [HomogeneousIdeal.irrelevant_eq_span]
  apply Ideal.span_le.mpr
  intro y hy
  simp only [Set.mem_iUnion] at hy
  obtain ⟨n, hn, hy⟩ := hy
  obtain ⟨x, hx, rfl⟩ := rangeGrade_surj f n y hy
  exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hn hx)

def projectiveEvaluation {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
    {ι : Type u} (g : ι → K) :
    MvPolynomial.homogeneousSubmodule ι R →+*ᵍ MvPolynomial.homogeneousSubmodule Unit K where
  __ := (MvPolynomial.aeval
    (fun i => MvPolynomial.C (g i) * MvPolynomial.X () : ι → MvPolynomial Unit K)).toRingHom
  map_mem {n p} hp := by
    change (MvPolynomial.aeval (fun i => MvPolynomial.C (g i) * MvPolynomial.X ()) p).IsHomogeneous n
    have h : p.IsHomogeneous n := hp
    simpa only [one_mul] using h.aeval _ (fun i =>
      MvPolynomial.isHomogeneous_C_mul_X (g i) ())

open HomogeneousLocalization

section Chart

variable {R K ι : Type u} [CommRing R] [Field K] [Algebra R K]
  (g : ι → K)

local instance : GradedAlgebra (MvPolynomial.homogeneousSubmodule ι R) :=
  MvPolynomial.gradedAlgebra

local instance : GradedAlgebra (MvPolynomial.homogeneousSubmodule Unit K) :=
  MvPolynomial.gradedAlgebra

abbrev imageGrade := rangeGrade (projectiveEvaluation (R := R) g)
abbrev ImageRing := RangeRing (projectiveEvaluation (R := R) g)

def imageGenerator (i : ι) : ImageRing (R := R) g :=
  rangeFactor (projectiveEvaluation (R := R) g) (MvPolynomial.X i)

lemma imageGenerator_mem (i : ι) : imageGenerator (R := R) g i ∈ imageGrade g 1 :=
  (rangeFactor (projectiveEvaluation (R := R) g)).map_mem (MvPolynomial.isHomogeneous_X R i)

def atOne : ImageRing (R := R) g →+* K :=
  (MvPolynomial.eval (fun _ : Unit => (1 : K))).comp
    (rangeInclusion (projectiveEvaluation (R := R) g)).toRingHom

@[simp] lemma atOne_generator (i : ι) : atOne g (imageGenerator (R := R) g i) = g i := by
  change MvPolynomial.eval (fun _ : Unit => (1 : K))
    (MvPolynomial.aeval (fun i => MvPolynomial.C (g i) * MvPolynomial.X ()) (MvPolynomial.X i)) = _
  simp

lemma atOne_homogeneous {n : ℕ} (p : MvPolynomial Unit K) (hp : p.IsHomogeneous n) :
    p = MvPolynomial.C (p.eval (fun _ => 1)) * MvPolynomial.X () ^ n := by
  have h := MvPolynomial.IsWeightedHomogeneous.eq_monomial_of_unique_weight hp
    (d₀ := Finsupp.single () n) (fun d hd => by
      have hsingle : d = Finsupp.single () (d ()) := by
        apply Finsupp.ext
        rintro ⟨⟩
        simp
      rw [hsingle] at hd
      change Finsupp.weight (fun _ : Unit => (1 : ℕ)) (Finsupp.single () (d ())) = n at hd
      rw [← Finsupp.degree_eq_weight_one] at hd
      rw [Finsupp.degree_single] at hd
      rw [hsingle, hd])
  rw [h]
  simp [MvPolynomial.eval_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.C_mul_monomial]

def chartValue (j : ι) (hj : g j ≠ 0) :
    Away (imageGrade (R := R) g) (imageGenerator g j) →+* K :=
  (IsLocalization.Away.lift (S := Localization.Away (imageGenerator (R := R) g j))
    (g := atOne (R := R) g) (imageGenerator g j) (by simpa only [atOne_generator] using hj.isUnit)).comp
    { toFun := HomogeneousLocalization.val
      map_one' := val_one
      map_zero' := val_zero
      map_add' := val_add
      map_mul' := val_mul }

lemma chartValue_mk (j : ι) (hj : g j ≠ 0) (n : ℕ) (a : ImageRing (R := R) g)
    (ha : a ∈ imageGrade g (n • (1 : ℕ))) :
    chartValue g j hj (Away.mk _ (imageGenerator_mem g j) n a ha) =
      atOne g a / g j ^ n := by
  let f := imageGenerator (R := R) g j
  simp only [chartValue, RingHom.comp_apply]
  change IsLocalization.Away.lift (g := atOne (R := R) g) f _
    (Localization.mk a (⟨f ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers f)) = _
  rw [Localization.mk_eq_mk']
  apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
  simp only [f, map_pow, atOne_generator]
  field_simp

lemma chartValue_injective (j : ι) (hj : g j ≠ 0) :
    Function.Injective (chartValue (R := R) g j hj) := by
  intro a b hab
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective _ (imageGenerator_mem (R := R) g j) a
  obtain ⟨m, b, hb, rfl⟩ := Away.mk_surjective _ (imageGenerator_mem (R := R) g j) b
  rw [chartValue_mk, chartValue_mk, div_eq_div_iff (pow_ne_zero _ hj) (pow_ne_zero _ hj)] at hab
  apply HomogeneousLocalization.val_injective
  simp only [Away.val_mk, Localization.mk_eq_mk']
  apply IsLocalization.mk'_eq_of_eq
  apply Subtype.ext
  let a' : MvPolynomial Unit K := a
  let b' : MvPolynomial Unit K := b
  let f : MvPolynomial Unit K := imageGenerator (R := R) g j
  change f ^ n * b' = f ^ m * a'
  rw [mul_comm (f ^ n), mul_comm (f ^ m)]
  symm
  change a'.IsHomogeneous (n • (1 : ℕ)) at ha
  change b'.IsHomogeneous (m • (1 : ℕ)) at hb
  have ha' : a'.IsHomogeneous n := by simpa using ha
  have hb' : b'.IsHomogeneous m := by simpa using hb
  have hf' : f.IsHomogeneous 1 := imageGenerator_mem (R := R) g j
  rw [atOne_homogeneous a' ha', atOne_homogeneous b' hb', atOne_homogeneous f hf', pow_one]
  change MvPolynomial.eval (fun _ : Unit => (1 : K)) a' * g j ^ m =
    MvPolynomial.eval (fun _ : Unit => (1 : K)) b' * g j ^ n at hab
  have hf'' : f.eval (fun _ => 1) = g j := atOne_generator (R := R) g j
  rw [hf'']
  calc
    _ = MvPolynomial.C (a'.eval (fun _ => 1) * g j ^ m) * MvPolynomial.X () ^ (n + m) := by
      simp only [mul_pow, map_mul, map_pow, pow_add]
      ring
    _ = MvPolynomial.C (b'.eval (fun _ => 1) * g j ^ n) * MvPolynomial.X () ^ (m + n) := by
      rw [hab, Nat.add_comm n m]
    _ = _ := by
      simp only [mul_pow, map_mul, map_pow, pow_add]
      ring

def chartRatio (j i : ι) : Away (imageGrade (R := R) g) (imageGenerator g j) :=
  Away.mk _ (imageGenerator_mem g j) 1 (imageGenerator g i) (by simpa using imageGenerator_mem g i)

@[simp] lemma chartValue_ratio (j i : ι) (hj : g j ≠ 0) :
    chartValue (R := R) g j hj (chartRatio g j i) = g i / g j := by
  simp [chartRatio, chartValue_mk]

def imageConstant (r : R) : ImageRing (R := R) g :=
  rangeFactor (projectiveEvaluation (R := R) g) (MvPolynomial.C r)

lemma imageConstant_mem (r : R) : imageConstant (R := R) g r ∈ imageGrade g 0 :=
  (rangeFactor (projectiveEvaluation (R := R) g)).map_mem (MvPolynomial.isHomogeneous_C ι r)

def chartConstant (j : ι) (r : R) : Away (imageGrade (R := R) g) (imageGenerator g j) :=
  Away.mk _ (imageGenerator_mem g j) 0 (imageConstant g r) (imageConstant_mem g r)

@[simp] lemma chartValue_constant (j : ι) (hj : g j ≠ 0) (r : R) :
    chartValue g j hj (chartConstant g j r) = algebraMap R K r := by
  rw [chartConstant, chartValue_mk, pow_zero, div_one]
  change MvPolynomial.eval (fun _ : Unit => (1 : K))
    (MvPolynomial.aeval (fun i => MvPolynomial.C (g i) * MvPolynomial.X ()) (MvPolynomial.C r)) = _
  simp

lemma atOne_factor (p : MvPolynomial ι R) :
    atOne g (rangeFactor (projectiveEvaluation (R := R) g) p) = MvPolynomial.aeval g p := by
  change (MvPolynomial.eval (fun _ : Unit => (1 : K)))
    (MvPolynomial.aeval (fun i => MvPolynomial.C (g i) * MvPolynomial.X ()) p) = _
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
  have hC : (MvPolynomial.eval (fun _ : Unit => (1 : K))).comp
      (algebraMap R (MvPolynomial Unit K)) = algebraMap R K := by
    ext r
    change MvPolynomial.eval (fun _ : Unit => (1 : K))
      (algebraMap R (MvPolynomial Unit K) r) = _
    rw [IsScalarTower.algebraMap_apply R K (MvPolynomial Unit K)]
    exact MvPolynomial.eval_C _
  rw [hC]
  congr 1
  funext i
  simp

lemma homogeneous_eval_div (p : MvPolynomial ι R) {n : ℕ} (hp : p.IsHomogeneous n) (c : K) :
    MvPolynomial.aeval (fun i => g i / c) p = MvPolynomial.aeval g p / c ^ n := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => lhs; rw [p.as_sum]
  simp only [map_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval₂Hom_monomial, Finsupp.prod,
    div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, mul_div_assoc]
  rw [← hp.degree_eq_sum_deg_support hd]

lemma chartValue_range (j : ι) (hj : g j ≠ 0) :
    (chartValue (R := R) g j hj).range =
      (Algebra.adjoin R (Set.range fun i => g i / g j)).toSubring := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective _ (imageGenerator_mem (R := R) g j) a
    obtain ⟨p, hp, rfl⟩ := rangeGrade_surj _ _ a ha
    rw [chartValue_mk, atOne_factor, ← homogeneous_eval_div g p (by simpa using hp)]
    change _ ∈ Algebra.adjoin R (Set.range fun i => g i / g j)
    rw [← MvPolynomial.aeval_range]
    exact ⟨p, rfl⟩
  · let S : Subalgebra R K :=
      { (chartValue (R := R) g j hj).range with
        algebraMap_mem' := fun r => ⟨chartConstant g j r, chartValue_constant g j hj r⟩ }
    change (Algebra.adjoin R (Set.range fun i => g i / g j)).toSubring ≤ S.toSubring
    apply show Algebra.adjoin R (Set.range fun i => g i / g j) ≤ S from ?_
    exact Algebra.adjoin_le fun _ ⟨i, hi⟩ => hi ▸
      ⟨chartRatio g j i, chartValue_ratio g j i hj⟩

end Chart


end ModelGrading

section ProjectiveSurface

section SmoothChart

variable {k B : Type*} [CommRing k] [CommRing B] [Algebra k B]

private abbrev Quad (p : Polynomial k) := QuadraticAlgebra (Polynomial k) p 0

private def qx (p : Polynomial k) : Quad p :=
  algebraMap (Polynomial k) (Quad p) X

private def qy (p : Polynomial k) : Quad p := ⟨0, 1⟩

private lemma qy_mul (p : Polynomial k) : qy p * qy p = aeval (qx p) p := by
  have h : aeval (qx p) = IsScalarTower.toAlgHom k (Polynomial k) (Quad p) :=
    Polynomial.algHom_ext (by rw [aeval_X]; rfl)
  rw [h]
  exact QuadraticAlgebra.omega_mul_omega_eq_mk.trans (by simp [qy, QuadraticAlgebra.algebraMap_eq])

private lemma qxqy_ext {p : Polynomial k} {f g : Quad p →ₐ[k] B}
    (hx : f (qx p) = g (qx p)) (hy : f (qy p) = g (qy p)) : f = g := by
  have h : f.comp (IsScalarTower.toAlgHom k (Polynomial k) (Quad p)) =
      g.comp (IsScalarTower.toAlgHom k (Polynomial k) (Quad p)) := Polynomial.algHom_ext hx
  apply AlgHom.ext
  intro z
  obtain ⟨u, v⟩ := z
  have hu := AlgHom.congr_fun h u
  have hv := AlgHom.congr_fun h v
  change f (algebraMap (Polynomial k) (Quad p) u) = g (algebraMap (Polynomial k) (Quad p) u) at hu
  change f (algebraMap (Polynomial k) (Quad p) v) = g (algebraMap (Polynomial k) (Quad p) v) at hv
  change f (QuadraticAlgebra.omega : Quad p) = g QuadraticAlgebra.omega at hy
  rw [QuadraticAlgebra.mk_eq_add_smul_omega, Algebra.smul_def, map_add, map_add, map_mul,
    map_mul, hu, hv, hy]

private def quadLift (p : Polynomial k) (x y : B) (h : y * y = aeval x p) :
    Quad p →ₐ[k] B where
  toFun z := aeval x z.re + aeval x z.im * y
  map_one' := by
    change aeval x 1 + aeval x 0 * y = 1
    simp
  map_zero' := by simp
  map_add' s t := by simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]; ring
  map_mul' s t := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul,
      map_zero, mul_zero, zero_add, add_zero]
    rw [← h]
    ring
  commutes' c := by
    change aeval x (C c) + aeval x 0 * y = algebraMap k B c
    simp

private lemma quadLift_x (p : Polynomial k) (x y : B) (h : y * y = aeval x p) :
    quadLift p x y h (qx p) = x := by
  change aeval x X + aeval x 0 * y = x
  simp

private lemma quadLift_y (p : Polynomial k) (x y : B) (h : y * y = aeval x p) :
    quadLift p x y h (qy p) = y := by
  change aeval x 0 + aeval x 1 * y = y
  simp

private lemma quad_formallySmooth {p u v : Polynomial k}
    (h : 4 * u * p + v * derivative p = 1) :
    Algebra.FormallySmooth k (Quad p) := by
  apply Algebra.FormallySmooth.iff_comp_surjective.mpr
  intro B _ _ I hI f
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (f (qx p))
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (f (qy p))
  let q := Ideal.Quotient.mkₐ k I
  change q x = _ at hx
  change q y = _ at hy
  let e := y * y - aeval x p
  have he : e ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q e = 0
    simp only [e, map_sub, map_mul, hx, hy, ← Polynomial.aeval_algHom_apply]
    rw [← map_mul, qy_mul, ← Polynomial.aeval_algHom_apply, sub_self]
  let dx := aeval x v * e
  let dy := -(2 * y * aeval x u) * e
  have hdx : dx ∈ I := I.mul_mem_left _ he
  have hdy : dy ∈ I := I.mul_mem_left _ he
  have hvanish {t s : B} (ht : t ∈ I) (hs : s ∈ I) : t * s = 0 := by
    have hm : t * s ∈ I ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul ht hs
    rwa [hI, Ideal.mem_bot] at hm
  have hdx2 : dx ^ 2 = 0 := by rw [pow_two, hvanish hdx hdx]
  have hdz : dy * dy = 0 := hvanish hdy hdy
  have hfactor : 4 * aeval x u * aeval x p + aeval x v * aeval x (derivative p) = 1 := by
    simpa only [map_add, map_mul, map_one, map_ofNat] using congrArg (aeval x) h
  have hroot : (y + dy) * (y + dy) = aeval (x + dx) p := by
    rw [Polynomial.aeval_add_of_sq_eq_zero _ _ _ hdx2]
    have he2 : e * e = 0 := hvanish he he
    have hh := congrArg (fun b : B => b * e) hfactor
    simp only [one_mul] at hh
    have hr : (y + dy) * (y + dy) - (aeval x p + aeval x (derivative p) * dx) =
        e - (4 * aeval x u * aeval x p + aeval x v * aeval x (derivative p)) * e -
          4 * aeval x u * (e * e) + dy * dy := by
      dsimp only [dx, dy, e]
      ring
    rw [hh, he2, mul_zero, hdz, sub_self, sub_zero, add_zero, sub_eq_zero] at hr
    exact hr
  refine ⟨quadLift p (x + dx) (y + dy) hroot, qxqy_ext ?_ ?_⟩
  · change q (quadLift p (x + dx) (y + dy) hroot (qx p)) = _
    simp only [quadLift_x, map_add, hx,
      show q dx = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hdx, add_zero]
  · change q (quadLift p (x + dx) (y + dy) hroot (qy p)) = _
    simp only [quadLift_y, map_add, hy,
      show q dy = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hdy, add_zero]

private lemma quad_smooth [IsNoetherianRing k] {p u v : Polynomial k}
    (h : 4 * u * p + v * derivative p = 1) : Algebra.Smooth k (Quad p) where
  formallySmooth := quad_formallySmooth h
  finitePresentation := by
    have : Algebra.FiniteType k (Quad p) :=
      Algebra.FiniteType.trans (S := Polynomial k) inferInstance inferInstance
    exact Algebra.FinitePresentation.of_finiteType.mp this

private lemma smooth_poly_complex : Algebra.Smooth ℂ (Polynomial ℂ) :=
  ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

private def doubleC : ℂ →+* Polynomial (Polynomial ℂ) := C.comp C

private lemma affine_chart_smooth :
    Algebra.Smooth ℂ (Quad ((X : Polynomial (Polynomial ℂ)) ^ 6 - X)) := by
  haveI := smooth_poly_complex
  let p : Polynomial (Polynomial ℂ) := X ^ 6 - X
  let u : Polynomial (Polynomial ℂ) := -(9 * doubleC (1 / 5)) * X ^ 4
  let v : Polynomial (Polynomial ℂ) := doubleC (1 / 5) * (6 * X ^ 5 - 5)
  have h5 : 5 * doubleC (1 / 5) = 1 := by
    rw [← map_ofNat doubleC 5, ← map_mul, ← map_one doubleC]
    norm_num
  haveI : Algebra.Smooth (Polynomial ℂ) (Quad p) := quad_smooth (u := u) (v := v) (by
    dsimp only [p, u, v]
    simp only [derivative_sub, derivative_X_pow, derivative_X, Nat.cast_ofNat, map_ofNat]
    linear_combination h5)
  exact Algebra.Smooth.comp ℂ (Polynomial ℂ) (Quad p)

private lemma infinity_chart_smooth :
    Algebra.Smooth ℂ (Quad (1 - (X : Polynomial (Polynomial ℂ)) ^ 5)) := by
  haveI := smooth_poly_complex
  let p : Polynomial (Polynomial ℂ) := 1 - X ^ 5
  let u : Polynomial (Polynomial ℂ) := doubleC (1 / 4)
  let v : Polynomial (Polynomial ℂ) := -doubleC (1 / 5) * X
  have h4 : 4 * doubleC (1 / 4) = 1 := by
    rw [← map_ofNat doubleC 4, ← map_mul, ← map_one doubleC]
    norm_num
  have h5 : 5 * doubleC (1 / 5) = 1 := by
    rw [← map_ofNat doubleC 5, ← map_mul, ← map_one doubleC]
    norm_num
  haveI : Algebra.Smooth (Polynomial ℂ) (Quad p) := quad_smooth (u := u) (v := v) (by
    dsimp only [p, u, v]
    simp only [derivative_sub, derivative_X_pow, derivative_one, Nat.cast_ofNat, map_ofNat]
    linear_combination (1 - (X : Polynomial (Polynomial ℂ)) ^ 5) * h4 + X ^ 5 * h5)
  exact Algebra.Smooth.comp ℂ (Polynomial ℂ) (Quad p)

end SmoothChart

private abbrev ModelBase := RatFunc (RatFunc ℂ)

local instance : Field ModelBase := RatFunc.instField (RatFunc ℂ)

local instance : Field ModelField :=
  inferInstanceAs (Field (QuadraticAlgebra (RatFunc (RatFunc ℂ)) (curveParameter (RatFunc ℂ)) 0))

private def rationalCoord (k : Type*) [Field k] (inv : Bool) : RatFunc k :=
  if inv then RatFunc.X⁻¹ else RatFunc.X

private lemma rationalCoord_transcendental (k : Type*) [Field k] (inv : Bool) :
    Transcendental k (rationalCoord k inv) := by
  cases inv
  · exact RatFunc.transcendental_X
  · change ¬ IsAlgebraic k ((RatFunc.X : RatFunc k)⁻¹)
    rw [IsAlgebraic.inv_iff]
    exact RatFunc.transcendental_X

private def modelBaseMap (invX invZ : Bool) : ChartBase →+* ModelBase :=
  (Polynomial.aeval (rationalCoord (RatFunc ℂ) invX)).toRingHom.comp
    (Polynomial.mapRingHom (Polynomial.aeval (rationalCoord ℂ invZ)).toRingHom)

private lemma modelBaseMap_injective (invX invZ : Bool) :
    Function.Injective (modelBaseMap invX invZ) :=
  (transcendental_iff_injective.mp (rationalCoord_transcendental _ _)).comp
    (Polynomial.map_injective _ (transcendental_iff_injective.mp (rationalCoord_transcendental _ _)))

private def modelX : ModelField := algebraMap ModelBase ModelField RatFunc.X
private def modelZ : ModelField := algebraMap (RatFunc ℂ) ModelField RatFunc.X
private def modelY : ModelField := QuadraticAlgebra.omega

private lemma modelX_ne_zero : modelX ≠ 0 :=
  (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ModelBase ModelField)).mpr RatFunc.X_ne_zero

private lemma modelZ_ne_zero : modelZ ≠ 0 :=
  (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (RatFunc ℂ) ModelField)).mpr RatFunc.X_ne_zero

private lemma modelY_sq : modelY ^ 2 = modelX ^ 6 - modelX := by
  rw [pow_two, modelY, QuadraticAlgebra.omega_mul_omega_eq_mk]
  apply QuadraticAlgebra.ext
  · change curveParameter (RatFunc ℂ) = (modelX ^ 6 - modelX).re
    simp only [modelX, ← map_pow, ← map_sub, QuadraticAlgebra.algebraMap_re]
    simp only [curveParameter, curvePolynomial, RatFunc.X, map_sub, map_pow]
  · simp [modelX, ← map_pow, ← map_sub]

private def modelGen : Fin 10 → ModelField :=
  ![1, modelX, modelX ^ 2, modelX ^ 3, modelY, modelZ, modelX * modelZ,
    modelX ^ 2 * modelZ, modelX ^ 3 * modelZ, modelY * modelZ]

private def modelIndex (invX invZ : Bool) : Fin 10 :=
  if invZ then if invX then 8 else 5 else if invX then 3 else 0

private lemma modelIndex_ne_zero (invX invZ : Bool) : modelGen (modelIndex invX invZ) ≠ 0 := by
  cases invX <;> cases invZ
  · exact one_ne_zero
  · exact modelZ_ne_zero
  · exact pow_ne_zero _ modelX_ne_zero
  · exact mul_ne_zero (pow_ne_zero _ modelX_ne_zero) modelZ_ne_zero

private def modelPolynomial (invX : Bool) : ChartBase :=
  if invX then 1 - X ^ 5 else X ^ 6 - X

private abbrev ModelChart (invX : Bool) := Quad (modelPolynomial invX)

private def modelScale (invX : Bool) : ModelBase :=
  if invX then RatFunc.X⁻¹ ^ 3 else 1

private lemma modelScale_ne_zero (invX : Bool) : modelScale invX ≠ 0 := by
  cases invX
  · exact one_ne_zero
  · exact pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero)

private lemma modelBaseMap_x (invX invZ : Bool) :
    modelBaseMap invX invZ X = rationalCoord (RatFunc ℂ) invX := by
  simp [modelBaseMap]

private lemma modelBaseMap_z (invX invZ : Bool) :
    modelBaseMap invX invZ (C X) = algebraMap (RatFunc ℂ) ModelBase (rationalCoord ℂ invZ) := by
  simp [modelBaseMap]

private lemma modelBaseMap_parameter (invX invZ : Bool) :
    modelBaseMap invX invZ (modelPolynomial invX) =
      curveParameter (RatFunc ℂ) * modelScale invX ^ 2 := by
  have hc : curveParameter (RatFunc ℂ) = (RatFunc.X : ModelBase) ^ 6 - RatFunc.X := by
    simp only [curveParameter, curvePolynomial, RatFunc.X, map_sub, map_pow]
  cases invX
  · simp [modelPolynomial, modelBaseMap_x, rationalCoord, modelScale, hc]
  · simp only [modelPolynomial, Bool.true_eq, if_true, map_sub, map_one, map_pow, modelBaseMap_x,
      rationalCoord, modelScale, hc]
    field_simp [RatFunc.X_ne_zero]
    <;> ring

private def modelChartMap (invX invZ : Bool) : ModelChart invX →+* ModelField where
  toFun a := ⟨modelBaseMap invX invZ a.re, modelBaseMap invX invZ a.im * modelScale invX⟩
  map_one' := by
    apply QuadraticAlgebra.ext
    · exact map_one _
    · change modelBaseMap invX invZ 0 * modelScale invX = 0
      rw [map_zero, zero_mul]
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp [add_mul]
  map_mul' a b := by
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_mul, map_add, map_mul, modelBaseMap_parameter]
      ring
    · simp only [QuadraticAlgebra.im_mul, map_add, map_mul, map_zero, mul_zero, add_zero]
      ring

private lemma modelChartMap_injective (invX invZ : Bool) :
    Function.Injective (modelChartMap invX invZ) := by
  intro a b h
  apply QuadraticAlgebra.ext
  · exact modelBaseMap_injective _ _ (congrArg QuadraticAlgebra.re h)
  · have hh := congrArg QuadraticAlgebra.im h
    change modelBaseMap invX invZ a.im * modelScale invX =
      modelBaseMap invX invZ b.im * modelScale invX at hh
    exact modelBaseMap_injective _ _ (mul_right_cancel₀ (modelScale_ne_zero invX) hh)

private def modelLocalX (invX : Bool) : ModelField := if invX then modelX⁻¹ else modelX
private def modelLocalY (invX : Bool) : ModelField := if invX then modelY * modelX⁻¹ ^ 3 else modelY
private def modelLocalZ (invZ : Bool) : ModelField := if invZ then modelZ⁻¹ else modelZ

private lemma modelChartMap_x (invX invZ : Bool) :
    modelChartMap invX invZ (qx (modelPolynomial invX)) = modelLocalX invX := by
  have h : modelChartMap invX invZ (qx (modelPolynomial invX)) =
      algebraMap ModelBase ModelField (rationalCoord (RatFunc ℂ) invX) := by
    ext <;> simp [modelChartMap, qx, modelBaseMap_x]
  rw [h]
  cases invX <;> simp [modelX, modelLocalX, rationalCoord, map_inv₀]

private lemma modelChartMap_y (invX invZ : Bool) :
    modelChartMap invX invZ (qy (modelPolynomial invX)) = modelLocalY invX := by
  have h : modelChartMap invX invZ (qy (modelPolynomial invX)) =
      modelY * algebraMap ModelBase ModelField (modelScale invX) := by
    ext <;> simp [modelChartMap, qy, modelY]
  rw [h]
  cases invX <;> simp [modelX, modelLocalY, modelScale, map_inv₀]

private lemma modelChartMap_z (invX invZ : Bool) :
    modelChartMap invX invZ (algebraMap ChartBase (ModelChart invX) (C X)) = modelLocalZ invZ := by
  have h : modelChartMap invX invZ (algebraMap ChartBase (ModelChart invX) (C X)) =
      algebraMap (RatFunc ℂ) ModelField (rationalCoord ℂ invZ) := by
    rw [IsScalarTower.algebraMap_apply (RatFunc ℂ) ModelBase ModelField]
    ext <;> simp [modelChartMap, modelBaseMap_z]
  rw [h]
  cases invZ <;> simp [modelZ, modelLocalZ, rationalCoord, map_inv₀]

private lemma modelChartMap_C (invX invZ : Bool) (c : ℂ) :
    modelChartMap invX invZ (algebraMap ℂ (ModelChart invX) c) = algebraMap ℂ ModelField c := by
  rw [IsScalarTower.algebraMap_apply ℂ ChartBase (ModelChart invX),
    IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) ChartBase,
    IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) ModelField,
    IsScalarTower.algebraMap_apply (RatFunc ℂ) ModelBase ModelField]
  ext <;> simp [modelChartMap, modelBaseMap, Polynomial.algebraMap_eq]

private def modelChartAlgebra (invX invZ : Bool) : Subalgebra ℂ ModelField where
  __ := (modelChartMap invX invZ).range
  algebraMap_mem' c := ⟨_, modelChartMap_C invX invZ c⟩

private def modelTriplet (invX invZ : Bool) : Set ModelField :=
  {modelLocalX invX, modelLocalY invX, modelLocalZ invZ}

private lemma localX_mem (invX invZ : Bool) :
    modelLocalX invX ∈ modelChartAlgebra invX invZ :=
  ⟨_, modelChartMap_x invX invZ⟩

private lemma localY_mem (invX invZ : Bool) :
    modelLocalY invX ∈ modelChartAlgebra invX invZ :=
  ⟨_, modelChartMap_y invX invZ⟩

private lemma localZ_mem (invX invZ : Bool) :
    modelLocalZ invZ ∈ modelChartAlgebra invX invZ :=
  ⟨_, modelChartMap_z invX invZ⟩

private lemma chartAlgebra_le {V : Subalgebra ℂ ModelField} (invX invZ : Bool)
    (hx : modelLocalX invX ∈ V) (hy : modelLocalY invX ∈ V) (hz : modelLocalZ invZ ∈ V) :
    modelChartAlgebra invX invZ ≤ V := by
  rintro _ ⟨⟨a, b⟩, rfl⟩
  let f := modelChartMap invX invZ
  let C0 := algebraMap ChartBase (ModelChart invX)
  have hpoly (a : ChartBase) : f (C0 a) ∈ V := by
    induction a using Polynomial.induction_on' with
    | add p q hp hq => simpa only [map_add] using V.add_mem hp hq
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow]
      refine V.mul_mem ?_ (V.pow_mem ((modelChartMap_x invX invZ).symm ▸ hx) n)
      induction c using Polynomial.induction_on' with
      | add p q hp hq => simpa only [map_add] using V.add_mem hp hq
      | monomial n c =>
        rw [← C_mul_X_pow_eq_monomial]
        simp only [map_mul, map_pow]
        refine V.mul_mem ?_ (V.pow_mem ((modelChartMap_z invX invZ).symm ▸ hz) n)
        change f (algebraMap ℂ (ModelChart invX) c) ∈ V
        rw [modelChartMap_C]
        exact V.algebraMap_mem c
  change f (⟨a, b⟩ : ModelChart invX) ∈ V
  rw [QuadraticAlgebra.mk_eq_add_smul_omega, Algebra.smul_def, map_add, map_mul]
  exact V.add_mem (hpoly a) (V.mul_mem (hpoly b) ((modelChartMap_y invX invZ).symm ▸ hy))

private def modelLocalGen (invX invZ : Bool) (i : Fin 10) : ModelField :=
  let x := modelLocalX invX
  let y := modelLocalY invX
  let z := modelLocalZ invZ
  let row : Fin 5 → ModelField := if invX then ![x ^ 3, x ^ 2, x, 1, y] else ![1, x, x ^ 2, x ^ 3, y]
  Fin.addCases (fun j => row j * if invZ then z else 1)
    (fun j => row j * if invZ then 1 else z) i

set_option maxHeartbeats 2000000 in
private lemma modelGen_div (invX invZ : Bool) (i : Fin 10) :
    modelGen i / modelGen (modelIndex invX invZ) = modelLocalGen invX invZ i := by
  cases invX <;> cases invZ <;> fin_cases i <;>
    simp [modelGen, modelIndex, modelLocalGen, modelLocalX, modelLocalY, modelLocalZ, Fin.addCases,
      modelX_ne_zero, modelZ_ne_zero] <;>
    field_simp [modelX_ne_zero, modelZ_ne_zero] <;> ring

set_option maxHeartbeats 800000 in
private lemma modelLocalGen_mem (invX invZ : Bool) (i : Fin 10) :
    modelLocalGen invX invZ i ∈ modelChartAlgebra invX invZ := by
  let V := modelChartAlgebra invX invZ
  have hx : modelLocalX invX ∈ V := localX_mem invX invZ
  have hy : modelLocalY invX ∈ V := localY_mem invX invZ
  have hz : modelLocalZ invZ ∈ V := localZ_mem invX invZ
  change modelLocalGen invX invZ i ∈ V
  cases invX <;> cases invZ <;> fin_cases i <;>
    simp only [modelLocalGen, Bool.false_eq_true, if_false, if_true, Fin.addCases] <;>
    first | exact V.mul_mem (V.pow_mem hx _) hz | exact V.mul_mem hx hz |
      exact V.mul_mem hy hz | exact V.mul_mem V.one_mem hz |
      exact V.mul_mem (V.pow_mem hx _) V.one_mem | exact V.mul_mem hx V.one_mem |
      exact V.mul_mem hy V.one_mem | exact V.mul_mem V.one_mem V.one_mem

set_option maxHeartbeats 800000 in
private lemma modelChartAlgebra_ratios (invX invZ : Bool) :
    modelChartAlgebra invX invZ = Algebra.adjoin ℂ
      (Set.range fun i => modelGen i / modelGen (modelIndex invX invZ)) := by
  let V := Algebra.adjoin ℂ (Set.range fun i => modelGen i / modelGen (modelIndex invX invZ))
  have hmem (i : Fin 10) : modelLocalGen invX invZ i ∈ V := by
    rw [← modelGen_div]
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  apply le_antisymm
  · apply chartAlgebra_le
    · have h := hmem (if invZ then if invX then 7 else 6 else if invX then 2 else 1)
      cases invX <;> cases invZ <;> simpa [modelLocalGen, Fin.addCases] using h
    · have h := hmem (if invZ then 9 else 4)
      cases invX <;> cases invZ <;> simpa [modelLocalGen, Fin.addCases] using h
    · have h := hmem (modelIndex invX (!invZ))
      change modelLocalZ invZ ∈ V
      cases invX <;> cases invZ <;> simpa [modelIndex, modelLocalGen, Fin.addCases] using h
  · apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    change modelGen i / modelGen (modelIndex invX invZ) ∈ modelChartAlgebra invX invZ
    rw [modelGen_div]
    exact modelLocalGen_mem invX invZ i

section ProjectiveMap

open HomogeneousLocalization

universe u
variable {A B σ τ : Type u} [CommRing A] [CommRing B]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

set_option maxHeartbeats 400000 in
lemma proj_map_closed_chart
    (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (hsurj : ∀ n (y : B), y ∈ ℬ n → ∃ x : A, x ∈ 𝒜 n ∧ f x = y)
    {d : ℕ} (hn : 0 < d) (y : A) (hy : y ∈ 𝒜 d) :
    IsClosedImmersion (Proj.map f hf ∣_ Proj.basicOpen 𝒜 y) := by
  let U := Proj.basicOpen 𝒜 y
  let V := Proj.basicOpen ℬ (f y)
  let F := Proj.map f hf
  change IsClosedImmersion (F ∣_ U)
  have hm : F.resLE U V (by rfl) = F ∣_ U := F.resLE_eq_morphismRestrict (U := U)
  rw [← hm]
  haveI : IsAffine U := (Proj.isAffineOpen_basicOpen 𝒜 y hy hn)
  haveI : IsAffine V := (Proj.isAffineOpen_basicOpen ℬ (f y) (f.2 hy) hn)
  haveI : IsAffine (F ⁻¹ᵁ U).toScheme := (Proj.isAffineOpen_basicOpen ℬ (f y) (f.2 hy) hn)
  apply IsClosedImmersion.of_surjective_of_isAffine
  have haway : Function.Surjective (Away.map f y) := by
    intro z
    obtain ⟨n, w, hw, rfl⟩ := Away.mk_surjective ℬ (f.2 hy) z
    obtain ⟨a, ha, e⟩ := hsurj _ w hw
    refine ⟨Away.mk 𝒜 hy n a ha, ?_⟩
    rw [Away.map_mk]
    congr
  haveI : IsIso (Proj.awayToSection ℬ (f y)) := (Proj.basicOpenIsoAway ℬ _ (f.2 hy) hn).isIso_hom
  have e := Proj.awayToSection_comp_appLE f hf hy
  have h := (ConcreteCategory.bijective_of_isIso (Proj.awayToSection ℬ (f y))).2.comp haway
  have hs : Function.Surjective (fun z => (Proj.awayToSection 𝒜 y ≫ F.appLE U V (by rfl)) z) := by
    rw [e]
    exact h
  change Function.Surjective (fun z => ((F.resLE U V (by rfl)).app ⊤) z)
  erw [Scheme.Hom.resLE_app_top F (show V ≤ F ⁻¹ᵁ U by rfl)]
  have hApp : Function.Surjective (F.appLE U V (by rfl)) :=
    Function.Surjective.of_comp (show Function.Surjective
      ((fun z => F.appLE U V (by rfl) z) ∘ (fun z => Proj.awayToSection 𝒜 y z)) from hs)
  exact (ConcreteCategory.bijective_of_isIso V.topIso.inv).2.comp
    (hApp.comp (ConcreteCategory.bijective_of_isIso U.topIso.hom).2)

set_option maxHeartbeats 400000 in
lemma proj_map_closed
    (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (hsurj : ∀ n (y : B), y ∈ ℬ n → ∃ x : A, x ∈ 𝒜 n ∧ f x = y) :
    IsClosedImmersion (Proj.map f hf) := by
  let v : (Σ i : PNat, 𝒜 i) → A := fun s => s.2.val
  have hcover : (⨆ i, Proj.basicOpen 𝒜 (v i)) = ⊤ := by
    apply Proj.iSup_basicOpen_eq_top
    apply (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr
    intro i hi x hx
    exact Ideal.subset_span ⟨⟨⟨i, hi⟩, ⟨x, hx⟩⟩, rfl⟩
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsClosedImmersion) _ hcover ?_
  intro s
  exact proj_map_closed_chart f hf hsurj s.1.2 (v s) s.2.2

end ProjectiveMap

open CategoryTheory.Limits OMA.S_mo_413831 HomogeneousLocalization

local instance : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 10) ℂ) :=
  MvPolynomial.gradedAlgebra

local instance : GradedAlgebra (MvPolynomial.homogeneousSubmodule Unit ModelField) :=
  MvPolynomial.gradedAlgebra

private abbrev modelGrade := imageGrade (R := ℂ) modelGen
private abbrev modelRing := ImageRing (R := ℂ) modelGen
private abbrev modelT (i : Fin 10) := imageGenerator (R := ℂ) modelGen i
private abbrev modelSurface := Proj modelGrade

private def modelImmersion : modelSurface ⟶ projectiveSpace 9 := by
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 10) ℂ) := MvPolynomial.gradedAlgebra
  exact Proj.map (rangeFactor (projectiveEvaluation (R := ℂ) modelGen))
    (rangeFactor_irrelevant (projectiveEvaluation (R := ℂ) modelGen))

private lemma modelImmersion_closed : IsClosedImmersion modelImmersion := by
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 10) ℂ) := MvPolynomial.gradedAlgebra
  exact proj_map_closed _ _ (rangeGrade_surj (projectiveEvaluation (R := ℂ) modelGen))

private def modelMorphism : modelSurface ⟶ ComplexPoint :=
  modelImmersion ≫ projectiveStructure 9

private def modelOpen (invX invZ : Bool) : modelSurface.Opens :=
  Proj.basicOpen modelGrade (modelT (modelIndex invX invZ))

private lemma modelOpen_affine (invX invZ : Bool) : IsAffineOpen (modelOpen invX invZ) :=
  Proj.isAffineOpen_basicOpen modelGrade (modelT (modelIndex invX invZ))
    (imageGenerator_mem modelGen _) (by decide : 0 < 1)

private abbrev modelValue (invX invZ : Bool) :=
  chartValue (R := ℂ) modelGen (modelIndex invX invZ) (modelIndex_ne_zero invX invZ)

private lemma modelValue_range (invX invZ : Bool) :
    (modelValue invX invZ).range = (modelChartMap invX invZ).range := by
  rw [modelValue, chartValue_range, ← modelChartAlgebra_ratios]
  rfl

private def modelAwayEquiv (invX invZ : Bool) :
    Away modelGrade (modelT (modelIndex invX invZ)) ≃+* ModelChart invX := by
  let a := modelValue invX invZ
  let b := modelChartMap invX invZ
  let ea := RingEquiv.ofBijective a.rangeRestrict
    ⟨fun _ _ h => chartValue_injective modelGen _ _ (congrArg Subtype.val h), a.rangeRestrict_surjective⟩
  let eb := RingEquiv.ofBijective b.rangeRestrict
    ⟨fun _ _ h => modelChartMap_injective invX invZ (congrArg Subtype.val h), b.rangeRestrict_surjective⟩
  exact (ea.trans (RingEquiv.subringCongr (modelValue_range invX invZ))).trans eb.symm

private def modelSections (invX invZ : Bool) :
    Functions (modelOpen invX invZ) ≃+* ModelChart invX :=
  ((Proj.basicOpenIsoAway modelGrade (modelT (modelIndex invX invZ))
    (imageGenerator_mem modelGen _) (by decide : 0 < 1)).symm.commRingCatIsoToRingEquiv).trans
    (modelAwayEquiv invX invZ)

private lemma modelT_polynomial (i : Fin 10) :
    (modelT i : MvPolynomial Unit ModelField) = MvPolynomial.C (modelGen i) * MvPolynomial.X () := by
  change MvPolynomial.aeval _ (MvPolynomial.X i) = _
  exact MvPolynomial.aeval_X _ _

private lemma modelAllOpens_cover : (⨆ i, Proj.basicOpen modelGrade (modelT i)) = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top' _ _ (fun i => ⟨1, imageGenerator_mem modelGen i⟩)
  apply top_unique
  rintro ⟨y, p, rfl⟩ hp
  clear hp
  let A := Algebra.adjoin (modelGrade 0) (Set.range modelT)
  let F := (rangeFactor (projectiveEvaluation (R := ℂ) modelGen)).toRingHom
  change F p ∈ A
  induction p using MvPolynomial.induction_on with
  | C c => exact A.algebraMap_mem ⟨_, imageConstant_mem modelGen c⟩
  | add p q hp hq => rw [map_add]; exact A.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    exact A.mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

private def rowIndex (b : Bool) (i : Fin 5) : Fin 10 := if b then Fin.natAdd 5 i else Fin.castAdd 5 i

private lemma modelT_first_cube (b : Bool) :
    modelT (rowIndex b 1) ^ 3 = modelT (rowIndex b 0) ^ 2 * modelT (rowIndex b 3) := by
  apply Subtype.ext
  change (modelT (rowIndex b 1) : MvPolynomial Unit ModelField) ^ 3 =
    (modelT (rowIndex b 0) : MvPolynomial Unit ModelField) ^ 2 * modelT (rowIndex b 3)
  simp only [modelT_polynomial, mul_pow, ← map_pow, mul_assoc]
  cases b <;> simp [rowIndex, modelGen] <;> ring

private lemma modelT_second_cube (b : Bool) :
    modelT (rowIndex b 2) ^ 3 = modelT (rowIndex b 0) * modelT (rowIndex b 3) ^ 2 := by
  apply Subtype.ext
  change (modelT (rowIndex b 2) : MvPolynomial Unit ModelField) ^ 3 =
    (modelT (rowIndex b 0) : MvPolynomial Unit ModelField) * (modelT (rowIndex b 3) : MvPolynomial Unit ModelField) ^ 2
  simp only [modelT_polynomial, mul_pow, ← map_pow, mul_assoc]
  cases b <;> simp [rowIndex, modelGen] <;> ring

private lemma modelT_square (b : Bool) :
    modelT (rowIndex b 4) ^ 2 = modelT (rowIndex b 3) ^ 2 - modelT (rowIndex b 0) * modelT (rowIndex b 1) := by
  apply Subtype.ext
  change (modelT (rowIndex b 4) : MvPolynomial Unit ModelField) ^ 2 =
    (modelT (rowIndex b 3) : MvPolynomial Unit ModelField) ^ 2 -
    (modelT (rowIndex b 0) : MvPolynomial Unit ModelField) * modelT (rowIndex b 1)
  simp only [modelT_polynomial]
  cases b
  · change (MvPolynomial.C modelY * MvPolynomial.X ()) ^ 2 =
      (MvPolynomial.C (modelX ^ 3) * MvPolynomial.X ()) ^ 2 -
        (MvPolynomial.C (1 : ModelField) * MvPolynomial.X ()) * (MvPolynomial.C modelX * _)
    simp only [mul_pow, ← map_pow, modelY_sq, map_sub, map_one]
    ring
  · change (MvPolynomial.C (modelY * modelZ) * MvPolynomial.X ()) ^ 2 =
      (MvPolynomial.C (modelX ^ 3 * modelZ) * MvPolynomial.X ()) ^ 2 -
        (MvPolynomial.C modelZ * MvPolynomial.X ()) * (MvPolynomial.C (modelX * modelZ) * _)
    simp only [map_mul, mul_pow]
    rw [← MvPolynomial.C_pow, modelY_sq, map_sub]
    simp only [MvPolynomial.C_pow]
    ring

private lemma modelOpens_cover : (⨆ i : Bool × Bool, modelOpen i.1 i.2) = ⊤ := by
  apply top_unique
  intro x hx
  by_contra h
  have hh (i : Bool × Bool) : modelT (modelIndex i.1 i.2) ∈ x.asHomogeneousIdeal := by
    by_contra hn
    exact h (Opens.mem_iSup.mpr ⟨i, hn⟩)
  let J := x.asHomogeneousIdeal.toIdeal
  have hprime : J.IsPrime := x.isPrime
  have hall (b : Bool) (i : Fin 5) : modelT (rowIndex b i) ∈ J := by
    have hz : modelT (rowIndex b 0) ∈ J := by cases b <;> exact hh (false, _)
    have ht : modelT (rowIndex b 3) ∈ J := by cases b <;> exact hh (true, _)
    have hf : modelT (rowIndex b 1) ∈ J := hprime.mem_of_pow_mem 3 (by
      rw [modelT_first_cube]
      exact J.mul_mem_left _ ht)
    have hs : modelT (rowIndex b 2) ∈ J := hprime.mem_of_pow_mem 3 (by
      rw [modelT_second_cube]
      exact J.mul_mem_right _ hz)
    have hy : modelT (rowIndex b 4) ∈ J := hprime.mem_of_pow_mem 2 (by
      rw [modelT_square]
      exact J.sub_mem (by rw [pow_two]; exact J.mul_mem_left _ ht) (J.mul_mem_left _ hf))
    fin_cases i <;> assumption
  have hx' : x ∈ ⨆ i, Proj.basicOpen modelGrade (modelT i) := modelAllOpens_cover.symm ▸ hx
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx'
  change modelT i ∉ J at hi
  exact hi (Fin.addCases (m := 5) (n := 5) (motive := fun k => modelT k ∈ J)
    (hall false) (hall true) i)

private lemma modelProjective : IsComplexProjective modelMorphism :=
  ⟨9, modelImmersion, modelImmersion_closed, rfl⟩

private lemma modelT_ne_zero (i : Fin 10) (h : modelGen i ≠ 0) : modelT i ≠ 0 := by
  intro e
  have hg := congrArg (fun t : modelRing => MvPolynomial.eval (fun _ : Unit => 1)
    (t : MvPolynomial Unit ModelField)) e
  change MvPolynomial.eval (fun _ : Unit => 1) (modelT i : MvPolynomial Unit ModelField) = 0 at hg
  rw [modelT_polynomial, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_one] at hg
  exact h hg

private def modelPoint : ProjectiveSpectrum modelGrade where
  asHomogeneousIdeal := ⊥
  isPrime := by rw [HomogeneousIdeal.toIdeal_bot]; exact Ideal.bot_prime
  not_irrelevant_le := by
    intro h
    have e := h (HomogeneousIdeal.mem_irrelevant_of_mem modelGrade (by decide : 0 < 1)
      (imageGenerator_mem modelGen (modelIndex false false)))
    exact modelT_ne_zero _ (modelIndex_ne_zero false false) (by
      change modelT (modelIndex false false) ∈ (⊥ : HomogeneousIdeal modelGrade).toIdeal at e
      rwa [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at e)

private lemma modelOpen_nonempty (invX invZ : Bool) : Nonempty (modelOpen invX invZ) :=
  ⟨⟨modelPoint, fun h => modelT_ne_zero _ (modelIndex_ne_zero invX invZ)
    (Ideal.mem_bot.mp h)⟩⟩


private lemma modelIntegral : IsIntegral modelSurface := by
  letI : IrreducibleSpace modelSurface := by
    change IrreducibleSpace (ProjectiveSpectrum modelGrade)
    rw [irreducibleSpace_def]
    have h : closure ({modelPoint} : Set (ProjectiveSpectrum modelGrade)) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro y
      apply (ProjectiveSpectrum.le_iff_mem_closure modelGrade modelPoint y).mp
      exact (ProjectiveSpectrum.as_ideal_le_as_ideal modelGrade modelPoint y).mp bot_le
    change IsIrreducible (Set.univ : Set (ProjectiveSpectrum modelGrade))
    rw [← h]
    exact isIrreducible_singleton.closure
  let cover := modelSurface.openCoverOfIsOpenCover (fun i : Bool × Bool => modelOpen i.1 i.2)
    modelOpens_cover
  letI (i : cover.I₀) : IsReduced (cover.X i) := by
    let t := modelT (modelIndex i.1 i.2)
    have ht : t ∈ modelGrade 1 := imageGenerator_mem modelGen (modelIndex i.1 i.2)
    letI : _root_.IsReduced (Away modelGrade t) :=
      isReduced_of_injective (modelValue i.1 i.2) (chartValue_injective _ _ _)
    let e := Proj.basicOpenIsoSpec modelGrade t ht (by decide : 0 < 1)
    haveI : IsIso e.hom := e.isIso_hom
    haveI : IsOpenImmersion e.hom := IsOpenImmersion.of_isIso e.hom
    exact @isReduced_of_isOpenImmersion _ _ e.hom ‹IsOpenImmersion e.hom› inferInstance
  letI : IsReduced modelSurface := IsReduced.of_openCover modelSurface cover
  exact isIntegral_of_irreducibleSpace_of_isReduced _

private def quadMap {R S : Type*} [CommRing R] [CommRing S] {a : R} {b : S}
    (f : R →+* S) (h : f a = b) : QuadraticAlgebra R a 0 →+* QuadraticAlgebra S b 0 where
  toFun x := ⟨f x.re, f x.im⟩
  map_one' := by
    apply QuadraticAlgebra.ext
    · exact map_one _
    · exact map_zero _
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, h]

private abbrev ModelCurveChart := Quad (curvePolynomial ℂ)

private def modelDropZ : Chart →+* ModelCurveChart :=
  quadMap (Polynomial.mapRingHom (Polynomial.constantCoeff : Polynomial ℂ →+* ℂ))
    (by simp [curvePolynomial])

private lemma modelDropZ_surjective : Function.Surjective modelDropZ := by
  rintro ⟨a, b⟩
  have h : (Polynomial.constantCoeff : Polynomial ℂ →+* ℂ).comp C = RingHom.id ℂ := by
    apply RingHom.ext
    intro x
    exact coeff_C_zero
  refine ⟨⟨a.map C, b.map C⟩, ?_⟩
  apply QuadraticAlgebra.ext <;>
    simp [modelDropZ, quadMap, Polynomial.map_map, h]

private lemma modelCurveChart_domain : IsDomain ModelCurveChart := by
  letI : Fact (∀ x : RatFunc ℂ, x ^ 2 ≠ curveParameter ℂ + 0 * x) :=
    ⟨by simpa using curveParameter_nonsquare ℂ⟩
  let K := QuadraticAlgebra (RatFunc ℂ) (curveParameter ℂ) 0
  let f : ModelCurveChart →+* K := quadMap (algebraMap (Polynomial ℂ) (RatFunc ℂ)) rfl
  apply Function.Injective.isDomain f
  intro x y e
  apply QuadraticAlgebra.ext
  · exact IsFractionRing.injective _ _ (congrArg QuadraticAlgebra.re e)
  · exact IsFractionRing.injective _ _ (congrArg QuadraticAlgebra.im e)

private def modelCurveAtZero : ModelCurveChart →ₐ[ℂ] ℂ :=
  quadLift (curvePolynomial ℂ) 0 0 (by simp [curvePolynomial])

private lemma modelDimension : 2 ≤ topologicalKrullDim modelSurface := by
  letI := modelCurveChart_domain
  let z : Chart := algebraMap ChartBase Chart (C X)
  have hz : z ≠ 0 := by
    intro e
    have h := congrArg QuadraticAlgebra.re e
    exact C_ne_zero.mpr X_ne_zero h
  have hx : qx (curvePolynomial ℂ) ≠ 0 := by
    intro e
    exact X_ne_zero (congrArg QuadraticAlgebra.re e)
  have h1 := ringKrullDim_succ_le_of_surjective modelCurveAtZero.toRingHom
    (fun c => ⟨algebraMap ℂ ModelCurveChart c, modelCurveAtZero.commutes c⟩)
    (mem_nonZeroDivisors_of_ne_zero hx) (quadLift_x _ _ _ _)
  have h2 := ringKrullDim_succ_le_of_surjective modelDropZ modelDropZ_surjective
    (mem_nonZeroDivisors_of_ne_zero hz) (show modelDropZ z = 0 by
      ext <;> simp [modelDropZ, quadMap, z])
  rw [ringKrullDim_eq_zero_of_field, zero_add] at h1
  have h3 := (Proj.awayι modelGrade (modelT (modelIndex false false))
    (imageGenerator_mem modelGen _) (by decide : 0 < 1)).isOpenEmbedding.isInducing.topologicalKrullDim_le
  change topologicalKrullDim (PrimeSpectrum (Away modelGrade (modelT (modelIndex false false)))) ≤
    topologicalKrullDim modelSurface at h3
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, (modelAwayEquiv false false).ringKrullDim] at h3
  exact le_trans (by simpa [add_comm, one_add_one_eq_two] using add_le_add_right h1 1) (h2.trans h3)

private lemma modelAwayEquiv_apply (invX invZ : Bool)
    (a : Away modelGrade (modelT (modelIndex invX invZ))) :
    modelChartMap invX invZ (modelAwayEquiv invX invZ a) = modelValue invX invZ a := by
  let b := modelChartMap invX invZ
  let eb := RingEquiv.ofBijective b.rangeRestrict
    ⟨fun _ _ h => modelChartMap_injective invX invZ (congrArg Subtype.val h), b.rangeRestrict_surjective⟩
  let a' := RingEquiv.subringCongr (modelValue_range invX invZ) ((modelValue invX invZ).rangeRestrict a)
  change (eb (eb.symm a')).val = modelValue invX invZ a
  rw [RingEquiv.apply_symm_apply]
  exact RingEquiv.coe_subringCongr_apply _ _

private def modelAmbientConstants : ℂ →+* MvPolynomial.homogeneousSubmodule (Fin 10) ℂ 0 where
  toFun z := ⟨MvPolynomial.C z, MvPolynomial.isHomogeneous_C (Fin 10) z⟩
  map_one' := Subtype.ext (map_one MvPolynomial.C)
  map_mul' x y := Subtype.ext (map_mul MvPolynomial.C x y)
  map_zero' := Subtype.ext (map_zero MvPolynomial.C)
  map_add' x y := Subtype.ext (map_add MvPolynomial.C x y)

private def modelAffineConstants (invX invZ : Bool) :
    ℂ →+* Away modelGrade (modelT (modelIndex invX invZ)) :=
  let i := modelIndex invX invZ
  let A := MvPolynomial.homogeneousSubmodule (Fin 10) ℂ
  let f := rangeFactor (projectiveEvaluation (R := ℂ) modelGen)
  (Away.map f (MvPolynomial.X i)).comp <|
    (fromZeroRingHom A (Submonoid.powers (MvPolynomial.X i))).comp modelAmbientConstants

private lemma modelAffineConstants_apply (invX invZ : Bool) (c : ℂ) :
    modelAffineConstants invX invZ c = chartConstant modelGen (modelIndex invX invZ) c := by
  exact Away.map_mk (rangeFactor (projectiveEvaluation (R := ℂ) modelGen))
    (MvPolynomial.X (modelIndex invX invZ)) (MvPolynomial.isHomogeneous_X ℂ _) 0
    (MvPolynomial.C c) (MvPolynomial.isHomogeneous_C (Fin 10) c)

private lemma modelAwayEquiv_algebraMap (invX invZ : Bool) :
    (modelAwayEquiv invX invZ).toRingHom.comp (modelAffineConstants invX invZ) =
      algebraMap ℂ (ModelChart invX) := by
  apply RingHom.ext
  intro c
  change modelAwayEquiv invX invZ (modelAffineConstants invX invZ c) = _
  apply modelChartMap_injective invX invZ
  rw [modelAwayEquiv_apply, modelChartMap_C, modelAffineConstants_apply, chartValue_constant]

private lemma modelAwayι_morphism (invX invZ : Bool) :
    Proj.awayι modelGrade (modelT (modelIndex invX invZ)) (imageGenerator_mem modelGen _)
      (by decide : 0 < 1) ≫ modelMorphism = Spec.map (CommRingCat.ofHom (modelAffineConstants invX invZ)) := by
  let i := modelIndex invX invZ
  let A := MvPolynomial.homogeneousSubmodule (Fin 10) ℂ
  let f := rangeFactor (projectiveEvaluation (R := ℂ) modelGen)
  let hf := rangeFactor_irrelevant (projectiveEvaluation (R := ℂ) modelGen)
  change Proj.awayι modelGrade (f (MvPolynomial.X i)) (f.2 (MvPolynomial.isHomogeneous_X ℂ i))
    (by decide : 0 < 1) ≫ (Proj.map f hf ≫ (Proj.toSpecZero A ≫
      Spec.map (CommRingCat.ofHom modelAmbientConstants))) = _
  rw [Proj.awayι_comp_map_assoc f hf (by decide : 0 < 1) _ (MvPolynomial.isHomogeneous_X ℂ i)]
  erw [Proj.awayι_toSpecZero_assoc A (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X ℂ i)
    (by decide : 0 < 1), ← Spec.map_comp, ← Spec.map_comp]
  rfl

set_option maxHeartbeats 600000 in
private lemma modelSmooth : Smooth modelMorphism := by
  letI : HasRingHomProperty (@AlgebraicGeometry.Smooth.{0}) RingHom.Smooth := inferInstance
  letI : IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  letI : MorphismProperty.RespectsIso (@AlgebraicGeometry.Smooth.{0}) := by
    rw [HasRingHomProperty.eq_affineLocally (@AlgebraicGeometry.Smooth.{0})]
    exact affineLocally_respectsIso RingHom.Smooth RingHom.Smooth.propertyIsLocal.respectsIso
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @AlgebraicGeometry.Smooth.{0})
    (fun i : Bool × Bool => modelOpen i.1 i.2) modelOpens_cover ?_
  rintro ⟨i, j⟩
  let e := Proj.basicOpenIsoSpec modelGrade (modelT (modelIndex i j)) (imageGenerator_mem modelGen _)
    (by decide : 0 < 1)
  apply (MorphismProperty.cancel_left_of_respectsIso (P := @AlgebraicGeometry.Smooth.{0}) e.inv _).mp
  change Smooth (Proj.awayι modelGrade (modelT (modelIndex i j)) (imageGenerator_mem modelGen _)
    (by decide : 0 < 1) ≫ modelMorphism)
  rw [modelAwayι_morphism]
  let E := (modelAwayEquiv i j).toCommRingCatIso
  apply (MorphismProperty.cancel_left_of_respectsIso (P := @AlgebraicGeometry.Smooth.{0}) (Spec.map E.hom) _).mp
  rw [← Spec.map_comp]
  change Smooth (Spec.map (CommRingCat.ofHom
    ((modelAwayEquiv i j).toRingHom.comp (modelAffineConstants i j))))
  rw [modelAwayEquiv_algebraMap, HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth.{0})]
  change RingHom.Smooth (algebraMap ℂ (ModelChart i))
  rw [RingHom.smooth_algebraMap]
  cases i
  · exact affine_chart_smooth
  · exact infinity_chart_smooth

private abbrev ModelAmbient := MvPolynomial Unit ModelField
private abbrev ModelAmbientField := FractionRing ModelAmbient

private def modelFieldInclusion : ModelField →+* ModelAmbientField :=
  (algebraMap ModelAmbient ModelAmbientField).comp MvPolynomial.C

private def modelGenericInclusion :
    AtPrime modelGrade modelPoint.asHomogeneousIdeal.toIdeal →+* ModelAmbientField :=
  let J := modelPoint.asHomogeneousIdeal.toIdeal
  let f := (algebraMap ModelAmbient ModelAmbientField).comp
    (projectiveEvaluation (R := ℂ) modelGen).toRingHom.range.subtype
  (IsLocalization.lift (M := J.primeCompl) (g := f) (fun s => by
    apply IsUnit.mk0
    change f (s : modelRing) ≠ 0
    intro e
    have e' : (s : modelRing) = 0 := by
      apply Subtype.ext
      apply IsFractionRing.injective ModelAmbient ModelAmbientField
      exact (show algebraMap ModelAmbient ModelAmbientField (s.val : ModelAmbient) = 0 from e).trans (map_zero _).symm
    apply s.property
    rw [e']
    exact J.zero_mem)).comp
      { toFun := HomogeneousLocalization.val
        map_one' := val_one
        map_zero' := val_zero
        map_add' := val_add
        map_mul' := val_mul }

private lemma modelPoint_onChart (i j : Bool) : modelPoint ∈ modelOpen i j :=
  fun h => modelT_ne_zero _ (modelIndex_ne_zero i j) (Ideal.mem_bot.mp h)

set_option maxHeartbeats 600000 in
private lemma modelGenericInclusion_chart (i j : Bool)
    (a : Away modelGrade (modelT (modelIndex i j))) :
    modelGenericInclusion (HomogeneousLocalization.mapId modelGrade
      (Submonoid.powers_le.mpr (modelPoint_onChart i j)) a) = modelFieldInclusion (modelValue i j a) := by
  let k := modelIndex i j
  let t := modelT k
  let J := modelPoint.asHomogeneousIdeal.toIdeal
  obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective modelGrade (imageGenerator_mem modelGen k) a
  rw [chartValue_mk, map_div₀, map_pow]
  change _ = modelFieldInclusion (atOne modelGen b) / modelFieldInclusion (modelGen k) ^ n
  have ht := modelT_polynomial k
  have hb' := atOne_homogeneous (b : ModelAmbient) (n := n)
    (by
      have h := (rangeInclusion (projectiveEvaluation (R := ℂ) modelGen)).2 hb
      have hn : n • (1 : ℕ) = n := by simp
      rw [← hn]
      exact h)
  let s : J.primeCompl := ⟨t ^ n, (Submonoid.powers_le.mpr
    (show t ∈ J.primeCompl from modelPoint_onChart i j)) (show t ^ n ∈ Submonoid.powers t from ⟨n, rfl⟩)⟩
  unfold modelGenericInclusion
  change IsLocalization.lift _ (Localization.mk b s) = _
  rw [Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  change algebraMap ModelAmbient ModelAmbientField (b : ModelAmbient) =
    algebraMap ModelAmbient ModelAmbientField (↑(t ^ n) : ModelAmbient) * _
  rw [show (b : ModelAmbient) = MvPolynomial.C (atOne modelGen b) * MvPolynomial.X () ^ n from hb',
    show (↑(t ^ n) : ModelAmbient) = (MvPolynomial.C (modelGen k) * MvPolynomial.X ()) ^ n from by
      rw [show (↑(t ^ n) : ModelAmbient) = (↑t : ModelAmbient) ^ n from rfl, ht]]
  simp only [modelFieldInclusion, RingHom.comp_apply, map_mul, map_pow]
  have hg : modelFieldInclusion (modelGen k) ≠ 0 :=
    (map_ne_zero_iff _ modelFieldInclusion.injective).mpr (modelIndex_ne_zero i j)
  change algebraMap ModelAmbient ModelAmbientField (MvPolynomial.C (modelGen k)) ≠ 0 at hg
  rw [mul_pow, mul_comm ((algebraMap ModelAmbient ModelAmbientField) (MvPolynomial.C (modelGen k)) ^ n),
    mul_assoc, mul_comm ((algebraMap ModelAmbient ModelAmbientField) (MvPolynomial.C (modelGen k)) ^ n),
    div_mul_cancel₀ _ (pow_ne_zero n hg), mul_comm]

private def modelGermValue : modelSurface.presheaf.stalk modelPoint →+* ModelAmbientField :=
  modelGenericInclusion.comp (Proj.stalkIso modelGrade modelPoint).hom.hom

private lemma modelGermValue_section (i j : Bool) (a : Functions (modelOpen i j)) :
    modelGermValue (modelSurface.presheaf.germ _ modelPoint (modelPoint_onChart i j) a) =
      modelFieldInclusion (modelChartMap i j (modelSections i j a)) := by
  let n := modelIndex i j
  let t := modelT n
  let e := Proj.basicOpenIsoAway modelGrade t (imageGenerator_mem modelGen n) (by decide : 0 < 1)
  obtain ⟨b, rfl⟩ := (ConcreteCategory.bijective_of_isIso e.hom).2 a
  have h : modelSections i j (e.hom b) = modelAwayEquiv i j b := by
    change modelAwayEquiv i j ((e.hom ≫ e.inv) b) = _
    simp
  rw [h, modelAwayEquiv_apply, ← modelGenericInclusion_chart]
  have h' := ConcreteCategory.congr_hom
    (AlgebraicGeometry.ProjectiveSpectrum.Proj.awayToSection_germ modelGrade t modelPoint (modelPoint_onChart i j)) b
  change modelGermValue ((AlgebraicGeometry.ProjectiveSpectrum.Proj.awayToSection modelGrade t ≫
    modelSurface.presheaf.germ _ modelPoint (modelPoint_onChart i j)) b) = _
  refine (congrArg modelGermValue h').trans ?_
  change modelGenericInclusion (((Proj.stalkIso modelGrade modelPoint).inv ≫
    (Proj.stalkIso modelGrade modelPoint).hom) _) = _
  simp
  rfl

local instance : IsIntegral modelSurface := modelIntegral

private abbrev modelCharts (i : Bool × Bool) := modelOpen i.1 i.2

private abbrev modelRes {U V : modelSurface.Opens} (h : V ≤ U) : Functions U →+* Functions V :=
  (modelSurface.presheaf.map (homOfLE h).op).hom

private lemma modelRes_comp {U V W : modelSurface.Opens} (h : V ≤ U) (k : W ≤ V)
    (s : Functions U) : modelRes k (modelRes h s) = modelRes (k.trans h) s := by
  change (modelSurface.presheaf.map (homOfLE h).op ≫
    modelSurface.presheaf.map (homOfLE k).op) s = _
  rw [← Functor.map_comp]
  rfl

private def modelChartHom {U : modelSurface.Opens} (i : Bool × Bool) (h : U ≤ modelCharts i) :
    ModelChart i.1 →+* Functions U :=
  (modelRes h).comp (modelSections i.1 i.2).symm.toRingHom

private def modelCoordX {U : modelSurface.Opens} (i : Bool × Bool) (h : U ≤ modelCharts i) : Functions U :=
  modelChartHom i h (qx (modelPolynomial i.1))

private def modelCoordY {U : modelSurface.Opens} (i : Bool × Bool) (h : U ≤ modelCharts i) : Functions U :=
  modelChartHom i h (qy (modelPolynomial i.1))

private def modelBezoutU (i : Bool) : ModelChart i :=
  if i then algebraMap ℂ _ (1 / 4) else
    -(9 * algebraMap ℂ _ (1 / 5)) * qx (modelPolynomial i) ^ 4

private def modelBezoutV (i : Bool) : ModelChart i :=
  if i then -algebraMap ℂ _ (1 / 5) * qx (modelPolynomial i) else
    algebraMap ℂ _ (1 / 5) * (6 * qx (modelPolynomial i) ^ 5 - 5)

private def modelEquation {R : Type*} [Ring R] (i : Bool) (x : R) : R :=
  if i then 1 - x ^ 5 else x ^ 6 - x

private def modelEquation' {R : Type*} [Ring R] (i : Bool) (x : R) : R :=
  if i then -(5 * x ^ 4) else 6 * x ^ 5 - 1

private lemma modelCoordY_sq {U : modelSurface.Opens} (i : Bool × Bool) (h : U ≤ modelCharts i) :
    modelCoordY i h ^ 2 = modelEquation i.1 (modelCoordX i h) := by
  rcases i with ⟨b, j⟩
  cases b
  · let p := modelPolynomial false
    have e := qy_mul p
    change qy p * qy p = (aeval (qx p)) (X ^ 6 - X) at e
    rw [map_sub, map_pow, aeval_X] at e
    have m := congrArg (modelChartHom (false,j) h) e
    change modelChartHom (false,j) h (qy p * qy p) =
      modelChartHom (false,j) h (qx p ^ 6 - qx p) at m
    rw [map_mul, map_sub, map_pow] at m
    simpa only [modelCoordY, modelCoordX, modelEquation, Bool.false_eq_true, if_false, pow_two] using m
  · let p := modelPolynomial true
    have e := qy_mul p
    change qy p * qy p = (aeval (qx p)) (1 - X ^ 5) at e
    rw [map_sub, map_one, map_pow, aeval_X] at e
    have m := congrArg (modelChartHom (true,j) h) e
    change modelChartHom (true,j) h (qy p * qy p) =
      modelChartHom (true,j) h (1 - qx p ^ 5) at m
    rw [map_mul, map_sub, map_one, map_pow] at m
    simpa only [modelCoordY, modelCoordX, modelEquation, if_true, pow_two] using m

private lemma modelBezout {U : modelSurface.Opens} (i : Bool × Bool) (h : U ≤ modelCharts i) :
    4 * modelCoordY i h ^ 2 * modelChartHom i h (modelBezoutU i.1) +
      modelChartHom i h (modelBezoutV i.1) * modelEquation' i.1 (modelCoordX i h) = 1 := by
  rw [modelCoordY_sq]
  let g := (modelChartHom i h).comp (algebraMap ℂ (ModelChart i.1))
  have h4 : 4 * g (1 / 4) = 1 := by
    rw [← map_ofNat g 4, ← map_mul, ← map_one g]
    norm_num
  have h5 : 5 * g (1 / 5) = 1 := by
    rw [← map_ofNat g 5, ← map_mul, ← map_one g]
    norm_num
  rcases i with ⟨b, j⟩
  cases b
  · change 4 * (modelCoordX (false, j) h ^ 6 - modelCoordX (false, j) h) *
      modelChartHom (false, j) h (-(9 * algebraMap ℂ _ (1 / 5)) * _) +
      modelChartHom (false, j) h (algebraMap ℂ _ (1 / 5) * _) *
      (6 * modelCoordX (false, j) h ^ 5 - 1) = 1
    simp only [map_mul, map_neg, map_ofNat, map_pow, map_sub]
    let x := modelCoordX (false, j) h
    change 4 * (x ^ 6 - x) * (-(9 * g (1 / 5)) * x ^ 4) +
      g (1 / 5) * (6 * x ^ 5 - 5) * (6 * x ^ 5 - 1) = 1
    linear_combination h5
  · change 4 * (1 - modelCoordX (true, j) h ^ 5) * g (1 / 4) +
      modelChartHom (true, j) h (-algebraMap ℂ _ (1 / 5) * _) *
      (-(5 * modelCoordX (true, j) h ^ 4)) = 1
    simp only [map_mul, map_neg]
    change 4 * (1 - modelCoordX (true, j) h ^ 5) * g (1 / 4) +
      (-g (1 / 5) * modelCoordX (true, j) h) * (-(5 * modelCoordX (true, j) h ^ 4)) = 1
    linear_combination (1 - modelCoordX (true, j) h ^ 5) * h4 +
      modelCoordX (true, j) h ^ 5 * h5

private lemma derivation_mul {X : Scheme} {f : X ⟶ ComplexPoint} {U : X.Opens}
    (D : VectorField f U) (x y : Functions U) :
    (D.derivation U le_rfl).d (x * y) =
      x * (D.derivation U le_rfl).d y + y * (D.derivation U le_rfl).d x :=
  (D.derivation U le_rfl).d_mul x y

private lemma derivation_pow {X : Scheme} {f : X ⟶ ComplexPoint} {U : X.Opens}
    (D : VectorField f U) (x : Functions U) (n : ℕ) :
    (D.derivation U le_rfl).d (x ^ n) =
      n * x ^ (n - 1) * (D.derivation U le_rfl).d x := by
  have h1 := (D.derivation U le_rfl).d_map 1
  rw [(constantsOn f U).hom.map_one] at h1
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [pow_succ, derivation_mul, ih]
      simp only [Nat.succ_sub_one, Nat.cast_succ]
      rw [pow_succ x n]
      ring


private abbrev modelDeriv {U : modelSurface.Opens} (D : VectorField modelMorphism U) :
    Functions U → Functions U := (D.derivation U le_rfl).d

private def modelOmega {U : modelSurface.Opens} (i : Bool × Bool) (h : U ≤ modelCharts i)
    (D : VectorField modelMorphism U) : Functions U :=
  (2 * modelCoordY i h * modelChartHom i h (modelBezoutU i.1)) *
    modelDeriv D (modelCoordX i h) +
    modelChartHom i h (modelBezoutV i.1) * modelDeriv D (modelCoordY i h)

private lemma modelOmega_mul {U : modelSurface.Opens} (i : Bool × Bool) (h : U ≤ modelCharts i)
    (D : VectorField modelMorphism U) :
    2 * modelCoordY i h * modelOmega i h D = modelDeriv D (modelCoordX i h) := by
  let d := D.derivation U le_rfl
  have h1 : d.d 1 = 0 := by simpa using d.d_map 1
  have hsub (a b : Functions U) : d.d (a - b) = d.d a - d.d b := by
    have e := d.d_add (a - b) b
    rw [sub_add_cancel] at e
    exact eq_sub_of_add_eq e.symm
  have he := congrArg d.d (modelCoordY_sq i h)
  change d.d (_ ^ 2) = d.d _ at he
  rw [derivation_pow] at he
  have hd : 2 * modelCoordY i h * modelDeriv D (modelCoordY i h) =
      modelEquation' i.1 (modelCoordX i h) * modelDeriv D (modelCoordX i h) := by
    rcases i with ⟨b,j⟩
    have hp (x : Functions U) (n : ℕ) : d.d (x ^ n) = n * x ^ (n - 1) * d.d x :=
      derivation_pow D x n
    cases b <;> simp only [modelEquation, modelEquation', if_true, Bool.false_eq_true, if_false,
      hsub, h1, hp, Nat.cast_ofNat] at he ⊢ <;>
      norm_num only [Nat.reduceSub, pow_one] at he <;> exact (by linear_combination he)
  unfold modelOmega
  calc
    _ = (4 * modelCoordY i h ^ 2 * modelChartHom i h (modelBezoutU i.1)) *
        modelDeriv D (modelCoordX i h) +
      modelChartHom i h (modelBezoutV i.1) * (2 * modelCoordY i h * modelDeriv D (modelCoordY i h)) := by ring
    _ = _ := by rw [hd, ← mul_assoc, ← add_mul, modelBezout, one_mul]

private def modelLocalA {U : modelSurface.Opens} (i : Bool × Bool) (h : U ≤ modelCharts i)
    (D : VectorField modelMorphism U) : Functions U :=
  if i.1 then -modelOmega i h D else modelCoordX i h * modelOmega i h D

private def modelLocalB {U : modelSurface.Opens} (i : Bool × Bool) (h : U ≤ modelCharts i)
    (D : VectorField modelMorphism U) : Functions U :=
  if i.1 then -(modelCoordX i h * modelOmega i h D) else modelOmega i h D

private lemma modelChartHom_res {U V : modelSurface.Opens} (i : Bool × Bool) (h : U ≤ modelCharts i)
    (k : V ≤ U) (s : ModelChart i.1) :
    modelRes k (modelChartHom i h s) = modelChartHom i (k.trans h) s :=
  modelRes_comp h k _

private lemma modelOmega_res {U V : modelSurface.Opens} (i : Bool × Bool) (h : U ≤ modelCharts i)
    (k : V ≤ U) (D : VectorField modelMorphism U) :
    modelRes k (modelOmega i h D) = modelOmega i (k.trans h) (D.restrict k) := by
  simp only [modelOmega, modelCoordX, modelCoordY, map_mul, map_add, map_ofNat,
    D.naturality U V le_rfl k, modelChartHom_res]
  rfl

private lemma modelLocalA_res {U V : modelSurface.Opens} (i : Bool × Bool) (h : U ≤ modelCharts i)
    (k : V ≤ U) (D : VectorField modelMorphism U) :
    modelRes k (modelLocalA i h D) = modelLocalA i (k.trans h) (D.restrict k) := by
  unfold modelLocalA
  split <;> simp only [modelCoordX, map_neg, map_mul, modelOmega_res, modelChartHom_res]

private lemma modelLocalB_res {U V : modelSurface.Opens} (i : Bool × Bool) (h : U ≤ modelCharts i)
    (k : V ≤ U) (D : VectorField modelMorphism U) :
    modelRes k (modelLocalB i h D) = modelLocalB i (k.trans h) (D.restrict k) := by
  unfold modelLocalB
  split <;> simp only [modelCoordX, map_neg, map_mul, modelOmega_res, modelChartHom_res]

private lemma modelPoint_isGeneric : IsGenericPoint (show modelSurface from modelPoint) Set.univ := by
  change closure ({modelPoint} : Set (ProjectiveSpectrum modelGrade)) = Set.univ
  apply Set.eq_univ_of_forall
  intro y
  exact (ProjectiveSpectrum.le_iff_mem_closure modelGrade modelPoint y).mp
    ((ProjectiveSpectrum.as_ideal_le_as_ideal modelGrade modelPoint y).mp bot_le)

private lemma modelGeneric_eq : genericPoint modelSurface = modelPoint :=
  (genericPoint_spec modelSurface).eq modelPoint_isGeneric

private def modelEval (U : modelSurface.Opens) [Nonempty U] : Functions U →+* ModelAmbientField :=
  modelGermValue.comp (modelSurface.presheaf.germ U modelPoint
    (modelPoint_isGeneric.mem_open_set_iff U.isOpen |>.mpr (by
      obtain ⟨⟨x, hx⟩⟩ := ‹Nonempty U›
      exact ⟨x, trivial, hx⟩))).hom

private lemma modelEval_injective (U : modelSurface.Opens) [Nonempty U] :
    Function.Injective (modelEval U) := by
  let p : modelSurface := modelPoint
  have hp : genericPoint modelSurface = p := modelGeneric_eq
  have hf : IsField ↥(modelSurface.presheaf.stalk p) := by
    rw [← hp]
    exact isField_stalk_of_closure_mem_irreducibleComponents modelSurface _
      (by simp [irreducibleComponents_eq_singleton])
  letI : IsSimpleRing ↥(modelSurface.presheaf.stalk modelPoint) :=
    (isSimpleRing_iff_isField _).mpr hf
  exact modelGermValue.injective.comp
    (germ_injective_of_isIntegral modelSurface modelPoint _)

private lemma modelEval_chartHom {U : modelSurface.Opens} [Nonempty U]
    (i : Bool × Bool) (h : U ≤ modelCharts i) (a : ModelChart i.1) :
    modelEval U (modelChartHom i h a) = modelFieldInclusion (modelChartMap i.1 i.2 a) := by
  let s := (modelSections i.1 i.2).symm a
  have e := modelSurface.presheaf.germ_res_apply (homOfLE h) modelPoint
    (modelPoint_isGeneric.mem_open_set_iff U.isOpen |>.mpr (by
      obtain ⟨⟨x, hx⟩⟩ := ‹Nonempty U›
      exact ⟨x, trivial, hx⟩)) s
  change modelGermValue (modelSurface.presheaf.germ U modelPoint _ (modelRes h s)) = _
  erw [e, modelGermValue_section]
  rw [RingEquiv.apply_symm_apply]

private lemma modelEval_coordX {U : modelSurface.Opens} [Nonempty U] (i : Bool × Bool) (h : U ≤ modelCharts i) :
    modelEval U (modelCoordX i h) = modelFieldInclusion (modelLocalX i.1) := by
  rw [modelCoordX, modelEval_chartHom, modelChartMap_x]

private lemma modelEval_coordY {U : modelSurface.Opens} [Nonempty U] (i : Bool × Bool) (h : U ≤ modelCharts i) :
    modelEval U (modelCoordY i h) = modelFieldInclusion (modelLocalY i.1) := by
  rw [modelCoordY, modelEval_chartHom, modelChartMap_y]

private lemma modelCoordY_ne_zero {U : modelSurface.Opens} [Nonempty U] (i : Bool × Bool) (h : U ≤ modelCharts i) :
    modelCoordY i h ≠ 0 := by
  have hy : modelY ≠ 0 := by
    intro e
    exact one_ne_zero (congrArg QuadraticAlgebra.im e)
  intro e
  have e' := congrArg (modelEval U) e
  rw [modelEval_coordY, map_zero] at e'
  have e'' := modelFieldInclusion.injective (e'.trans (map_zero _).symm)
  rcases i with ⟨b, j⟩
  cases b
  · exact hy e''
  · exact (mul_ne_zero hy (pow_ne_zero _ (inv_ne_zero modelX_ne_zero))) e''

private lemma modelTwo_ne_zero (U : modelSurface.Opens) [Nonempty U] : (2 : Functions U) ≠ 0 := by
  intro e
  exact two_ne_zero (show (2 : ModelAmbientField) = 0 by
    simpa only [map_ofNat, map_zero] using congrArg (modelEval U) e)

private lemma modelLocal_same {U : modelSurface.Opens} [Nonempty U] (b j k : Bool)
    (h : U ≤ modelCharts (b, j)) (l : U ≤ modelCharts (b, k)) (D : VectorField modelMorphism U) :
    modelLocalA (b, j) h D = modelLocalA (b, k) l D ∧
      modelLocalB (b, j) h D = modelLocalB (b, k) l D := by
  have ex : modelCoordX (b, j) h = modelCoordX (b, k) l :=
    modelEval_injective U (by rw [modelEval_coordX, modelEval_coordX])
  have ey : modelCoordY (b, j) h = modelCoordY (b, k) l :=
    modelEval_injective U (by rw [modelEval_coordY, modelEval_coordY])
  have he : modelOmega (b, j) h D = modelOmega (b, k) l D := by
    apply mul_left_cancel₀ (a := 2 * modelCoordY (b, j) h)
      (mul_ne_zero (modelTwo_ne_zero U) (modelCoordY_ne_zero _ _))
    rw [modelOmega_mul, ex, ← modelOmega_mul (b, k) l D, ey]
  simp [modelLocalA, modelLocalB, ex, he]

private lemma modelLocal_flip {U : modelSurface.Opens} [Nonempty U] (j k : Bool)
    (h : U ≤ modelCharts (false, j)) (l : U ≤ modelCharts (true, k))
    (D : VectorField modelMorphism U) :
    modelLocalA (false, j) h D = modelLocalA (true, k) l D ∧
      modelLocalB (false, j) h D = modelLocalB (true, k) l D := by
  let x := modelCoordX (false, j) h
  let t := modelCoordX (true, k) l
  let y := modelCoordY (false, j) h
  let v := modelCoordY (true, k) l
  let a := modelOmega (false, j) h D
  let b := modelOmega (true, k) l D
  have hx : x * t = 1 := by
    apply modelEval_injective U
    change modelEval U (modelCoordX (false, j) h * modelCoordX (true, k) l) = _
    simp only [map_mul, modelEval_coordX, map_one]
    rw [← map_mul, ← map_one modelFieldInclusion]
    congr 1
    exact mul_inv_cancel₀ modelX_ne_zero
  have hy : v * x ^ 3 = y := by
    apply modelEval_injective U
    change modelEval U (modelCoordY (true, k) l * modelCoordX (false, j) h ^ 3) =
      modelEval U (modelCoordY (false, j) h)
    simp only [map_mul, map_pow, modelEval_coordX, modelEval_coordY]
    rw [← map_pow, ← map_mul]
    congr 1
    simp only [modelLocalX, modelLocalY, if_true, Bool.false_eq_true, if_false]
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ modelX_ne_zero, one_pow, mul_one]
  have hd := congrArg (modelDeriv D) hx
  have h1 : modelDeriv D 1 = 0 := by simpa using (D.derivation U le_rfl).d_map 1
  have hmul : modelDeriv D (x * t) = x * modelDeriv D t + t * modelDeriv D x :=
    derivation_mul D x t
  have hxa : 2 * y * a = modelDeriv D x := modelOmega_mul (false, j) h D
  have htb : 2 * v * b = modelDeriv D t := modelOmega_mul (true, k) l D
  rw [hmul, h1, ← hxa, ← htb] at hd
  have hn : 2 * v * x ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero (modelTwo_ne_zero U) (modelCoordY_ne_zero _ _))
    intro e
    rw [e, zero_mul] at hx
    exact zero_ne_one hx
  have hb : b = -(x * a) := by
    apply eq_neg_of_add_eq_zero_left
    apply (mul_eq_zero.mp _).resolve_left hn
    calc
      (2 * v * x) * (b + x * a) = x * (2 * v * b) + t * (2 * y * a) := by
        rw [← hy]
        linear_combination -(2 * v * x ^ 2 * a) * hx
      _ = 0 := hd
  change x * a = -b ∧ a = -(t * b)
  rw [hb, neg_neg]
  constructor
  · rfl
  · rw [mul_neg, neg_neg, ← mul_assoc, mul_comm t x, hx, one_mul]

private lemma modelLocal_agree {U : modelSurface.Opens} (i j : Bool × Bool)
    (h : U ≤ modelCharts i) (l : U ≤ modelCharts j) (D : VectorField modelMorphism U) :
    modelLocalA i h D = modelLocalA j l D ∧ modelLocalB i h D = modelLocalB j l D := by
  by_cases hn : Nonempty U
  · rcases i with ⟨b,m⟩
    rcases j with ⟨c,k⟩
    cases b <;> cases c
    · exact modelLocal_same false _ _ _ _ _
    · exact modelLocal_flip _ _ _ _ _
    · obtain ⟨ha,hb⟩ := modelLocal_flip _ _ l h D
      exact ⟨ha.symm, hb.symm⟩
    · exact modelLocal_same true _ _ _ _ _
  · exact ⟨sections_eq_of_germ (fun [_] => (hn inferInstance).elim),
      sections_eq_of_germ (fun [_] => (hn inferInstance).elim)⟩

private abbrev modelPiece (U : modelSurface.Opens) (i : Bool × Bool) := U ⊓ modelCharts i

private lemma modelPiece_cover (U : modelSurface.Opens) : U ≤ ⨆ i, modelPiece U i := by
  intro x hx
  have htop : x ∈ ⨆ i, modelCharts i := by rw [modelOpens_cover]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp htop
  exact Opens.mem_iSup.mpr ⟨i, hx, hi⟩

private lemma modelExt {U : modelSurface.Opens} {s t : Functions U}
    (h : ∀ i : Bool × Bool, modelRes (inf_le_left : modelPiece U i ≤ U) s =
      modelRes (inf_le_left : modelPiece U i ≤ U) t) : s = t := by
  apply TopCat.Presheaf.IsSheaf.section_ext modelSurface.sheaf.2
  intro x hx
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (modelPiece_cover U hx)
  exact ⟨modelPiece U i, inf_le_left, hi, h i⟩

private def modelLocalEval {U : modelSurface.Opens} (first : Bool)
    (i : Bool × Bool) (h : U ≤ modelCharts i) (D : VectorField modelMorphism U) : Functions U :=
  if first then modelLocalA i h D else modelLocalB i h D

private lemma modelLocalEval_res {U V : modelSurface.Opens} (first : Bool)
    (i : Bool × Bool) (h : U ≤ modelCharts i) (k : V ≤ U) (D : VectorField modelMorphism U) :
    modelRes k (modelLocalEval first i h D) =
      modelLocalEval first i (k.trans h) (D.restrict k) := by
  cases first
  · exact modelLocalB_res i h k D
  · exact modelLocalA_res i h k D

private lemma modelLocalEval_agree {U : modelSurface.Opens} (first : Bool)
    (i j : Bool × Bool) (h : U ≤ modelCharts i) (l : U ≤ modelCharts j)
    (D : VectorField modelMorphism U) :
    modelLocalEval first i h D = modelLocalEval first j l D := by
  cases first
  · exact (modelLocal_agree i j h l D).2
  · exact (modelLocal_agree i j h l D).1

private lemma modelLocalEval_linear {U : modelSurface.Opens} (first : Bool)
    (i : Bool × Bool) (h : U ≤ modelCharts i) (a : Functions U)
    (D₁ D₂ D₃ : VectorField modelMorphism U)
    (hd : ∀ s, modelDeriv D₃ s = a * modelDeriv D₁ s + modelDeriv D₂ s) :
    modelLocalEval first i h D₃ =
      a * modelLocalEval first i h D₁ + modelLocalEval first i h D₂ := by
  have ho : modelOmega i h D₃ = a * modelOmega i h D₁ + modelOmega i h D₂ := by
    simp only [modelOmega, hd]
    ring
  rcases i with ⟨b,j⟩
  cases first <;> cases b <;>
    simp only [modelLocalEval, modelLocalA, modelLocalB, Bool.false_eq_true, if_true, if_false, ho] <;> ring

private lemma modelGlue_exists (first : Bool) (U : modelSurface.Opens) (D : VectorField modelMorphism U) :
    ∃ s : Functions U, ∀ i : Bool × Bool,
      modelRes (inf_le_left : modelPiece U i ≤ U) s =
        modelLocalEval first i inf_le_right (D.restrict (inf_le_left : modelPiece U i ≤ U)) := by
  have h := modelSurface.sheaf.existsUnique_gluing' (modelPiece U) U
    (fun _ => homOfLE inf_le_left) (modelPiece_cover U)
    (fun i => modelLocalEval first i inf_le_right (D.restrict (inf_le_left : modelPiece U i ≤ U))) (by
      intro i j
      let ki : modelPiece U i ⊓ modelPiece U j ≤ modelPiece U i := inf_le_left
      let kj : modelPiece U i ⊓ modelPiece U j ≤ modelPiece U j := inf_le_right
      change modelRes ki _ = modelRes kj _
      rw [modelLocalEval_res, modelLocalEval_res]
      exact modelLocalEval_agree first i j (ki.trans inf_le_right) (kj.trans inf_le_right)
        (D.restrict (ki.trans inf_le_left)))
  exact h.exists

private def modelGlue (first : Bool) (U : modelSurface.Opens) (D : VectorField modelMorphism U) : Functions U :=
  (modelGlue_exists first U D).choose

private lemma modelGlue_res (first : Bool) {U : modelSurface.Opens} (D : VectorField modelMorphism U)
    (i : Bool × Bool) :
    modelRes (inf_le_left : modelPiece U i ≤ U) (modelGlue first U D) =
      modelLocalEval first i inf_le_right (D.restrict (inf_le_left : modelPiece U i ≤ U)) :=
  (modelGlue_exists first U D).choose_spec i

private lemma modelGlue_onChart (first : Bool) {U : modelSurface.Opens} (D : VectorField modelMorphism U)
    (i : Bool × Bool) (h : U ≤ modelCharts i) :
    modelGlue first U D = modelLocalEval first i h D := by
  apply modelExt
  intro j
  rw [modelGlue_res, modelLocalEval_res]
  exact modelLocalEval_agree _ _ _ _ _ _

private def modelContraction (first : Bool) : Contraction modelMorphism where
  eval := modelGlue first
  linear U a D₁ D₂ D₃ h := by
    apply modelExt
    intro i
    simp only [map_add, map_mul, modelGlue_res]
    exact modelLocalEval_linear _ _ _ _ _ _ _ (h _ inf_le_left)
  naturality U V k D := by
    apply modelExt
    intro i
    let l : modelPiece V i ≤ modelPiece U i := inf_le_inf_right _ k
    change modelRes (inf_le_left : modelPiece V i ≤ V) (modelRes k _) =
      modelRes (inf_le_left : modelPiece V i ≤ V) _
    rw [modelRes_comp, ← modelRes_comp (inf_le_left : modelPiece U i ≤ U) l,
      modelGlue_res, modelGlue_res, modelLocalEval_res]
    rfl

private lemma modelContractions_commute (U : modelSurface.Opens) (D₁ D₂ : VectorField modelMorphism U) :
    (modelContraction true).eval U D₁ * (modelContraction false).eval U D₂ =
      (modelContraction true).eval U D₂ * (modelContraction false).eval U D₁ := by
  apply modelExt
  intro i
  change modelRes (inf_le_left : modelPiece U i ≤ U) (modelGlue true U D₁ * modelGlue false U D₂) =
    modelRes (inf_le_left : modelPiece U i ≤ U) (modelGlue true U D₂ * modelGlue false U D₁)
  simp only [map_mul, modelGlue_res, modelLocalEval, if_true, Bool.false_eq_true, if_false]
  rcases i with ⟨b,j⟩
  cases b <;> simp only [modelLocalA, modelLocalB, if_true, Bool.false_eq_true, if_false] <;> ring

set_option maxHeartbeats 800000 in
private lemma modelSections_constants (i j : Bool) (c : ℂ) :
    modelSections i j (constantsOn modelMorphism (modelOpen i j) c) =
      algebraMap ℂ (ModelChart i) c := by
  let V := modelOpen i j
  let t := modelT (modelIndex i j)
  let ht := imageGenerator_mem (R := ℂ) modelGen (modelIndex i j)
  let h1 : 0 < (1 : ℕ) := by decide
  let e := Proj.basicOpenIsoSpec modelGrade t ht h1
  let E := Proj.basicOpenIsoAway modelGrade t ht h1
  let a := CommRingCat.ofHom (modelAffineConstants i j)
  have hi : e.hom ≫ Spec.map a = V.ι ≫ modelMorphism := by
    dsimp [a, e, t, ht, h1]
    rw [← modelAwayι_morphism i j, Proj.awayι]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rfl
  have hι : V.ι.appLE V ⊤ (by
      intro x _
      exact x.2) = V.topIso.inv := by
    erw [Scheme.Opens.ι_appLE]
    rfl
  have hleft : constantsOn modelMorphism V ≫ V.topIso.inv =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (V.ι ≫ modelMorphism).appTop := by
    unfold constantsOn
    erw [Category.assoc, ← hι, Scheme.Hom.appLE_comp_appLE]
  have hs : e.hom.appTop = (Scheme.ΓSpecIso _).hom ≫ E.hom ≫ V.topIso.inv :=
    Proj.basicOpenToSpec_app_top modelGrade t
  have hright : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (V.ι ≫ modelMorphism).appTop =
      (a ≫ E.hom) ≫ V.topIso.inv := by
    erw [← hi, Scheme.Hom.comp_appTop, hs, ← Scheme.ΓSpecIso_inv_naturality_assoc]
    simp
    exact (Category.assoc a E.hom V.topIso.inv).symm
  have he : constantsOn modelMorphism V = a ≫ E.hom :=
    (cancel_mono V.topIso.inv).mp (hleft.trans hright)
  have hc := ConcreteCategory.congr_hom he c
  change modelSections i j (constantsOn modelMorphism V c) = _
  rw [hc]
  change modelAwayEquiv i j ((E.hom ≫ E.inv) (modelAffineConstants i j c)) = _
  rw [E.hom_inv_id]
  exact congrArg (fun g : ℂ →+* ModelChart i => g c) (modelAwayEquiv_algebraMap i j)

set_option maxHeartbeats 800000 in
private def modelChartJet : (ModelChart false) →ₐ[Polynomial ℂ] TrivSqZeroExt (ModelChart false) (ModelChart false) :=
  quadLift (modelPolynomial false)
    ⟨(qx (modelPolynomial false)), 2 * qy (modelPolynomial false)⟩
    ⟨qy (modelPolynomial false), 6 * (qx (modelPolynomial false)) ^ 5 - 1⟩ (by
      change _ = (aeval (show TrivSqZeroExt (ModelChart false) (ModelChart false) from
        ⟨qx (modelPolynomial false), 2 * qy (modelPolynomial false)⟩)) (X ^ 6 - X)
      rw [map_sub, map_pow, aeval_X]
      apply Prod.ext
      · change qy _ * qy _ = (qx (modelPolynomial false)) ^ 6 - (qx (modelPolynomial false))
        have h := qy_mul (modelPolynomial false)
        change _ = (aeval (qx (modelPolynomial false))) (X ^ 6 - X) at h
        rwa [map_sub, map_pow, aeval_X] at h
      · let x := qx (modelPolynomial false)
        let y := qy (modelPolynomial false)
        let Xj : TrivSqZeroExt (ModelChart false) (ModelChart false) := ⟨x, 2 * y⟩
        let Yj : TrivSqZeroExt (ModelChart false) (ModelChart false) := ⟨y, 6 * x ^ 5 - 1⟩
        change TrivSqZeroExt.snd (Yj * Yj) = TrivSqZeroExt.snd (Xj ^ 6 - Xj)
        have hp : TrivSqZeroExt.snd (Xj ^ 6) = (6 : ℕ) • (x ^ 5 * (2 * y)) :=
          TrivSqZeroExt.snd_pow Xj 6
        calc
          _ = y * (6 * x ^ 5 - 1) + (6 * x ^ 5 - 1) * y := rfl
          _ = (6 : ℕ) • (x ^ 5 * (2 * y)) - 2 * y := by
            rw [nsmul_eq_mul]
            push_cast
            ring
          _ = _ := congrArg (fun v => v - 2 * y) hp.symm)

private lemma modelChartJet_x : modelChartJet (qx (modelPolynomial false)) =
    ⟨(qx (modelPolynomial false)), 2 * qy (modelPolynomial false)⟩ :=
  quadLift_x _ _ _ _

private lemma modelChartJet_y : modelChartJet (qy (modelPolynomial false)) =
    ⟨qy (modelPolynomial false), 6 * (qx (modelPolynomial false)) ^ 5 - 1⟩ :=
  quadLift_y _ _ _ _

private lemma modelChartJet_fst (a : (ModelChart false)) : (modelChartJet a).fst = a := by
  have h : (TrivSqZeroExt.fstHom (Polynomial ℂ) (ModelChart false) (ModelChart false)).comp modelChartJet =
      AlgHom.id (Polynomial ℂ) (ModelChart false) := by
    apply qxqy_ext
    · exact congrArg TrivSqZeroExt.fst modelChartJet_x
    · exact congrArg TrivSqZeroExt.fst modelChartJet_y
  exact AlgHom.congr_fun h a

private lemma modelChartJet_constants (c : ℂ) :
    (modelChartJet (algebraMap ℂ (ModelChart false) c)).snd = 0 := by
  rw [IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (ModelChart false), modelChartJet.commutes,
    TrivSqZeroExt.algebraMap_eq_inl']
  rfl

private abbrev modelMainOpen := modelOpen false false

set_option maxHeartbeats 800000 in
private def modelAffineD : (ModuleCat.of (Functions modelMainOpen) (Functions modelMainOpen)).Derivation
    (constantsOn modelMorphism modelMainOpen) := by
  let e := modelSections false false
  refine ModuleCat.Derivation.mk (fun s => e.symm (modelChartJet (e s)).snd) ?_ ?_ ?_
  · intro a b
    change e.symm (modelChartJet (e (a + b))).snd =
      e.symm (modelChartJet (e a)).snd + e.symm (modelChartJet (e b)).snd
    rw [map_add, map_add, TrivSqZeroExt.snd_add, map_add]
  · intro a b
    change e.symm (modelChartJet (e (a * b))).snd =
      a * e.symm (modelChartJet (e b)).snd + b * e.symm (modelChartJet (e a)).snd
    simp only [map_mul, TrivSqZeroExt.snd_mul, modelChartJet_fst, op_smul_eq_smul, smul_eq_mul,
      map_add, RingEquiv.symm_apply_apply]
  · intro c
    change e.symm (modelChartJet (modelSections false false
      (constantsOn modelMorphism modelMainOpen c))).snd = 0
    rw [modelSections_constants, modelChartJet_constants, map_zero]

private lemma modelCoordX_main : modelCoordX (false, false) (le_rfl : modelMainOpen ≤ _) =
    (modelSections false false).symm chartX := by
  change modelRes (le_rfl : modelMainOpen ≤ modelMainOpen) _ = _
  simp [modelRes]
  rfl

private lemma modelCoordY_main : modelCoordY (false, false) (le_rfl : modelMainOpen ≤ _) =
    (modelSections false false).symm (qy (modelPolynomial false)) := by
  change modelRes (le_rfl : modelMainOpen ≤ modelMainOpen) _ = _
  simp [modelRes]

local instance : Nonempty modelMainOpen := modelOpen_nonempty false false

private def modelMainVector : VectorField modelMorphism modelMainOpen :=
  affineVectorField (modelOpen_affine false false) modelAffineD

private lemma modelMainOmega :
    modelOmega (false, false) (le_rfl : modelMainOpen ≤ _) modelMainVector = 1 := by
  have hd : modelDeriv modelMainVector (modelCoordX (false, false) (le_rfl : modelMainOpen ≤ _)) =
      2 * modelCoordY (false, false) (le_rfl : modelMainOpen ≤ _) := by
    have hd0 (s : Functions modelMainOpen) :
        modelDeriv modelMainVector s = modelAffineD.d s :=
      affineVectorField_base (modelOpen_affine false false) modelAffineD s
    rw [hd0, modelCoordX_main, modelCoordY_main]
    let e := modelSections false false
    change e.symm (modelChartJet (e (e.symm (qx (modelPolynomial false))))).snd =
      2 * e.symm (qy (modelPolynomial false))
    rw [RingEquiv.apply_symm_apply, modelChartJet_x]
    change e.symm (2 * qy (modelPolynomial false)) = _
    simpa only [map_ofNat] using e.symm.map_mul 2 (qy (modelPolynomial false))
  have h := modelOmega_mul (false, false) (le_rfl : modelMainOpen ≤ _) modelMainVector
  rw [hd] at h
  apply mul_left_cancel₀ (mul_ne_zero (modelTwo_ne_zero modelMainOpen)
    (modelCoordY_ne_zero (false, false) le_rfl))
  simpa only [mul_one] using h

private lemma modelMainEvaluations :
    (modelContraction true).eval modelMainOpen modelMainVector = (modelSections false false).symm chartX ∧
      (modelContraction false).eval modelMainOpen modelMainVector = 1 := by
  change modelGlue true _ _ = _ ∧ modelGlue false _ _ = _
  rw [modelGlue_onChart true modelMainVector (false, false) le_rfl,
    modelGlue_onChart false modelMainVector (false, false) le_rfl]
  simp only [modelLocalEval, modelLocalA, modelLocalB, if_true, Bool.false_eq_true, if_false,
    modelMainOmega, mul_one, modelCoordX_main, and_self]


end ProjectiveSurface

private lemma counterexample :
    ∃ (X : Scheme) (hX : IsIntegral X) (f : X ⟶ ComplexPoint) (_ : Smooth f),
      letI : IsIntegral X := hX
      IsComplexProjective f ∧ 2 ≤ topologicalKrullDim X ∧
        ∃ (E : ModuleSheaf X) (_ : E.IsFinitePresentation) (_ : E.IsLocallyFree)
          (F : RankTwoFrame E) (a b : Contraction f),
          (∀ (U : X.Opens) (D₁ D₂ : VectorField f U),
            a.eval U D₁ * b.eval U D₂ = a.eval U D₂ * b.eval U D₁) ∧
          sheafRank E = 2 ∧
          ∃ (U : X.Opens) (hx : genericPoint X ∈ U) (D : VectorField f U)
            (_ : IsAffineOpen U) (e : Functions U ≃+* Chart),
            a.eval U D = e.symm chartX ∧ b.eval U D = 1 := by
  letI : IsIntegral modelSurface := modelIntegral
  letI : Nonempty modelMainOpen := modelOpen_nonempty false false
  let E := freeTwo modelSurface
  let F := freeTwoFrame modelSurface
  refine ⟨modelSurface, modelIntegral, modelMorphism, modelSmooth, modelProjective,
    modelDimension, E, freeTwo_finitePresentation modelSurface, inferInstance, F,
    modelContraction true, modelContraction false, modelContractions_commute, F.rank,
    modelMainOpen, generic_mem modelMainOpen, modelMainVector, modelOpen_affine false false,
    modelSections false false, modelMainEvaluations⟩

end

end OMA

open OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_413831.main) := by
  intro h
  obtain ⟨X, hX, f, hf, hproj, hdim, E, hEfp, hElf, F, a, b, hcomm, hE, U, hx, D, hU, e, ha, hb⟩ :=
    counterexample
  letI : IsIntegral X := hX
  letI : Smooth f := hf
  letI : E.IsFinitePresentation := hEfp
  letI : E.IsLocallyFree := hElf
  let φ := companionHiggs F a b hcomm
  have hsq (V : X.Opens) (k : V ≤ U) (s : Sections E V) :
      φ.act V (D.restrict k) (φ.act V (D.restrict k) s) =
        X.presheaf.map (homOfLE k).op (e.symm chartX) • s := by
    have h := companion_square F a b hcomm V (D.restrict k) s
    dsimp only at h
    rw [← a.naturality U V k D, ← b.naturality U V k D, ha, hb, map_one, mul_one] at h
    exact h
  obtain ⟨Q, q, _, hepi, hQ, hinv⟩ := h X f hproj hdim E φ 2 hE (by decide) 1
    (by decide) (by decide)
  letI : Epi q := hepi
  obtain ⟨ι, hι⟩ := chart_function_field hU hx e
  refine no_rank_one_quotient φ q hinv hE hQ hx D (e.symm chartX) ?_ hsq
  intro c hc
  exact curve_coordinate_nonsquare (RatFunc ℂ) (ι c)
    (by rw [← map_pow, hc, hι])

