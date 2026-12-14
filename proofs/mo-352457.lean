import OMAStatements.S_mo_352457
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-
Crux, at every universe u. With k := AlgebraicClosure (ULift.{u} ℚ),
prove ∃ G : CommGrp (Over (Spec (CommRingCat.of k))), G.X = CubicBase.C k.
Here CubicBase.C k is the glued cubic over k with charts y² = x³ − x
and v² = −(w³ − w), and transition w = 1/x and v = y/x² on x ≠ 0.
-/

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

universe u

private abbrev ChartIndex := ULift.{u} Bool

private abbrev leftChart : ChartIndex.{u} := ⟨false⟩
private abbrev rightChart : ChartIndex.{u} := ⟨true⟩

section
variable {U : ChartIndex.{u} → Scheme.{u}} {V : Scheme.{u}} (v : ∀ i, V ⟶ U i)

private abbrev twoOverlap (U : ChartIndex.{u} → Scheme.{u}) (V : Scheme.{u}) :
    ChartIndex.{u} → ChartIndex.{u} → Scheme.{u}
  | ⟨false⟩, ⟨false⟩ => U leftChart
  | ⟨true⟩, ⟨true⟩ => U rightChart
  | ⟨false⟩, ⟨true⟩ => V
  | ⟨true⟩, ⟨false⟩ => V

private abbrev twoF : (i j : ChartIndex.{u}) → twoOverlap U V i j ⟶ U i
  | ⟨false⟩, ⟨false⟩ => 𝟙 _
  | ⟨true⟩, ⟨true⟩ => 𝟙 _
  | ⟨false⟩, ⟨true⟩ => v leftChart
  | ⟨true⟩, ⟨false⟩ => v rightChart

private abbrev twoT : (i j : ChartIndex.{u}) → twoOverlap U V i j ⟶ twoOverlap U V j i
  | ⟨false⟩, ⟨false⟩ => 𝟙 _
  | ⟨true⟩, ⟨true⟩ => 𝟙 _
  | ⟨false⟩, ⟨true⟩ => 𝟙 _
  | ⟨true⟩, ⟨false⟩ => 𝟙 _

variable [∀ i, IsOpenImmersion (v i)]

private instance twoF_open (i j : ChartIndex.{u}) : IsOpenImmersion (twoF v i j) := by
  obtain ⟨_ | _⟩ := i <;> obtain ⟨_ | _⟩ := j
  · exact IsOpenImmersion.of_isIso _
  · exact ‹∀ i, IsOpenImmersion (v i)› leftChart
  · exact ‹∀ i, IsOpenImmersion (v i)› rightChart
  · exact IsOpenImmersion.of_isIso _

private def twoT' : (i j k : ChartIndex.{u}) →
    pullback (twoF v i j) (twoF v i k) ⟶ pullback (twoF v j k) (twoF v j i)
  | ⟨false⟩, ⟨false⟩, ⟨false⟩ => (pullbackSymmetry _ _).hom
  | ⟨false⟩, ⟨false⟩, ⟨true⟩ => (pullbackSymmetry _ _).hom
  | ⟨false⟩, ⟨true⟩, ⟨false⟩ => pullback.lift (pullback.fst _ _) (pullback.fst _ _) rfl
  | ⟨false⟩, ⟨true⟩, ⟨true⟩ =>
    pullback.lift (pullback.fst _ _ ≫ v rightChart) (pullback.fst _ _) (Category.comp_id _)
  | ⟨true⟩, ⟨false⟩, ⟨false⟩ =>
    pullback.lift (pullback.fst _ _ ≫ v leftChart) (pullback.fst _ _) (Category.comp_id _)
  | ⟨true⟩, ⟨false⟩, ⟨true⟩ => pullback.lift (pullback.fst _ _) (pullback.fst _ _) rfl
  | ⟨true⟩, ⟨true⟩, ⟨false⟩ => (pullbackSymmetry _ _).hom
  | ⟨true⟩, ⟨true⟩, ⟨true⟩ => (pullbackSymmetry _ _).hom

private def twoGlue : Scheme.GlueData where
  toGlueData :=
    { J := ChartIndex.{u}
      U := U
      V := fun ij => twoOverlap U V ij.1 ij.2
      f := twoF v
      f_id := fun i => by obtain ⟨_ | _⟩ := i <;> infer_instance
      t := twoT
      t_id := fun i => by obtain ⟨_ | _⟩ := i <;> rfl
      t' := twoT' v
      t_fac := fun i j k => by
        obtain ⟨_ | _⟩ := i <;> obtain ⟨_ | _⟩ := j <;> obtain ⟨_ | _⟩ := k <;>
          simp [twoT', twoF, twoT, twoOverlap, leftChart, rightChart,
            pullback.lift_snd, fst_eq_snd_of_mono_eq]
      cocycle := fun i j k => by
        obtain ⟨_ | _⟩ := i <;> obtain ⟨_ | _⟩ := j <;> obtain ⟨_ | _⟩ := k <;>
          apply pullback.hom_ext <;>
          simp [twoT', twoF, twoOverlap, leftChart, rightChart, Category.assoc,
            pullback.lift_snd, pullback.lift_fst, pullback.lift_snd_assoc, pullback.lift_fst_assoc,
            pullback.condition, fst_eq_snd_of_mono_eq] }
  f_open := twoF_open v

private abbrev twoGlued := (twoGlue v).glued
private abbrev twoι (i : ChartIndex.{u}) : U i ⟶ twoGlued v := (twoGlue v).ι i

private lemma two_isPullback : IsPullback (v leftChart) (v rightChart) (twoι v leftChart) (twoι v rightChart) := by
  have h : IsPullback ((twoGlue v).f leftChart rightChart)
      ((twoGlue v).t leftChart rightChart ≫ (twoGlue v).f rightChart leftChart)
      (twoι v leftChart) (twoι v rightChart) :=
    ⟨⟨(twoGlue v).glue_condition leftChart rightChart |>.symm⟩,
      ⟨(twoGlue v).vPullbackConeIsLimit leftChart rightChart⟩⟩
  change IsPullback (v leftChart) (𝟙 V ≫ v rightChart) _ _ at h
  simpa only [Category.id_comp] using h

private lemma twoCondition : v leftChart ≫ twoι v leftChart = v rightChart ≫ twoι v rightChart :=
  (two_isPullback v).w

variable {Y : Scheme.{u}} (g : ∀ i, U i ⟶ Y)
  (hg : v leftChart ≫ g leftChart = v rightChart ≫ g rightChart)

include hg in
private lemma twoDescRefl (i j : ChartIndex.{u}) :
    (twoGlue v).f i j ≫ g i = (twoGlue v).t i j ≫ (twoGlue v).f j i ≫ g j := by
  obtain ⟨_ | _⟩ := i <;> obtain ⟨_ | _⟩ := j <;>
    change _ = 𝟙 _ ≫ _
  · rw [Category.id_comp]
  · change v leftChart ≫ g leftChart = 𝟙 V ≫ v rightChart ≫ g rightChart
    simpa only [Category.id_comp] using hg
  · change v rightChart ≫ g rightChart = 𝟙 V ≫ v leftChart ≫ g leftChart
    simpa only [Category.id_comp] using hg.symm
  · rw [Category.id_comp]

private def twoDesc : twoGlued v ⟶ Y :=
  Multicoequalizer.desc (twoGlue v).toGlueData.diagram _ g fun ij =>
    twoDescRefl v g hg ij.1 ij.2

private lemma twoι_desc (i : ChartIndex.{u}) : twoι v i ≫ twoDesc v g hg = g i :=
  Multicoequalizer.π_desc (twoGlue v).toGlueData.diagram _ _ _ i

private lemma two_hom_ext {g₁ g₂ : twoGlued v ⟶ Y}
    (h : ∀ i, twoι v i ≫ g₁ = twoι v i ≫ g₂) : g₁ = g₂ :=
  Multicoequalizer.hom_ext (twoGlue v).toGlueData.diagram g₁ g₂ h

private lemma twoGlued_cover (x : twoGlued v) :
    x ∈ Set.range (twoι v leftChart) ∨ x ∈ Set.range (twoι v rightChart) := by
  obtain ⟨i, y, hy⟩ := (twoGlue v).ι_jointly_surjective x
  obtain ⟨_ | _⟩ := i
  · exact Or.inl ⟨y, hy⟩
  · exact Or.inr ⟨y, hy⟩
end
section
variable {F : Type u} [CommRing F] (d : Bool) (τ : F)

private abbrev curveScale (d : Bool) (τ : F) := if d then τ else 1

private abbrev curveRhs (d : Bool) {B : Type u} [CommRing B] (T z : B) :=
  if d then z ^ 4 - T ^ 2 else z ^ 3 - T * z

open MvPolynomial in
private def quarticRelation (s : F) : MvPolynomial (Fin 2) F :=
  C (curveScale d τ) * X 1 ^ 2 - C s * curveRhs d (C τ) (X 0)

private abbrev quarticChart (s : F) : Type u :=
  MvPolynomial (Fin 2) F ⧸ Ideal.span {quarticRelation d τ s}

private abbrev quarticVar (s : F) (i : Fin 2) : quarticChart d τ s :=
  Ideal.Quotient.mk _ (MvPolynomial.X i)

private lemma quarticEquation (s : F) :
    algebraMap F (quarticChart d τ s) (curveScale d τ) * quarticVar d τ s 1 ^ 2 =
      algebraMap F (quarticChart d τ s) s * curveRhs d (algebraMap F (quarticChart d τ s) τ) (quarticVar d τ s 0) := by
  have h : Ideal.Quotient.mk (Ideal.span {quarticRelation d τ s}) (quarticRelation d τ s) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have he : Ideal.Quotient.mk (Ideal.span {quarticRelation d τ s})
      (MvPolynomial.C (curveScale d τ) * MvPolynomial.X 1 ^ 2 -
        MvPolynomial.C s * curveRhs d (MvPolynomial.C τ) (MvPolynomial.X 0)) = 0 := h
  have hc (c : F) : Ideal.Quotient.mk (Ideal.span {quarticRelation d τ s}) (MvPolynomial.C c) =
      algebraMap F (quarticChart d τ s) c := rfl
  cases d <;> simpa only [curveRhs, Bool.false_eq_true, if_false, if_true, map_sub, map_mul,
    map_pow, hc, quarticVar, sub_eq_zero] using he

section
variable {B : Type u} [CommRing B] [Algebra F B]

private def quarticHom (s : F) (z q : B)
    (h : algebraMap F B (curveScale d τ) * q ^ 2 =
      algebraMap F B s * curveRhs d (algebraMap F B τ) z) : quarticChart d τ s →ₐ[F] B :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![z, q]) (by
    have he : MvPolynomial.aeval ![z, q] (quarticRelation d τ s) = 0 := by
      cases d <;> simpa [quarticRelation, curveRhs, sub_eq_zero] using h
    intro a ha
    rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
    rw [map_mul, he, zero_mul])

@[simp] private lemma quarticHom_var_zero (s : F) (z q : B) (h) :
    quarticHom d τ s z q h (quarticVar d τ s 0) = z := by
  change MvPolynomial.aeval ![z,q] (MvPolynomial.X 0) = z
  simp

@[simp] private lemma quarticHom_var_one (s : F) (z q : B) (h) :
    quarticHom d τ s z q h (quarticVar d τ s 1) = q := by
  change MvPolynomial.aeval ![z,q] (MvPolynomial.X 1) = q
  simp

private lemma quarticHom_ext (s : F) (a b : quarticChart d τ s →ₐ[F] B)
    (h0 : a (quarticVar d τ s 0) = b (quarticVar d τ s 0)) (h1 : a (quarticVar d τ s 1) = b (quarticVar d τ s 1)) :
    a = b := by
  have h : a.comp (Ideal.Quotient.mkₐ _ _) = b.comp (Ideal.Quotient.mkₐ _ _) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · exact h0
    · exact h1
  ext x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective F (Ideal.span {quarticRelation d τ s}) x
  exact DFunLike.congr_fun h y
end

end

section
variable {F : Type u} [Field F] (d : Bool) (τ : F) (ht : τ ≠ 0)

private abbrev quarticAway (s : F) := Localization.Away (quarticVar d τ s 0)

private abbrev awayMap (s : F) : quarticChart d τ s →+* quarticAway d τ s :=
  algebraMap (quarticChart d τ s) (Localization.Away (quarticVar d τ s 0))

private abbrev awayVar (s : F) (i : Fin 2) : quarticAway d τ s :=
  awayMap d τ s (quarticVar d τ s i)

private abbrev awayInv (s : F) : quarticAway d τ s :=
  IsLocalization.Away.invSelf (S := quarticAway d τ s) (quarticVar d τ s 0)

private lemma away_mul_inv (s : F) : awayVar d τ s 0 * awayInv d τ s = 1 :=
  IsLocalization.Away.mul_invSelf (S := quarticAway d τ s) (quarticVar d τ s 0)

private lemma away_inv_isUnit (s : F) : IsUnit (awayInv d τ s) :=
  IsUnit.of_mul_eq_one_right (awayVar d τ s 0) (away_mul_inv d τ s)

private def quarticToAway (s : F) : quarticChart d τ (-s) →ₐ[F] quarticAway d τ s :=
  quarticHom d τ (-s) (algebraMap F _ τ * awayInv d τ s)
    (algebraMap F _ τ * awayVar d τ s 1 * (awayInv d τ s)^2) (by
      let T := algebraMap F (quarticAway d τ s) τ
      let A := algebraMap F (quarticAway d τ s) (curveScale d τ)
      let S := algebraMap F (quarticAway d τ s) s
      let Z := awayVar d τ s 0
      let Q := awayVar d τ s 1
      let J := awayInv d τ s
      have hp : A * Q ^ 2 = S * curveRhs d T Z := by
        have he := congrArg (awayMap d τ s) (quarticEquation d τ s)
        cases d <;> simpa only [curveRhs, Bool.false_eq_true, if_false, if_true, map_sub, map_mul,
          map_pow, ← IsScalarTower.algebraMap_apply] using he
      have hp' : Z^4 * J^4 = 1 := by
        rw [← mul_pow, away_mul_inv d τ s, one_pow]
      rw [map_neg]
      change A * (T * Q * J ^ 2) ^ 2 = -S * curveRhs d T (T * J)
      cases d
      · change A * Q ^ 2 = S * (Z ^ 3 - T * Z) at hp
        change A * (T * Q * J ^ 2) ^ 2 = -S * ((T * J) ^ 3 - T * (T * J))
        have h1 : Z * J = 1 := away_mul_inv false τ s
        have h3 : Z ^ 3 * J ^ 3 = 1 := by rw [← mul_pow, h1, one_pow]
        linear_combination T^2 * J^4 * hp + S * T^2 * J * h3 - S * T^3 * J^3 * h1
      · change A * Q ^ 2 = S * (Z ^ 4 - T ^ 2) at hp
        change A * (T * Q * J ^ 2) ^ 2 = -S * ((T * J) ^ 4 - T ^ 2)
        linear_combination T^2 * J^4 * hp + S * T^2 * hp')

include ht in
private lemma quarticToAway_unit (s : F) : IsUnit (quarticToAway d τ s (quarticVar d τ (-s) 0)) := by
  rw [quarticToAway, quarticHom_var_zero]
  exact (IsUnit.map _ (isUnit_iff_ne_zero.mpr ht)).mul (away_inv_isUnit d τ s)

private def quarticTransition (s : F) : quarticAway d τ (-s) →ₐ[F] quarticAway d τ s :=
  IsLocalization.Away.liftAlgHom (S := quarticAway d τ (-s)) (f := quarticToAway d τ s)
    (quarticVar d τ (-s) 0) (quarticToAway_unit d τ ht s)

private lemma quarticTransition_var (s : F) (i : Fin 2) :
    quarticTransition d τ ht s (awayVar d τ (-s) i) = quarticToAway d τ s (quarticVar d τ (-s) i) := by
  exact IsLocalization.Away.lift_eq (S := quarticAway d τ (-s)) (quarticVar d τ (-s) 0)
    (quarticToAway_unit d τ ht s) (quarticVar d τ (-s) i)

private lemma quarticTransition_zero (s : F) :
    quarticTransition d τ ht s (awayVar d τ (-s) 0) = algebraMap F _ τ * awayInv d τ s := by
  rw [quarticTransition_var, quarticToAway, quarticHom_var_zero]

private lemma quarticTransition_one (s : F) :
    quarticTransition d τ ht s (awayVar d τ (-s) 1) = algebraMap F _ τ * awayVar d τ s 1 * (awayInv d τ s)^2 := by
  rw [quarticTransition_var, quarticToAway, quarticHom_var_one]

private lemma quarticTransition_inv (s : F) :
    quarticTransition d τ ht s (awayInv d τ (-s)) = algebraMap F _ τ⁻¹ * awayVar d τ s 0 := by
  have he := congrArg (quarticTransition d τ ht s) (away_mul_inv d τ (-s))
  rw [map_mul, map_one, quarticTransition_zero] at he
  have hu : IsUnit (algebraMap F (quarticAway d τ s) τ * awayInv d τ s) :=
    (IsUnit.map _ (isUnit_iff_ne_zero.mpr ht)).mul (away_inv_isUnit d τ s)
  apply hu.mul_left_cancel
  rw [he]
  have ht : algebraMap F (quarticAway d τ s) τ * algebraMap F (quarticAway d τ s) τ⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ht, map_one]
  linear_combination -(algebraMap F (quarticAway d τ s) τ * algebraMap F (quarticAway d τ s) τ⁻¹) *
    away_mul_inv d τ s - ht

private def quarticBack (s s' : F) (h : s' = -s) : quarticAway d τ s' →ₐ[F] quarticAway d τ s := by
  subst s'
  exact quarticTransition d τ ht s

private lemma quarticBack_zero (s s' : F) (h : s' = -s) :
    quarticBack d τ ht s s' h (awayVar d τ s' 0) = algebraMap F _ τ * awayInv d τ s := by
  subst s'
  exact quarticTransition_zero d τ ht s

private lemma quarticBack_one (s s' : F) (h : s' = -s) :
    quarticBack d τ ht s s' h (awayVar d τ s' 1) = algebraMap F _ τ * awayVar d τ s 1 * awayInv d τ s ^ 2 := by
  subst s'
  exact quarticTransition_one d τ ht s

private lemma quarticBack_inv (s s' : F) (h : s' = -s) :
    quarticBack d τ ht s s' h (awayInv d τ s') = algebraMap F _ τ⁻¹ * awayVar d τ s 0 := by
  subst s'
  exact quarticTransition_inv d τ ht s

private lemma quarticBack_comp (s s' : F) (h : s' = -s) (h' : s = -s') :
    (quarticBack d τ ht s s' h).comp (quarticBack d τ ht s' s h') = AlgHom.id F (quarticAway d τ s) := by
  let T := algebraMap F (quarticAway d τ s) τ
  let U := algebraMap F (quarticAway d τ s) τ⁻¹
  have htu : T * U = 1 := by
    change algebraMap F (quarticAway d τ s) τ * algebraMap F (quarticAway d τ s) τ⁻¹ = 1
    rw [← map_mul, mul_inv_cancel₀ ht, map_one]
  apply IsLocalization.algHom_ext (Submonoid.powers (quarticVar d τ s 0))
  apply quarticHom_ext d τ
  · change quarticBack d τ ht s s' h (quarticBack d τ ht s' s h' (awayVar d τ s 0)) = awayVar d τ s 0
    rw [quarticBack_zero d τ ht _ _ h', map_mul, AlgHom.commutes, quarticBack_inv]
    change T * (U * awayVar d τ s 0) = awayVar d τ s 0
    rw [← mul_assoc, htu, one_mul]
  · change quarticBack d τ ht s s' h (quarticBack d τ ht s' s h' (awayVar d τ s 1)) = awayVar d τ s 1
    rw [quarticBack_one d τ ht _ _ h', map_mul, map_mul, map_pow, AlgHom.commutes,
      quarticBack_one d τ ht, quarticBack_inv]
    change T * (T * awayVar d τ s 1 * awayInv d τ s ^ 2) * (U * awayVar d τ s 0)^2 = awayVar d τ s 1
    have hh : awayInv d τ s * awayVar d τ s 0 = 1 := by rw [mul_comm, away_mul_inv]
    calc
      _ = (T * U)^2 * (awayInv d τ s * awayVar d τ s 0)^2 * awayVar d τ s 1 := by ring
      _ = _ := by rw [htu, hh, one_pow, one_mul, one_mul]

private def quarticAwayEquiv (s s' : F) (h : s' = -s) : quarticAway d τ s' ≃ₐ[F] quarticAway d τ s :=
  AlgEquiv.ofAlgHom (quarticBack d τ ht s s' h) (quarticBack d τ ht s' s (by rw [h, neg_neg]))
    (quarticBack_comp d τ ht s s' h _) (quarticBack_comp d τ ht s' s _ h)

end

section
variable {F : Type u} [Field F] (d : Bool) (τ : F) (ht : τ ≠ 0)

private abbrev quarticSign (i : ChartIndex.{u}) : F := if i.down then -1 else 1

private abbrev quarticPatch (i : ChartIndex.{u}) : Scheme.{u} :=
  Spec (CommRingCat.of (quarticChart d τ (quarticSign i)))

private abbrev quarticOverlap : Scheme.{u} := Spec (CommRingCat.of (quarticAway d τ 1))

private def quarticInclusion : ∀ i, quarticOverlap d τ ⟶ quarticPatch d τ i
  | ⟨false⟩ => Spec.map (CommRingCat.ofHom (awayMap d τ 1))
  | ⟨true⟩ => Spec.map (CommRingCat.ofHom
      ((quarticAwayEquiv d τ ht 1 (-1) rfl).toRingEquiv.toRingHom)) ≫
    Spec.map (CommRingCat.ofHom (awayMap d τ (-1)))

private instance quarticInclusion_open (i) : IsOpenImmersion (quarticInclusion d τ ht i) := by
  obtain ⟨_ | _⟩ := i
  · exact Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of (quarticChart d τ 1))
      (quarticVar d τ 1 0)
  · let e := (quarticAwayEquiv d τ ht 1 (-1) rfl).toRingEquiv.toCommRingCatIso
    change IsOpenImmersion (Spec.map e.hom ≫ Spec.map (CommRingCat.ofHom (awayMap d τ (-1))))
    haveI : IsOpenImmersion (Spec.map e.hom) := IsOpenImmersion.of_isIso _
    haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (awayMap d τ (-1)))) :=
      Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of (quarticChart d τ (-1)))
        (quarticVar d τ (-1) 0)
    exact IsOpenImmersion.comp _ _

private abbrev quarticStruct (i : ChartIndex.{u}) :
    quarticPatch d τ i ⟶ Spec (CommRingCat.of F) :=
  Spec.map (CommRingCat.ofHom (algebraMap F (quarticChart d τ (quarticSign i))))

include ht in
private lemma quartic_agree :
    quarticInclusion d τ ht leftChart ≫ quarticStruct d τ leftChart =
      quarticInclusion d τ ht rightChart ≫ quarticStruct d τ rightChart := by
  change Spec.map (CommRingCat.ofHom (awayMap d τ 1)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap F (quarticChart d τ 1))) =
    (Spec.map (CommRingCat.ofHom (quarticAwayEquiv d τ ht 1 (-1) rfl).toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (awayMap d τ (-1)))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap F (quarticChart d τ (-1))))
  rw [Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change awayMap d τ 1 (algebraMap F (quarticChart d τ 1) c) =
    quarticAwayEquiv d τ ht 1 (-1) rfl (awayMap d τ (-1) (algebraMap F (quarticChart d τ (-1)) c))
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, AlgEquiv.commutes]

private def quarticCurve : Over (Spec (CommRingCat.of F)) :=
  Over.mk (twoDesc (quarticInclusion d τ ht) (quarticStruct d τ) (quartic_agree d τ ht))

private abbrev quarticι (i : ChartIndex.{u}) : quarticPatch d τ i ⟶ (quarticCurve d τ ht).left :=
  twoι (quarticInclusion d τ ht) i

private instance quarticι_open (i) : IsOpenImmersion (quarticι d τ ht i) :=
  (twoGlue (quarticInclusion d τ ht)).ι_isOpenImmersion i

private lemma quarticι_fac (i) : quarticι d τ ht i ≫ (quarticCurve d τ ht).hom = quarticStruct d τ i :=
  twoι_desc (quarticInclusion d τ ht) (quarticStruct d τ) (quartic_agree d τ ht) i

private lemma quartic_cover (x : (quarticCurve d τ ht).left) :
    x ∈ Set.range (quarticι d τ ht leftChart) ∨ x ∈ Set.range (quarticι d τ ht rightChart) :=
  twoGlued_cover (quarticInclusion d τ ht) x

end

section
variable {F : Type u} [Field F] (τ : F) (ht : τ ≠ 0)

private def quarticToCubicHom (s : F) : quarticChart false (1 : F) s →ₐ[F] quarticChart true τ s :=
  quarticHom false 1 s
    (algebraMap F _ τ⁻¹ * quarticVar true τ s 0 ^ 2)
    (algebraMap F _ τ⁻¹ * quarticVar true τ s 0 * quarticVar true τ s 1) (by
      let T := algebraMap F (quarticChart true τ s) τ
      let U := algebraMap F (quarticChart true τ s) τ⁻¹
      let S := algebraMap F (quarticChart true τ s) s
      let Z := quarticVar true τ s 0
      let Q := quarticVar true τ s 1
      have h : T * Q ^ 2 = S * (Z ^ 4 - T ^ 2) := quarticEquation true τ s
      have hu : T * U = 1 := by
        change algebraMap F _ τ * algebraMap F _ τ⁻¹ = 1
        rw [← map_mul, mul_inv_cancel₀ ht, map_one]
      change algebraMap F _ (1 : F) * (U * Z * Q)^2 =
        S * ((U * Z^2)^3 - algebraMap F _ (1 : F) * (U * Z^2))
      rw [map_one, one_mul, one_mul]
      linear_combination U^3 * Z^2 * h - (U^2 * Z^2 * Q^2 + S * U * Z^2 * (T * U + 1)) * hu)

private lemma quarticToCubicHom_zero (s : F) :
    quarticToCubicHom τ ht s (quarticVar false (1 : F) s 0) =
      algebraMap F _ τ⁻¹ * quarticVar true τ s 0 ^ 2 := by
  rw [quarticToCubicHom, quarticHom_var_zero]

private lemma quarticToCubicHom_one (s : F) :
    quarticToCubicHom τ ht s (quarticVar false (1 : F) s 1) =
      algebraMap F _ τ⁻¹ * quarticVar true τ s 0 * quarticVar true τ s 1 := by
  rw [quarticToCubicHom, quarticHom_var_one]

private abbrev quarticToCubicPatch (i : ChartIndex.{u}) :
    quarticPatch true τ i ⟶ quarticPatch false (1 : F) i :=
  Spec.map (CommRingCat.ofHom (quarticToCubicHom τ ht (quarticSign i)).toRingHom)

private lemma chartLocalization_unit (s : F) :
    IsUnit (awayMap true τ s (quarticToCubicHom τ ht s (quarticVar false (1 : F) s 0))) := by
    rw [quarticToCubicHom_zero, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
    apply (IsUnit.map _ (isUnit_iff_ne_zero.mpr (inv_ne_zero ht))).mul
    exact (IsUnit.of_mul_eq_one_right _ ((mul_comm _ _).trans (away_mul_inv true τ s))).pow 2

private def chartLocalization (s : F) :
    quarticAway false (1 : F) s →ₐ[F] quarticAway true τ s :=
  IsLocalization.Away.liftAlgHom (S := quarticAway false (1 : F) s)
    (f := (IsScalarTower.toAlgHom F (quarticChart true τ s) (quarticAway true τ s)).comp
      (quarticToCubicHom τ ht s)) (quarticVar false (1 : F) s 0) (chartLocalization_unit τ ht s)

private lemma chartLocalization_apply (s : F) (a : quarticChart false (1 : F) s) :
    chartLocalization τ ht s (awayMap false (1 : F) s a) =
      awayMap true τ s (quarticToCubicHom τ ht s a) := by
  unfold chartLocalization
  exact IsLocalization.Away.lift_eq (S := quarticAway false (1 : F) s)
    (g := ((IsScalarTower.toAlgHom F (quarticChart true τ s) (quarticAway true τ s)).comp
      (quarticToCubicHom τ ht s)).toRingHom)
    (quarticVar false (1 : F) s 0) (chartLocalization_unit τ ht s) a

private lemma quarticToCubicPatch_over (i : ChartIndex.{u}) :
    quarticToCubicPatch τ ht i ≫ quarticStruct false (1 : F) i = quarticStruct true τ i := by
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact (quarticToCubicHom τ ht (quarticSign i)).commutes

end

section
variable {F : Type u} [Field F] (τ : F) (ht : τ ≠ 0)

private lemma chartLocalization_zero (s : F) :
    chartLocalization τ ht s (awayVar false (1 : F) s 0) =
      algebraMap F _ τ⁻¹ * awayVar true τ s 0 ^ 2 := by
  rw [chartLocalization_apply, quarticToCubicHom_zero, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]

private lemma chartLocalization_one (s : F) :
    chartLocalization τ ht s (awayVar false (1 : F) s 1) =
      algebraMap F _ τ⁻¹ * awayVar true τ s 0 * awayVar true τ s 1 := by
  rw [chartLocalization_apply, quarticToCubicHom_one, map_mul, map_mul, ← IsScalarTower.algebraMap_apply]

private lemma chartLocalization_inv (s : F) :
    chartLocalization τ ht s (awayInv false (1 : F) s) =
      algebraMap F _ τ * awayInv true τ s ^ 2 := by
  let T := algebraMap F (quarticAway true τ s) τ
  let U := algebraMap F (quarticAway true τ s) τ⁻¹
  let Z := awayVar true τ s 0
  let J := awayInv true τ s
  have h := congrArg (chartLocalization τ ht s) (away_mul_inv false (1 : F) s)
  rw [map_mul, map_one, chartLocalization_zero] at h
  have hu : U * T = 1 := by
    change algebraMap F _ τ⁻¹ * algebraMap F _ τ = 1
    rw [← map_mul, inv_mul_cancel₀ ht, map_one]
  have hz : IsUnit Z := IsUnit.of_mul_eq_one_right _ ((mul_comm _ _).trans (away_mul_inv true τ s))
  have hU : IsUnit U := IsUnit.map (algebraMap F (quarticAway true τ s))
    (isUnit_iff_ne_zero.mpr (inv_ne_zero ht))
  apply (hU.mul (hz.pow 2)).mul_left_cancel
  change (U * Z ^ 2) * chartLocalization τ ht s (awayInv false (1 : F) s) =
    (U * Z ^ 2) * (T * J ^ 2)
  rw [h]
  calc
    1 = (U * T) * (Z * J) ^ 2 := by rw [hu, away_mul_inv, one_pow, one_mul]
    _ = _ := by ring

private lemma chartLocalization_agree (s s' : F) (h : s' = -s) :
    (chartLocalization τ ht s).comp (quarticBack false (1 : F) one_ne_zero s s' h) =
      (quarticBack true τ ht s s' h).comp (chartLocalization τ ht s') := by
  let T := algebraMap F (quarticAway true τ s) τ
  let U := algebraMap F (quarticAway true τ s) τ⁻¹
  let J := awayInv true τ s
  let Q := awayVar true τ s 1
  have hu : U * T = 1 := by
    change algebraMap F _ τ⁻¹ * algebraMap F _ τ = 1
    rw [← map_mul, inv_mul_cancel₀ ht, map_one]
  apply IsLocalization.algHom_ext (Submonoid.powers (quarticVar false (1 : F) s' 0))
  apply quarticHom_ext false (1 : F)
  · change chartLocalization τ ht s (quarticBack false 1 one_ne_zero s s' h (awayVar false 1 s' 0)) =
      quarticBack true τ ht s s' h (chartLocalization τ ht s' (awayVar false 1 s' 0))
    rw [quarticBack_zero, map_one, one_mul, chartLocalization_inv, chartLocalization_zero,
      map_mul, map_pow, AlgHom.commutes, quarticBack_zero]
    change T * J ^ 2 = U * (T * J)^2
    calc
      _ = (U * T) * T * J^2 := by rw [hu, one_mul]
      _ = _ := by ring
  · change chartLocalization τ ht s (quarticBack false 1 one_ne_zero s s' h (awayVar false 1 s' 1)) =
      quarticBack true τ ht s s' h (chartLocalization τ ht s' (awayVar false 1 s' 1))
    rw [quarticBack_one, map_one, one_mul, map_mul, map_pow, chartLocalization_one,
      chartLocalization_inv, chartLocalization_one, map_mul, map_mul, AlgHom.commutes,
      quarticBack_zero, quarticBack_one]
    change (U * awayVar true τ s 0 * Q) * (T * J^2)^2 = U * (T * J) * (T * Q * J^2)
    linear_combination U * T^2 * Q * J^3 * away_mul_inv true τ s

private abbrev quarticToCubicOverlap : quarticOverlap true τ ⟶ quarticOverlap false (1 : F) :=
  Spec.map (CommRingCat.ofHom (chartLocalization τ ht 1).toRingHom)

set_option maxHeartbeats 1200000 in
private lemma quarticToCubic_inclusion (i : ChartIndex.{u}) :
    quarticInclusion true τ ht i ≫ quarticToCubicPatch τ ht i =
      quarticToCubicOverlap τ ht ≫ quarticInclusion false (1 : F) one_ne_zero i := by
  obtain ⟨_ | _⟩ := i
  · change Spec.map (CommRingCat.ofHom (awayMap true τ 1)) ≫ quarticToCubicPatch τ ht leftChart =
      quarticToCubicOverlap τ ht ≫ Spec.map (CommRingCat.ofHom (awayMap false (1 : F) 1))
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact fun a => (chartLocalization_apply τ ht 1 a).symm
  · change (Spec.map (CommRingCat.ofHom (quarticBack true τ ht 1 (-1) rfl).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (awayMap true τ (-1)))) ≫ quarticToCubicPatch τ ht rightChart =
      quarticToCubicOverlap τ ht ≫
        (Spec.map (CommRingCat.ofHom (quarticBack false (1 : F) one_ne_zero 1 (-1) rfl).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (awayMap false (1 : F) (-1))))
    rw [Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change quarticBack true τ ht 1 (-1) rfl (awayMap true τ (-1) (quarticToCubicHom τ ht (-1) a)) =
      chartLocalization τ ht 1 (quarticBack false 1 one_ne_zero 1 (-1) rfl (awayMap false 1 (-1) a))
    rw [← chartLocalization_apply]
    exact (DFunLike.congr_fun (chartLocalization_agree τ ht 1 (-1) rfl) _).symm

include ht in
private lemma quarticToCubic_agree :
    quarticInclusion true τ ht leftChart ≫ quarticToCubicPatch τ ht leftChart ≫
        quarticι false (1 : F) one_ne_zero leftChart =
      quarticInclusion true τ ht rightChart ≫ quarticToCubicPatch τ ht rightChart ≫
        quarticι false (1 : F) one_ne_zero rightChart := by
  rw [← Category.assoc, ← Category.assoc, quarticToCubic_inclusion, quarticToCubic_inclusion,
    Category.assoc, Category.assoc]
  exact congrArg (quarticToCubicOverlap τ ht ≫ ·)
    (twoCondition (quarticInclusion false (1 : F) one_ne_zero))

private def quarticToCubicMap : (quarticCurve true τ ht).left ⟶ (quarticCurve false (1 : F) one_ne_zero).left :=
  twoDesc (quarticInclusion true τ ht)
    (fun i => quarticToCubicPatch τ ht i ≫ quarticι false (1 : F) one_ne_zero i)
    (quarticToCubic_agree τ ht)

private lemma quarticToCubicMap_fac (i : ChartIndex.{u}) :
    quarticι true τ ht i ≫ quarticToCubicMap τ ht =
      quarticToCubicPatch τ ht i ≫ quarticι false (1 : F) one_ne_zero i := by
  unfold quarticToCubicMap
  exact twoι_desc (quarticInclusion true τ ht)
    (fun j => quarticToCubicPatch τ ht j ≫ quarticι false (1 : F) one_ne_zero j)
    (quarticToCubic_agree τ ht) i

private def quarticToCubic : quarticCurve true τ ht ⟶ quarticCurve false (1 : F) one_ne_zero :=
  Over.homMk (quarticToCubicMap τ ht) (by
    apply two_hom_ext (quarticInclusion true τ ht)
    intro i
    change quarticι true τ ht i ≫
        (quarticToCubicMap τ ht ≫ (quarticCurve false (1 : F) one_ne_zero).hom) =
      quarticι true τ ht i ≫ (quarticCurve true τ ht).hom
    rw [← Category.assoc, quarticToCubicMap_fac, Category.assoc, quarticι_fac,
      quarticToCubicPatch_over, quarticι_fac])

end

section
variable {F : Type u} [Field F] (τ : F) (ht : τ ≠ 0)

private lemma quarticToCubicRingFinite (s : F) : (quarticToCubicHom τ ht s).toRingHom.Finite := by
  rw [RingHom.finite_iff_isIntegral_and_finiteType]
  constructor
  · let A := quarticChart false (1 : F) s
    let B := quarticChart true τ s
    let f : A →ₐ[F] B := quarticToCubicHom τ ht s
    letI : Algebra A B := f.toRingHom.toAlgebra
    let Z := quarticVar true τ s 0
    let Q := quarticVar true τ s 1
    let x := quarticVar false (1 : F) s 0
    let T := algebraMap F B τ
    let U := algebraMap F B τ⁻¹
    let S := algebraMap F B s
    have hu : T * U = 1 := by
      change algebraMap F B τ * algebraMap F B τ⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ ht, map_one]
    have hx : f x = U * Z ^ 2 := quarticToCubicHom_zero τ ht s
    have hz : Z ^ 2 = f (algebraMap F A τ * x) := by
      rw [map_mul, AlgHom.commutes, hx]
      change Z ^ 2 = T * (U * Z ^ 2)
      rw [← mul_assoc, hu, one_mul]
    have he : T * Q ^ 2 = S * (Z ^ 4 - T ^ 2) := quarticEquation true τ s
    have hq : Q ^ 2 = f (algebraMap F A (s * τ) * (x ^ 2 - 1)) := by
      rw [map_mul, AlgHom.commutes, map_sub, map_pow, map_one, hx, map_mul]
      change Q ^ 2 = S * T * ((U * Z ^ 2)^2 - 1)
      linear_combination U * he - (Q^2 + S * U * Z^4 + S * T) * hu
    have iZ : IsIntegral A Z := by
      apply IsIntegral.of_pow (n := 2) (by decide)
      rw [hz]
      exact isIntegral_algebraMap (x := algebraMap F A τ * x)
    have iQ : IsIntegral A Q := by
      apply IsIntegral.of_pow (n := 2) (by decide)
      rw [hq]
      exact isIntegral_algebraMap (x := algebraMap F A (s * τ) * (x ^ 2 - 1))
    change ∀ b : B, IsIntegral A b
    intro b
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    induction p using MvPolynomial.induction_on with
    | C c =>
      change IsIntegral A (algebraMap F B c)
      rw [← f.commutes]
      exact isIntegral_algebraMap
    | add p q hp hq => simpa only [map_add] using hp.add hq
    | mul_X p i hi =>
      rw [map_mul]
      apply hi.mul
      fin_cases i
      · exact iZ
      · exact iQ
  · apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap F (quarticChart false (1 : F) s))
    have hcomp : (quarticToCubicHom τ ht s).toRingHom.comp (algebraMap F (quarticChart false (1 : F) s)) =
        algebraMap F (quarticChart true τ s) := (quarticToCubicHom τ ht s).comp_algebraMap
    rw [hcomp, RingHom.finiteType_algebraMap]
    infer_instance

private lemma quarticToCubicPatch_finite (i : ChartIndex.{u}) :
    IsFinite (quarticToCubicPatch τ ht i) :=
  (IsFinite.SpecMap_iff _).mpr (quarticToCubicRingFinite τ ht (quarticSign i))

end

section
variable {U : ChartIndex.{u} → Scheme.{u}} {V : Scheme.{u}}
    (v : ∀ i, V ⟶ U i) [∀ i, IsOpenImmersion (v i)]

private lemma two_cross (i j : ChartIndex.{u}) (hne : i ≠ j) (x : U j) :
    twoι v j x ∈ Set.range (twoι v i) ↔ x ∈ Set.range (v j) := by
  have hpb : IsPullback (v i) (v j) (twoι v i) (twoι v j) := by
    obtain ⟨_ | _⟩ := i <;> obtain ⟨_ | _⟩ := j
    · exact (hne rfl).elim
    · exact two_isPullback v
    · exact (two_isPullback v).flip
    · exact (hne rfl).elim
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨p, _, hp⟩ := Scheme.exists_preimage_of_isPullback hpb y x hy
    exact ⟨p, hp⟩
  · rintro ⟨p, rfl⟩
    exact ⟨v i p, by simpa only [Scheme.Hom.comp_apply] using congrArg (fun f => f p) hpb.w⟩

end

section
variable {F : Type u} [Field F] (d : Bool) (τ : F) (ht : τ ≠ 0)

private lemma quarticInclusion_range (i : ChartIndex.{u}) :
    Set.range (quarticInclusion d τ ht i) =
      (PrimeSpectrum.basicOpen (quarticVar d τ (quarticSign i) 0)).1 := by
  obtain ⟨_ | _⟩ := i
  · exact congrArg (fun U : (quarticPatch d τ leftChart).Opens => U.carrier)
      (Scheme.Hom.opensRange_localizationAway (R := .of (quarticChart d τ 1))
        (quarticVar d τ 1 0))
  · let e := (quarticAwayEquiv d τ ht 1 (-1) rfl).toRingEquiv.toCommRingCatIso
    let l := Spec.map (CommRingCat.ofHom (awayMap d τ (-1)))
    change Set.range (Spec.map e.hom ≫ l) = _
    have hs : Function.Surjective (Spec.map e.hom) := (Spec.map e.hom).homeomorph.surjective
    rw [show (⇑(Spec.map e.hom ≫ l)) = l ∘ Spec.map e.hom from rfl, hs.range_comp]
    exact congrArg (fun U : (quarticPatch d τ rightChart).Opens => U.carrier)
      (Scheme.Hom.opensRange_localizationAway (R := .of (quarticChart d τ (-1)))
        (quarticVar d τ (-1) 0))

end

section
variable {F : Type u} [Field F] (τ : F) (ht : τ ≠ 0)

private lemma quarticToCubic_inclusion_mem (i : ChartIndex.{u}) (x : quarticPatch true τ i) :
    quarticToCubicPatch τ ht i x ∈ Set.range (quarticInclusion false (1 : F) one_ne_zero i) ↔
      x ∈ Set.range (quarticInclusion true τ ht i) := by
  rw [quarticInclusion_range, quarticInclusion_range]
  let s : F := quarticSign i
  change (quarticToCubicHom τ ht s (quarticVar false (1 : F) s 0) ∉ x.asIdeal) ↔
    quarticVar true τ s 0 ∉ x.asIdeal
  have hU : IsUnit (algebraMap F (quarticChart true τ s) τ⁻¹) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero ht)).map _
  haveI : x.asIdeal.IsPrime := x.isPrime
  rw [quarticToCubicHom_zero, x.isPrime.mul_mem_left_iff (x.asIdeal.notMem_of_isUnit hU),
    x.isPrime.pow_mem_iff_mem 2 (by decide)]

set_option maxHeartbeats 1000000 in
private lemma quarticToCubic_pullback (i : ChartIndex.{u}) :
    IsPullback (quarticToCubicPatch τ ht i) (quarticι true τ ht i)
      (quarticι false (1 : F) one_ne_zero i) (quarticToCubicMap τ ht) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (quarticToCubicMap_fac τ ht i)
  ext x
  change quarticToCubicMap τ ht x ∈ Set.range (quarticι false (1 : F) one_ne_zero i) ↔
    x ∈ Set.range (quarticι true τ ht i)
  obtain ⟨j, y, rfl⟩ := (twoGlue (quarticInclusion true τ ht)).ι_jointly_surjective x
  change ChartIndex.{u} at j
  change (quarticPatch true τ j).carrier at y
  change quarticToCubicMap τ ht (quarticι true τ ht j y) ∈
      Set.range (quarticι false (1 : F) one_ne_zero i) ↔
    quarticι true τ ht j y ∈ Set.range (quarticι true τ ht i)
  rw [← Scheme.Hom.comp_apply, quarticToCubicMap_fac, Scheme.Hom.comp_apply]
  by_cases hij : i = j
  · subst j
    exact iff_of_true ⟨_, rfl⟩ ⟨_, rfl⟩
  · exact (two_cross (quarticInclusion false (1 : F) one_ne_zero) i j hij
      (quarticToCubicPatch τ ht j y)).trans ((quarticToCubic_inclusion_mem τ ht j y).trans
        (two_cross (quarticInclusion true τ ht) i j hij y).symm)

private lemma quarticToCubic_local (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtTarget P] (hP : ∀ i, P (quarticToCubicPatch τ ht i)) :
    P (quarticToCubicMap τ ht) := by
  refine IsZariskiLocalAtTarget.of_openCover (P := P)
    (twoGlue (quarticInclusion false (1 : F) one_ne_zero)).openCover ?_
  intro i
  change ChartIndex.{u} at i
  let h := quarticToCubic_pullback τ ht i
  change P (pullback.snd (quarticToCubicMap τ ht) (quarticι false (1 : F) one_ne_zero i))
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := P) h.flip.isoPullback.hom,
    h.flip.isoPullback_hom_snd]
  exact hP i

private lemma quarticToCubic_finite : IsFinite (quarticToCubicMap τ ht) := by
  letI := @HasAffineProperty.instIsZariskiLocalAtTarget.{u} @IsFinite _
    IsFinite.instHasAffinePropertyAndIsAffineFiniteCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopHomAppTop
  exact quarticToCubic_local τ ht @IsFinite (quarticToCubicPatch_finite τ ht)

end
private lemma squareZero_mul {C : Type u} [CommRing C] (I : Ideal C)
    (hI : I ^ 2 = ⊥) {x y : C} (hx : x ∈ I) (hy : y ∈ I) : x * y = 0 := by
  have h := Ideal.mul_mem_mul hx hy
  rwa [← pow_two, hI, Ideal.mem_bot] at h

private lemma squareRootPair_lift {C : Type u} [CommRing C] (I : Ideal C) (hI : I ^ 2 = ⊥)
    (a b c α β T z q : C) (hT : 2 * T = 1) (hab : α * a + β * b = 1)
    (hc : a * b = c ^ 2)
    (hz : z ^ 2 - a ∈ I) (hq : q ^ 2 - b ∈ I) (hm : z * q - c ∈ I) :
    ∃ z' q', z' ^ 2 = a ∧ q' ^ 2 = b ∧ z' * q' = c ∧ z' - z ∈ I ∧ q' - q ∈ I := by
  let e := z ^ 2 - a
  let d := q ^ 2 - b
  let j := z * q - c
  let dz := T * (α * z * e + β * (2 * q * j - z * d))
  let dq := T * (β * q * d + α * (2 * z * j - q * e))
  have hdz : dz ∈ I := I.mul_mem_left _ (I.add_mem (I.mul_mem_left _ hz)
    (I.mul_mem_left _ (I.sub_mem (I.mul_mem_left _ hm) (I.mul_mem_left _ hq))))
  have hdq : dq ∈ I := I.mul_mem_left _ (I.add_mem (I.mul_mem_left _ hq)
    (I.mul_mem_left _ (I.sub_mem (I.mul_mem_left _ hm) (I.mul_mem_left _ hz))))
  have hde : d * e = 0 := squareZero_mul I hI hq hz
  have hjj : j * j = 0 := squareZero_mul I hI hm hm
  have hjd : j * d = 0 := squareZero_mul I hI hm hq
  have hje : j * e = 0 := squareZero_mul I hI hm hz
  have hee : e * e = 0 := squareZero_mul I hI hz hz
  have hdd : d * d = 0 := squareZero_mul I hI hq hq
  have hj' : z^2 * d + q^2 * e = 2 * (z*q) * j := by
    dsimp [d,e,j] at *
    linear_combination -hc + hde - hjj
  have hal (w : C) (he : e * w = 0) (hd : d * w = 0) :
      (α * z^2 + β * q^2) * w = w := by
    change (z^2-a) * w = 0 at he
    change (q^2-b) * w = 0 at hd
    linear_combination w * hab + α * he + β * hd
  have h1 : 2*z*dz = e := by
    dsimp [dz]
    linear_combination (α * z^2 * e + β * (2 * (z*q) * j - z^2 * d)) * hT -
      β * hj' + hal e hee hde
  have h2 : 2*q*dq = d := by
    dsimp [dq]
    linear_combination (β * q^2 * d + α * (2 * (z*q) * j - q^2 * e)) * hT -
      α * hj' + hal d (by rw [mul_comm, hde]) hdd
  have h3 : z*dq + q*dz = j := by
    dsimp [dz,dq]
    linear_combination ((α * z^2 + β * q^2) * j) * hT +
      hal j (by rw [mul_comm, hje]) (by rw [mul_comm, hjd])
  have edz : dz * dz = 0 := squareZero_mul I hI hdz hdz
  have edq : dq * dq = 0 := squareZero_mul I hI hdq hdq
  have ed : dz * dq = 0 := squareZero_mul I hI hdz hdq
  refine ⟨z-dz, q-dq, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [e] at h1
    linear_combination -h1 + edz
  · dsimp [d] at h2
    linear_combination -h2 + edq
  · dsimp [j] at h3
    linear_combination -h3 + ed
  · simpa only [sub_sub_cancel_left] using I.neg_mem hdz
  · simpa only [sub_sub_cancel_left] using I.neg_mem hdq

private lemma squareRootPair_unique {C : Type u} [CommRing C] (I : Ideal C) (hI : I ^ 2 = ⊥)
    (z q z' q' α β T : C) (hT : 2 * T = 1) (hab : α * z^2 + β * q^2 = 1)
    (hz : z^2 = z'^2) (hq : q^2 = q'^2) (hm : z*q = z'*q')
    (he : z - z' ∈ I) (hd : q - q' ∈ I) :
    z = z' ∧ q = q' := by
  let e := z - z'
  let d := q - q'
  have hee : e * e = 0 := squareZero_mul I hI he he
  have hdd : d * d = 0 := squareZero_mul I hI hd hd
  have hed : e * d = 0 := squareZero_mul I hI he hd
  have h1 : z * e = 0 := by
    dsimp [e] at *
    linear_combination T * (hz + hee) - z * (z - z') * hT
  have h2 : q * d = 0 := by
    dsimp [d] at *
    linear_combination T * (hq + hdd) - q * (q - q') * hT
  have h3 : z * d + q * e = 0 := by
    dsimp [d,e] at *
    linear_combination hm + hed
  constructor
  · apply sub_eq_zero.mp
    change e = 0
    linear_combination α * z * h1 + β * (q * h3 - z * h2) - e * hab
  · apply sub_eq_zero.mp
    change d = 0
    linear_combination β * q * h2 + α * (z * h3 - q * h1) - d * hab
section
variable {F : Type u} [Field F] (τ : F) (ht : τ ≠ 0)

private lemma quarticToCubic_sq_zero (s : F) :
    quarticVar true τ s 0 ^ 2 =
      quarticToCubicHom τ ht s (algebraMap F _ τ * quarticVar false 1 s 0) := by
  rw [map_mul, AlgHom.commutes, quarticToCubicHom_zero, ← mul_assoc,
    ← map_mul, mul_inv_cancel₀ ht, map_one, one_mul]

private lemma quarticToCubic_sq_one (s : F) :
    quarticVar true τ s 1 ^ 2 =
      quarticToCubicHom τ ht s (algebraMap F _ (s * τ) * (quarticVar false 1 s 0 ^ 2 - 1)) := by
  let B := quarticChart true τ s
  let Z := quarticVar true τ s 0
  let Q := quarticVar true τ s 1
  let T := algebraMap F B τ
  let U := algebraMap F B τ⁻¹
  let S := algebraMap F B s
  have hu : T * U = 1 := by
    change algebraMap F B τ * algebraMap F B τ⁻¹ = 1
    rw [← map_mul, mul_inv_cancel₀ ht, map_one]
  have he : T * Q ^ 2 = S * (Z ^ 4 - T ^ 2) := quarticEquation true τ s
  rw [map_mul, AlgHom.commutes, map_sub, map_pow, map_one, quarticToCubicHom_zero, map_mul]
  change Q ^ 2 = S * T * ((U * Z ^ 2)^2 - 1)
  linear_combination U * he - (Q^2 + S * U * Z^4 + S * T) * hu

private lemma quarticToCubic_mul (s : F) :
    quarticVar true τ s 0 * quarticVar true τ s 1 =
      quarticToCubicHom τ ht s (algebraMap F _ τ * quarticVar false 1 s 1) := by
  have hu : algebraMap F (quarticChart true τ s) τ *
      algebraMap F (quarticChart true τ s) τ⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ht, map_one]
  rw [map_mul, AlgHom.commutes, quarticToCubicHom_one, ← mul_assoc, ← mul_assoc, hu, one_mul]

variable [CharZero F]

set_option maxHeartbeats 1200000 in
private lemma quarticToCubicRingEtale (s : F) (hs : s ≠ 0) :
    (quarticToCubicHom τ ht s).toRingHom.Etale := by
  let A := quarticChart false 1 s
  let B := quarticChart true τ s
  let f : A →ₐ[F] B := quarticToCubicHom τ ht s
  letI : Algebra A B := f.toRingHom.toAlgebra
  letI : IsScalarTower F A B := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  change (algebraMap A B).Etale
  rw [RingHom.etale_algebraMap]
  haveI : Algebra.FiniteType A B := by
    apply RingHom.finiteType_algebraMap.mp
    exact (RingHom.finite_iff_isIntegral_and_finiteType.mp (quarticToCubicRingFinite τ ht s)).2
  haveI : IsNoetherianRing A := inferInstanceAs (IsNoetherianRing (quarticChart false 1 s))
  refine ⟨Algebra.FormallyEtale.iff_comp_bijective.mpr ?_, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  intro C _ _ I hI
  letI : Algebra F C := Algebra.compHom C (algebraMap F A)
  letI : IsScalarTower F A C := IsScalarTower.of_algebraMap_eq' (R := F) (S := A) (A := C) rfl
  let x : A := quarticVar false 1 s 0
  let y : A := quarticVar false 1 s 1
  let Z : B := quarticVar true τ s 0
  let Q : B := quarticVar true τ s 1
  let a : A := algebraMap F A τ * x
  let b : A := algebraMap F A (s * τ) * (x^2 - 1)
  let c : A := algebraMap F A τ * y
  let α : A := algebraMap F A τ⁻¹ * x
  let β : A := -algebraMap F A (s * τ)⁻¹
  let T : A := algebraMap F A ((2 : F)⁻¹)
  have ha : Z^2 = algebraMap A B a := quarticToCubic_sq_zero τ ht s
  have hb : Q^2 = algebraMap A B b := quarticToCubic_sq_one τ ht s
  have hm : Z*Q = algebraMap A B c := quarticToCubic_mul τ ht s
  have hab : α * a + β * b = 1 := by
    have h1 : algebraMap F A τ⁻¹ * algebraMap F A τ = 1 := by
      rw [← map_mul, inv_mul_cancel₀ ht, map_one]
    have h2 : algebraMap F A (s * τ)⁻¹ * algebraMap F A (s * τ) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (mul_ne_zero hs ht), map_one]
    dsimp only [α,a,β,b]
    linear_combination x^2 * h1 - (x^2 - 1) * h2
  have hc : a*b = c^2 := by
    have he : y^2 = algebraMap F A s * (x^3 - x) := by
      simpa only [curveScale, curveRhs, if_false, Bool.false_eq_true, map_one, one_mul] using
        quarticEquation false (1 : F) s
    dsimp only [a,b,c]
    rw [map_mul]
    linear_combination -(algebraMap F A τ)^2 * he
  have hT : 2*T = 1 := by
    rw [show (2 : A) = algebraMap F A 2 from (map_ofNat (algebraMap F A) 2).symm]
    change algebraMap F A 2 * algebraMap F A (2 : F)⁻¹ = 1
    rw [← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  let j := Ideal.Quotient.mkₐ A I
  let m := algebraMap A C
  refine ⟨?_, ?_⟩
  · intro g g' hgg
    have hz : g Z - g' Z ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, sub_eq_zero]
      exact DFunLike.congr_fun hgg Z
    have hq : g Q - g' Q ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, sub_eq_zero]
      exact DFunLike.congr_fun hgg Q
    have h1 (p : B) (n : A) (h : p = algebraMap A B n) (l : B →ₐ[A] C) :
        l p = m n := h ▸ l.commutes n
    have hz₁ (l : B →ₐ[A] C) : (l Z)^2 = m a := by
      simpa only [map_pow] using h1 (Z^2) a ha l
    have hq₁ (l : B →ₐ[A] C) : (l Q)^2 = m b := by
      simpa only [map_pow] using h1 (Q^2) b hb l
    have hm₁ (l : B →ₐ[A] C) : l Z * l Q = m c := by
      simpa only [map_mul] using h1 (Z*Q) c hm l
    have hab' : m α * (g Z)^2 + m β * (g Q)^2 = 1 := by
      rw [hz₁, hq₁, ← map_mul, ← map_mul, ← map_add, hab, map_one]
    have hgZ : (g Z)^2 = (g' Z)^2 := (hz₁ g).trans (hz₁ g').symm
    have hgQ : (g Q)^2 = (g' Q)^2 := (hq₁ g).trans (hq₁ g').symm
    have hgM : g Z * g Q = g' Z * g' Q := (hm₁ g).trans (hm₁ g').symm
    have hT' : 2*m T = 1 := by simpa only [map_mul, map_ofNat, map_one] using congrArg m hT
    obtain ⟨hZ, hQ⟩ := squareRootPair_unique I hI _ _ _ _ _ _ _ hT' hab' hgZ hgQ hgM hz hq
    have hgg' := quarticHom_ext true τ s (g.restrictScalars F) (g'.restrictScalars F) hZ hQ
    exact AlgHom.restrictScalars_injective F hgg'
  · intro g
    obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (g Z)
    obtain ⟨q,hq⟩ := Ideal.Quotient.mk_surjective (g Q)
    have hg (p : B) (n : A) (h : p = algebraMap A B n) : g p = j (m n) := by
      rw [h, AlgHom.commutes, AlgHom.commutes]
    have hz' : z^2 - m a ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change j (z^2 - m a) = 0
      rw [map_sub, map_pow, show j z = g Z from hz, ← map_pow, hg _ _ ha, sub_self]
    have hq' : q^2 - m b ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change j (q^2 - m b) = 0
      rw [map_sub, map_pow, show j q = g Q from hq, ← map_pow, hg _ _ hb, sub_self]
    have hm' : z*q - m c ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change j (z*q - m c) = 0
      rw [map_sub, map_mul, show j z = g Z from hz, show j q = g Q from hq, ← map_mul, hg _ _ hm, sub_self]
    obtain ⟨z',q',hzs,hqs,hzq,hzj,hqj⟩ := squareRootPair_lift I hI
      (m a) (m b) (m c) (m α) (m β) (m T) z q
      (by simpa only [map_mul, map_ofNat, map_one] using congrArg m hT)
      (by simpa only [map_mul, map_add, map_one] using congrArg m hab)
      (by simpa only [map_mul, map_pow] using congrArg m hc) hz' hq' hm'
    have he : algebraMap F C τ * q'^2 =
        algebraMap F C s * (z'^4 - (algebraMap F C τ)^2) := by
      rw [show z'^4 = (z'^2)^2 by ring, hzs, hqs]
      simp only [a,b,m,map_mul,map_sub,map_pow,map_one, ← IsScalarTower.algebraMap_apply]
      ring
    let l : B →ₐ[F] C := quarticHom true τ s z' q' he
    have hza : l Z = z' := quarticHom_var_zero true τ s z' q' he
    have hqa : l Q = q' := quarticHom_var_one true τ s z' q' he
    have hτ : algebraMap F C τ⁻¹ * algebraMap F C τ = 1 := by
      rw [← map_mul, inv_mul_cancel₀ ht, map_one]
    have hh (v : A) : algebraMap F C τ⁻¹ * m (algebraMap F A τ * v) = m v := by
      rw [map_mul, ← IsScalarTower.algebraMap_apply F A C, ← mul_assoc, hτ, one_mul]
    have hl : l.comp f = IsScalarTower.toAlgHom F A C := by
      apply quarticHom_ext false (1 : F)
      · change l (f x) = m x
        rw [quarticToCubicHom_zero, map_mul, map_pow, AlgHom.commutes, hza, hzs]
        exact hh x
      · change l (f y) = m y
        rw [quarticToCubicHom_one, map_mul, map_mul, AlgHom.commutes, hza, hqa, mul_assoc, hzq]
        exact hh y
    let l' : B →ₐ[A] C :=
      { l.toRingHom with commutes' := fun n => DFunLike.congr_fun hl n }
    refine ⟨l', AlgHom.restrictScalars_injective F ?_⟩
    apply quarticHom_ext true τ s
    · change j (l Z) = g Z
      rw [hza, ← hz]
      have h := Ideal.Quotient.eq_zero_iff_mem.mpr hzj
      change j (z' - z) = 0 at h
      rwa [map_sub, sub_eq_zero] at h
    · change j (l Q) = g Q
      rw [hqa, ← hq]
      have h := Ideal.Quotient.eq_zero_iff_mem.mpr hqj
      change j (q' - q) = 0 at h
      rwa [map_sub, sub_eq_zero] at h

private lemma quarticToCubicPatch_etale (i : ChartIndex.{u}) :
    Etale (quarticToCubicPatch τ ht i) :=
  (HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom
    (quarticToCubicHom τ ht (quarticSign i)).toRingHom)).mpr
    (quarticToCubicRingEtale τ ht (quarticSign i) (by obtain ⟨_ | _⟩ := i <;> simp [quarticSign]))

private lemma quarticToCubic_etale : Etale (quarticToCubicMap τ ht) := by
  letI := @HasRingHomProperty.instIsZariskiLocalAtTarget.{u} @Etale _
    Etale.instHasRingHomPropertyEtale
  exact quarticToCubic_local τ ht @Etale (quarticToCubicPatch_etale τ ht)

end


open Polynomial

private lemma quadratic_irreducible_of_squarefree {F : Type u} [Field F]
    (p : F[X]) (hp : Squarefree p) (hn : ¬ IsUnit p) :
    Irreducible (X ^ 2 - C p : Polynomial (F[X])) := by
  let E := FractionRing (F[X])
  apply ((monic_X_pow_sub_C p (n := 2) (by decide)).irreducible_iff_irreducible_map_fraction_map
    (K := E)).mpr
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_X_pow_sub_C]
    decide
  · intro x hx
    change eval x _ = 0 at hx
    have hsq : x ^ 2 = algebraMap F[X] E p := by
      simpa only [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] using hx
    obtain ⟨y, hy⟩ :=
      IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
        (R := F[X]) (K := E) (n := 2) (by decide) (hsq ▸ isIntegral_algebraMap)
    have he : y ^ 2 = p := IsFractionRing.injective F[X] E (by rw [map_pow, hy, hsq])
    have hyu : IsUnit y := hp y ⟨1, by rw [mul_one, ← pow_two, he]⟩
    exact hn (he ▸ hyu.pow 2)

open Polynomial

section
variable {F : Type u} [Field F] [CharZero F] (τ s : F) (ht : τ ≠ 0) (hs : s ≠ 0)

private abbrev quarticPolynomial : F[X] := C (s * τ⁻¹) * (X^4 - C (τ^2))

include ht hs in
private lemma quarticPolynomial_squarefree : Squarefree (quarticPolynomial τ s) := by
  have h := (Polynomial.separable_X_pow_sub_C (n := 4) (τ^2) (by norm_num) (pow_ne_zero _ ht)).squarefree
  have hu : IsUnit (C (s * τ⁻¹) : F[X]) :=
    (isUnit_iff_ne_zero.mpr (mul_ne_zero hs (inv_ne_zero ht))).map C
  exact (Associated.squarefree_iff (associated_unit_mul_left _ _ hu)).mpr h

include ht hs in
private lemma quarticPolynomial_not_unit : ¬ IsUnit (quarticPolynomial τ s) := by
  intro h
  have hdeg := Polynomial.natDegree_eq_zero_of_isUnit h
  rw [quarticPolynomial, natDegree_C_mul (mul_ne_zero hs (inv_ne_zero ht)), natDegree_X_pow_sub_C] at hdeg
  exact (by decide : (4 : ℕ) ≠ 0) hdeg

private abbrev quarticRootPoly : (F[X])[X] := X^2 - C (quarticPolynomial τ s)

private def quarticChartToRoot : quarticChart true τ s →ₐ[F] AdjoinRoot (quarticRootPoly τ s) :=
  quarticHom true τ s (AdjoinRoot.of _ X) (AdjoinRoot.root _) (by
    let p := quarticRootPoly τ s
    let z := AdjoinRoot.of p X
    have hr := AdjoinRoot.eval₂_root p
    change eval₂ (AdjoinRoot.of p) (AdjoinRoot.root p) (X^2 - C (quarticPolynomial τ s)) = 0 at hr
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at hr
    change algebraMap F (AdjoinRoot p) τ * AdjoinRoot.root p ^ 2 =
      algebraMap F (AdjoinRoot p) s * (z^4 - (algebraMap F (AdjoinRoot p) τ)^2)
    rw [hr]
    change algebraMap F (AdjoinRoot p) τ * AdjoinRoot.of p (C (s * τ⁻¹) * (X^4 - C (τ^2))) = _
    simp only [map_mul, map_sub, map_pow]
    change algebraMap F (AdjoinRoot p) τ * ((algebraMap F (AdjoinRoot p) s *
      algebraMap F (AdjoinRoot p) τ⁻¹) * (z^4 - (algebraMap F (AdjoinRoot p) τ)^2)) = _
    have hu : algebraMap F (AdjoinRoot p) τ * algebraMap F (AdjoinRoot p) τ⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ ht, map_one]
    linear_combination (algebraMap F (AdjoinRoot p) s * (z^4 - (algebraMap F (AdjoinRoot p) τ)^2)) * hu)

private def quarticChartFromRoot : AdjoinRoot (quarticRootPoly τ s) →ₐ[F] quarticChart true τ s :=
  AdjoinRoot.liftAlgHom _ (aeval (quarticVar true τ s 0)) (quarticVar true τ s 1) (by
    let B := quarticChart true τ s
    let z := quarticVar true τ s 0
    let q := quarticVar true τ s 1
    let T := algebraMap F B τ
    let S := algebraMap F B s
    let U := algebraMap F B τ⁻¹
    change eval₂ (aeval z : F[X] →ₐ[F] B) q (X^2 - C (quarticPolynomial τ s)) = 0
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero]
    change q^2 = aeval z (C (s * τ⁻¹) * (X^4 - C (τ^2)))
    simp only [map_mul, map_sub, map_pow, aeval_X, aeval_C]
    change q^2 = S * U * (z^4 - T^2)
    have he : T * q^2 = S * (z^4 - T^2) := quarticEquation true τ s
    have hu : T * U = 1 := by
      change algebraMap F B τ * algebraMap F B τ⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ ht, map_one]
    linear_combination U * he - q^2 * hu)

private lemma quarticChartToRoot_var_zero :
    quarticChartToRoot τ s ht (quarticVar true τ s 0) = AdjoinRoot.of _ X :=
  quarticHom_var_zero true τ s _ _ _

private lemma quarticChartToRoot_var_one :
    quarticChartToRoot τ s ht (quarticVar true τ s 1) = AdjoinRoot.root _ :=
  quarticHom_var_one true τ s _ _ _

private lemma quarticChartFromRoot_X :
    quarticChartFromRoot τ s ht (AdjoinRoot.of _ X) = quarticVar true τ s 0 := by
  rw [quarticChartFromRoot, AdjoinRoot.liftAlgHom_of, aeval_X]

private lemma quarticChartFromRoot_root :
    quarticChartFromRoot τ s ht (AdjoinRoot.root _) = quarticVar true τ s 1 := by
  rw [quarticChartFromRoot, AdjoinRoot.liftAlgHom_root]

private def quarticChartRootEquiv : quarticChart true τ s ≃ₐ[F] AdjoinRoot (quarticRootPoly τ s) := by
  refine AlgEquiv.ofAlgHom (quarticChartToRoot τ s ht) (quarticChartFromRoot τ s ht) ?_ ?_
  · have h (r : F[X]) :
        quarticChartToRoot τ s ht (quarticChartFromRoot τ s ht (AdjoinRoot.of _ r)) =
          AdjoinRoot.of _ r := by
      have e : ((quarticChartToRoot τ s ht).comp (aeval (quarticVar true τ s 0))) =
          IsScalarTower.toAlgHom F F[X] (AdjoinRoot (quarticRootPoly τ s)) := by
        apply Polynomial.algHom_ext
        rw [AlgHom.comp_apply, aeval_X, quarticChartToRoot_var_zero]
        rfl
      rw [quarticChartFromRoot, AdjoinRoot.liftAlgHom_of]
      exact DFunLike.congr_fun e r
    have hroot :
        quarticChartToRoot τ s ht (quarticChartFromRoot τ s ht (AdjoinRoot.root _)) =
          AdjoinRoot.root _ := by
      rw [quarticChartFromRoot_root, quarticChartToRoot_var_one]
    apply AlgHom.ext
    intro x
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [← AdjoinRoot.aeval_eq]
    change ((quarticChartToRoot τ s ht).comp (quarticChartFromRoot τ s ht)) (aeval (AdjoinRoot.root _) p) = _
    have he :
        ((quarticChartToRoot τ s ht).comp (quarticChartFromRoot τ s ht)).comp
          ((aeval (AdjoinRoot.root _) : (F[X])[X] →ₐ[F[X]] _).restrictScalars F) =
        (aeval (AdjoinRoot.root _) : (F[X])[X] →ₐ[F[X]] _).restrictScalars F := by
      apply Polynomial.algHom_ext'
      · apply AlgHom.ext
        intro r
        simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, CAlgHom_apply, aeval_C]
        change quarticChartToRoot τ s ht (quarticChartFromRoot τ s ht (AdjoinRoot.of _ r)) =
          AdjoinRoot.of _ r
        exact h r
      · simpa only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, aeval_X] using hroot
    exact DFunLike.congr_fun he p
  · apply quarticHom_ext true τ
    · change quarticChartFromRoot τ s ht (quarticChartToRoot τ s ht _) = _
      rw [quarticChartToRoot_var_zero, quarticChartFromRoot_X]
      rfl
    · change quarticChartFromRoot τ s ht (quarticChartToRoot τ s ht _) = _
      rw [quarticChartToRoot_var_one, quarticChartFromRoot_root]
      rfl

include ht hs in
private lemma quarticChart_isDomain : IsDomain (quarticChart true τ s) := by
  haveI : IsDomain (AdjoinRoot (quarticRootPoly τ s)) :=
    AdjoinRoot.isDomain_of_prime (irreducible_iff_prime.mp
      (quadratic_irreducible_of_squarefree _ (quarticPolynomial_squarefree τ s ht hs)
        (quarticPolynomial_not_unit τ s ht hs)))
  exact (quarticChartRootEquiv τ s ht).toRingEquiv.isDomain_iff.mpr inferInstance

include ht in
private lemma quarticVar_zero_ne : quarticVar true τ s 0 ≠ 0 := by
  intro h
  have h' : AdjoinRoot.of (quarticRootPoly τ s) X = 0 := by
    rw [← quarticChartToRoot_var_zero τ s ht, h, map_zero]
  have hdeg : (quarticRootPoly τ s).degree ≠ 0 := by
    change (X^2 - C (quarticPolynomial τ s)).degree ≠ 0
    rw [Polynomial.degree_eq_natDegree (monic_X_pow_sub_C _ (by decide : (2 : ℕ) ≠ 0)).ne_zero,
      Polynomial.natDegree_X_pow_sub_C]
    decide
  rw [← map_zero (AdjoinRoot.of (quarticRootPoly τ s))] at h'
  exact Polynomial.X_ne_zero (AdjoinRoot.of.injective_of_degree_ne_zero hdeg h')

end
section
open Algebra.TensorProduct
open scoped TensorProduct
variable {F L : Type u} [CommRing F] [CommRing L] [Algebra F L] (d : Bool) (τ s : F)

private lemma algebraMap_curveScale :
    algebraMap F L (curveScale d τ) = curveScale d (algebraMap F L τ) := by
  cases d <;> simp [curveScale]

private lemma map_curveRhs {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (T z : A) :
    f (curveRhs d T z) = curveRhs d (f T) (f z) := by
  cases d <;> simp [curveRhs]

private abbrev baseChart := quarticChart d (algebraMap F L τ) (algebraMap F L s)

private def quarticChartBaseMap :
    quarticChart d τ s →ₐ[F] baseChart (L := L) d τ s :=
  quarticHom d τ s (quarticVar d (algebraMap F L τ) (algebraMap F L s) 0)
    (quarticVar d (algebraMap F L τ) (algebraMap F L s) 1) (by
      simp only [IsScalarTower.algebraMap_apply F L (baseChart (L := L) d τ s),
        algebraMap_curveScale (F := F) (L := L)]
      exact quarticEquation d (algebraMap F L τ) (algebraMap F L s))

private def quarticChartTensorMap :
    baseChart (L := L) d τ s →ₐ[L] L ⊗[F] quarticChart d τ s :=
  quarticHom d (algebraMap F L τ) (algebraMap F L s)
    (B := L ⊗[F] quarticChart d τ s)
    (includeRight (R := F) (A := L) (quarticVar d τ s 0))
    (includeRight (R := F) (A := L) (quarticVar d τ s 1)) (by
      rw [← algebraMap_curveScale (F := F) (L := L)]
      simp only [← IsScalarTower.algebraMap_apply F L (L ⊗[F] quarticChart d τ s)]
      let r : quarticChart d τ s →ₐ[F] L ⊗[F] quarticChart d τ s := includeRight
      have hr (T z : quarticChart d τ s) :
          r (curveRhs d T z) = curveRhs d (r T) (r z) :=
        map_curveRhs d (A := quarticChart d τ s) (B := L ⊗[F] quarticChart d τ s) r.toRingHom T z
      have he := congrArg r (quarticEquation d τ s)
      change r (_ * _) = r (_ * _) at he
      have hp : r (quarticVar d τ s 1 ^ 2) = r (quarticVar d τ s 1) ^ 2 :=
        r.toRingHom.map_pow _ _
      rw [map_mul, hp, map_mul, hr, AlgHom.commutes, AlgHom.commutes,
        AlgHom.commutes] at he
      exact he)

private def quarticChartTensorEquiv :
    (L ⊗[F] quarticChart d τ s) ≃ₐ[L] baseChart (L := L) d τ s := by
  let l := quarticChartBaseMap (L := L) d τ s
  let f := AlgHom.liftEquiv F L (quarticChart d τ s) (baseChart (L := L) d τ s) l
  let g := quarticChartTensorMap (L := L) d τ s
  have h (a : quarticChart d τ s) : f (includeRight a) = l a := by
    simp [f]
  have h₀ : l (quarticVar d τ s 0) =
      quarticVar d (algebraMap F L τ) (algebraMap F L s) 0 := quarticHom_var_zero d τ s _ _ _
  have h₁ : l (quarticVar d τ s 1) =
      quarticVar d (algebraMap F L τ) (algebraMap F L s) 1 := quarticHom_var_one d τ s _ _ _
  have g₀ : g (quarticVar d (algebraMap F L τ) (algebraMap F L s) 0) =
      includeRight (R := F) (A := L) (quarticVar d τ s 0) := by
    exact quarticHom_var_zero d (algebraMap F L τ) (algebraMap F L s) _ _ _
  have g₁ : g (quarticVar d (algebraMap F L τ) (algebraMap F L s) 1) =
      includeRight (R := F) (A := L) (quarticVar d τ s 1) := by
    exact quarticHom_var_one d (algebraMap F L τ) (algebraMap F L s) _ _ _
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply quarticHom_ext d (algebraMap F L τ)
    · change f (g _) = _
      rw [g₀, h, h₀]
      rfl
    · change f (g _) = _
      rw [g₁, h, h₁]
      rfl
  · apply Algebra.TensorProduct.ext_ring
    apply quarticHom_ext (B := L ⊗[F] quarticChart d τ s) d τ s
    · change g (f (includeRight (quarticVar d τ s 0))) = includeRight (quarticVar d τ s 0)
      rw [h, h₀, g₀]
    · change g (f (includeRight (quarticVar d τ s 1))) = includeRight (quarticVar d τ s 1)
      rw [h, h₁, g₁]

end

section
open scoped TensorProduct
variable {F : Type u} [Field F] (d : Bool) (τ : F) (ht : τ ≠ 0)

private lemma quartic_geometricallyConnected
    (hcharts : ∀ (L : Type u) [Field L] [Algebra F L] (i : ChartIndex.{u}),
      IsDomain (quarticChart d (algebraMap F L τ) (algebraMap F L (quarticSign i))))
    (hinter : Nonempty (quarticOverlap d τ)) :
    GeometricallyConnected (quarticCurve d τ ht).hom := by
  constructor
  apply (geometrically_iff_of_commRing (P := fun X => ConnectedSpace X)
    (f := (quarticCurve d τ ht).hom)).mpr
  intro L _ _ Y fst snd hY
  let f := (quarticCurve d τ ht).hom
  let g := Spec.map (CommRingCat.ofHom (algebraMap F L))
  let P := pullback f g
  let ι (i : ChartIndex.{u}) := quarticι d τ ht i
  let Q (i : ChartIndex.{u}) := pullback (ι i) (pullback.fst f g)
  let j (i : ChartIndex.{u}) : Q i ⟶ P := pullback.snd _ _
  have hQ (i : ChartIndex.{u}) : ConnectedSpace (Q i) := by
    let B := quarticChart d τ (quarticSign i)
    let e₁ : Q i ≅ pullback (quarticStruct d τ i) g :=
      (pullbackRightPullbackFstIso f g (ι i)) ≪≫
        pullback.congrHom (quarticι_fac d τ ht i) rfl
    let e₂ : pullback (quarticStruct d τ i) g ≅ Spec (CommRingCat.of (L ⊗[F] B)) :=
      pullbackSymmetry _ _ ≪≫ pullbackSpecIso F L B
    let e₃ := quarticChartTensorEquiv (L := L) d τ (quarticSign (F := F) i)
    letI := hcharts L i
    letI : IsDomain (L ⊗[F] B) := e₃.toRingEquiv.isDomain_iff.mpr inferInstance
    exact ((e₁ ≪≫ e₂).hom.homeomorph.connectedSpace_iff).mpr inferInstance
  have hj (i : ChartIndex.{u}) (y : P) :
      y ∈ Set.range (j i) ↔ pullback.fst f g y ∈ Set.range (ι i) := by
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨pullback.fst (ι i) (pullback.fst f g) x,
        congrArg (fun m : Q i ⟶ (quarticCurve d τ ht).left => m x) pullback.condition⟩
    · rintro ⟨x, hx⟩
      obtain ⟨z, _, hz⟩ := Scheme.Pullback.exists_preimage_pullback x y hx
      exact ⟨z, hz⟩
  have hunion : Set.range (j leftChart) ∪ Set.range (j rightChart) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    rcases quartic_cover d τ ht (pullback.fst f g y) with h | h
    · exact Or.inl ((hj _ y).mpr h)
    · exact Or.inr ((hj _ y).mpr h)
  have hnon : (Set.range (j leftChart) ∩ Set.range (j rightChart)).Nonempty := by
    let x := Classical.choice hinter
    let z := ι leftChart (quarticInclusion d τ ht leftChart x)
    have hz : z = ι rightChart (quarticInclusion d τ ht rightChart x) :=
      congrArg (fun m : quarticOverlap d τ ⟶ (quarticCurve d τ ht).left => m x)
        (two_isPullback (quarticInclusion d τ ht)).w
    obtain ⟨y, hy, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := g)
      z (⊥ : PrimeSpectrum L) (Subsingleton.elim _ _)
    refine ⟨y, (hj _ y).mpr ?_, (hj _ y).mpr ?_⟩
    · exact ⟨_, hy.symm⟩
    · exact ⟨_, hz.symm.trans hy.symm⟩
  have hP : ConnectedSpace P := by
    rw [connectedSpace_iff_univ, ← hunion]
    letI := hQ leftChart
    letI := hQ rightChart
    exact (isConnected_range (j leftChart).continuous).union hnon
      (isConnected_range (j rightChart).continuous)
  exact hY.isoPullback.hom.homeomorph.connectedSpace_iff.mpr hP

variable [CharZero F]

private lemma quartic_connected : GeometricallyConnected (quarticCurve true τ ht).hom := by
  apply quartic_geometricallyConnected true τ ht
  · intro L _ _ i
    letI : CharZero L := CharZero.of_addMonoidHom (algebraMap F L).toAddMonoidHom ((algebraMap F L).map_one) (algebraMap F L).injective
    exact quarticChart_isDomain _ _ ((map_ne_zero_iff _ (algebraMap F L).injective).mpr ht)
      ((map_ne_zero_iff _ (algebraMap F L).injective).mpr (by obtain ⟨_ | _⟩ := i <;> simp [quarticSign]))
  · letI := quarticChart_isDomain τ (1 : F) ht one_ne_zero
    have h : (⊥ : PrimeSpectrum (quarticChart true τ (1 : F))) ∈
        Set.range (quarticInclusion true τ ht leftChart) := by
      rw [quarticInclusion_range]
      exact quarticVar_zero_ne τ (1 : F) ht
    obtain ⟨x, _⟩ := h
    exact ⟨x⟩

end


private lemma cubicCorrection {C : Type u} [CommRing C] (I : Ideal C) (hI : I ^ 2 = ⊥)
    (s T U x y : C) (hT : 2*T = 1) (hU : U*s = T)
    (he : y^2 - s*(x^3-x) ∈ I) :
    ∃ x' y', y'^2 = s*(x'^3-x') ∧ x'-x ∈ I ∧ y'-y ∈ I := by
  let e := y^2 - s*(x^3-x)
  have hee : e*e = 0 := by
    change e ∈ I at he
    have h := Ideal.mul_mem_mul he he
    rw [← pow_two, hI, Ideal.mem_bot] at h
    exact h
  let dx := U*(2-3*x^2)
  let dy := -(9*T*U*x*y)
  refine ⟨x-dx*e, y-dy*e, ?_, ?_, ?_⟩
  · have heq : e = y^2 - s*(x^3-x) := rfl
    have hbez : (s*(1-3*x^2)*dx+2*y*dy)*e=e := by
      dsimp only [dx,dy]
      linear_combination
        2*e*hU + (1-9*U*x*y^2)*e*hT + (-9*U*x)*hee + 9*U*x*e*heq
    linear_combination -hbez - heq + (dy^2 - 3*s*x*dx^2+s*dx^3*e)*hee
  · convert I.neg_mem (I.mul_mem_left dx he) using 1 <;> ring
  · convert I.neg_mem (I.mul_mem_left dy he) using 1 <;> ring

section
variable {F : Type u} [Field F] [CharZero F]

private lemma cubicChart_smooth (s : F) (hs : s ≠ 0) :
    Algebra.Smooth F (quarticChart false (1 : F) s) := by
  refine ⟨Algebra.FormallySmooth.iff_comp_surjective.mpr ?_,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  intro C _ _ I hI g
  let j := Ideal.Quotient.mkₐ F I
  let X := quarticVar false (1 : F) s 0
  let Y := quarticVar false (1 : F) s 1
  let S := algebraMap F C s
  let T := algebraMap F C ((2 : F)⁻¹)
  let U := algebraMap F C ((2 : F)⁻¹*s⁻¹)
  have hT : 2*T = 1 := by
    rw [show (2 : C) = algebraMap F C 2 from (map_ofNat (algebraMap F C) 2).symm]
    change algebraMap F C 2 * algebraMap F C (2 : F)⁻¹ = 1
    rw [← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  have hU : U*S=T := by
    change algebraMap F C _ * algebraMap F C _ = _
    rw [← map_mul, mul_assoc, inv_mul_cancel₀ hs, mul_one]
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (g X)
  obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (g Y)
  have hXY : (g Y)^2 = algebraMap F _ s * ((g X)^3 - g X) := by
    have h := quarticEquation false (1 : F) s
    simp only [curveScale, curveRhs, if_false, Bool.false_eq_true, map_one, one_mul] at h
    change Y^2 = _ * (X^3-X) at h
    simpa only [map_mul, map_pow, map_sub, AlgHom.commutes] using congrArg g h
  have he : y^2 - S*(x^3-x) ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change j (y^2 - S*(x^3-x)) = 0
    rw [map_sub, map_mul, map_pow, map_sub, map_pow, show j y = g Y from hy,
      show j x = g X from hx, AlgHom.commutes, sub_eq_zero]
    exact hXY
  obtain ⟨x',y',h',hx',hy'⟩ := cubicCorrection I hI S T U x y hT hU he
  have h'' : algebraMap F C (curveScale false (1 : F)) * y'^2 =
      algebraMap F C s * curveRhs false (algebraMap F C (1 : F)) x' := by
    simpa [curveScale,curveRhs] using h'
  refine ⟨quarticHom false (1 : F) s x' y' h'', ?_⟩
  apply quarticHom_ext false (1 : F)
  · change j (quarticHom false (1 : F) s x' y' h'' X) = g X
    rw [quarticHom_var_zero, ← hx]
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr hx'
    change j (x'-x) = 0 at h
    rwa [map_sub, sub_eq_zero] at h
  · change j (quarticHom false (1 : F) s x' y' h'' Y) = g Y
    rw [quarticHom_var_one, ← hy]
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr hy'
    change j (y'-y) = 0 at h
    rwa [map_sub, sub_eq_zero] at h

private lemma cubic_smooth : Smooth (quarticCurve false (1 : F) one_ne_zero).hom := by
  letI := @HasRingHomProperty.instIsZariskiLocalAtSource.{u} @Smooth _
    AlgebraicGeometry.instHasRingHomPropertySmoothSmooth
  apply IsZariskiLocalAtSource.of_openCover (P := @Smooth)
    (twoGlue (quarticInclusion false (1 : F) one_ne_zero)).openCover
  intro i
  change ChartIndex.{u} at i
  change Smooth (quarticι false (1 : F) one_ne_zero i ≫ (quarticCurve false (1 : F) one_ne_zero).hom)
  rw [quarticι_fac]
  apply (HasRingHomProperty.Spec_iff (P := @Smooth) (φ := CommRingCat.ofHom
    (algebraMap F (quarticChart false (1 : F) (quarticSign i))))).mpr
  change (algebraMap F (quarticChart false (1 : F) (quarticSign i))).Smooth
  rw [RingHom.smooth_algebraMap]
  exact cubicChart_smooth _ (by obtain ⟨_ | _⟩ := i <;> simp [quarticSign])

end

private abbrev k := AlgebraicClosure (ULift.{u} ℚ)
private abbrev R := PowerSeries k
private abbrev K := LaurentSeries k
private abbrev t : K := algebraMap R K PowerSeries.X

private lemma t_order : t.order = 1 := by
  change ((PowerSeries.X : R) : K).order = 1
  rw [PowerSeries.coe_X, HahnSeries.order_single one_ne_zero]

private lemma t_ne_zero : t ≠ 0 := by
  intro h
  have := t_order
  rw [h, HahnSeries.order_zero] at this
  omega

private lemma quartic_obstruction (z q : K)
    (h : t * q ^ 2 = z ^ 4 - t ^ 2 ∨ -(t * q ^ 2) = z ^ 4 - t ^ 2) : False := by
  have ht2 : (t ^ 2).orderTop = (2 : ℤ) := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (pow_ne_zero _ t_ne_zero),
      HahnSeries.order_pow, t_order]
    norm_num
  have hr : ∃ n : ℤ, (z ^ 4 - t ^ 2).orderTop = ((2 * n : ℤ) : WithTop ℤ) := by
    by_cases hz : z = 0
    · exact ⟨1, by simpa [hz, HahnSeries.orderTop_neg] using ht2⟩
    have hz4 : (z ^ 4).orderTop = ((4 * z.order : ℤ) : WithTop ℤ) := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (pow_ne_zero _ hz),
        HahnSeries.order_pow, nsmul_eq_mul]
      norm_num
    by_cases hn : z.order < 0
    · have hlt : (z ^ 4).orderTop < (t ^ 2).orderTop := by
        rw [hz4, ht2, WithTop.coe_lt_coe]
        omega
      refine ⟨2 * z.order, ?_⟩
      rw [HahnSeries.orderTop_sub hlt, hz4]
      congr 1
      omega
    · have hlt : (t ^ 2).orderTop < (z ^ 4).orderTop ∨
          (z ^ 4).orderTop < (t ^ 2).orderTop := by
        rw [hz4, ht2, WithTop.coe_lt_coe, WithTop.coe_lt_coe]
        omega
      rcases hlt with hl | hl
      · refine ⟨1, ?_⟩
        rw [← neg_sub, HahnSeries.orderTop_neg, HahnSeries.orderTop_sub hl, ht2]
        norm_num
      · refine ⟨0, ?_⟩
        rw [HahnSeries.orderTop_sub hl, hz4]
        have ho : 4 * z.order < 2 := by
          simpa only [hz4, ht2, WithTop.coe_lt_coe] using hl
        have : z.order = 0 := by omega
        simp [this]
  obtain ⟨n, hn⟩ := hr
  have hl : (t * q ^ 2).orderTop = ((2 * n : ℤ) : WithTop ℤ) := by
    rcases h with h | h
    · rwa [h]
    · simpa only [HahnSeries.orderTop_neg] using (congrArg HahnSeries.orderTop h).trans hn
  have hq : q ≠ 0 := by
    intro hq
    rw [hq, zero_pow (by decide), mul_zero, HahnSeries.orderTop_zero] at hl
    exact WithTop.top_ne_coe hl
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero (mul_ne_zero t_ne_zero (pow_ne_zero _ hq)),
    HahnSeries.order_mul t_ne_zero (pow_ne_zero _ hq), t_order, HahnSeries.order_pow,
    WithTop.coe_eq_coe, nsmul_eq_mul] at hl
  omega

private lemma smooth_lifts_residue_section {R : Type u} [CommRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] {M : Scheme.{u}}
    (m : M ⟶ Spec (CommRingCat.of R)) [Smooth m]
    (p : Spec (CommRingCat.of (IsLocalRing.ResidueField R)) ⟶ M)
    (hp : p ≫ m = Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) :
    ∃ q : Spec (CommRingCat.of R) ⟶ M, q ≫ m = 𝟙 _ := by
  let U := M.affineOpenCover
  let x := p (⊥ : PrimeSpectrum (IsLocalRing.ResidueField R))
  let i := U.idx x
  have hrange : Set.range p ⊆ Set.range (U.f i) := by
    rintro _ ⟨y, rfl⟩
    have h : y = (⊥ : PrimeSpectrum (IsLocalRing.ResidueField R)) := Subsingleton.elim _ _
    rw [h]
    exact U.covers x
  let p' := IsOpenImmersion.lift (U.f i) p hrange
  have hp' : p' ≫ U.f i = p := IsOpenImmersion.lift_fac _ _ _
  let A := U.X i
  let f : CommRingCat.of R ⟶ A := Spec.preimage (U.f i ≫ m)
  let g : A ⟶ CommRingCat.of (IsLocalRing.ResidueField R) := Spec.preimage p'
  have hf : Spec.map f = U.f i ≫ m := Spec.map_preimage _
  have hg : Spec.map g = p' := Spec.map_preimage _
  letI : Algebra R A := f.hom.toAlgebra
  have hs : Smooth (Spec.map f) := by rw [hf]; infer_instance
  have hs' : Algebra.Smooth R A := RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hs)
  have hfg : f ≫ g = CommRingCat.ofHom (IsLocalRing.residue R) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hf, hg, ← Category.assoc, hp', hp]
  let ga : A →ₐ[R] R ⧸ IsLocalRing.maximalIdeal R :=
    { g.hom with
      commutes' := fun r => by
        change g.hom (f.hom r) = IsLocalRing.residue R r
        simpa using congr(($hfg).hom r) }
  obtain ⟨qa, -⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete ga
  refine ⟨Spec.map (CommRingCat.ofHom qa.toRingHom) ≫ U.f i, ?_⟩
  rw [Category.assoc, ← hf, ← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  ext r
  exact qa.commutes r

private lemma smooth_proper_has_fraction_point {R K : Type u}
    [CommRing R] [IsDomain R] [IsLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsAlgClosed (IsLocalRing.ResidueField R)]
    (X : Over (Spec (CommRingCat.of K))) [GeometricallyConnected X.hom]
    (hX : OMA.S_mo_352457.GoodReduction (R := R) X) :
    ∃ p : Spec (CommRingCat.of K) ⟶ X.left, p ≫ X.hom = 𝟙 _ := by
  obtain ⟨M, hs, hp, ⟨e⟩⟩ := hX
  let j := OMA.S_mo_352457.genericPointMap R K
  let s := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  have hnonempty : Nonempty X.left := by
    have := GeometricallyConnected.connectedSpace_of_subsingleton X.hom
    infer_instance
  let x := e.inv.left hnonempty.some
  have hx : M.hom (pullback.fst M.hom j x) = (⊥ : PrimeSpectrum R) := by
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    change PrimeSpectrum.comap (algebraMap R K) (pullback.snd M.hom j x) = ⊥
    have he : pullback.snd M.hom j x = (⊥ : PrimeSpectrum K) := Subsingleton.elim _ _
    rw [he]
    apply PrimeSpectrum.ext
    exact (RingHom.injective_iff_ker_eq_bot (algebraMap R K)).mp (IsFractionRing.injective R K)
  have hclosed : IsClosed (Set.range M.hom) := M.hom.isClosedMap.isClosed_range
  have hdense : (Set.range M.hom) = Set.univ := by
    have hsub : ({⊥} : Set (PrimeSpectrum R)) ⊆ Set.range M.hom :=
      Set.singleton_subset_iff.mpr ⟨_, hx⟩
    have hclosure := (closure_minimal hsub hclosed)
    have he : closure ({(⊥ : PrimeSpectrum R)} : Set (PrimeSpectrum R)) = Set.univ := by
      rw [PrimeSpectrum.closure_singleton]
      exact PrimeSpectrum.zeroLocus_bot
    exact Set.eq_univ_of_univ_subset (he ▸ hclosure)
  obtain ⟨y, hy⟩ : s (⊥ : PrimeSpectrum (IsLocalRing.ResidueField R)) ∈ Set.range M.hom := by
    rw [hdense]
    trivial
  obtain ⟨w, _, _⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := M.hom) (g := s) y (⊥ : PrimeSpectrum (IsLocalRing.ResidueField R)) hy
  let F := pullback M.hom s
  let f : F ⟶ _ := pullback.snd M.hom s
  haveI : Smooth f := by dsimp [f]; infer_instance
  haveI : JacobsonSpace F := LocallyOfFiniteType.jacobsonSpace f
  have hw : w ∈ closure (closedPoints F) := by rw [closure_closedPoints]; trivial
  obtain ⟨z, hz⟩ : (closedPoints F).Nonempty := by
    by_contra! h
    rw [h, closure_empty] at hw
    exact hw
  let p := pointOfClosedPoint f z hz
  have hps : (p ≫ pullback.fst M.hom s) ≫ M.hom = s := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    change (p ≫ f) ≫ s = s
    simpa only [Category.id_comp] using
      congrArg (fun h => h ≫ s) (pointOfClosedPoint_comp f z hz)
  obtain ⟨q, hq⟩ := smooth_lifts_residue_section M.hom _ hps
  let Q : Spec (CommRingCat.of K) ⟶ pullback M.hom j :=
    pullback.lift (j ≫ q) (𝟙 _) (by simp [hq])
  refine ⟨Q ≫ e.hom.left, ?_⟩
  rw [Category.assoc, Over.w]
  exact pullback.lift_snd _ _ _


private abbrev twistRelation (s : K) := quarticRelation true t s

private abbrev twistChart (s : K) := quarticChart true t s

private abbrev twistChartHom (s : K) :
    Spec (CommRingCat.of (twistChart s)) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (twistChart s)))

private lemma twistChart_no_section (s : K) (hs : s = 1 ∨ s = -1)
    (p : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (twistChart s)))
    (hp : p ≫ twistChartHom s = 𝟙 _) : False := by
  let ψ := Spec.preimage p
  have hid : CommRingCat.ofHom (algebraMap K (twistChart s)) ≫ ψ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_id]
    exact hp
  let e : twistChart s →ₐ[K] K :=
    { ψ.hom with commutes' := fun a => congr(($hid).hom a) }
  let φ := e.comp (Ideal.Quotient.mkₐ K (Ideal.span {twistRelation s}))
  have he : φ (twistRelation s) = 0 := by
    change e (Ideal.Quotient.mk _ _) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), map_zero]
  have he' : t * φ (MvPolynomial.X 1) ^ 2 =
      s * (φ (MvPolynomial.X 0) ^ 4 - t ^ 2) := by
    have hc (a : K) : φ (MvPolynomial.C a) = a := φ.commutes a
    simpa only [twistRelation, quarticRelation, curveRhs, curveScale, if_true, map_sub, map_mul, map_pow, hc, sub_eq_zero] using he
  apply quartic_obstruction (φ (MvPolynomial.X 0)) (φ (MvPolynomial.X 1))
  rcases hs with rfl | rfl
  · exact Or.inl (by simpa using he')
  · exact Or.inr (by rw [he', neg_one_mul, neg_neg])

private lemma twist_no_section (X : Over (Spec (CommRingCat.of K)))
    (i₁ : Spec (CommRingCat.of (twistChart 1)) ⟶ X.left)
    (i₂ : Spec (CommRingCat.of (twistChart (-1))) ⟶ X.left)
    [IsOpenImmersion i₁] [IsOpenImmersion i₂]
    (h₁ : i₁ ≫ X.hom = twistChartHom 1) (h₂ : i₂ ≫ X.hom = twistChartHom (-1))
    (hcover : ∀ x : X.left, x ∈ Set.range i₁ ∨ x ∈ Set.range i₂)
    (p : Spec (CommRingCat.of K) ⟶ X.left) (hp : p ≫ X.hom = 𝟙 _) : False := by
  let x := p (⊥ : PrimeSpectrum K)
  rcases hcover x with H | H
  · have hr : Set.range p ⊆ Set.range i₁ := by
      rintro _ ⟨y, rfl⟩
      have hy : y = (⊥ : PrimeSpectrum K) := Subsingleton.elim _ _
      simpa only [hy] using H
    refine twistChart_no_section 1 (Or.inl rfl) (IsOpenImmersion.lift i₁ p hr) ?_
    rw [← h₁, ← Category.assoc, IsOpenImmersion.lift_fac, hp]
  · have hr : Set.range p ⊆ Set.range i₂ := by
      rintro _ ⟨y, rfl⟩
      have hy : y = (⊥ : PrimeSpectrum K) := Subsingleton.elim _ _
      simpa only [hy] using H
    refine twistChart_no_section (-1) (Or.inr rfl) (IsOpenImmersion.lift i₂ p hr) ?_
    rw [← h₂, ← Category.assoc, IsOpenImmersion.lift_fac, hp]


open OMA.S_mo_352457

private abbrev genericGroup (M : CommGrp (Over (Spec (CommRingCat.of R)))) :=
  (Over.pullback (genericPointMap R K)).mapCommGrp.obj M

private abbrev twistCurve : Over (Spec (CommRingCat.of K)) := quarticCurve true t t_ne_zero

private lemma laurentCharZero : CharZero K.{u} := by
  let r : ℚ →+* ULift.{u} ℚ := ULift.ringEquiv.symm.toRingHom
  letI : CharZero (ULift.{u} ℚ) := CharZero.of_addMonoidHom r.toAddMonoidHom
    r.map_one ULift.ringEquiv.symm.injective
  letI : CharZero k.{u} := CharZero.of_addMonoidHom (algebraMap (ULift.{u} ℚ) k.{u}).toAddMonoidHom
    (algebraMap (ULift.{u} ℚ) k.{u}).map_one (algebraMap (ULift.{u} ℚ) k.{u}).injective
  exact CharZero.of_addMonoidHom (algebraMap k.{u} K.{u}).toAddMonoidHom
    (algebraMap k.{u} K.{u}).map_one (algebraMap k.{u} K.{u}).injective

open scoped TensorProduct
open Algebra.TensorProduct

namespace CubicBase
variable {F L : Type u} [Field F] [Field L] [Algebra F L]

abbrev C (F : Type u) [Field F] : Over (Spec (CommRingCat.of F)) :=
  quarticCurve false (1 : F) one_ne_zero
abbrev B (s : F) := quarticChart false (1 : F) s
abbrev D (s : F) := quarticAway false (1 : F) s
abbrev j (F L : Type u) [Field F] [Field L] [Algebra F L] :=
  Spec.map (CommRingCat.ofHom (algebraMap F L))

lemma sign_map (i : ChartIndex.{u}) :
    algebraMap F L (quarticSign i) = quarticSign i := by
  obtain ⟨_ | _⟩ := i <;> simp [quarticSign]

def chartMap (s : F) (s' : L) (h : algebraMap F L s = s') : B s →ₐ[F] B s' :=
  quarticHom false (1 : F) s (quarticVar false (1 : L) s' 0)
    (quarticVar false (1 : L) s' 1) (by
      rw [IsScalarTower.algebraMap_apply F L (B s') s, h]
      simpa [curveScale, curveRhs] using quarticEquation false (1 : L) s')

lemma chartMap_var (s : F) (s' : L) (h : algebraMap F L s = s') (i : Fin 2) :
    chartMap s s' h (quarticVar false (1 : F) s i) = quarticVar false (1 : L) s' i := by
  fin_cases i
  · exact quarticHom_var_zero false (1 : F) s _ _ _
  · exact quarticHom_var_one false (1 : F) s _ _ _

lemma chartMapAway_unit (s : F) (s' : L) (h : algebraMap F L s = s') :
    IsUnit (((IsScalarTower.toAlgHom F (B s') (D s')).comp (chartMap s s' h)).toRingHom
      (quarticVar false (1 : F) s 0)) := by
  change IsUnit (awayMap false (1 : L) s' (chartMap s s' h (quarticVar false (1 : F) s 0)))
  rw [chartMap_var]
  exact IsUnit.of_mul_eq_one _ (away_mul_inv false (1 : L) s')

def chartMapAway (s : F) (s' : L) (h : algebraMap F L s = s') : D s →ₐ[F] D s' :=
  IsLocalization.Away.liftAlgHom (S := D s)
    (f := (IsScalarTower.toAlgHom F (B s') (D s')).comp (chartMap s s' h))
    (quarticVar false (1 : F) s 0)
    (chartMapAway_unit s s' h)

lemma chartMapAway_apply (s : F) (s' : L) (h : algebraMap F L s = s') (a : B s) :
    chartMapAway s s' h (awayMap false (1 : F) s a) =
      awayMap false (1 : L) s' (chartMap s s' h a) := by
  unfold chartMapAway
  exact IsLocalization.Away.lift_eq (S := D s) (g :=
    ((IsScalarTower.toAlgHom F (B s') (D s')).comp (chartMap s s' h)).toRingHom) _ (chartMapAway_unit s s' h) a

lemma chartMapAway_var (s : F) (s' : L) (h : algebraMap F L s = s') (i : Fin 2) :
    chartMapAway s s' h (awayVar false (1 : F) s i) = awayVar false (1 : L) s' i := by
  rw [awayVar,chartMapAway_apply,chartMap_var]

lemma chartMapAway_inv (s : F) (s' : L) (h : algebraMap F L s = s') :
    chartMapAway s s' h (awayInv false (1 : F) s) = awayInv false (1 : L) s' := by
  apply (IsUnit.of_mul_eq_one _ (away_mul_inv false (1 : L) s')).mul_left_cancel
  have he := congrArg (chartMapAway s s' h) (away_mul_inv false (1 : F) s)
  rw [map_mul, chartMapAway_var, map_one] at he
  rw [he, away_mul_inv]

lemma chartMapAway_back (s t : F) (s' t' : L) (hs : algebraMap F L s = s')
    (ht : algebraMap F L t = t') (h : t = -s) (h' : t' = -s') :
    (chartMapAway s s' hs).comp (quarticBack false (1 : F) one_ne_zero s t h) =
    ((quarticBack false (1 : L) one_ne_zero s' t' h').restrictScalars F).comp
      (chartMapAway t t' ht) := by
  apply IsLocalization.algHom_ext (Submonoid.powers (quarticVar false (1 : F) t 0))
  apply quarticHom_ext false (1 : F)
  · change chartMapAway s s' hs (quarticBack false (1 : F) one_ne_zero s t h
        (awayVar false (1 : F) t 0)) =
      quarticBack false (1 : L) one_ne_zero s' t' h'
        (chartMapAway t t' ht (awayVar false (1 : F) t 0))
    simp only [quarticBack_zero, map_one, one_mul, chartMapAway_inv, chartMapAway_var]
  · change chartMapAway s s' hs (quarticBack false (1 : F) one_ne_zero s t h
        (awayVar false (1 : F) t 1)) =
      quarticBack false (1 : L) one_ne_zero s' t' h'
        (chartMapAway t t' ht (awayVar false (1 : F) t 1))
    simp only [quarticBack_one, map_one, one_mul, map_mul, map_pow, chartMapAway_inv, chartMapAway_var]

abbrev patch (i : ChartIndex.{u}) : quarticPatch false (1 : L) i ⟶ quarticPatch false (1 : F) i :=
  Spec.map (CommRingCat.ofHom (chartMap (quarticSign i : F) (quarticSign i : L) (sign_map i)).toRingHom)

abbrev overlap : quarticOverlap false (1 : L) ⟶ quarticOverlap false (1 : F) :=
  Spec.map (CommRingCat.ofHom (chartMapAway (1 : F) (1 : L) (map_one _)).toRingHom)

lemma incl_agree (i : ChartIndex.{u}) :
    quarticInclusion false (1 : L) one_ne_zero i ≫ patch (F := F) (L := L) i =
      overlap (F := F) (L := L) ≫ quarticInclusion false (1 : F) one_ne_zero i := by
  obtain ⟨_ | _⟩ := i
  · change Spec.map (CommRingCat.ofHom (awayMap false (1 : L) 1)) ≫
      Spec.map (CommRingCat.ofHom (chartMap (1 : F) (1 : L) (map_one _)).toRingHom) =
      Spec.map (CommRingCat.ofHom (chartMapAway (1 : F) (1 : L) (map_one _)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (awayMap false (1 : F) 1))
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun a => (chartMapAway_apply 1 1 (map_one _) a).symm)
  · let bF := quarticBack false (1 : F) one_ne_zero 1 (-1) rfl
    let bL := quarticBack false (1 : L) one_ne_zero 1 (-1) rfl
    let h : algebraMap F L (-1) = -1 := by rw [map_neg,map_one]
    change (Spec.map (CommRingCat.ofHom bL.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (awayMap false (1 : L) (-1)))) ≫
      Spec.map (CommRingCat.ofHom (chartMap (-1 : F) (-1 : L) h).toRingHom) =
      Spec.map (CommRingCat.ofHom (chartMapAway (1 : F) (1 : L) (map_one _)).toRingHom) ≫
      (Spec.map (CommRingCat.ofHom bF.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (awayMap false (1 : F) (-1))))
    simp only [Category.assoc, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change bL (awayMap false (1 : L) (-1) (chartMap (-1 : F) (-1 : L) h a)) =
      chartMapAway (1 : F) (1 : L) (map_one _) (bF (awayMap false (1 : F) (-1) a))
    rw [← chartMapAway_apply]
    exact (DFunLike.congr_fun
      (chartMapAway_back (1 : F) (-1) (1 : L) (-1) (map_one _) h rfl rfl)
      (awayMap false (1 : F) (-1) a)).symm

def mapCurve : (C L).left ⟶ (C F).left :=
  twoDesc (quarticInclusion false (1 : L) one_ne_zero)
    (fun i => patch (F := F) (L := L) i ≫ quarticι false (1 : F) one_ne_zero i)
    (by
      change quarticInclusion false (1 : L) one_ne_zero leftChart ≫
          (patch (F := F) leftChart ≫ quarticι false (1 : F) one_ne_zero leftChart) =
        quarticInclusion false (1 : L) one_ne_zero rightChart ≫
          (patch (F := F) rightChart ≫ quarticι false (1 : F) one_ne_zero rightChart)
      rw [← Category.assoc, incl_agree, ← Category.assoc, incl_agree]
      simp only [Category.assoc]
      exact congrArg (fun m => overlap (F := F) (L := L) ≫ m)
        (twoCondition (quarticInclusion false (1 : F) one_ne_zero)))

lemma mapCurve_fac (i : ChartIndex.{u}) :
    quarticι false (1 : L) one_ne_zero i ≫ mapCurve =
      patch (F := F) (L := L) i ≫ quarticι false (1 : F) one_ne_zero i :=
  twoι_desc _ _ _ i

lemma patch_over (i : ChartIndex.{u}) :
    patch (F := F) (L := L) i ≫ quarticStruct false (1 : F) i =
    quarticStruct false (1 : L) i ≫ j F L := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact (chartMap (quarticSign i : F) (quarticSign i : L) (sign_map i)).commutes a

lemma mapCurve_over :
    (mapCurve (F := F) (L := L)) ≫ (C F).hom = (C L).hom ≫ j F L := by
  apply two_hom_ext (quarticInclusion false (1 : L) one_ne_zero)
  intro i
  change quarticι false (1 : L) one_ne_zero i ≫ (mapCurve ≫ (C F).hom) =
    quarticι false (1 : L) one_ne_zero i ≫ ((C L).hom ≫ j F L)
  rw [← Category.assoc, mapCurve_fac, Category.assoc, quarticι_fac,
    ← Category.assoc, quarticι_fac, patch_over]

lemma patch_pullback (i : ChartIndex.{u}) :
    IsPullback (patch (F := F) (L := L) i) (quarticι false (1 : L) one_ne_zero i)
      (quarticι false (1 : F) one_ne_zero i) (mapCurve (F := F) (L := L)) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (mapCurve_fac i)
  ext p
  change mapCurve (F := F) (L := L) p ∈ Set.range (quarticι false (1 : F) one_ne_zero i) ↔
    p ∈ Set.range (quarticι false (1 : L) one_ne_zero i)
  obtain ⟨i', q, rfl⟩ := (twoGlue (quarticInclusion false (1 : L) one_ne_zero)).ι_jointly_surjective p
  change ChartIndex.{u} at i'
  change (quarticPatch false (1 : L) i').carrier at q
  change mapCurve (F := F) (L := L) (quarticι false (1 : L) one_ne_zero i' q) ∈ _ ↔
    quarticι false (1 : L) one_ne_zero i' q ∈ _
  rw [← Scheme.Hom.comp_apply, mapCurve_fac, Scheme.Hom.comp_apply]
  by_cases hie : i = i'
  · subst i'
    exact iff_of_true ⟨_, rfl⟩ ⟨_, rfl⟩
  · refine (two_cross (quarticInclusion false (1 : F) one_ne_zero) i i' hie
      (patch (F := F) (L := L) i' q)).trans (?_ : _ ↔ _)
    refine Iff.trans ?_ ((two_cross (quarticInclusion false (1 : L) one_ne_zero) i i' hie q).symm)
    rw [quarticInclusion_range, quarticInclusion_range]
    change (chartMap (quarticSign i' : F) (quarticSign i' : L) (sign_map i')
      (quarticVar false (1 : F) (quarticSign i') 0) ∉ q.asIdeal) ↔ _
    rw [chartMap_var]
    rfl

lemma chartTensor_right (s : F) (a : B s) :
    quarticChartTensorEquiv (L := L) false (1 : F) s (includeRight a) =
      quarticChartBaseMap (L := L) false (1 : F) s a := by
  unfold quarticChartTensorEquiv
  change (AlgHom.liftEquiv F L (B s) (baseChart (L := L) false (1 : F) s)
    (quarticChartBaseMap (L := L) false (1 : F) s)) (includeRight a) = _
  simp

def chartCast {p q p' q' : L} (hp : p = p') (hq : q = q') :
    quarticChart false p q ≃ₐ[L] quarticChart false p' q' := by
  subst p' q'
  exact AlgEquiv.refl

lemma chartCast_var {p q p' q' : L} (hp : p = p') (hq : q = q') (i : Fin 2) :
    chartCast hp hq (quarticVar false p q i) = quarticVar false p' q' i := by
  subst p' q'
  rfl

set_option maxHeartbeats 1000000 in
open Algebra.TensorProduct in
lemma chart_pullback (i : ChartIndex.{u}) :
    IsPullback (patch (F := F) (L := L) i) (quarticStruct false (1 : L) i)
      (quarticStruct false (1 : F) i) (j F L) := by
  let s : F := quarticSign i
  let s' : L := quarticSign i
  let e : (L ⊗[F] B s) ≃ₐ[L] B s' :=
    (quarticChartTensorEquiv (L := L) false (1 : F) s).trans (chartCast (map_one _) (sign_map i))
  let eRing : CommRingCat.of (L ⊗[F] B s) ≅ CommRingCat.of (B s') :=
    e.toRingEquiv.toCommRingCatIso
  let eSpec : Spec (CommRingCat.of (B s')) ≅ Spec (CommRingCat.of (L ⊗[F] B s)) :=
    Scheme.Spec.mapIso eRing.op
  let ePb := eSpec ≪≫ (pullbackSpecIso F L (B s)).symm ≪≫ pullbackSymmetry _ _
  refine IsPullback.of_iso_pullback ⟨patch_over i⟩ ePb ?_ ?_
  · simp only [ePb, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      pullbackSymmetry_hom_comp_fst, pullbackSpecIso_inv_snd, eSpec, Functor.mapIso_hom,
      Iso.op_hom, Scheme.Spec_map, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    have hmap : ((e.restrictScalars F).toAlgHom.comp
        (includeRight : B s →ₐ[F] L ⊗[F] B s)) = chartMap s s' (sign_map i) := by
      apply quarticHom_ext false (1 : F)
      · change chartCast (map_one _) (sign_map i) (quarticChartTensorEquiv false (1 : F) s
            (includeRight (quarticVar false (1 : F) s 0))) = _
        rw [chartTensor_right]
        rw [show quarticChartBaseMap (L := L) false (1 : F) s (quarticVar false (1 : F) s 0) = _ from
          quarticHom_var_zero false (1 : F) s _ _ _, chartCast_var, chartMap_var]
      · change chartCast (map_one _) (sign_map i) (quarticChartTensorEquiv false (1 : F) s
            (includeRight (quarticVar false (1 : F) s 1))) = _
        rw [chartTensor_right]
        rw [show quarticChartBaseMap (L := L) false (1 : F) s (quarticVar false (1 : F) s 1) = _ from
          quarticHom_var_one false (1 : F) s _ _ _, chartCast_var, chartMap_var]
    exact congrArg AlgHom.toRingHom hmap
  · simp only [ePb, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      pullbackSymmetry_hom_comp_snd, pullbackSpecIso_inv_fst', eSpec, Functor.mapIso_hom,
      Iso.op_hom, Scheme.Spec_map, ← Spec.map_comp]
    unfold quarticStruct
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext (fun a => e.commutes a)

lemma curve_pullback :
    IsPullback (mapCurve (F := F) (L := L)) (C L).hom (C F).hom (j F L) := by
  let U : (C F).left.OpenCover := (twoGlue (quarticInclusion false (1 : F) one_ne_zero)).openCover
  apply Scheme.isPullback_of_openCover _ _ _ _ U
  intro i
  change ChartIndex.{u} at i
  let h := patch_pullback (F := F) (L := L) i
  have hi : quarticι false (1 : L) one_ne_zero i ≫ (C L).hom =
    quarticStruct false (1 : L) i := quarticι_fac false (1 : L) one_ne_zero i
  have k : IsPullback (patch (F := F) (L := L) i)
      (quarticι false (1 : L) one_ne_zero i ≫ (C L).hom)
      (quarticι false (1 : F) one_ne_zero i ≫ (C F).hom) (j F L) := by
    rw [hi, quarticι_fac]
    exact chart_pullback i
  refine k.of_iso h.flip.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · change patch (F := F) (L := L) i ≫ 𝟙 _ = h.flip.isoPullback.hom ≫ pullback.snd _ (quarticι false (1 : F) one_ne_zero i)
    rw [Category.comp_id]
    exact h.flip.isoPullback_hom_snd.symm
  · change (quarticι false (1 : L) one_ne_zero i ≫ (C L).hom) ≫ 𝟙 _ =
      h.flip.isoPullback.hom ≫ pullback.fst _ (quarticι false (1 : F) one_ne_zero i) ≫ (C L).hom
    rw [Category.comp_id, ← Category.assoc, h.flip.isoPullback_hom_fst]
  · change _ ≫ 𝟙 _ = 𝟙 _ ≫ (quarticι false (1 : F) one_ne_zero i ≫ (C F).hom)
    simp
  · simp

def curve_iso :
    (Over.pullback (j F L)).obj (C F) ≅ C L :=
  (Over.isoMk (curve_pullback (F := F) (L := L)).isoPullback
    (curve_pullback (F := F) (L := L)).isoPullback_hom_snd).symm

end CubicBase

section
open Polynomial

section
variable {F : Type u} [Field F] [CharZero F] (s : F) (hs : s ≠ 0)

abbrev cubicPolynomial : F[X] := C s * (X^3 - X)

include hs in
lemma cubicPolynomial_squarefree : Squarefree (cubicPolynomial s) := by
  have h : (X^3 - X : F[X]).Separable := by
    change IsCoprime _ _
    have hd : derivative (X^3 - X : F[X]) = C 3 * X^2 - 1 := by
      simp
      rw [← map_one C, ← map_add]
      norm_num
    refine ⟨-C ((9 : F)/2) * X, C (3/2 : F) * X^2 - 1, ?_⟩
    rw [hd]
    have hhalf : C ((2 : F)⁻¹) * (2 : F[X]) = 1 := by
      rw [show (2 : F[X]) = C (2 : F) from (map_ofNat C 2).symm]
      rw [← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
    rw [div_eq_mul_inv, div_eq_mul_inv, map_mul, map_mul, map_ofNat, map_ofNat]
    linear_combination (3 * X^2) * hhalf
  exact (Associated.squarefree_iff (associated_unit_mul_left _ _ ((isUnit_iff_ne_zero.mpr hs).map C))).mpr h.squarefree

include hs in
lemma cubicPolynomial_not_unit : ¬ IsUnit (cubicPolynomial s) := by
  intro h
  have hdeg := Polynomial.natDegree_eq_zero_of_isUnit h
  rw [cubicPolynomial, natDegree_C_mul hs, natDegree_sub_eq_left_of_natDegree_lt] at hdeg
  · rw [natDegree_X_pow] at hdeg
    omega
  · rw [natDegree_X, natDegree_X_pow]
    decide

abbrev cubicRootPoly : (F[X])[X] := X^2 - C (cubicPolynomial s)

def cubicChartToRoot : quarticChart false (1 : F) s →ₐ[F] AdjoinRoot (cubicRootPoly s) :=
  quarticHom false (1 : F) s (AdjoinRoot.of _ X) (AdjoinRoot.root _) (by
    let p := cubicRootPoly s
    let z := AdjoinRoot.of p X
    have hr := AdjoinRoot.eval₂_root p
    change eval₂ (AdjoinRoot.of p) (AdjoinRoot.root p) (X^2 - C (cubicPolynomial s)) = 0 at hr
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at hr
    have he : AdjoinRoot.root p ^ 2 = algebraMap F (AdjoinRoot p) s * (z^3 - z) := by
      rw [hr]
      change AdjoinRoot.of p (C s * (X^3 - X)) = _
      simp only [map_mul, map_sub, map_pow]
      rfl
    simpa only [curveScale,curveRhs,if_false,Bool.false_eq_true,map_one,one_mul] using he)

def cubicChartFromRoot : AdjoinRoot (cubicRootPoly s) →ₐ[F] quarticChart false (1 : F) s :=
  AdjoinRoot.liftAlgHom _ (aeval (quarticVar false (1 : F) s 0)) (quarticVar false (1 : F) s 1) (by
    let B := quarticChart false (1 : F) s
    let z := quarticVar false (1 : F) s 0
    let q := quarticVar false (1 : F) s 1
    change eval₂ (aeval z : F[X] →ₐ[F] B) q (X^2 - C (cubicPolynomial s)) = 0
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero]
    change q^2 = aeval z (C s * (X^3-X))
    simp only [map_mul, map_sub, map_pow, aeval_X, aeval_C]
    simpa only [curveScale,curveRhs,if_false,Bool.false_eq_true,map_one,one_mul] using
      quarticEquation false (1 : F) s)

lemma cubicChartToRoot_var_zero :
    cubicChartToRoot s (quarticVar false (1 : F) s 0) = AdjoinRoot.of _ X :=
  quarticHom_var_zero false (1 : F) s _ _ _

lemma cubicChartToRoot_var_one :
    cubicChartToRoot s (quarticVar false (1 : F) s 1) = AdjoinRoot.root _ :=
  quarticHom_var_one false (1 : F) s _ _ _

lemma cubicChartFromRoot_X :
    cubicChartFromRoot s (AdjoinRoot.of _ X) = quarticVar false (1 : F) s 0 := by
  rw [cubicChartFromRoot, AdjoinRoot.liftAlgHom_of, aeval_X]

lemma cubicChartFromRoot_root :
    cubicChartFromRoot s (AdjoinRoot.root _) = quarticVar false (1 : F) s 1 := by
  rw [cubicChartFromRoot, AdjoinRoot.liftAlgHom_root]

def cubicChartRootEquiv : quarticChart false (1 : F) s ≃ₐ[F] AdjoinRoot (cubicRootPoly s) := by
  refine AlgEquiv.ofAlgHom (cubicChartToRoot s) (cubicChartFromRoot s) ?_ ?_
  · have h (r : F[X]) :
        cubicChartToRoot s (cubicChartFromRoot s (AdjoinRoot.of _ r)) =
          AdjoinRoot.of _ r := by
      have e : ((cubicChartToRoot s).comp (aeval (quarticVar false (1 : F) s 0))) =
          IsScalarTower.toAlgHom F F[X] (AdjoinRoot (cubicRootPoly s)) := by
        apply Polynomial.algHom_ext
        rw [AlgHom.comp_apply, aeval_X, cubicChartToRoot_var_zero]
        rfl
      rw [cubicChartFromRoot, AdjoinRoot.liftAlgHom_of]
      exact DFunLike.congr_fun e r
    have hroot :
        cubicChartToRoot s (cubicChartFromRoot s (AdjoinRoot.root _)) =
          AdjoinRoot.root _ := by
      rw [cubicChartFromRoot_root, cubicChartToRoot_var_one]
    apply AlgHom.ext
    intro x
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [← AdjoinRoot.aeval_eq]
    change ((cubicChartToRoot s).comp (cubicChartFromRoot s)) (aeval (AdjoinRoot.root _) p) = _
    have he :
        ((cubicChartToRoot s).comp (cubicChartFromRoot s)).comp
          ((aeval (AdjoinRoot.root _) : (F[X])[X] →ₐ[F[X]] _).restrictScalars F) =
        (aeval (AdjoinRoot.root _) : (F[X])[X] →ₐ[F[X]] _).restrictScalars F := by
      apply Polynomial.algHom_ext'
      · apply AlgHom.ext
        intro r
        simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, CAlgHom_apply, aeval_C]
        change cubicChartToRoot s (cubicChartFromRoot s (AdjoinRoot.of _ r)) =
          AdjoinRoot.of _ r
        exact h r
      · simpa only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, aeval_X] using hroot
    exact DFunLike.congr_fun he p
  · apply quarticHom_ext false (1 : F)
    · change cubicChartFromRoot s (cubicChartToRoot s _) = _
      rw [cubicChartToRoot_var_zero, cubicChartFromRoot_X]
      rfl
    · change cubicChartFromRoot s (cubicChartToRoot s _) = _
      rw [cubicChartToRoot_var_one, cubicChartFromRoot_root]
      rfl

include hs in
lemma cubicChart_isDomain : IsDomain (quarticChart false (1 : F) s) := by
  haveI : IsDomain (AdjoinRoot (cubicRootPoly s)) :=
    AdjoinRoot.isDomain_of_prime (irreducible_iff_prime.mp
      (quadratic_irreducible_of_squarefree _ (cubicPolynomial_squarefree s hs)
        (cubicPolynomial_not_unit s hs)))
  exact (cubicChartRootEquiv s).toRingEquiv.isDomain_iff.mpr inferInstance

lemma cubicVar_zero_ne : quarticVar false (1 : F) s 0 ≠ 0 := by
  intro h
  have h' : AdjoinRoot.of (cubicRootPoly s) X = 0 := by
    rw [← cubicChartToRoot_var_zero s, h, map_zero]
  have hdeg : (cubicRootPoly s).degree ≠ 0 := by
    change (X^2 - C (cubicPolynomial s)).degree ≠ 0
    rw [Polynomial.degree_eq_natDegree (monic_X_pow_sub_C _ (by decide : (2 : ℕ) ≠ 0)).ne_zero,
      Polynomial.natDegree_X_pow_sub_C]
    decide
  rw [← map_zero (AdjoinRoot.of (cubicRootPoly s))] at h'
  exact Polynomial.X_ne_zero (AdjoinRoot.of.injective_of_degree_ne_zero hdeg h')

end

end

namespace CubicGeometry

variable {F : Type u} [Field F] [CharZero F]

lemma chart_domain (i : ChartIndex.{u}) : IsDomain (quarticChart false (1 : F) (quarticSign i)) :=
  cubicChart_isDomain _ (by obtain ⟨_ | _⟩ := i <;> simp [quarticSign])

lemma overlap_nonempty : Nonempty (quarticOverlap false (1 : F)) := by
  letI := cubicChart_isDomain (1 : F) one_ne_zero
  have h : (⊥ : PrimeSpectrum (quarticChart false (1 : F) (1 : F))) ∈
      Set.range (quarticInclusion false (1 : F) one_ne_zero leftChart) := by
    rw [quarticInclusion_range]
    exact cubicVar_zero_ne _
  obtain ⟨q, _⟩ := h
  exact ⟨q⟩

lemma integral : IsIntegral (CubicBase.C F).left := by
  let iota (i : ChartIndex.{u}) := quarticι false (1 : F) one_ne_zero i
  let U : (CubicBase.C F).left.OpenCover := (twoGlue (quarticInclusion false (1 : F) one_ne_zero)).openCover
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  have hR : ∀ i, IsReduced (U.X i) := by
    intro i
    change ChartIndex.{u} at i
    change IsReduced (Spec (CommRingCat.of (quarticChart false (1 : F) (quarticSign i))))
    letI := chart_domain (F := F) i
    infer_instance
  refine ⟨?_, (IsReduced.iff_of_openCover _ U).mpr hR⟩
  obtain ⟨q⟩ := overlap_nonempty (F := F)
  let p := iota leftChart (quarticInclusion false (1 : F) one_ne_zero leftChart q)
  have hp : ∀ i, p ∈ Set.range (iota i) := by
    rintro ⟨_ | _⟩
    · exact ⟨_, rfl⟩
    · refine ⟨quarticInclusion false (1 : F) one_ne_zero rightChart q, ?_⟩
      exact (congrArg (fun f : quarticOverlap false (1 : F) ⟶ (CubicBase.C F).left => f q)
        (twoCondition (quarticInclusion false (1 : F) one_ne_zero))).symm
  letI : Nonempty (CubicBase.C F).left := ⟨p⟩
  letI : PreirreducibleSpace (CubicBase.C F).left := by
    apply PreirreducibleSpace.of_isOpenCover (U := fun i => (U.f i).opensRange)
    · intro i j _ hd
      have hd' := (disjoint_iff_inf_le.mp hd)
      have hp' : p ∈ (U.f i).opensRange ⊓ (U.f j).opensRange := ⟨hp i, hp j⟩
      exact (hd' hp' : p ∈ (⊥ : (CubicBase.C F).left.Opens))
    · exact U.isOpenCover_opensRange
    · intro i
      change ChartIndex.{u} at i
      change PreirreducibleSpace (iota i).opensRange
      letI := chart_domain (F := F) i
      let e := (iota i).isOpenEmbedding.toHomeomorph
      exact Function.Surjective.preirreducibleSpace e.continuous e.surjective
  exact ⟨inferInstance⟩

lemma geometricallyIntegral : GeometricallyIntegral (CubicBase.C F).hom := by
  rw [GeometricallyIntegral.eq_geometrically]
  apply (geometrically_iff_of_commRing
    (P := IsIntegral) (f := (CubicBase.C F).hom)).mpr
  intro L _ _ Y p q hpq
  letI : CharZero L := CharZero.of_addMonoidHom (algebraMap F L).toAddMonoidHom
    ((algebraMap F L).map_one) (algebraMap F L).injective
  letI := integral (F := L)
  let e := (CubicBase.curve_pullback (F := F) (L := L)).isoPullback ≪≫ hpq.isoPullback.symm
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  exact ⟨e.hom.homeomorph.irreducibleSpace_iff.mp inferInstance,
    isReduced_of_isOpenImmersion e.inv⟩

end CubicGeometry

namespace CubicProper
variable {F : Type u} [Field F]

abbrev E : Over (Spec (CommRingCat.of F)) := quarticCurve false (1 : F) one_ne_zero
abbrev chart (i : ChartIndex.{u}) := quarticChart false (1 : F) (quarticSign i)
abbrev ι (i : ChartIndex.{u}) := quarticι false (1 : F) one_ne_zero i
abbrev B (s : F) := quarticChart false (1 : F) s
abbrev D (s : F) := quarticAway false (1 : F) s
abbrev x (s : F) := quarticVar false (1 : F) s 0
abbrev y (s : F) := quarticVar false (1 : F) s 1

lemma factorLocal {A : Type u} [CommRing A] [IsLocalRing A]
    (p : Spec (CommRingCat.of A) ⟶ (E (F := F)).left) :
    ∃ (i : ChartIndex.{u}) (p' : Spec (CommRingCat.of A) ⟶ quarticPatch false (1 : F) i),
      p' ≫ ι (F := F) i = p := by
  let a := p (IsLocalRing.closedPoint A)
  obtain ⟨i, q, hq⟩ := (twoGlue (quarticInclusion false (1 : F) one_ne_zero)).ι_jointly_surjective a
  change ChartIndex.{u} at i
  have hr : Set.range p ⊆ Set.range (ι (F := F) i) := by
    rintro _ ⟨b,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint b).map p.continuous).mem_open
      (ι (F := F) i).opensRange.isOpen ⟨q,hq⟩
  exact ⟨i,IsOpenImmersion.lift (ι (F := F) i) p hr, IsOpenImmersion.lift_fac _ _ _⟩

def fromChart {A : Type u} [CommRing A] [Algebra F A] (i : ChartIndex.{u}) (g : chart (F := F) i →ₐ[F] A) :
    Spec (CommRingCat.of A) ⟶ (E (F := F)).left :=
  Spec.map (CommRingCat.ofHom (g.toRingHom : chart (F := F) i →+* A)) ≫ ι (F := F) i

lemma fromChart_over {A : Type u} [CommRing A] [Algebra F A] (i : ChartIndex.{u}) (g : chart (F := F) i →ₐ[F] A) :
    fromChart (F := F) i g ≫ (E (F := F)).hom = Spec.map (CommRingCat.ofHom (algebraMap F A)) := by
  rw [fromChart, Category.assoc, quarticι_fac]
  rw [← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext g.comp_algebraMap

lemma fromChart_exists {A : Type u} [CommRing A] [IsLocalRing A] [Algebra F A]
    (p : Spec (CommRingCat.of A) ⟶ (E (F := F)).left)
    (hp : p ≫ (E (F := F)).hom = Spec.map (CommRingCat.ofHom (algebraMap F A))) :
    ∃ (i : ChartIndex.{u}) (g : chart (F := F) i →ₐ[F] A), fromChart (F := F) i g = p := by
  obtain ⟨i,p',rfl⟩ := factorLocal p
  let e := Spec.preimage p'
  have he : Spec.map e = p' := Spec.map_preimage p'
  have h : CommRingCat.ofHom (algebraMap F (chart (F := F) i)) ≫ e =
      CommRingCat.ofHom (algebraMap F A) := by
    apply Spec.map_injective
    rw [Spec.map_comp, he]
    rw [Category.assoc, quarticι_fac] at hp
    exact hp
  let g : chart (F := F) i →ₐ[F] A :=
    { e.hom with commutes' := fun a => congr(($h).hom a) }
  exact ⟨i,g,by rw [fromChart, show CommRingCat.ofHom g.toRingHom = e from rfl, he]⟩

lemma equation {A : Type u} [CommRing A] [Algebra F A]
    (s : F) (g : B s →ₐ[F] A) :
    g (y s)^2 = algebraMap F A s * (g (x s)^3 - g (x s)) := by
  have h : y s ^ 2 = algebraMap F (B s) s * (x s ^ 3 - x s) := by
    simpa [curveScale,curveRhs] using quarticEquation false (1 : F) s
  simpa only [map_pow,map_mul,map_sub,AlgHom.commutes] using congrArg g h

def opposite (i : ChartIndex.{u}) : ChartIndex.{u} := ⟨!i.down⟩

lemma sign_opposite (i : ChartIndex.{u}) : quarticSign (F := F) (opposite i) = -quarticSign i := by
  obtain ⟨_ | _⟩ := i <;> simp [opposite,quarticSign]

def invertChart {A : Type u} [CommRing A] [Algebra F A]
    (s s' : F) (h : s' = -s) (g : B s →ₐ[F] A) (hg : IsUnit (g (x s))) :
    B s' →ₐ[F] A :=
  ((IsLocalization.Away.liftAlgHom (S := D s) (x s) hg).comp
    (quarticBack false (1 : F) one_ne_zero s s' h)).comp (IsScalarTower.toAlgHom F (B s') (D s'))

lemma invertChart_x {L : Type u} [Field L] [Algebra F L]
    (s s' : F) (h : s' = -s) (g : B s →ₐ[F] L) (hg : IsUnit (g (x s))) :
    invertChart s s' h g hg (x s') = (g (x s))⁻¹ := by
  let l := IsLocalization.Away.liftAlgHom (S := D s) (x s) hg
  change l (quarticBack false (1 : F) one_ne_zero s s' h (awayVar false (1 : F) s' 0)) = _
  rw [quarticBack_zero, map_one, one_mul]
  have hu : g (x s) * l (awayInv false (1 : F) s) = 1 := by
    have he := congrArg l (away_mul_inv false (1 : F) s)
    change l (awayVar false (1 : F) s 0 * awayInv false (1 : F) s) = l 1 at he
    rw [map_mul, map_one] at he
    have hl : l (awayVar false (1 : F) s 0) = g (x s) :=
      IsLocalization.Away.lift_eq (S := D s) (x s) hg (x s)
    rwa [hl] at he
  exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hu)

lemma fromCharts_agree (i : ChartIndex.{u}) {T : Scheme.{u}}
    (m : T ⟶ quarticOverlap false (1 : F)) :
    (m ≫ quarticInclusion false (1 : F) one_ne_zero (opposite i)) ≫ ι (F := F) (opposite i) =
      (m ≫ quarticInclusion false (1 : F) one_ne_zero i) ≫ ι (F := F) i := by
  rw [Category.assoc, Category.assoc]
  obtain ⟨_ | _⟩ := i
  · exact congrArg (m ≫ ·) (twoCondition (quarticInclusion false (1 : F) one_ne_zero)).symm
  · exact congrArg (m ≫ ·) (twoCondition (quarticInclusion false (1 : F) one_ne_zero))

lemma fromCharts_of_factors (i : ChartIndex.{u}) {T : Scheme.{u}}
    {p : T ⟶ quarticPatch false (1 : F) i}
    {q : T ⟶ quarticPatch false (1 : F) (opposite i)}
    (m : T ⟶ quarticOverlap false (1 : F))
    (hp : p = m ≫ quarticInclusion false (1 : F) one_ne_zero i)
    (hq : q = m ≫ quarticInclusion false (1 : F) one_ne_zero (opposite i)) :
    q ≫ ι (F := F) (opposite i) = p ≫ ι (F := F) i :=
  (congrArg (· ≫ ι (F := F) (opposite i)) hq).trans
    ((fromCharts_agree (F := F) i m).trans (congrArg (· ≫ ι (F := F) i) hp.symm))

lemma invertChart_spec {A : Type u} [CommRing A] [Algebra F A]
    (s s' : F) (h : s' = -s) (g : B s →ₐ[F] A) (hg : IsUnit (g (x s))) :
    Spec.map (CommRingCat.ofHom (invertChart s s' h g hg).toRingHom) =
      Spec.map (CommRingCat.ofHom
        ((IsLocalization.Away.liftAlgHom (S := D s) (x s) hg).comp
          (quarticBack false (1 : F) one_ne_zero s s' h)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (awayMap false (1 : F) s')) :=
  Spec.map_comp (CommRingCat.ofHom (awayMap false (1 : F) s')) (CommRingCat.ofHom
    (((IsLocalization.Away.liftAlgHom (S := D s) (x s) hg).comp
      (quarticBack false (1 : F) one_ne_zero s s' h)).toRingHom))

lemma invertChart_left {A : Type u} [CommRing A] [Algebra F A]
    (g : B (1 : F) →ₐ[F] A) (hg : IsUnit (g (x 1))) :
    fromChart rightChart (invertChart (1 : F) (-1) rfl g hg) = fromChart leftChart g := by
  let l := IsLocalization.Away.liftAlgHom (S := D (1 : F)) (x 1) hg
  apply fromCharts_of_factors (F := F) leftChart (Spec.map (CommRingCat.ofHom l.toRingHom))
  · rw [quarticInclusion, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun a =>
      (IsLocalization.Away.lift_eq (S := D (1 : F)) (x 1) hg a).symm)
  · change Spec.map (CommRingCat.ofHom (invertChart (1 : F) (-1) rfl g hg).toRingHom) =
      Spec.map (CommRingCat.ofHom l.toRingHom) ≫ quarticInclusion false (1 : F) one_ne_zero rightChart
    have h := invertChart_spec (1 : F) (-1) rfl g hg
    let k := CommRingCat.ofHom (quarticBack false (1 : F) one_ne_zero 1 (-1) rfl).toRingHom
    let z := CommRingCat.ofHom l.toRingHom
    let loc := CommRingCat.ofHom (awayMap false (1 : F) (-1))
    change Spec.map (CommRingCat.ofHom (invertChart (1 : F) (-1) rfl g hg).toRingHom) =
      Spec.map z ≫ (Spec.map k ≫ Spec.map loc)
    change _ = Spec.map (k ≫ z) ≫ Spec.map loc at h
    exact h.trans ((congrArg (· ≫ Spec.map loc) (Spec.map_comp k z)).trans (Category.assoc _ _ _))

lemma invertChart_right_ring {A : Type u} [CommRing A] [Algebra F A]
    (l : D (-1 : F) →ₐ[F] A) :
    (l.comp (quarticBack false (1 : F) one_ne_zero (-1) 1 (neg_neg _).symm)).comp
        (quarticBack false (1 : F) one_ne_zero 1 (-1) rfl) = l := by
  rw [AlgHom.comp_assoc, quarticBack_comp, AlgHom.comp_id]

lemma invertChart_right_map {A : Type u} [CommRing A] [Algebra F A]
    (g : B (-1 : F) →ₐ[F] A) (hg : IsUnit (g (x (-1)))) :
    Spec.map (CommRingCat.ofHom
        ((IsLocalization.Away.liftAlgHom (S := D (-1 : F)) (x (-1)) hg).comp
          (quarticBack false (1 : F) one_ne_zero (-1) 1 (neg_neg _).symm)).toRingHom) ≫
      quarticInclusion false (1 : F) one_ne_zero rightChart =
      Spec.map (CommRingCat.ofHom g.toRingHom) := by
  let l := IsLocalization.Away.liftAlgHom (S := D (-1 : F)) (x (-1)) hg
  let back := quarticBack false (1 : F) one_ne_zero (-1) 1 (neg_neg (1 : F)).symm
  let forth := quarticBack false (1 : F) one_ne_zero 1 (-1) rfl
  let loc := IsScalarTower.toAlgHom F (B (-1 : F)) (D (-1 : F))
  let cat {P Q : Type u} [CommRing P] [CommRing Q] [Algebra F P] [Algebra F Q]
      (f : P →ₐ[F] Q) := CommRingCat.ofHom f.toRingHom
  have H : cat forth ≫ cat (l.comp back) = cat l :=
    congrArg (fun h : D (-1 : F) →ₐ[F] A => cat h) (invertChart_right_ring l)
  have H' : cat loc ≫ cat l = cat g := by
    apply CommRingCat.hom_ext
    exact RingHom.ext (IsLocalization.Away.lift_eq (S := D (-1 : F)) (x (-1)) hg)
  change Spec.map (cat (l.comp back)) ≫ (Spec.map (cat forth) ≫ Spec.map (cat loc)) = Spec.map (cat g)
  rw [← Category.assoc, ← Spec.map_comp, H, ← Spec.map_comp, H']

lemma invertChart_right_left_map {A : Type u} [CommRing A] [Algebra F A]
    (g : B (-1 : F) →ₐ[F] A) (hg : IsUnit (g (x (-1)))) :
    Spec.map (CommRingCat.ofHom (invertChart (-1 : F) 1 (neg_neg _).symm g hg).toRingHom) =
      Spec.map (CommRingCat.ofHom
        ((IsLocalization.Away.liftAlgHom (S := D (-1 : F)) (x (-1)) hg).comp
          (quarticBack false (1 : F) one_ne_zero (-1) 1 (neg_neg _).symm)).toRingHom) ≫
      quarticInclusion false (1 : F) one_ne_zero leftChart :=
  invertChart_spec (-1 : F) 1 (neg_neg _).symm g hg

lemma glue_from_right {T : Scheme.{u}} (m : T ⟶ quarticOverlap false (1 : F))
    (p : T ⟶ quarticPatch false (1 : F) leftChart) (q : T ⟶ quarticPatch false (1 : F) rightChart)
    (hp : p = m ≫ quarticInclusion false (1 : F) one_ne_zero leftChart)
    (hq : m ≫ quarticInclusion false (1 : F) one_ne_zero rightChart = q) :
    p ≫ ι (F := F) leftChart = q ≫ ι (F := F) rightChart := by
  rw [hp, ← hq, Category.assoc, Category.assoc]
  exact congrArg (m ≫ ·) (twoCondition (quarticInclusion false (1 : F) one_ne_zero))

lemma invertChart_right {A : Type u} [CommRing A] [Algebra F A]
    (g : B (-1 : F) →ₐ[F] A) (hg : IsUnit (g (x (-1)))) :
    fromChart leftChart (invertChart (-1 : F) 1 (neg_neg _).symm g hg) = fromChart rightChart g :=
  glue_from_right _ _ _ (invertChart_right_left_map g hg) (invertChart_right_map g hg)

lemma invertChart_same {A : Type u} [CommRing A] [Algebra F A]
    (i : ChartIndex.{u}) (g : chart (F := F) i →ₐ[F] A) (hg : IsUnit (g (x (quarticSign (F := F) i)))) :
    fromChart (opposite i) (invertChart (F := F) _ _ (sign_opposite (F := F) i) g hg) = fromChart (F := F) i g := by
  obtain ⟨_ | _⟩ := i
  · exact invertChart_left g hg
  · exact invertChart_right g hg

lemma chart_valuation_extend (S : ValuativeCommSq (E (F := F)).hom)
    [Algebra F S.R] [Algebra F S.K] [IsScalarTower F S.R S.K]
    (i : ChartIndex.{u}) (g : chart (F := F) i →ₐ[F] S.K)
    (hg : ∃ a, algebraMap S.R S.K a = g (x (quarticSign (F := F) i))) :
    ∃ l : chart (F := F) i →ₐ[F] S.R, (IsScalarTower.toAlgHom F S.R S.K).comp l = g := by
  obtain ⟨a, ha⟩ := hg
  let s := quarticSign (F := F) i
  letI : IsIntegrallyClosed S.R :=
    IsIntegrallyClosed.of_equiv (ValuationRing.equivInteger S.R S.K).symm
  have he : g (y s)^2 = algebraMap S.R S.K (algebraMap F S.R s * (a^3-a)) := by
    rw [equation, map_mul, map_sub, map_pow, ha, ← IsScalarTower.algebraMap_apply]
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := S.R) (K := S.K) (n := 2) (by decide) (he ▸ isIntegral_algebraMap)
  have h : b^2 = algebraMap F S.R s * (a^3-a) := by
    apply IsFractionRing.injective S.R S.K
    rw [map_pow, hb, he]
  have h' : algebraMap F S.R (curveScale false (1 : F)) * b^2 =
      algebraMap F S.R s * curveRhs false (algebraMap F S.R (1 : F)) a := by
    simpa [curveScale,curveRhs] using h
  let l := quarticHom false (1 : F) s a b h'
  refine ⟨l,?_⟩
  apply quarticHom_ext false (1 : F)
  · change algebraMap S.R S.K (l (x s)) = g (x s)
    rw [show l (x s) = a from quarticHom_var_zero _ _ _ _ _ _,ha]
  · change algebraMap S.R S.K (l (y s)) = g (y s)
    rw [show l (y s) = b from quarticHom_var_one _ _ _ _ _ _,hb]

lemma integral_or_inverse (S : ValuativeCommSq (E (F := F)).hom) (z : S.K) :
    (∃ a, algebraMap S.R S.K a = z) ∨ (∃ a, algebraMap S.R S.K a = z⁻¹) := by
  let v := ValuationRing.valuation S.R S.K
  simp only [← ValuationRing.mem_integer_iff S.R S.K, Valuation.mem_integer_iff]
  rcases le_total (v z) 1 with h|h
  · exact Or.inl h
  · exact Or.inr (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)

lemma cubic_exists_valuative : ValuativeCriterion.Existence (E (F := F)).hom := by
  intro S
  obtain ⟨r, hr⟩ := Spec.map_surjective S.i₂
  letI : Algebra F S.R := r.hom.toAlgebra
  letI : Algebra F S.K := Algebra.compHom S.K (algebraMap F S.R)
  letI : IsScalarTower F S.R S.K :=
    IsScalarTower.of_algebraMap_eq' (R := F) (S := S.R) (A := S.K) rfl
  let j := Spec.map (CommRingCat.ofHom (algebraMap S.R S.K))
  have hs : S.i₂ = Spec.map (CommRingCat.ofHom (algebraMap F S.R)) := hr.symm
  have hS : S.i₁ ≫ (E (F := F)).hom = Spec.map (CommRingCat.ofHom (algebraMap F S.K)) := by
    rw [S.commSq.w, hs, ← Spec.map_comp]
    rfl
  obtain ⟨i,g,hg⟩ := fromChart_exists S.i₁ hS
  have hadd (i : ChartIndex.{u}) (g : chart (F := F) i →ₐ[F] S.K) (hg : fromChart (F := F) i g = S.i₁)
      (hi : ∃ a, algebraMap S.R S.K a = g (x (quarticSign (F := F) i))) :
        S.commSq.HasLift := by
    obtain ⟨l, hl⟩ := chart_valuation_extend S i g hi
    refine ⟨⟨fromChart (F := F) i l, ?_, ?_⟩⟩
    · change j ≫ fromChart (F := F) i l = S.i₁
      rw [← hg,fromChart,fromChart,← Category.assoc,← Spec.map_comp]
      congr 2
      exact CommRingCat.hom_ext (congrArg AlgHom.toRingHom hl)
    · exact (fromChart_over i l).trans hs.symm
  rcases integral_or_inverse S (g (x (quarticSign (F := F) i))) with h | h
  · exact hadd i g hg h
  · by_cases hz : g (x (quarticSign (F := F) i)) = 0
    · exact hadd i g hg ⟨0, by rw [map_zero,hz]⟩
    · let hu := isUnit_iff_ne_zero.mpr hz
      refine hadd (opposite i) (invertChart (F := F) _ _ (sign_opposite (F := F) i) g hu) ?_ ?_
      · exact (invertChart_same i g hu).trans hg
      · rw [invertChart_x]
        exact h

lemma fromChart_injective {A : Type u} [CommRing A] [Algebra F A] (i : ChartIndex.{u}) :
    Function.Injective (fromChart (F := F) (A := A) i) := by
  intro g h H
  unfold fromChart at H
  have He := (cancel_mono (ι (F := F) i)).mp H
  exact AlgHom.coe_ringHom_injective (congrArg CommRingCat.Hom.hom (Spec.map_injective He))

lemma fromChart_comp {A L : Type u} [CommRing A] [CommRing L] [Algebra F A] [Algebra F L]
    (i : ChartIndex.{u}) (g : chart (F := F) i →ₐ[F] A) (r : A →ₐ[F] L) :
    Spec.map (CommRingCat.ofHom r.toRingHom) ≫ fromChart (F := F) i g =
    fromChart (F := F) i (r.comp g) := by
  rw [fromChart, ← Category.assoc, ← Spec.map_comp, fromChart]
  rfl

lemma otherChart_x_unit {L : Type u} [Field L] [Algebra F L] {i j : ChartIndex.{u}}
    (hij : i ≠ j) (g : chart (F := F) i →ₐ[F] L) (h : chart (F := F) j →ₐ[F] L)
    (he : fromChart (F := F) i g = fromChart (F := F) j h) :
    IsUnit (g (x (quarticSign (F := F) i))) := by
  let q := Spec.map (CommRingCat.ofHom g.toRingHom) (⊥ : PrimeSpectrum L)
  have hmem : ι (F := F) i q ∈ Set.range (ι (F := F) j) := by
    refine ⟨Spec.map (CommRingCat.ofHom h.toRingHom) (⊥ : PrimeSpectrum L), ?_⟩
    exact (congrArg (fun m : Spec (.of L) ⟶ (E (F := F)).left =>
      m (⊥ : PrimeSpectrum L)) he).symm
  have he' := (two_cross (quarticInclusion false (1 : F) one_ne_zero) j i hij.symm q).mp hmem
  rw [quarticInclusion_range] at he'
  apply isUnit_iff_ne_zero.mpr
  intro hz
  exact he' (by change g (x (quarticSign (F := F) i)) ∈ (⊥ : Ideal L); simp [hz])

lemma opposite_eq {i j : ChartIndex.{u}} (h : j ≠ i) : opposite i = j := by
  obtain ⟨_ | _⟩ := i <;> obtain ⟨_ | _⟩ := j
  · exact (h rfl).elim
  · rfl
  · rfl
  · exact (h rfl).elim

lemma cubic_unique_valuative : ValuativeCriterion.Uniqueness (E (F := F)).hom := by
  intro S
  obtain ⟨r, hr⟩ := Spec.map_surjective S.i₂
  letI : Algebra F S.R := r.hom.toAlgebra
  letI : Algebra F S.K := Algebra.compHom S.K (algebraMap F S.R)
  letI : IsScalarTower F S.R S.K :=
    IsScalarTower.of_algebraMap_eq' (R := F) (S := S.R) (A := S.K) rfl
  let a := IsScalarTower.toAlgHom F S.R S.K
  let j := Spec.map (CommRingCat.ofHom a.toRingHom)
  have hs : S.i₂ = Spec.map (CommRingCat.ofHom (algebraMap F S.R)) := hr.symm
  constructor
  intro l₁ l₂
  ext : 1
  obtain ⟨i,g,hg⟩ := fromChart_exists (F := F) l₁.l (l₁.fac_right.trans hs)
  obtain ⟨i',h,hh⟩ := fromChart_exists (F := F) l₂.l (l₂.fac_right.trans hs)
  have he : fromChart (F := F) i (a.comp g) = fromChart (F := F) i' (a.comp h) := by
    rw [← fromChart_comp, ← fromChart_comp, hg, hh]
    exact l₁.fac_left.trans l₂.fac_left.symm
  rw [← hg, ← hh]
  have cancel (i : ChartIndex.{u}) (g h : chart (F := F) i →ₐ[F] S.R)
      (he : fromChart (F := F) i (a.comp g) = fromChart (F := F) i (a.comp h)) :
      fromChart (F := F) i g = fromChart (F := F) i h := by
    congr 1
    ext z
    exact IsFractionRing.injective S.R S.K (DFunLike.congr_fun (fromChart_injective i he) z)
  by_cases hi : i = i'
  · subst i'
    exact cancel i g h he
  · have hu := otherChart_x_unit hi (a.comp g) (a.comp h) he
    have hi' : opposite i = i' := opposite_eq (Ne.symm hi)
    have hfield := invertChart_same (F := F) i (a.comp g) hu
    have hcoord := invertChart_x (F := F) _ _ (sign_opposite (F := F) i) (a.comp g) hu
    have heconj : a (g (x (quarticSign (F := F) i))) *
        a (h (x (quarticSign (F := F) i'))) = 1 := by
      subst i'
      have heq := fromChart_injective (opposite i) (hfield.trans he)
      change (a.comp g) (x (quarticSign (F := F) i)) *
        (a.comp h) (x (quarticSign (F := F) (opposite i))) = 1
      rw [← DFunLike.congr_fun heq _, hcoord]
      exact mul_inv_cancel₀ (isUnit_iff_ne_zero.mp hu)
    have hunit : IsUnit (g (x (quarticSign (F := F) i))) := by
      refine IsUnit.of_mul_eq_one (h (x (quarticSign (F := F) i'))) (IsFractionRing.injective S.R S.K ?_)
      rw [map_mul, map_one]
      exact heconj
    rw [← invertChart_same (F := F) i g hunit]
    revert heconj
    subst i'
    intro _
    apply cancel (opposite i)
    rw [← fromChart_comp, invertChart_same]
    rw [fromChart_comp]
    exact he

lemma compactSpace_cubic : CompactSpace (E (F := F)).left := by
  have h : Set.range (ι (F := F) leftChart) ∪ Set.range (ι (F := F) rightChart) = Set.univ :=
    Set.eq_univ_of_forall (quartic_cover false (1 : F) one_ne_zero)
  exact ⟨h ▸ (isCompact_range (ι (F := F) leftChart).continuous).union
    (isCompact_range (ι (F := F) rightChart).continuous)⟩

lemma cubic_proper [Smooth (E (F := F)).hom] : IsProper (E (F := F)).hom := by
  letI := compactSpace_cubic (F := F)
  letI := LocallyOfFiniteType.isLocallyNoetherian (E (F := F)).hom
  exact IsProper.of_valuativeCriterion (E (F:=F)).hom
    (ValuativeCriterion.iff.mpr ⟨cubic_exists_valuative,cubic_unique_valuative⟩)

end CubicProper

open CartesianMonoidalCategory MonoidalCategory

namespace PointGroup
variable {F : Type u} [Field F] [IsAlgClosed F]

abbrev S (F : Type u) [Field F] := Spec (CommRingCat.of F)
abbrev P (X : Over (S F)) := 𝟙_ (Over (S F)) ⟶ X

lemma checked_on_points {X Y : Over (S F)} [IsReduced X.left]
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom]
    {f g : X ⟶ Y} (h : ∀ p : P X, p ≫ f = p ≫ g) : f = g := by
  apply Over.OverMorphism.ext
  haveI : LocallyOfFiniteType (f.left ≫ Y.hom) := f.w.symm ▸ inferInstance
  apply ext_of_apply_eq Y.hom Set.univ isOpen_univ.isLocallyClosed dense_univ
  · intro x _ hx
    let p : P X := Over.homMk (pointOfClosedPoint X.hom x hx)
      (pointOfClosedPoint_comp X.hom x hx)
    have e : p.left ≫ f.left = p.left ≫ g.left := congrArg (fun q : P Y => q.left) (h p)
    have h' : f.left (p.left (IsLocalRing.closedPoint F)) =
        g.left (p.left (IsLocalRing.closedPoint F)) :=
      congrArg (fun q : S F ⟶ Y.left => q (IsLocalRing.closedPoint F)) e
    rw [show p.left (IsLocalRing.closedPoint F) = x from pointOfClosedPoint_apply _ _ _ _] at h'
    exact h' 
  · exact f.w.trans g.w.symm

section
variable {X : Over (S F)} [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]

lemma smooth_tensor {Y Z : Over (S F)} [Smooth Y.hom] [Smooth Z.hom] :
    Smooth (Y ⊗ Z).hom := by
  change Smooth (pullback.fst Y.hom Z.hom ≫ Y.hom)
  infer_instance

def from_additive_group {G : Type*} [AddCommGroup G]
    (e : P X ≃ G) (mu : X ⊗ X ⟶ X) (nu : X ⟶ X)
    (hmul : ∀ p : P (X ⊗ X), e (p ≫ mu) =
      e (p ≫ fst X X) + e (p ≫ snd X X))
    (hinv : ∀ p : P X, e (p ≫ nu) = -e p) : CommGrp (Over (S F)) := by
  haveI : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  haveI : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  haveI : IsIntegral (X ⊗ X).left := inferInstanceAs (IsIntegral (pullback X.hom X.hom))
  haveI : Smooth (X ⊗ X).hom := smooth_tensor
  haveI : IsLocallyNoetherian (X ⊗ X).left := LocallyOfFiniteType.isLocallyNoetherian (X ⊗ X).hom
  haveI : IsIntegral ((X ⊗ X) ⊗ X).left :=
    inferInstanceAs (IsIntegral (pullback (X ⊗ X).hom X.hom))
  haveI : Smooth ((X ⊗ X) ⊗ X).hom := smooth_tensor
  haveI : IsIntegral (𝟙_ (Over (S F)) ⊗ X).left :=
    inferInstanceAs (IsIntegral (pullback (𝟙 (S F)) X.hom))
  haveI : IsIntegral (X ⊗ 𝟙_ (Over (S F))).left :=
    inferInstanceAs (IsIntegral (pullback X.hom (𝟙 (S F))))
  haveI : Smooth (𝟙_ (Over (S F))).hom := inferInstanceAs (Smooth (𝟙 (S F)))
  haveI : Smooth (𝟙_ (Over (S F)) ⊗ X).hom := smooth_tensor
  haveI : Smooth (X ⊗ 𝟙_ (Over (S F))).hom := smooth_tensor
  let z := e.symm 0
  have hz : e z = 0 := e.apply_symm_apply 0
  have eval_mu {T : Over (S F)} (p : P T) (a : T ⟶ X ⊗ X) :
      e (p ≫ a ≫ mu) = e (p ≫ a ≫ fst X X) + e (p ≫ a ≫ snd X X) := by
    simpa only [Category.assoc] using hmul (p ≫ a)
  have eval_eta {T : Over (S F)} (p : P T) (a : T ⟶ 𝟙_ (Over (S F))) :
      e (p ≫ a ≫ z) = 0 := by
    rw [← Category.assoc, show p ≫ a = 𝟙 _ from Subsingleton.elim _ _, Category.id_comp, hz]
  letI : GrpObj X :=
    { one := z
      mul := mu
      inv := nu
      one_mul := by
        apply checked_on_points
        intro p
        apply e.injective
        rw [eval_mu, whiskerRight_fst, whiskerRight_snd, eval_eta, zero_add]
        rfl
      mul_one := by
        apply checked_on_points
        intro p
        apply e.injective
        rw [eval_mu, whiskerLeft_fst, whiskerLeft_snd, eval_eta, add_zero]
        rfl
      mul_assoc := by
        apply checked_on_points
        intro p
        apply e.injective
        rw [eval_mu, whiskerRight_fst, whiskerRight_snd, eval_mu]
        rw [← Category.assoc p (α_ X X X).hom, eval_mu, whiskerLeft_fst, whiskerLeft_snd]
        rw [eval_mu]
        simp only [Category.assoc, associator_hom_fst, associator_hom_snd_fst, associator_hom_snd_snd, add_assoc]
      left_inv := by
        apply checked_on_points
        intro p
        apply e.injective
        rw [eval_mu, lift_fst, lift_snd, Category.comp_id, hinv, neg_add_cancel, eval_eta]
      right_inv := by
        apply checked_on_points
        intro p
        apply e.injective
        rw [eval_mu, lift_fst, lift_snd, Category.comp_id, hinv, add_neg_cancel, eval_eta] }
  letI : IsCommMonObj X :=
    { mul_comm := by
        apply checked_on_points
        intro p
        apply e.injective
        change e (p ≫ (β_ X X).hom ≫ mu) = e (p ≫ mu)
        rw [eval_mu, hmul]
        simp [add_comm] }
  exact ⟨X⟩

end
end PointGroup

section

universe v

open Classical WeierstrassCurve.Affine

section
variable {B : Type u} [CommRing B]

def chordDenom (x w u v : B) : B := u^2 - (x+w)*v^2

def chordNumer (x w y u v : B) : B :=
  u*(x*v^2-chordDenom x w u v)-y*v^3

lemma chordEquation (x w y z u v : B) (hy : y^2=x^3-x)
    (h₁ : u*(w-x)=v*(z-y)) (h₂ : u*(z+y)=v*(w^2+x*w+x^2-1)) :
    chordNumer x w y u v ^ 2 =
      chordDenom x w u v ^ 3 - chordDenom x w u v * v^4 := by
  have h : 2*u*v*y-v*v*(w*w+x*w+x*x-1)+u*u*(w-x)=0 := by
    linear_combination u*h₁+v*h₂
  dsimp only [chordNumer,chordDenom]
  linear_combination v^6*hy + (u^2-(x+w)*v^2-x*v^2)*v^2*h

lemma chordRelations (x w y z : B) (hy : y^2=x^3-x) (hz : z^2=w^3-w) :
    (z-y)*(z+y)=(w-x)*(w^2+x*w+x^2-1) := by
  linear_combination hz-hy

lemma chordAffineEquation (D N v v' : B) (h : N^2=D^3-D*v^4) (hi : v*v'=1) :
    (N*v'^3)^2 = (D*v'^2)^3 - D*v'^2 := by
  linear_combination v'^6*h-D*v'^2*(1+v*v'+(v*v')^2+(v*v')^3)*hi

lemma chordReciprocalEquation (D N v D' : B) (h : N^2=D^3-D*v^4) (hi : D*D'=1) :
    (N*v*D'^2)^2 = -((v^2*D')^3 - v^2*D') := by
  linear_combination v^2*D'^4*h+(-v^6*D'^3+v^2*D'*(1+D*D'+(D*D')^2))*hi

end

lemma chordDomains_cover {F : Type u} [Field F] [CharZero F]
    (x w y z : F) (hy : y^2 = x^3-x) :
    w-x ≠ 0 ∨ chordDenom x w (z-y) (w-x) ≠ 0 ∨
      z+y ≠ 0 ∨ chordDenom x w (w^2+x*w+x^2-1) (z+y) ≠ 0 := by
  by_contra! h
  obtain ⟨hx,h₁,h₂,h₃⟩ := h
  have hw : w=x := sub_eq_zero.mp hx
  subst w
  have hz : z=y := sub_eq_zero.mp (by simpa [chordDenom] using h₁)
  subst z
  have hy0 : y = 0 := by
    have h : (2 : F)*y=0 := by rwa [two_mul]
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  subst y
  have hp : x^3-x=0 := by simpa using hy.symm
  have hq : x^2+x*x+x^2-1=0 := by
    simpa [chordDenom] using h₃
  have H : (2 : F) = 0 := by
    linear_combination -9*x*hp+(3*x^2-2)*hq
  norm_num at H

namespace CubicProduct
open Algebra.TensorProduct
variable {F : Type u} [Field F]

abbrev E := quarticCurve false (1 : F) one_ne_zero
abbrev B (i : ChartIndex.{u}) := quarticChart false (1 : F) (quarticSign i)
abbrev A (i j : ChartIndex.{u}) := B (F := F) i ⊗[F] B (F := F) j

def nx (i : ChartIndex.{u}) : B (F := F) i :=
  if i.down then -(quarticVar false (1 : F) (quarticSign i) 0) else quarticVar false (1 : F) (quarticSign i) 0

abbrev ny (i : ChartIndex.{u}) : B (F := F) i := quarticVar false (1 : F) (quarticSign i) 1

lemma eqn (i : ChartIndex.{u}) : ny (F := F) i ^ 2 = nx i ^ 3 - nx i := by
  have h := quarticEquation false (1 : F) (quarticSign i)
  obtain ⟨_ | _⟩ := i
  · simpa [nx, ny, quarticSign, curveScale, curveRhs] using h
  · simp [nx, ny, quarticSign, curveScale, curveRhs] at h ⊢
    linear_combination h

abbrev x (i j : ChartIndex.{u}) : A (F := F) i j := (includeLeft (R := F) (S := F) (A := B (F := F) i) (B := B (F := F) j)) (nx i)
abbrev y (i j : ChartIndex.{u}) : A (F := F) i j := (includeLeft (R := F) (S := F) (A := B (F := F) i) (B := B (F := F) j)) (ny i)
abbrev w (i j : ChartIndex.{u}) : A (F := F) i j := (includeRight (R := F) (A := B (F := F) i) (B := B (F := F) j)) (nx j)
abbrev z (i j : ChartIndex.{u}) : A (F := F) i j := (includeRight (R := F) (A := B (F := F) i) (B := B (F := F) j)) (ny j)

lemma eqn_left (i j : ChartIndex.{u}) : y (F := F) i j ^ 2 = x i j ^ 3 - x i j := by
  simpa only [map_pow,map_sub] using congrArg (includeLeft (R := F) (S := F) (A := B (F := F) i) (B := B (F := F) j)) (eqn i)

lemma eqn_right (i j : ChartIndex.{u}) : z (F := F) i j ^ 2 = w i j ^ 3 - w i j := by
  simpa only [map_pow,map_sub] using congrArg (includeRight (R := F) (A := B (F := F) i) (B := B (F := F) j)) (eqn j)

abbrev baseCover : (E (F := F)).left.OpenCover :=
  (twoGlue (quarticInclusion false (1 : F) one_ne_zero)).openCover

abbrev prodCover : (pullback (E (F := F)).hom (E (F := F)).hom).OpenCover :=
  Scheme.Pullback.openCoverOfLeftRight baseCover baseCover (E (F := F)).hom (E (F := F)).hom

def chartIso (i j : ChartIndex.{u}) :
    (prodCover (F := F)).X (i,j) ≅ Spec (CommRingCat.of (A (F := F) i j)) :=
  pullback.congrHom (quarticι_fac false (1 : F) one_ne_zero i)
    (quarticι_fac false (1 : F) one_ne_zero j) ≪≫ pullbackSpecIso F _ _

abbrev map (i j : ChartIndex.{u}) :=
  (chartIso (F := F) i j).inv ≫ (prodCover (F := F)).f (i,j)

def cover : (pullback (E (F := F)).hom (E (F := F)).hom).OpenCover :=
  Scheme.Cover.mkOfCovers (ChartIndex.{u} × ChartIndex.{u})
    (fun ij => Spec (CommRingCat.of (A (F := F) ij.1 ij.2))) (fun ij => map ij.1 ij.2)
    (fun p => by
      obtain ⟨⟨i,j⟩,q,hq⟩ := (prodCover (F := F)).exists_eq p
      refine ⟨(i,j), (chartIso i j).hom q,?_⟩
      change ((chartIso i j).hom ≫ (chartIso i j).inv ≫ (prodCover (F := F)).f (i,j)) q = p
      rwa [Iso.hom_inv_id_assoc])
    (fun ij => by
      haveI : IsOpenImmersion (chartIso (F := F) ij.1 ij.2).inv := IsOpenImmersion.of_isIso _
      haveI : IsOpenImmersion ((prodCover (F := F)).f (ij.1, ij.2)) := (prodCover (F := F)).map_prop _
      exact IsOpenImmersion.comp _ _)

abbrev leftAlg (i j : ChartIndex.{u}) : B (F := F) i →ₐ[F] A (F := F) i j := includeLeft
abbrev rightAlg (i j : ChartIndex.{u}) : B (F := F) j →ₐ[F] A (F := F) i j := includeRight

lemma comp_congr_fst {X Y Z : Scheme.{u}} {f f' : X ⟶ Z} {g g' : Y ⟶ Z}
    (h : f = f') (k : g = g') :
    (pullback.congrHom h k).inv ≫ pullback.fst f g = pullback.fst f' g' := by
  rw [pullback.congrHom_inv, pullback.map, pullback.lift_fst, Category.comp_id]

lemma comp_congr_snd {X Y Z : Scheme.{u}} {f f' : X ⟶ Z} {g g' : Y ⟶ Z}
    (h : f = f') (k : g = g') :
    (pullback.congrHom h k).inv ≫ pullback.snd f g = pullback.snd f' g' := by
  rw [pullback.congrHom_inv, pullback.map, pullback.lift_snd, Category.comp_id]

lemma cover_fst (i j : ChartIndex.{u}) :
    (prodCover (F := F)).f (i,j) ≫ pullback.fst (E (F := F)).hom (E (F := F)).hom =
      pullback.fst (quarticι false (1 : F) one_ne_zero i ≫ (E (F := F)).hom)
        (quarticι false (1 : F) one_ne_zero j ≫ (E (F := F)).hom) ≫
          quarticι false (1 : F) one_ne_zero i := by
  rw [Scheme.Pullback.openCoverOfLeftRight_f]
  change pullback.map _ _ _ _ _ _ _ _ _ ≫ _ = _
  rw [pullback.map, pullback.lift_fst]
  rfl

lemma cover_snd (i j : ChartIndex.{u}) :
    (prodCover (F := F)).f (i,j) ≫ pullback.snd (E (F := F)).hom (E (F := F)).hom =
      pullback.snd (quarticι false (1 : F) one_ne_zero i ≫ (E (F := F)).hom)
        (quarticι false (1 : F) one_ne_zero j ≫ (E (F := F)).hom) ≫
          quarticι false (1 : F) one_ne_zero j := by
  rw [Scheme.Pullback.openCoverOfLeftRight_f]
  change pullback.map _ _ _ _ _ _ _ _ _ ≫ _ = _
  rw [pullback.map, pullback.lift_snd]
  rfl

lemma map_fst (i j : ChartIndex.{u}) :
    map (F := F) i j ≫ pullback.fst (E (F := F)).hom (E (F := F)).hom =
      Spec.map (CommRingCat.ofHom (leftAlg (F := F) i j).toRingHom) ≫
        quarticι false (1 : F) one_ne_zero i := by
  let e := pullback.congrHom (quarticι_fac false (1 : F) one_ne_zero i)
    (quarticι_fac false (1 : F) one_ne_zero j)
  let d := pullbackSpecIso F (B (F := F) i) (B (F := F) j)
  change ((d.inv ≫ e.inv) ≫ (prodCover (F := F)).f (i,j)) ≫ pullback.fst _ _ = _
  calc
    _ = (d.inv ≫ e.inv) ≫ ((prodCover (F := F)).f (i,j) ≫ pullback.fst _ _) :=
      Category.assoc _ _ _
    _ = (d.inv ≫ e.inv) ≫ (pullback.fst _ _ ≫ quarticι false (1 : F) one_ne_zero i) :=
      congrArg ((d.inv ≫ e.inv) ≫ ·) (cover_fst i j)
    _ = _ := by
      have he := comp_congr_fst (quarticι_fac false (1 : F) one_ne_zero i)
        (quarticι_fac false (1 : F) one_ne_zero j)
      change e.inv ≫ _ = _ at he
      rw [Category.assoc, ← Category.assoc e.inv, he, ← Category.assoc, pullbackSpecIso_inv_fst]
      rfl

lemma map_snd (i j : ChartIndex.{u}) :
    map (F := F) i j ≫ pullback.snd (E (F := F)).hom (E (F := F)).hom =
      Spec.map (CommRingCat.ofHom (rightAlg (F := F) i j).toRingHom) ≫
        quarticι false (1 : F) one_ne_zero j := by
  let e := pullback.congrHom (quarticι_fac false (1 : F) one_ne_zero i)
    (quarticι_fac false (1 : F) one_ne_zero j)
  let d := pullbackSpecIso F (B (F := F) i) (B (F := F) j)
  change ((d.inv ≫ e.inv) ≫ (prodCover (F := F)).f (i,j)) ≫ pullback.snd _ _ = _
  calc
    _ = (d.inv ≫ e.inv) ≫ ((prodCover (F := F)).f (i,j) ≫ pullback.snd _ _) :=
      Category.assoc _ _ _
    _ = (d.inv ≫ e.inv) ≫ (pullback.snd _ _ ≫ quarticι false (1 : F) one_ne_zero j) :=
      congrArg ((d.inv ≫ e.inv) ≫ ·) (cover_snd i j)
    _ = _ := by
      have he := comp_congr_snd (quarticι_fac false (1 : F) one_ne_zero i)
        (quarticι_fac false (1 : F) one_ne_zero j)
      change e.inv ≫ _ = _ at he
      rw [Category.assoc, ← Category.assoc e.inv, he, ← Category.assoc, pullbackSpecIso_inv_snd]
      rfl

end CubicProduct

namespace CubicSwap

variable {F : Type u} [Field F]

abbrev E : Over (Spec (CommRingCat.of F)) := quarticCurve false (1 : F) one_ne_zero
abbrev B (s : F) := quarticChart false (1 : F) s
abbrev D (s : F) := quarticAway false (1 : F) s
abbrev x (s : F) := quarticVar false (1 : F) s 0
abbrev y (s : F) := quarticVar false (1 : F) s 1
abbrev X (s : F) := awayVar false (1 : F) s 0
abbrev Y (s : F) := awayVar false (1 : F) s 1
abbrev J (s : F) := awayInv false (1 : F) s

def swapRing (s s' : F) (h : s' = -s) : B s' →ₐ[F] B s :=
  quarticHom false (1 : F) s' (-x s) (y s) (by
    have h0 : y s ^ 2 = algebraMap F (B s) s * (x s ^ 3 - x s) := by
      simpa [curveScale,curveRhs] using quarticEquation false (1 : F) s
    simp only [curveScale,curveRhs, Bool.false_eq_true, if_false, map_one, one_mul, h, map_neg]
    rw [h0]
    ring)

lemma swapRing_x (s s' : F) (h : s' = -s) : swapRing s s' h (x s') = -x s :=
  quarticHom_var_zero _ _ _ _ _ _

lemma swapRing_y (s s' : F) (h : s' = -s) : swapRing s s' h (y s') = y s :=
  quarticHom_var_one _ _ _ _ _ _

abbrev incAlg (s : F) : B s →ₐ[F] D s := IsScalarTower.toAlgHom F (B s) (D s)

lemma swapRing_isUnit (s s' : F) (h : s' = -s) :
    IsUnit (((incAlg s).comp (swapRing s s' h)) (x s')) := by
  rw [AlgHom.comp_apply, swapRing_x, map_neg]
  exact (IsUnit.of_mul_eq_one (J s) (away_mul_inv false (1 : F) s)).neg

def swapLocalization (s s' : F) (h : s' = -s) : D s' →ₐ[F] D s :=
  IsLocalization.Away.liftAlgHom (S := D s') (f := (incAlg s).comp (swapRing s s' h)) (x s')
    (swapRing_isUnit s s' h)

lemma swapLocalization_comp (s s' : F) (h : s' = -s) :
    (swapLocalization s s' h).comp (incAlg s') = (incAlg s).comp (swapRing s s' h) := by
  ext a
  exact IsLocalization.Away.lift_eq (S := D s') (x s') (swapRing_isUnit s s' h) a

lemma swapLocalization_X (s s' : F) (h : s' = -s) :
    swapLocalization s s' h (X s') = -X s := by
  calc
    _ = incAlg s (swapRing s s' h (x s')) := DFunLike.congr_fun (swapLocalization_comp s s' h) (x s')
    _ = _ := by rw [swapRing_x, map_neg]; rfl

lemma swapLocalization_Y (s s' : F) (h : s' = -s) :
    swapLocalization s s' h (Y s') = Y s := by
  rw [show swapLocalization s s' h (Y s') = incAlg s (swapRing s s' h (y s')) from
    DFunLike.congr_fun (swapLocalization_comp s s' h) (y s')]
  rw [swapRing_y]
  rfl

lemma swapLocalization_J (s s' : F) (h : s' = -s) :
    swapLocalization s s' h (J s') = -J s := by
  have hx : IsUnit (-X s) := (IsUnit.of_mul_eq_one (J s) (away_mul_inv false (1 : F) s)).neg
  apply hx.mul_left_cancel
  have he := congrArg (swapLocalization s s' h) (away_mul_inv false (1 : F) s')
  change swapLocalization s s' h (X s' * J s') = _ at he
  rw [map_mul, swapLocalization_X, map_one] at he
  rw [he, neg_mul_neg]
  exact (away_mul_inv false (1 : F) s).symm

abbrev back (s s' : F) (h : s' = -s) :=
  quarticBack false (1 : F) one_ne_zero s s' h

lemma back_X (s s' : F) (h : s' = -s) : back s s' h (X s') = J s := by
  simpa only [map_one, one_mul] using quarticBack_zero false (1 : F) one_ne_zero s s' h

lemma back_Y (s s' : F) (h : s' = -s) : back s s' h (Y s') = Y s * J s^2 := by
  simpa only [map_one, one_mul] using quarticBack_one false (1 : F) one_ne_zero s s' h

lemma back_J (s s' : F) (h : s' = -s) : back s s' h (J s') = X s := by
  simpa only [inv_one,map_one,one_mul] using quarticBack_inv false (1 : F) one_ne_zero s s' h

lemma swap_back (s s' : F) (h : s' = -s) (h' : s = -s') :
    (swapLocalization s s' h).comp (back s' s h') =
      (back s s' h).comp (swapLocalization s' s h') := by
  apply IsLocalization.algHom_ext (Submonoid.powers (x s))
  apply quarticHom_ext false (1 : F)
  · change swapLocalization s s' h (back s' s h' (X s)) =
      back s s' h (swapLocalization s' s h' (X s))
    rw [back_X, swapLocalization_J, swapLocalization_X, map_neg, back_X]
  · change swapLocalization s s' h (back s' s h' (Y s)) =
      back s s' h (swapLocalization s' s h' (Y s))
    rw [back_Y, map_mul, map_pow, swapLocalization_Y, swapLocalization_J,
      swapLocalization_Y, back_Y]
    ring

def flipPatch : ∀ i : ChartIndex.{u}, quarticPatch false (1 : F) i ⟶ (E (F := F)).left
  | ⟨false⟩ => Spec.map (CommRingCat.ofHom (swapRing (1 : F) (-1) rfl).toRingHom) ≫
    quarticι false (1 : F) one_ne_zero rightChart
  | ⟨true⟩ => Spec.map (CommRingCat.ofHom (swapRing (-1 : F) 1 (neg_neg (1 : F)).symm).toRingHom) ≫
    quarticι false (1 : F) one_ne_zero leftChart

lemma flipPatch_agree :
    quarticInclusion false (1 : F) one_ne_zero leftChart ≫ flipPatch leftChart =
      quarticInclusion false (1 : F) one_ne_zero rightChart ≫ flipPatch rightChart := by
  let h : (1 : F) = -(-1) := (neg_neg (1 : F)).symm
  let δ := (back (1 : F) (-1) rfl).comp (swapLocalization (-1) 1 h)
  let p := Spec.map (CommRingCat.ofHom δ.toRingHom)
  have hpL : p ≫ quarticInclusion false (1 : F) one_ne_zero leftChart =
      quarticInclusion false (1 : F) one_ne_zero rightChart ≫
        Spec.map (CommRingCat.ofHom (swapRing (-1 : F) 1 h).toRingHom) := by
    change Spec.map (CommRingCat.ofHom δ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (incAlg 1).toRingHom) =
      (Spec.map (CommRingCat.ofHom (back (1 : F) (-1) rfl).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (incAlg (-1)).toRingHom)) ≫
        Spec.map (CommRingCat.ofHom (swapRing (-1 : F) 1 h).toRingHom)
    simp only [Category.assoc, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact congrArg (back (1 : F) (-1) rfl)
      (DFunLike.congr_fun (swapLocalization_comp (-1 : F) 1 h) a)
  have hpR : p ≫ quarticInclusion false (1 : F) one_ne_zero rightChart =
      quarticInclusion false (1 : F) one_ne_zero leftChart ≫
        Spec.map (CommRingCat.ofHom (swapRing (1 : F) (-1) rfl).toRingHom) := by
    change Spec.map (CommRingCat.ofHom δ.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom (back (1 : F) (-1) rfl).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (incAlg (-1)).toRingHom)) =
      Spec.map (CommRingCat.ofHom (incAlg 1).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (swapRing (1 : F) (-1) rfl).toRingHom)
    simp only [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change δ (back (1 : F) (-1) rfl (incAlg (-1) a)) =
      incAlg (1 : F) (swapRing 1 (-1) rfl a)
    have hδ : δ = (swapLocalization (1 : F) (-1) rfl).comp (back (-1) 1 h) :=
      (swap_back (1 : F) (-1) rfl h).symm
    rw [hδ, AlgHom.comp_apply]
    have hc := DFunLike.congr_fun (quarticBack_comp false (1 : F) one_ne_zero (-1) 1 h rfl)
      (incAlg (-1 : F) a)
    change back (-1 : F) 1 h (back (1 : F) (-1) rfl (incAlg (-1) a)) = _ at hc
    rw [hc]
    exact DFunLike.congr_fun (swapLocalization_comp (1 : F) (-1) rfl) a
  change quarticInclusion false (1 : F) one_ne_zero leftChart ≫ (_ ≫ _) =
    quarticInclusion false (1 : F) one_ne_zero rightChart ≫ (_ ≫ _)
  rw [← Category.assoc, ← hpR, ← Category.assoc, ← hpL, Category.assoc, Category.assoc]
  exact congrArg (p ≫ ·) (twoCondition (quarticInclusion false (1 : F) one_ne_zero)).symm

def flip : (E (F := F)).left ⟶ (E (F := F)).left :=
  twoDesc (quarticInclusion false (1 : F) one_ne_zero) flipPatch flipPatch_agree

lemma flip_fac (i : ChartIndex.{u}) : quarticι false (1 : F) one_ne_zero i ≫ flip = flipPatch i :=
  twoι_desc _ _ _ i

end CubicSwap

namespace CubicNeg
open CubicProper
variable {F : Type u} [Field F]

def reflectRing (s : F) : CubicProper.B s →ₐ[F] CubicProper.B s :=
  quarticHom false (1 : F) s (x s) (-y s) (by
    have h : (-y s) ^ 2 = (y s) ^ 2 := by ring
    rw [h]
    exact quarticEquation false (1 : F) s)

lemma reflectRing_x (s : F) : reflectRing s (x s) = x s :=
  quarticHom_var_zero _ _ _ _ _ _

lemma reflectRing_y (s : F) : reflectRing s (y s) = -y s :=
  quarticHom_var_one _ _ _ _ _ _

abbrev inc (s : F) := IsScalarTower.toAlgHom F (CubicProper.B s) (D s)

lemma reflectUnit (s : F) : IsUnit (((inc s).comp (reflectRing s)) (x s)) := by
  rw [AlgHom.comp_apply, reflectRing_x]
  exact IsUnit.of_mul_eq_one _ (away_mul_inv false (1 : F) s)

def reflectLoc (s : F) : D s →ₐ[F] D s :=
  IsLocalization.Away.liftAlgHom (S := D s) (f := (inc s).comp (reflectRing s)) _ (reflectUnit s)

lemma reflectLoc_inc (s : F) (a : CubicProper.B s) :
    reflectLoc s (inc s a) = inc s (reflectRing s a) :=
  IsLocalization.Away.lift_eq (S := D s) (x s) (reflectUnit s) a

lemma reflectLoc_x (s : F) : reflectLoc s (awayVar false (1 : F) s 0) = awayVar false (1 : F) s 0 := by
  rw [show awayVar false (1 : F) s 0 = inc s (x s) from rfl, reflectLoc_inc, reflectRing_x]

lemma reflectLoc_y (s : F) : reflectLoc s (awayVar false (1 : F) s 1) = -awayVar false (1 : F) s 1 := by
  rw [show awayVar false (1 : F) s 1 = inc s (y s) from rfl, reflectLoc_inc, reflectRing_y, map_neg]

lemma reflectLoc_inv (s : F) : reflectLoc s (awayInv false (1 : F) s) = awayInv false (1 : F) s := by
  apply (IsUnit.of_mul_eq_one _ (away_mul_inv false (1 : F) s)).mul_left_cancel
  have h := congrArg (reflectLoc s) (away_mul_inv false (1 : F) s)
  rw [map_mul, reflectLoc_x, map_one] at h
  rw [h, away_mul_inv]

lemma reflectLoc_back (s t : F) (h : t = -s) :
    (reflectLoc s).comp (quarticBack false (1 : F) one_ne_zero s t h) =
    (quarticBack false (1 : F) one_ne_zero s t h).comp (reflectLoc t) := by
  apply IsLocalization.algHom_ext (Submonoid.powers (x t))
  apply quarticHom_ext false (1 : F)
  · change reflectLoc s (quarticBack false (1 : F) one_ne_zero s t h (awayVar false (1 : F) t 0)) =
      quarticBack false (1 : F) one_ne_zero s t h (reflectLoc t (awayVar false (1 : F) t 0))
    simp only [reflectLoc_x, quarticBack_zero, map_one, one_mul, reflectLoc_inv]
  · change reflectLoc s (quarticBack false (1 : F) one_ne_zero s t h (awayVar false (1 : F) t 1)) =
      quarticBack false (1 : F) one_ne_zero s t h (reflectLoc t (awayVar false (1 : F) t 1))
    simp only [reflectLoc_y, quarticBack_one, map_one, one_mul, map_mul, map_pow, reflectLoc_inv, map_neg, neg_mul]

abbrev patch (i : ChartIndex.{u}) : quarticPatch false (1 : F) i ⟶ quarticPatch false (1 : F) i :=
  Spec.map (CommRingCat.ofHom (reflectRing (quarticSign i : F)).toRingHom)

abbrev overlap : quarticOverlap false (1 : F) ⟶ quarticOverlap false (1 : F) :=
  Spec.map (CommRingCat.ofHom (reflectLoc (1 : F)).toRingHom)

lemma patch_agree (i : ChartIndex.{u}) :
    quarticInclusion false (1 : F) one_ne_zero i ≫ patch i =
      overlap ≫ quarticInclusion false (1 : F) one_ne_zero i := by
  obtain ⟨_ | _⟩ := i
  · rw [quarticInclusion, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun a => (reflectLoc_inc (1 : F) a).symm)
  · rw [quarticInclusion]
    simp only [Category.assoc, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    let b := quarticBack false (1 : F) one_ne_zero (1 : F) (-1) rfl
    change b (inc (-1) (reflectRing (-1) a)) = reflectLoc 1 (b (inc (-1) a))
    rw [← reflectLoc_inc]
    exact (DFunLike.congr_fun (reflectLoc_back (1 : F) (-1) rfl) (inc (-1) a)).symm

def reflect : (E (F := F)).left ⟶ (E (F := F)).left :=
  twoDesc (quarticInclusion false (1 : F) one_ne_zero) (fun i => patch i ≫ ι i)
    (by
      change quarticInclusion false (1 : F) one_ne_zero leftChart ≫ (patch leftChart ≫ ι leftChart) =
        quarticInclusion false (1 : F) one_ne_zero rightChart ≫ (patch rightChart ≫ ι rightChart)
      rw [← Category.assoc, patch_agree, ← Category.assoc, patch_agree]
      simp only [Category.assoc]
      exact congrArg (overlap (F := F) ≫ ·)
        (twoCondition (quarticInclusion false (1 : F) one_ne_zero)))

lemma reflect_fac (i : ChartIndex.{u}) : ι (F := F) i ≫ reflect = patch i ≫ ι i :=
  twoι_desc _ _ _ i

lemma reflect_on_chart {A : Type u} [CommRing A] [Algebra F A] (i : ChartIndex.{u})
    (a : chart (F := F) i →ₐ[F] A) :
    fromChart i a ≫ reflect = fromChart i (a.comp (reflectRing (quarticSign (F := F) i))) := by
  unfold fromChart
  rw [Category.assoc, reflect_fac, ← Category.assoc, ← Spec.map_comp]
  rfl

lemma patch_over (i : ChartIndex.{u}) :
    patch (F := F) i ≫ quarticStruct false (1 : F) i = quarticStruct false (1 : F) i := by
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext
    ((reflectRing (quarticSign i : F)).comp_algebraMap))

lemma reflect_over : reflect ≫ (E (F := F)).hom = (E (F := F)).hom := by
  apply two_hom_ext (quarticInclusion false (1 : F) one_ne_zero)
  intro i
  change ι i ≫ (reflect ≫ (E (F := F)).hom) = ι i ≫ (E (F := F)).hom
  rw [← Category.assoc, reflect_fac, Category.assoc, quarticι_fac, patch_over]

end CubicNeg

namespace CubicPoints
open CubicProper
variable {F : Type u} [Field F] [CharZero F]

abbrev W (F : Type u) [Field F] : WeierstrassCurve.Affine F := ⟨0,0,0,-1,0⟩

lemma singular_absurd {x y : F} (h : y^2 = x^3-x) (hy : y = 0)
    (hx : 3*x^2 - 1 = 0) : False := by
  have hp : x^3-x=0 := by simpa [hy] using h.symm
  have hh : (2 : F) = 0 := by
    linear_combination -9*x*hp+(3*x^2-2)*hx
  norm_num at hh

lemma nonsingular (x y : F) (h : y^2=x^3-x) : (W F).Nonsingular x y := by
  rw [nonsingular_iff']
  constructor
  · simpa [equation_iff, sub_eq_add_neg] using h
  · by_contra! hn
    obtain ⟨hx,hy⟩ := hn
    simp only [W, zero_mul, mul_zero, add_zero, zero_sub, neg_eq_zero, ← sub_eq_add_neg] at hx hy
    exact singular_absurd h ((mul_eq_zero.mp hy).resolve_left (by norm_num)) hx

lemma equation_of {x y : F} (h : (W F).Nonsingular x y) : y^2=x^3-x := by
  simpa [equation_iff, sub_eq_add_neg] using h.1

def affineCoord (s a b : F) (h : b^2=s*(a^3-a)) : CubicProper.B s →ₐ[F] F :=
  quarticHom false (1 : F) s a b (by simpa [curveScale,curveRhs] using h)

lemma affineCoord_x (s a b : F) (h : b^2=s*(a^3-a)) :
    affineCoord s a b h (CubicProper.x s) = a :=
  quarticHom_var_zero _ _ _ _ _ _

lemma affineCoord_y (s a b : F) (h : b^2=s*(a^3-a)) :
    affineCoord s a b h (CubicProper.y s) = b :=
  quarticHom_var_one _ _ _ _ _ _

lemma affineCoord_eq {s : F} (g : CubicProper.B s →ₐ[F] F) :
    affineCoord s (g (CubicProper.x s)) (g (CubicProper.y s)) (by simpa using CubicProper.equation s g) = g := by
  apply quarticHom_ext false (1 : F)
  · exact affineCoord_x _ _ _ _
  · exact affineCoord_y _ _ _ _

abbrev infinity : CubicProper.B (-1 : F) →ₐ[F] F := affineCoord (-1) 0 0 (by ring)

def toScheme : (W F).Point → (Spec (CommRingCat.of F) ⟶ (E (F := F)).left)
  | .zero => fromChart rightChart infinity
  | .some a b h => fromChart leftChart (affineCoord 1 a b (by simpa using equation_of h))

lemma toScheme_over (p : (W F).Point) : toScheme p ≫ (E (F := F)).hom = 𝟙 _ := by
  have hh (i : ChartIndex.{u}) (g : chart (F := F) i →ₐ[F] F) :
      fromChart i g ≫ (E (F := F)).hom = 𝟙 _ := by
    rw [fromChart_over]
    exact Spec.map_id _
  cases p with
  | zero => exact hh rightChart infinity
  | some a b h => exact hh leftChart _

lemma leftChart_eq (g : chart (F := F) leftChart →ₐ[F] F) :
    fromChart leftChart g =
      toScheme (.some _ _ (nonsingular _ _ (by simpa using CubicProper.equation 1 g))) := by
  change fromChart leftChart g = fromChart leftChart (affineCoord 1 _ _ _)
  rw [affineCoord_eq]

lemma rightChart_eq_zero (g : chart (F := F) rightChart →ₐ[F] F)
    (hx : g (CubicProper.x (-1)) = 0) :
    fromChart rightChart g = toScheme (0 : (W F).Point) := by
  have hy := CubicProper.equation (-1) g
  rw [hx, zero_pow (by decide : 3 ≠ 0), sub_self, mul_zero] at hy
  have hy' : g (CubicProper.y (-1)) = 0 := by
    by_contra hc
    exact pow_ne_zero 2 hc hy
  change fromChart rightChart g = fromChart rightChart infinity
  congr 1
  apply quarticHom_ext false (1 : F)
  · change g (CubicProper.x (-1)) = infinity (CubicProper.x (-1))
    exact hx.trans (affineCoord_x _ _ _ _).symm
  · change g (CubicProper.y (-1)) = infinity (CubicProper.y (-1))
    exact hy'.trans (affineCoord_y _ _ _ _).symm

lemma toScheme_surj (p : Spec (CommRingCat.of F) ⟶ (E (F := F)).left)
    (hp : p ≫ (E (F := F)).hom = 𝟙 _) : ∃ q : (W F).Point, toScheme q = p := by
  obtain ⟨i,g,rfl⟩ := fromChart_exists p (hp.trans (Spec.map_id _).symm)
  obtain ⟨_ | _⟩ := i
  · exact ⟨_, (leftChart_eq g).symm⟩
  · by_cases hx : g (CubicProper.x (-1)) = 0
    · exact ⟨_, (rightChart_eq_zero g hx).symm⟩
    · let hu := isUnit_iff_ne_zero.mpr hx
      have hg := invertChart_same (F := F) rightChart g hu
      exact ⟨_, (leftChart_eq _).symm.trans hg⟩

lemma infinity_distinct (a b : F) (h : (W F).Nonsingular a b) :
    toScheme (0 : (W F).Point) ≠ toScheme (.some a b h) := by
  intro he
  change fromChart rightChart infinity =
    fromChart leftChart (affineCoord 1 a b (by simpa using equation_of h)) at he
  have hu := otherChart_x_unit (by decide : rightChart ≠ leftChart) _ _ he
  exact (isUnit_iff_ne_zero.mp hu) (affineCoord_x _ _ _ _)

lemma toScheme_inj : Function.Injective (toScheme (F := F)) := by
  intro p q h
  cases p with
  | zero =>
    cases q with
    | zero => rfl
    | some x y hn => exact (infinity_distinct x y hn h).elim
  | some x y hn =>
    cases q with
    | zero => exact (infinity_distinct x y hn h.symm).elim
    | some a b hm =>
      change fromChart leftChart (affineCoord 1 x y (by simpa using equation_of hn)) =
        fromChart leftChart (affineCoord 1 a b (by simpa using equation_of hm)) at h
      have h' := fromChart_injective leftChart h
      have hx := DFunLike.congr_fun h' (CubicProper.x (1 : F))
      have hy := DFunLike.congr_fun h' (CubicProper.y (1 : F))
      simp only [affineCoord_x] at hx
      simp only [affineCoord_y] at hy
      subst a b
      rfl

def pointEquiv [IsAlgClosed F] : (W F).Point ≃ PointGroup.P (E (F := F)) :=
  Equiv.ofBijective (fun p => Over.homMk (toScheme p) (toScheme_over p)) ⟨
    fun _ _ h => toScheme_inj (congrArg (fun p : PointGroup.P (E (F := F)) => p.left) h),
    fun p => by
      obtain ⟨q,hq⟩ := toScheme_surj p.left p.w
      refine ⟨q,?_⟩
      apply Over.OverMorphism.ext
      exact hq⟩

lemma invertChart_y {L : Type u} [Field L] [Algebra F L]
    (s s' : F) (h : s' = -s) (g : CubicProper.B s →ₐ[F] L) (hg : IsUnit (g (CubicProper.x s))) :
    invertChart s s' h g hg (CubicProper.y s') = g (CubicProper.y s) * (g (CubicProper.x s))⁻¹ ^ 2 := by
  let l := IsLocalization.Away.liftAlgHom (S := D s) (CubicProper.x s) hg
  change l (quarticBack false (1 : F) one_ne_zero s s' h (awayVar false (1 : F) s' 1)) = _
  rw [quarticBack_one, map_one, one_mul, map_mul, map_pow]
  have hl : ∀ a, l (awayMap false (1 : F) s a) = g a :=
    IsLocalization.Away.lift_eq (S := D s) _ hg
  rw [hl]
  have hj : l (awayInv false (1 : F) s) = (g (CubicProper.x s))⁻¹ := by
    have hi := invertChart_x s s' h g hg
    change l (quarticBack false (1 : F) one_ne_zero s s' h (awayVar false (1 : F) s' 0)) = _ at hi
    rwa [quarticBack_zero, map_one, one_mul] at hi
  rw [hj]

lemma negY (x y : F) : (W F).negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, W]

lemma addXY (x w y a : F) :
    (W F).addX x w a = a^2 - (x+w) ∧
    (W F).addY x w y a = a*(x-(a^2-(x+w)))-y := by
  constructor <;> simp [WeierstrassCurve.Affine.addY, negY, W] <;> ring

lemma chord_affine_add {x w y z u v : F}
    (hy : (W F).Nonsingular x y) (hz : (W F).Nonsingular w z)
    (h₁ : u*(w-x)=v*(z-y)) (h₂ : u*(z+y)=v*(w^2+x*w+x^2-1))
    (hv : v ≠ 0) :
    ∃ h : (W F).Nonsingular (chordDenom x w u v * v⁻¹^2) (chordNumer x w y u v * v⁻¹^3),
      Point.some x y hy + Point.some w z hz = Point.some _ _ h := by
  have hne : ¬(x = w ∧ y = (W F).negY w z) := by
    rintro ⟨rfl,hneg⟩
    rw [negY] at hneg
    have hnon : z-y = 0 := by
      rw [sub_self,mul_zero,eq_comm] at h₁
      exact (mul_eq_zero.mp h₁).resolve_left hv
    have he : z = y := sub_eq_zero.mp hnon
    subst z
    have hzero : (2 : F)*y = 0 := by linear_combination hneg
    have hd : y = 0 := (mul_eq_zero.mp hzero).resolve_left (by norm_num)
    rw [hd, add_zero, mul_zero, eq_comm] at h₂
    exact singular_absurd (equation_of hy) hd (by
      have h := (mul_eq_zero.mp h₂).resolve_left hv
      linear_combination h)
  have hs : (W F).slope x w y z = u/v := by
    by_cases hx : x = w
    · have hz' : z = y := by
        rw [← hx, sub_self,mul_zero,eq_comm] at h₁
        exact sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hv)
      subst w z
      have hneg : y ≠ (W F).negY x y := fun h => hne ⟨rfl,h⟩
      have hsum : y+y ≠ 0 := by
        rw [negY] at hneg
        exact fun h => hneg (eq_neg_of_add_eq_zero_left h)
      rw [slope_of_Y_ne rfl hneg, negY]
      simp only [W, mul_zero, zero_mul, zero_add, add_zero, sub_zero, sub_neg_eq_add]
      apply (div_eq_div_iff hsum hv).mpr
      linear_combination -h₂
    · have hx' : x-w ≠ 0 := sub_ne_zero.mpr hx
      rw [slope_of_X_ne hx]
      field_simp
      linear_combination h₁
  have hD : (W F).addX x w ((W F).slope x w y z) = chordDenom x w u v * v⁻¹^2 := by
    rw [(addXY x w y _).1, hs]
    unfold chordDenom
    field_simp
  have hN : (W F).addY x w y ((W F).slope x w y z) = chordNumer x w y u v * v⁻¹^3 := by
    rw [(addXY x w y _).2, hs]
    unfold chordNumer chordDenom
    field_simp
    <;> ring
  have he := Point.add_some (h₁ := hy) (h₂ := hz) hne
  have same {a b c d : F} (h : (W F).Nonsingular a b) (ha : a = c) (hb : b = d) :
      ∃ h' : (W F).Nonsingular c d, Point.some a b h = Point.some c d h' := by
    subst c d
    exact ⟨h,rfl⟩
  obtain ⟨h,hh⟩ := same _ hD hN
  exact ⟨h,he.trans hh⟩

lemma chord_zero_add {x w y z u v : F}
    (hy : (W F).Nonsingular x y) (hz : (W F).Nonsingular w z)
    (h₁ : u*(w-x)=v*(z-y)) (h₂ : u*(z+y)=v*(w^2+x*w+x^2-1))
    (hv : v = 0) (hD : chordDenom x w u v ≠ 0) :
    Point.some x y hy + Point.some w z hz = 0 := by
  subst v
  have hu : u ≠ 0 := by
    intro h; subst u; simp [chordDenom] at hD
  simp only [zero_mul] at h₁ h₂
  exact Point.add_of_Y_eq (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hu)).symm
    (by rw [negY]; exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact (mul_eq_zero.mp h₂).resolve_left hu))

end CubicPoints

namespace CubicPointMaps
open CubicProper CubicPoints
variable {F : Type u} [Field F] [CharZero F]

lemma chart_coords {i : ChartIndex.{u}} {g h : chart (F := F) i →ₐ[F] F}
    (hx : g (x (quarticSign i)) = h (x (quarticSign i)))
    (hy : g (y (quarticSign i)) = h (y (quarticSign i))) :
    fromChart i g = fromChart i h := by
  congr 1
  exact quarticHom_ext false (1 : F) (quarticSign i) g h hx hy

lemma leftChart_coords (g : chart (F := F) leftChart →ₐ[F] F) {a b : F}
    (h : (W F).Nonsingular a b) (hx : g (x 1) = a) (hy : g (y 1) = b) :
    fromChart leftChart g = toScheme (.some a b h) := by
  change fromChart leftChart g = fromChart leftChart (affineCoord 1 a b _)
  exact chart_coords (hx.trans (affineCoord_x _ _ _ _).symm)
    (hy.trans (affineCoord_y _ _ _ _).symm)

lemma rightChart_coords (g : chart (F := F) rightChart →ₐ[F] F) {a b : F}
    (h : (W F).Nonsingular a b) (hx : g (x (-1)) = a⁻¹)
    (hy : g (y (-1)) = b * a⁻¹^2) (ha : a ≠ 0) :
    fromChart rightChart g = toScheme (.some a b h) := by
  let hu : IsUnit (g (x (-1))) := isUnit_iff_ne_zero.mpr (fun e => inv_ne_zero ha (hx.symm.trans e))
  rw [← invertChart_right g hu]
  apply leftChart_coords _ h
  · rw [invertChart_x, hx, inv_inv]
  · rw [invertChart_y, hx, hy, inv_inv]
    field_simp

abbrev torsion : (W F).Point := .some 0 0 (nonsingular 0 0 (by ring))

lemma torsion_add_self : (torsion : (W F).Point) + torsion = 0 :=
  Point.add_of_Y_eq rfl (by rw [CubicPoints.negY, neg_zero])

lemma affine_add_torsion {a b : F} (h : (W F).Nonsingular a b) (ha : a ≠ 0) :
    ∃ h' : (W F).Nonsingular (-a⁻¹) (b*a⁻¹^2),
      Point.some a b h + torsion = Point.some _ _ h' := by
  have he := Point.add_some (W := W F) (h₁ := h)
    (h₂ := nonsingular 0 0 (by ring)) (fun hc => ha hc.1)
  have hs : (W F).slope a 0 b 0 = b/a := by
    rw [slope_of_X_ne ha]
    simp
  have hx : (W F).addX a 0 ((W F).slope a 0 b 0) = -a⁻¹ := by
    rw [(addXY a 0 b _).1, hs]
    field_simp
    linear_combination equation_of h
  have hy : (W F).addY a 0 b ((W F).slope a 0 b 0) = b*a⁻¹^2 := by
    rw [(addXY a 0 b _).2, hs]
    have hc : (b/a)^2-(a+0) = -a⁻¹ := by
      rw [← hs, ← (addXY a 0 b _).1, hx]
    rw [hc]
    field_simp
    <;> ring
  have same {x y z w : F} (h : (W F).Nonsingular x y) (hx : x = z) (hy : y = w) :
      ∃ h' : (W F).Nonsingular z w, Point.some x y h = Point.some z w h' := by
    subst z w
    exact ⟨h,rfl⟩
  obtain ⟨h',hh⟩ := same _ hx hy
  exact ⟨h',he.trans hh⟩

lemma flip_from_left (g : chart (F := F) leftChart →ₐ[F] F) :
    fromChart leftChart g ≫ CubicSwap.flip =
      fromChart rightChart (g.comp (CubicSwap.swapRing 1 (-1) rfl)) := by
  unfold fromChart
  rw [Category.assoc, CubicSwap.flip_fac]
  change _ ≫ (_ ≫ _) = _
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

lemma flip_from_right (g : chart (F := F) rightChart →ₐ[F] F) :
    fromChart rightChart g ≫ CubicSwap.flip =
      fromChart leftChart (g.comp (CubicSwap.swapRing (-1) 1 (neg_neg _).symm)) := by
  unfold fromChart
  rw [Category.assoc, CubicSwap.flip_fac]
  change _ ≫ (_ ≫ _) = _
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

lemma flip_point (p : (W F).Point) :
    toScheme p ≫ CubicSwap.flip = toScheme (p + torsion) := by
  cases p with
  | zero =>
    rw [show (Point.zero : (W F).Point) = 0 from rfl, zero_add]
    change fromChart rightChart infinity ≫ CubicSwap.flip = toScheme torsion
    rw [flip_from_right]
    apply leftChart_coords _ (nonsingular 0 0 (by ring))
    · simp only [AlgHom.comp_apply, CubicSwap.swapRing_x, map_neg]
      change -infinity (x (-1)) = 0
      rw [affineCoord_x, neg_zero]
    · simp only [AlgHom.comp_apply, CubicSwap.swapRing_y]
      exact affineCoord_y _ _ _ _
  | some a b h =>
    let g := affineCoord 1 a b (by simpa using equation_of h)
    change fromChart leftChart g ≫ CubicSwap.flip = _
    rw [flip_from_left]
    let g' := g.comp (CubicSwap.swapRing 1 (-1) rfl)
    change fromChart rightChart g' = _
    have hx : g' (x (-1)) = -a := by
      change g (CubicSwap.swapRing 1 (-1) rfl (x (-1))) = _
      rw [CubicSwap.swapRing_x, map_neg]
      exact congrArg Neg.neg (affineCoord_x _ _ _ _)
    have hy : g' (y (-1)) = b := by
      change g (CubicSwap.swapRing 1 (-1) rfl (y (-1))) = _
      rw [CubicSwap.swapRing_y]
      exact affineCoord_y _ _ _ _
    by_cases ha : a = 0
    · have hb : b = 0 := by
        have hh := equation_of h
        simpa [ha] using hh
      have he : Point.some a b h = (torsion : (W F).Point) := by
        change Point.some a b h = Point.some 0 0 _
        simp only [Point.some.injEq, ha, hb, and_self]
      rw [he, torsion_add_self]
      exact rightChart_eq_zero _ (by rw [hx,ha,neg_zero])
    · obtain ⟨h',hh⟩ := affine_add_torsion h ha
      rw [hh]
      apply rightChart_coords g' h'
      · rw [hx, inv_neg, inv_inv]
      · rw [hy, inv_neg, inv_inv]
        field_simp
        <;> ring
      · exact neg_ne_zero.mpr (inv_ne_zero ha)

lemma reflect_point (p : (W F).Point) :
    toScheme p ≫ CubicNeg.reflect = toScheme (-p) := by
  cases p with
  | zero =>
    change fromChart rightChart infinity ≫ CubicNeg.reflect = toScheme 0
    rw [CubicNeg.reflect_on_chart]
    apply rightChart_eq_zero
    change infinity (CubicNeg.reflectRing (-1) (x (-1))) = 0
    rw [CubicNeg.reflectRing_x]
    exact affineCoord_x _ _ _ _
  | some a b h =>
    rw [Point.neg_some]
    let g := affineCoord 1 a b (by simpa using equation_of h)
    change fromChart leftChart g ≫ CubicNeg.reflect = _
    rw [CubicNeg.reflect_on_chart]
    apply leftChart_coords
    · change g (CubicNeg.reflectRing 1 (x 1)) = a
      rw [CubicNeg.reflectRing_x]
      exact affineCoord_x _ _ _ _
    · change g (CubicNeg.reflectRing 1 (y 1)) = (W F).negY a b
      rw [CubicNeg.reflectRing_y, map_neg, CubicPoints.negY]
      exact congrArg Neg.neg (affineCoord_y _ _ _ _)

end CubicPointMaps

namespace ChordCover

variable {F B : Type u} [Field F] [CommRing B] [Algebra F B]

def rise (x w y z : B) : Bool → B
  | false => z-y
  | true => w^2+x*w+x^2-1

def run (x w y z : B) : Bool → B
  | false => w-x
  | true => z+y

def D (x w y z : B) (i : Bool) := chordDenom x w (rise x w y z i) (run x w y z i)
def N (x w y z : B) (i : Bool) := chordNumer x w y (rise x w y z i) (run x w y z i)

def away (x w y z : B) (i : Bool × Bool) : B :=
  if i.2 then D x w y z i.1 else run x w y z i.1

lemma identities (x w y z : B) (hy : y^2=x^3-x) (hz : z^2=w^3-w) (i : Bool) :
    rise x w y z i * (w-x) = run x w y z i * (z-y) ∧
    rise x w y z i * (z+y) = run x w y z i * (w^2+x*w+x^2-1) := by
  cases i
  · exact ⟨mul_comm _ _, chordRelations x w y z hy hz⟩
  · exact ⟨by simpa [rise,run,mul_comm] using (chordRelations x w y z hy hz).symm, mul_comm _ _⟩

abbrev localRing (x w y z : B) (i : Bool × Bool) := Localization.Away (away x w y z i)

abbrev localMap (x w y z : B) (i : Bool × Bool) :=
  algebraMap B (localRing x w y z i)

def outputX (x w y z : B) (i : Bool × Bool) : localRing x w y z i :=
  let a := localMap x w y z i
  let q := IsLocalization.Away.invSelf (S := localRing x w y z i) (away x w y z i)
  if i.2 then a (run x w y z i.1)^2*q else a (D x w y z i.1)*q^2

def outputY (x w y z : B) (i : Bool × Bool) : localRing x w y z i :=
  let a := localMap x w y z i
  let q := IsLocalization.Away.invSelf (S := localRing x w y z i) (away x w y z i)
  if i.2 then a (N x w y z i.1)*a (run x w y z i.1)*q^2 else a (N x w y z i.1)*q^3

lemma output_eq (x w y z : B) (hy : y^2=x^3-x) (hz : z^2=w^3-w) (i : Bool × Bool) :
    outputY x w y z i ^ 2 =
      (if i.2 then -1 else 1)*(outputX x w y z i ^ 3 - outputX x w y z i) := by
  let a := localMap x w y z i
  let q := IsLocalization.Away.invSelf (S := localRing x w y z i) (away x w y z i)
  let v := run x w y z i.1
  let d := D x w y z i.1
  let n := N x w y z i.1
  have h : n^2 = d^3 - d*v^4 :=
    chordEquation x w y z _ _ hy (identities x w y z hy hz i.1).1
      (identities x w y z hy hz i.1).2
  have ha : a n ^ 2 = a d ^ 3 - a d * a v ^ 4 := by
    simpa only [map_sub, map_mul, map_pow] using congrArg a h
  have hi : a (away x w y z i)*q = 1 := IsLocalization.Away.mul_invSelf (away x w y z i)
  obtain ⟨i,j⟩ := i
  cases j
  · change (a n*q^3)^2 = 1*((a d*q^2)^3-a d*q^2)
    rw [one_mul]
    exact chordAffineEquation (a d) (a n) (a v) q ha hi
  · change (a n*a v*q^2)^2 = (-1)*((a v^2*q)^3-a v^2*q)
    rw [neg_one_mul]
    exact chordReciprocalEquation (a d) (a n) (a v) q ha hi

lemma cover_prime [CharZero F] (x w y z : B) (hy : y^2=x^3-x)
    (p : PrimeSpectrum B) : ∃ i : Bool × Bool, away x w y z i ∉ p.asIdeal := by
  let L := p.asIdeal.ResidueField
  let a := algebraMap B L
  let b := a.comp (algebraMap F B)
  letI : CharZero L := CharZero.of_addMonoidHom b.toAddMonoidHom b.map_one b.injective
  have ha : a y ^ 2 = a x ^ 3 - a x := by
    simpa only [map_pow,map_sub] using congrArg a hy
  have h (i : Bool × Bool) (hi : away (a x) (a w) (a y) (a z) i ≠ 0) :
      away x w y z i ∉ p.asIdeal := by
    rw [← Ideal.ker_algebraMap_residueField p.asIdeal, RingHom.mem_ker]
    obtain ⟨i,j⟩ := i
    cases i <;> cases j <;>
      simpa [a, away, D, chordDenom, rise, run, map_sub, map_pow, map_add, map_mul, map_one] using hi
  rcases chordDomains_cover (a x) (a w) (a y) (a z) ha with h₀ | h₁ | h₂ | h₃
  · exact ⟨(false,false),h _ h₀⟩
  · exact ⟨(false,true),h _ h₁⟩
  · exact ⟨(true,false),h _ h₂⟩
  · exact ⟨(true,true),h _ h₃⟩

def map (x w y z : B) (i : Bool × Bool) : Spec (CommRingCat.of (localRing x w y z i)) ⟶
    Spec (CommRingCat.of B) := Spec.map (CommRingCat.ofHom (localMap x w y z i))

instance (x w y z : B) (i : Bool × Bool) : IsOpenImmersion (map x w y z i) :=
  Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of B) (away x w y z i)

def cover [CharZero F] (x w y z : B) (hy : y^2=x^3-x) :
    (Spec (CommRingCat.of B)).OpenCover :=
  Scheme.Cover.mkOfCovers (Bool × Bool) (fun i => Spec (CommRingCat.of (localRing x w y z i))) (map x w y z)
    (fun p => by
      obtain ⟨i,hi⟩ := cover_prime (F := F) x w y z hy p
      have e : Set.range (map x w y z i) = (PrimeSpectrum.basicOpen (away x w y z i)).1 :=
        congrArg (fun U : (Spec (CommRingCat.of B)).Opens => U.carrier)
          (Scheme.Hom.opensRange_localizationAway (R := .of B) (away x w y z i))
      have hr : p ∈ Set.range (map x w y z i) := e.symm ▸ hi
      obtain ⟨q,hq⟩ := hr
      exact ⟨i,q,hq⟩) (fun i => inferInstanceAs (IsOpenImmersion (map x w y z i)))

end ChordCover

namespace CubicLocal

variable {F B : Type u} [Field F] [CommRing B] [Algebra F B]
variable (x w y z : B) (hy : y^2=x^3-x) (hz : z^2=w^3-w)
variable (i : Bool × Bool)

abbrev E := quarticCurve false (1 : F) one_ne_zero
abbrev s (i : Bool × Bool) : F := quarticSign (⟨i.2⟩ : ChartIndex.{u})
abbrev L := ChordCover.localRing x w y z i

instance : Algebra F (L x w y z i) := Algebra.compHom _ (algebraMap F B)

def localAlg : B →ₐ[F] L x w y z i :=
  { (ChordCover.localMap x w y z i) with commutes' := fun _ => rfl }

def chordRing :
    quarticChart false (1 : F) (s i) →ₐ[F] L x w y z i :=
  quarticHom false (1 : F) (s i) (ChordCover.outputX x w y z i) (ChordCover.outputY x w y z i) (by
    obtain ⟨a,b⟩ := i
    cases b
    · simpa [curveScale,curveRhs,s,quarticSign] using
        ChordCover.output_eq x w y z hy hz (a,false)
    · simpa [curveScale,curveRhs,s,quarticSign] using
        ChordCover.output_eq x w y z hy hz (a,true))

lemma chordRing_x :
    chordRing (F := F) x w y z hy hz i (CubicProper.x (s i)) = ChordCover.outputX x w y z i :=
  quarticHom_var_zero _ _ _ _ _ _

lemma chordRing_y :
    chordRing (F := F) x w y z hy hz i (CubicProper.y (s i)) = ChordCover.outputY x w y z i :=
  quarticHom_var_one _ _ _ _ _ _

lemma flipPatch_over (j : ChartIndex.{u}) :
    CubicSwap.flipPatch (F := F) j ≫ (E (F := F)).hom = quarticStruct false (1 : F) j := by
  obtain ⟨_ | _⟩ := j
  · rw [CubicSwap.flipPatch, Category.assoc, quarticι_fac, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext
      (CubicSwap.swapRing (1 : F) (-1) rfl).comp_algebraMap)
  · rw [CubicSwap.flipPatch, Category.assoc, quarticι_fac, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext
      (CubicSwap.swapRing (-1 : F) 1 (neg_neg _).symm).comp_algebraMap)

lemma flip_over : CubicSwap.flip ≫ (E (F := F)).hom = (E (F := F)).hom := by
  apply two_hom_ext (quarticInclusion false (1 : F) one_ne_zero)
  intro j
  change quarticι false (1 : F) one_ne_zero j ≫ (CubicSwap.flip ≫ (E (F := F)).hom) =
    quarticι false (1 : F) one_ne_zero j ≫ (E (F := F)).hom
  rw [← Category.assoc, CubicSwap.flip_fac, flipPatch_over, quarticι_fac]

end CubicLocal

namespace ChordEval
open CubicLocal CubicPointMaps CubicPoints
variable {F B : Type u} [Field F] [CharZero F] [CommRing B] [Algebra F B]

lemma chord_point_aux {x w y z u v : F}
    (hy : (W F).Nonsingular x y) (hz : (W F).Nonsingular w z)
    (h₁ : u*(w-x)=v*(z-y)) (h₂ : u*(z+y)=v*(w^2+x*w+x^2-1))
    (j : ChartIndex.{u}) (g : CubicProper.chart (F := F) j →ₐ[F] F)
    (hx : g (CubicProper.x (quarticSign j)) =
      if j.down then v^2*(chordDenom x w u v)⁻¹ else chordDenom x w u v*v⁻¹^2)
    (hy' : g (CubicProper.y (quarticSign j)) =
      if j.down then chordNumer x w y u v*v*(chordDenom x w u v)⁻¹^2
      else chordNumer x w y u v*v⁻¹^3)
    (hn : (if j.down then chordDenom x w u v else v) ≠ 0) :
    CubicProper.fromChart j g = toScheme (Point.some x y hy + Point.some w z hz) := by
  obtain ⟨_ | _⟩ := j
  · change v ≠ 0 at hn
    obtain ⟨h,hh⟩ := chord_affine_add hy hz h₁ h₂ hn
    rw [hh]
    exact leftChart_coords g h hx hy'
  · change chordDenom x w u v ≠ 0 at hn
    by_cases hv : v = 0
    · rw [chord_zero_add hy hz h₁ h₂ hv hn]
      apply rightChart_eq_zero
      change g (CubicProper.x (-1)) = _ at hx
      simpa [hv] using hx
    · obtain ⟨h,hh⟩ := chord_affine_add hy hz h₁ h₂ hv
      rw [hh]
      apply rightChart_coords g h
      · change g (CubicProper.x (-1)) = v^2*(chordDenom x w u v)⁻¹ at hx
        rw [hx]
        field_simp
      · change g (CubicProper.y (-1)) =
          chordNumer x w y u v*v*(chordDenom x w u v)⁻¹^2 at hy'
        rw [hy']
        field_simp
        <;> ring
      · exact mul_ne_zero hn (pow_ne_zero _ (inv_ne_zero hv))

lemma chord_point (x w y z : B) (hy : y^2=x^3-x) (hz : z^2=w^3-w) (i : Bool × Bool)
    (r : L x w y z i →ₐ[F] F)
    (p q : (W F).Point)
    (hp : ∃ h, p = Point.some ((r.comp (localAlg x w y z i)) x) ((r.comp (localAlg x w y z i)) y) h)
    (hq : ∃ h, q = Point.some ((r.comp (localAlg x w y z i)) w) ((r.comp (localAlg x w y z i)) z) h) :
    CubicProper.fromChart ⟨i.2⟩ (r.comp (chordRing x w y z hy hz i)) = toScheme (p+q) := by
  obtain ⟨hp,rfl⟩ := hp
  obtain ⟨hq,rfl⟩ := hq
  let f := r.comp (localAlg x w y z i)
  let u := ChordCover.rise x w y z i.1
  let v := ChordCover.run x w y z i.1
  let d := chordDenom (f x) (f w) (f u) (f v)
  let n := chordNumer (f x) (f w) (f y) (f u) (f v)
  have hd : f (ChordCover.D x w y z i.1) = d := by
    simp only [ChordCover.D, chordDenom, d, u, v, map_sub, map_add, map_pow, map_mul]
  have hn : f (ChordCover.N x w y z i.1) = n := by
    change f (chordNumer x w y u v) = n
    unfold n chordNumer chordDenom
    simp only [map_sub, map_add, map_mul, map_pow]
  have h₁ : f u*(f w-f x)=f v*(f z-f y) := by
    simpa only [map_mul,map_sub,u,v] using congrArg f (ChordCover.identities x w y z hy hz i.1).1
  have h₂ : f u*(f z+f y)=f v*(f w^2+f x*f w+f x^2-1) := by
    simpa only [map_mul,map_sub,map_add,map_pow,map_one,u,v] using
      congrArg f (ChordCover.identities x w y z hy hz i.1).2
  let q := IsLocalization.Away.invSelf (S := L x w y z i) (ChordCover.away x w y z i)
  have hq' : f (ChordCover.away x w y z i) * r q = 1 := by
    change r (ChordCover.localMap x w y z i (ChordCover.away x w y z i)) * r q = 1
    rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have hq_inv : r q = (f (ChordCover.away x w y z i))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rwa [mul_comm])
  have haway : f (ChordCover.away x w y z i) = if i.2 then d else f v := by
    unfold ChordCover.away
    split <;> first | exact hd | rfl
  have hnon : (if i.2 then d else f v) ≠ 0 := by
    intro h
    rw [haway,h,zero_mul] at hq'
    exact zero_ne_one hq'
  apply chord_point_aux hp hq h₁ h₂
  · rw [AlgHom.comp_apply, chordRing_x]
    unfold ChordCover.outputX
    split <;> rename_i hi
    · rw [map_mul, map_pow]
      change f v^2*r q = _
      rw [hq_inv,haway,if_pos hi]
    · rw [map_mul, map_pow]
      change f (ChordCover.D x w y z i.1)*(r q)^2 = _
      rw [hd,hq_inv,haway,if_neg hi]
  · rw [AlgHom.comp_apply, chordRing_y]
    unfold ChordCover.outputY
    split <;> rename_i hi
    · rw [map_mul, map_mul, map_pow]
      change f (ChordCover.N x w y z i.1)*f v*(r q)^2 = _
      rw [hn,hq_inv,haway,if_pos hi]
    · rw [map_mul, map_pow]
      change f (ChordCover.N x w y z i.1)*(r q)^3 = _
      rw [hn,hq_inv,haway,if_neg hi]
  · exact hnon

end ChordEval

namespace AffinePoints
open PointGroup
variable {F A B : Type u} [Field F] [CommRing A] [CommRing B] [Algebra F A] [Algebra F B]

abbrev spec (F A : Type u) [Field F] [CommRing A] [Algebra F A] : Over (S F) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F A)))

lemma spec_over (g : A →ₐ[F] B) :
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫ (spec F A).hom = (spec F B).hom := by
  change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap F A)) = _
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext g.comp_algebraMap)

def point (g : A →ₐ[F] F) : P (spec F A) :=
  Over.homMk (Spec.map (CommRingCat.ofHom g.toRingHom)) ((spec_over g).trans (Spec.map_id _))

def alg (p : P (spec F A)) : A →ₐ[F] F := by
  let e := Spec.preimage p.left
  have he : Spec.map e = p.left := Spec.map_preimage _
  have h : CommRingCat.ofHom (algebraMap F A) ≫ e = 𝟙 (CommRingCat.of F) := by
    apply Spec.map_injective
    rw [Spec.map_comp, he, Spec.map_id]
    exact p.w
  exact { e.hom with commutes' := fun a => congr(($h).hom a) }

lemma point_alg (p : P (spec F A)) : point (alg p) = p := by
  apply Over.OverMorphism.ext
  exact Spec.map_preimage p.left

end AffinePoints

namespace PointGroup
variable {F : Type u} [Field F] [IsAlgClosed F]
variable {T X : Over (S F)} [IsReduced T.left] [LocallyOfFiniteType T.hom]
    [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
variable (U : T.left.OpenCover.{v})

abbrev patch (i : U.I₀) : Over (S F) := Over.mk (U.f i ≫ T.hom)
abbrev incl (i : U.I₀) : patch U i ⟶ T := Over.homMk (U.f i) rfl

lemma factor (p : P T) : ∃ (i : U.I₀) (q : P (patch U i)), q ≫ incl U i = p := by
  obtain ⟨i,t,ht⟩ := U.exists_eq (p.left (⊥ : PrimeSpectrum F))
  have hr : Set.range p.left ⊆ Set.range (U.f i) := by
    rintro _ ⟨s,rfl⟩
    have he : s = (⊥ : PrimeSpectrum F) := Subsingleton.elim (α := PrimeSpectrum F) _ _
    exact ⟨t,by simpa only [he] using ht⟩
  let q := IsOpenImmersion.lift (U.f i) p.left hr
  have hq : q ≫ U.f i = p.left := IsOpenImmersion.lift_fac _ _ _
  have hw : q ≫ (patch U i).hom = 𝟙 _ := by
    change q ≫ U.f i ≫ T.hom = _
    rw [← Category.assoc, hq]
    exact p.w
  exact ⟨i, Over.homMk q hw, Over.OverMorphism.ext hq⟩

set_option maxHeartbeats 3000000 in
lemma agree_on_overlap (eval : P T → P X)
    (f : ∀ i : U.I₀, patch U i ⟶ X)
    (hf : ∀ i (q : P (patch U i)), q ≫ f i = eval (q ≫ incl U i))
    (i j : U.I₀) : pullback.fst (U.f i) (U.f j) ≫ (f i).left =
      pullback.snd (U.f i) (U.f j) ≫ (f j).left := by
  let fi := pullback.fst (U.f i) (U.f j)
  let fj := pullback.snd (U.f i) (U.f j)
  let Z : Over (S F) := Over.mk (fi ≫ (patch U i).hom)
  let a : Z ⟶ patch U i := Over.homMk fi rfl
  let b : Z ⟶ patch U j := Over.homMk fj (by
    change fj ≫ U.f j ≫ T.hom = fi ≫ U.f i ≫ T.hom
    rw [← Category.assoc, ← Category.assoc, show fi ≫ U.f i = fj ≫ U.f j from pullback.condition])
  have hab : a ≫ incl U i = b ≫ incl U j := Over.OverMorphism.ext pullback.condition
  haveI : IsReduced Z.left := isReduced_of_isOpenImmersion (fi ≫ U.f i)
  haveI : LocallyOfFiniteType Z.hom := inferInstanceAs
    (LocallyOfFiniteType (fi ≫ U.f i ≫ T.hom))
  have hh : a ≫ f i = b ≫ f j := by
    apply checked_on_points
    intro p
    calc
      p ≫ a ≫ f i = eval ((p ≫ a) ≫ incl U i) := (Category.assoc _ _ _).symm.trans (hf i (p ≫ a))
      _ = eval ((p ≫ b) ≫ incl U j) :=
        congrArg eval ((Category.assoc _ _ _).trans ((congrArg (p ≫ ·) hab).trans (Category.assoc _ _ _).symm))
      _ = p ≫ b ≫ f j := (hf j (p ≫ b)).symm.trans (Category.assoc _ _ _)
  exact congrArg (fun k : Z ⟶ X => k.left) hh

set_option maxHeartbeats 3000000 in
lemma glue_on_points (eval : P T → P X)
    (f : ∀ i : U.I₀, patch U i ⟶ X)
    (hf : ∀ i (q : P (patch U i)), q ≫ f i = eval (q ≫ incl U i)) :
    ∃ g : T ⟶ X, ∀ p : P T, p ≫ g = eval p := by
  let agree := agree_on_overlap U eval f hf
  let g := U.glueMorphisms (fun i => (f i).left) agree
  have hw : g ≫ X.hom = T.hom := by
    apply U.hom_ext
    intro i
    rw [← Category.assoc, U.ι_glueMorphisms]
    exact (f i).w
  let gg : T ⟶ X := Over.homMk g hw
  refine ⟨gg,?_⟩
  intro p
  obtain ⟨i,q,rfl⟩ := factor U p
  have hi : incl U i ≫ gg = f i := Over.OverMorphism.ext (U.ι_glueMorphisms _ _ _)
  exact (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) hi).trans (hf i q))

end PointGroup

namespace CubicAssembly
open CubicProper CubicPoints CubicPointMaps PointGroup
variable {F : Type u} [Field F] [CharZero F] [IsAlgClosed F]

abbrev T (F : Type u) [Field F] := (E (F := F)) ⊗ (E (F := F))

def translate (b : Bool) (p : (W F).Point) : (W F).Point :=
  if b then p+torsion else p

lemma translate_add (b c : Bool) (p q : (W F).Point) :
    translate (b != c) (translate b p + translate c q) = p+q := by
  cases b <;> cases c
  · rfl
  · change (p+(q+torsion))+torsion = _
    calc
      _ = (p+q)+(torsion+torsion) := by ac_rfl
      _ = _ := by rw [torsion_add_self,add_zero]
  · change ((p+torsion)+q)+torsion = _
    calc
      _ = (p+q)+(torsion+torsion) := by ac_rfl
      _ = _ := by rw [torsion_add_self,add_zero]
  · change (p+torsion)+(q+torsion) = _
    calc
      _ = (p+q)+(torsion+torsion) := by ac_rfl
      _ = _ := by rw [torsion_add_self,add_zero]

def shift (b : Bool) : (E (F := F)).left ⟶ (E (F := F)).left :=
  if b then CubicSwap.flip else 𝟙 _

lemma shift_over (b : Bool) : shift b ≫ (E (F := F)).hom = (E (F := F)).hom := by
  cases b
  · exact Category.id_comp _
  · exact CubicLocal.flip_over

lemma shift_point (b : Bool) (p : (W F).Point) :
    toScheme p ≫ shift b = toScheme (translate b p) := by
  cases b
  · exact Category.comp_id _
  · exact flip_point p

lemma normalized_chart (i : ChartIndex.{u}) (g : chart (F := F) i →ₐ[F] F)
    (p : (W F).Point) (hp : fromChart i g = toScheme p) :
    ∃ h, translate i.down p = Point.some (g (CubicProduct.nx i)) (g (CubicProduct.ny i)) h := by
  have hq : g (CubicProduct.ny i)^2 = g (CubicProduct.nx i)^3-g (CubicProduct.nx i) := by
    simpa only [map_pow,map_sub] using congrArg g (CubicProduct.eqn i)
  let h := nonsingular _ _ hq
  refine ⟨h,toScheme_inj ?_⟩
  rw [← shift_point, ← hp]
  obtain ⟨_ | _⟩ := i
  · change fromChart leftChart g ≫ 𝟙 _ = _
    rw [Category.comp_id]
    exact leftChart_coords g h rfl rfl
  · change fromChart rightChart g ≫ CubicSwap.flip = _
    rw [flip_from_right]
    apply leftChart_coords _ h
    · change g (CubicSwap.swapRing (-1) 1 (neg_neg _).symm (x 1)) = g (-x (-1))
      rw [CubicSwap.swapRing_x]
    · change g (CubicSwap.swapRing (-1) 1 (neg_neg _).symm (y 1)) = g (y (-1))
      rw [CubicSwap.swapRing_y]

abbrev productCover : (T F).left.OpenCover := CubicProduct.cover (F := F)

abbrev A (i j : ChartIndex.{u}) := CubicProduct.A (F := F) i j
abbrev x₁ (i j : ChartIndex.{u}) := CubicProduct.x (F := F) i j
abbrev x₂ (i j : ChartIndex.{u}) := CubicProduct.w (F := F) i j
abbrev y₁ (i j : ChartIndex.{u}) := CubicProduct.y (F := F) i j
abbrev y₂ (i j : ChartIndex.{u}) := CubicProduct.z (F := F) i j

set_option maxHeartbeats 1500000 in
def localCover (i j : ChartIndex.{u}) :
    (Spec (CommRingCat.of (A (F := F) i j))).OpenCover :=
  ChordCover.cover (F := F) (B := A (F := F) i j)
    (x₁ (F := F) i j) (x₂ (F := F) i j) (y₁ (F := F) i j) (y₂ (F := F) i j)
    (CubicProduct.eqn_left (F := F) i j)

abbrev localization (i j : ChartIndex.{u}) (t : Bool × Bool) :=
  CubicLocal.L (x₁ (F := F) i j) (x₂ (F := F) i j) (y₁ (F := F) i j) (y₂ (F := F) i j) t

abbrev loc (i j : ChartIndex.{u}) (t : Bool × Bool) :
    A (F := F) i j →ₐ[F] localization (F := F) i j t :=
  CubicLocal.localAlg (x₁ (F := F) i j) (x₂ (F := F) i j) (y₁ (F := F) i j) (y₂ (F := F) i j) t

set_option maxHeartbeats 1000000 in
def ring (i j : ChartIndex.{u}) (t : Bool × Bool) :
    chart (F := F) ⟨t.2⟩ →ₐ[F] localization (F := F) i j t :=
  CubicLocal.chordRing (x₁ (F := F) i j) (x₂ (F := F) i j) (y₁ (F := F) i j) (y₂ (F := F) i j)
    (CubicProduct.eqn_left (F := F) i j) (CubicProduct.eqn_right (F := F) i j) t

abbrev locMap (i j : ChartIndex.{u}) (t : Bool × Bool) :
    Spec (CommRingCat.of (localization (F := F) i j t)) ⟶ Spec (CommRingCat.of (A (F := F) i j)) :=
  Spec.map (CommRingCat.ofHom (loc (F := F) i j t).toRingHom)

set_option maxHeartbeats 1500000 in
def cover : (T F).left.OpenCover :=
  Scheme.Cover.mkOfCovers ((ChartIndex.{u} × ChartIndex.{u}) × (Bool × Bool))
    (fun p => Spec (CommRingCat.of (localization (F := F) p.1.1 p.1.2 p.2)))
    (fun p => locMap (F := F) p.1.1 p.1.2 p.2 ≫ CubicProduct.map (F := F) p.1.1 p.1.2)
    (fun p => by
      obtain ⟨⟨i,j⟩,q,hq⟩ := (productCover (F := F)).exists_eq p
      obtain ⟨t,r,hr⟩ := (localCover (F := F) i j).exists_eq q
      refine ⟨((i,j),t), r, ?_⟩
      change (CubicProduct.map (F := F) i j) (locMap (F := F) i j t r) = p
      change locMap (F := F) i j t r = q at hr
      exact (congrArg (CubicProduct.map (F := F) i j : _ → _) hr).trans hq)
    (fun ⟨⟨i,j⟩,t⟩ => by
      haveI : IsOpenImmersion (locMap (F := F) i j t) := (localCover (F := F) i j).map_prop t
      haveI : IsOpenImmersion (CubicProduct.map (F := F) i j) := (productCover (F := F)).map_prop (i,j)
      exact IsOpenImmersion.comp _ _)

set_option maxHeartbeats 1500000 in
lemma map_base (i j : ChartIndex.{u}) :
    CubicProduct.map (F := F) i j ≫ (T F).hom = (AffinePoints.spec F (A (F := F) i j)).hom := by
  let g := CubicProduct.leftAlg (F := F) i j
  let a : CommRingCat.of F ⟶ CommRingCat.of (chart (F := F) i) :=
    CommRingCat.ofHom (algebraMap F (chart (F := F) i))
  let b : CommRingCat.of (chart (F := F) i) ⟶ CommRingCat.of (A (F := F) i j) :=
    CommRingCat.ofHom g.toRingHom
  let c : CommRingCat.of F ⟶ CommRingCat.of (A (F := F) i j) :=
    CommRingCat.ofHom (algebraMap F (A (F := F) i j))
  change CubicProduct.map (F := F) i j ≫ pullback.fst (E (F := F)).hom (E (F := F)).hom ≫
    (E (F := F)).hom = Spec.map c
  rw [← Category.assoc, CubicProduct.map_fst (F := F) i j, Category.assoc, quarticι_fac]
  change Spec.map b ≫ Spec.map a = Spec.map c
  have h : a ≫ b = c := CommRingCat.hom_ext g.comp_algebraMap
  exact (Spec.map_comp a b).symm.trans (congrArg Spec.map h)

set_option maxHeartbeats 1500000 in
lemma cover_base (i j : ChartIndex.{u}) (t : Bool × Bool) :
    (cover (F := F)).f ⟨(i,j),t⟩ ≫ (T F).hom =
      (AffinePoints.spec F (localization (F := F) i j t)).hom := by
  let a := locMap (F := F) i j t
  let b := CubicProduct.map (F := F) i j
  let c := (T F).hom
  change (a ≫ b) ≫ c = _
  have h := AffinePoints.spec_over (F := F) (A := A (F := F) i j)
    (B := localization (F := F) i j t) (loc (F := F) i j t)
  exact (Category.assoc a b c).trans ((congrArg (a ≫ ·) (map_base (F := F) i j)).trans h)

set_option maxHeartbeats 1500000 in
def localAdd (i j : ChartIndex.{u}) (t : Bool × Bool) :
    PointGroup.patch (cover (F := F)) ⟨(i,j),t⟩ ⟶ E (F := F) := by
  let g := ring (F := F) i j t
  let d := fromChart ⟨t.2⟩ g
  let s := shift (F := F) (i.down != j.down)
  let c := (E (F := F)).hom
  refine Over.homMk (d ≫ s) ?_
  exact (Category.assoc d s c).trans
    ((congrArg (d ≫ ·) (shift_over (F := F) (i.down != j.down))).trans
      ((fromChart_over (F := F) (A := localization (F := F) i j t) ⟨t.2⟩ g).trans
        (cover_base (F := F) i j t).symm))

abbrev pointAdd (p : P (T F)) : P (E (F := F)) :=
  pointEquiv ((pointEquiv (F := F)).symm (p ≫ fst _ _) + (pointEquiv (F := F)).symm (p ≫ snd _ _))

lemma pointEquiv_left (p : (W F).Point) : (pointEquiv (F := F) p).left = toScheme p := rfl

set_option maxHeartbeats 1500000 in
lemma localized_projection (i j k : ChartIndex.{u}) (t : Bool × Bool)
    (r : localization (F := F) i j t →ₐ[F] F)
    (pr : (T F).left ⟶ (E (F := F)).left)
    (g : chart (F := F) k →ₐ[F] A (F := F) i j)
    (hp : CubicProduct.map (F := F) i j ≫ pr = fromChart k g) :
    fromChart k ((r.comp (loc (F := F) i j t)).comp g) =
      Spec.map (CommRingCat.ofHom r.toRingHom) ≫
        locMap (F := F) i j t ≫ CubicProduct.map (F := F) i j ≫ pr := by
  let R : CommRingCat.of (localization (F := F) i j t) ⟶ CommRingCat.of F :=
    CommRingCat.ofHom r.toRingHom
  let L : CommRingCat.of (A (F := F) i j) ⟶ CommRingCat.of (localization (F := F) i j t) :=
    CommRingCat.ofHom (loc (F := F) i j t).toRingHom
  let G : CommRingCat.of (chart (F := F) k) ⟶ CommRingCat.of (A (F := F) i j) :=
    CommRingCat.ofHom g.toRingHom
  let I := CubicProper.ι (F := F) k
  rw [hp]
  change Spec.map (G ≫ L ≫ R) ≫ I = Spec.map R ≫ Spec.map L ≫ Spec.map G ≫ I
  simp only [Spec.map_comp, Category.assoc]

set_option maxHeartbeats 3000000 in
lemma local_eval (i j : ChartIndex.{u}) (t : Bool × Bool)
    (q : P (PointGroup.patch (cover (F := F)) ⟨(i,j),t⟩)) :
    q ≫ localAdd (F := F) i j t = pointAdd (q ≫ incl (cover (F := F)) ⟨(i,j),t⟩) := by
  let q' : P (AffinePoints.spec F (localization (F := F) i j t)) :=
    Over.homMk q.left ((congrArg (q.left ≫ ·) (cover_base (F := F) i j t).symm).trans q.w)
  let r := AffinePoints.alg q'
  have hr : Spec.map (CommRingCat.ofHom r.toRingHom) = q.left :=
    congrArg (fun p : P (AffinePoints.spec F (localization (F := F) i j t)) => p.left)
      (AffinePoints.point_alg q')
  let p := q ≫ incl (cover (F := F)) ⟨(i,j),t⟩
  let p₁ := (pointEquiv (F := F)).symm (p ≫ fst _ _)
  let p₂ := (pointEquiv (F := F)).symm (p ≫ snd _ _)
  have h₁ : fromChart i ((r.comp (loc (F := F) i j t)).comp (CubicProduct.leftAlg (F := F) i j)) = toScheme p₁ := by
    rw [← pointEquiv_left, Equiv.apply_symm_apply]
    let a := locMap (F := F) i j t
    let b := CubicProduct.map (F := F) i j
    let pr := pullback.fst (E (F := F)).hom (E (F := F)).hom
    let g := CubicProduct.leftAlg (F := F) i j
    let m := Spec.map (CommRingCat.ofHom r.toRingHom)
    let l : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of (localization (F := F) i j t)) := q.left
    have hb : b ≫ pr = fromChart i g := CubicProduct.map_fst (F := F) i j
    change _ = l ≫ (a ≫ b) ≫ pr
    calc
      _ = m ≫ a ≫ b ≫ pr := localized_projection (F := F) i j i t r pr g hb
      _ = l ≫ a ≫ b ≫ pr := congrArg (· ≫ a ≫ b ≫ pr) hr
      _ = _ := congrArg (l ≫ ·) (Category.assoc a b pr).symm
  have h₂ : fromChart j ((r.comp (loc (F := F) i j t)).comp (CubicProduct.rightAlg (F := F) i j)) = toScheme p₂ := by
    rw [← pointEquiv_left, Equiv.apply_symm_apply]
    let a := locMap (F := F) i j t
    let b := CubicProduct.map (F := F) i j
    let pr := pullback.snd (E (F := F)).hom (E (F := F)).hom
    let g := CubicProduct.rightAlg (F := F) i j
    let m := Spec.map (CommRingCat.ofHom r.toRingHom)
    let l : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of (localization (F := F) i j t)) := q.left
    have hb : b ≫ pr = fromChart j g := CubicProduct.map_snd (F := F) i j
    change _ = l ≫ (a ≫ b) ≫ pr
    calc
      _ = m ≫ a ≫ b ≫ pr := localized_projection (F := F) i j j t r pr g hb
      _ = l ≫ a ≫ b ≫ pr := congrArg (· ≫ a ≫ b ≫ pr) hr
      _ = _ := congrArg (l ≫ ·) (Category.assoc a b pr).symm
  have h := ChordEval.chord_point (F := F) (B := A (F := F) i j) (x₁ (F := F) i j) (x₂ (F := F) i j) (y₁ (F := F) i j) (y₂ (F := F) i j)
    (CubicProduct.eqn_left (F := F) i j) (CubicProduct.eqn_right (F := F) i j) t r
    (translate i.down p₁) (translate j.down p₂)
    (normalized_chart i _ p₁ h₁) (normalized_chart j _ p₂ h₂)
  apply Over.OverMorphism.ext
  let g := ring (F := F) i j t
  let d := fromChart ⟨t.2⟩ g
  let b := i.down != j.down
  let s := shift (F := F) b
  change q.left ≫ d ≫ s = toScheme (p₁+p₂)
  calc
    q.left ≫ d ≫ s = (q.left ≫ d) ≫ s := (Category.assoc _ _ _).symm
    _ = (Spec.map (CommRingCat.ofHom r.toRingHom) ≫ d) ≫ s :=
      congrArg (fun l => (l ≫ d) ≫ s) hr.symm
    _ = fromChart ⟨t.2⟩ (r.comp g) ≫ s := congrArg (· ≫ s) (fromChart_comp ⟨t.2⟩ g r)
    _ = toScheme (translate i.down p₁ + translate j.down p₂) ≫ s := congrArg (· ≫ s) h
    _ = toScheme (translate b (translate i.down p₁ + translate j.down p₂)) := shift_point b _
    _ = toScheme (p₁+p₂) := congrArg toScheme (translate_add i.down j.down p₁ p₂)

set_option maxHeartbeats 3000000 in
lemma multiplication [Smooth (E (F := F)).hom] [IsProper (E (F := F)).hom]
    [GeometricallyIntegral (E (F := F)).hom] :
    ∃ mu : T F ⟶ E (F := F), ∀ p : P (T F), p ≫ mu = pointAdd p := by
  haveI : IsIntegral (E (F := F)).left := GeometricallyIntegral.isIntegral_of_subsingleton (E (F := F)).hom
  haveI : IsLocallyNoetherian (E (F := F)).left := LocallyOfFiniteType.isLocallyNoetherian (E (F := F)).hom
  haveI : IsIntegral (T F).left := inferInstanceAs (IsIntegral
    (pullback (E (F := F)).hom (E (F := F)).hom))
  haveI : Smooth (T F).hom := smooth_tensor
  refine glue_on_points (T := T F) (X := E (F := F)) (cover (F := F)) (pointAdd (F := F))
    (fun ⟨⟨i,j⟩,t⟩ => localAdd (F := F) i j t) ?_
  rintro ⟨⟨i,j⟩,t⟩ q
  exact local_eval (F := F) i j t q

set_option maxHeartbeats 2000000 in
lemma group_exists [Smooth (E (F := F)).hom] [IsProper (E (F := F)).hom]
    [GeometricallyIntegral (E (F := F)).hom] :
    ∃ G : CommGrp (Over (Spec (CommRingCat.of F))), G.X = E (F := F) := by
  obtain ⟨mu,hmu⟩ := multiplication (F := F)
  let nu : E (F := F) ⟶ E (F := F) := Over.homMk CubicNeg.reflect CubicNeg.reflect_over
  let e := (pointEquiv (F := F)).symm
  have hmul (p : P (T F)) : e (p ≫ mu) = e (p ≫ fst _ _) + e (p ≫ snd _ _) := by
    rw [hmu]
    exact e.apply_symm_apply _
  have hinv (p : P (E (F := F))) : e (p ≫ nu) = -e p := by
    apply (pointEquiv (F := F)).injective
    rw [show (pointEquiv (F := F)) (e (p ≫ nu)) = p ≫ nu from Equiv.apply_symm_apply _ _]
    apply Over.OverMorphism.ext
    have h := reflect_point (e p)
    rw [← pointEquiv_left, Equiv.apply_symm_apply] at h
    exact h
  exact ⟨from_additive_group e mu nu hmul hinv,rfl⟩

end CubicAssembly

end

private theorem cubicModel_of_group
    (G : CommGrp (Over (Spec (CommRingCat.of k.{u})))) (hG : G.X = CubicBase.C k.{u})
    (hp : IsProper (CubicBase.C k.{u}).hom) (hc : GeometricallyConnected (CubicBase.C k.{u}).hom) :
    ∃ M : CommGrp (Over (Spec (CommRingCat.of R.{u}))), IsAbelianScheme M ∧
      Nonempty ((genericGroup M).X ≅ quarticCurve false (1 : K.{u}) one_ne_zero) := by
  let a := Spec.map (CommRingCat.ofHom (algebraMap k.{u} R.{u}))
  let b := genericPointMap R.{u} K.{u}
  let M := (Over.pullback a).mapCommGrp.obj G
  let r : ℚ →+* ULift.{u} ℚ := ULift.ringEquiv.symm.toRingHom
  letI : CharZero (ULift.{u} ℚ) := CharZero.of_addMonoidHom r.toAddMonoidHom
    r.map_one ULift.ringEquiv.symm.injective
  letI : CharZero k.{u} := CharZero.of_addMonoidHom (algebraMap (ULift.{u} ℚ) k.{u}).toAddMonoidHom
    (algebraMap (ULift.{u} ℚ) k.{u}).map_one (algebraMap (ULift.{u} ℚ) k.{u}).injective
  haveI : Smooth G.X.hom := by rw [hG]; exact cubic_smooth
  haveI : IsProper G.X.hom := by rwa [hG]
  haveI : GeometricallyConnected G.X.hom := by rwa [hG]
  have hab : IsAbelianScheme M :=
    ⟨inferInstanceAs (Smooth (pullback.snd G.X.hom a)),
      inferInstanceAs (IsProper (pullback.snd G.X.hom a)),
      inferInstanceAs (GeometricallyConnected (pullback.snd G.X.hom a))⟩
  have hbase : b ≫ a = CubicBase.j k.{u} K.{u} := by
    dsimp only [a,b,genericPointMap,CubicBase.j]
    rw [← Spec.map_comp]
    congr 1
  let e := ((Over.pullbackComp b a).app G.X).symm
  refine ⟨M,hab,⟨e ≪≫ ?_⟩⟩
  have hs := congrArg (fun f => (Over.pullback f).obj G.X) hbase
  refine eqToIso hs ≪≫ ?_
  rw [hG]
  exact CubicBase.curve_iso

private theorem cubicGroup_exists :
    ∃ G : CommGrp (Over (Spec (CommRingCat.of k.{u}))), G.X = CubicBase.C k.{u} := by
  let r : ℚ →+* ULift.{u} ℚ := ULift.ringEquiv.symm.toRingHom
  letI : CharZero (ULift.{u} ℚ) := CharZero.of_addMonoidHom r.toAddMonoidHom
    r.map_one ULift.ringEquiv.symm.injective
  letI : CharZero k.{u} := CharZero.of_addMonoidHom (algebraMap (ULift.{u} ℚ) k.{u}).toAddMonoidHom
    (algebraMap (ULift.{u} ℚ) k.{u}).map_one (algebraMap (ULift.{u} ℚ) k.{u}).injective
  letI : Smooth (CubicBase.C k.{u}).hom := cubic_smooth
  letI : IsProper (CubicBase.C k.{u}).hom := CubicProper.cubic_proper
  letI : GeometricallyIntegral (CubicBase.C k.{u}).hom := CubicGeometry.geometricallyIntegral
  exact CubicAssembly.group_exists (F := k.{u})

private theorem cubicModel_exists :
    ∃ M : CommGrp (Over (Spec (CommRingCat.of R.{u}))), IsAbelianScheme M ∧
      Nonempty ((genericGroup M).X ≅ quarticCurve false (1 : K.{u}) one_ne_zero) := by
  let r : ℚ →+* ULift.{u} ℚ := ULift.ringEquiv.symm.toRingHom
  letI : CharZero (ULift.{u} ℚ) := CharZero.of_addMonoidHom r.toAddMonoidHom
    r.map_one ULift.ringEquiv.symm.injective
  letI : CharZero k.{u} := CharZero.of_addMonoidHom (algebraMap (ULift.{u} ℚ) k.{u}).toAddMonoidHom
    (algebraMap (ULift.{u} ℚ) k.{u}).map_one (algebraMap (ULift.{u} ℚ) k.{u}).injective
  obtain ⟨G,hG⟩ := cubicGroup_exists.{u}
  letI : Smooth (CubicBase.C k.{u}).hom := cubic_smooth
  have hc : GeometricallyConnected (CubicBase.C k.{u}).hom := by
    constructor
    apply (geometrically_iff_of_commRing
      (P := fun X => ConnectedSpace X) (f := (CubicBase.C k.{u}).hom)).mpr
    intro L _ _ Y p q hpq
    letI : CharZero L := CharZero.of_addMonoidHom (algebraMap k.{u} L).toAddMonoidHom
      (algebraMap k.{u} L).map_one (algebraMap k.{u} L).injective
    letI := CubicGeometry.integral (F := L)
    let e := (CubicBase.curve_pullback (F := k.{u}) (L := L)).isoPullback ≪≫ hpq.isoPullback.symm
    letI : IrreducibleSpace Y := e.hom.homeomorph.irreducibleSpace_iff.mp inferInstance
    infer_instance
  exact cubicModel_of_group G hG CubicProper.cubic_proper hc

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352457.main) := by
  intro H
  obtain ⟨M, hM, ⟨e⟩⟩ := cubicModel_exists
  haveI : CharZero K := laurentCharZero
  let f : twistCurve ⟶ (genericGroup M).X := quarticToCubic t t_ne_zero ≫ e.inv
  haveI : IsIso e.inv.left := (Over.forget _).map_isIso e.inv
  have hfin : IsFinite f.left := by
    haveI := quarticToCubic_finite t t_ne_zero
    exact inferInstanceAs (IsFinite (quarticToCubicMap t t_ne_zero ≫ e.inv.left))
  have het : Etale f.left := by
    haveI := quarticToCubic_etale t t_ne_zero
    haveI : IsOpenImmersion e.inv.left := IsOpenImmersion.of_isIso _
    exact Etale.etale_comp (quarticToCubicMap t t_ne_zero) e.inv.left
  haveI hgeom : GeometricallyConnected twistCurve.hom := quartic_connected t t_ne_zero
  haveI : Smooth M.X.hom := hM.1
  haveI : IsProper M.X.hom := hM.2.1
  haveI : GeometricallyConnected M.X.hom := hM.2.2
  have hGeneric : IsAbelianScheme (genericGroup M) := by
    exact ⟨inferInstanceAs (Smooth (pullback.snd M.X.hom (genericPointMap R K))),
      inferInstanceAs (IsProper (pullback.snd M.X.hom (genericPointMap R K))),
      inferInstanceAs (GeometricallyConnected (pullback.snd M.X.hom (genericPointMap R K)))⟩
  have hGood : GoodReduction (R := R) twistCurve :=
    H R K inferInstance (genericGroup M) hGeneric ⟨M, hM, ⟨Iso.refl _⟩⟩ twistCurve f hfin het hgeom
  haveI : IsAdicComplete (IsLocalRing.maximalIdeal R) R := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  haveI : IsAlgClosed (IsLocalRing.ResidueField R) :=
    IsAlgClosed.of_ringEquiv k _ PowerSeries.residueFieldOfPowerSeries.symm
  obtain ⟨p, hp⟩ := smooth_proper_has_fraction_point twistCurve hGood
  exact twist_no_section twistCurve (quarticι true t t_ne_zero leftChart) (quarticι true t t_ne_zero rightChart)
    (quarticι_fac true t t_ne_zero leftChart) (quarticι_fac true t t_ne_zero rightChart)
    (quartic_cover true t t_ne_zero) p hp
