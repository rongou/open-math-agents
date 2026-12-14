import Mathlib

namespace OMA.S_mo_370731

open CategoryTheory CategoryTheory.Limits

/-- Geometric points of an algebraic subgroup of GL defined by rational equations.
Equations in the inverse determinant can be cleared of denominators on GL. -/
def DefinedOverRat {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure ℚ))) : Prop :=
  ∃ equations : Set (MvPolynomial (Fin n × Fin n) ℚ),
    ∀ g : Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure ℚ),
      g ∈ G ↔ ∀ p ∈ equations,
        MvPolynomial.eval₂ (algebraMap ℚ (AlgebraicClosure ℚ))
          (fun ij => (g : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) ij.1 ij.2) p = 0

/-- Integral points in the specified matrix embedding. -/
noncomputable def integralPoints {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure ℚ))) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ) :=
  G.comap (Matrix.GeneralLinearGroup.map (Int.castRingHom (AlgebraicClosure ℚ)))

section ContinuousCohomology

variable {P : Type} [Group P] [TopologicalSpace P] [ContinuousMul P]

/-- A representation on a discrete abelian group has continuous action exactly when
every orbit map is locally constant. -/
def discreteAction (P : Type) [Group P] [TopologicalSpace P] :
    ObjectProperty (Rep ℤ P) :=
  fun A => ∀ a : A, IsLocallyConstant (fun g : P => A.ρ g a)

abbrev cochains (A : (discreteAction P).FullSubcategory) (q : ℕ) :=
  LocallyConstant (Fin q → P) A.obj

/-- The ordinary inhomogeneous differential restricted to continuous cochains. -/
noncomputable def continuousD (A : (discreteAction P).FullSubcategory) (q : ℕ) :
    ModuleCat.of ℤ (cochains A q) ⟶ ModuleCat.of ℤ (cochains A (q + 1)) :=
  ModuleCat.ofHom (AddMonoidHom.toIntLinearMap
    { toFun := fun f => ⟨(inhomogeneousCochains.d A.obj q).hom (⇑f), by
        let tail : (Fin (q + 1) → P) → (Fin q → P) := fun g i => g i.succ
        have htail : IsLocallyConstant (fun g => f (tail g)) :=
          f.isLocallyConstant.comp_continuous (continuous_pi fun i => continuous_apply i.succ)
        have hfirst : IsLocallyConstant (fun g => A.obj.ρ (g 0) (f (tail g))) := by
          rw [IsLocallyConstant.iff_eventually_eq]
          intro g
          filter_upwards [htail.eventually_eq g,
            ((A.property (f (tail g))).comp_continuous
              (continuous_apply (0 : Fin (q + 1)))).eventually_eq g] with h heq horbit
          rw [heq]
          exact horbit
        let face (j : Fin (q + 1)) : cochains A (q + 1) :=
          ⟨fun g => f (Fin.contractNth j (· * ·) g),
            f.isLocallyConstant.comp_continuous (continuous_pi fun i => by
              unfold Fin.contractNth
              split_ifs <;> fun_prop)⟩
        let rest : cochains A (q + 1) :=
          ∑ j : Fin (q + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) • face j
        convert hfirst.add rest.isLocallyConstant using 1
        funext g
        simp [inhomogeneousCochains.d_hom_apply, tail, rest, face,
          ← LocallyConstant.evalAddMonoidHom_apply, map_sum]
        apply Finset.sum_congr rfl
        intro j _
        exact int_smul_eq_zsmul A.obj.hV2 _ _⟩
      map_zero' := by
        apply LocallyConstant.ext
        intro x
        change (inhomogeneousCochains.d A.obj q).hom (fun _ => 0) x = 0
        have h := congrFun (map_zero (inhomogeneousCochains.d A.obj q).hom) x
        exact h
      map_add' := fun f g => by
        apply LocallyConstant.ext
        intro x
        change (inhomogeneousCochains.d A.obj q).hom (fun y => f y + g y) x =
          (inhomogeneousCochains.d A.obj q).hom (⇑f) x +
            (inhomogeneousCochains.d A.obj q).hom (⇑g) x
        have h := congrFun (map_add (inhomogeneousCochains.d A.obj q).hom (⇑f) (⇑g)) x
        exact h })

noncomputable def continuousComplex (A : (discreteAction P).FullSubcategory) :
    CochainComplex (ModuleCat ℤ) ℕ :=
  CochainComplex.of (fun q => ModuleCat.of ℤ (cochains A q)) (continuousD A) fun q => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    apply LocallyConstant.ext
    intro x
    have h := groupCohomology.inhomogeneousCochains.d_comp_d q A.obj
    have hf := ConcreteCategory.congr_hom h (⇑f)
    have hx := congrFun hf x
    exact hx

/-- Postcomposition with an equivariant homomorphism on continuous cochains. -/
noncomputable def continuousComplexMap {A B : (discreteAction P).FullSubcategory}
    (f : A ⟶ B) : continuousComplex A ⟶ continuousComplex B :=
  CochainComplex.ofHom
    (fun _ => ModuleCat.ofHom
      (LocallyConstant.mapAddMonoidHom (AddMonoidHom.mk' f.hom.hom
        (map_add f.hom.hom))).toIntLinearMap)
    fun q => by
      have h :=
        (groupCohomology.cochainsMap (MonoidHom.id P) f.hom).comm q (q + 1)
      rw [groupCohomology.inhomogeneousCochains.d_def,
        groupCohomology.inhomogeneousCochains.d_def] at h
      simp only [continuousComplex, CochainComplex.of_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      apply LocallyConstant.ext
      intro g
      have hc := ConcreteCategory.congr_hom h (⇑c)
      have hg := congrFun hc g
      exact hg

end ContinuousCohomology

noncomputable def continuousCohomology (P : Type) [Group P] [TopologicalSpace P]
    [ContinuousMul P] (q : ℕ) : (discreteAction P).FullSubcategory ⥤ ModuleCat ℤ where
  obj A := (continuousComplex A).homology q
  map f := HomologicalComplex.homologyMap (continuousComplexMap f) q
  map_id A := by
    rw [show continuousComplexMap (𝟙 A) = 𝟙 (continuousComplex A) by
      ext i : 1
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      exact LocallyConstant.ext fun _ => rfl]
    exact HomologicalComplex.homologyMap_id _ _
  map_comp f g := by
    rw [← HomologicalComplex.homologyMap_comp]
    congr 1

/--
Source: https://mathoverflow.net/questions/370731
Asker: Jrodri26

For every torsion-free arithmetic subgroup Γ as in the opening sentence, continuous
cohomology of its full profinite completion commutes with filtered colimits of
discrete modules in every nonnegative degree.

The opening sentence places Γ inside the integral points of a linear algebraic
subgroup over ℚ. Arithmetic there means finite index in those integral points,
and without torsion means each element of finite order is the identity.
The question about the pro-completion uses the inverse limit over all finite-index
normal subgroups, with the inverse limit topology. The final sentence specifies
continuous cohomology. In the usual profinite convention the coefficients are
discrete abelian groups with continuous action. The complex uses locally constant
inhomogeneous cochains, and preservation refers to the canonical comparison for
small filtered diagrams of such modules.

Controls. Computed ranks of the inhomogeneous differentials in degrees zero
through three and compared the resulting cohomology dimensions with the
expected ones. The trivial group over 𝔽₂ gave 1, 0, 0, 0. The cyclic group
of order two gave 1, 1, 1, 1 over trivial 𝔽₂ and 0, 0, 0, 0 over sign 𝔽₃.

Not stated here: Finite cohomological dimension is a separate property. The
congruence completion and the Iwahori subgroup are separate cases later in the post.
-/
theorem main :
    ∀ (n : ℕ)
      (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure ℚ))),
      DefinedOverRat G →
      ∀ Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ),
        Γ ≤ integralPoints G → (Γ.subgroupOf (integralPoints G)).FiniteIndex →
        (∀ (g : Γ) (m : ℕ), m ≠ 0 → g ^ m = 1 → g = 1) →
        ∀ q : ℕ, PreservesFilteredColimits
          (continuousCohomology (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Γ)) q) := by
  sorry

end OMA.S_mo_370731
