import OMAStatements.S_mo_354622
import Mathlib
-- Credit: @pankajarm
open scoped Manifold ContDiff

namespace OMA.Sol354622

open OMA.S_mo_354622

/-- The homeomorphism between `Unit` and the zero-dimensional Euclidean space. -/
def unitHomeo : Unit ≃ₜ E 0 where
  toFun _ := 0
  invFun _ := ()
  left_inv _ := rfl
  right_inv _ := Subsingleton.elim _ _
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

instance unitCharted : ChartedSpace (E 0) Unit :=
  unitHomeo.toOpenPartialHomeomorph.singletonChartedSpace (by simp)

instance unitManifold : IsManifold 𝓘(ℝ, E 0) ∞ Unit :=
  { unitHomeo.toOpenPartialHomeomorph.singleton_hasGroupoid (by simp)
      (contDiffGroupoid ∞ 𝓘(ℝ, E 0)) with }

instance unitLie : LieGroup 𝓘(ℝ, E 0) ∞ Unit where
  contMDiff_mul := contMDiff_const (c := ())
  contMDiff_inv := contMDiff_const (c := ())

instance quotTopSub {G : Type} [Group G] : Subsingleton (G ⧸ (⊤ : Subgroup G)) :=
  QuotientGroup.subsingleton_quotient_top

instance dqSub {G : Type} [Group G] (Γ : Subgroup G) :
    Subsingleton (DoubleQuotient (⊤ : Subgroup G) Γ) :=
  ⟨fun a b => by
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact congrArg _ (Subsingleton.elim _ _)⟩

def dqHomeo {G : Type} [Group G] [TopologicalSpace G] (Γ : Subgroup G) :
    DoubleQuotient (⊤ : Subgroup G) Γ ≃ₜ Unit where
  toFun _ := ()
  invFun _ := doubleQuotientMk ⊤ Γ 1
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := rfl
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

def presP : ModelPresentation 0 Unit where
  G := Unit
  dim := 0
  H := ⊤
  Γ := ⊥
  compactH := by simp
  discreteGamma := inferInstance
  simplyConnected := inferInstance
  freeGamma _ _ _ := Subsingleton.elim _ _
  identify := dqHomeo ⊥
  smoothProjection := contMDiff_const (c := ())

noncomputable def presQ : ModelPresentation 0 Unit where
  G := Circle
  dim := 1
  H := ⊤
  Γ := ⊥
  compactH := by simpa using (isCompact_univ : IsCompact (Set.univ : Set Circle))
  discreteGamma := inferInstance
  simplyConnected := inferInstance
  freeGamma _ _ _ := Subsingleton.elim _ _
  identify := dqHomeo ⊥
  smoothProjection := contMDiff_const (c := ())

theorem not_iso : ¬ LieIsomorphic presP presQ := by
  rintro ⟨f, -⟩
  change Diffeomorph 𝓘(ℝ, E 0) 𝓘(ℝ, E 1) Unit Circle ∞ at f
  have h0 : (1 : Circle) = Circle.exp Real.pi :=
    f.toEquiv.symm.injective (a₁ := (1 : Circle)) (a₂ := Circle.exp Real.pi) rfl
  have h2 := congrArg (fun z : Circle => (z : ℂ)) h0
  simp [Circle.coe_exp, Complex.exp_pi_mul_I] at h2
  norm_num at h2

end OMA.Sol354622

theorem OMA.solution : type_of% @OMA.S_mo_354622.main :=
  ⟨0, Unit, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, OMA.Sol354622.presP, OMA.Sol354622.presQ,
    OMA.Sol354622.not_iso⟩
