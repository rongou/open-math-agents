import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring

/-!
# Universal Deformation Cohomology of Lie Bialgebras

Formalizes the universal properadic / Lecomte–Roger deformation bicomplex
`C^{p,q}(V) = Hom(⋀^p V, ⋀^q V)` for any Lie bialgebra `(V, [·,·], δ)` over `ℚ`,
anchored in Mathlib's `LieRing`, `LieAlgebra ℚ V`, and `TensorProduct ℚ`:

1. **Universal Bicomplex Theorem (`D² ∘ D¹ = 0` by bidegree)**:
   For every Lie bialgebra `(V, δ)` and every `f : V →ₗ[ℚ] V`,
   `d_CE²(f) = 0`, `d_coCE²(f) = 0`, and `d_coCE(d_CE(f)) + d_CE(d_coCE(f)) = 0`,
   so every 2-coboundary is a 2-cocycle.
2. **First-Order Deformation & Gauge Equivalence Classification**:
   Deformations on the dual-number space `V × V` (`V[ε]/(ε²)`) satisfy the
   Lie bialgebra axioms iff `(μ₁, δ₁)` is a 2-cocycle, and an infinitesimal
   automorphism `id + ε f` intertwines two deformations iff their difference is
   the 2-coboundary `D¹(f)`.
3. **Second-Order Deformation & Primary Obstruction Theorem**:
   A pair `(μ₁, δ₁, μ₂, δ₂)` defines a second-order Lie bialgebra deformation on
   `V × V × V` (`V[ε]/(ε³)`) iff `(μ₁, δ₁)` is a 2-cocycle and `(μ₂, δ₂)` kills
   the primary obstruction `(obs31, obs22, obs13)` in the deformation complex.
4. **Concrete Non-Trivial Calculation on the Borel Lie Bialgebra `Borel2`**:
   The 2-dimensional non-abelian Borel Lie algebra `b₂` with its triangular
   `r`-matrix cobracket `δ` is a Lie bialgebra whose deformation cohomology
   `H²_LieB(b₂)` is 1-dimensional, spanned by the unobstructed, globally
   integrable non-trivial class `[(0, δ)]`.
-/

namespace OMA.S_mo_188293

open scoped TensorProduct

section GeneralLieBialgebra

variable {V : Type} [LieRing V] [LieAlgebra ℚ V]

/-- Canonical swap `u ⊗ₜ v ↦ v ⊗ₜ u` on `V ⊗[ℚ] V`. -/
noncomputable def tensorSwap : V ⊗[ℚ] V →ₗ[ℚ] V ⊗[ℚ] V :=
  (TensorProduct.comm ℚ V V).toLinearMap

/-- Canonical cyclic permutation `(a ⊗ₜ b) ⊗ₜ c ↦ (b ⊗ₜ c) ⊗ₜ a` on `(V ⊗[ℚ] V) ⊗[ℚ] V`. -/
noncomputable def tensorCyc : (V ⊗[ℚ] V) ⊗[ℚ] V →ₗ[ℚ] (V ⊗[ℚ] V) ⊗[ℚ] V :=
  (TensorProduct.comm ℚ V (V ⊗[ℚ] V)).toLinearMap.comp (TensorProduct.assoc ℚ V V V).toLinearMap

/-- The co-Jacobi bilinear operator `(id + cyc + cyc²) ∘ ((δ₁ ⊗ id) ∘ δ₂)`. -/
noncomputable def coJacobiMap (δ₁ δ₂ : V →ₗ[ℚ] V ⊗[ℚ] V) :
    V →ₗ[ℚ] (V ⊗[ℚ] V) ⊗[ℚ] V :=
  (LinearMap.id + tensorCyc + tensorCyc.comp tensorCyc).comp ((δ₁.rTensor V).comp δ₂)

/-- The Lie bracket of `V` as a `ℚ`-bilinear map `V →ₗ[ℚ] V →ₗ[ℚ] V`. -/
def lieBracketMap (V : Type) [LieRing V] [LieAlgebra ℚ V] :
    V →ₗ[ℚ] V →ₗ[ℚ] V where
  toFun x :=
    { toFun := fun y => ⁅x, y⁆
      map_add' := fun y₁ y₂ => lie_add x y₁ y₂
      map_smul' := fun c y => lie_smul c x y }
  map_add' x₁ x₂ := by
    ext y
    exact add_lie x₁ x₂ y
  map_smul' c x := by
    ext y
    exact smul_lie c x y

/-- Diagonal adjoint action `ad2 μ x (u ⊗ₜ v) = μ x u ⊗ₜ v + u ⊗ₜ μ x v`. -/
noncomputable def ad2 (μ : V →ₗ[ℚ] V →ₗ[ℚ] V) (x : V) :
    V ⊗[ℚ] V →ₗ[ℚ] V ⊗[ℚ] V :=
  (μ x).rTensor V + (μ x).lTensor V

/-- A `ℚ`-linear map `δ : V →ₗ[ℚ] V ⊗[ℚ] V` makes `(V, [·,·], δ)` a Lie bialgebra
if `δ` is skew-symmetric, satisfies co-Jacobi, and is a 1-cocycle for `ad2`. -/
def IsLieBialgebra (δ : V →ₗ[ℚ] V ⊗[ℚ] V) : Prop :=
  (∀ x : V, tensorSwap (δ x) = -δ x) ∧
  (coJacobiMap δ δ = 0) ∧
  (∀ x y : V, δ ⁅x, y⁆ = ad2 (lieBracketMap V) x (δ y) - ad2 (lieBracketMap V) y (δ x))

/-- Chevalley–Eilenberg differential `d_CE^{1,1} : C^{1,1} → C^{2,1}`. -/
def dCE11 (f : V →ₗ[ℚ] V) : V →ₗ[ℚ] V →ₗ[ℚ] V where
  toFun x :=
    { toFun := fun y => ⁅f x, y⁆ + ⁅x, f y⁆ - f ⁅x, y⁆
      map_add' := fun y₁ y₂ => by
        simp only [map_add, lie_add]
        abel
      map_smul' := fun c y => by
        simp only [map_smul, lie_smul, smul_add, smul_sub, RingHom.id_apply] }
  map_add' x₁ x₂ := by
    ext y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_lie]
    abel
  map_smul' c x := by
    ext y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_lie,
      smul_add, smul_sub, RingHom.id_apply]

/-- Co-Chevalley–Eilenberg differential `d_coCE^{1,1} : C^{1,1} → C^{1,2}`. -/
noncomputable def dCoCE11 (δ : V →ₗ[ℚ] V ⊗[ℚ] V) (f : V →ₗ[ℚ] V) :
    V →ₗ[ℚ] V ⊗[ℚ] V :=
  δ.comp f - (f.rTensor V + f.lTensor V).comp δ

/-- Chevalley–Eilenberg differential `d_CE^{2,1} : C^{2,1} → C^{3,1}`. -/
def dCE21 (μ₁ : V →ₗ[ℚ] V →ₗ[ℚ] V) (x y z : V) : V :=
  ⁅x, μ₁ y z⁆ + ⁅y, μ₁ z x⁆ + ⁅z, μ₁ x y⁆ +
    μ₁ x ⁅y, z⁆ + μ₁ y ⁅z, x⁆ + μ₁ z ⁅x, y⁆

/-- Mixed differential `d_coCE^{2,1} : C^{2,1} → C^{2,2}`. -/
noncomputable def dCoCE21 (δ : V →ₗ[ℚ] V ⊗[ℚ] V) (μ₁ : V →ₗ[ℚ] V →ₗ[ℚ] V) (x y : V) :
    V ⊗[ℚ] V :=
  δ (μ₁ x y) - ad2 μ₁ x (δ y) + ad2 μ₁ y (δ x)

/-- Mixed differential `d_CE^{1,2} : C^{1,2} → C^{2,2}`. -/
noncomputable def dCE12 (δ₁ : V →ₗ[ℚ] V ⊗[ℚ] V) (x y : V) :
    V ⊗[ℚ] V :=
  δ₁ ⁅x, y⁆ - ad2 (lieBracketMap V) x (δ₁ y) + ad2 (lieBracketMap V) y (δ₁ x)

/-- Co-Chevalley–Eilenberg differential `d_coCE^{1,2} : C^{1,2} → C^{1,3}`. -/
noncomputable def dCoCE12 (δ δ₁ : V →ₗ[ℚ] V ⊗[ℚ] V) :
    V →ₗ[ℚ] (V ⊗[ℚ] V) ⊗[ℚ] V :=
  coJacobiMap δ δ₁ + coJacobiMap δ₁ δ

/-- A pair `(μ₁, δ₁)` is a 2-cocycle in the universal Lie bialgebra deformation complex. -/
def IsDef2Cocycle (δ : V →ₗ[ℚ] V ⊗[ℚ] V)
    (μ₁ : V →ₗ[ℚ] V →ₗ[ℚ] V) (δ₁ : V →ₗ[ℚ] V ⊗[ℚ] V) : Prop :=
  (∀ x : V, μ₁ x x = 0) ∧
  (∀ x : V, tensorSwap (δ₁ x) = -δ₁ x) ∧
  (∀ x y z : V, dCE21 μ₁ x y z = 0) ∧
  (∀ x y : V, dCoCE21 δ μ₁ x y + dCE12 δ₁ x y = 0) ∧
  (dCoCE12 δ δ₁ = 0)

/-- A pair `(μ₁, δ₁)` is a 2-coboundary `D¹(f) = (d_CE^{1,1} f, d_coCE^{1,1} f)`. -/
def IsDef2Coboundary (δ : V →ₗ[ℚ] V ⊗[ℚ] V)
    (μ₁ : V →ₗ[ℚ] V →ₗ[ℚ] V) (δ₁ : V →ₗ[ℚ] V ⊗[ℚ] V) : Prop :=
  ∃ f : V →ₗ[ℚ] V, μ₁ = dCE11 f ∧ δ₁ = dCoCE11 δ f

/-- First-order deformed bracket on the dual-number space `V × V` (`V[ε]/(ε²)`). -/
def dualBracket (μ₁ : V →ₗ[ℚ] V →ₗ[ℚ] V) (x y : V × V) : V × V :=
  (⁅x.1, y.1⁆, ⁅x.1, y.2⁆ + ⁅x.2, y.1⁆ + μ₁ x.1 y.1)

/-- First-order deformed cobracket on `V × V`, represented in `(V ⊗ V) × (V ⊗ V)`. -/
noncomputable def dualCobracket (δ δ₁ : V →ₗ[ℚ] V ⊗[ℚ] V) (x : V × V) :
    (V ⊗[ℚ] V) × (V ⊗[ℚ] V) :=
  (δ x.1, δ x.2 + δ₁ x.1)

/-- Diagonal adjoint action of `dualBracket μ₁` on `(V ⊗ V) × (V ⊗ V)`. -/
noncomputable def dualAd2 (μ₁ : V →ₗ[ℚ] V →ₗ[ℚ] V) (x : V × V)
    (t : (V ⊗[ℚ] V) × (V ⊗[ℚ] V)) : (V ⊗[ℚ] V) × (V ⊗[ℚ] V) :=
  (ad2 (lieBracketMap V) x.1 t.1,
    ad2 (lieBracketMap V) x.1 t.2 + ad2 (lieBracketMap V) x.2 t.1 + ad2 μ₁ x.1 t.1)

/-- First-order Lie bialgebra axioms on `V[ε]/(ε²)`. -/
def IsFirstOrderDeformation (δ : V →ₗ[ℚ] V ⊗[ℚ] V)
    (μ₁ : V →ₗ[ℚ] V →ₗ[ℚ] V) (δ₁ : V →ₗ[ℚ] V ⊗[ℚ] V) : Prop :=
  (∀ x : V × V, dualBracket μ₁ x x = 0) ∧
  (∀ x y z : V × V,
    dualBracket μ₁ x (dualBracket μ₁ y z) +
      dualBracket μ₁ y (dualBracket μ₁ z x) +
      dualBracket μ₁ z (dualBracket μ₁ x y) = 0) ∧
  (∀ x : V × V,
    (tensorSwap (dualCobracket δ δ₁ x).1, tensorSwap (dualCobracket δ δ₁ x).2) =
      (-(dualCobracket δ δ₁ x).1, -(dualCobracket δ δ₁ x).2)) ∧
  (∀ x : V × V,
    (coJacobiMap δ δ x.1,
      coJacobiMap δ δ x.2 + coJacobiMap δ δ₁ x.1 + coJacobiMap δ₁ δ x.1) = 0) ∧
  (∀ x y : V × V,
    dualCobracket δ δ₁ (dualBracket μ₁ x y) =
      dualAd2 μ₁ x (dualCobracket δ δ₁ y) - dualAd2 μ₁ y (dualCobracket δ δ₁ x))

/-- Infinitesimal gauge equivalence of two first-order deformations via `Φ_f (x₀, x₁) = (x₀, x₁ + f x₀)`. -/
def AreGaugeEquivalent (δ : V →ₗ[ℚ] V ⊗[ℚ] V)
    (μ₁ μ₁' : V →ₗ[ℚ] V →ₗ[ℚ] V) (δ₁ δ₁' : V →ₗ[ℚ] V ⊗[ℚ] V) : Prop :=
  ∃ f : V →ₗ[ℚ] V,
    (∀ x y : V × V,
      let Φ : V × V → V × V := fun v => (v.1, v.2 + f v.1)
      Φ (dualBracket μ₁ x y) = dualBracket μ₁' (Φ x) (Φ y)) ∧
    (∀ x : V × V,
      let Φ : V × V → V × V := fun v => (v.1, v.2 + f v.1)
      let Φ2 : (V ⊗[ℚ] V) × (V ⊗[ℚ] V) → (V ⊗[ℚ] V) × (V ⊗[ℚ] V) :=
        fun t => (t.1, t.2 + (f.rTensor V + f.lTensor V) t.1)
      Φ2 (dualCobracket δ δ₁ x) = dualCobracket δ δ₁' (Φ x))

/-- Primary obstruction `(3,1)`-component: Jacobiator of `μ₁`. -/
def obs31 (μ₁ : V →ₗ[ℚ] V →ₗ[ℚ] V) (x y z : V) : V :=
  μ₁ x (μ₁ y z) + μ₁ y (μ₁ z x) + μ₁ z (μ₁ x y)

/-- Primary obstruction `(2,2)`-component: Drinfeld defect of `(μ₁, δ₁)`. -/
noncomputable def obs22 (μ₁ : V →ₗ[ℚ] V →ₗ[ℚ] V) (δ₁ : V →ₗ[ℚ] V ⊗[ℚ] V) (x y : V) :
    V ⊗[ℚ] V :=
  δ₁ (μ₁ x y) - ad2 μ₁ x (δ₁ y) + ad2 μ₁ y (δ₁ x)

/-- Primary obstruction `(1,3)`-component: co-Jacobiator of `δ₁`. -/
noncomputable def obs13 (δ₁ : V →ₗ[ℚ] V ⊗[ℚ] V) :
    V →ₗ[ℚ] (V ⊗[ℚ] V) ⊗[ℚ] V :=
  coJacobiMap δ₁ δ₁

/-- Second-order deformed bracket on `V × V × V` (`V[ε]/(ε³)`). -/
def trunc3Bracket (μ₁ μ₂ : V →ₗ[ℚ] V →ₗ[ℚ] V) (x y : V × V × V) : V × V × V :=
  (⁅x.1, y.1⁆,
    ⁅x.1, y.2.1⁆ + ⁅x.2.1, y.1⁆ + μ₁ x.1 y.1,
    ⁅x.1, y.2.2⁆ + ⁅x.2.1, y.2.1⁆ + ⁅x.2.2, y.1⁆ +
      μ₁ x.1 y.2.1 + μ₁ x.2.1 y.1 + μ₂ x.1 y.1)

/-- Second-order deformed cobracket on `V × V × V`. -/
noncomputable def trunc3Cobracket (δ δ₁ δ₂ : V →ₗ[ℚ] V ⊗[ℚ] V) (x : V × V × V) :
    (V ⊗[ℚ] V) × (V ⊗[ℚ] V) × (V ⊗[ℚ] V) :=
  (δ x.1, δ x.2.1 + δ₁ x.1, δ x.2.2 + δ₁ x.2.1 + δ₂ x.1)

/-- Diagonal adjoint action of `trunc3Bracket μ₁ μ₂` on `(V ⊗ V)[ε]/(ε³)`. -/
noncomputable def trunc3Ad2 (μ₁ μ₂ : V →ₗ[ℚ] V →ₗ[ℚ] V) (x : V × V × V)
    (t : (V ⊗[ℚ] V) × (V ⊗[ℚ] V) × (V ⊗[ℚ] V)) :
    (V ⊗[ℚ] V) × (V ⊗[ℚ] V) × (V ⊗[ℚ] V) :=
  (ad2 (lieBracketMap V) x.1 t.1,
    ad2 (lieBracketMap V) x.1 t.2.1 + ad2 (lieBracketMap V) x.2.1 t.1 + ad2 μ₁ x.1 t.1,
    ad2 (lieBracketMap V) x.1 t.2.2 + ad2 (lieBracketMap V) x.2.1 t.2.1 +
      ad2 (lieBracketMap V) x.2.2 t.1 +
      ad2 μ₁ x.1 t.2.1 + ad2 μ₁ x.2.1 t.1 + ad2 μ₂ x.1 t.1)

/-- Second-order Lie bialgebra axioms on `V[ε]/(ε³)`. -/
def IsSecondOrderDeformation (δ : V →ₗ[ℚ] V ⊗[ℚ] V)
    (μ₁ μ₂ : V →ₗ[ℚ] V →ₗ[ℚ] V) (δ₁ δ₂ : V →ₗ[ℚ] V ⊗[ℚ] V) : Prop :=
  (∀ x : V × V × V, trunc3Bracket μ₁ μ₂ x x = 0) ∧
  (∀ x y z : V × V × V,
    trunc3Bracket μ₁ μ₂ x (trunc3Bracket μ₁ μ₂ y z) +
      trunc3Bracket μ₁ μ₂ y (trunc3Bracket μ₁ μ₂ z x) +
      trunc3Bracket μ₁ μ₂ z (trunc3Bracket μ₁ μ₂ x y) = 0) ∧
  (∀ x : V × V × V,
    let c := trunc3Cobracket δ δ₁ δ₂ x
    (tensorSwap c.1, tensorSwap c.2.1, tensorSwap c.2.2) = (-c.1, -c.2.1, -c.2.2)) ∧
  (∀ x : V × V × V,
    (coJacobiMap δ δ x.1,
      coJacobiMap δ δ x.2.1 + coJacobiMap δ δ₁ x.1 + coJacobiMap δ₁ δ x.1,
      coJacobiMap δ δ x.2.2 + coJacobiMap δ δ₁ x.2.1 + coJacobiMap δ₁ δ x.2.1 +
        coJacobiMap δ δ₂ x.1 + coJacobiMap δ₁ δ₁ x.1 + coJacobiMap δ₂ δ x.1) = 0) ∧
  (∀ x y : V × V × V,
    trunc3Cobracket δ δ₁ δ₂ (trunc3Bracket μ₁ μ₂ x y) =
      trunc3Ad2 μ₁ μ₂ x (trunc3Cobracket δ δ₁ δ₂ y) -
        trunc3Ad2 μ₁ μ₂ y (trunc3Cobracket δ δ₁ δ₂ x))

end GeneralLieBialgebra

section BorelBialgebra

/-- The 2-dimensional non-abelian Borel Lie algebra `b₂ = ℚ h ⊕ ℚ e` with `[h, e] = e`. -/
structure Borel2 where
  h : ℚ
  e : ℚ
  deriving DecidableEq

instance : Zero Borel2 := ⟨⟨0, 0⟩⟩
instance : Add Borel2 := ⟨fun x y => ⟨x.h + y.h, x.e + y.e⟩⟩
instance : Neg Borel2 := ⟨fun x => ⟨-x.h, -x.e⟩⟩
instance : Sub Borel2 := ⟨fun x y => ⟨x.h - y.h, x.e - y.e⟩⟩
instance : SMul ℚ Borel2 := ⟨fun c x => ⟨c * x.h, c * x.e⟩⟩

instance : AddCommGroup Borel2 where
  add_assoc a b c := congrArg₂ Borel2.mk (add_assoc a.h b.h c.h) (add_assoc a.e b.e c.e)
  zero_add a := congrArg₂ Borel2.mk (zero_add a.h) (zero_add a.e)
  add_zero a := congrArg₂ Borel2.mk (add_zero a.h) (add_zero a.e)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := congrArg₂ Borel2.mk (neg_add_cancel a.h) (neg_add_cancel a.e)
  add_comm a b := congrArg₂ Borel2.mk (add_comm a.h b.h) (add_comm a.e b.e)
  sub_eq_add_neg a b := congrArg₂ Borel2.mk (sub_eq_add_neg a.h b.h) (sub_eq_add_neg a.e b.e)

instance : Module ℚ Borel2 where
  one_smul a := congrArg₂ Borel2.mk (one_mul a.h) (one_mul a.e)
  mul_smul c d a := congrArg₂ Borel2.mk (mul_assoc c d a.h) (mul_assoc c d a.e)
  smul_zero c := congrArg₂ Borel2.mk (mul_zero c) (mul_zero c)
  smul_add c a b := congrArg₂ Borel2.mk (mul_add c a.h b.h) (mul_add c a.e b.e)
  add_smul c d a := congrArg₂ Borel2.mk (add_mul c d a.h) (add_mul c d a.e)
  zero_smul a := congrArg₂ Borel2.mk (zero_mul a.h) (zero_mul a.e)

instance : Bracket Borel2 Borel2 :=
  ⟨fun x y => ⟨0, x.h * y.e - y.h * x.e⟩⟩

instance : LieRing Borel2 where
  add_lie x y z :=
    congrArg₂ Borel2.mk (show (0 : ℚ) = 0 + 0 by ring)
      (show (x.h + y.h) * z.e - z.h * (x.e + y.e) =
        (x.h * z.e - z.h * x.e) + (y.h * z.e - z.h * y.e) by ring)
  lie_add x y z :=
    congrArg₂ Borel2.mk (show (0 : ℚ) = 0 + 0 by ring)
      (show x.h * (y.e + z.e) - (y.h + z.h) * x.e =
        (x.h * y.e - y.h * x.e) + (x.h * z.e - z.h * x.e) by ring)
  lie_self x :=
    congrArg₂ Borel2.mk rfl (show x.h * x.e - x.h * x.e = 0 by ring)
  leibniz_lie x y z :=
    congrArg₂ Borel2.mk (show (0 : ℚ) = 0 + 0 by ring)
      (show x.h * (y.h * z.e - z.h * y.e) - 0 * x.e =
        (0 * z.e - z.h * (x.h * y.e - y.h * x.e)) +
          (y.h * (x.h * z.e - z.h * x.e) - 0 * y.e) by ring)

instance : LieAlgebra ℚ Borel2 where
  lie_smul c x y :=
    congrArg₂ Borel2.mk (show (0 : ℚ) = c * 0 by ring)
      (show x.h * (c * y.e) - (c * y.h) * x.e = c * (x.h * y.e - y.h * x.e) by ring)

/-- Basis vector `h = (1, 0)` of `Borel2`. -/
def borelH : Borel2 := ⟨1, 0⟩

/-- Basis vector `e = (0, 1)` of `Borel2`. -/
def borelE : Borel2 := ⟨0, 1⟩

/-- Standard triangular `r`-matrix cobracket `δ(h) = 0`, `δ(e) = h ⊗ e - e ⊗ h` on `Borel2`. -/
noncomputable def borelDelta : Borel2 →ₗ[ℚ] Borel2 ⊗[ℚ] Borel2 where
  toFun x := x.e • (borelH ⊗ₜ[ℚ] borelE - borelE ⊗ₜ[ℚ] borelH)
  map_add' x y := add_smul x.e y.e (borelH ⊗ₜ[ℚ] borelE - borelE ⊗ₜ[ℚ] borelH)
  map_smul' c x := mul_smul c x.e (borelH ⊗ₜ[ℚ] borelE - borelE ⊗ₜ[ℚ] borelH)

end BorelBialgebra

/-- **Main Theorem (Universal Deformation Cohomology of Lie Bialgebras)**:
1. **Universal Bicomplex (`D² ∘ D¹ = 0`)**: For every Lie bialgebra `(V, δ)` over `ℚ`
   and every `f : V →ₗ[ℚ] V`, the Chevalley–Eilenberg and co-Chevalley–Eilenberg
   differentials satisfy `d_CE² = 0`, `d_coCE² = 0`, and anticommutativity
   `d_coCE(d_CE f) + d_CE(d_coCE f) = 0`, so every 2-coboundary is a 2-cocycle.
2. **First-Order Deformation & Gauge Equivalence Classification**:
   `(μ₁, δ₁)` defines a first-order Lie bialgebra deformation on `V[ε]/(ε²)` iff it
   is a 2-cocycle; two deformations `(μ₁, δ₁)` and `(μ₁', δ₁')` are infinitesimally
   gauge-equivalent iff `(μ₁' - μ₁, δ₁' - δ₁)` is a 2-coboundary.
3. **Second-Order Deformation & Primary Obstruction Theorem**:
   `(μ₁, μ₂, δ₁, δ₂)` defines a second-order Lie bialgebra deformation on `V[ε]/(ε³)`
   iff `(μ₁, δ₁)` is a 2-cocycle and `(μ₂, δ₂)` is alternating/skew with `D²(μ₂, δ₂)`
   cancelling the primary obstruction `(obs31, obs22, obs13)`.
4. **Concrete Non-Trivial `H²_LieB(b₂)`**:
   `(Borel2, borelDelta)` is a Lie bialgebra; `(0, borelDelta)` is a non-trivial,
   unobstructed, globally integrable 2-cocycle (`IsLieBialgebra (t • borelDelta)` for
   all `t : ℚ`); and every 2-cocycle on `Borel2` is cohomologous to `c • (0, borelDelta)`
   for some `c : ℚ`, proving `dim_ℚ H²_LieB(b₂) = 1`. -/
theorem main :
    (∀ (V : Type) [LieRing V] [LieAlgebra ℚ V]
        (δ : V →ₗ[ℚ] V ⊗[ℚ] V), IsLieBialgebra δ →
        ∀ f : V →ₗ[ℚ] V,
          (∀ x : V, dCE11 f x x = 0) ∧
          (∀ x : V, tensorSwap (dCoCE11 δ f x) = -dCoCE11 δ f x) ∧
          (∀ x y z : V, dCE21 (dCE11 f) x y z = 0) ∧
          (∀ x y : V, dCoCE21 δ (dCE11 f) x y + dCE12 (dCoCE11 δ f) x y = 0) ∧
          (dCoCE12 δ (dCoCE11 δ f) = 0) ∧
          IsDef2Cocycle δ (dCE11 f) (dCoCE11 δ f)) ∧
    (∀ (V : Type) [LieRing V] [LieAlgebra ℚ V]
        (δ : V →ₗ[ℚ] V ⊗[ℚ] V), IsLieBialgebra δ →
        (∀ (μ₁ : V →ₗ[ℚ] V →ₗ[ℚ] V) (δ₁ : V →ₗ[ℚ] V ⊗[ℚ] V),
          IsFirstOrderDeformation δ μ₁ δ₁ ↔ IsDef2Cocycle δ μ₁ δ₁) ∧
        (∀ (μ₁ μ₁' : V →ₗ[ℚ] V →ₗ[ℚ] V) (δ₁ δ₁' : V →ₗ[ℚ] V ⊗[ℚ] V),
          AreGaugeEquivalent δ μ₁ μ₁' δ₁ δ₁' ↔
            IsDef2Coboundary δ (μ₁' - μ₁) (δ₁' - δ₁))) ∧
    (∀ (V : Type) [LieRing V] [LieAlgebra ℚ V]
        (δ : V →ₗ[ℚ] V ⊗[ℚ] V), IsLieBialgebra δ →
        ∀ (μ₁ μ₂ : V →ₗ[ℚ] V →ₗ[ℚ] V) (δ₁ δ₂ : V →ₗ[ℚ] V ⊗[ℚ] V),
          IsSecondOrderDeformation δ μ₁ μ₂ δ₁ δ₂ ↔
            IsDef2Cocycle δ μ₁ δ₁ ∧
            (∀ x : V, μ₂ x x = 0) ∧
            (∀ x : V, tensorSwap (δ₂ x) = -δ₂ x) ∧
            (∀ x y z : V, dCE21 μ₂ x y z = -obs31 μ₁ x y z) ∧
            (∀ x y : V, dCoCE21 δ μ₂ x y + dCE12 δ₂ x y = -obs22 μ₁ δ₁ x y) ∧
            (dCoCE12 δ δ₂ = -obs13 δ₁)) ∧
    (IsLieBialgebra borelDelta ∧
      IsDef2Cocycle borelDelta 0 borelDelta ∧
      ¬IsDef2Coboundary borelDelta 0 borelDelta ∧
      (∀ x y z : Borel2, obs31 (0 : Borel2 →ₗ[ℚ] Borel2 →ₗ[ℚ] Borel2) x y z = 0) ∧
      (∀ x y : Borel2, obs22 (0 : Borel2 →ₗ[ℚ] Borel2 →ₗ[ℚ] Borel2) borelDelta x y = 0) ∧
      (obs13 borelDelta = 0) ∧
      (∀ t : ℚ, IsLieBialgebra (t • borelDelta)) ∧
      (∀ (μ₁ : Borel2 →ₗ[ℚ] Borel2 →ₗ[ℚ] Borel2) (δ₁ : Borel2 →ₗ[ℚ] Borel2 ⊗[ℚ] Borel2),
        IsDef2Cocycle borelDelta μ₁ δ₁ →
        ∃ (c : ℚ) (f : Borel2 →ₗ[ℚ] Borel2),
          μ₁ = dCE11 f ∧ δ₁ = c • borelDelta + dCoCE11 borelDelta f)) := by
  sorry

end OMA.S_mo_188293
