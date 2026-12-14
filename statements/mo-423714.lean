import Mathlib

/-!
# Free Lie-equivariant bundles on affine space

Source: https://mathoverflow.net/questions/423714

The coefficient algebra can be any augmented complex algebra, with
`A = MvPolynomial (Fin n) ℂ` giving the affine-space problem in a basis
of the given representation V. The Lie action extends the linear action
on the variables by the Leibniz rule, so it preserves the augmentation.
Every free module with the specified fiber admits a frame lifting that
fiber. In a frame the flat perturbations of the tensor-product action
satisfy the Maurer–Cartan equation in the Chevalley–Eilenberg cochains
with coefficients in the endomorphisms vanishing at the origin.
The diagonal action induces the coefficient action by commutator.
For bundle isomorphisms the classification is the resulting orbit set
under invertible polynomial gauges, with constant term allowed to be
any intertwiner of the specified fiber representation.

For complex Lie-module isomorphisms the coordinates give a different
criterion. In a complex basis of the source, record the finitely
supported columns of its Lie action. An intertwiner is determined by
vectors in the target satisfying the linear equations obtained by
applying those columns to the vectors. Among their solutions, the
isomorphisms are exactly the linearly independent spanning families.
For triviality the source in these equations is the diagonal action.
In the affine-space case its monomial basis tensored with a fiber
basis gives the columns, and each column uses only its input's
polynomial degree. The unknowns may mix polynomial degrees.

A sufficient condition for triviality, valid also for nonreductive
Lie algebras, is perfectness with trivial actions on the base and fiber.
For example, the semidirect product of `sl₂(ℂ)` with its standard
two-dimensional module is perfect and has a noncentral abelian radical.
For a nonzero trivial base representation, perfectness is also necessary
for universal triviality in rank one with trivial fiber. Any nonzero
character yields a scalar multiplication action by a nonzero element
of the augmentation ideal.
The source's reductive assertion fails for the one-dimensional abelian
Lie algebra acting trivially on the base. Its generator can act by
multiplication by `X` on the free rank-one module `ℂ[X]` while the
origin fiber has the zero action. The theorem verifies the claimed
fiber, Leibniz law, and failure of complex Lie-module triviality.

For background on flat Lie–Rinehart modules and their cochains, see
Huebschmann, *Extensions of Lie-Rinehart algebras and the Chern-Weil
construction*, Section 1, https://arxiv.org/abs/dg-ga/9706002.
-/

namespace OMA.S_mo_423714

open TensorProduct
open scoped TensorProduct

/-- The endomorphism Lie bracket is the commutator of linear maps. -/
scoped instance endLieRing {M : Type*} [AddCommGroup M] [Module ℂ M] :
    LieRing (Module.End ℂ M) := LieRing.ofAssociativeRing

noncomputable section

variable {A W L : Type*} [CommRing A] [Algebra ℂ A]
  [AddCommGroup W] [Module ℂ W] [LieRing L] [LieAlgebra ℂ L]

/-- The trivial bundle as an underlying module. -/
abbrev Bundle (A W : Type*) [CommRing A] [Algebra ℂ A]
    [AddCommGroup W] [Module ℂ W] := A ⊗[ℂ] W

/-- Specialization at the augmentation. -/
def fiber (e : A →ₐ[ℂ] ℂ) : Bundle A W →ₗ[ℂ] W :=
  (TensorProduct.lid ℂ W).toLinearMap.comp
    (TensorProduct.map e.toLinearMap LinearMap.id)

/-- The diagonal action before imposing the Lie representation law. -/
def diagonal (d : L →ₗ⁅ℂ⁆ Derivation ℂ A A)
    (s : L →ₗ⁅ℂ⁆ Module.End ℂ W) : L →ₗ[ℂ] Module.End ℂ (Bundle A W) where
  toFun x := (d x).toLinearMap.rTensor W + (s x).lTensor A
  map_add' x y := by
    simp [map_add, Derivation.coe_add_linearMap]
    abel
  map_smul' c x := by
    simp [map_smul, Derivation.coe_smul_linearMap, smul_add]

/-- An action with the given base derivations and fiber representation. -/
structure Action (e : A →ₐ[ℂ] ℂ) (d : L →ₗ⁅ℂ⁆ Derivation ℂ A A)
    (s : L →ₗ⁅ℂ⁆ Module.End ℂ W) where
  rep : L →ₗ⁅ℂ⁆ Module.End ℂ (Bundle A W)
  leibniz : ∀ x a v, rep x (a • v) = d x a • v + a • rep x v
  reduction : ∀ x v, fiber e (rep x v) = s x (fiber e v)

/-- Regard an A-linear endomorphism as a complex linear endomorphism. -/
def forget (f : Module.End A (Bundle A W)) : Module.End ℂ (Bundle A W) :=
  f.restrictScalars ℂ

/-- The action associated to a polynomial one-cochain. -/
def twisted (d : L →ₗ⁅ℂ⁆ Derivation ℂ A A) (s : L →ₗ⁅ℂ⁆ Module.End ℂ W)
    (b : L →ₗ[ℂ] Module.End A (Bundle A W)) (x : L) :
    Module.End ℂ (Bundle A W) :=
  diagonal d s x + forget (b x)

/-- Polynomial Maurer–Cartan elements that vanish on the fiber at the origin. -/
structure Cocycles (e : A →ₐ[ℂ] ℂ) (d : L →ₗ⁅ℂ⁆ Derivation ℂ A A)
    (s : L →ₗ⁅ℂ⁆ Module.End ℂ W) where
  oneForm : L →ₗ[ℂ] Module.End A (Bundle A W)
  vanishes : ∀ x v, fiber e (oneForm x v) = 0
  flat : ∀ x y,
    forget (oneForm ⁅x, y⁆) =
      ⁅diagonal d s x, forget (oneForm y)⁆ +
      ⁅forget (oneForm x), diagonal d s y⁆ +
      ⁅forget (oneForm x), forget (oneForm y)⁆

/-- A-linear equivariant isomorphism, allowing any intertwiner on the fiber. -/
def Isomorphic {e : A →ₐ[ℂ] ℂ} {d : L →ₗ⁅ℂ⁆ Derivation ℂ A A}
    {s : L →ₗ⁅ℂ⁆ Module.End ℂ W} (p q : Action e d s) : Prop :=
  ∃ g : Bundle A W ≃ₗ[A] Bundle A W, ∀ x v, g (p.rep x v) = q.rep x (g v)

/-- The finite column equations for an intertwiner, with a basis test for invertibility. -/
def ColumnCriterion {M N ι : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N]
    (B : Module.Basis ι ℂ M) (p : L → Module.End ℂ M) (q : L → Module.End ℂ N) : Prop :=
  ∃ u : ι → N, LinearIndependent ℂ u ∧ Submodule.span ℂ (Set.range u) = ⊤ ∧
    ∀ x i, q x (u i) = (B.repr (p x (B i))).sum (fun j a => a • u j)

/-- Polynomial gauge equation written in terms of the one-forms. -/
def Gauge {e : A →ₐ[ℂ] ℂ} {d : L →ₗ⁅ℂ⁆ Derivation ℂ A A}
    {s : L →ₗ⁅ℂ⁆ Module.End ℂ W} (b c : Cocycles e d s) : Prop :=
  ∃ g : Bundle A W ≃ₗ[A] Bundle A W, ∀ x v,
    g (b.oneForm x v) - c.oneForm x (g v) =
      diagonal d s x (g v) - g (diagonal d s x v)

/-- Linear span of brackets equal to the whole Lie algebra. -/
def Perfect (L : Type*) [LieRing L] [LieAlgebra ℂ L] : Prop :=
  Submodule.span ℂ (Set.range fun xy : L × L => ⁅xy.1, xy.2⁆) = ⊤

/-- A specialization map identifies the prescribed fiber with the quotient at the origin. -/
def PresentsFiber {M : Type*} [AddCommGroup M] [Module A M] [Module ℂ M]
    (e : A →ₐ[ℂ] ℂ) (q : M →ₗ[ℂ] W) : Prop :=
  Function.Surjective q ∧ (∀ a m, q (a • m) = e a • q m) ∧
    ∀ m, q m = 0 ↔ m ∈ RingHom.ker e.toRingHom • (⊤ : Submodule A M)

/-- The one-dimensional complex Lie algebra with its abelian bracket. -/
scoped instance complexLineLieRing : LieRing ℂ := LieRing.ofAssociativeRing

/-- Evaluation at the origin of the affine line. -/
def lineOrigin : Polynomial ℂ →ₐ[ℂ] ℂ := Polynomial.aeval 0

theorem main :
    (∀ {A W L : Type} [CommRing A] [Algebra ℂ A]
      [AddCommGroup W] [Module ℂ W] [LieRing L] [LieAlgebra ℂ L]
      (e : A →ₐ[ℂ] ℂ) (d : L →ₗ⁅ℂ⁆ Derivation ℂ A A)
      (s : L →ₗ⁅ℂ⁆ Module.End ℂ W), (∀ x a, e (d x a) = 0) →
      PresentsFiber e (fiber (W := W) e) ∧
      ∃ F : Cocycles e d s ≃ Action e d s,
        (∀ b x v, (F b).rep x v = twisted d s b.oneForm x v) ∧
        (∀ b c, Isomorphic (F b) (F c) ↔ Gauge b c) ∧
        (∀ {ι : Type} (B : Module.Basis ι ℂ (Bundle A W)) (b c : Cocycles e d s),
          (∃ g : Bundle A W ≃ₗ[ℂ] Bundle A W,
            ∀ x v, g ((F b).rep x v) = (F c).rep x (g v)) ↔
            ColumnCriterion B (twisted d s b.oneForm) (twisted d s c.oneForm))) ∧
    (∀ {A M W L : Type} [CommRing A] [Algebra ℂ A]
      [AddCommGroup M] [Module A M] [Module ℂ M] [IsScalarTower ℂ A M]
      [Module.Free A M] [AddCommGroup W] [Module ℂ W] [LieRing L] [LieAlgebra ℂ L]
      (e : A →ₐ[ℂ] ℂ) (d : L →ₗ⁅ℂ⁆ Derivation ℂ A A)
      (s : L →ₗ⁅ℂ⁆ Module.End ℂ W) (q : M →ₗ[ℂ] W),
      (∀ x a, e (d x a) = 0) → PresentsFiber e q →
      ∀ p : L →ₗ⁅ℂ⁆ Module.End ℂ M,
        (∀ x a m, p x (a • m) = d x a • m + a • p x m) →
        (∀ x m, q (p x m) = s x (q m)) →
        ∃ (t : M ≃ₗ[A] Bundle A W) (b : Cocycles e d s),
          (∀ m, fiber e (t m) = q m) ∧
          (∀ x m, t (p x m) = twisted d s b.oneForm x (t m)) ∧
          (∀ {ι : Type} (B : Module.Basis ι ℂ (Bundle A W)),
            (∃ g : Bundle A W ≃ₗ[ℂ] M, ∀ x v, g (diagonal d s x v) = p x (g v)) ↔
              ColumnCriterion B (diagonal d s) (twisted d s b.oneForm))) ∧
    (∀ {A M W L : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Algebra ℂ A]
      [AddCommGroup M] [Module A M] [Module ℂ M] [IsScalarTower ℂ A M]
      [Module.Free A M] [AddCommGroup W] [Module ℂ W] [LieRing L] [LieAlgebra ℂ L]
      (e : A →ₐ[ℂ] ℂ) (q : M →ₗ[ℂ] W), PresentsFiber e q → Perfect L →
      ∀ p : L →ₗ⁅ℂ⁆ Module.End ℂ M,
        (∀ (x : L) (a : A) (m : M), p x (a • m) = a • p x m) →
        (∀ x m, q (p x m) = 0) → ∀ x m, p x m = 0) ∧
    (∀ {A L : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Algebra ℂ A]
      [LieRing L] [LieAlgebra ℂ L] (e : A →ₐ[ℂ] ℂ) (a : A), e a = 0 → a ≠ 0 →
      (Perfect L ↔
        ∀ p : L →ₗ⁅ℂ⁆ Module.End ℂ A,
          (∀ x b f, p x (b * f) = b * p x f) →
          (∀ x f, e (p x f) = 0) →
          ∃ g : A ≃ₗ[ℂ] Bundle A ℂ,
            ∀ x f, g (p x f) =
              diagonal (0 : L →ₗ⁅ℂ⁆ Derivation ℂ A A) (0 : L →ₗ⁅ℂ⁆ Module.End ℂ ℂ) x
                (g f))) ∧
    ((∀ x y : ℂ, ⁅x, y⁆ = 0) ∧
      PresentsFiber lineOrigin lineOrigin.toLinearMap ∧
      ∃ p : ℂ →ₗ⁅ℂ⁆ Module.End ℂ (Polynomial ℂ),
        (∀ (x : ℂ) (f : Polynomial ℂ), p x f = x • (Polynomial.X * f)) ∧
        (∀ (x : ℂ) (a f : Polynomial ℂ), p x (a • f) = a • p x f) ∧
        (∀ x f, lineOrigin (p x f) = 0) ∧
        ¬ ∃ g : Polynomial ℂ ≃ₗ[ℂ] Bundle (Polynomial ℂ) ℂ,
          ∀ x f, g (p x f) =
            diagonal (0 : ℂ →ₗ⁅ℂ⁆ Derivation ℂ (Polynomial ℂ) (Polynomial ℂ))
              (0 : ℂ →ₗ⁅ℂ⁆ Module.End ℂ ℂ) x (g f)) := by sorry

end

end OMA.S_mo_423714
