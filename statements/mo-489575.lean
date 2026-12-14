import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# MO-489575: Lie Algebroids and Leibniz Algebroids

We formalize the algebraic theory of Leibniz algebroids (Leibniz-Rinehart algebras) and
Lie algebroids (Lie-Rinehart algebras) over a commutative ring `R` and a commutative
`R`-algebra `A`, and answer the question of how to pass functorially from a Leibniz
algebroid to a Lie algebroid (the algebroid analogue of the Liezation `g ↦ g / Leib(g)`
of a Leibniz algebra):

1. Every Leibniz algebroid `L` on an `A`-module `M` over `(R, A)` admits a canonical Lie
   algebroid quotient `L_Lie` on a quotient `A`-module `Q` with kernel `leibnizKernel L`
   (the smallest two-sided `A`-ideal containing all squares `[x, x]`), which satisfies the
   universal property of a left adjoint to the inclusion of Lie algebroids into Leibniz
   algebroids.
2. `leibnizKernel L` always lies inside the kernel of the anchor; on any Lie algebroid
   `L'`, `leibnizKernel L' = ⊥`, the bracket is skew-symmetric, and the left-slot
   `A`-Leibniz rule holds automatically.
3. When `A = R` (the classical Leibniz algebra case), `leibnizKernel L` collapses to
   `Submodule.span R { [x, x] | x : M }` and lies in the left center of `L`.
4. Over general `(R, A)` (explicitly witnessed over `R = ℤ`, `A = ℤ × ℤ`), the naive
   `R`-span `Leib(L)` of `{ [x, x] }` is in general NOT an `A`-submodule, and
   `a • [x, x]` need NOT lie in the left center—explaining why the full two-sided
   `A`-ideal `leibnizKernel L` is genuinely required in the algebroid setting.
-/

namespace OMA.S_mo_489575

/-- A (left) Leibniz algebroid (Leibniz-Rinehart algebra) structure on an `A`-module `M`
over a commutative ring `R` and a commutative `R`-algebra `A`. -/
structure LeibnizAlgebroid (R A M : Type) [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] where
  bracket : M →ₗ[R] M →ₗ[R] M
  leibniz : ∀ x y z : M,
    bracket x (bracket y z) = bracket (bracket x y) z + bracket y (bracket x z)
  anchor : M →ₗ[A] (A →ₗ[R] A)
  anchor_deriv : ∀ (x : M) (a b : A),
    anchor x (a * b) = anchor x a * b + a * anchor x b
  anchor_bracket : ∀ (x y : M) (a : A),
    anchor (bracket x y) a = anchor x (anchor y a) - anchor y (anchor x a)
  bracket_smul_right : ∀ (x y : M) (a : A),
    bracket x (a • y) = a • bracket x y + (anchor x a) • y

/-- A Lie algebroid (Lie-Rinehart algebra) over `(R, A)`: a Leibniz algebroid whose
bracket is alternating. -/
structure LieAlgebroid (R A M : Type) [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    extends LeibnizAlgebroid R A M where
  alt : ∀ x : M, bracket x x = 0

/-- A morphism of Leibniz algebroids over `(R, A)`: an `A`-linear map preserving the
bracket and the anchor. -/
structure LeibnizAlgebroidHom {R A M₁ M₂ : Type} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M₁] [Module R M₁] [Module A M₁] [IsScalarTower R A M₁]
    [AddCommGroup M₂] [Module R M₂] [Module A M₂] [IsScalarTower R A M₂]
    (L₁ : LeibnizAlgebroid R A M₁) (L₂ : LeibnizAlgebroid R A M₂) where
  toLinearMap : M₁ →ₗ[A] M₂
  map_bracket : ∀ x y : M₁,
    toLinearMap (L₁.bracket x y) = L₂.bracket (toLinearMap x) (toLinearMap y)
  map_anchor : ∀ x : M₁, L₂.anchor (toLinearMap x) = L₁.anchor x

/-- The Leibniz-Rinehart kernel of a Leibniz algebroid `L`: the smallest `A`-submodule
containing all squares `[x, x]` that is closed under left and right bracketing with `L`. -/
def leibnizKernel {R A M : Type} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (L : LeibnizAlgebroid R A M) : Submodule A M :=
  sInf { I : Submodule A M |
    (∀ x : M, L.bracket x x ∈ I) ∧
    (∀ u ∈ I, ∀ y : M, L.bracket u y ∈ I) ∧
    (∀ y : M, ∀ u ∈ I, L.bracket y u ∈ I) }

/-- Main theorem for MO-489575: functorial Liezation of Leibniz algebroids with its
universal property, anchor vanishing and automatic Lie-algebroid identities, recovery of
the classical Leibniz algebra quotient when `A = R`, and an explicit witness of the
algebroid obstruction over `(ℤ, ℤ × ℤ)`. -/
theorem main :
    (∀ (R A M : Type) [CommRing R] [CommRing A] [Algebra R A]
        [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
        (L : LeibnizAlgebroid R A M),
      ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module R Q) (_ : Module A Q)
        (_ : IsScalarTower R A Q) (L_Lie : LieAlgebroid R A Q)
        (π : LeibnizAlgebroidHom L L_Lie.toLeibnizAlgebroid),
        Function.Surjective π.toLinearMap ∧
        LinearMap.ker π.toLinearMap = leibnizKernel L ∧
        ∀ (N : Type) [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
          (L' : LieAlgebroid R A N) (φ : LeibnizAlgebroidHom L L'.toLeibnizAlgebroid),
          ∃! ψ : LeibnizAlgebroidHom L_Lie.toLeibnizAlgebroid L'.toLeibnizAlgebroid,
            ∀ x : M, ψ.toLinearMap (π.toLinearMap x) = φ.toLinearMap x) ∧
    (∀ (R A M : Type) [CommRing R] [CommRing A] [Algebra R A]
        [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
        (L : LeibnizAlgebroid R A M),
      ∀ u ∈ leibnizKernel L, L.anchor u = 0) ∧
    (∀ (R A M : Type) [CommRing R] [CommRing A] [Algebra R A]
        [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
        (L' : LieAlgebroid R A M),
      leibnizKernel L'.toLeibnizAlgebroid = ⊥ ∧
      (∀ x y : M, L'.bracket x y = -L'.bracket y x) ∧
      (∀ (a : A) (x y : M),
        L'.bracket (a • x) y = a • L'.bracket x y - (L'.anchor y a) • x)) ∧
    (∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
        (L : LeibnizAlgebroid R R M),
      leibnizKernel L = Submodule.span R (Set.range fun x : M => L.bracket x x) ∧
      ∀ u ∈ leibnizKernel L, ∀ y : M, L.bracket u y = 0) ∧
    (∃ (M : Type) (_ : AddCommGroup M) (_ : Module (ℤ × ℤ) M)
        (L : LeibnizAlgebroid ℤ (ℤ × ℤ) M) (x y : M) (a : ℤ × ℤ),
      a • L.bracket x x ∉ Submodule.span ℤ (Set.range fun u : M => L.bracket u u) ∧
      L.bracket (a • L.bracket x x) y ≠ 0) := by
  sorry

end OMA.S_mo_489575
