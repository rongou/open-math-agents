import Mathlib

namespace OMA.S_mo_298140

open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)

universe u

/-- The character group of a split torus of rank `n`, written multiplicatively. -/
abbrev CharacterLattice (n : ℕ) := Multiplicative (Fin n → ℤ)

abbrev TorusRing (k : Type u) [Semiring k] (n : ℕ) := MonoidAlgebra k (CharacterLattice n)

/-- The characters extending to a normal affine toric variety. -/
def IsToricMonoid {n : ℕ} (S : Submonoid (CharacterLattice n)) : Prop :=
  S.FG ∧ Subgroup.closure (S : Set (CharacterLattice n)) = ⊤ ∧
    ∀ (m : CharacterLattice n) (j : ℕ), 0 < j → m ^ j ∈ S → m ∈ S

section

variable {k : Type u} [CommRing k]
variable {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]
variable [Algebra k R]

/-- Evaluate a product of affine points. -/
def pairPoints [Algebra k A] [Algebra k B]
    (x : A →ₐ[k] R) (y : B →ₐ[k] R) : (A ⊗[k] B) →ₐ[k] R :=
  Algebra.TensorProduct.lift x y (fun _ _ => Commute.all _ _)

def pointOne [Bialgebra k A] : A →ₐ[k] R :=
  (Algebra.ofId k R).comp (Bialgebra.counitAlgHom k A)

def pointMul [Bialgebra k A] (x y : A →ₐ[k] R) : A →ₐ[k] R :=
  (pairPoints x y).comp (Bialgebra.comulAlgHom k A)

/-- The torus multiplies each monomial by its character. -/
noncomputable def toricAction {n : ℕ} {S : Submonoid (CharacterLattice n)}
    (t : TorusRing k n →ₐ[k] R) (x : MonoidAlgebra k S →ₐ[k] R) :
    MonoidAlgebra k S →ₐ[k] R :=
  let onTorus := (t : TorusRing k n →* R).comp (MonoidAlgebra.of k (CharacterLattice n))
  let onBase := (x : MonoidAlgebra k S →* R).comp (MonoidAlgebra.of k S)
  MonoidAlgebra.lift k R S (onTorus.comp S.subtype * onBase)

end

section

variable {k : Type u} [Field k] {n : ℕ} {S : Submonoid (CharacterLattice n)}
variable {C B : Type u} [CommRing C] [CommRing B] [Algebra k B]
variable [HopfAlgebra k C]
variable [Algebra (MonoidAlgebra k S) B] [IsScalarTower k (MonoidAlgebra k S) B]

/-- The torus and structure group act algebraically on the total space. -/
structure BundleActions where
  torus : B →ₐ[k] TorusRing k n ⊗[k] B
  group : B →ₐ[k] B ⊗[k] C

variable (a : BundleActions (k := k) (n := n) (B := B) (C := C))
variable {R : Type u} [CommRing R] [Algebra k R]

noncomputable def BundleActions.left
    (t : TorusRing k n →ₐ[k] R) (p : B →ₐ[k] R) : B →ₐ[k] R :=
  (pairPoints t p).comp a.torus

def BundleActions.right (p : B →ₐ[k] R) (g : C →ₐ[k] R) : B →ₐ[k] R :=
  (pairPoints p g).comp a.group

noncomputable def bundleProjection (p : B →ₐ[k] R) : MonoidAlgebra k S →ₐ[k] R :=
  p.comp (IsScalarTower.toAlgHom k (MonoidAlgebra k S) B)

/-- Action and torsor identities, tested on points over every commutative base algebra. -/
def BundleActions.IsToricPrincipal : Prop :=
  Algebra.Smooth (MonoidAlgebra k S) B ∧ Module.FaithfullyFlat (MonoidAlgebra k S) B ∧
  ∀ (R : Type u) [CommRing R] [Algebra k R]
    (t t' : TorusRing k n →ₐ[k] R) (p q : B →ₐ[k] R) (g g' : C →ₐ[k] R),
    a.left pointOne p = p ∧
    a.left (pointMul t t') p = a.left t (a.left t' p) ∧
    a.right p pointOne = p ∧
    a.right p (pointMul g g') = a.right (a.right p g) g' ∧
    a.left t (a.right p g) = a.right (a.left t p) g ∧
    bundleProjection (S := S) (a.left t p) =
      toricAction t (bundleProjection (S := S) p) ∧
    bundleProjection (S := S) (a.right p g) = bundleProjection (S := S) p ∧
    (bundleProjection (S := S) p = bundleProjection (S := S) q →
      ∃! h : C →ₐ[k] R, a.right p h = q)

end

/--
MathOverflow question 298140, asked by Kiu.
https://mathoverflow.net/questions/298140

Every toric principal G-bundle on an affine toric variety over an algebraically
closed field of characteristic zero admits a principal-bundle isomorphism to
the product with G. The isomorphism intertwines the torus action with the
diagonal action through some algebraic group homomorphism from the torus to G.

Conventions

* The opening sentence supplies the base field, the affine algebraic group,
  and the affine toric variety Xσ. The notation Xσ uses the usual normal
  affine toric variety of a cone. Its coordinate ring is the monoid algebra of
  a finitely generated saturated submonoid generating the character lattice.
  The lattice has arbitrary rank, and its monoid may contain units.
* The opening sentence calls P a principal G-bundle. In characteristic zero
  affine algebraic groups are smooth, so G is represented by a smooth
  commutative Hopf algebra. A principal bundle is a smooth faithfully flat
  torsor with a right G-action. Its total space is affine by descent of
  affineness. The unique transporter condition on all algebra-valued points
  expresses the torsor isomorphism P × G ≅ P ×_X P.
* The definition of a toric principal bundle supplies the commuting lift of
  the torus action. The next paragraph asks for an isomorphism over X and
  left multiplication on the G factor. The displayed φ(x) is read as φ(t)
  because φ has domain T and Kiu's comment gives the action (tx, t^n z).
  Group homomorphisms and product isomorphisms are represented by their
  pullbacks on coordinate rings.

Controls. On the affine line with G = Gₘ, weights 2 and −2, and t = 2, I
compared the image of (3, 5) with Kiu's formula and obtained (6, 20) and
(6, 5/4). On the singular toric surface ac = b², the rank-two torus element
(2, 3) sends (4, 6, 9) to (8, 36, 162), with ac and b² both equal to 1296.
In GL₂ I compared the two orders of left multiplication by diag(2, 1)
and right multiplication by a lower unitriangular matrix, starting from an
upper unitriangular matrix. Both orders gave the same matrix.
-/
theorem main :
    ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (n : ℕ) (S : Submonoid (CharacterLattice n))
    (C B : Type u) [CommRing C] [CommRing B] [Algebra k B]
    [HopfAlgebra k C] [Algebra.Smooth k C]
    [Algebra (MonoidAlgebra k S) B] [IsScalarTower k (MonoidAlgebra k S) B]
    (a : BundleActions (k := k) (n := n) (B := B) (C := C)),
    IsToricMonoid S → a.IsToricPrincipal (S := S) →
    ∃ (φ : BialgHom k C (TorusRing k n))
      (e : (MonoidAlgebra k S ⊗[k] C) ≃ₐ[k] B),
      e.toAlgHom.comp includeLeft = IsScalarTower.toAlgHom k (MonoidAlgebra k S) B ∧
      ∀ (R : Type u) [CommRing R] [Algebra k R]
        (t : TorusRing k n →ₐ[k] R) (p : B →ₐ[k] R) (g : C →ₐ[k] R),
        let x := bundleProjection (S := S) p
        let h := (p.comp e.toAlgHom).comp includeRight
        (a.left t p).comp e.toAlgHom =
          pairPoints (toricAction t x) (pointMul (t.comp φ.toAlgHom) h) ∧
        (a.right p g).comp e.toAlgHom =
          pairPoints x (pointMul h g) := by
  sorry

end OMA.S_mo_298140
