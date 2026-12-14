import Mathlib

/-!
# Why the dual selects tensor-compatible paths
https://mathoverflow.net/questions/294743

We work at the fibre x, starting at the identification with Hom(e_b,e_x)
accepted in the question. Use bases of the two fibres of each object. One
may keep separate labelled copies of tensor expressions with product bases
and all intertwiners between copies. Thus no compatibility of independently
chosen bases on isomorphic objects is needed. The unit uses the basis 1.
No bound on the number of objects or their ranks is imposed.

The star of a pro-vector space is the ind-dual: finite linear combinations
of matrix entries, identified when equal on every natural family. Indeed a
functional at a finite stage extends from the image to the finite product
of matrix spaces, and any finite combination factors through such a stage.
The two structure equations for this dual are the transposes of the
counit (unit component) and coproduct (component on a tensor product).
The result computes both linear and algebra maps out of this same dual,
including points over arbitrary commutative test algebras.
-/

namespace OMA.S_mo_294743
open Finsupp
noncomputable section

variable (K : Type*) [Field K]

/-- Matrix data of the two fibre functors. No category laws are needed. -/
structure Fibres where
  Obj : Type*
  dim : Obj → ℕ
  Arrow : Obj → Obj → Type*
  b : ∀ {X Y}, Arrow X Y → Matrix (Fin (dim Y)) (Fin (dim X)) K
  x : ∀ {X Y}, Arrow X Y → Matrix (Fin (dim Y)) (Fin (dim X)) K
  unit : Obj
  rankOne : dim unit = 1
  tensor : Obj → Obj → Obj
  pair : ∀ X Y, (Fin (dim X) × Fin (dim Y)) ≃ Fin (dim (tensor X Y))

variable {K} (D : Fibres K)

namespace Fibres

abbrev Entry := Σ X : D.Obj, Fin (D.dim X) × Fin (D.dim X)

def u : D.Entry :=
  let i : Fin (D.dim D.unit) := ⟨0, by rw [D.rankOne]; decide⟩
  ⟨D.unit, i, i⟩

def prodEntry (i j : D.Entry) : D.Entry :=
  ⟨D.tensor i.1 j.1, D.pair _ _ (i.2.1, j.2.1), D.pair _ _ (i.2.2, j.2.2)⟩

/-- The (i,j) entry of x(f) T_X - T_Y b(f), as a linear form in T. -/
def rel {X Y : D.Obj} (f : D.Arrow X Y) (i : Fin (D.dim Y)) (j : Fin (D.dim X)) :
    D.Entry →₀ K :=
  (∑ k, single (⟨X, k, j⟩ : D.Entry) (D.x f i k)) -
    ∑ k, single (⟨Y, i, k⟩ : D.Entry) (D.b f k j)

variable {R : Type*} [CommRing R] [Algebra K R]

def NaturalFamily (T : D.Entry → R) : Prop :=
  ∀ {X Y} (f : D.Arrow X Y) i j, linearCombination K T (D.rel f i j) = 0

/-- The two composites around the naturality square, in the chosen bases. -/
def Commutes (T : D.Entry → R) : Prop :=
  ∀ {X Y} (f : D.Arrow X Y) (i : Fin (D.dim Y)) (j : Fin (D.dim X)),
    (∑ k, algebraMap K R (D.x f i k) * T ⟨X, k, j⟩) =
      ∑ k, T ⟨Y, i, k⟩ * algebraMap K R (D.b f k j)

def TensorCompatible (T : D.Entry → R) : Prop :=
  T D.u = 1 ∧ ∀ i j, T (D.prodEntry i j) = T i * T j

variable {P : Type*} [CommRing P] [Algebra K P]

/-- Presentation of the restricted dual with its transposed structure maps. -/
structure DualData (c : D.Entry → P) : Prop where
  finiteExpansion : Function.Surjective (linearCombination K c)
  equalOnFamilies : ∀ v, linearCombination K c v = 0 ↔
    ∀ T : D.Entry → K, D.NaturalFamily T → linearCombination K T v = 0
  counit : c D.u = 1
  coproduct : ∀ i j, c (D.prodEntry i j) = c i * c j

end Fibres
variable {P : Type*} [CommRing P] [Algebra K P]

theorem main :
    ∀ (c : D.Entry → P), D.DualData c → ∀ (R : Type*) [CommRing R] [Algebra K R],
    (∀ T : D.Entry → R, D.Commutes T ↔
      ∃! l : P →ₗ[K] R, ∀ i, l (c i) = T i) ∧
    (∀ T : D.Entry → R, D.Commutes T ∧ D.TensorCompatible T ↔
      ∃! χ : P →ₐ[K] R, ∀ i, χ (c i) = T i) := by
  sorry

end
end OMA.S_mo_294743
