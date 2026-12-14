import Mathlib

/-!
# A model structure on the category of dualizing maps

Source: https://mathoverflow.net/questions/77094
Asked by algori.

Does the category of maps from a differential graded module to its commutative
differential graded rational algebra admit a model structure whose weak
equivalences are exactly the squares with both components quasi-isomorphisms?

The object description uses cdga and dg modules without a degree restriction.
We take cdga in its usual differential graded sense, with integer cohomological
grading, differential of degree +1, a unit, and the Koszul signs. The module
has the same grading convention and a unital left action, as in the condition
on am in the square description. The horizontal arrow is a degree-zero chain
map linear over its target algebra. The square description requires a cdga
map g and a compatible rational linear map f. We take f to be a degree-zero
chain map, following algori's clarification in the comments on answer 77098
that f is a map of complexes of vector spaces.

The model category is taken to have all small limits and colimits in the
universe of the coefficient vector spaces. This is the bicomplete convention
for model structures used in the discussion of answer 77098.

Checks used exact rational arithmetic to compare the two sides of graded
commutativity and the Leibniz rule on the basis of the exterior algebra on
x and y of degrees −1 and 1, with dx = 1 and dy = 0. Over the identity of
the degree-zero algebra ℚ, the square from the two-term contractible module
to zero passes the cohomology test. Replacing its differential by zero
fails that test. In Lean, both components of the identity square are
quasi-isomorphisms and both projections preserve composition.

Not stated here: the description of cofibrant objects and the preference for
a model structure with an easier description of them, since those are
follow-up questions about the choice of model structure.
-/

namespace OMA.S_mo_77094

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

universe u

abbrev RationalComplex := CochainComplex (ModuleCat.{u} ℚ) ℤ

def reindex (K : RationalComplex.{u}) {i j : ℤ} (e : i = j) (x : K.X i) : K.X j :=
  cast (congrArg (fun n : ℤ => (K.X n : Type u)) e) x

structure RationalCDGA where
  complex : RationalComplex.{u}
  one : complex.X 0
  mul (i j : ℤ) : complex.X i →ₗ[ℚ] complex.X j →ₗ[ℚ] complex.X (i + j)
  one_mul (i : ℤ) (x : complex.X i) :
    reindex complex (zero_add i) (mul 0 i one x) = x
  mul_one (i : ℤ) (x : complex.X i) :
    reindex complex (add_zero i) (mul i 0 x one) = x
  mul_assoc (i j k : ℤ) (x : complex.X i) (y : complex.X j) (z : complex.X k) :
    reindex complex (add_assoc i j k) (mul (i + j) k (mul i j x y) z) =
      mul i (j + k) x (mul j k y z)
  mul_comm (i j : ℤ) (x : complex.X i) (y : complex.X j) :
    mul i j x y = ((-1 : ℚ) ^ (i * j)) •
      reindex complex (add_comm j i) (mul j i y x)
  d_one : complex.d 0 1 one = 0
  leibniz (i j : ℤ) (x : complex.X i) (y : complex.X j) :
    complex.d (i + j) (i + j + 1) (mul i j x y) =
      reindex complex (by omega)
        (mul (i + 1) j (complex.d i (i + 1) x) y) +
      ((-1 : ℚ) ^ i) • reindex complex (by omega)
        (mul i (j + 1) x (complex.d j (j + 1) y))

structure DualizingMap where
  algebra : RationalCDGA.{u}
  moduleComplex : RationalComplex.{u}
  act (i j : ℤ) :
    algebra.complex.X i →ₗ[ℚ] moduleComplex.X j →ₗ[ℚ] moduleComplex.X (i + j)
  one_act (j : ℤ) (m : moduleComplex.X j) :
    reindex moduleComplex (zero_add j) (act 0 j algebra.one m) = m
  mul_act (i j k : ℤ) (a : algebra.complex.X i) (b : algebra.complex.X j)
      (m : moduleComplex.X k) :
    reindex moduleComplex (add_assoc i j k) (act (i + j) k (algebra.mul i j a b) m) =
      act i (j + k) a (act j k b m)
  leibniz (i j : ℤ) (a : algebra.complex.X i) (m : moduleComplex.X j) :
    moduleComplex.d (i + j) (i + j + 1) (act i j a m) =
      reindex moduleComplex (by omega)
        (act (i + 1) j (algebra.complex.d i (i + 1) a) m) +
      ((-1 : ℚ) ^ i) • reindex moduleComplex (by omega)
        (act i (j + 1) a (moduleComplex.d j (j + 1) m))
  h : moduleComplex ⟶ algebra.complex
  h_act (i j : ℤ) (a : algebra.complex.X i) (m : moduleComplex.X j) :
    h.f (i + j) (act i j a m) = algebra.mul i j a (h.f j m)

structure DualizingMap.Hom (X Y : DualizingMap.{u}) where
  f : X.moduleComplex ⟶ Y.moduleComplex
  g : X.algebra.complex ⟶ Y.algebra.complex
  g_one : g.f 0 X.algebra.one = Y.algebra.one
  g_mul (i j : ℤ) (a : X.algebra.complex.X i) (b : X.algebra.complex.X j) :
    g.f (i + j) (X.algebra.mul i j a b) = Y.algebra.mul i j (g.f i a) (g.f j b)
  f_act (i j : ℤ) (a : X.algebra.complex.X i) (m : X.moduleComplex.X j) :
    f.f (i + j) (X.act i j a m) = Y.act i j (g.f i a) (f.f j m)
  comm : X.h ≫ g = f ≫ Y.h

def DualizingMap.Hom.id (X : DualizingMap.{u}) : X.Hom X where
  f := 𝟙 _
  g := 𝟙 _
  g_one := rfl
  g_mul _ _ _ _ := rfl
  f_act _ _ _ _ := rfl
  comm := by simp

def DualizingMap.Hom.comp {X Y Z : DualizingMap.{u}} (p : X.Hom Y) (q : Y.Hom Z) :
    X.Hom Z where
  f := p.f ≫ q.f
  g := p.g ≫ q.g
  g_one := by
    change q.g.f 0 (p.g.f 0 X.algebra.one) = _
    rw [p.g_one, q.g_one]
  g_mul i j a b := by
    change q.g.f (i + j) (p.g.f (i + j) (X.algebra.mul i j a b)) = _
    rw [p.g_mul, q.g_mul]
    rfl
  f_act i j a m := by
    change q.f.f (i + j) (p.f.f (i + j) (X.act i j a m)) = _
    rw [p.f_act, q.f_act]
    rfl
  comm := by
    rw [← Category.assoc, p.comm, Category.assoc, q.comm, Category.assoc]

instance : Category DualizingMap.{u} where
  Hom := DualizingMap.Hom
  id := DualizingMap.Hom.id
  comp := DualizingMap.Hom.comp
  id_comp p := by cases p; rfl
  comp_id p := by cases p; rfl
  assoc p q r := by cases p; cases q; cases r; rfl

theorem main :
    HasLimitsOfSize.{u, u} DualizingMap.{u} ∧
    HasColimitsOfSize.{u, u} DualizingMap.{u} ∧
    ∃ S : ModelCategory DualizingMap.{u},
      ∀ ⦃X Y : DualizingMap.{u}⦄ (p : X ⟶ Y),
        S.categoryWithWeakEquivalences.weakEquivalences p ↔ QuasiIso p.f ∧ QuasiIso p.g := by
  sorry

end OMA.S_mo_77094
