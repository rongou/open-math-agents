import Mathlib

/-!
# Euler form and tilting modules
Source: https://mathoverflow.net/questions/275512

The question first defines the Euler form for two modules `M, N` by
`f(M,N) := dim(Ext^1(M,N)) - dim(Hom(M,N))`, and then asks, in its own words:
"Is there such a bijection between the tilting modules which preserves the
Euler form?" The bijection mentioned is between the basic tilting modules of
two representation-finite hereditary algebras with the same underlying quiver.

Because the form is defined on ordered pairs of modules, a bijection preserves
it exactly when `f(φ M, φ N) = f(M,N)` for every ordered pair `(M,N)`; the last
conjunct of `main` states this property and its negation. Equality only when
the two arguments coincide, `f(φ T, φ T) = f(T,T)`, is a strictly weaker
property that the question does not state, so it is not the property asked
about. The question's closing guess "I think yes" is the asker's tentative
expectation, not part of the definition of preserving the form.

The answer is no. There is a counterexample on the Dynkin diagram A₃. For the
fork 0 → 1 ← 2 there are basic tilting modules `T, U` (distinct ones) with
Euler form `f(T,U) = 5`, while for the chain 0 → 1 → 2 every ordered pair of
basic tilting modules has Euler form at most 2, in particular none has value
5. Hence no bijection from the fork tilting modules to the chain tilting
modules can preserve the Euler form on all ordered pairs.

The objects below are finite-dimensional representations of those quivers, which
are modules over the corresponding hereditary representation-finite path algebras.
The Ext¹ test is the surjectivity of the map from vertex Hom spaces to arrow Hom
spaces, whose cokernel is Ext¹ and whose kernel is Hom. The tilt criterion is the
usual hereditary criterion of an Ext¹-free sum of as many nonisomorphic
indecomposable summands as there are vertices. The Euler formula is the dimension
of the arrow Hom space minus that of the vertex Hom space, with the sign in the
question. The distinguishing value witnesses the failure of every pairing of
isomorphism classes, regardless of how the summands of a representative are ordered.
The question page has no answer or comments.
-/

namespace OMA.S_mo_275512

open scoped BigOperators

def start (fork : Bool) : Fin 2 → Fin 3 :=
  ![0, if fork then 2 else 1]

def finish (fork : Bool) : Fin 2 → Fin 3 :=
  ![1, if fork then 1 else 2]

abbrev VertexSpace (d : Fin 3 → ℕ) (i : Fin 3) := Fin (d i) → ℂ

structure Rep (fork : Bool) where
  dim : Fin 3 → ℕ
  arrow : (e : Fin 2) → VertexSpace dim (start fork e) →ₗ[ℂ]
    VertexSpace dim (finish fork e)

abbrev VertexHom {fork : Bool} (X Y : Rep fork) :=
  ∀ i : Fin 3, VertexSpace X.dim i →ₗ[ℂ] VertexSpace Y.dim i

abbrev ArrowHom {fork : Bool} (X Y : Rep fork) :=
  ∀ e : Fin 2, VertexSpace X.dim (start fork e) →ₗ[ℂ] VertexSpace Y.dim (finish fork e)

def difference {fork : Bool} (X Y : Rep fork) (f : VertexHom X Y) : ArrowHom X Y :=
  fun e ↦ (Y.arrow e).comp (f (start fork e)) - (f (finish fork e)).comp (X.arrow e)

def IsIso {fork : Bool} (X Y : Rep fork) : Prop :=
  ∃ f : ∀ i : Fin 3, VertexSpace X.dim i ≃ₗ[ℂ] VertexSpace Y.dim i,
    ∀ e (v : VertexSpace X.dim (start fork e)),
      Y.arrow e (f (start fork e) v) = f (finish fork e) (X.arrow e v)

def IsIndecomposable {fork : Bool} (X : Rep fork) : Prop :=
  (∃ i, 0 < X.dim i) ∧
  ∀ f : VertexHom X X, difference X X f = 0 →
    (∀ i, (f i).comp (f i) = f i) →
    (∀ i, f i = 0) ∨ (∀ i, f i = LinearMap.id)

structure BasicTilting (fork : Bool) where
  part : Fin 3 → Rep fork
  indecomposable : ∀ i, IsIndecomposable (part i)
  distinct : ∀ i j, i ≠ j → ¬ IsIso (part i) (part j)
  rigid : ∀ i j, Function.Surjective (difference (part i) (part j))

def euler {fork : Bool} (T U : BasicTilting fork) : ℤ :=
  let t (i : Fin 3) : ℤ := ∑ j : Fin 3, (T.part j).dim i
  let u (i : Fin 3) : ℤ := ∑ j : Fin 3, (U.part j).dim i
  (∑ e : Fin 2, t (start fork e) * u (finish fork e)) -
    ∑ i : Fin 3, t i * u i

theorem main :
    (∃ T U : BasicTilting true, euler T U = 5) ∧
      (∀ T U : BasicTilting false, euler T U ≠ 5) ∧
      ¬ ∃ φ : BasicTilting true → BasicTilting false,
          Function.Bijective φ ∧
            ∀ T U, euler (φ T) (φ U) = euler T U := by
  sorry

end OMA.S_mo_275512
