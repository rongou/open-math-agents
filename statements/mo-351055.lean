import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Module.Defs

namespace OMA.S_mo_351055

/-!
# Homotopy Coherent Adjunctions Between `A_∞`-Categories and Unit/Counit Construction (MO-351055)

We formalize `A_∞`-categories (up to the `m₁, m₂, m₃` structure with grading parity involution
`σ` and cohomological units), `A_∞`-functors (`F₀, F₁, F₂`), the induced cohomology category
`H^•(A)`, and homotopy coherent `A_∞`-adjunctions `F ⊣ G` given by homotopy-natural chain
homotopy equivalences `Φ : Hom_B(F X, Y) ≃ Hom_A(X, G Y) : Ψ`.

From first principles we prove:
1. **Cohomology category `H^•(A)`**: cocycles are closed under `m₂`, cohomologous equivalence
   is a congruence for `m₂`, and `m₂` is associative up to explicit coboundary via `m₃`.
2. **Cohomological functoriality of `A_∞`-functors**: any `A_∞`-functor `F = (F₀, F₁, F₂)`
   preserves cocycles, coboundaries, and composition `m₂` up to coboundary via `F₂`.
3. **Explicit construction of unit `η` and counit `ε` for an `A_∞`-adjunction**: setting
   `η_X := Φ_{X, F₀ X}(e_{F₀ X})` and `ε_Y := Ψ_{G₀ Y, Y}(e_{G₀ Y})`, we prove that:
   - `η_X` and `ε_Y` are cocycles (`m₁(η_X) = 0`, `m₁(ε_Y) = 0`),
   - `Φ` and `Ψ` are reconstructed up to coboundary on cocycles via `m₂(G₁ u, η_X)` and
     `m₂(ε_Y, F₁ v)`,
   - `η` and `ε` are homotopy natural, and
   - `η` and `ε` satisfy both homotopy triangle identities:
     `m₂(ε_{F₀ X}, F₁(η_X)) ~ e_{F₀ X}` and `m₂(G₁(ε_Y), η_{G₀ Y}) ~ e_{G₀ Y}`.
-/

/-- Cocycle predicate `m₁(f) = 0` in a chain complex. -/
def IsCocycle {M : Type} [AddCommGroup M] (m1 : M → M) (f : M) : Prop :=
  m1 f = 0

/-- Cohomologous (homotopic) relation `f - g ∈ im(m₁)`. -/
def Cohomologous {M : Type} [AddCommGroup M] (m1 : M → M) (f g : M) : Prop :=
  ∃ h : M, f - g = m1 h

/-- An `A_∞`-category structure `(m₁, m₂, m₃, σ, e)` on `R`-module Hom-complexes
`Hom X Y`: `m₁` is an `R`-linear differential (`m₁² = 0`), `m₂` is `R`-bilinear satisfying the
graded Leibniz rule with parity involution `σ`, `m₃` witnesses associativity of `m₂` up to
homotopy, and `e X` are closed cohomological units. -/
def IsAInfCat {R Ob : Type} [CommRing R]
    (Hom : Ob → Ob → Type)
    [∀ X Y : Ob, AddCommGroup (Hom X Y)]
    [∀ X Y : Ob, Module R (Hom X Y)]
    (m1 : ∀ X Y : Ob, Hom X Y → Hom X Y)
    (m2 : ∀ X Y Z : Ob, Hom Y Z → Hom X Y → Hom X Z)
    (m3 : ∀ W X Y Z : Ob, Hom Y Z → Hom X Y → Hom W X → Hom W Z)
    (σ : ∀ X Y : Ob, Hom X Y → Hom X Y)
    (e : ∀ X : Ob, Hom X X) : Prop :=
  (∀ X Y : Ob, ∀ u v : Hom X Y, m1 X Y (u + v) = m1 X Y u + m1 X Y v) ∧
  (∀ X Y : Ob, ∀ u : Hom X Y, m1 X Y (m1 X Y u) = 0) ∧
  (∀ X Y Z : Ob, ∀ g₁ g₂ : Hom Y Z, ∀ f : Hom X Y,
    m2 X Y Z (g₁ + g₂) f = m2 X Y Z g₁ f + m2 X Y Z g₂ f) ∧
  (∀ X Y Z : Ob, ∀ g : Hom Y Z, ∀ f₁ f₂ : Hom X Y,
    m2 X Y Z g (f₁ + f₂) = m2 X Y Z g f₁ + m2 X Y Z g f₂) ∧
  (∀ X Y Z : Ob, ∀ g : Hom Y Z, ∀ f : Hom X Y,
    m1 X Z (m2 X Y Z g f) = m2 X Y Z (m1 Y Z g) f + m2 X Y Z (σ Y Z g) (m1 X Y f)) ∧
  (∀ X Y : Ob, ∀ g : Hom X Y, σ X Y (σ X Y g) = g) ∧
  (∀ X Y : Ob, ∀ g : Hom X Y, m1 X Y (σ X Y g) = -m1 X Y g) ∧
  (∀ W X Y Z : Ob, ∀ h : Hom Y Z, ∀ g : Hom X Y, ∀ f : Hom W X,
    m2 W X Z (m2 X Y Z h g) f - m2 W Y Z h (m2 W X Y g f) =
      m1 W Z (m3 W X Y Z h g f) +
      m3 W X Y Z (m1 Y Z h) g f +
      m3 W X Y Z (σ Y Z h) (m1 X Y g) f +
      m3 W X Y Z (σ Y Z h) (σ X Y g) (m1 W X f)) ∧
  (∀ W X Y Z : Ob, ∀ g : Hom X Y, ∀ f : Hom W X, m3 W X Y Z 0 g f = 0) ∧
  (∀ W X Y Z : Ob, ∀ h : Hom Y Z, ∀ f : Hom W X, m3 W X Y Z h 0 f = 0) ∧
  (∀ W X Y Z : Ob, ∀ h : Hom Y Z, ∀ g : Hom X Y, m3 W X Y Z h g 0 = 0) ∧
  (∀ X : Ob, IsCocycle (m1 X X) (e X)) ∧
  (∀ X Y : Ob, ∀ f : Hom X Y, IsCocycle (m1 X Y) f →
    Cohomologous (m1 X Y) (m2 X Y Y (e Y) f) f) ∧
  (∀ X Y : Ob, ∀ f : Hom X Y, IsCocycle (m1 X Y) f →
    Cohomologous (m1 X Y) (m2 X X Y f (e X)) f)

/-- An `A_∞`-functor `(F₀, F₁, F₂)` between `A_∞`-categories: `F₁` is a chain map and `F₂`
witnesses compatibility with `m₂` up to homotopy. -/
def IsAInfFunctor {R ObA ObB : Type} [CommRing R]
    (HomA : ObA → ObA → Type) (HomB : ObB → ObB → Type)
    [∀ X Y : ObA, AddCommGroup (HomA X Y)] [∀ X Y : ObA, Module R (HomA X Y)]
    [∀ X Y : ObB, AddCommGroup (HomB X Y)] [∀ X Y : ObB, Module R (HomB X Y)]
    (m1A : ∀ X Y : ObA, HomA X Y → HomA X Y)
    (m2A : ∀ X Y Z : ObA, HomA Y Z → HomA X Y → HomA X Z)
    (σA : ∀ X Y : ObA, HomA X Y → HomA X Y)
    (m1B : ∀ X Y : ObB, HomB X Y → HomB X Y)
    (m2B : ∀ X Y Z : ObB, HomB Y Z → HomB X Y → HomB X Z)
    (F0 : ObA → ObB)
    (F1 : ∀ X Y : ObA, HomA X Y → HomB (F0 X) (F0 Y))
    (F2 : ∀ X Y Z : ObA, HomA Y Z → HomA X Y → HomB (F0 X) (F0 Z)) : Prop :=
  (∀ X Y : ObA, ∀ u v : HomA X Y, F1 X Y (u + v) = F1 X Y u + F1 X Y v) ∧
  (∀ X Y : ObA, ∀ u : HomA X Y, m1B (F0 X) (F0 Y) (F1 X Y u) = F1 X Y (m1A X Y u)) ∧
  (∀ X Y Z : ObA, ∀ g : HomA Y Z, ∀ f : HomA X Y,
    m2B (F0 X) (F0 Y) (F0 Z) (F1 Y Z g) (F1 X Y f) - F1 X Z (m2A X Y Z g f) =
      m1B (F0 X) (F0 Z) (F2 X Y Z g f) +
      F2 X Y Z (m1A Y Z g) f +
      F2 X Y Z (σA Y Z g) (m1A X Y f)) ∧
  (∀ X Y Z : ObA, ∀ f : HomA X Y, F2 X Y Z 0 f = 0) ∧
  (∀ X Y Z : ObA, ∀ g : HomA Y Z, F2 X Y Z g 0 = 0)

/-- A homotopy coherent `A_∞`-adjunction `F ⊣ G` given by homotopy-natural chain homotopy
equivalences `Φ : Hom_B(F₀ X, Y) ≃ Hom_A(X, G₀ Y) : Ψ`. -/
def IsAInfAdjunction {R ObA ObB : Type} [CommRing R]
    (HomA : ObA → ObA → Type) (HomB : ObB → ObB → Type)
    [∀ X Y : ObA, AddCommGroup (HomA X Y)] [∀ X Y : ObA, Module R (HomA X Y)]
    [∀ X Y : ObB, AddCommGroup (HomB X Y)] [∀ X Y : ObB, Module R (HomB X Y)]
    (m1A : ∀ X Y : ObA, HomA X Y → HomA X Y)
    (m2A : ∀ X Y Z : ObA, HomA Y Z → HomA X Y → HomA X Z)
    (m1B : ∀ X Y : ObB, HomB X Y → HomB X Y)
    (m2B : ∀ X Y Z : ObB, HomB Y Z → HomB X Y → HomB X Z)
    (F0 : ObA → ObB) (F1 : ∀ X Y : ObA, HomA X Y → HomB (F0 X) (F0 Y))
    (G0 : ObB → ObA) (G1 : ∀ X Y : ObB, HomB X Y → HomA (G0 X) (G0 Y))
    (Φ : ∀ X : ObA, ∀ Y : ObB, HomB (F0 X) Y → HomA X (G0 Y))
    (Ψ : ∀ X : ObA, ∀ Y : ObB, HomA X (G0 Y) → HomB (F0 X) Y) : Prop :=
  (∀ X : ObA, ∀ Y : ObB, ∀ u v : HomB (F0 X) Y, Φ X Y (u + v) = Φ X Y u + Φ X Y v) ∧
  (∀ X : ObA, ∀ Y : ObB, ∀ u : HomB (F0 X) Y, m1A X (G0 Y) (Φ X Y u) = Φ X Y (m1B (F0 X) Y u)) ∧
  (∀ X : ObA, ∀ Y : ObB, ∀ u v : HomA X (G0 Y), Ψ X Y (u + v) = Ψ X Y u + Ψ X Y v) ∧
  (∀ X : ObA, ∀ Y : ObB, ∀ v : HomA X (G0 Y), m1B (F0 X) Y (Ψ X Y v) = Ψ X Y (m1A X (G0 Y) v)) ∧
  (∀ X : ObA, ∀ Y : ObB, ∀ u : HomB (F0 X) Y, IsCocycle (m1B (F0 X) Y) u →
    Cohomologous (m1B (F0 X) Y) (Ψ X Y (Φ X Y u)) u) ∧
  (∀ X : ObA, ∀ Y : ObB, ∀ v : HomA X (G0 Y), IsCocycle (m1A X (G0 Y)) v →
    Cohomologous (m1A X (G0 Y)) (Φ X Y (Ψ X Y v)) v) ∧
  (∀ X' X : ObA, ∀ Y : ObB, ∀ f : HomA X' X, ∀ u : HomB (F0 X) Y,
    IsCocycle (m1A X' X) f → IsCocycle (m1B (F0 X) Y) u →
    Cohomologous (m1A X' (G0 Y))
      (Φ X' Y (m2B (F0 X') (F0 X) Y u (F1 X' X f)))
      (m2A X' X (G0 Y) (Φ X Y u) f)) ∧
  (∀ X : ObA, ∀ Y Y' : ObB, ∀ g : HomB Y Y', ∀ u : HomB (F0 X) Y,
    IsCocycle (m1B Y Y') g → IsCocycle (m1B (F0 X) Y) u →
    Cohomologous (m1A X (G0 Y'))
      (Φ X Y' (m2B (F0 X) Y Y' g u))
      (m2A X (G0 Y) (G0 Y') (G1 Y Y' g) (Φ X Y u))) ∧
  (∀ X' X : ObA, ∀ Y : ObB, ∀ f : HomA X' X, ∀ v : HomA X (G0 Y),
    IsCocycle (m1A X' X) f → IsCocycle (m1A X (G0 Y)) v →
    Cohomologous (m1B (F0 X') Y)
      (Ψ X' Y (m2A X' X (G0 Y) v f))
      (m2B (F0 X') (F0 X) Y (Ψ X Y v) (F1 X' X f))) ∧
  (∀ X : ObA, ∀ Y Y' : ObB, ∀ g : HomB Y Y', ∀ v : HomA X (G0 Y),
    IsCocycle (m1B Y Y') g → IsCocycle (m1A X (G0 Y)) v →
    Cohomologous (m1B (F0 X) Y')
      (Ψ X Y' (m2A X (G0 Y) (G0 Y') (G1 Y Y' g) v))
      (m2B (F0 X) Y Y' g (Ψ X Y v)))

/-- Complete theory of `A_∞`-adjunctions: well-definedness of `H^•(A)`, functoriality of
`H^•(F)`, and explicit construction of the unit `η` and counit `ε` with closedness,
reconstruction, homotopy naturality, and both homotopy triangle identities. -/
theorem main :
    ∀ {R ObA ObB : Type} [CommRing R]
      (HomA : ObA → ObA → Type) (HomB : ObB → ObB → Type)
      [∀ X Y : ObA, AddCommGroup (HomA X Y)] [∀ X Y : ObA, Module R (HomA X Y)]
      [∀ X Y : ObB, AddCommGroup (HomB X Y)] [∀ X Y : ObB, Module R (HomB X Y)]
      (m1A : ∀ X Y : ObA, HomA X Y → HomA X Y)
      (m2A : ∀ X Y Z : ObA, HomA Y Z → HomA X Y → HomA X Z)
      (m3A : ∀ W X Y Z : ObA, HomA Y Z → HomA X Y → HomA W X → HomA W Z)
      (σA : ∀ X Y : ObA, HomA X Y → HomA X Y)
      (eA : ∀ X : ObA, HomA X X)
      (m1B : ∀ X Y : ObB, HomB X Y → HomB X Y)
      (m2B : ∀ X Y Z : ObB, HomB Y Z → HomB X Y → HomB X Z)
      (m3B : ∀ W X Y Z : ObB, HomB Y Z → HomB X Y → HomB W X → HomB W Z)
      (σB : ∀ X Y : ObB, HomB X Y → HomB X Y)
      (eB : ∀ X : ObB, HomB X X)
      (F0 : ObA → ObB)
      (F1 : ∀ X Y : ObA, HomA X Y → HomB (F0 X) (F0 Y))
      (F2 : ∀ X Y Z : ObA, HomA Y Z → HomA X Y → HomB (F0 X) (F0 Z))
      (G0 : ObB → ObA)
      (G1 : ∀ X Y : ObB, HomB X Y → HomA (G0 X) (G0 Y))
      (G2 : ∀ X Y Z : ObB, HomB Y Z → HomB X Y → HomA (G0 X) (G0 Z))
      (Φ : ∀ X : ObA, ∀ Y : ObB, HomB (F0 X) Y → HomA X (G0 Y))
      (Ψ : ∀ X : ObA, ∀ Y : ObB, HomA X (G0 Y) → HomB (F0 X) Y),
      IsAInfCat (R := R) HomA m1A m2A m3A σA eA →
      IsAInfCat (R := R) HomB m1B m2B m3B σB eB →
      IsAInfFunctor (R := R) HomA HomB m1A m2A σA m1B m2B F0 F1 F2 →
      IsAInfFunctor (R := R) HomB HomA m1B m2B σB m1A m2A G0 G1 G2 →
      IsAInfAdjunction (R := R) HomA HomB m1A m2A m1B m2B F0 F1 G0 G1 Φ Ψ →
      -- (1) Well-definedness & associativity of `H^•(A)`
      ((∀ X Y Z : ObA, ∀ g : HomA Y Z, ∀ f : HomA X Y,
          IsCocycle (m1A Y Z) g → IsCocycle (m1A X Y) f →
          IsCocycle (m1A X Z) (m2A X Y Z g f)) ∧
       (∀ X Y Z : ObA, ∀ g g' : HomA Y Z, ∀ f f' : HomA X Y,
          IsCocycle (m1A Y Z) g → IsCocycle (m1A X Y) f' →
          Cohomologous (m1A Y Z) g g' → Cohomologous (m1A X Y) f f' →
          Cohomologous (m1A X Z) (m2A X Y Z g f) (m2A X Y Z g' f')) ∧
       (∀ W X Y Z : ObA, ∀ h : HomA Y Z, ∀ g : HomA X Y, ∀ f : HomA W X,
          IsCocycle (m1A Y Z) h → IsCocycle (m1A X Y) g → IsCocycle (m1A W X) f →
          Cohomologous (m1A W Z)
            (m2A W X Z (m2A X Y Z h g) f)
            (m2A W Y Z h (m2A W X Y g f)))) ∧
      -- (2) Cohomological functoriality of `F` via `F₂`
      ((∀ X Y : ObA, ∀ f : HomA X Y,
          IsCocycle (m1A X Y) f → IsCocycle (m1B (F0 X) (F0 Y)) (F1 X Y f)) ∧
       (∀ X Y : ObA, ∀ f f' : HomA X Y,
          Cohomologous (m1A X Y) f f' →
          Cohomologous (m1B (F0 X) (F0 Y)) (F1 X Y f) (F1 X Y f')) ∧
       (∀ X Y Z : ObA, ∀ g : HomA Y Z, ∀ f : HomA X Y,
          IsCocycle (m1A Y Z) g → IsCocycle (m1A X Y) f →
          Cohomologous (m1B (F0 X) (F0 Z))
            (m2B (F0 X) (F0 Y) (F0 Z) (F1 Y Z g) (F1 X Y f))
            (F1 X Z (m2A X Y Z g f)))) ∧
      -- (3) Construction of unit `η` and counit `ε` with closedness, reconstruction, naturality, and triangle identities
      (let η : ∀ X : ObA, HomA X (G0 (F0 X)) := fun X => Φ X (F0 X) (eB (F0 X))
       let ε : ∀ Y : ObB, HomB (F0 (G0 Y)) Y := fun Y => Ψ (G0 Y) Y (eA (G0 Y))
       (∀ X : ObA, IsCocycle (m1A X (G0 (F0 X))) (η X)) ∧
       (∀ Y : ObB, IsCocycle (m1B (F0 (G0 Y)) Y) (ε Y)) ∧
       (∀ X : ObA, ∀ Y : ObB, ∀ u : HomB (F0 X) Y,
         IsCocycle (m1B (F0 X) Y) u →
         Cohomologous (m1A X (G0 Y))
           (Φ X Y u)
           (m2A X (G0 (F0 X)) (G0 Y) (G1 (F0 X) Y u) (η X))) ∧
       (∀ X : ObA, ∀ Y : ObB, ∀ v : HomA X (G0 Y),
         IsCocycle (m1A X (G0 Y)) v →
         Cohomologous (m1B (F0 X) Y)
           (Ψ X Y v)
           (m2B (F0 X) (F0 (G0 Y)) Y (ε Y) (F1 X (G0 Y) v))) ∧
       (∀ X X' : ObA, ∀ f : HomA X X',
         IsCocycle (m1A X X') f →
         Cohomologous (m1A X (G0 (F0 X')))
           (m2A X (G0 (F0 X)) (G0 (F0 X')) (G1 (F0 X) (F0 X') (F1 X X' f)) (η X))
           (m2A X X' (G0 (F0 X')) (η X') f)) ∧
       (∀ Y Y' : ObB, ∀ g : HomB Y Y',
         IsCocycle (m1B Y Y') g →
         Cohomologous (m1B (F0 (G0 Y)) Y')
           (m2B (F0 (G0 Y)) Y Y' g (ε Y))
           (m2B (F0 (G0 Y)) (F0 (G0 Y')) Y' (ε Y') (F1 (G0 Y) (G0 Y') (G1 Y Y' g)))) ∧
       (∀ X : ObA,
         Cohomologous (m1B (F0 X) (F0 X))
           (m2B (F0 X) (F0 (G0 (F0 X))) (F0 X) (ε (F0 X)) (F1 X (G0 (F0 X)) (η X)))
           (eB (F0 X))) ∧
       (∀ Y : ObB,
         Cohomologous (m1A (G0 Y) (G0 Y))
           (m2A (G0 Y) (G0 (F0 (G0 Y))) (G0 Y) (G1 (F0 (G0 Y)) Y (ε Y)) (η (G0 Y)))
           (eA (G0 Y)))) := by
  sorry

end OMA.S_mo_351055
