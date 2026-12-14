import Mathlib.Analysis.Complex.Convex
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic

/-!
# Maximal tori in the automorphism group of a smooth affine threefold need not be conjugate

Source: https://mathoverflow.net/questions/464499
Credit: @agi2029

The question: for a smooth complex quasiprojective variety `X`, a torus in `Aut(X)` is a
faithful algebraic action of `T = (ℂ*)^m`, and it is maximal if it cannot be extended to a
faithful action of `(ℂ*)^(m+1)`. Are two maximal tori always conjugate, that is, is there an
automorphism `γ` of `X` and an isomorphism `ρ : T₁ → T₂` with `γ ∘ α₁(t) ∘ γ⁻¹ = α₂(ρ t)`?
The asker is especially interested in affine `X`.

Answer: no. The statement below gives an affine counterexample, the threefold `X = D × 𝔸¹`
with `D = {xy = z(z - 1)}` (Danielewski 1989; Kraft and Zaidenberg, arXiv:2403.12489,
Example 8.14(1)). It carries two faithful algebraic actions of `(ℂ*)²` that are both maximal
and not conjugate.

How the objects are written down.
* `X` is `Cylinder 1`: the points `(x, y, z, w)` of `ℂ⁴` with `x * y = z * (z - 1)`. The
  statement also proves that `X` is the zero set of `hypersurfacePolynomial`, that it is
  irreducible (nonempty, and a product of two polynomials vanishes on `X` only if one factor
  does), and that it is smooth (a partial derivative of the equation is nonzero at each point).
* A regular map between such sets is the restriction of four polynomials in `x, y, z, w`
  (`PolyMap`). An automorphism of `X` is a bijection that is regular in both directions.
* An action of the 2-torus `ℂˣ × ℂˣ` is a group homomorphism into the permutations of `X`.
  It is faithful when injective, and algebraic when each coordinate of `A t p` is one fixed
  polynomial in `t₁, t₁⁻¹, t₂, t₂⁻¹, x, y, z, w` (`PolynomialFamily torusCoords`); these are
  the coordinate functions of `(ℂ*)² × X`. The 3-torus uses `largerCoords` in the same way.
* `IsMaximal A`: there is no injective group homomorphism `i` from the 2-torus to the 3-torus
  together with a faithful algebraic action `B` of the 3-torus such that `B ∘ i = A`. Any
  group homomorphism `i` is allowed, not only algebraic ones, so this is at least as strong
  as maximality in the question.
* `IsConjugate A B`: an automorphism `f` of `X` and a group isomorphism `r` of the 2-torus with
  `f (A t p) = B (r t) (f p)`. Any group isomorphism `r` is allowed, so `¬ IsConjugate A B`
  is at least as strong as non-conjugacy in the question.
-/

namespace OMA.S_mo_464499

abbrev Ambient := ℂ × ℂ × ℂ × ℂ

def F (n : ℕ) (p : Ambient) : Prop :=
  p.1 ^ n * p.2.1 = p.2.2.1 * (p.2.2.1 - 1)

abbrev Cylinder (n : ℕ) := {p : Ambient // F n p}

abbrev Torus := ℂˣ × ℂˣ

abbrev Poly4 := MvPolynomial (Fin 4) ℂ

def coords (p : Ambient) : Fin 4 → ℂ := ![p.1, p.2.1, p.2.2.1, p.2.2.2]

def PolyMap {n m : ℕ} (f : Cylinder n → Cylinder m) : Prop :=
  ∃ P : Fin 4 → Poly4, ∀ p i, coords (f p).1 i = MvPolynomial.eval (coords p.1) (P i)

abbrev LargerTorus := ℂˣ × Torus

def torusCoords (t : Torus) : Fin 4 → ℂ :=
  ![(t.1 : ℂ), (↑(t.1⁻¹) : ℂ), (t.2 : ℂ), (↑(t.2⁻¹) : ℂ)]

def largerCoords (t : LargerTorus) : Fin 6 → ℂ :=
  ![(t.1 : ℂ), (↑(t.1⁻¹) : ℂ), (t.2.1 : ℂ), (↑(t.2.1⁻¹) : ℂ),
    (t.2.2 : ℂ), (↑(t.2.2⁻¹) : ℂ)]

def PolynomialFamily {G I : Type} {n m : ℕ}
    (ι : G → I → ℂ) (A : G → Cylinder n → Cylinder m) : Prop :=
  ∃ P : Fin 4 → MvPolynomial (I ⊕ Fin 4) ℂ, ∀ t p i,
    coords (A t p).1 i = MvPolynomial.eval (Sum.elim (ι t) (coords p.1)) (P i)

def IsMaximal (A : Torus →* Equiv.Perm (Cylinder 1)) : Prop :=
  ¬ ∃ (i : Torus →* LargerTorus) (B : LargerTorus →* Equiv.Perm (Cylinder 1)),
    Function.Injective i ∧ Function.Injective B ∧
    PolynomialFamily largerCoords (fun s => B s) ∧ B.comp i = A

def IsConjugate (A B : Torus →* Equiv.Perm (Cylinder 1)) : Prop :=
  ∃ (f : Equiv.Perm (Cylinder 1)) (r : Torus ≃* Torus),
    PolyMap f ∧ PolyMap f.symm ∧ ∀ t p, f (A t p) = B (r t) (f p)

open MvPolynomial in
noncomputable def hypersurfacePolynomial : Poly4 :=
  X 0 * X 1 - X 2 * (X 2 - 1)

open MvPolynomial in
def smoothEquation (p : Cylinder 1) : Prop :=
  ∃ i : Fin 4, eval (coords p.1) (pderiv i hypersurfacePolynomial) ≠ 0

open MvPolynomial in
def irreducibleCylinderOne : Prop :=
  Nonempty (Cylinder 1) ∧ ∀ P Q : Poly4,
    (∀ p : Cylinder 1, eval (coords p.1) P * eval (coords p.1) Q = 0) →
    (∀ p : Cylinder 1, eval (coords p.1) P = 0) ∨ (∀ p : Cylinder 1, eval (coords p.1) Q = 0)

theorem main :
    (∀ p : Ambient, F 1 p ↔ MvPolynomial.eval (coords p) hypersurfacePolynomial = 0) ∧
    irreducibleCylinderOne ∧ (∀ p : Cylinder 1, smoothEquation p) ∧
    ∃ (A B : Torus →* Equiv.Perm (Cylinder 1)),
      Function.Injective A ∧ Function.Injective B ∧
      PolynomialFamily torusCoords (fun t => A t) ∧
      PolynomialFamily torusCoords (fun t => B t) ∧
      IsMaximal A ∧ IsMaximal B ∧ ¬ IsConjugate A B := by sorry

end OMA.S_mo_464499
