import Mathlib

/-!
# The partial order from transformed root monomials

Edward Frenkel and David Hernandez, *Extremal monomial property of
q-characters and polynomiality of the X-series*, Proposition 4.2.
https://arxiv.org/abs/2504.00260

Laurent monomials are written additively as finitely supported integer
exponents. The map A of equation (2.9) sends the generators of the free
root monomial group to the simple root monomials. Its injectivity is the
independence result cited in the paper. The braid lift T acts by an automorphism, so the order
defined by inverse transformed root monomials is the transport of the
original order along T.
-/

namespace OMA.S_arxiv_2504_00260

def Precedes {I J : Type*} (A : (I →₀ ℤ) →+ (J →₀ ℤ))
    (x y : J →₀ ℤ) : Prop :=
  ∃ c : I →₀ ℤ, (∀ i, c i ≤ 0) ∧ y - x = A c

abbrev Monomial (I : Type*) := (I × ℂˣ) →₀ ℤ

noncomputable def rootMap {I : Type*} [Fintype I] (C : I → I → ℤ)
    (q : ℂˣ) (d : I → ℕ) : Monomial I →+ Monomial I :=
  (Finsupp.linearCombination ℤ fun (p : I × ℂˣ) =>
    let (i, a) := p
    let qi := q ^ d i
    let Y (j : I) (b : ℂˣ) : Monomial I := Finsupp.single (j, b) 1
    Y i (a * qi⁻¹) + Y i (a * qi) -
      ∑ j, if C j i = -1 then Y j a
        else if C j i = -2 then Y j (a * q⁻¹) + Y j (a * q)
        else if C j i = -3 then Y j (a * (q ^ 2)⁻¹) + Y j a + Y j (a * q ^ 2)
        else 0).toAddMonoidHom

theorem main : ∀ {I : Type*} [Fintype I] (C : I → I → ℤ) (q : ℂˣ) (d : I → ℕ)
    (independent : Function.Injective (rootMap C q d))
    (T : Monomial I ≃+ Monomial I),
    let A := rootMap C q d
    ∃ order : PartialOrder (Monomial I), ∀ x y,
      (@LE.le _ order.toLE x y ↔ Precedes (T.toAddMonoidHom.comp A) x y) ∧
      (Precedes (T.toAddMonoidHom.comp A) x y ↔ Precedes A (T.symm x) (T.symm y)) := by
  sorry

end OMA.S_arxiv_2504_00260
