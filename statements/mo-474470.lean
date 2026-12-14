import Mathlib

/-! # Isogenous elliptic curves and canonical modular polynomials
https://mathoverflow.net/questions/474470

Level two: write out the canonical equation in the eta-quotient coordinate
and the classical modular equation. The latter is the isogeny test specified
in the question. -/
namespace OMA.S_mo_474470

def canonical {K : Type*} [Field K] (x j : K) : K := (x+16)^3-j*x

def classicalEq {K : Type*} [Field K] (a b : K) : K :=
  a^3+b^3-a^2*b^2+1488*a*b*(a+b)-162000*(a^2+b^2)+40773375*a*b+8748000000*(a+b)-157464000000000

theorem main : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (a b : ZMod p),
    (∃ x : AlgebraicClosure (ZMod p), canonical x (algebraMap _ _ a) = 0 ∧
      x^3 * canonical (2^12/x) (algebraMap _ _ b) = 0) → classicalEq a b = 0 := by sorry
end OMA.S_mo_474470
