import OMAStatements.S_mo_431454

/-!
Reduction R1 of mo-431454 (MathOverflow 431454).
Credit: @bigdegenenergy (reduction), @myonlinecode1988 (source statement).

Split by the `y`-degree `n = f.natDegree`.
* H1 (the case that can be proved now): `n ≤ 2`. For `n ≤ 1` there are at most two monomials,
  and they are always collinear. For `n = 2` write `f = a x^i + g y + c x^k y^2`, so that
  `disc = ± (g^2 - 4ac x^(i+k))`. If `g` had two or more terms, `g^2` would have at least three,
  since `x^p (A + B x^m)` is never a square. Then `disc` would not be a monomial. So `g = 0` or
  `g = p x^s` with `2s = i + k`, and the exponents `(i,0), (s,1), (k,2)` lie on a line.
* H2 (the open remainder): `n ≥ 3`.
Combination: every `f` has `natDegree ≤ 2` or `natDegree ≥ 3`.
-/

namespace OMA.R_mo_431454_R1

open Polynomial OMA.S_mo_431454

def H1 : Prop :=
  ∀ f : Polynomial (Polynomial ℂ), f.natDegree ≤ 2 →
    IsNonzeroMonomial (f.coeff 0) → IsNonzeroMonomial f.leadingCoeff →
    IsNonzeroMonomial f.discr → IsWeightedHomogeneous f

def H2 : Prop :=
  ∀ f : Polynomial (Polynomial ℂ), 3 ≤ f.natDegree →
    IsNonzeroMonomial (f.coeff 0) → IsNonzeroMonomial f.leadingCoeff →
    IsNonzeroMonomial f.discr → IsWeightedHomogeneous f

theorem main : H1 → H2 → type_of% @OMA.S_mo_431454.main := by
  intro h1 h2 f hf0 hfn hd
  rcases le_or_gt f.natDegree 2 with h | h
  · exact h1 f h hf0 hfn hd
  · exact h2 f (by omega) hf0 hfn hd

end OMA.R_mo_431454_R1
