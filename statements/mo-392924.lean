import Mathlib

/-!
# The Galois resolvent in Lagrange

Source: https://mathoverflow.net/questions/392924
Credit: @marcusbuffett

Work over a characteristic-zero coefficient field. Index the variables
by the distinct roots. Distinct formal translates of the resolvent must
have distinct values at the roots, as in the question.
-/

namespace OMA.S_mo_392924

open Polynomial

theorem main : ∀ (K : Type*) [Field K] [CharZero K] (f : K[X])
    (t y : MvPolynomial (f.rootSet f.SplittingField) K),
    (∀ σ : Equiv.Perm (f.rootSet f.SplittingField),
      MvPolynomial.rename σ t = t → MvPolynomial.rename σ y = y) →
    (∀ σ : Equiv.Perm (f.rootSet f.SplittingField),
      MvPolynomial.aeval (fun r : f.rootSet f.SplittingField => r.val) (MvPolynomial.rename σ t) =
        MvPolynomial.aeval (fun r : f.rootSet f.SplittingField => r.val) t → MvPolynomial.rename σ t = t) →
    MvPolynomial.aeval (fun r : f.rootSet f.SplittingField => r.val) y ∈
      IntermediateField.adjoin K
        {MvPolynomial.aeval (fun r : f.rootSet f.SplittingField => r.val) t} := by
  sorry

end OMA.S_mo_392924
