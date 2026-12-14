import Mathlib
/-! # Generic smoothness in positive characteristic
https://mathoverflow.net/questions/260730

We disprove the proposed sufficiency of separability by an affine counterexample.
For a polynomial map A^3_k -> A^1_k given by f in characteristic p, dominance and
separability of the induced function-field extension are witnessed by a nonzero
formal partial derivative (the usual p-basis criterion).  For a smooth source, the
Jacobian criterion says that smoothness at a point is witnessed by a nonzero partial
derivative.  Thus the displayed assertion is precisely the claim that separability
would give a dense principal open of smoothness in this affine test case.  Since
every dense open of A^1 contains a dense principal open, its failure gives a genuine
counterexample to the question.
-/
namespace OMA.S_mo_260730
open MvPolynomial
theorem main : ¬ (∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 3]
    (f : MvPolynomial (Fin 3) k), (∃ i, pderiv i f ≠ 0) →
    ∃ g : Polynomial k, g ≠ 0 ∧ ∀ a : Fin 3 → k,
      g.eval (eval a f) ≠ 0 → ∃ i, eval a (pderiv i f) ≠ 0) := by sorry
end OMA.S_mo_260730
