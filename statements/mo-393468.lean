import Mathlib

/-!
# Algebraic loci inside finite Cartesian products

Source: https://mathoverflow.net/questions/393468
Credit: @marcusbuffett
-/

open Finset
open scoped BigOperators NNRat

namespace OMA.S_mo_393468

/-- A support-sensitive bound for the intersection of an algebraic locus with
a product of finite sets. The bound applies using any nonzero defining equation,
and uses the exponents of each monomial together with the individual side sizes. -/
theorem main :
    ∀ {K : Type*} [Field K] [DecidableEq K] {d : ℕ}
      (A : Fin d → Finset K) (Q : Finset (MvPolynomial (Fin d) K))
      (p : MvPolynomial (Fin d) K), p ∈ Q → p ≠ 0 →
        ((Fintype.piFinset A).filter (fun x => ∀ q ∈ Q, MvPolynomial.eval x q = 0)).card /
          (∏ i, ((A i).card : ℚ≥0)) ≤
        p.support.sup (fun m => ∑ i, (m i : ℚ≥0) / (A i).card) := by
  sorry

end OMA.S_mo_393468
