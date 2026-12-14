import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Transitivity of O(n) on 2-planes and constancy of O(n)-invariant sectional curvature

Source: https://mathoverflow.net/questions/313604
Credit: @yhay81

The question asks for a classification of "Euclidean-like Klein geometries"
`(X, g), G` where the stabilizer of each point `p ∈ X` maps isomorphically
onto the full orthogonal group `O(T_p X, g_p)`. As pointed out in Mike Miller's
comment (accepted by the author), this forces constant sectional curvature
because `O(n)` acts transitively on the Grassmannian of `2`-planes in `ℝ^n`
(and hence any `O(n)`-invariant function on `2`-planes is constant).

We formalize:
1. For any `n : ℕ` and any two `k`-dimensional subspaces `P, Q` of
   `EuclideanSpace ℝ (Fin n)` (in particular, `2`-dimensional subspaces for
   `n ≥ 2`), there exists a linear isometry equivalence
   `U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)` sending
   `P` onto `Q` (`Submodule.map U.toLinearMap P = Q`).
2. Consequently, any `O(n)`-invariant function on the set of `2`-planes in
   `EuclideanSpace ℝ (Fin n)` (such as sectional curvature) is constant.
-/

namespace OMA.S_mo_313604

theorem main :
    (∀ (n : ℕ) (P Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
      Module.finrank ℝ P = Module.finrank ℝ Q →
      ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
        Submodule.map U.toLinearMap P = Q) ∧
    (∀ (n : ℕ) (K : {P : Submodule ℝ (EuclideanSpace ℝ (Fin n)) // Module.finrank ℝ P = 2} → ℝ),
      (∀ (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
         (P Q : {P : Submodule ℝ (EuclideanSpace ℝ (Fin n)) // Module.finrank ℝ P = 2}),
        Submodule.map U.toLinearMap P.1 = Q.1 → K P = K Q) →
      ∀ P Q : {P : Submodule ℝ (EuclideanSpace ℝ (Fin n)) // Module.finrank ℝ P = 2},
        K P = K Q) := by
  sorry

end OMA.S_mo_313604
