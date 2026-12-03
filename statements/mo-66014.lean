import Mathlib

/-!
# Recovering a linear map from a nonlinear approximation

Source: https://mathoverflow.net/questions/66014
Credit: @harryxo

A black-box map approximates a symmetric linear operator on Euclidean space with
error at most epsilon times the norm of the queried vector. The source gives a
dimension-factor guarantee from the coordinate basis queries, then asks whether
this can be improved. The statement gives a square-root dimension factor for
the same number of queries.

Formalization notes:
* Real continuous linear maps on Euclidean space represent real matrices.
  Self-adjointness represents symmetry, and their operator norm is the spectral norm.
* The estimator takes a vector of observations, one at each coordinate basis
  vector. It extends those observations linearly and symmetrizes the result.
* The guarantee applies to an arbitrary black-box function with the error bound
  in the source. For dimensions greater than one the square-root factor improves
  the dimension factor. A disproof would exhibit a failure of this estimator
  under the stated assumptions.
-/

namespace OMA.S_mo_66014

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def coordinateBasis (d : ℕ) : Module.Basis (Fin d) ℝ (Space d) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

noncomputable def interpolate {d : ℕ} (observations : Fin d → Space d) :
    Space d →L[ℝ] Space d :=
  ((coordinateBasis d).constr ℝ observations).toContinuousLinearMap

noncomputable def reconstruct {d : ℕ} (observations : Fin d → Space d) :
    Space d →L[ℝ] Space d :=
  let estimate := interpolate observations
  (1 / 2 : ℝ) • (estimate + estimate.adjoint)

theorem main : ∀ (d : ℕ) (ε : ℝ) (T : Space d →L[ℝ] Space d)
    (f : Space d → Space d), 0 ≤ ε → T.adjoint = T → ‖T‖ ≤ 1 →
    (∀ v, ‖T v - f v‖ ≤ ε * ‖v‖) →
    let S := reconstruct (fun i => f (coordinateBasis d i))
    S.adjoint = S ∧ ‖S - T‖ ≤ Real.sqrt d * ε := by
  sorry

end OMA.S_mo_66014
