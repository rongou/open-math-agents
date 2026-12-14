import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Compactness of bounded linear operators factoring through finite-dimensional normed spaces

Source: https://mathoverflow.net/questions/219695 (question body).
The question asks to characterize bounded linear operators `T ∈ L(X, Y)` that factor through a
Banach space `Z` satisfying `L(Z, Y) = K(Z, Y)` (every bounded linear operator from `Z` to `Y`
is compact). Every finite-dimensional normed space `Z` satisfies `L(Z, Y) = K(Z, Y)`, and
consequently any bounded linear operator factoring through a finite-dimensional space is compact.

Conventions:
* `X, Y, Z : Type` are real normed spaces (`[NormedAddCommGroup] [NormedSpace ℝ]`) with
  `[Module.Finite ℝ Z]`.
* Compactness of a continuous linear map `T : X →L[ℝ] Y` is expressed via compactness of
  `closure (T '' Metric.closedBall 0 1)`.
* We prove:
  (1) for every `B : Z →L[ℝ] Y`, `B '' Metric.closedBall 0 1` and its closure are compact;
  (2) if `T : X →L[ℝ] Y` factors as `B.comp A` through `Z`, then
      `IsCompact (closure (T '' Metric.closedBall (0 : X) 1))`.

Credit: @yhay81

Not stated here: infinite-dimensional Pitt-type spaces `Z` with `L(Z, ℓ_p) = K(Z, ℓ_p)` or
the question's open-ended query characterizing operators factoring through them.
-/

namespace OMA.S_mo_219695

theorem main :
    (∀ (Z Y : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Module.Finite ℝ Z]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] (B : Z →L[ℝ] Y),
      IsCompact (B '' Metric.closedBall (0 : Z) 1) ∧
      IsCompact (closure (B '' Metric.closedBall (0 : Z) 1))) ∧
    (∀ (X Z Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Module.Finite ℝ Z]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (T : X →L[ℝ] Y) (A : X →L[ℝ] Z) (B : Z →L[ℝ] Y),
      T = B.comp A →
      IsCompact (closure (T '' Metric.closedBall (0 : X) 1))) := by
  sorry

end OMA.S_mo_219695
