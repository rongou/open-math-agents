import Mathlib
/-! # What is the relation between the eigenvectors of a sample covariance matrix and those of the true covariance matrix?
https://mathoverflow.net/questions/181695

Deterministic perturbation bound: the root sum of squared population eigen-coordinates on a separated set (the projection norm) is controlled by the operator error divided by the gap.
-/
namespace OMA.S_mo_181695
 theorem main : ∀ {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (R S : E →L[ℝ] E) (hs : R.toLinearMap.IsSymmetric) (b : OrthonormalBasis ι ℝ E) (eig : ι → ℝ)
    (he : ∀ i, R (b i) = eig i • b i) (v : E) (μ δ : ℝ) (hv : ‖v‖ = 1) (hS : S v = μ • v)
    (t : Finset ι) (hd : 0 < δ) (hg : ∀ i ∈ t, δ ≤ |eig i - μ|),
    Real.sqrt (∑ i ∈ t, (inner ℝ (b i) v) ^ 2) ≤ ‖R - S‖ / δ := by sorry
end OMA.S_mo_181695
