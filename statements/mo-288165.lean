import Mathlib

/-!
# Modified Wigner semicircle law

Source: https://mathoverflow.net/questions/288165
Credit: @markbentzjr

For a normalized Gaussian orthogonal ensemble matrix `M⁽ᴺ⁾`, the Wigner semicircle law describes
the large-`N` limit of the averaged eigenvalue density. The question adds the indicator of the
event that the smallest eigenvalue `λ₀` is greater than a fixed real threshold `x`, and asks
whether the modified normalized eigenvalue sum still has a limiting distribution. Since `λ₀`
concentrates at the left endpoint `-2` of the semicircle support, the proposed limiting value is
the full semicircle integral for `x ≤ -2` and `0` for `x > -2`.

## Conventions

* The GOE scaling is fixed once and for all as
  `M = (X + Xᵀ) / √(2N)`, where the entries of `X` are independent standard real Gaussians.
  Thus the off-diagonal entries of `M` have variance `1/N`, the diagonal entries have variance
  `2/N`, and the limiting semicircle law is supported on `[-2, 2]`.
* The Gaussian entries are packaged as one standard Gaussian vector in the Euclidean space with
  coordinates indexed by `Fin N × Fin N`. Expectations are written directly as Bochner integrals
  with respect to that standard Gaussian measure.
* Matrices are indexed by `Fin (n+1)` rather than by a possibly empty type `Fin n`. Consequently
  the dimension is `N = n+1`, and taking `n → ∞` is the same large-dimension limit.
* The smallest eigenvalue is the finite minimum of all the real eigenvalues supplied by Mathlib's
  spectral theorem for Hermitian matrices. No ordering convention for the enumeration is needed.
* `C^b(ℝ)` is encoded as a continuous function admitting a uniform real bound on its absolute
  value.
-/

namespace OMA.S_mo_288165

/-- The matrix whose `(i,j)` entry is the `(i,j)` coordinate of the Gaussian vector `x`. -/
def matrixOfCoords (m : ℕ) (x : EuclideanSpace ℝ (Fin m × Fin m)) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => x (i, j)

/-- The normalized GOE matrix obtained by symmetrizing a matrix of independent standard
Gaussian entries. -/
noncomputable def goeMatrix (m : ℕ) (x : EuclideanSpace ℝ (Fin m × Fin m)) :
    Matrix (Fin m) (Fin m) ℝ :=
  (Real.sqrt (2 * (m : ℝ)))⁻¹ •
    (matrixOfCoords m x + (matrixOfCoords m x).transpose)

/-- Every matrix produced by `goeMatrix` is symmetric. -/
def goeMatrix_isSymm (m : ℕ) (x : EuclideanSpace ℝ (Fin m × Fin m)) :
    (goeMatrix m x).IsSymm :=
  (Matrix.isSymm_add_transpose_self (matrixOfCoords m x)).smul _

/-- The real eigenvalues of a real symmetric `(n+1) × (n+1)` matrix, indexed by the matrix
index type as in Mathlib's spectral theorem for Hermitian matrices. -/
noncomputable def symmetricMatrixEigenvalues (n : ℕ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hA : A.IsSymm) : Fin (n + 1) → ℝ :=
  ((Matrix.isHermitian_iff_isSymm).mpr hA).eigenvalues

/-- The real eigenvalues of the normalized GOE matrix in dimension `n+1`. -/
noncomputable def goeEigenvalues (n : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1) × Fin (n + 1))) : Fin (n + 1) → ℝ :=
  symmetricMatrixEigenvalues n (goeMatrix (n + 1) x) (goeMatrix_isSymm (n + 1) x)

/-- The smallest eigenvalue of the normalized GOE matrix in dimension `n+1`. -/
noncomputable def goeSmallestEigenvalue (n : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1) × Fin (n + 1))) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (goeEigenvalues n x)

/-- The unnormalized sum of `f` over the eigenvalues of the normalized GOE matrix. -/
noncomputable def goeSpectralSum (n : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1) × Fin (n + 1))) (f : ℝ → ℝ) : ℝ :=
  ∑ i : Fin (n + 1), f (goeEigenvalues n x i)

/-- The normalized expectation occurring in the question, with the eigenvalue sum suppressed
unless the smallest eigenvalue is strictly greater than `x`. -/
noncomputable def thresholdedSpectralExpectation (n : ℕ) (x : ℝ) (f : ℝ → ℝ) : ℝ :=
  (1 / ((n : ℝ) + 1)) *
    ∫ z : EuclideanSpace ℝ (Fin (n + 1) × Fin (n + 1)),
      (if x < goeSmallestEigenvalue n z then goeSpectralSum n z f else 0)
      ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (n + 1) × Fin (n + 1))))

/-- The semicircle density of variance one, supported on `[-2, 2]`. -/
noncomputable def semicircleDensity (t : ℝ) : ℝ :=
  if |t| ≤ 2 then Real.sqrt (4 - t ^ 2) / (2 * Real.pi) else 0

/-- The integral of `f` against the variance-one semicircle density. -/
noncomputable def semicircleIntegral (f : ℝ → ℝ) : ℝ :=
  ∫ t : ℝ, f t * semicircleDensity t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)

/-- The proposed modified Wigner semicircle law from the question. -/
noncomputable def ModifiedWignerSemicircleLaw : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → (∃ C : ℝ, ∀ t : ℝ, |f t| ≤ C) →
    ∀ x : ℝ,
      Filter.Tendsto (fun n : ℕ => thresholdedSpectralExpectation n x f) Filter.atTop
        (nhds (if x ≤ -2 then semicircleIntegral f else 0))

/-- Does the eigenvalue sum weighted by the event `x < λ₀` have the proposed semicircle
limit? -/
theorem main : ModifiedWignerSemicircleLaw := by
  sorry

end OMA.S_mo_288165
