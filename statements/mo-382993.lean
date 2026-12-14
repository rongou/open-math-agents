import Mathlib

namespace OMA.S_mo_382993

/-- A U(1)-connection 1-form on the 2-dimensional lattice, given by real-valued
edge integrals along horizontal edges (i, j) -> (i+1, j) and vertical edges (i, j) -> (i, j+1). -/
structure U1Connection where
  ωx : ℕ → ℕ → ℝ
  ωy : ℕ → ℕ → ℝ

/-- The curvature 2-form F_ω = dω on the oriented unit plaquette [i, i+1] x [j, j+1]. -/
def curvature (A : U1Connection) (i j : ℕ) : ℝ :=
  A.ωx i j + A.ωy (i + 1) j - A.ωx i (j + 1) - A.ωy i j

/-- The surface integral of the curvature 2-form over the oriented rectangle [0, m] x [0, n]. -/
def surfaceCurvature (A : U1Connection) (m n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, curvature A i j

/-- The line integral of the connection 1-form around the counterclockwise boundary
of the rectangle [0, m] x [0, n]. -/
def boundaryIntegral (A : U1Connection) (m n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range m, A.ωx i 0) +
  (∑ j ∈ Finset.range n, A.ωy m j) -
  (∑ i ∈ Finset.range m, A.ωx i n) -
  (∑ j ∈ Finset.range n, A.ωy 0 j)

/-- The U(1)-holonomy around the boundary of [0, m] x [0, n]. -/
noncomputable def holonomy (A : U1Connection) (m n : ℕ) : ℂ :=
  Complex.exp (Complex.I * (boundaryIntegral A m n : ℂ))

/-- For a U(1)-connection on a 2-dimensional oriented rectangle S = [0, m] x [0, n]
with boundary γ = ∂S, the holonomy around γ equals exp(i ∫_S F_ω) and lies in U(1). -/
theorem main :
    ∀ (A : U1Connection) (m n : ℕ),
      holonomy A m n = Complex.exp (Complex.I * (surfaceCurvature A m n : ℂ)) ∧
      ‖holonomy A m n‖ = 1 := by
  sorry

end OMA.S_mo_382993
