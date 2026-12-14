import Mathlib

/-!
# c-matrices under vertex restriction

Source: https://mathoverflow.net/questions/314715

The columns of a chamber's c-matrix are its signed inward normals. Equivalently,
in the skew-symmetric cluster convention they are dual to the g-vector basis
that generates the chamber, by tropical duality
(Nakanishi and Zelevinsky, Theorem 1.2, https://arxiv.org/abs/1101.3736).
For the cluster chambers in the scattering diagram, see Gross, Hacking,
Keel, and Kontsevich, Section 2, https://arxiv.org/abs/1411.1394.
Thus a weight belongs to the open chamber precisely when its pairings with
all the columns are strictly positive.

The vertex restriction in the question projects weights to the retained
coordinates. In the dual lattice it extends vectors by zero. For any pair of
actual chamber c-matrices of the full and restricted quivers, the theorem
characterizes exactly when the projection lies in the specified restricted
chamber. Extend each restricted c-vector by zero and express it in the full
c-vector basis. The projection criterion is that all these integral expansion
coefficients are nonnegative. The theorem also identifies the coefficient
matrix and its unique factorization. It works at the level of chamber
c-matrices, so it takes the diagram restriction in the question as given.
-/

namespace OMA.S_mo_314715

open scoped Matrix

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Regard an integral matrix as a real matrix for pairing with weights. -/
abbrev realEntries (A : Matrix I J ℤ) : Matrix I J ℝ :=
  A.map (Int.castRingHom ℝ)

/-- The open chamber specified by the inward c-vectors, stored as columns. -/
def chamber (C : Matrix I I ℤ) : Set (I → ℝ) :=
  {w | ∀ i, 0 < (w ᵥ* realEntries C) i}

/-- Extend a vector on the retained vertices by zero on the other vertices. -/
def inclusion (e : J ↪ I) : Matrix I J ℤ :=
  fun i j => if i = e j then 1 else 0

/-- The restricted chamber is determined by the signs of the expansion coefficients. -/
theorem main :
    ∀ (e : J ↪ I) (C Cinv : Matrix I I ℤ) (C' Cinv' : Matrix J J ℤ),
      C * Cinv = 1 → Cinv * C = 1 → Cinv' * C' = 1 →
      let A := Cinv * (inclusion e * C')
      C * A = inclusion e * C' ∧
        (∀ B : Matrix I J ℤ, C * B = inclusion e * C' → B = A) ∧
        ((∀ w ∈ chamber C, w ∘ e ∈ chamber C') ↔ ∀ i j, 0 ≤ A i j) := by
  sorry

end OMA.S_mo_314715
