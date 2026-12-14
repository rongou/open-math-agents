import Mathlib

/-!
# A variant of the elliptope relaxation for bilinear ±1 optimization

Source: https://mathoverflow.net/questions/412556

For a general square matrix $A \in \mathbb{R}^{n \times n}$, the discrete bilinear
maximization problem
$$
  \max_{x, y \in \{-1, 1\}^n} x^T A y
$$
admits an elliptope relaxation of the exact same semidefinite form as the positive
semidefinite quadratic case. Setting the symmetric block matrix
$$
  B(A) := \frac{1}{2} \begin{pmatrix} 0 & A \\ A^T & 0 \end{pmatrix}
  \in \mathbb{R}^{(n \oplus n) \times (n \oplus n)},
$$
we optimize $\operatorname{tr}(C B(A))$ over the $2n \times 2n$ elliptope
$\mathcal{E}_{2n} = \{ C \succeq 0 \mid C_{kk} = 1 \text{ for all } k \}$.

By Grothendieck's inequality (with Krivine's constant
$K = \frac{\pi}{2 \ln(1 + \sqrt{2})}$), this relaxation bounds the integer optimum
within a universal constant factor:
$$
  \operatorname{OPT}(A) \le \operatorname{SDP}(A) \le K \cdot \operatorname{OPT}(A)
$$
for every $n \in \mathbb{N}$ and every $A \in \mathbb{R}^{n \times n}$. Moreover,
$B(A)$ need not be positive semidefinite itself, yet shifting it by $r I_{2n}$ for
sufficiently large $r \ge 0$ makes $B(A) + r I_{2n}$ positive semidefinite while
shifting the objective on every matrix in $\mathcal{E}_{2n}$ by the constant $2nr$
(preserving all maximizers and reducing computation to the PSD elliptope SDP).
-/

namespace OMA.S_mo_412556

/-- A vector with entries in `{-1, 1}`. -/
def IsSignVec {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, x i = 1 ∨ x i = -1

/-- The discrete maximum `max_{x, y ∈ {-1, 1}^n} xᵀ A y`. -/
noncomputable def bilinMax {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup { v : ℝ | ∃ x y : Fin n → ℝ, IsSignVec x ∧ IsSignVec y ∧ v = x ⬝ᵥ A.mulVec y }

/-- The elliptope of real positive semidefinite matrices with unit diagonal. -/
def IsElliptope {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℝ) : Prop :=
  C.PosSemidef ∧ ∀ i : ι, C i i = 1

/-- The elliptope relaxation value `max_{C ∈ E} tr(C M)` for a matrix `M`. -/
noncomputable def elliptopeRelax {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : ℝ :=
  sSup { v : ℝ | ∃ C : Matrix ι ι ℝ, IsElliptope C ∧ v = (C * M).trace }

/-- Symmetric `(2n) × (2n)` block embedding `[[0, A/2], [Aᵀ/2, 0]]` of `A`. -/
noncomputable def blockSym {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 ((1 / 2 : ℝ) • A) ((1 / 2 : ℝ) • A.transpose) 0

/-- Krivine's universal constant `π / (2 * log (1 + √2))`. -/
noncomputable def krivineConst : ℝ :=
  Real.pi / (2 * Real.log (1 + √2))

/-- Full resolution of the elliptope relaxation for general square matrices `A`:
attained optima, relaxation upper bound, universal constant-factor approximation
(Grothendieck's inequality), and exact reduction to a PSD cost matrix via an
identity shift. -/
theorem main :
    0 < krivineConst ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      0 ≤ bilinMax A ∧
      (∃ x y : Fin n → ℝ, IsSignVec x ∧ IsSignVec y ∧ x ⬝ᵥ A.mulVec y = bilinMax A) ∧
      (∃ C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
        IsElliptope C ∧ (C * blockSym A).trace = elliptopeRelax (blockSym A)) ∧
      (blockSym A).IsHermitian ∧
      bilinMax A ≤ elliptopeRelax (blockSym A) ∧
      elliptopeRelax (blockSym A) ≤ krivineConst * bilinMax A ∧
      (∃ r : ℝ, 0 ≤ r ∧
        (blockSym A + r • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)).PosSemidef ∧
        (∀ C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ, IsElliptope C →
          (C * (blockSym A + r • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ))).trace =
            (C * blockSym A).trace + (2 * (n : ℝ)) * r) ∧
        elliptopeRelax (blockSym A) =
          elliptopeRelax (blockSym A + r • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) -
            (2 * (n : ℝ)) * r)) := by
  sorry

end OMA.S_mo_412556
