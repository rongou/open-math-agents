import Mathlib

/-!
# Simplex edge tensors span the symmetric matrices

Jun Hu, Ting Lin, Shudan Tian, and Min Zhang, *Symmetric Taylor–Hood elements
for the linear stress gradient problem*, Section 3.1, edge-tensor spanning
identity preceding Lemma 3.1.
https://arxiv.org/abs/2608.22730

In dimensions two and three, the outer squares of all simplex edge
directions span exactly the real symmetric matrices. Edge displacements
represent the same generators up to nonzero scalars as the unit tangents.
-/

namespace OMA.S_arxiv_2608_22730

def edgeTensors {d : ℕ} (T : Affine.Simplex ℝ (Fin d → ℝ) d) :
    Set (Matrix (Fin d) (Fin d) ℝ) :=
  {A | ∃ i j : Fin (d + 1), i ≠ j ∧
    A = Matrix.vecMulVec (T.points i - T.points j) (T.points i - T.points j)}

theorem main : ∀ (d : ℕ), (d = 2 ∨ d = 3) →
    ∀ (T : Affine.Simplex ℝ (Fin d → ℝ) d) (A : Matrix (Fin d) (Fin d) ℝ),
      A ∈ Submodule.span ℝ (edgeTensors T) ↔ A.IsSymm := by
  sorry

end OMA.S_arxiv_2608_22730
