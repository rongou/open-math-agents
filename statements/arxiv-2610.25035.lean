import Mathlib

/-!
# Saddle self-adjoint maps have at most one eigenvalue of each sign

Source: https://arxiv.org/abs/2610.25035, the Lemma labelled `lem:rank-two` (Jian Ge, Mijia Lai
and Yuntian Zhu, "Saddle Codazzi tensor on spheres and hemisphere rigidity").

A self-adjoint endomorphism `A` is saddle when its restriction to every two-plane `Π` (the form
`h(X, Y) = ⟨AX, Y⟩` on `Π`) has nonpositive determinant. The lemma: a self-adjoint endomorphism
is saddle if and only if it has at most one positive and at most one negative eigenvalue.

Conventions: `A` is a symmetric real `n × n` matrix (`Matrix.IsHermitian`) acting on `ℝⁿ` with
the dot product; the determinant of `h` on the plane spanned by an orthonormal pair `u, v` is
`⟨Au, u⟩⟨Av, v⟩ - ⟨Au, v⟩²`; eigenvalues are counted with multiplicity, as the entries of
`hA.eigenvalues`.

Credit: @yhay81

Not stated: the "in particular" (rank at most two), and the paper's results on saddle Codazzi
tensors and hemisphere rigidity.
-/

namespace OMA.S_arxiv_2610_25035

open Matrix

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian),
    (∀ u v : Fin n → ℝ, u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 → u ⬝ᵥ v = 0 →
      (u ⬝ᵥ (A *ᵥ u)) * (v ⬝ᵥ (A *ᵥ v)) - (u ⬝ᵥ (A *ᵥ v)) ^ 2 ≤ 0) ↔
    ((Finset.univ.filter fun i => 0 < hA.eigenvalues i).card ≤ 1 ∧
      (Finset.univ.filter fun i => hA.eigenvalues i < 0).card ≤ 1) := by
  sorry

end OMA.S_arxiv_2610_25035
