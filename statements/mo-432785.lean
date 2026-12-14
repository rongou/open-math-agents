import Mathlib

/-!
# Averaging two estimated SVD subspaces

Source: https://mathoverflow.net/questions/432785
Credit: user2600239 (MathOverflow question); Liski, Nordhausen, Oja and
Ruiz-Gazen, Averaging orthogonal projectors, https://arxiv.org/abs/1210.2575.

Represent the two estimated subspaces by their orthogonal projections.
For a chosen output dimension k, take the k leading eigenvectors of
their weighted average. Their span minimizes the weighted sum of
squared Frobenius distances to the two input projectors. Equal weights
give the unweighted average, and repeated eigenvalues allow ties.
-/

namespace OMA.S_mo_432785

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def IsProjection {n : ℕ} (P : Mat n) (k : ℕ) : Prop :=
  P.transpose = P ∧ P * P = P ∧ P.rank = k

noncomputable def sqDistance {n : ℕ} (P Q : Mat n) : ℝ :=
  ∑ i, ∑ j, (P i j - Q i j) ^ 2

noncomputable def cost {n : ℕ} (P Q : Mat n) (w : ℝ) (S : Mat n) : ℝ :=
  w * sqDistance P S + (1 - w) * sqDistance Q S

theorem main :
    ∀ (n k a b : ℕ) (P Q : Mat n) (w : ℝ), k ≤ n → 0 ≤ w → w ≤ 1 →
      IsProjection P a → IsProjection Q b →
      ∃ (U : Mat n) (eigenvalues : Fin n → ℝ),
        U.transpose * U = 1 ∧ U * U.transpose = 1 ∧ Antitone eigenvalues ∧
        U.transpose * (w • P + (1 - w) • Q) * U = Matrix.diagonal eigenvalues ∧
        let R := U * Matrix.diagonal (fun i : Fin n => if i.val < k then (1 : ℝ) else 0) *
          U.transpose
        IsProjection R k ∧
          ∀ S : Mat n, IsProjection S k → cost P Q w R ≤ cost P Q w S := by
  sorry

end OMA.S_mo_432785
