import Mathlib

/-!
# Intertwining the compact two-stage IMEX step

Zhixin Huo, *Slow–Fast Response Correction for a Compact Fourth-Order IMEX
Two-Derivative Method*, Lemma 6.2, equations (6), (7), (67), and (73).
https://arxiv.org/abs/2609.27761

A rectangular map intertwining both parts of the additive split also
intertwines the compact step. The four implicit stage matrices are assumed
invertible, as required by the two solve formulas in the lemma.
-/

namespace OMA.S_arxiv_2609_27761

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

noncomputable def midpointLeft {n : ℕ} (h : ℝ) (A B : Square n) : Square n :=
  1 - (h / 2) • B + (h ^ 2 / 8) • (B * (A + B))

noncomputable def midpointRight {n : ℕ} (h : ℝ) (A B : Square n) : Square n :=
  1 + (h / 2) • A + (h ^ 2 / 8) • (A * (A + B))

noncomputable def finalLeft {n : ℕ} (h : ℝ) (A B : Square n) : Square n :=
  1 - h • B + (h ^ 2 / 6) • (B * (A + B))

noncomputable def midpoint {n : ℕ} (h : ℝ) (A B : Square n) : Square n :=
  (midpointLeft h A B)⁻¹ * midpointRight h A B

noncomputable def step {n : ℕ} (h : ℝ) (A B : Square n) : Square n :=
  (finalLeft h A B)⁻¹ *
    (1 + h • A + (h ^ 2 / 6) • (A * (A + B)) +
      (h ^ 2 / 3) • ((A - B) * (A + B) * midpoint h A B))

theorem main : ∀ {m n : ℕ} (h : ℝ) (A B : Square n) (A' B' : Square m)
    (T : Matrix (Fin m) (Fin n) ℂ),
    T * A = A' * T → T * B = B' * T →
    IsUnit (midpointLeft h A B).det → IsUnit (midpointLeft h A' B').det →
    IsUnit (finalLeft h A B).det → IsUnit (finalLeft h A' B').det →
    T * step h A B = step h A' B' * T := by
  sorry

end OMA.S_arxiv_2609_27761
