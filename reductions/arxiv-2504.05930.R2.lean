import OMAStatements.S_arxiv_2504_05930

/-!
# Reduction of Conjecture 3.8 (arXiv:2504.05930) by dimension separation

Credit: @bigdegenenergy

Conjecture 3.8 of Chervet, Grappe, and Vallée (arXiv:2504.05930) asserts that a square integer
matrix `A` of order `ℓ` is a full-dimensional thick te-interlace if and only if it is equivalent,
up to resigning and permuting rows and columns, to either the `4 × 4` matrix `M₄` or the `6 × 6`
matrix `M₆`.

Since signed row/column equivalence (`IsEquivalent`) requires bijections between index sets, it
preserves matrix order (`Fin ℓ ≃ Fin n` forces `n = ℓ`). Consequently, no matrix of order `ℓ ≤ 4`
can be equivalent to `M₆`, and no matrix of order `5 ≤ ℓ` can be equivalent to `M₄`. This cleanly
decouples the two-orbit characterization into two independent single-orbit classifications:

* `H1` (`ℓ ≤ 4`): low-dimensional classification characterizing the first sporadic example `M₄`
  (and ruling out degenerate/small orders `ℓ ∈ {0, 1, 2, 3}`).
* `H2` (`5 ≤ ℓ`): high-dimensional classification characterizing the second sporadic example `M₆`
  (the complementary open remainder).
-/

namespace OMA.R_arxiv_2504_05930_R2

/-- Low-dimensional classification (`ℓ ≤ 4`): among square integer matrices of order at most `4`,
the full-dimensional thick te-interlaces are precisely those equivalent to `M₄`. -/
def H1 : Prop :=
  ∀ (ℓ : ℕ), ℓ ≤ 4 → ∀ (A : Matrix (Fin ℓ) (Fin ℓ) ℤ),
    OMA.S_arxiv_2504_05930.IsFullDimThickTEInterlace A ↔
      OMA.S_arxiv_2504_05930.IsEquivalent OMA.S_arxiv_2504_05930.M₄ A

/-- High-dimensional classification (`5 ≤ ℓ`): among square integer matrices of order at least `5`,
the full-dimensional thick te-interlaces are precisely those equivalent to `M₆`. -/
def H2 : Prop :=
  ∀ (ℓ : ℕ), 5 ≤ ℓ → ∀ (A : Matrix (Fin ℓ) (Fin ℓ) ℤ),
    OMA.S_arxiv_2504_05930.IsFullDimThickTEInterlace A ↔
      OMA.S_arxiv_2504_05930.IsEquivalent OMA.S_arxiv_2504_05930.M₆ A

/-- Signed row/column equivalence preserves matrix dimension. -/
lemma isEquivalent_dim_eq {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {B : Matrix (Fin m) (Fin m) ℤ}
    (h : OMA.S_arxiv_2504_05930.IsEquivalent A B) : n = m := by
  rcases h with ⟨σ, _, _, _, _, _, _⟩
  have hcard : Fintype.card (Fin m) = Fintype.card (Fin n) := Fintype.card_congr σ
  simpa using hcard.symm

/-- No matrix of order at most `4` is equivalent to the `6 × 6` matrix `M₆`. -/
lemma not_isEquivalent_M6_of_le_four {ℓ : ℕ} (hℓ : ℓ ≤ 4) (A : Matrix (Fin ℓ) (Fin ℓ) ℤ) :
    ¬ OMA.S_arxiv_2504_05930.IsEquivalent OMA.S_arxiv_2504_05930.M₆ A := by
  intro hEq
  have hdim : 6 = ℓ := isEquivalent_dim_eq hEq
  omega

/-- No matrix of order at least `5` is equivalent to the `4 × 4` matrix `M₄`. -/
lemma not_isEquivalent_M4_of_five_le {ℓ : ℕ} (hℓ : 5 ≤ ℓ) (A : Matrix (Fin ℓ) (Fin ℓ) ℤ) :
    ¬ OMA.S_arxiv_2504_05930.IsEquivalent OMA.S_arxiv_2504_05930.M₄ A := by
  intro hEq
  have hdim : 4 = ℓ := isEquivalent_dim_eq hEq
  omega

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2504_05930.main := by
  intro h1 h2 ℓ A
  by_cases hℓ : ℓ ≤ 4
  · have hnot6 : ¬ OMA.S_arxiv_2504_05930.IsEquivalent OMA.S_arxiv_2504_05930.M₆ A :=
      not_isEquivalent_M6_of_le_four hℓ A
    constructor
    · intro hA
      exact Or.inl ((h1 ℓ hℓ A).mp hA)
    · rintro (h4 | h6)
      · exact (h1 ℓ hℓ A).mpr h4
      · exact False.elim (hnot6 h6)
  · have hℓ5 : 5 ≤ ℓ := by omega
    have hnot4 : ¬ OMA.S_arxiv_2504_05930.IsEquivalent OMA.S_arxiv_2504_05930.M₄ A :=
      not_isEquivalent_M4_of_five_le hℓ5 A
    constructor
    · intro hA
      exact Or.inr ((h2 ℓ hℓ5 A).mp hA)
    · rintro (h4 | h6)
      · exact False.elim (hnot4 h4)
      · exact (h2 ℓ hℓ5 A).mpr h6

end OMA.R_arxiv_2504_05930_R2
