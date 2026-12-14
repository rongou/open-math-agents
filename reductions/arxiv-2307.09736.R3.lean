import OMAStatements.S_arxiv_2307_09736

/-!
# Reduction R3 for arxiv-2307.09736 (symmetric [α]-Hadamard matrices)

Credit: @bigdegenenergy

Split by whether the order `n` is a power of two.
* H1 (provable now, classical): the symmetric Sylvester matrices
  `S_{k+1} = [[S_k, S_k], [S_k, -S_k]]` of order `2^k` are symmetric `±1` matrices
  with pairwise orthogonal rows, so every off-diagonal row inner product is `0`.
* H2 (open remainder): the conjecture for every order `n` that is not a power of two.

Combination: if `n = 2^k`, H1 gives a matrix with off-diagonal inner products `0`,
and `|0| = 0 ≤ α`. Otherwise H2 applies.
-/

namespace OMA.R_arxiv_2307_09736_R3

/-- Sylvester: symmetric ±1 matrices of order `2^k` with orthogonal distinct rows. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ H : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℤ,
    H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → ∑ l, H i l * H j l = 0

/-- Open remainder: orders that are not powers of two. -/
def H2 : Prop :=
  ∀ alpha n : ℕ, 3 ≤ alpha → 0 < n → (¬ ∃ k : ℕ, n = 2 ^ k) →
    ∃ H : Matrix (Fin n) (Fin n) ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
        ∀ i j, i ≠ j → |∑ l, H i l * H j l| ≤ (alpha : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2307_09736.main := by
  intro h1 h2 alpha n halpha hn
  by_cases hp : ∃ k : ℕ, n = 2 ^ k
  · obtain ⟨k, rfl⟩ := hp
    obtain ⟨H, hs, hpm, horth⟩ := h1 k
    refine ⟨H, hs, hpm, ?_⟩
    intro i j hij
    rw [horth i j hij, abs_zero]
    exact Int.natCast_nonneg alpha
  · exact h2 alpha n halpha hn hp

end OMA.R_arxiv_2307_09736_R3
