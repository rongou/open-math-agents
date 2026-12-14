import OMAStatements.S_arxiv_2203_16439

/-!
# Reduction R2 of arxiv-2203.16439 (self-dual Hadamard bent sequences)

Credit: @bigdegenenergy

H1 (provable now): the conjecture holds when `m` is a power of two, so the order is `v = 4^(k+1)`.
Proof sketch: the 4×4 matrix `J - 2I`, with rows (1,1,1,-1), (1,1,-1,1), (1,-1,1,1), (-1,1,1,1),
is Hadamard and fixes the all-ones vector `X` with eigenvalue 2. Kronecker powers keep the
Hadamard property, and the eigenvector equation multiplies: `(A ⊗ B)(x ⊗ y) = ab (x ⊗ y)`.
H2 (open remainder): every `m > 0` that is not a power of two.
Combination: given `m > 0`, either `m = 2^k` for some `k` (use H1) or not (use H2).
-/

namespace OMA.R_arxiv_2203_16439_R2

/-- Special case: `m` is a power of two. -/
def H1 : Prop :=
  ∀ m : ℕ, (∃ k : ℕ, m = 2 ^ k) →
    ∃ H : Matrix (Fin ((2 * m) ^ 2)) (Fin ((2 * m) ^ 2)) ℤ,
      ((∀ i j, H i j = 1 ∨ H i j = -1) ∧
        H * H.transpose = (((2 * m) ^ 2 : ℕ) : ℤ) • (1 : Matrix (Fin ((2 * m) ^ 2)) (Fin ((2 * m) ^ 2)) ℤ)) ∧
      ∃ X : Fin ((2 * m) ^ 2) → ℤ, (∀ i, X i = 1 ∨ X i = -1) ∧
        H.mulVec X = (2 * (m : ℤ)) • X

/-- Open remainder: `m` is positive and not a power of two. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → (¬ ∃ k : ℕ, m = 2 ^ k) →
    ∃ H : Matrix (Fin ((2 * m) ^ 2)) (Fin ((2 * m) ^ 2)) ℤ,
      ((∀ i j, H i j = 1 ∨ H i j = -1) ∧
        H * H.transpose = (((2 * m) ^ 2 : ℕ) : ℤ) • (1 : Matrix (Fin ((2 * m) ^ 2)) (Fin ((2 * m) ^ 2)) ℤ)) ∧
      ∃ X : Fin ((2 * m) ^ 2) → ℤ, (∀ i, X i = 1 ∨ X i = -1) ∧
        H.mulVec X = (2 * (m : ℤ)) • X

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2203_16439.main := by
  intro h1 h2 m hm
  by_cases hp : ∃ k : ℕ, m = 2 ^ k
  · obtain ⟨H, hH, X, hX, hHX⟩ := h1 m hp
    exact ⟨H, hH, X, hX, hHX⟩
  · obtain ⟨H, hH, X, hX, hHX⟩ := h2 m hm hp
    exact ⟨H, hH, X, hX, hHX⟩

end OMA.R_arxiv_2203_16439_R2
