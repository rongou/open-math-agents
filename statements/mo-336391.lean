import Mathlib

namespace OMA.S_mo_336391

/-- A generic-fiber morphism between two split rank-`n` vector bundles
`⨁_{i=1}^n O_{P^1}(a_i) → ⨁_{j=1}^n O_{P^1}(b_j)` over a field `K` is represented by
an `n × n` matrix `M` whose `(j, i)`-entry vanishes whenever `Hom(O(a_i), O(b_j)) = 0`,
i.e., whenever `a_i > b_j`. -/
def IsBundleMorphism {K : Type*} [Field K] {n : ℕ}
    (a b : Fin n → ℤ) (M : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ i j : Fin n, b j < a i → M j i = 0

/-- If a reduced projective curve `X → P^1` has Birkhoff–Grothendieck decomposition
invariants `a_1 ≥ … ≥ a_n` and its normalization `X' → P^1` has decomposition invariants
`b_1 ≥ … ≥ b_n`, then the injective bundle morphism `π_* O_X ↪ (π ∘ ν)_* O_{X'}`
(nonvanishing determinant at the generic point) forces `a_k ≤ b_k` for every `k`,
and hence `∑ i, a i ≤ ∑ i, b i`. -/
theorem main :
    ∀ (n : ℕ) (a b : Fin n → ℤ) (M : Matrix (Fin n) (Fin n) ℚ),
      Antitone a →
      Antitone b →
      IsBundleMorphism a b M →
      M.det ≠ 0 →
      (∀ k : Fin n, a k ≤ b k) ∧ ∑ i : Fin n, a i ≤ ∑ i : Fin n, b i := by
  sorry

end OMA.S_mo_336391
