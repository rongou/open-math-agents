import Mathlib

/-!
# Computing theta functions of lattices in practice

Question URL: https://mathoverflow.net/questions/391926
Answer URL: https://mathoverflow.net/a/515780
Asker: Justin Kulp
Answerer: srfp311t1

Every positive-definite rational lattice theta series decouples into a finite sum of products of
one-dimensional theta series with rational characteristics, by choosing a full-rank orthogonal
sublattice `L₀ = ⨁ᵢ ℤ vᵢ ⊆ ℤⁿ` and summing over the finite quotient `ℤⁿ / L₀`.
-/

namespace OMA.S_mo_391926

theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ),
      A.IsSymm →
      (∀ x : Fin n → ℚ, x ≠ 0 → 0 < dotProduct x (A.mulVec x)) →
      ∃ (v : Fin n → (Fin n → ℤ)) (R : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → Fin n → ℚ),
        (∀ i, 0 < dotProduct (fun j => (v i j : ℚ)) (A.mulVec (fun j => (v i j : ℚ)))) ∧
        (∀ i j, i ≠ j → dotProduct (fun k => (v i k : ℚ)) (A.mulVec (fun k => (v j k : ℚ))) = 0) ∧
        (∀ μ ∈ R, ∀ j, (μ j : ℚ) = ∑ i, c μ i * (v i j : ℚ)) ∧
        (∀ q : ℝ, 0 < q → q < 1 →
          (∑' α : Fin n → ℤ,
            q ^ (((dotProduct (fun j => (α j : ℚ)) (A.mulVec (fun j => (α j : ℚ))) : ℚ) : ℝ) / 2)) =
          ∑ μ ∈ R, ∏ i : Fin n,
            ∑' k : ℤ,
              q ^ (((dotProduct (fun j => (v i j : ℚ)) (A.mulVec (fun j => (v i j : ℚ))) : ℚ) : ℝ) *
                ((k : ℝ) + (c μ i : ℝ)) ^ 2 / 2)) := by
  sorry

end OMA.S_mo_391926
