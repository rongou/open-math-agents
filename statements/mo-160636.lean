import Mathlib.Analysis.InnerProductSpace.PiL2

namespace OMA.S_mo_160636

/-- The set of finite orthonormal `p`-th power matrix-entry sums
`∑ i, ‖⟪e i, A (f i)⟫_ℂ‖ ^ p` for a bounded linear operator `A` on a complex Hilbert space `H`.
By the von Neumann–Ky Fan variational characterization, `A` belongs to the Schatten `p`-class
`L^p(H)` (`1 ≤ p < ∞`, i.e., `tr |A|^p < ∞`) if and only if this set is bounded above. -/
def schattenSumSet (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (p : ℝ) (A : H →L[ℂ] H) : Set ℝ :=
  { s : ℝ | ∃ (n : ℕ) (e f : Fin n → H),
      Orthonormal ℂ e ∧ Orthonormal ℂ f ∧
      s = ∑ i : Fin n, ‖@inner ℂ H _ (e i) (A (f i))‖ ^ p }

/-- Predicate that a bounded operator `A ∈ B(H)` belongs to the Schatten `p`-ideal `L^p(H)`. -/
def IsSchatten (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (p : ℝ) (A : H →L[ℂ] H) : Prop :=
  BddAbove (schattenSumSet H p A)

/-- **MathOverflow 160636 (When is an inner derivation a Fredholm operator?)**

Let `H` be a complex Hilbert space, `1 ≤ p < ∞`, and `L^p(H) ⊆ B(H)` be the Schatten `p`-ideal.
For every bounded operator `D ∈ B(H)`, the inner derivation `δ_D(A) = [A, D] = A D - D A`
preserves `L^p(H)`, and `δ_D : L^p(H) → L^p(H)` is a Fredholm operator (both `ker δ_D` and
`coker δ_D = L^p(H) / ran δ_D` are finite-dimensional over `ℂ`) if and only if `H` itself is
finite-dimensional. -/
theorem main :
    ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (p : ℝ), 1 ≤ p →
      ∃ (Lp : Submodule ℂ (H →L[ℂ] H)),
        (∀ A : H →L[ℂ] H, A ∈ Lp ↔ IsSchatten H p A) ∧
        ∀ (D : H →L[ℂ] H),
          ∃ (δ : Lp →ₗ[ℂ] Lp),
            (∀ A : Lp, (δ A : H →L[ℂ] H) = A.1.comp D - D.comp A.1) ∧
            ((FiniteDimensional ℂ (LinearMap.ker δ) ∧
              FiniteDimensional ℂ (Lp ⧸ LinearMap.range δ)) ↔
             FiniteDimensional ℂ H) := by
  sorry

end OMA.S_mo_160636
