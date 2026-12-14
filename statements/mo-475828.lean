import Mathlib

namespace OMA.S_mo_475828

/-- Algebraic expectation model for a sum of `m` independent rank-1 complex Wishart matrices
`X i` (`d × d` over `ℂ`) with covariance matrices `Γ i`:
- `E1 i` is `𝔼[X i] = Γ i`,
- `E2 i j` is `𝔼[X i * X j]` (factoring for `i ≠ j`, and `Γ i ^ 2 + Tr(Γ i) • Γ i` for `i = j`),
- `E3 i j k` is `𝔼[X i * X j * X k]` (following independence and complex Gaussian Wick contractions). -/
noncomputable def wishartE2 {d m : ℕ} (Γ : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (i j : Fin m) : Matrix (Fin d) (Fin d) ℂ :=
  open Classical in
  if i = j then Γ i * Γ i + (Matrix.trace (Γ i)) • Γ i
  else Γ i * Γ j

noncomputable def wishartE3 {d m : ℕ} (Γ : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (i j k : Fin m) : Matrix (Fin d) (Fin d) ℂ :=
  open Classical in
  if i = j ∧ j = k then
    Γ i * Γ i * Γ i
      + (2 * Matrix.trace (Γ i)) • (Γ i * Γ i)
      + (2 * Matrix.trace (Γ i * Γ i)) • Γ i
      + (Matrix.trace (Γ i) ^ 2) • Γ i
  else if i = j then
    (Γ i * Γ i + (Matrix.trace (Γ i)) • Γ i) * Γ k
  else if j = k then
    Γ i * (Γ j * Γ j + (Matrix.trace (Γ j)) • Γ j)
  else if i = k then
    Γ i * Γ j * Γ i + (Matrix.trace (Γ i * Γ j)) • Γ i
  else
    Γ i * Γ j * Γ k

/-- Exact second and third moments of the sum `W = ∑ i, X i` of independent rank-1 complex
Wishart matrices with covariances `Γ i`, in terms of `Σ = ∑ i, Γ i`:
1. `𝔼[W^2] = Σ^2 + ∑ i, Tr(Γ i) • Γ i`,
2. `𝔼[W^3] = Σ^3 + ∑ i, (Tr(Γ i) • (Γ i * Σ) + Tr(Γ i) • (Σ * Γ i) + Tr(Γ i * Σ) • Γ i
      + Tr(Γ i^2) • Γ i + Tr(Γ i)^2 • Γ i)`. -/
theorem main :
    ∀ (d m : ℕ) (Γ : Fin m → Matrix (Fin d) (Fin d) ℂ),
      let S := ∑ i : Fin m, Γ i
      (∑ i : Fin m, ∑ j : Fin m, wishartE2 Γ i j =
        S * S + ∑ i : Fin m, (Matrix.trace (Γ i)) • Γ i) ∧
      (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, wishartE3 Γ i j k =
        S * S * S + ∑ i : Fin m,
          ((Matrix.trace (Γ i)) • (Γ i * S)
            + (Matrix.trace (Γ i)) • (S * Γ i)
            + (Matrix.trace (Γ i * S)) • Γ i
            + (Matrix.trace (Γ i * Γ i)) • Γ i
            + (Matrix.trace (Γ i) ^ 2) • Γ i)) := by
  sorry

end OMA.S_mo_475828
