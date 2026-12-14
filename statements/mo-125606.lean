import Mathlib
/-! # Other Variant of Schur Polynomials/Functions
https://mathoverflow.net/questions/125606

Use binomial-coefficient alternants in place of the power alternants in the
bialternant formula. We state evaluations on partitions, in increasing shifted
coordinates `a i = λ_(n-i) + i`, `b j = μ_(n-j) + j` (zero-based i,j).
`V` is the ordinary Vandermonde, and `shifted` is the usual falling-factorial
alternant formula for Okounkov–Olshanski's polynomial in these coordinates.
The minors in the rank recursion again use increasing shifted coordinates.
-/
namespace OMA.S_mo_125606
noncomputable def V {n : ℕ} (a : Fin n → ℕ) : ℚ := (Matrix.vandermonde fun i => (a i : ℚ)).det
noncomputable def B {n : ℕ} (a b : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => ((a i).choose (b j) : ℚ)
noncomputable def binomSchur {n : ℕ} (a b : Fin n → ℕ) : ℚ := (B a b).det / V a
noncomputable def shifted {n : ℕ} (a b : Fin n → ℕ) : ℚ := (Matrix.of fun i j => ((a i).descFactorial (b j) : ℚ)).det / V a

theorem main : (∀ (n : ℕ) (a b : Fin n → ℕ), StrictMono a → StrictMono b →
  ((∃ i, a i < b i) → binomSchur a b = 0) ∧
  binomSchur a b = shifted a b * (∏ j, ((b j).factorial : ℚ))⁻¹) ∧
  (∀ (n : ℕ) (a b : Fin (n+1) → ℕ), StrictMono a → StrictMono b →
    binomSchur a b = (V (a ∘ Fin.succ) / V a) *
      ∑ j : Fin (n+1), (-1 : ℚ)^j.val * ((a 0).choose (b j) : ℚ) *
        binomSchur (a ∘ Fin.succ) (b ∘ j.succAbove)) := by sorry
end OMA.S_mo_125606
