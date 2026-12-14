import Mathlib.Analysis.Subadditive

/-!
# Existence and properties of the stable norm via Fekete's subadditive lemma

Source: https://mathoverflow.net/questions/269406 (question body).

The question recalls the stable norm of a homology class `h ∈ H₁(S)` on a hyperbolic surface `S`,
defined as `lim_{n → ∞} l(n h) / n` where `l(h)` is the minimal length of a closed geodesic
representing `h`. Here we formalize the existence and basic properties of the stable norm for any
nonnegative subadditive length function `l : A → ℝ` on an additive abelian group `A`:
there exists `s : A → ℝ` such that
1. `l (n • h) / (n : ℝ) → s h` as `n → ∞` for every `h : A`;
2. `0 ≤ s h` and `s h ≤ l h` for every `h : A`;
3. `s (h₁ + h₂) ≤ s h₁ + s h₂` (subadditivity);
4. `s (k • h) = (k : ℝ) * s h` for all `k : ℕ` and `h : A` (`ℕ`-homogeneity).

Credit: @yhay81

Not stated here: hyperbolic surfaces, homology `H₁(S)`, minimal geodesic length in a homology
class, Teichmüller space, and Fenchel-Nielsen or shearing coordinates.
-/

namespace OMA.S_mo_269406

/-- For any nonnegative subadditive function `l : A → ℝ` on an additive abelian group `A`, the
stable norm `s h = lim_{n → ∞} l (n • h) / n` exists and is nonnegative, bounded above by `l`,
subadditive, and `ℕ`-homogeneous. -/
theorem main :
    ∀ {A : Type*} [AddCommGroup A] (l : A → ℝ),
      (∀ x : A, 0 ≤ l x) →
      (∀ x y : A, l (x + y) ≤ l x + l y) →
      ∃ s : A → ℝ,
        (∀ h : A, Filter.Tendsto (fun n : ℕ => l (n • h) / (n : ℝ)) Filter.atTop (nhds (s h))) ∧
        (∀ h : A, 0 ≤ s h ∧ s h ≤ l h) ∧
        (∀ h₁ h₂ : A, s (h₁ + h₂) ≤ s h₁ + s h₂) ∧
        (∀ (k : ℕ) (h : A), s (k • h) = (k : ℝ) * s h) := by
  sorry

end OMA.S_mo_269406
