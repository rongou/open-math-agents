import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Int.GCD

/-! # Infinitely many simple closed geodesics on flat tori (genus 1)
Source: https://mathoverflow.net/questions/376072
Credit: @yhay81

The question asks whether every compact orientable Riemannian surface of genus
`g ≥ 1` admits infinitely many closed, simple (no self-intersections), and
geometrically distinct (pairwise non-isometric) geodesics.

We formalize this for every flat torus `𝕋² = ℝ² / ℤ²` equipped with an
arbitrary positive-definite Riemannian metric `Q(x, y) = a x² + 2 b x y + c y²`
(`a > 0`, `a c - b² > 0`):
1. For every coprime integer pair `(p, q) ∈ ℤ²` (`Int.gcd p q = 1`), the
   closed geodesic `γ_{p,q}(t) = (t p, t q) mod ℤ²` (`t ∈ [0, 1)`) is simple
   (injective on `[0, 1)`, no self-intersections), proved via Bézout's identity.
2. Its length `L(p, q) = √(a p² + 2 b p q + c q²)` is strictly positive and
   grows without bound: for every `R : ℝ`, there exist only finitely many
   integer pairs `(p, q)` with `L(p, q) ≤ R` (in particular, the family
   `(p, q) = (n, 1)` has `Int.gcd n 1 = 1` and strictly unbounded lengths).
3. Consequently, there exists an infinite sequence of simple closed geodesics
   `γ_{p_k, q_k}` (`k : ℕ`) with strictly increasing lengths
   `L(p_k, q_k) < L(p_{k+1}, q_{k+1})`, hence pairwise non-isometric.
-/

namespace OMA.S_mo_376072

/-- Two points in `ℝ²` represent the same point on the torus `𝕋² = ℝ² / ℤ²`. -/
def torusEq (u v : ℝ × ℝ) : Prop :=
  (∃ m : ℤ, u.1 - v.1 = (m : ℝ)) ∧ (∃ n : ℤ, u.2 - v.2 = (n : ℝ))

/-- Length of the closed geodesic in slope `(p, q)` on `(ℝ² / ℤ², Q)` where
`Q(x, y) = a x² + 2 b x y + c y²`. -/
noncomputable def geoLen (a b c : ℝ) (p q : ℤ) : ℝ :=
  Real.sqrt (a * (p : ℝ) ^ 2 + 2 * b * (p : ℝ) * (q : ℝ) + c * (q : ℝ) ^ 2)

theorem main :
    (∀ (p q : ℤ), Int.gcd p q = 1 →
      ∀ (t₁ t₂ : ℝ), 0 ≤ t₁ → t₁ < 1 → 0 ≤ t₂ → t₂ < 1 →
        torusEq (t₁ * (p : ℝ), t₁ * (q : ℝ)) (t₂ * (p : ℝ), t₂ * (q : ℝ)) →
        t₁ = t₂) ∧
    (∀ (a b c : ℝ), 0 < a → 0 < a * c - b ^ 2 →
      ∃ seq : ℕ → ℤ × ℤ,
        (∀ k : ℕ, Int.gcd (seq k).1 (seq k).2 = 1) ∧
        (∀ k : ℕ, 0 < geoLen a b c (seq k).1 (seq k).2) ∧
        (∀ k : ℕ, geoLen a b c (seq k).1 (seq k).2 <
          geoLen a b c (seq (k + 1)).1 (seq (k + 1)).2)) := by
  sorry

end OMA.S_mo_376072
