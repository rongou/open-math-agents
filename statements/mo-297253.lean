import Mathlib.Data.Complex.Basic

/-!
# Hard Lefschetz for an effective divisor does not imply ampleness / positivity

Source: https://mathoverflow.net/questions/297253

Credit: @yhay81

The question asks whether, for a smooth complex projective variety `X` of dimension `n` and
an effective divisor `D ⊂ X`, the Hard Lefschetz property (that `∪ [D]^k : H^{n-k}(X, ℂ) →
H^{n+k}(X, ℂ)` is an isomorphism for `1 ≤ k ≤ n`) implies ampleness (equivalently,
Nakai-Moishezon positivity: `D^{n-k} · Z > 0` for all `k`-dimensional subvarieties `Z`).

We model the cohomology and Néron-Severi intersection theory of the smooth complex projective
surface `X = Bl_p(ℙ²)` (`n = 2`), where `H^0(X, ℂ) ≃ ℂ`, `H^1(X, ℂ) = 0`, `H^3(X, ℂ) = 0`,
`H^4(X, ℂ) ≃ ℂ`, `NS(X)_ℝ = ℝ²` in the basis `(H, E)` with intersection form
`H² = 1`, `H · E = 0`, `E² = -1`, and effective cone `Eff(X) = ℝ_{≥0}(H - E) + ℝ_{≥0} E`.
The statement asserts that every nonzero effective divisor class on `Bl_p(ℙ²)` satisfying
Hard Lefschetz is Nakai-Moishezon positive (in particular `D · D > 0`).
This statement is false (refuted by the exceptional divisor `D = E`, for which `E² = -1 ≠ 0`
so `∪ [E]² : H^0 → H^4` is an isomorphism, yet `E² = -1 < 0`).
-/

namespace OMA.S_mo_297253

/-- Intersection pairing on `NS(Bl_p(ℙ²))_ℝ ≃ ℝ × ℝ` in the basis `(H, E)`:
`(a₁ H + b₁ E) · (a₂ H + b₂ E) = a₁ a₂ - b₁ b₂`. -/
def inter (x y : ℝ × ℝ) : ℝ :=
  x.1 * y.1 - x.2 * y.2

/-- The effective cone `Eff(Bl_p(ℙ²)) = ℝ_{≥0}(H - E) + ℝ_{≥0} E` in basis `(H, E)`. -/
def IsEffective (D : ℝ × ℝ) : Prop :=
  ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ D = (s, t - s)

/-- The Hard Lefschetz cup-product map `∪ [D] : H^1(X, ℂ) → H^3(X, ℂ)` (both zero). -/
def cupDeg1 (_D : ℝ × ℝ) : Unit → Unit :=
  id

/-- The Hard Lefschetz cup-product map `∪ [D]^2 : H^0(X, ℂ) → H^4(X, ℂ)`, given by
multiplication by `D · D`. -/
def cupDeg2 (D : ℝ × ℝ) : ℂ → ℂ :=
  fun c => ((inter D D : ℝ) : ℂ) * c

/-- Hard Lefschetz for a divisor class `D` on the surface `Bl_p(ℙ²)`. -/
def SatisfiesHardLefschetz (D : ℝ × ℝ) : Prop :=
  Function.Bijective (cupDeg1 D) ∧ Function.Bijective (cupDeg2 D)

/-- Nakai-Moishezon positivity for a divisor class `D` on `Bl_p(ℙ²)`. -/
def IsPositive (D : ℝ × ℝ) : Prop :=
  0 < inter D D ∧ ∀ Z : ℝ × ℝ, IsEffective Z → Z ≠ (0, 0) → 0 < inter D Z

theorem main :
    ∀ D : ℝ × ℝ, IsEffective D → D ≠ (0, 0) → SatisfiesHardLefschetz D → IsPositive D := by
  sorry

end OMA.S_mo_297253
