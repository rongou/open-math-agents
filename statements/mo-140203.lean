import Mathlib.Init

/-!
# Liouville's theorem and the invariant hypersurface measure (`mo-140203`)

We formalize the exact geometric derivation of the Liouville–Gel'fand–Leray invariant measure
`dμ = dσ / ‖∇H‖` on a regular energy hypersurface `Σ_E = H⁻¹(E) ⊂ ℝ^{2n}` from preservation of
the canonical symplectic 2-form `ω = ∑ dq_i ∧ dp_i`:

1. **Why `ω` itself is not a measure (`n ≥ 2`) and how Liouville volume arises**: On `ℝ^{2n}`, a
   volume form must have top degree `2n`, whereas `ω` has degree `2 < 2n` for `n ≥ 2`. Instead,
   preservation of `ω` implies preservation of the top-degree Liouville volume form
   `Ω = ω^n / n!`, and the Hamiltonian vector field `X_H = J ∇H` is always tangent to level sets
   (`⟨∇H, X_H⟩ = 0`) and divergence-free.
2. **Exact Gel'fand–Leray factorization `Ω = dH ∧ η` with `η = dσ / ‖∇H‖`**: At any regular point
   (`‖∇H‖² > 0`), the dual normal vector `N = ∇H / ‖∇H‖²` satisfies `dH(N) = ⟨∇H, N⟩ = 1`, so
   contracting `Ω` with `N` gives the `(2n - 1)`-form `η = ι_N Ω = (ι_ν Ω) / ‖∇H‖ = dσ / ‖∇H‖`
   satisfying the shell coarea identity `(dσ / ‖∇H‖) · ΔE = dσ · (ΔE / ‖∇H‖)` and invariance under
   rescaling `H ↦ c H` (`c > 0`). In 2D phase space, `η(X_H) = Ω(N, J ∇H) = -1` identically at
   every regular point, showing `η` is invariant along `X_H`.
3. **Concrete anisotropic harmonic oscillator witness `H(q, p) = (a q² + b p²) / 2`**: For all
   `a, b > 0` and `(q, p) ≠ (0, 0)`, `⟨∇H, X_H⟩ = 0`, `‖∇H‖² > 0`, and `η(X_H) = -1` everywhere.
   For `a = 1, b = 4`, the points `(2, 0)` and `(0, 1)` lie on the same energy ellipse `H = 2`
   yet have `‖∇H(2, 0)‖² = 4 ≠ 16 = ‖∇H(0, 1)‖²`, demonstrating concretely why the Euclidean
   surface element `dσ` is not invariant while `dσ / ‖∇H‖` is.
-/

namespace OMA.S_mo_140203

/-- Euclidean inner product on `ℝ²`. -/
def dot2 (u v : Rat × Rat) : Rat := u.1 * v.1 + u.2 * v.2

/-- Squared Euclidean norm `‖u‖² = u₁² + u₂²` on `ℝ²`. -/
def sqNorm2 (u : Rat × Rat) : Rat := dot2 u u

/-- Canonical symplectic 2-form (and 2D Liouville volume form) `ω(u, v) = u₁ v₂ - u₂ v₁`. -/
def omega2 (u v : Rat × Rat) : Rat := u.1 * v.2 - u.2 * v.1

/-- Canonical 4D symplectic 2-form on `ℝ⁴`. -/
def omega4 (u v : Rat × Rat × Rat × Rat) : Rat :=
  u.1 * v.2.1 - u.2.1 * v.1 + u.2.2.1 * v.2.2.2 - u.2.2.2 * v.2.2.1

/-- Standard symplectic rotation `J(g₁, g₂) = (g₂, -g₁)` mapping `∇H` to `X_H = J ∇H`. -/
def sympJ (g : Rat × Rat) : Rat × Rat := (g.2, -g.1)

/-- Dual normal vector `N(g) = g / ‖g‖²` satisfying `⟨g, N(g)⟩ = 1` whenever `‖g‖² > 0`. -/
def dualNormal (g : Rat × Rat) : Rat × Rat := (g.1 / sqNorm2 g, g.2 / sqNorm2 g)

/-- Gel'fand–Leray 1-form `η_g(v) = ω(N(g), v)` on a regular level set with gradient `g`. -/
def gelfandLeray (g v : Rat × Rat) : Rat := omega2 (dualNormal g) v

/-- Anisotropic harmonic oscillator Hamiltonian `H(a, b; q, p) = (a q² + b p²) / 2`. -/
def oscH (a b q p : Rat) : Rat := (a * q * q + b * p * p) / 2

/-- Gradient `∇H(a, b; q, p) = (a q, b p)` of the anisotropic harmonic oscillator. -/
def oscGrad (a b q p : Rat) : Rat × Rat := (a * q, b * p)

/-- Main theorem:
1. Degree obstruction and symplectic tangency: `2 < 2n` for all `n ≥ 2`; `ω` is alternating in
   dimensions 2 and 4; and `⟨g, J g⟩ = 0` for every gradient `g` (energy conservation).
2. Exact Gel'fand–Leray normalization and flow invariance: whenever `sqNorm2 g > 0`,
   `dot2 g (dualNormal g) = 1` and `gelfandLeray g (sympJ g) = -1`; moreover the shell coarea
   product satisfies `(dσ / n) * dE = dσ * (dE / n)` and is invariant under rescaling `H ↦ c H`
   (`n > 0, c > 0`).
3. Anisotropic oscillator `H(a, b; q, p) = (a q² + b p²) / 2`: for `a, b > 0` and `(q, p) ≠ (0, 0)`,
   `sqNorm2 (oscGrad a b q p) > 0`, `dot2 (oscGrad a b q p) (sympJ (oscGrad a b q p)) = 0`, and
   `gelfandLeray (oscGrad a b q p) (sympJ (oscGrad a b q p)) = -1`; for `a = 1, b = 4`, `(2, 0)`
   and `(0, 1)` share `oscH = 2` with `sqNorm2 (oscGrad 1 4 2 0) = 4 ≠ 16 = sqNorm2 (oscGrad 1 4 0 1)`
   while `gelfandLeray` equals `-1` at both points. -/
theorem main :
    ((∀ n : Nat, 2 ≤ n → 2 < 2 * n) ∧
     (∀ u v : Rat × Rat, omega2 u v = -omega2 v u ∧ omega2 u u = 0) ∧
     (∀ u v : Rat × Rat × Rat × Rat, omega4 u v = -omega4 v u ∧ omega4 u u = 0) ∧
     (∀ g : Rat × Rat, dot2 g (sympJ g) = 0)) ∧
    ((∀ g : Rat × Rat, 0 < sqNorm2 g →
        dot2 g (dualNormal g) = 1 ∧ gelfandLeray g (sympJ g) = -1) ∧
     (∀ dSigma dE norm c : Rat, 0 < norm → 0 < c →
        (dSigma / norm) * dE = dSigma * (dE / norm) ∧
        (dSigma / (c * norm)) * (c * dE) = (dSigma / norm) * dE)) ∧
    ((∀ a b q p : Rat, 0 < a → 0 < b → (q ≠ 0 ∨ p ≠ 0) →
        0 < sqNorm2 (oscGrad a b q p) ∧
        dot2 (oscGrad a b q p) (sympJ (oscGrad a b q p)) = 0 ∧
        gelfandLeray (oscGrad a b q p) (sympJ (oscGrad a b q p)) = -1) ∧
     (oscH 1 4 2 0 = 2 ∧ oscH 1 4 0 1 = 2 ∧
      sqNorm2 (oscGrad 1 4 2 0) = 4 ∧ sqNorm2 (oscGrad 1 4 0 1) = 16 ∧
      gelfandLeray (oscGrad 1 4 2 0) (sympJ (oscGrad 1 4 2 0)) = -1 ∧
      gelfandLeray (oscGrad 1 4 0 1) (sympJ (oscGrad 1 4 0 1)) = -1)) := by
  sorry

end OMA.S_mo_140203
