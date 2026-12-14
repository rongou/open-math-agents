import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Planar mappings that preserve elliptic measure

Source: https://mathoverflow.net/questions/66706
Credit: @yhay81

The question asks about generalizing conformal invariance of harmonic measure to
elliptic measure associated to a general elliptic operator `ℒ`, and Comment [0] asks
whether conformal maps fail to preserve generalized harmonic (`ℒ`-harmonic) functions /
elliptic measure. Comment [1] points out that for Brownian motion with constant drift
on the unit disc (`ℒ u = ∂_xx u + ∂_yy u + ∂_x u`), rotation by `π/2` is a conformal
automorphism of the unit disc that does NOT preserve `ℒ`-harmonicity.

We formalize the drifted elliptic operator `ℒ u (x, y) = ∂_xx u + ∂_yy u + ∂_x u` on
the open unit disc `{(x, y) ∈ ℝ² | x² + y² < 1}` and the conformal rotation
`R(x, y) = (-y, x)`. We state the claim that every `ℒ`-harmonic function `u` on the
unit disc remains `ℒ`-harmonic after composing with `R`, and disprove it via
`u(x, y) = exp(-x)` (which satisfies `ℒ u = 0`, whereas `ℒ(u ∘ R)(x, y) = exp(y) > 0`).
-/

namespace OMA.S_mo_66706

/-- The drifted Laplacian `ℒ u (x, y) = ∂_xx u + ∂_yy u + ∂_x u`. -/
noncomputable def driftedLaplacian (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun x' => deriv (fun x'' => u x'' y) x') x +
  deriv (fun y' => deriv (fun y'' => u x y'') y') y +
  deriv (fun x' => u x' y) x

/-- A function `u : ℝ → ℝ → ℝ` is `ℒ`-harmonic on the open unit disc. -/
def IsLHarmonicOnDisc (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, x ^ 2 + y ^ 2 < 1 → driftedLaplacian u x y = 0

/-- Conformal rotation of the unit disc by `π/2`: `(x, y) ↦ (-y, x)`. -/
def rot90 (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := u (-y) x

theorem main :
    ∀ u : ℝ → ℝ → ℝ, IsLHarmonicOnDisc u → IsLHarmonicOnDisc (rot90 u) := by
  sorry

end OMA.S_mo_66706
