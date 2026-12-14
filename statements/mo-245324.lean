import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Star.Module

/-!
# Spectral projections and commutator decomposition for a self-adjoint involution

Source: https://mathoverflow.net/questions/245324 (question body).

The question considers a Fredholm module `(π, H, F)` where `F` is a self-adjoint bounded operator
on a complex Hilbert space with `F ^ 2 = 1`, and studies the Chern character built from
commutators `[F, a] = F * a - a * F`.

We formalize the algebraic spectral decomposition of a self-adjoint involution `F` in any complex
`*-algebra` `A` (`[Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]`): setting
`P₊ = ((1 / 2 : ℂ) • (1 + F))` and `P₋ = ((1 / 2 : ℂ) • (1 - F))`, we prove that
1. `P₊` and `P₋` are complementary self-adjoint projections:
   `P₊ * P₊ = P₊`, `P₋ * P₋ = P₋`, `star P₊ = P₊`, `star P₋ = P₋`,
   `P₊ + P₋ = 1`, `P₊ * P₋ = 0`, `P₋ * P₊ = 0`, and `P₊ - P₋ = F`;
2. for every `a : A`, the commutator decomposes as
   `F * a - a * F = (2 : ℂ) • (P₊ * a * P₋ - P₋ * a * P₊)`.

Conventions: `A` is a complex `*-algebra` (specializing to `B(H)` on a complex Hilbert space `H`).

Credit: @yhay81

Not stated here: compactness of `[F, π(a)]`, Schatten ideals `S^p`, grading operators `γ`,
and injectivity of the Chern character in periodic cyclic cohomology.
-/

namespace OMA.S_mo_245324

theorem main :
    ∀ (A : Type) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (F : A),
      star F = F → F * F = 1 →
      let Pplus : A := ((1 / 2 : ℂ) • (1 + F))
      let Pminus : A := ((1 / 2 : ℂ) • (1 - F))
      Pplus * Pplus = Pplus ∧
      Pminus * Pminus = Pminus ∧
      star Pplus = Pplus ∧
      star Pminus = Pminus ∧
      Pplus + Pminus = 1 ∧
      Pplus * Pminus = 0 ∧
      Pminus * Pplus = 0 ∧
      Pplus - Pminus = F ∧
      ∀ a : A, F * a - a * F = (2 : ℂ) • (Pplus * a * Pminus - Pminus * a * Pplus) := by
  sorry

end OMA.S_mo_245324
