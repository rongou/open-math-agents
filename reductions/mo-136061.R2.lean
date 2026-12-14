import OMAStatements.S_mo_136061

/-!
# Reduction R2 for mo-136061 (symmetry of minimal-area constant-width bodies)

Credit: @bigdegenenergy (reduction); original question by @Midvoy on MathOverflow.

Split by the degree bound `N`.

* H1 (classical low-degree case, `N ≤ 3`, without needing minimality or `0 < w`):
  constant width `h(θ) + h(θ + π) = w` kills the constant offset beyond `w/2` and the
  second harmonic; translating the origin to `(a₁, b₁)` removes the first harmonic;
  the remaining third harmonic `a₃ cos 3θ + b₃ sin 3θ` becomes `r cos 3θ` after the
  rotation `φ = atan2(b₃, a₃)/3`. So every admissible body is already symmetric.
* H2 (open remainder, `N ≥ 4`): several odd harmonics whose phases cannot in general be
  aligned by one rotation; minimality is genuinely needed here.

Combination: case split `N ≤ 3` or `4 ≤ N`.
-/

namespace OMA.R_mo_136061_R2

/-- Degree at most 3: every admissible constant-width body is symmetric. -/
def H1 : Prop :=
  ∀ (w : ℝ) (N : ℕ) (K : Set (ℝ × ℝ)), N ≤ 3 →
    OMA.S_mo_136061.Admissible w N K →
    ∃ (o : ℝ × ℝ) (φ : ℝ) (c : ℕ → ℝ), ∀ θ : ℝ,
      OMA.S_mo_136061.supportAt K o (φ + θ) =
        ∑ j ∈ Finset.range (N + 1), c j * Real.cos ((j : ℝ) * θ)

/-- Degree at least 4: the open remainder, where minimality must be used. -/
def H2 : Prop :=
  ∀ (w : ℝ) (N : ℕ) (K : Set (ℝ × ℝ)), 4 ≤ N →
    0 < w → OMA.S_mo_136061.Admissible w N K →
    (∀ L : Set (ℝ × ℝ), OMA.S_mo_136061.Admissible w N L →
      MeasureTheory.volume K ≤ MeasureTheory.volume L) →
    ∃ (o : ℝ × ℝ) (φ : ℝ) (c : ℕ → ℝ), ∀ θ : ℝ,
      OMA.S_mo_136061.supportAt K o (φ + θ) =
        ∑ j ∈ Finset.range (N + 1), c j * Real.cos ((j : ℝ) * θ)

theorem main : H1 → H2 → type_of% @OMA.S_mo_136061.main := by
  intro h1 h2 w N K hw hA hmin
  by_cases hN : N ≤ 3
  · exact h1 w N K hN hA
  · exact h2 w N K (by omega) hw hA hmin

end OMA.R_mo_136061_R2
