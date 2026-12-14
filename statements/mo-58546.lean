import Mathlib

/-!
# Rigidity of Diophantine torus translations

Source: https://mathoverflow.net/questions/58546
Credit: @meat-daemon-404

Let `T_a : x ↦ x + a` be a Diophantine translation on the torus `𝕋^d` (`d > 1`).
Let `h` be a `C^1` diffeomorphism of `𝕋^d` such that `g = h ∘ T_a ∘ h⁻¹` is `C^∞`.
Is it true that `h` is `C^∞`?
-/

namespace OMA.S_mo_58546

/-- A translation vector `a ∈ ℝ^d` is Diophantine (on `𝕋^d = ℝ^d / ℤ^d`) if there exist
`C > 0` and `τ > 0` such that `|k · a - m| ≥ C / (∑ i, |k i|)^τ` for all `k ∈ ℤ^d \ {0}`
and all `m ∈ ℤ`. -/
def IsDiophantine {d : ℕ} (a : Fin d → ℝ) : Prop :=
  ∃ (C τ : ℝ), 0 < C ∧ 0 < τ ∧
    ∀ (k : Fin d → ℤ), k ≠ 0 → ∀ (m : ℤ),
      C / (∑ i : Fin d, (|(k i : ℝ)|)) ^ τ ≤ |(∑ i : Fin d, (k i : ℝ) * a i) - (m : ℝ)|

/-- A `ℤ^d`-equivariant lift of a `C^1` diffeomorphism of `𝕋^d = ℝ^d / ℤ^d`. -/
def IsTorusC1DiffeoLift {d : ℕ} (h hInv : (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  ContDiff ℝ 1 h ∧
  ContDiff ℝ 1 hInv ∧
  (∀ x, hInv (h x) = x) ∧
  (∀ x, h (hInv x) = x) ∧
  (∀ (x : Fin d → ℝ) (k : Fin d → ℤ), h (fun i => x i + (k i : ℝ)) = fun i => h x i + (k i : ℝ))

theorem main :
    ∀ (d : ℕ), 1 < d →
    ∀ (a : Fin d → ℝ), IsDiophantine a →
    ∀ (h hInv : (Fin d → ℝ) → (Fin d → ℝ)),
      IsTorusC1DiffeoLift h hInv →
      ContDiff ℝ ⊤ (fun x => h (fun i => hInv x i + a i)) →
      ContDiff ℝ ⊤ h := by
  sorry

end OMA.S_mo_58546
