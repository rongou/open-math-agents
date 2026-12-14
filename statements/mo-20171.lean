import Mathlib

/-!
# Approximating a multiple sum with an integral

Source: https://mathoverflow.net/questions/20171
Credit: @marcusbuffett

Compare each lattice summand with the integral over the unit box
anchored at its lattice point. If the oscillation of g on those
boxes relative to the anchor is at most L, the integral over the
nonnegative simplex of size n is at most exp(L) times the sum.
The sum is at most exp(L) times the integral over the simplex of
size n+m, where m is the number of coordinates.
-/

open MeasureTheory Set

namespace OMA.S_mo_20171

def simplex (m : ℕ) (t : ℝ) : Set (Fin m → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ t}

abbrev Grid (m n : ℕ) := {a : Fin m → Fin (n + 1) // ∑ i, (a i : ℕ) ≤ n}

def anchor {m n : ℕ} (a : Grid m n) : Fin m → ℝ :=
  fun i ↦ (a.val i : ℕ)

def cell {m n : ℕ} (a : Grid m n) : Set (Fin m → ℝ) :=
  Set.univ.pi (fun i ↦ Set.Ico (anchor a i) (anchor a i + 1))

theorem main : ∀ (m n : ℕ) (g : (Fin m → ℝ) → ℝ) (L : ℝ),
    Measurable g →
    (∀ (a : Grid m n) (x : Fin m → ℝ), x ∈ cell a → |g x - g (anchor a)| ≤ L) →
    let f := fun x ↦ ENNReal.ofReal (Real.exp (g x))
    let S := ∑ a : Grid m n, f (anchor a)
    let M := ENNReal.ofReal (Real.exp L)
    (∫⁻ x in simplex m n, f x) ≤ M * S ∧
      S ≤ M * (∫⁻ x in simplex m ((n : ℝ) + m), f x) := by
  sorry

end OMA.S_mo_20171
