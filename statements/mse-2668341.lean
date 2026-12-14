import Mathlib

/-!
# Fatou and Julia analogues for a projected reciprocal power

Source: https://math.stackexchange.com/questions/2668341

The post asks whether the map sending `z` to
`sin(D) * Im(1/(z+1)^t) + i * cos(D) * Re(1/(z+1)^t)`
admits Fatou and Julia analogues despite the lack of complex rationality.
The post samples natural-number depths and also considers the continuous angle
`D` modulo `2π`. Here `D` is real and `t` is a positive integer.

For each fixed pair of parameters, define the Fatou analogue as the largest open
set on which all forward iterates are defined and form an equicontinuous family
for the Euclidean metric. Its complement in the phase plane is the Julia analogue.
We prove backward invariance of the Fatou analogue off the pole, and complete
invariance there when both coordinate multipliers are nonzero. At `D = 0, t = 1`
the whole punctured plane is Fatou, even though the map has no continuous extension
across the puncture with values in the Riemann sphere. The parameter plot in the
post varies `D,t` with the starting point fixed, whereas these sets fix `D,t`
and vary the starting point.
-/

namespace OMA.S_mse_2668341

open scoped OnePoint

noncomputable def step (D : ℝ) (t : ℕ) (z : ℂ) : ℂ :=
  let w := 1 / (z + 1) ^ t
  ⟨w.im * Real.sin D, w.re * Real.cos D⟩

/-- The iterate at the pole uses Lean's total division only as a placeholder.
An orbit is defined precisely when it never encounters the pole. -/
def orbitDefined (D : ℝ) (t : ℕ) (z : ℂ) : Prop :=
  ∀ n : ℕ, (step D t)^[n] z ≠ -1

def fatou (D : ℝ) (t : ℕ) : Set ℂ :=
  interior {z | orbitDefined D t z ∧ EquicontinuousAt (fun n => (step D t)^[n]) z}

def julia (D : ℝ) (t : ℕ) : Set ℂ := (fatou D t)ᶜ

theorem main :
    (∀ (D : ℝ) (t : ℕ), 0 < t →
      IsOpen (fatou D t) ∧ IsClosed (julia D t) ∧
        (∀ z : ℂ, z ≠ -1 → step D t z ∈ fatou D t → z ∈ fatou D t) ∧
        (Real.sin D ≠ 0 → Real.cos D ≠ 0 →
          ∀ z : ℂ, z ≠ -1 → (step D t z ∈ julia D t ↔ z ∈ julia D t))) ∧
    fatou 0 1 = ({(-1 : ℂ)} : Set ℂ)ᶜ ∧
    julia 0 1 = {(-1 : ℂ)} ∧
    ¬ ∃ g : ℂ → OnePoint ℂ, ContinuousAt g (-1) ∧
      ∀ z : ℂ, z ≠ -1 → g z = (step 0 1 z : OnePoint ℂ) := by
  sorry

end OMA.S_mse_2668341
