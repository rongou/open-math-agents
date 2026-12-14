import Mathlib

/-!
# Weighted discrete sine coefficients on midpoint grids

Source: https://mathoverflow.net/questions/250904

Use point samples of a temperature on the unit square. At the printed eigenvalue
scale, `N^2 * 2 sin (π k / (2N))`, the admissible functions are exactly those
that vanish at every midpoint sample. Continuity on the closed square extends
this vanishing to the entire square. For the separately displayed polynomial
weight, the equivalent test uses the second-difference stencil with odd
reflection at both endpoints.
-/

noncomputable section
open scoped BigOperators

namespace OMA.S_mo_250904

def midpoint (N : ℕ) (k : Fin N) : ℝ := ((k.val : ℝ) + 1 / 2) / N

def mode (N : ℕ) (i k : Fin N) : ℝ :=
  Real.sin (Real.pi * (i.val + 1 : ℝ) * midpoint N k)

def sample (N : ℕ) (f : ℝ × ℝ → ℝ) (k l : Fin N) : ℝ :=
  f (midpoint N k, midpoint N l)

def expands (f : ℝ × ℝ → ℝ) (T : ∀ N, Fin N → Fin N → ℝ) : Prop :=
  ∀ N k l, sample N f k l = ∑ i, ∑ j, T N i j * (mode N i k * mode N j l)

/-- The midpoint grids determine the values constrained by the printed energy. -/
def VanishesOnMidpoints (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ N k l, sample N f k l = 0

def unitSquare : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1

def gamma (N : ℕ) (i : Fin N) : ℝ :=
  2 * Real.sin (Real.pi * (i.val + 1 : ℝ) / (2 * N))

def printedScale (N : ℕ) (i : Fin N) : ℝ := (N : ℝ)^2 * gamma N i

def PrintedComparable (lambda : ∀ N, Fin N → ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ ∀ N, 2 ≤ N → ∀ i,
    a * printedScale N i ≤ lambda N i ∧ lambda N i ≤ b * printedScale N i

def eigenEnergy {N : ℕ} (a : Fin N → ℝ) (t : Fin N → Fin N → ℝ) : ℝ :=
  ∑ i, ∑ j, t i j ^ 2 * (a j ^ 2 * (a i + a j) ^ 3)

def uniform (v : ℕ → ℝ) : Prop := ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → v N ≤ C

def entry (N : ℕ) (v : Fin N → ℝ) (k : Fin N) : ℝ :=
  (N : ℝ)^2 *
    (2 * v k -
      (if h : k.val = 0 then -v k else v ⟨k.val - 1, by omega⟩) -
      (if h : k.val + 1 < N then v ⟨k.val + 1, h⟩ else -v k))

def dx {N : ℕ} (v : Fin N → Fin N → ℝ) (k l : Fin N) : ℝ :=
  entry N (fun i => v i l) k

def dy {N : ℕ} (v : Fin N → Fin N → ℝ) (k l : Fin N) : ℝ :=
  entry N (v k) l

def dsum {N : ℕ} (v : Fin N → Fin N → ℝ) : Fin N → Fin N → ℝ :=
  dx v + dy v

def stencilEnergy (N : ℕ) (v : Fin N → Fin N → ℝ) : ℝ :=
  (∑ k, ∑ l, v k l * dy (dy (dsum (dsum (dsum v)))) k l) / (N : ℝ)^2

theorem main :
    (∀ (f : ℝ × ℝ → ℝ) (lambda : ∀ N, Fin N → ℝ), PrintedComparable lambda →
      ((∃ T : ∀ N, Fin N → Fin N → ℝ,
        expands f T ∧ uniform (fun N => eigenEnergy (lambda N) (T N))) ↔
        VanishesOnMidpoints f)) ∧
    (∀ f : ℝ × ℝ → ℝ, ContinuousOn f unitSquare →
      (VanishesOnMidpoints f ↔ ∀ p ∈ unitSquare, f p = 0)) ∧
    (∀ (f : ℝ × ℝ → ℝ) (T : ∀ N, Fin N → Fin N → ℝ), expands f T →
      (uniform (fun N => eigenEnergy (fun i : Fin N => (i.val + 1 : ℝ)^2) (T N)) ↔
        uniform (fun N => stencilEnergy N (sample N f)))) := by
  sorry

end OMA.S_mo_250904
