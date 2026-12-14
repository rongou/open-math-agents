import Mathlib

/-!
# Schur functions on the unit torus

Source: https://mathoverflow.net/questions/324975 (gondolf).
Formalization credit: @by14.

The question asks for bounds in the distance parameter `u` and does not specify
optimal constants. We give explicit bounds for each of its two regimes. We use
the semistandard-tableau formula for the Schur polynomial (Stanley, Enumerative
Combinatorics, vol. 2, §7.10). This is the polynomial extension of the source's
alternant quotient and also gives its values when coordinates coincide.
-/

namespace OMA.S_mo_324975

/-- A column contains each of its entries once, read in increasing order. -/
abbrev Filling (w d : ℕ) := Fin w → Finset (Fin d)

/-- Number of entries of a column strictly below the alphabet cutoff `k`. -/
def below {d : ℕ} (C : Finset (Fin d)) (k : ℕ) : ℕ :=
  (C.filter (fun x => x.val < k)).card

/-- `h` gives column heights. For every alphabet cutoff, the cells with entries
below the cutoff form a left-justified diagram, which says rows increase weakly. -/
def Valid {w d : ℕ} (h : Fin w → ℕ) (T : Filling w d) : Prop :=
  (∀ c, (T c).card = h c) ∧
    ∀ c e, c < e → ∀ k : ℕ, below (T e) k ≤ below (T c) k

noncomputable def tabs (d : ℕ) {w : ℕ} (h : Fin w → ℕ) : Finset (Filling w d) := by
  classical
  exact Finset.univ.filter (Valid h)

noncomputable def weight {w d : ℕ} (t : Fin d → ℂ) (T : Filling w d) : ℂ :=
  ∏ c, ∏ x ∈ T c, t x

/-- The tableau sum for the Schur polynomial, with the empty product convention. -/
noncomputable def schur {w d : ℕ} (h : Fin w → ℕ) (t : Fin d → ℂ) : ℂ :=
  ∑ T ∈ tabs d h, weight t T

/-- `D` is the value at the identity and `n` the size of the partition. The
universal upper bound holds for every torus point. The near-diagonal lower bound
approaches `D` quadratically. In the separated regime the upper bound improves
strictly when the diagram fits in `d` rows and has a column of intermediate
height. The excluded shapes give the zero polynomial or determinant powers. -/
theorem main : ∀ {w d : ℕ} (h : Fin w → ℕ), Antitone h →
    ∀ (t : Fin d → ℂ), (∀ i, ‖t i‖ = 1) → ∀ u : ℝ, 0 ≤ u →
      let D : ℝ := (tabs d h).card
      let n : ℝ := ∑ c, (h c : ℝ)
      ‖schur h t‖ ≤ D ∧
      ((∀ i j, ‖t i - t j‖ < u) → D * (1 - (n * u) ^ 2 / 2) ≤ ‖schur h t‖) ∧
      ((∀ c, h c ≤ d) → (∃ c, 0 < h c ∧ h c < d) →
        (∃ i j, u < ‖t i - t j‖) → ‖schur h t‖ ≤ D - 2 + Real.sqrt (4 - u ^ 2)) := by
  sorry

end OMA.S_mo_324975
