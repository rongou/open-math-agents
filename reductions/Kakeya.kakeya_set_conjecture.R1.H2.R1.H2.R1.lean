import OMAReductions.R_Kakeya_kakeya_set_conjecture_R1_H2_R1

/-!
# Low-Dimension Projection Bound (`s ≤ 1`) and Dyadic Radius Discretization for Kakeya Covers

Reduces `OMA.R_Kakeya_kakeya_set_conjecture_R1_H2_R1.H2` to strictly superlinear exponents
`1 < s < n` and dyadic ball covers of radii `(1 / 2) ^ k j`:

* `H1`: (1) unconditional lower bound `1 / 2 ≤ ∑' j, (r j) ^ s` for `0 < s ≤ 1` obtained by
  orthogonally projecting a unit segment in `F` onto its direction and applying Lebesgue measure
  subadditivity on `[0, 1]`; and (2) dyadic rounding of any positive cover `r j ∈ (0, 1]` to
  `(1 / 2) ^ k j` with `s`-weight loss at most `2 ^ s`.
* `H2`: the open core restricted to `1 < s < n` and dyadic ball covers `(1 / 2) ^ k j`.
-/

namespace OMA.R_Kakeya_kakeya_set_conjecture_R1_H2_R1_H2_R1

open MeasureTheory AffineMap Metric
open scoped ENNReal

/-- Unconditional `s ≤ 1` covering lower bound via 1D projection and dyadic radius rounding
for arbitrary positive `(0, 1]` covers. -/
def H1 : Prop :=
  (∀ {n : ℕ}, 2 ≤ n → ∀ (F : Set (EuclideanSpace ℝ (Fin n))), Kakeya.IsKakeya F →
    ∀ s : ℝ, 0 < s → s ≤ 1 →
      ∀ (x : ℕ → EuclideanSpace ℝ (Fin n)) (r : ℕ → ℝ),
        F ⊆ ⋃ j, Metric.ball (x j) (r j) → (∀ j, 0 < r j ∧ r j ≤ 1) →
        ENNReal.ofReal (1 / 2) ≤ ∑' j, ENNReal.ofReal (r j) ^ s) ∧
  (∀ {n : ℕ}, 2 ≤ n → ∀ (F : Set (EuclideanSpace ℝ (Fin n))) (s : ℝ), 0 < s →
    ∀ (x : ℕ → EuclideanSpace ℝ (Fin n)) (r : ℕ → ℝ),
      F ⊆ ⋃ j, Metric.ball (x j) (r j) → (∀ j, 0 < r j ∧ r j ≤ 1) →
      ∃ k : ℕ → ℕ,
        F ⊆ ⋃ j, Metric.ball (x j) ((1 / 2 : ℝ) ^ k j) ∧
        ∑' j, ENNReal.ofReal ((1 / 2 : ℝ) ^ k j) ^ s ≤
          ENNReal.ofReal ((2 : ℝ) ^ s) * ∑' j, ENNReal.ofReal (r j) ^ s)

/-- Open core for strictly superlinear exponents `1 < s < n` and dyadic ball covers. -/
def H2 : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ (F : Set (EuclideanSpace ℝ (Fin n))), Kakeya.IsKakeya F →
    ∀ s : ℝ, 1 < s → s < n → ∃ ε : ℝ, 0 < ε ∧
      ∀ (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ → ℕ),
        F ⊆ ⋃ j, Metric.ball (x j) ((1 / 2 : ℝ) ^ k j) →
        ENNReal.ofReal ε ≤ ∑' j, ENNReal.ofReal ((1 / 2 : ℝ) ^ k j) ^ s

theorem main : H1 → H2 → OMA.R_Kakeya_kakeya_set_conjecture_R1_H2_R1.H2 := by
  intro ⟨hlow, hdyad⟩ h2 n hn F hF s hs hsn
  by_cases hs1 : s ≤ 1
  · exact ⟨1 / 2, by norm_num, fun x r hcov hr => hlow hn F hF s hs hs1 x r hcov hr⟩
  · push Not at hs1
    obtain ⟨ε, hε, hεcov⟩ := h2 hn F hF s hs1 hsn
    have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
    refine ⟨ε / (2 : ℝ) ^ s, div_pos hε h2s_pos, fun x r hcov hr => ?_⟩
    obtain ⟨k, hkcov, hkbound⟩ := hdyad hn F s hs x r hcov hr
    have hge : ENNReal.ofReal ε ≤
        ENNReal.ofReal ((2 : ℝ) ^ s) * ∑' j, ENNReal.ofReal (r j) ^ s :=
      (hεcov x k hkcov).trans hkbound
    have hmul : ENNReal.ofReal ((2 : ℝ) ^ s) * ENNReal.ofReal (ε / (2 : ℝ) ^ s) ≤
        ENNReal.ofReal ((2 : ℝ) ^ s) * ∑' j, ENNReal.ofReal (r j) ^ s := by
      rw [← ENNReal.ofReal_mul h2s_pos.le, mul_div_cancel₀ ε h2s_pos.ne']
      exact hge
    have hne0 : ENNReal.ofReal ((2 : ℝ) ^ s) ≠ 0 := (ENNReal.ofReal_pos.mpr h2s_pos).ne'
    exact (ENNReal.mul_le_mul_iff_right hne0 ENNReal.ofReal_ne_top).mp hmul

end OMA.R_Kakeya_kakeya_set_conjecture_R1_H2_R1_H2_R1
