import Mathlib

/-! # Riemannian metrics realizable as hypersurfaces both in Euclidean and spherical spaces
https://mathoverflow.net/questions/482083 -/
namespace OMA.S_mo_482083
open scoped ContDiff
noncomputable section
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
def Surface {n : ℕ} (p : E n × ℝ) : Prop := ‖p.1‖ ^ 2 + p.2 ^ 2 = 1
def eMap {n : ℕ} (h : ℝ → ℝ) (p : E n × ℝ) : E n × ℝ := ((2 : ℝ) • p.1, h p.2)
def sMap {n : ℕ} (b : ℝ → ℝ) (p : E n × ℝ) : (E n × ℝ) × ℝ := (((2 : ℝ) • p.1, p.2), b p.2)
theorem main : ∀ n : ℕ, 3 ≤ n → ∀ R : ℝ, 2 < R → ∃ h b : ℝ → ℝ,
    ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ b ∧ StrictMono h ∧
    (∀ t, 0 < deriv h t) ∧
    (∀ p : E n × ℝ, Surface p → ‖(sMap b p).1.1‖ ^ 2 + (sMap b p).1.2 ^ 2 + (sMap b p).2 ^ 2 = R ^ 2) ∧
    (∀ (p v : E n × ℝ),
      ‖(fderiv ℝ (eMap h) p v).1‖ ^ 2 + (fderiv ℝ (eMap h) p v).2 ^ 2 =
      ‖(fderiv ℝ (sMap b) p v).1.1‖ ^ 2 + (fderiv ℝ (sMap b) p v).1.2 ^ 2 + (fderiv ℝ (sMap b) p v).2 ^ 2) ∧
    (1 / 4 : ℝ) ≠ 1 / (deriv h 0) ^ 2 := by sorry
end
end OMA.S_mo_482083
