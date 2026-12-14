import Mathlib
/-! # How to make sense of the Euler Lagrange equations for an infinite action?
https://mathoverflow.net/questions/293104 -/
namespace OMA.S_mo_293104
open MeasureTheory
open scoped ContDiff
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable def jet {n} (q : ℝ → E n) (t : ℝ) := (t,q t,deriv q t)
noncomputable def force {n} (L : ℝ × E n × E n → ℝ) (q : ℝ → E n) (t : ℝ) (w : E n) := fderiv ℝ L (jet q t) (0,w,0)
noncomputable def mom {n} (L : ℝ × E n × E n → ℝ) (q : ℝ → E n) (w : E n) (t : ℝ) := fderiv ℝ L (jet q t) (0,0,w)
noncomputable def diffAction {n} (L : ℝ × E n × E n → ℝ) (q : ℝ → E n) (w : E n) (h : ℝ → ℝ) (a b s : ℝ) := ∫ t in a..b, (L (t,q t + (s*h t) • w,deriv q t + (s*deriv h t) • w) - L (jet q t))
theorem main : ∀ (n : ℕ) (hn : 0 < n) (L : ℝ × E n × E n → ℝ) (q : ℝ → E n), ContDiff ℝ ∞ L → ContDiff ℝ ∞ q → ((∀ (w : E n) (h : ℝ → ℝ) (a b : ℝ), ContDiff ℝ ∞ h → HasCompactSupport h → tsupport h ⊆ Set.Ioo a b → HasDerivAt (diffAction L q w h a b) 0 0) ↔ ∀ t w, force L q t w = deriv (mom L q w) t) := by sorry
end OMA.S_mo_293104
