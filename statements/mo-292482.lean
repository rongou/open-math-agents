import Mathlib
/-! # Gagliardo-Nirenberg inequality on annuli
https://mathoverflow.net/questions/292482 -/
namespace OMA.S_mo_292482
open MeasureTheory Set
abbrev E : ℕ → Type
  | 0 => ℝ
  | 1 => ℝ
  | n+2 => EuclideanSpace ℝ (Fin (n+2))
noncomputable instance (n : ℕ) : NormedAddCommGroup (E n) := by cases n with | zero => exact inferInstanceAs (NormedAddCommGroup ℝ) | succ n => cases n with | zero => exact inferInstanceAs (NormedAddCommGroup ℝ) | succ n => exact inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin (n+2))))
noncomputable instance (n : ℕ) : NormedSpace ℝ (E n) := by cases n with | zero => exact inferInstanceAs (NormedSpace ℝ ℝ) | succ n => cases n with | zero => exact inferInstanceAs (NormedSpace ℝ ℝ) | succ n => exact inferInstanceAs (NormedSpace ℝ (EuclideanSpace ℝ (Fin (n+2))))
noncomputable instance (n : ℕ) : MeasureSpace (E n) := by cases n with | zero => exact inferInstanceAs (MeasureSpace ℝ) | succ n => cases n with | zero => exact inferInstanceAs (MeasureSpace ℝ) | succ n => exact inferInstanceAs (MeasureSpace (EuclideanSpace ℝ (Fin (n+2))))
noncomputable def ann {n} (r R : ℝ) : Set (E n) := {x | r < ‖x‖ ∧ ‖x‖ < R}
noncomputable def L {X : Type} [MeasureSpace X] (D : Set X) (s : ℝ) (u : X → ℝ) := (∫ x in D, |u x| ^ s) ^ (1/s)
theorem main : ∀ (d : ℕ), 1 ≤ d → ∀ (r R p q a τ : ℝ), 0 < r → r < R → 1 ≤ p → 1 ≤ q → a ∈ Icc 0 1 → 0 < τ → 1/τ = a*(1/p-1/d)+(1-a)/q → ∃ C : ℝ, 0 < C ∧ ∀ u : E d → ℝ, ContDiffOn ℝ 1 u (closure (ann r R)) → let D := ann (n := d) r R; let m := (∫ x in D, u x) / (volume D).toReal; L D τ (fun x => u x - m) ≤ C * L D p (fun x => ‖fderiv ℝ u x‖) ^ a * L D q (fun x => u x - m) ^ (1-a) := by sorry
end OMA.S_mo_292482
