import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Disconnected stabilizing gains for sparse static feedback

Source: https://mathoverflow.net/questions/402338

A plant with three real states has one scalar output feedback entry.
Its stabilizing gains contain zero and fifteen, but gain one is
explicitly unstable. This proves that the stabilizing set is disconnected
even with only one available gain. Stability is expressed through
the roots of the complex characteristic determinant.
-/

namespace OMA.S_mo_402338

noncomputable def closedLoop (gain : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := fun i j =>
  match i.val, j.val with
  | 0, 1 => 1
  | 1, 0 => -29 / 2
  | 1, 1 => -1
  | 1, 2 => 1
  | 2, 0 => -1 / 2
  | 2, 1 => 27 / 2
  | 2, 2 => -(gain : ℂ)
  | _, _ => 0

noncomputable def cubic (a b c : ℝ) (z : ℂ) : ℂ :=
  z ^ 3 + (a : ℂ) * z ^ 2 + (b : ℂ) * z + c

def Stable (gain : ℝ) : Prop :=
  ∀ z : ℂ, (Matrix.diagonal (fun _ => z) - closedLoop gain).det = 0 → z.re < 0

theorem main :
    (∀ (gain : ℝ) (z : ℂ),
      (Matrix.diagonal (fun _ => z) - closedLoop gain).det =
        cubic (1 + gain) (1 + gain) (1 / 2 + (29 / 2) * gain) z) ∧
    (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → c < a * b →
      ∀ z : ℂ, cubic a b c z = 0 → z.re < 0) ∧
    Stable 0 ∧ Stable 15 ∧
    (∃ z : ℂ, (Matrix.diagonal (fun _ => z) - closedLoop 1).det = 0 ∧ 0 < z.re) ∧
    ¬ IsPreconnected {gain : ℝ | Stable gain} := by
  sorry


end OMA.S_mo_402338
