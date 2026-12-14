import Mathlib
/-! # Extremal metric for image of a curve family
https://mathoverflow.net/questions/322509

Use unit-square parameters (s,t) on the open rectangle via (s,t) ↦ (w*s,t).
Admissibility uses arclength on the full open horizontal or vertical crossings.
The area energy includes the Jacobian w. Only finite-energy competitors matter.
-/
namespace OMA.S_mo_322509
open MeasureTheory Set
abbrev I := Ioo (0 : ℝ) 1
noncomputable def m := volume.restrict I
noncomputable def area := m.prod m
abbrev Density := ℝ × ℝ → ℝ
def Adm (w : ℝ) (horizontal : Bool) (r : Density) : Prop :=
  Measurable r ∧ (∀ p ∈ I ×ˢ I, 0 ≤ r p) ∧ Integrable (fun p => r p ^ 2) area ∧
  (if horizontal then ∀ t ∈ I, 1 ≤ w * ∫ s, r (s,t) ∂m
   else ∀ s ∈ I, 1 ≤ ∫ t, r (s,t) ∂m)
noncomputable def energy (w : ℝ) (r : Density) := w * ∫ p, r p ^ 2 ∂area
def Extr (w : ℝ) (h : Bool) (r : Density) := Adm w h r ∧ ∀ q, Adm w h q → energy w r ≤ energy w q
theorem main : Extr 1 true (fun _ => 1) ∧ Extr 1 false (fun _ => 1) ∧
  Extr 2 true (fun _ => 1/2) ∧ Extr 2 false (fun _ => 1) ∧
  ¬ ∃ r, Extr 2 true r ∧ Extr 2 false r := by sorry
end OMA.S_mo_322509
