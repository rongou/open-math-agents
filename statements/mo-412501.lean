import Mathlib

/-!
# Splitting of induced module

Source: https://mathoverflow.net/questions/412501
Credit: @marcusbuffett

Take the complex upper unitriangular three-by-three group G, writing
its entries above the diagonal as (a,t,b) in positions (1,2),(2,3),(1,3).
Let K be the subgroup t = 0, acting on V = ℂ² by (u,v) ↦ (u+bv,v).
The representatives (0,t,0) trivialize the associated bundle over
G/K = 𝔸¹, so the induced module consists of two polynomial coordinates.
Conjugating (a,0,b) by the inverse of (0,t,0) replaces b by b+at. Thus its action on
sections uses the same shear with coefficient b+aX. Evaluation at
zero is a surjective K-map with no equivariant section.
-/

open Polynomial

namespace OMA.S_mo_412501

def fiberAction (_a b : ℂ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (v.1 + b * v.2, v.2)

noncomputable def sectionAction (a b : ℂ) (s : Polynomial ℂ × Polynomial ℂ) :
    Polynomial ℂ × Polynomial ℂ :=
  (s.1 + (C b + C a * X) * s.2, s.2)

noncomputable def evaluate (s : Polynomial ℂ × Polynomial ℂ) : ℂ × ℂ :=
  (s.1.eval 0, s.2.eval 0)

theorem main :
    Function.Surjective evaluate ∧
    (∀ a b s, evaluate (sectionAction a b s) = fiberAction a b (evaluate s)) ∧
    ¬ ∃ f : (ℂ × ℂ) → Polynomial ℂ × Polynomial ℂ,
      Function.RightInverse f evaluate ∧
      (∀ a b v, f (fiberAction a b v) = sectionAction a b (f v)) := by
  sorry

end OMA.S_mo_412501
