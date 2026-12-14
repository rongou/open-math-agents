import Mathlib

/-! # Which quandles arise as knot quandles?
Source: https://mathoverflow.net/questions/44704

We disprove the proposed universality of finite quandles using the standard
cyclic Wirtinger presentation description: the arcs of one component are ordered
cyclically, each crossing has an over-arc and a sign, and the quandle is presented
by these generators and relations (expressed by its universal property).
We allow arbitrary over-arcs, not just planar diagrams; thus the obstruction
applies in particular to knot diagrams. The one-arc presentation includes
the unknot.
-/
namespace OMA.S_mo_44704

instance trivialBool : Quandle Bool where
  act _ y := y
  self_distrib := by intros; rfl
  invAct _ y := y
  left_inv _ _ := rfl
  right_inv _ _ := rfl
  fix := rfl

/-- Signed Wirtinger relations, including the last-to-first crossing. -/
def Relations {Q : Type} [Quandle Q] (n : ℕ)
    (overArc : Fin (n + 1) → Fin (n + 1))
    (positive : Fin (n + 1) → Bool) (g : Fin (n + 1) → Q) : Prop :=
  (∀ i : Fin n,
    (if positive i.castSucc then Shelf.act (g (overArc i.castSucc)) (g i.castSucc)
     else Rack.invAct (g (overArc i.castSucc)) (g i.castSucc)) = g i.succ) ∧
  (if positive (Fin.last n) then Shelf.act (g (overArc (Fin.last n))) (g (Fin.last n))
   else Rack.invAct (g (overArc (Fin.last n))) (g (Fin.last n))) = g 0

/-- Universal-property formulation of a cyclic, one-component Wirtinger
presentation. Planarity is not imposed: this is a larger class than knot quandles. -/
def HasCyclicWirtingerPresentation (Q : Type) [Quandle Q] : Prop :=
  ∃ (n : ℕ) (g : Fin (n + 1) → Q)
    (overArc : Fin (n + 1) → Fin (n + 1)) (positive : Fin (n + 1) → Bool),
    Relations n overArc positive g ∧
    ∀ (R : Type) [Quandle R] (c : Fin (n + 1) → R),
      Relations n overArc positive c →
      ∃! f : Q → R,
        (∀ x y, f (Shelf.act x y) = Shelf.act (f x) (f y)) ∧
        ∀ i, f (g i) = c i

/-- The finite two-element trivial quandle has no one-component Wirtinger
presentation, hence cannot be the quandle of any knot. -/
theorem main : ¬ HasCyclicWirtingerPresentation Bool := by sorry

end OMA.S_mo_44704
