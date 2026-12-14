import Mathlib

/-! # What useful admissible rules does ZFC have beyond the deduction theorem?
https://mathoverflow.net/questions/219929 -/

namespace OMA.S_mo_219929

inductive Formula (R : Type) where
  | rel : R → List ℕ → Formula R
  | bot : Formula R
  | imp : Formula R → Formula R → Formula R
  | all : ℕ → Formula R → Formula R
  | ex : ℕ → Formula R → Formula R

def Formula.fv {R : Type} : Formula R → Finset ℕ
  | .rel _ xs => xs.toFinset
  | .bot => ∅
  | .imp p q => p.fv ∪ q.fv
  | .all x p | .ex x p => p.fv.erase x

def Fresh {R : Type} (x : ℕ) (G : Set (Formula R)) : Prop :=
  ∀ p ∈ G, x ∉ p.fv

/-- A relational first-order Hilbert fragment extensible by any fixed set
of axiom instances `T`. Generalization is restricted on local assumptions. -/
inductive Derives {R : Type} (T G : Set (Formula R)) : Formula R → Prop where
  | hyp {p} : p ∈ G → Derives T G p
  | ax {p} : p ∈ T → Derives T G p
  | k (p q) : Derives T G (.imp p (.imp q p))
  | s (p q r) : Derives T G (.imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r)))
  | classicalCases (p q) : Derives T G (.imp (.imp p q) (.imp (.imp (.imp p .bot) q) q))
  | allImp (x p q) : x ∉ p.fv → Derives T G (.imp (.all x (.imp p q)) (.imp p (.all x q)))
  | exImp (x p q) : x ∉ q.fv → Derives T G (.imp (.all x (.imp p q)) (.imp (.ex x p) q))
  | mp {p q} : Derives T G (.imp p q) → Derives T G p → Derives T G q
  | gen {x p} : Fresh x G → Derives T G p → Derives T G (.all x p)

/-- Two admissible rules with subsidiary deductions: classical cases and
existential elimination with the eigenvariable condition. -/
theorem main : ∀ {R : Type} (T G : Set (Formula R)) (p q : Formula R),
    (Derives T (insert p G) q →
      Derives T (insert (.imp p .bot) G) q → Derives T G q) ∧
    (∀ x, Fresh x G → x ∉ q.fv → Derives T G (.ex x p) →
      Derives T (insert p G) q → Derives T G q) := by sorry

end OMA.S_mo_219929
