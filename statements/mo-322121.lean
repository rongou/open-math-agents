import Mathlib
/-! # On the Puppe sequence for the cofibration induced by the inclusion of skeleta
https://mathoverflow.net/questions/322121 -/
namespace OMA.S_mo_322121
open scoped unitInterval
open ContinuousMap
universe u
/-- A pushout model for adjoining a cone: the cylinder starts on the inclusion and ends at a vertex. -/
structure ConeModel {A X : Type u} [TopologicalSpace A] [TopologicalSpace X] (i : C(A,X)) (M : Type u) [TopologicalSpace M] where
  j : C(X,M)
  line : C(I × A,M)
  tip : M
  bot : ∀ a, line (0,a) = j (i a)
  top : ∀ a, line (1,a) = tip
  cover : ∀ m, m = tip ∨ (∃ x, m = j x) ∨ ∃ t a, m = line (t,a)
  glue : ∀ {Y : Type u} [TopologicalSpace Y] (f : C(X,Y)) (g : C(I × A,Y)) (v : Y), (∀ a, g (0,a) = f (i a)) → (∀ a, g (1,a) = v) → ∃ h : C(M,Y), (∀ x, h (j x) = f x) ∧ (∀ t a, h (line (t,a)) = g (t,a)) ∧ h tip = v
/-- Model for X with A collapsed to the basepoint. -/
structure Collapse {A X : Type u} [TopologicalSpace A] [TopologicalSpace X] (i : C(A,X)) (Q : Type u) [TopologicalSpace Q] where
  q : C(X,Q)
  pt : Q
  eqpt : ∀ a, q (i a) = pt
  cover : ∀ y, y = pt ∨ ∃ x, y = q x
  liftMap : ∀ {Y : Type u} [TopologicalSpace Y] (f : C(X,Y)) (v : Y), (∀ a, f (i a) = v) → ∃ h : C(Q,Y), (∀ x, h (q x) = f x) ∧ h pt = v
/-- Homotopy extension, the cofibration property of the skeletal inclusion. -/
def HEP {A X : Type u} [TopologicalSpace A] [TopologicalSpace X] (i : C(A,X)) := ∀ {Y : Type u} [TopologicalSpace Y] (f : C(X,Y)) (g : C(I × A,Y)), (∀ a, g (0,a) = f (i a)) → ∃ H : C(I × X,Y), (∀ x, H (0,x) = f x) ∧ ∀ t a, H (t,i a) = g (t,a)
theorem main : ∀ {A X M Q S : Type u} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace Q] [TopologicalSpace S] (i : C(A,X)), HEP i → ∀ (c : ConeModel i M) (d : Collapse i Q) (s : ConeModel (ContinuousMap.const A PUnit.unit) S) (p : C(M,Q)) (b : C(M,S)), (∀ x, p (c.j x) = d.q x) → (∀ t a, p (c.line (t,a)) = d.pt) → p c.tip = d.pt → (∀ x, b (c.j x) = s.j PUnit.unit) → (∀ t a, b (c.line (t,a)) = s.line (t,a)) → b c.tip = s.tip → ∃ (F : C(I × X,S)) (δ : C(Q,S)) (r : C(Q,M)), (∀ x, F (0,x) = s.j PUnit.unit) ∧ (∀ t a, F (t,i a) = s.line (t,a)) ∧ (∀ x, δ (d.q x) = F (1,x)) ∧ δ d.pt = s.tip ∧ δ = b.comp r ∧ (p.comp r).Homotopic (ContinuousMap.id Q) ∧ (r.comp p).Homotopic (ContinuousMap.id M) := by sorry
end OMA.S_mo_322121
