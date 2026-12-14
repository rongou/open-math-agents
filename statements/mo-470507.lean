import Mathlib
/-! # Testing for weak homotopy equivalences with compact Hausdorff spaces
https://mathoverflow.net/questions/470507

Compact Hausdorff tests are strictly stronger than finite-polyhedron tests.
A sufficient class for the requested Whitehead conclusion is spaces homotopy
dominated by compact Hausdorff spaces (in particular spaces of compact Hausdorff
homotopy type). No separation hypothesis on the spaces themselves is needed.
-/
namespace OMA.S_mo_470507
/-- Bijectivity on unbased homotopy classes, expressed using representatives. -/
def Tests {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) (K : Type) [TopologicalSpace K] : Prop :=
  (∀ g : C(K,Y), ∃ h : C(K,X), (f.comp h).Homotopic g) ∧
  (∀ h j : C(K,X), (f.comp h).Homotopic (f.comp j) → h.Homotopic j)
/-- A homotopy retract of some compact Hausdorff space. -/
def CompactlyDominated (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (K : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
    (i : C(X,K)) (r : C(K,X)), (r.comp i).Homotopic (ContinuousMap.id X)
theorem main :
  (∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (f : C(X,Y)),
    (∀ (P : Type) [TopologicalSpace P] [LocallyConnectedSpace P], Tests f P) ∧
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K), ¬ Tests f K) ∧
  (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)),
    CompactlyDominated X → CompactlyDominated Y →
    (∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K], Tests f K) →
    ∃ g : C(Y,X), (g.comp f).Homotopic (ContinuousMap.id X) ∧
      (f.comp g).Homotopic (ContinuousMap.id Y)) := by sorry
end OMA.S_mo_470507
