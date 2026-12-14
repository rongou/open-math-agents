import Mathlib

namespace OMA.S_mo_376682

/-- Equivalence relation identifying the two basepoints in `X ⊕ X` to form `X ∨ X`. -/
def wedgeRel (X : Type) (x0 : X) : X ⊕ X → X ⊕ X → Prop :=
  fun a b => a = b ∨ (a = Sum.inl x0 ∧ b = Sum.inr x0) ∨ (a = Sum.inr x0 ∧ b = Sum.inl x0)

/-- Setoid defining the wedge sum `X ∨ X`. -/
def wedgeSetoid (X : Type) (x0 : X) : Setoid (X ⊕ X) where
  r := wedgeRel X x0
  iseqv :=
    ⟨fun _ => Or.inl rfl,
     fun h => by
       rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
       · exact Or.inl rfl
       · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
       · exact Or.inr (Or.inl ⟨rfl, rfl⟩),
     fun h1 h2 => by
       rcases h1 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
       · exact h2
       · rcases h2 with rfl | ⟨h, _⟩ | ⟨_, rfl⟩
         · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
         · cases h
         · exact Or.inl rfl
       · rcases h2 with rfl | ⟨_, rfl⟩ | ⟨h, _⟩
         · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
         · exact Or.inl rfl
         · cases h⟩

/-- The wedge sum `X ∨ X` of a pointed space `(X, x0)` with itself. -/
def Wedge (X : Type) (x0 : X) : Type :=
  Quotient (wedgeSetoid X x0)

/-- The quotient topology on `X ∨ X`. -/
instance instTopologicalSpaceWedge (X : Type) [TopologicalSpace X] (x0 : X) :
    TopologicalSpace (Wedge X x0) :=
  instTopologicalSpaceQuotient

/-- The basepoint of `X ∨ X`. -/
def wedgeBase (X : Type) (x0 : X) : Wedge X x0 :=
  Quotient.mk (wedgeSetoid X x0) (Sum.inl x0)

/-- The wedge map `f ∨ f : X ∨ X → Y ∨ Y` for a pointed map `f : X → Y`. -/
def wedgeMap {X Y : Type} {x0 : X} {y0 : Y} (f : X → Y) (hf : f x0 = y0) :
    Wedge X x0 → Wedge Y y0 :=
  Quotient.lift (fun s => Quotient.mk (wedgeSetoid Y y0) (Sum.map f f s)) (by
    intro a b hab
    apply Quotient.sound
    rcases hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨by simp [hf], by simp [hf]⟩)
    · exact Or.inr (Or.inr ⟨by simp [hf], by simp [hf]⟩))

/-- The homotopy fiber of a map `f : X → Y` over a basepoint `y0 : Y`. -/
def Hofib {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (y0 : Y) : Type :=
  { p : X × C(unitInterval, Y) // p.2 0 = y0 ∧ p.2 1 = f p.1 }

/-- The subspace topology on the homotopy fiber. -/
instance instTopologicalSpaceHofib {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (y0 : Y) : TopologicalSpace (Hofib f y0) :=
  instTopologicalSpaceSubtype

/-- The basepoint of the homotopy fiber of a pointed map `f : (X, x0) → (Y, y0)`. -/
def hofibBase {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (x0 : X) (y0 : Y) (hf : f x0 = y0) : Hofib f y0 :=
  ⟨(x0, ContinuousMap.const unitInterval y0), rfl, hf.symm⟩

/-- For any pointed continuous map `f : (X, x0) → (Y, y0)`, the wedge of homotopy fibers
`Hofib f ∨ Hofib f` embeds continuously and injectively into `Hofib (f ∨ f)`, preserving
the basepoint. -/
theorem main :
    ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
      (x0 : X) (y0 : Y) (f : X → Y) (hf : f x0 = y0),
      ∃ Φ : Wedge (Hofib f y0) (hofibBase f x0 y0 hf) →
            Hofib (wedgeMap f hf) (wedgeBase Y y0),
        Continuous Φ ∧
        Function.Injective Φ ∧
        Φ (wedgeBase (Hofib f y0) (hofibBase f x0 y0 hf)) =
          hofibBase (wedgeMap f hf) (wedgeBase X x0) (wedgeBase Y y0)
            (by
              change Quotient.mk (wedgeSetoid Y y0) (Sum.inl (f x0)) = wedgeBase Y y0
              rw [hf]; rfl) := by
  sorry

end OMA.S_mo_376682
