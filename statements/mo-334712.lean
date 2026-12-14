import Mathlib
/-! # Can the effective topos be seen as symmetric monoidal?
https://mathoverflow.net/questions/334712

The general construction applies to the effective topos: local cartesian closedness provides pullbacks, and the object 1 is terminal. The resulting symmetric monoidal structure is the structure used for string diagrams. -/
namespace OMA.S_mo_334712
open CategoryTheory CategoryTheory.Limits
universe v u
theorem main : ∀ (C : Type u) [Category.{v} C] [HasPullbacks C] [HasTerminal C], ∃ (m : CartesianMonoidalCategory C), @Nonempty (@SymmetricCategory C _ m.toMonoidalCategory) := by sorry
end OMA.S_mo_334712
