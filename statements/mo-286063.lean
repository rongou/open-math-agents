import Mathlib

/-! # What are the easiest counterexamples to Serre-Lang over non-algebraically closed fields?
https://mathoverflow.net/questions/286063 -/

open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_286063

/-- For connectedness over the ground field as in the question, the target is the
trivial abelian variety over ℝ. In fact there is no morphism at all from the base
to the cover, so in particular no rational point. -/
theorem main :
    IsFinite (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) ∧
    Etale (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) ∧
    ConnectedSpace (Spec (CommRingCat.of ℂ)) ∧
    IsEmpty (Spec (CommRingCat.of ℝ) ⟶ Spec (CommRingCat.of ℂ)) := by
  sorry

end OMA.S_mo_286063
