import Mathlib

namespace OMA.S_mo_267193

/-- Given a finite group `G` acting freely on `P` (so `P → P/G` is a finite unramified cover)
and acting on a fiber `F`, the associated fibration `E = (P × F)/G → P/G` becomes trivial
after base change along `P → P/G`: its pullback `P ×_{P/G} E` is equivalent to `P × F`
over `P`. -/
theorem main :
    ∀ (G P F : Type) [Group G] [Fintype G] [MulAction G P] [MulAction G F],
    (∀ (g : G) (p : P), g • p = p → g = 1) →
    let B := MulAction.orbitRel.Quotient G P
    let E := MulAction.orbitRel.Quotient G (P × F)
    let πP : P → B := Quotient.mk''
    let πE : E → B := Quotient.lift (fun pf : P × F => πP pf.1) (by
      intro a b hab
      rcases hab with ⟨g, rfl⟩
      exact Quotient.sound ⟨g, rfl⟩)
    ∃ e : P × F ≃ { x : P × E // πP x.1 = πE x.2 },
      ∀ pf : P × F, (e pf).1.1 = pf.1 := by
  sorry

end OMA.S_mo_267193
