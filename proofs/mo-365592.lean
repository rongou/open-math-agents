import OMAStatements.S_mo_365592
import Mathlib
-- Credit: @pankajarm

namespace OMA.X200w1G

open CategoryTheory OMA.S_mo_365592

theorem sol : type_of% @OMA.S_mo_365592.main := by
  intro C D S _ _ _ actC actD phi phiL adj σ h1 h2
  constructor
  · intro c₁ c₂ f s
    apply (adj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
    simp only [oplaxMap, Equiv.apply_symm_apply]
    rw [Category.assoc, ← h1, ← Category.assoc, ← Category.assoc, ← NatTrans.comp_app,
      ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp]
    congr 3
    exact adj.unit.naturality f
  · intro c s₁ s₂ g
    apply (adj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
    simp only [oplaxMap, Equiv.apply_symm_apply]
    rw [Category.assoc, ← h2, ← Category.assoc, ← Category.assoc]
    congr 1
    exact (actC.map (adj.unit.app c)).naturality g

end OMA.X200w1G

theorem OMA.solution : type_of% @OMA.S_mo_365592.main := OMA.X200w1G.sol
