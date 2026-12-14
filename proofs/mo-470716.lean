import OMAStatements.S_mo_470716

namespace OMA.S_mo_470716

private theorem exteriorCharacter_normalAction {V : Type*} [AddCommGroup V]
    [Module ℂ V] [Module.Finite ℂ V] (a : Module.End ℂ V) :
    exteriorCharacter (normalAction a) = exteriorCharacter a := by
  let e := (⊥ : Submodule ℂ V).quotEquivOfEqBot rfl
  have h : e.toLinearMap.comp (normalAction a) = a.comp e.toLinearMap := by
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := (⊥ : Submodule ℂ V).mkQ_surjective x
    change e ((⊥ : Submodule ℂ V).mapQ ⊥ a bot_le (Submodule.Quotient.mk v)) =
      a (e (Submodule.Quotient.mk v))
    rw [Submodule.mapQ_apply]
    simp [e]
  unfold exteriorCharacter
  rw [e.finrank_eq]
  apply Finset.sum_congr rfl
  intro j _
  let f := exteriorPower.map j e.toLinearMap
  let g := exteriorPower.map j e.symm.toLinearMap
  let E : (⋀[ℂ]^j (V ⧸ (⊥ : Submodule ℂ V))) ≃ₗ[ℂ] (⋀[ℂ]^j V) :=
    LinearEquiv.ofLinearMap f g
    (by dsimp only [f, g]; rw [← exteriorPower.map_comp]; simp)
    (by dsimp only [f, g]; rw [← exteriorPower.map_comp]; simp)
  have he : E.conj (exteriorPower.map j (normalAction a)) = exteriorPower.map j a := by
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := E.surjective x
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    change (f.comp (exteriorPower.map j (normalAction a))) z =
      ((exteriorPower.map j a).comp f) z
    dsimp only [f]
    rw [← exteriorPower.map_comp, ← exteriorPower.map_comp, h]
  rw [← LinearMap.trace_conj' _ E, he]

end OMA.S_mo_470716

theorem OMA.solution : type_of% @OMA.S_mo_470716.main := by
  intros
  unfold OMA.S_mo_470716.shanahanAtPoint OMA.S_mo_470716.fintushelSternAtPoint
  simp only [Nat.zero_div, pow_zero, mul_one, one_mul,
    OMA.S_mo_470716.exteriorCharacter_normalAction]
