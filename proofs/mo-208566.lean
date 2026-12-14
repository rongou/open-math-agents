import OMAStatements.S_mo_208566

open OMA.S_mo_208566

namespace OMA.P_mo_208566

theorem frob_eq_one : frobeniusGenerator = 1 := by
  unfold frobeniusGenerator
  with_unfolding_all rfl

theorem aux (G : ProfiniteGrp) (g : G) (hne : g ≠ 1)
    (H : ∀ (π : G →ₜ* profiniteIntegers) (g : G), π g = frobeniusGenerator →
      (Subgroup.zpowers g).topologicalClosure ⊓ π.toMonoidHom.ker = ⊥) : False := by
  have key := H 1 g (by rw [frob_eq_one]; rfl)
  have hmem := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers g)
  have hmem2 := (eq_bot_iff.mp key) (Subgroup.mem_inf.mpr ⟨hmem, MonoidHom.mem_ker.mpr rfl⟩)
  exact hne ((Subgroup.mem_bot).mp hmem2)

end OMA.P_mo_208566

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_208566.main) := by
  intro h
  refine OMA.P_mo_208566.aux (ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (ULift (Multiplicative (ZMod 2)))))
    (ULift.up (Multiplicative.ofAdd (1 : ZMod 2))) ?_ (h.1 _)
  intro h3
  exact absurd (congrArg ULift.down h3) (by decide)
