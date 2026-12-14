import OMAStatements.S_mo_456040

open OMA.S_mo_456040

namespace OMA.P_mo_456040

open CategoryTheory Simplicial Opposite

universe u

def iso (P : Type u) [Preorder P] : nerve P ≅ chains P :=
  NatIso.ofComponents (fun Δ => (OrderHom.equivFunctor.symm).toIso) (by
    intro X Y f
    ext x
    rfl)

def realMap {S T : SSet.{u}} (g : S ⟶ T) : Realization S → Realization T :=
  Quot.lift (fun p => chart T p.1 (g.app _ p.2.1) p.2.2) (by
    rintro _ _ ⟨n, m, f, c, a⟩
    show chart T n (g.app _ (S.map f.op c)) a = chart T m (g.app _ c) (pushWeights _ a)
    rw [NatTrans.naturality_apply]
    exact Quot.sound (Gluing.reindex n m f _ a))

lemma realMap_chart {S T : SSet.{u}} (g : S ⟶ T) (n : ℕ) (c : S.obj (op (SimplexCategory.mk n)))
    (a : Barycentric n) : realMap g (chart S n c a) = chart T n (g.app _ c) a := rfl

lemma continuous_chart (S : SSet.{u}) (n : ℕ) (c : S.obj (op (SimplexCategory.mk n))) :
    Continuous (chart S n c) := by
  rw [continuous_iff_coinduced_le]
  exact le_iSup_of_le n (le_iSup_of_le c le_rfl)

lemma continuous_realMap {S T : SSet.{u}} (g : S ⟶ T) : Continuous (realMap g) := by
  refine continuous_iSup_dom.2 fun n => continuous_iSup_dom.2 fun c => ?_
  rw [continuous_coinduced_dom]
  exact continuous_chart T n (g.app _ c)

def homeo {S T : SSet.{u}} (e : S ≅ T) : Realization S ≃ₜ Realization T where
  toFun := realMap e.hom
  invFun := realMap e.inv
  left_inv := by
    intro x
    induction x using Quot.ind with
    | mk p =>
      obtain ⟨n, c, a⟩ := p
      show chart S n (e.inv.app _ (e.hom.app _ c)) a = chart S n c a
      rw [Iso.hom_inv_id_app_apply]
  right_inv := by
    intro x
    induction x using Quot.ind with
    | mk p =>
      obtain ⟨n, c, a⟩ := p
      show chart T n (e.hom.app _ (e.inv.app _ c)) a = chart T n c a
      rw [Iso.inv_hom_id_app_apply]
  continuous_toFun := continuous_realMap e.hom
  continuous_invFun := continuous_realMap e.inv

end OMA.P_mo_456040

theorem OMA.solution : type_of% @OMA.S_mo_456040.main := by
  refine ⟨fun P _ => ⟨⟨OMA.P_mo_456040.iso P⟩, ⟨OMA.P_mo_456040.homeo (OMA.P_mo_456040.iso P)⟩⟩,
    fun P _ n c => PartialOrder.mem_nerve_nonDegenerate_iff_strictMono c⟩
