import OMAStatements.S_mo_338374
import Mathlib

namespace OMA.mo338374

open OMA.S_mo_338374

noncomputable def kerIso {H K S : Type} [Group H] [Group K] [Group S]
    (φ : K →* MulAut H) (p : K →* S) :
    H ⋊[φ.comp p.ker.subtype] p.ker ≃* (p.comp (SemidirectProduct.rightHom :
      H ⋊[φ] K →* K)).ker := by
  refine MulEquiv.ofBijective
    ((SemidirectProduct.map (MonoidHom.id H) p.ker.subtype (fun g => by ext; rfl)).codRestrict
      _ ?_) ⟨?_, ?_⟩
  · intro x
    rw [MonoidHom.mem_ker]
    exact x.right.2
  · intro x y hxy
    have h := congrArg Subtype.val hxy
    simp only [MonoidHom.codRestrict_apply] at h
    have h1 := congrArg SemidirectProduct.left h
    have h2 := congrArg SemidirectProduct.right h
    simp only [SemidirectProduct.map_left, SemidirectProduct.map_right,
      MonoidHom.id_apply, Subgroup.coe_subtype] at h1 h2
    exact SemidirectProduct.ext h1 (Subtype.ext h2)
  · rintro ⟨x, hx⟩
    refine ⟨⟨x.left, ⟨x.right, hx⟩⟩, ?_⟩
    rfl

theorem toSplit (K : GrpCat.{0}) (hK : HasSplitSeries K) : ∀ (H : GrpCat.{0})
    (φ : K →* MulAut H), HasSplitSeries H → HasSplitSeries (GrpCat.of (H ⋊[φ] K)) := by
  induction hK with
  | simple K hfin hsimp =>
    intro H φ hH
    refine HasSplitSeries.peel (S := K) SemidirectProduct.rightHom SemidirectProduct.inr
      (fun g => SemidirectProduct.rightHom_inr g) hfin hsimp ?_
    refine HasSplitSeries.iso ?_ hH
    exact (MonoidHom.ofInjective SemidirectProduct.inl_injective).trans
      (MulEquiv.subgroupCongr SemidirectProduct.range_inl_eq_ker_rightHom)
  | @iso K K' e _ ih =>
    intro H φ hH
    refine HasSplitSeries.iso ?_ (ih H (φ.comp e.toMonoidHom) hH)
    exact SemidirectProduct.congr (MulEquiv.refl H) e (fun g => by ext; rfl)
  | @peel K S p s hs hfin hsimp _ ih =>
    intro H φ hH
    refine HasSplitSeries.peel (S := S) (p.comp SemidirectProduct.rightHom)
      (SemidirectProduct.inr.comp s)
      (fun g => by simp [hs g]) hfin hsimp ?_
    exact HasSplitSeries.iso (kerIso φ p) (ih H (φ.comp p.ker.subtype) hH)

theorem fwd (G : GrpCat.{0}) (hG : Generated G) : HasSplitSeries G := by
  induction hG with
  | simple G hfin hsimp => exact HasSplitSeries.simple G hfin hsimp
  | iso e _ ih => exact HasSplitSeries.iso e ih
  | @semidirect H K φ _ _ ihH ihK => exact toSplit K ihK H φ ihH

theorem bwd (G : GrpCat.{0}) (hG : HasSplitSeries G) : Generated G := by
  induction hG with
  | simple G hfin hsimp => exact Generated.simple G hfin hsimp
  | iso e _ ih => exact Generated.iso e ih
  | @peel G S p s hs hfin hsimp _ ih =>
    let E : GroupExtension p.ker G S :=
      { inl := p.ker.subtype
        rightHom := p
        inl_injective := Subtype.val_injective
        range_inl_eq_ker_rightHom := Subgroup.range_subtype _
        rightHom_surjective := hs.surjective }
    let sp : E.Splitting := { toMonoidHom := s, rightInverse_rightHom := hs }
    have hS : Generated S := Generated.simple S hfin hsimp
    have h1 := Generated.semidirect (H := GrpCat.of p.ker) (K := S) sp.conjAct ih hS
    exact Generated.iso sp.semidirectProductMulEquiv h1

end OMA.mo338374

theorem OMA.solution : type_of% @OMA.S_mo_338374.main := by
  intro G
  exact ⟨OMA.mo338374.fwd G, OMA.mo338374.bwd G⟩

