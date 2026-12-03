import OMAStatements.S_mo_275369
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.GroupTheory.QuotientGroup.Basic

open OMA.S_mo_275369
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_275369.main := by
  classical
  intro U U' _ _ _ _ V W V' W' h h'
  have : Finite (U' ⧸ V') := Finite.of_surjective QuotientGroup.mk QuotientGroup.mk_surjective
  let : Fintype (U' ⧸ V') := Fintype.ofFinite _
  let e : ((U ⧸ V → ℂ) ⊗[ℂ] (U' ⧸ V' → ℂ)) ≃ₗ[ℂ] ((U × U') ⧸ (V.prod V') → ℂ) :=
    (TensorProduct.piScalarRight ℂ ℂ (U ⧸ V → ℂ) (U' ⧸ V')) ≪≫ₗ
      (LinearEquiv.curry ℂ ℂ (U' ⧸ V') (U ⧸ V)).symm ≪≫ₗ
      LinearEquiv.funCongrLeft ℂ ℂ ((QuotientGroup.prodEquiv V V').trans (Equiv.prodComm _ _))
  refine ⟨⟨e, fun g t => ?_⟩, fun g => ?_⟩
  · induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | tmul x y =>
      funext q
      induction q using QuotientGroup.induction_on with
      | H u => rfl
  · have c (A : Subgroup U) (A' : Subgroup U') :
        (Finset.univ.filter fun u : U × U' => u ∈ A.prod A' ∧ IsConj u g).card =
          (Finset.univ.filter fun u : U => u ∈ A ∧ IsConj u g.1).card *
          (Finset.univ.filter fun u : U' => u ∈ A' ∧ IsConj u g.2).card := by
      rw [← Finset.card_product]
      congr 1; ext ⟨u, u'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Subgroup.mem_prod, isConj_iff]
      exact ⟨fun ⟨⟨hu, hu'⟩, c, hc⟩ => ⟨⟨hu, c.1, congrArg Prod.fst hc⟩, ⟨hu', c.2, congrArg Prod.snd hc⟩⟩,
        fun ⟨⟨hu, c, hc⟩, ⟨hu', d, hd⟩⟩ => ⟨⟨hu, hu'⟩, (c, d), Prod.ext hc hd⟩⟩
    rw [c V V', c W W', h g.1, h' g.2]
