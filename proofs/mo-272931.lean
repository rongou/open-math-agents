-- Upstream: statements/mo-272931.lean (declaration OMA.S_mo_272931.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_272931
import Mathlib

open OMA.S_mo_272931

theorem OMA.solution : type_of% @OMA.S_mo_272931.main := by
  intro K H _ _ _ _ h hdim Γ b
  classical
  have hspan : Submodule.span K (Set.range fun i : Fin h => (b i : H)) = Γ := by
    rw [show (Set.range fun i : Fin h => (b i : H)) = Γ.subtype '' Set.range b by
      rw [← Set.range_comp]; rfl, Submodule.span_image, b.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  let L : AlternatingMap K H K (Fin (h + 1)) →ₗ[K] ((H ⧸ Γ) →ₗ[K] K) :=
    { toFun := fun ω => Γ.liftQ ((ω : MultilinearMap K (fun _ => H) K).toLinearMap
          (Fin.snoc (fun i : Fin h => (b i : H)) 0 : Fin (h + 1) → H) (Fin.last h)) (by
            intro w hw
            rw [LinearMap.mem_ker, MultilinearMap.toLinearMap_apply, Fin.update_snoc_last]
            apply ω.map_linearDependent
            intro hli
            exact (linearIndependent_fin_snoc.1 hli).2 (by rw [hspan]; exact hw))
      map_add' := fun ω₁ ω₂ => by
        ext w
        simp
      map_smul' := fun c ω => by
        ext w
        simp }
  have hval : ∀ (ω : AlternatingMap K H K (Fin (h + 1))) (w : H),
      L ω (Submodule.Quotient.mk w) = ω (Fin.snoc (fun i : Fin h => (b i : H)) w) := by
    intro ω w
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Submodule.liftQ_apply,
      MultilinearMap.toLinearMap_apply, Fin.update_snoc_last]
    rfl
  have hΓ : Module.finrank K Γ = h := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  obtain ⟨v, hv⟩ : ∃ v, v ∉ Γ := by
    by_contra hc
    push_neg at hc
    have hT : Γ = ⊤ := eq_top_iff.2 fun x _ => hc x
    rw [hT, finrank_top, hdim] at hΓ
    omega
  have hli : LinearIndependent K (Fin.snoc (fun i : Fin h => (b i : H)) v : Fin (h + 1) → H) :=
    linearIndependent_fin_snoc.2 ⟨b.linearIndependent.map' Γ.subtype Γ.ker_subtype,
      by rw [hspan]; exact hv⟩
  let e := basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hdim])
  have he : ⇑e = (Fin.snoc (fun i : Fin h => (b i : H)) v : Fin (h + 1) → H) :=
    coe_basisOfLinearIndependentOfCardEqFinrank hli _
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ω hω
    rw [AlternatingMap.eq_smul_basis_det e ω]
    have h0 : ω e = 0 := by
      rw [he, ← hval, hω]
      rfl
    rw [h0, zero_smul]
  have hne : L e.det ≠ 0 := by
    intro h0
    have h2 := congrArg (fun φ => φ (Submodule.Quotient.mk v)) h0
    simp only [hval, LinearMap.zero_apply] at h2
    rw [← he, e.det_self] at h2
    exact one_ne_zero h2
  have h1 : Module.finrank K ((H ⧸ Γ) →ₗ[K] K) = 1 := by
    show Module.finrank K (Module.Dual K (H ⧸ Γ)) = 1
    rw [Subspace.dual_finrank_eq]
    have := Submodule.finrank_quotient_add_finrank Γ
    omega
  have hsurj : Function.Surjective L := by
    intro φ
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 h1 φ
    exact ⟨c • e.det, by rw [map_smul, hc]⟩
  exact ⟨LinearEquiv.ofBijective L ⟨hinj, hsurj⟩, fun ω w => hval ω w⟩
