import OMAStatements.S_mo_418065
import Mathlib

theorem OMA.sp234_finHom (G H : Type) [Group G] [Group H] [Finite H] [Group.FG G] :
    Finite (G →* H) := by
  obtain ⟨S, hS, hSf⟩ := Group.fg_iff.1 (inferInstance : Group.FG G)
  have : Finite S := hSf
  refine Finite.of_injective (fun f : G →* H => fun s : S => f s) ?_
  intro f g hfg
  apply MonoidHom.eq_of_eqOn_dense hS
  intro s hs
  exact congrFun hfg ⟨s, hs⟩

theorem OMA.solution : type_of% @OMA.S_mo_418065.main := by
  intro G _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [OMA.S_mo_418065.actionKernel]
    have : IsEmpty ((k : Fin 0) × (G →* Equiv.Perm (Fin k.val))) :=
      ⟨fun a => a.1.elim0⟩
    exact iInf_of_empty _
  · intro m n hmn
    rw [OMA.S_mo_418065.actionKernel, OMA.S_mo_418065.actionKernel]
    exact le_iInf fun a => iInf_le_of_le ⟨Fin.castLE hmn a.1, a.2⟩ le_rfl
  · intro n
    constructor
    · exact Subgroup.normal_iInf_normal fun a => MonoidHom.normal_ker _
    · have : ∀ k : Fin n, Finite (G →* Equiv.Perm (Fin k.val)) := fun k =>
        OMA.sp234_finHom _ _
      exact Subgroup.finiteIndex_iInf fun a => Subgroup.finiteIndex_ker _
  · rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_bot]
    by_contra hne
    obtain ⟨H, hH, hgH⟩ := Group.residuallyFinite_iff_exists_finiteIndex.1 inferInstance g hne
    have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
    have : Fintype (G ⧸ H) := Fintype.ofFinite _
    let e : G ⧸ H ≃ Fin (Fintype.card (G ⧸ H)) := Fintype.equivFin _
    let ρ : G →* Equiv.Perm (Fin (Fintype.card (G ⧸ H))) :=
      (e.permCongrHom.toMonoidHom).comp (MulAction.toPermHom G (G ⧸ H))
    have hmem := (Subgroup.mem_iInf.1 hg) (Fintype.card (G ⧸ H) + 1)
    rw [OMA.S_mo_418065.actionKernel, Subgroup.mem_iInf] at hmem
    have h1 := hmem ⟨⟨Fintype.card (G ⧸ H), Nat.lt_succ_self _⟩, ρ⟩
    rw [MonoidHom.mem_ker] at h1
    apply hgH
    have h2 : g • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
      have := congrArg (fun p : Equiv.Perm (Fin (Fintype.card (G ⧸ H))) => p (e ((1 : G) : G ⧸ H))) h1
      simpa [ρ, Equiv.permCongrHom, Equiv.permCongr_apply] using this
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq] at h2
    simpa using h2
