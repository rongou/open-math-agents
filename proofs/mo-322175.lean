import OMAStatements.S_mo_322175
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Group

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_322175.main := by
  intro G _ _ p _ P Q hQp hQN
  set N : Subgroup G := Subgroup.normalizer (P.toSubgroup : Set G)
  let P' : Subgroup N := P.toSubgroup.subgroupOf N
  let Q' : Subgroup N := Q.subgroupOf N
  have hPN : P.toSubgroup ≤ N := Subgroup.le_normalizer
  have hP'_p : IsPGroup p P' := by
    let φ : P' →* P.toSubgroup :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    refine P.isPGroup'.of_injective φ fun a b hab =>
      Subtype.ext (Subtype.ext (congrArg (fun x : P.toSubgroup => (x : G)) hab))
  have hQ'_p : IsPGroup p Q' := by
    let ψ : Q' →* Q :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    refine hQp.of_injective ψ fun a b hab =>
      Subtype.ext (Subtype.ext (congrArg (fun x : Q => (x : G)) hab))
  obtain ⟨S, hPS⟩ := hP'_p.exists_le_sylow
  obtain ⟨R, hQR⟩ := hQ'_p.exists_le_sylow
  have hS_eq : S.toSubgroup = P' := by
    apply le_antisymm _ hPS
    have hmap_p : IsPGroup p (S.toSubgroup.map N.subtype) :=
      S.isPGroup'.map N.subtype
    have hP_le_map : P.toSubgroup ≤ S.toSubgroup.map N.subtype := by
      intro x hx
      refine ⟨⟨x, hPN hx⟩, hPS hx, rfl⟩
    have hmap_eq : S.toSubgroup.map N.subtype = P.toSubgroup :=
      P.is_maximal' hmap_p hP_le_map
    intro x hx
    have hx_mem : (x : G) ∈ S.toSubgroup.map N.subtype := ⟨x, hx, rfl⟩
    rw [hmap_eq] at hx_mem
    exact hx_mem
  have hP'_norm : P'.Normal := Subgroup.normal_in_normalizer
  have hS_norm : S.toSubgroup.Normal := by rwa [hS_eq]
  have hRS : R = S := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq N S R
    rw [← hg]
    exact Sylow.smul_eq_of_normal
  intro x hx
  have hxQ' : (⟨x, hQN hx⟩ : N) ∈ Q' := hx
  have hxR : (⟨x, hQN hx⟩ : N) ∈ R.toSubgroup := hQR hxQ'
  rw [hRS, hS_eq] at hxR
  exact hxR
