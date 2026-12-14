import OMAStatements.S_mo_433157
import Mathlib.Order.Zorn

open OMA.S_mo_433157

private structure WOChain (A : Type*) [Lattice A] where
  carrier : Set A
  chain : IsChain (· ≤ ·) carrier
  wf : carrier.IsWF

private instance (A : Type*) [Lattice A] : PartialOrder (WOChain A) where
  le S T := S.carrier ⊆ T.carrier ∧ ∀ x ∈ S.carrier, ∀ y ∈ T.carrier, y ∉ S.carrier → x < y
  le_refl S := ⟨Set.Subset.rfl, fun _ _ _ hy hny => (hny hy).elim⟩
  le_trans S T U hST hTU := ⟨hST.1.trans hTU.1, fun x hx y hy hny => by
    by_cases hyT : y ∈ T.carrier
    · exact hST.2 x hx y hyT hny
    · exact hTU.2 x (hST.1 hx) y hy hyT⟩
  le_antisymm S T hST hTS := by
    cases S; cases T; congr
    exact Set.Subset.antisymm hST.1 hTS.1

theorem OMA.solution : type_of% @OMA.S_mo_433157.main := by
  intro A _ hnotop
  have hzorn : ∃ M : WOChain A, IsMax M := by
    apply zorn_le
    intro C hC
    let U : Set A := ⋃ S ∈ C, S.carrier
    have hU_chain : IsChain (· ≤ ·) U := by
      intro x hx y hy hxy
      rcases Set.mem_iUnion₂.mp hx with ⟨S, hSC, hxS⟩
      rcases Set.mem_iUnion₂.mp hy with ⟨T, hTC, hyT⟩
      rcases hC.total hSC hTC with hST | hTS
      · exact hST.1 hxS |> fun hxT => T.chain hxT hyT hxy
      · exact hTS.1 hyT |> fun hyS => S.chain hxS hyS hxy
    have hU_wf : U.IsWF := by
      rw [Set.IsWF, Set.WellFoundedOn, WellFounded.wellFounded_iff_has_min]
      intro T hT
      obtain ⟨⟨x, hxU⟩, hxT⟩ := hT
      rcases Set.mem_iUnion₂.mp hxU with ⟨S, hSC, hxS⟩
      let TS : Set S.carrier := {y | ∃ h : y.1 ∈ U, ⟨y.1, h⟩ ∈ T}
      have hTS_ne : TS.Nonempty := ⟨⟨x, hxS⟩, hxU, hxT⟩
      have hSwf := WellFounded.wellFounded_iff_has_min.mp S.wf
      obtain ⟨⟨m, hmS⟩, ⟨hmU, hmT⟩, hmin⟩ := hSwf TS hTS_ne
      refine ⟨⟨m, hmU⟩, hmT, fun ⟨z, hzU⟩ hzT hlt => ?_⟩
      by_cases hzS : z ∈ S.carrier
      · exact hmin ⟨z, hzS⟩ ⟨hzU, hzT⟩ hlt
      · rcases Set.mem_iUnion₂.mp hzU with ⟨W, hWC, hzW⟩
        rcases hC.total hSC hWC with hSW | hWS
        · exact lt_asymm hlt (hSW.2 m hmS z hzW hzS)
        · exact hzS (hWS.1 hzW)
    refine ⟨⟨U, hU_chain, hU_wf⟩, fun S hSC => ?_⟩
    refine ⟨Set.subset_biUnion_of_mem hSC, fun x hxS y hyU hnyS => ?_⟩
    rcases Set.mem_iUnion₂.mp hyU with ⟨T, hTC, hyT⟩
    rcases hC.total hSC hTC with hST | hTS
    · exact hST.2 x hxS y hyT hnyS
    · exact (hnyS (hTS.1 hyT)).elim
  obtain ⟨M, hM⟩ := hzorn
  refine ⟨M.carrier, M.chain, M.wf, fun a ha => ?_⟩
  have hex : ∃ y : A, ¬ y ≤ a := by
    by_contra h
    push Not at h
    exact hnotop ⟨a, h⟩
  obtain ⟨y, hy⟩ := hex
  let b : A := a ⊔ y
  have hab : a < b := lt_of_le_of_ne le_sup_left fun h => hy (h ▸ le_sup_right)
  have hlt : ∀ w ∈ M.carrier, w < b := fun w hw => lt_of_le_of_lt (ha w hw) hab
  have hbM : b ∉ M.carrier := fun hb => (lt_irrefl b) (hlt b hb)
  let M' : WOChain A :=
    ⟨insert b M.carrier,
      M.chain.insert fun w hw _ => Or.inr (hlt w hw).le,
      M.wf.insert b⟩
  have hle : M ≤ M' := ⟨Set.subset_insert b M.carrier, fun x hx z hz hnz => by
    rcases Set.mem_insert_iff.mp hz with rfl | hzM
    · exact hlt x hx
    · exact (hnz hzM).elim⟩
  have hge : M' ≤ M := hM hle
  exact hbM (hge.1 (Set.mem_insert b M.carrier))
