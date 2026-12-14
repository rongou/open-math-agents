import OMAStatements.S_mo_368287

open OMA.S_mo_368287

namespace OMA.P_mo_368287

open Submodule Module

lemma reduce {n N : ℕ} (V : Fin N → Fin n → ℝ) (T : Finset (Fin N)) :
    ∃ T' : Finset (Fin N), T' ⊆ T ∧ T'.card ≤ n ∧
      span ℝ (V '' (T' : Set (Fin N))) = span ℝ (V '' (T : Set (Fin N))) := by
  classical
  obtain ⟨b, hb, hsp, hli⟩ := exists_linearIndependent ℝ (V '' (T : Set (Fin N)))
  have hsurj : Set.SurjOn V (T : Set (Fin N)) b := hb
  obtain ⟨u, hu, hbij⟩ := hsurj.exists_bijOn_subset
  have hufin : u.Finite := (T.finite_toSet).subset hu
  refine ⟨hufin.toFinset, ?_, ?_, ?_⟩
  · intro x hx
    exact hu (hufin.mem_toFinset.mp hx)
  · have hbfin : b.Finite := hli.setFinite
    haveI : Fintype b := hbfin.fintype
    have h1 := hli.fintype_card_le_finrank
    rw [Module.finrank_fin_fun] at h1
    have h2 : (hufin.toFinset).card = b.ncard := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ← hbij.image_eq,
        hbij.injOn.ncard_image]
    rw [h2, Set.ncard_eq_toFinset_card' b, Set.toFinset_card]
    exact h1
  · rw [Set.Finite.coe_toFinset, hbij.image_eq, hsp]

end OMA.P_mo_368287

theorem OMA.solution : type_of% @OMA.S_mo_368287.main := by
  classical
  intro n N v u c hc V U W cost
  refine ⟨?_, ?_⟩
  · intro S
    constructor
    · intro h
      have : (W S ⊔ (ℝ ∙ U) : Submodule ℝ (Fin n → ℝ)) = W S :=
        sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr h)
      rw [this]
    · intro h
      have hle : W S ≤ (W S ⊔ (ℝ ∙ U) : Submodule ℝ (Fin n → ℝ)) := le_sup_left
      have heq := Submodule.eq_of_le_of_finrank_eq hle h.symm
      have hU : U ∈ (W S ⊔ (ℝ ∙ U) : Submodule ℝ (Fin n → ℝ)) :=
        Submodule.mem_sup_right (Submodule.mem_span_singleton_self U)
      rw [← heq] at hU
      exact hU
  · constructor
    · intro h
      obtain ⟨T0, -, hT0c, hT0⟩ := OMA.P_mo_368287.reduce V Finset.univ
      have hne : (Finset.univ.filter
          (fun S : Finset (Fin N) => S.card ≤ n ∧ U ∈ W S)).Nonempty := by
        refine ⟨T0, ?_⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hT0c, ?_⟩
        show U ∈ Submodule.span ℝ (V '' (T0 : Set (Fin N)))
        rw [hT0]
        exact h
      obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image _ cost hne
      rw [Finset.mem_filter] at hS
      refine ⟨S, hS.2.1, hS.2.2, ?_⟩
      intro T hT
      obtain ⟨T', hT'sub, hT'c, hT'⟩ := OMA.P_mo_368287.reduce V T
      have hmem : T' ∈ Finset.univ.filter
          (fun S : Finset (Fin N) => S.card ≤ n ∧ U ∈ W S) := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hT'c, ?_⟩
        show U ∈ Submodule.span ℝ (V '' (T' : Set (Fin N)))
        rw [hT']
        exact hT
      calc cost S ≤ cost T' := hmin T' hmem
        _ ≤ cost T := Finset.sum_le_sum_of_subset hT'sub
    · rintro ⟨S, -, hS, -⟩
      have hle : W S ≤ W Finset.univ := by
        exact Submodule.span_mono (Set.image_mono (by simp))
      exact hle hS
