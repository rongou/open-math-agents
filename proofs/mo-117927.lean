import OMAStatements.S_mo_117927

open OMA.S_mo_117927
open Polynomial IntermediateField

theorem OMA.solution : type_of% @OMA.S_mo_117927.main := by
  classical
  intro n hn p ⟨e⟩
  let E := p.SplittingField
  letI : IsGalois ℚ E := isGalois_iff.mpr ⟨inferInstance, (Polynomial.SplittingField.instNormal p)⟩
  change (E ≃ₐ[ℚ] E) ≃* Equiv.Perm (Fin n) at e
  have hcard : Module.finrank ℚ E = n.factorial := by
    rw [← IsGalois.card_aut_eq_finrank ℚ E]
    exact (Nat.card_congr e.toEquiv).trans (by rw [Nat.card_perm, Nat.card_fin])
  have hrot : orderOf (finRotate n) = n := by
    by_cases h : 2 ≤ n
    · rw [(isCycle_finRotate_of_le h).orderOf,
          support_finRotate_of_le h]
      simp
    · have heq : n = 1 := by omega
      subst n
      exact Subsingleton.orderOf_eq _
  let H : Subgroup (E ≃ₐ[ℚ] E) := Subgroup.zpowers (e.symm (finRotate n))
  let K : IntermediateField ℚ E := fixedField H
  have hindex : Module.finrank K E = n := by
    change Module.finrank (fixedField H) E = n
    rw [finrank_fixedField_eq_card, Nat.card_zpowers, e.symm.orderOf_eq, hrot]
  have hmul := Module.finrank_mul_finrank ℚ K E
  rw [hindex, hcard] at hmul
  have hfac : n.factorial = n * (n - 1).factorial := by
    cases n with
    | zero => omega
    | succ m => simpa using Nat.factorial_succ m
  have hK : Module.finrank ℚ K = (n - 1).factorial := by
    apply Nat.mul_left_cancel hn
    calc
      n * Module.finrank ℚ K = Module.finrank ℚ K * n := Nat.mul_comm _ _
      _ = n.factorial := hmul
      _ = n * (n - 1).factorial := hfac
  obtain ⟨a, ha⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨c, hc⟩ := Field.exists_primitive_element ℚ E
  have had := (Field.primitive_element_iff_minpoly_natDegree_eq ℚ a).mp ha
  have hcd := (Field.primitive_element_iff_minpoly_natDegree_eq ℚ c).mp hc
  refine ⟨(a : E), c - (a : E), ?_, ?_, ?_⟩
  · change (minpoly ℚ (K.val a)).natDegree = _
    rw [minpoly.algHom_eq K.val K.val.injective]
    exact had.trans hK
  · have hs : (a : E) + (c - (a : E)) = c := by abel
    simpa only [hs] using hcd.trans hcard
  · have hs : (a : E) + (c - (a : E)) = c := by abel
    simpa only [hs] using hc
