import OMAStatements.S_mo_514640

/-!
The ten-probe construction and the two nine-probe lower-bound cases
together prove the exact metric dimension. Separating the lower bound
by equality of the first two alphabet sizes keeps the two independent
finite certificates within the repository's size limit.
-/

namespace OMA.R_mo_514640_R2

open OMA.S_mo_514640

/-- The ten-probe construction. -/
def H1 : Prop := ∃ S : Finset Word, S.card = 10 ∧ Resolves S

/-- Exclude nine probes whose first two coordinates use the same number of letters. -/
def H2 : Prop := ∀ Q : Fin 9 → Word,
  (Finset.univ.image fun r => Q r 0).card = (Finset.univ.image fun r => Q r 1).card →
  ¬ Function.Injective (fun x : Word => fun r => hammingDist x (Q r))

/-- Exclude nine probes whose first two coordinates use different numbers of letters. -/
def H3 : Prop := ∀ Q : Fin 9 → Word,
  (Finset.univ.image fun r => Q r 0).card ≠ (Finset.univ.image fun r => Q r 1).card →
  ¬ Function.Injective (fun x : Word => fun r => hammingDist x (Q r))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_514640.main := by
  classical
  intro upper equal different
  refine ⟨upper, ?_⟩
  rintro k ⟨S, hS, hres⟩
  by_contra! hlt
  obtain ⟨T, sub, card⟩ := Finset.exists_superset_card_eq (s := S) (n := 9) (by omega)
    (by norm_num [Word, Fintype.card_fun])
  let e : Fin 9 ≃ T := (Fintype.equivFinOfCardEq (show Fintype.card T = 9 by simpa using card)).symm
  let Q : Fin 9 → Word := fun r => (e r).val
  have hinj : Function.Injective (fun x : Word => fun r => hammingDist x (Q r)) := by
    intro x y hx
    apply hres
    funext s
    obtain ⟨r, hr⟩ := e.surjective (⟨s.val, sub s.prop⟩ : T)
    simpa only [Q, hr] using congrFun hx r
  by_cases h : (Finset.univ.image fun r => Q r 0).card = (Finset.univ.image fun r => Q r 1).card
  · exact equal Q h hinj
  · exact different Q h hinj

end OMA.R_mo_514640_R2
