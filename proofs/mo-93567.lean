import OMAStatements.S_mo_93567

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_93567.main := by
  intro C _ _ A a _ _
  constructor
  · intro hvk B b α f hcomm hsucc
    refine hvk b α f hcomm ?_
    intro i j g
    have hij : i ≤ j := leOfHom g
    obtain rfl : g = homOfLE hij := Subsingleton.elim _ _
    induction j, hij using Nat.le_induction with
    | base =>
      have hid : homOfLE (le_refl i) = 𝟙 i := Subsingleton.elim _ _
      rw [hid, B.map_id, A.map_id]
      exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩
    | succ k hik ih =>
      have hcomp : homOfLE (Nat.le_succ_of_le hik) = homOfLE hik ≫ homOfLE (Nat.le_succ k) :=
        Subsingleton.elim _ _
      rw [hcomp, B.map_comp, A.map_comp]
      exact ih.paste_horiz (hsucc k)
  · intro h B b α f hcomm hα
    exact h B b α f hcomm fun n => hα (homOfLE (Nat.le_succ n))
