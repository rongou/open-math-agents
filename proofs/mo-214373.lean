import OMAStatements.S_mo_214373
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_214373.main := by
  intro n
  have hc : Fintype.card (Fin (2 ^ n)) = Fintype.card (Fin n → Fin 2) := by simp
  let e := Fintype.equivOfCardEq hc
  have key : ∀ a b c : Fin 2, ((a.val : ZMod 3) + a.val = b.val + c.val) → a = b ∧ b = c := by
    decide
  refine ⟨fun i m => ((e i m).val : ZMod 3), ?_, ?_, ?_⟩
  · intro i j h
    apply e.injective
    funext m
    have inj2 : ∀ a b : Fin 2, (a.val : ZMod 3) = b.val → a = b := by decide
    exact inj2 _ _ (congrFun h m)
  · intro i m
    rcases Fin.exists_fin_two.mp ⟨e i m, rfl⟩ with h | h <;> simp [h]
  · intro i j k hne h
    apply hne
    have hm : ∀ m, e i m = e j m ∧ e j m = e k m := fun m => key _ _ _ (congrFun h m)
    exact ⟨e.injective (funext fun m => (hm m).1), e.injective (funext fun m => (hm m).2)⟩

