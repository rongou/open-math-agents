import OMAStatements.S_mo_515635
import Mathlib
open OMA.S_mo_515635
private theorem persist {A : Type*} (F : A → A) (x : A) (n : ℕ) (h : F (F^[n] x) = F^[n] x) (k : ℕ) : F^[n+k] x = F^[n] x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, Function.iterate_succ_apply', ih, h]

theorem OMA.solution : type_of% @OMA.S_mo_515635.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro L P M _ φ
    dsimp
    let F := update (M := M) φ
    change (Monotone F → _) ∧ _
    refine ⟨?_, ?_, ?_⟩
    · intro h
      let f : _ →o _ := ⟨F,h⟩
      exact ⟨f.lfp, f.map_lfp, fun t h => f.lfp_le h⟩
    · intro n hn
      change partialFP F = F^[n] ⊥
      unfold partialFP
      split
      next h => exact (persist F ⊥ h.choose h.choose_spec n).symm.trans (by rw [add_comm]; exact persist F ⊥ n hn h.choose)
      next h => exact False.elim (h ⟨n,hn⟩)
    · intro h
      exact dif_neg h
  · intro M E
    constructor
    · funext x z
      refine propext ⟨?_, ?_⟩
      · rintro (h | ⟨y,h,e⟩)
        · exact .single h
        · exact h.tail e
      · intro h
        rcases h with e | ⟨h, e⟩
        · exact Or.inl e
        · exact Or.inr ⟨_, h, e⟩
    · intro s hs x z h
      induction h with
      | single e => exact hs _ _ (Or.inl e)
      | tail h e ih => exact hs _ _ (Or.inr ⟨_,ih,e⟩)
  · intro A step
    let s (n : ℕ) : A := Nat.strongRecOn n (fun k rec => step k (fun i => rec i i.isLt))
    have eqn (n : ℕ) : s n = step n (fun i => s i) :=
      Nat.strongRecOn_eq (fun k rec => step k (fun i => rec i i.isLt)) n
    refine ⟨s, eqn, ?_⟩
    intro t ht
    funext n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rw [ht n, eqn n]
      congr 1
      funext i
      exact ih i i.isLt

