import OMAStatements.S_mo_481445
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_481445.main := by
  intro p
  let step := fun l : List Bool => l ++ [!p l]
  let hist := fun n : ℕ => Nat.rec (motive := fun _ => List Bool) [] (fun _ l => step l) n
  let s := fun n => !p (hist n)
  refine ⟨s, ?_, ?_⟩
  · intro n
    have hh : List.ofFn (fun i : Fin n => s i) = hist n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.ofFn_succ', List.concat_eq_append]
        change List.ofFn (fun i : Fin n => s i) ++ [s n] = hist n ++ [s n]
        rw [ih]
    rw [hh]
  · intro hp
    have hb := Primrec.not.to_comp.comp hp
    have ht : Computable step := Primrec.list_append.to_comp.comp Computable.id (Primrec.list_cons.to_comp.comp hb (Computable.const []))
    have hh : Computable hist := Computable.nat_rec (h := fun (_ : ℕ) (q : ℕ × List Bool) => step q.2) Computable.id (Computable.const []) (ht.comp (Computable.snd.comp Computable.snd))
    exact hb.comp hh
