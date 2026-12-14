import OMAStatements.S_arxiv_2003_10072

open OMA.S_arxiv_2003_10072 Polynomial

def denominators : Fin 5 → Fin 4 → ZMod 2 :=
  ![![0,0,0,0], ![0,1,1,0], ![0,1,0,1], ![0,0,1,1], ![1,0,0,0]]

def candidates (i : Fin 5) : Coeffs (ZMod 2) 4 4 :=
  (1, fun j => if j = 0 then denominators i j + 1 else denominators i j, denominators i)

theorem validCandidate (i : Fin 5) : Valid (candidates i) := by
  refine ⟨one_ne_zero, ?_, ?_⟩
  · refine ⟨1, -1, ?_⟩
    simp [candidates, poly, Fin.sum_univ_four] <;> ring
  · let test (j : Fin 5) : Option (ZMod 2) → Option (ZMod 2)
          | none => some 1
          | some x => if value 1 (denominators j) x = 0 then none
                      else some (value 1 (candidates j).2.1 x)
    have eq : projective (candidates i) = test i := by
      funext x
      cases x with
      | none => rfl
      | some x =>
        change (if value 1 (denominators i) x = 0 then none else
          some (value 1 (candidates i).2.1 x / value 1 (denominators i) x)) = _
        dsimp only [test]
        generalize value 1 (denominators i) x = d
        by_cases hz : d = 0
        · simp [hz]
        · have ho : d = 1 := (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) d hz
          simp [ho]
    have htest : ∀ j, Function.Injective (test j) := by decide
    rw [eq]
    exact (htest i).bijective_of_finite

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2003_10072.main) := by
  intro h
  have he := (h (ZMod 2)).2.2
  rw [ZMod.card] at he
  let f (i : Fin 5) : {r : Coeffs (ZMod 2) 4 4 // Valid r} :=
    ⟨candidates i, validCandidate i⟩
  have hf : Function.Injective f := fun i j hij =>
    (show Function.Injective denominators by decide)
      (congrArg (fun r : {r : Coeffs (ZMod 2) 4 4 // Valid r} => r.val.2.2) hij)
  have lb := Nat.card_le_card_of_injective f hf
  rw [Nat.card_fin] at lb
  change 5 ≤ count (ZMod 2) 4 4 at lb
  omega

