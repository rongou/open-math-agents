import OMAStatements.S_mo_242388

-- Credit: @BulletproofXXII

open OMA.S_mo_242388

theorem groupAssignments {n : ℕ} (g : Assignment n) (w : Assignment n → ℕ) :
    (∑ f : Assignment n, w (g ∘ f)) =
    ∑ y : Assignment n, (∏ j, load g (y j)) * w y := by
  classical
  have fibers (y : Assignment n) :
      Fintype.card {f : Assignment n // g ∘ f = y} = ∏ j, load g (y j) := by
    let e : {f : Assignment n // g ∘ f = y} ≃ _ :=
      (Equiv.subtypeEquivRight fun _ => funext_iff).trans
        (Equiv.subtypePiEquivPi (p := fun j x => g x = y j))
    simpa [load] using Fintype.card_congr e
  rw [← Fintype.sum_fiberwise' (g ∘ ·) w]
  simp [fibers]

theorem OMA.solution : type_of% @OMA.S_mo_242388.main := by
  classical
  intro n i b k _
  have count (t : ℕ) (g : Assignment n) :
      (∑ s, eventCount b k (g ∘ destination t s)) =
      weightedCount b k t g := by
    induction t generalizing g with
    | zero => simp [weightedCount, destination]
    | succ t ih =>
      calc
        _ = ∑ s,
            eventCount b k ((g ∘ s.1) ∘ destination t s.2) :=
          Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (t + 1) => Assignment n)).symm _ _ (fun _ => rfl)
        _ = ∑ f : Assignment n, weightedCount b k t (g ∘ f) := by
          rw [Fintype.sum_prod_type]
          simp_rw [ih]
        _ = _ := groupAssignments g (weightedCount b k t)
  simpa [Fintype.card_fun, ← pow_mul] using
    congrArg (fun z : ℕ => (z : ℚ) / (n : ℚ) ^ (n * i)) (count i id)

