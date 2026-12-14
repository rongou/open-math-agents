import OMAStatements.S_mo_309702

open OMA.S_mo_309702

private def allOneChain : C2 F := fun _ a b =>
  if a = false ∧ b = false then 1 else 0

private lemma allOneChain_cycle (s : Fin 3 → Bool) : d2 0 allOneChain s = 0 := by
  rw [d2, Fin.sum_univ_three]
  change split 0 (allOneChain 0 (s 0)) (s 1) (s 2) +
      split 0 (allOneChain 1 (s 1)) (s 2) (s 0) +
      split 0 (allOneChain 2 (s 2)) (s 0) (s 1) = 0
  cases s 0 <;> cases s 1 <;> cases s 2 <;> decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_309702.main) := by
  intro h
  obtain ⟨p, hp, b, hb⟩ := h allOneChain allOneChain_cycle
  have heval (i : Fin 3) : (p i false false).eval 0 = 1 := by
    simpa [allOneChain, d1, split] using (hb i false false).symm
  -- In the all-1 output, each term of the differential has a factor of U.
  have hcoeff := congrArg (fun q : R => q.coeff (0 + 1)) (hp fun _ => false)
  simp only [d2, split, Fin.sum_univ_three, Polynomial.coeff_add,
    Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_zero, heval] at hcoeff
  exact (by decide : (1 + 1 + 1 : F) ≠ 0) hcoeff
