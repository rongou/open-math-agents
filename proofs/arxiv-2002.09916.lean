import OMAStatements.S_arxiv_2002_09916

open OMA.S_arxiv_2002_09916

private abbrev q1 (c : Costs) : Lot := ⟨c, 0, .uniform (0,0), .uniform (1,0)⟩

private def q2 : Turing.FinTM2 :=
  { Turing.idComputer Bool with
    m := fun _ =>
      ([false, false, false, false, false, true, false, true, false] : List Bool).reverse.foldr
        (fun b k => Turing.TM2.Stmt.push () (fun _ => b) k) Turing.TM2.Stmt.halt }

private noncomputable def q3 : Turing.TM2ComputableInPolyTime encCosts encLot q1 where
  tm := q2
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun c := {
    steps := 1
    evals_in_steps := by rfl
    steps_le_m := by simp }

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_09916.main := by
  classical
  refine ⟨q1, ⟨q3⟩, fun c => ⟨?_, ?_⟩⟩
  · rintro ⟨s, a, ha, z1⟩
    let z0 (i : Item c) (j : Supplier c) : NNReal := if j = a i then 1 else 0
    have z7 (i : Item c) : ∑ j, z0 i j = 1 := by
      rw [Finset.sum_eq_single (a i)]
      · simp [z0]
      · intro j _ hj
        simp [z0, hj]
      · simp
    have z5 (i : Item c) : ∑ j, val (c.price i j) * z0 i j = val (c.price i (a i)) := by
      rw [Finset.sum_eq_single (a i)]
      · simp [z0]
      · intro j _ hj
        simp [z0, hj]
      · simp
    refine ⟨fun _ => s, fun _ => z0,
      fun _ _ => 0, ?_, ?_, fun _ => rfl, ?_⟩
    · intro t i j hj
      have z11 : j ≠ a i := fun h => hj (h.symm ▸ ha i)
      exact if_neg z11
    · intro t i
      fin_cases t
      simp [q1, Table.get, val] <;> exact z7 i
    · change (∑ t : Fin 1, ((∑ j ∈ s, val (c.setup j)) +
        ∑ i : Item c, ((∑ j : Supplier c, val (c.price i j) * z0 i j) +
          val (0,0) * 0))) ≤ val c.budget
      simpa only [Fin.sum_univ_one, mul_zero, add_zero, z5] using z1
  · rintro ⟨s, x, z2, hs, z8, z10, z1⟩
    have z6 (i : Item c) : ∑ j, x 0 i j = 1 := by
      have h := z8 0 i
      change (∑ u ∈ Finset.Iic (0 : Fin 1), ∑ j, x u i j) =
        (∑ _u ∈ Finset.Iic (0 : Fin 1), val (1,0)) + z2 0 i at h
      have hI : Finset.Iic (0 : Fin 1) = {0} := by decide
      simp [hI, val, show z2 0 i = 0 from z10 i] at h
      exact h
    have hn : (s 0).Nonempty := by
      by_contra hempty
      have h := z6 0
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hz (j : Supplier c) : x 0 0 j = 0 := hs 0 0 j (by rw [hempty]; simp)
      simp only [hz, Finset.sum_const_zero, zero_ne_one] at h
    have z3 (i : Item c) := Finset.exists_min_image (s 0) (fun j => val (c.price i j)) hn
    choose a ha z3 using z3
    refine ⟨s 0, a, ha, ?_⟩
    have z9 (i : Item c) : val (c.price i (a i)) ≤ ∑ j, val (c.price i j) * x 0 i j := by
      calc
        val (c.price i (a i)) = ∑ j, val (c.price i (a i)) * x 0 i j := by
          rw [← Finset.mul_sum, z6, mul_one]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro j _
          by_cases hj : j ∈ s 0
          · exact mul_le_mul_of_nonneg_right (z3 i j hj) zero_le
          · simp [hs 0 i j hj]
    have z4 : (∑ j ∈ s 0, val (c.setup j)) +
         (∑ i, ∑ j, val (c.price i j) * x 0 i j) ≤ val c.budget := by
      change (∑ t : Fin 1, ((∑ j ∈ s t, val (c.setup j)) + ∑ i : Item c,
        ((∑ j, val (c.price i j) * x t i j) + val (0,0) * z2 t i))) ≤ val c.budget at z1
      simpa [Fin.sum_univ_one, val] using z1
    exact le_trans (add_le_add_right (Finset.sum_le_sum fun i _ => z9 i) _) z4
