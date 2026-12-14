import OMAStatements.S_mo_264074

open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_264074.main) := by
  intro h
  obtain ⟨c, hc, H⟩ := h 3 3 2 le_rfl (by norm_num) (by norm_num)
  set p : ℝ := min c 1 / 2 with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 / 2 := by have := min_le_right c 1; rw [hp]; linarith
  have hpc : p < c := by have := min_le_left c 1; rw [hp]; linarith
  set q : ℝ := Real.sqrt (1 - p ^ 2) with hq
  have hq2 : q ^ 2 = 1 - p ^ 2 := Real.sq_sqrt (by nlinarith)
  let V : Matrix (Fin 3) (Fin 3) ℝ := !![p, 0, -q; 0, 1, 0; q, 0, p]
  let s : Fin 3 → ℝ := ![1, 1, 0]
  have hV : Vᵀ * V = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith
  have hs : Antitone s := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [s] <;> simp [Fin.le_def] at hab
  have hs0 : ∀ j, 0 ≤ s j := by intro j; fin_cases j <;> simp [s]
  have hs1 : ∀ j, 0 < s j ↔ j.val < 2 := by intro j; fin_cases j <;> simp [s]
  have hA : (1 : Matrix (Fin 3) (Fin 3) ℝ) * (Matrix.of fun (r : Fin 3) (j : Fin 3) =>
      if r.val = j.val then s j else 0) * Vᵀ = !![p, 0, q; 0, 1, 0; 0, 0, 0] := by
    ext r j; fin_cases r <;> fin_cases j <;> simp [V, s, Matrix.mul_apply, Fin.sum_univ_three]
  have hli : LinearIndependent ℝ (fun j : Fin 2 =>
      (!![p, 0, q; 0, 1, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ).col (Fin.castLE (by norm_num) j)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    simp [Fin.sum_univ_two, Fin.castLE] at h0 h1
    intro j; fin_cases j
    · simpa [hp0.ne'] using h0
    · simpa using h1
  have hspan : ∀ j, (!![p, 0, q; 0, 1, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ).col j ∈
      Submodule.span ℝ (Set.range fun l : Fin 2 =>
        (!![p, 0, q; 0, 1, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ).col (Fin.castLE (by norm_num) l)) := by
    intro j
    rw [Submodule.mem_span_range_iff_exists_fun]
    fin_cases j
    · exact ⟨![1, 0], by ext r; fin_cases r <;> simp [Fin.sum_univ_two, Fin.castLE]⟩
    · exact ⟨![0, 1], by ext r; fin_cases r <;> simp [Fin.sum_univ_two, Fin.castLE]⟩
    · exact ⟨![q / p, 0], by ext r; fin_cases r <;> simp [Fin.sum_univ_two, Fin.castLE, hp0.ne']⟩
  obtain ⟨i, hi⟩ := H _ 1 V s (by simp) hV hs hs0 hs1 hA.symm (hA ▸ hli) (hA ▸ hspan)
  have hfil : (Finset.univ.filter (fun r : Fin 3 => 2 - 1 ≤ r.val)) = {1, 2} := by
    ext r; fin_cases r <;> simp
  fin_cases i
  · have := hi ![0, 1, 0] (by intro j hj; fin_cases j <;> simp at hj ⊢)
    rw [hfil] at this
    simp [Fin.sum_univ_three, V, Equiv.swap_apply_def, Finset.sum_pair] at this
    nlinarith
  · have := hi ![0, 0, 1] (by intro j hj; fin_cases j <;> simp at hj ⊢)
    rw [hfil] at this
    simp [Fin.sum_univ_three, V, Equiv.swap_apply_def, Finset.sum_pair] at this
    nlinarith
