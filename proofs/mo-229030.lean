import OMAStatements.S_mo_229030

open OMA.S_mo_229030

private theorem c11 : comps 1 1 = {![1]} := by
  apply Finset.ext
  intro c
  simp [comps, Fintype.mem_piFinset, Fin.sum_univ_one, funext_iff, Fin.forall_fin_one]

private theorem c21 : comps 2 1 = {![2]} := by
  apply Finset.ext
  intro c
  simp [comps, Fintype.mem_piFinset, Fin.sum_univ_one, funext_iff, Fin.forall_fin_one]
  omega

private theorem c31 : comps 3 1 = {![3]} := by
  apply Finset.ext
  intro c
  simp [comps, Fintype.mem_piFinset, Fin.sum_univ_one, funext_iff, Fin.forall_fin_one]
  omega

private theorem c22 : comps 2 2 = {![1, 1]} := by
  apply Finset.ext
  intro c
  simp [comps, Fintype.mem_piFinset, Fin.sum_univ_two, funext_iff, Fin.forall_fin_two]
  omega

private theorem c32 : comps 3 2 = {![1, 2], ![2, 1]} := by
  apply Finset.ext
  intro c
  simp [comps, Fintype.mem_piFinset, Fin.sum_univ_two, funext_iff, Fin.forall_fin_two]
  omega

private theorem c33 : comps 3 3 = {![1, 1, 1]} := by
  apply Finset.ext
  intro c
  simp [comps, Fintype.mem_piFinset, Fin.sum_univ_three, funext_iff, Fin.forall_fin_succ]
  omega

theorem OMA.solution : type_of% @OMA.S_mo_229030.main := by
  classical
  intro n hn f g hf hg x
  obtain ⟨hnl, hnu⟩ := Finset.mem_Icc.mp hn
  have i1 : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  have i2 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have i3 : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  have hd : (![1, 2] : Fin 2 → ℕ) ≠ ![2, 1] := by
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  have hv : (![1, 1, 1] : Fin 3 → ℕ) 2 = 1 := rfl
  interval_cases n
  · rw [i1, iteratedDeriv_one, deriv_comp x (hg.differentiable (by simp) _)
      (hf.differentiable (by simp) _)]
    norm_num [c11, Fin.prod_univ_one, iteratedDeriv_one]
  · rw [i2, iteratedDeriv_comp_two
      (hg.of_le (show 2 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by exact WithTop.coe_le_coe.mpr le_top)).contDiffAt
      (hf.of_le (show 2 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by exact WithTop.coe_le_coe.mpr le_top)).contDiffAt]
    norm_num [c21, c22, Fin.prod_univ_one, Fin.prod_univ_two, iteratedDeriv_one,
      Nat.factorial]
    <;> ring
  · rw [i3, iteratedDeriv_comp_three
      (hg.of_le (show 3 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by exact WithTop.coe_le_coe.mpr le_top)).contDiffAt
      (hf.of_le (show 3 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by exact WithTop.coe_le_coe.mpr le_top)).contDiffAt]
    norm_num [c31, c32, c33, hd, hv, Fin.prod_univ_one, Fin.prod_univ_two,
      Fin.prod_univ_three, iteratedDeriv_one, Nat.factorial]
    <;> ring
