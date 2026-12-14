import OMAStatements.S_mo_271336

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_271336.main) := by
  rintro ⟨n, hn, A, hskew, hellip⟩
  have hpos : 0 < n := by omega
  let z : Fin n := ⟨0, hpos⟩
  let e0 : Fin n → ℝ := fun i => if i = z then 1 else 0
  have he0 : e0 ≠ 0 := by
    intro h
    have h0 := congr_fun h z
    simp [e0] at h0
  have hbij := hellip e0 he0 e0 he0
  have hzero :
      (fun k : Fin n =>
        ∑ p : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          A k p i j * e0 i * e0 p * e0 j) =
      (fun k : Fin n =>
        ∑ p : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          A k p i j * e0 i * e0 p * (0 : Fin n → ℝ) j) := by
    funext k
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    apply Finset.sum_eq_zero
    intro p _
    have hdiag : A k p z z = 0 := by
      have h := hskew k p z z
      linarith
    simp [e0, hdiag]
  have heq := hbij.1 hzero
  exact he0 heq
