import OMAStatements.S_mo_58586

open OMA.S_mo_58586

namespace OMA.P_mo_58586

lemma key {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (hM : ∀ i j, j ∉ neighbors i → M i j = 0)
    (S : Finset (Fin n)) (z : Fin n → ℝ) (hz : ∀ j, j ∉ S → z j = 0) (i : Fin n) :
    rowResidual M q S (fun j => z j.val) i = (Matrix.mulVec M z) i + q i := by
  unfold rowResidual
  have h1 : ∀ j : S, (if j.val ∈ neighbors i then M i j.val * z j.val else 0)
      = M i j.val * z j.val := by
    intro j
    split_ifs with h
    · rfl
    · rw [hM i j.val h, zero_mul]
  rw [Fintype.sum_congr _ _ h1]
  rw [Finset.sum_coe_sort S (fun j => M i j * z j)]
  rw [Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by rw [hz j hj, mul_zero])]
  simp only [Matrix.mulVec, dotProduct]
  ring

end OMA.P_mo_58586

theorem OMA.solution : type_of% @OMA.S_mo_58586.main := by
  intro n M q hM
  constructor
  · rintro ⟨z, hz0, hw0, hc⟩
    simp only [dotProduct] at hc
    have hprod : ∀ i, z i * ((Matrix.mulVec M z) i + q i) = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => mul_nonneg (hz0 i) (hw0 i))).mp hc
      intro i
      exact this i (Finset.mem_univ i)
    have hzS : ∀ j, j ∉ Finset.univ.filter (fun i => z i ≠ 0) → z j = 0 := by
      intro j hj
      simpa using hj
    refine ⟨Finset.univ.filter (fun i => z i ≠ 0), fun j => z j.val, fun j => hz0 _, ?_, ?_⟩
    · intro i hi
      rw [OMA.P_mo_58586.key M q hM _ z hzS i]
      have hi' : z i ≠ 0 := by simpa using hi
      exact (mul_eq_zero.mp (hprod i)).resolve_left hi'
    · intro i hi
      rw [OMA.P_mo_58586.key M q hM _ z hzS i]
      exact hw0 i
  · rintro ⟨S, x, hx0, hS, hnS⟩
    obtain ⟨z, hzdef⟩ : ∃ z : Fin n → ℝ, z = fun i => if h : i ∈ S then x ⟨i, h⟩ else 0 :=
      ⟨_, rfl⟩
    have hxz : x = fun j => z j.val := by
      funext j
      rw [hzdef]
      simp
    have hzS : ∀ j, j ∉ S → z j = 0 := by
      intro j hj
      rw [hzdef]
      simp [hj]
    rw [hxz] at hS hnS
    refine ⟨z, ?_, ?_, ?_⟩
    · intro i
      rw [hzdef]
      dsimp only
      split_ifs with h
      · exact hx0 _
      · exact le_refl 0
    · intro i
      by_cases hi : i ∈ S
      · rw [← OMA.P_mo_58586.key M q hM S z hzS i]
        exact (hS i hi).ge
      · rw [← OMA.P_mo_58586.key M q hM S z hzS i]
        exact hnS i hi
    · simp only [dotProduct]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i ∈ S
      · rw [← OMA.P_mo_58586.key M q hM S z hzS i, hS i hi, mul_zero]
      · rw [hzS i hi, zero_mul]
