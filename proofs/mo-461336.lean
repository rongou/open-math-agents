import OMAStatements.S_mo_461336

open OMA.S_mo_461336

namespace OMA.P_mo_461336

lemma rowP (n : ℕ) (i : Fin n) :
    row (fun a b : Fin n => if a = b then (n : ℝ)⁻¹ else 0) i = (n : ℝ)⁻¹ := by
  unfold row
  simp

lemma colP (n : ℕ) (j : Fin n) :
    col (fun a b : Fin n => if a = b then (n : ℝ)⁻¹ else 0) j = (n : ℝ)⁻¹ := by
  unfold col
  simp

lemma rowQ (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    row (fun _ _ : Fin n => (n : ℝ)⁻¹ * (n : ℝ)⁻¹) i = (n : ℝ)⁻¹ := by
  unfold row
  have : (n : ℝ) ≠ 0 := by positivity
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  field_simp

lemma colQ (n : ℕ) (hn : 2 ≤ n) (j : Fin n) :
    col (fun _ _ : Fin n => (n : ℝ)⁻¹ * (n : ℝ)⁻¹) j = (n : ℝ)⁻¹ := by
  unfold col
  have : (n : ℝ) ≠ 0 := by positivity
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  field_simp

end OMA.P_mo_461336

open OMA.P_mo_461336

theorem OMA.solution : type_of% @OMA.S_mo_461336.main := by
  intro n hn
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hnpos : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hP : mutualInfo (fun a b : Fin n => if a = b then (n : ℝ)⁻¹ else 0) = Real.log n := by
      unfold mutualInfo
      simp only [rowP, colP]
      have h1 : ∀ i : Fin n, (∑ j : Fin n, (if i = j then (n : ℝ)⁻¹ else 0) *
          Real.log ((if i = j then (n : ℝ)⁻¹ else 0) / ((n : ℝ)⁻¹ * (n : ℝ)⁻¹)))
          = (n : ℝ)⁻¹ * Real.log n := by
        intro i
        have : ∀ j : Fin n, (if i = j then (n : ℝ)⁻¹ else 0) *
            Real.log ((if i = j then (n : ℝ)⁻¹ else 0) / ((n : ℝ)⁻¹ * (n : ℝ)⁻¹))
            = if i = j then (n : ℝ)⁻¹ * Real.log n else 0 := by
          intro j
          split_ifs
          · congr 2
            field_simp
          · simp
        rw [Finset.sum_congr rfl (fun j _ => this j)]
        simp
      rw [Finset.sum_congr rfl (fun i _ => h1 i)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
  have hQ : mutualInfo (fun _ _ : Fin n => (n : ℝ)⁻¹ * (n : ℝ)⁻¹) = 0 := by
      unfold mutualInfo
      simp only [rowQ n hn, colQ n hn]
      simp
  refine ⟨fun a b => if a = b then (n : ℝ)⁻¹ else 0,
    fun _ _ => (n : ℝ)⁻¹ * (n : ℝ)⁻¹, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    refine ⟨?_, by positivity⟩
    dsimp only
    split_ifs <;> positivity
  · have := fun i => rowP n i
    unfold row at this
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · have := fun i => rowQ n hn i
    unfold row at this
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · exact fun i => ⟨rowP n i, rowQ n hn i⟩
  · exact fun j => ⟨colP n j, colQ n hn j⟩
  · intro δ
    unfold probable
    simp only [colP, colQ n hn]
  · intro δ ε
    have : probable (fun a b : Fin n => if a = b then (n : ℝ)⁻¹ else 0) δ
        = probable (fun _ _ : Fin n => (n : ℝ)⁻¹ * (n : ℝ)⁻¹) δ := by
      unfold probable
      simp only [colP, colQ n hn]
    rw [this]
  · exact hP
  · exact hQ
  · rw [hP, hQ]
    have : (1 : ℝ) < n := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact ne_of_gt (Real.log_pos this)
