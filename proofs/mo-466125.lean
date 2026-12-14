import OMAStatements.S_mo_466125

open OMA.S_mo_466125

namespace OMA.P_mo_466125

noncomputable def dt : G 2 → ℝ := fun x => x.val.det

def sg : G 2 := ⟨!![-1, 0; 0, 1], by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]⟩

lemma sg_block : block 1 sg := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [sg]

lemma sg_det : sg.val.det = -1 := by
  simp [sg, Matrix.det_fin_two]

lemma dt_mul (a x : G 2) : dt (a * x) = a.val.det * dt x := by
  simp [dt, Matrix.det_mul]

end OMA.P_mo_466125

open OMA.P_mo_466125 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466125.main) := by
  intro h
  let V : Submodule ℝ (G 2 → ℝ) := Submodule.span ℝ {dt}
  have hdt0 : dt ≠ 0 := by
    intro h0
    have := congrFun h0 1
    simp [dt] at this
  have hV : V ≠ ⊥ := by
    intro hb
    have : dt ∈ V := Submodule.subset_span rfl
    rw [hb, Submodule.mem_bot] at this
    exact hdt0 this
  have hstable : stable V := by
    intro f hf a
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c * a.val.det, ?_⟩
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, dt_mul]
    ring
  have hirr : ∀ W ≤ V, stable W → W = ⊥ ∨ W = V := by
    intro W hW _
    by_cases hb : W = ⊥
    · exact Or.inl hb
    · right
      apply le_antisymm hW
      obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hW hwW)
      have hc0 : c ≠ 0 := by
        rintro rfl
        simp at hc
        exact hw0 hc.symm
      have : dt ∈ W := by
        have : c⁻¹ • w = dt := by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
        rw [← this]
        exact W.smul_mem _ hwW
      rw [Submodule.span_le]
      simpa using this
  have hcont : ∀ f ∈ V, Continuous f ∧ ∀ a, special 1 a → ∀ x, f (x*a) = f x := by
    intro f hf
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
    refine ⟨?_, ?_⟩
    · exact continuous_const.smul (Continuous.matrix_det continuous_subtype_val)
    · intro a ha x
      simp only [Pi.smul_apply, smul_eq_mul]
      simp [dt, Matrix.det_mul, ha.2]
  obtain ⟨f, hf, hf0, _, hright⟩ :=
    h 2 1 (by norm_num) (by norm_num) V hV hstable hirr hcont
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
  have h1 := hright sg sg_block 1
  simp only [Pi.smul_apply, smul_eq_mul, one_mul] at h1
  have e1 : dt sg = -1 := sg_det
  have e2 : dt 1 = 1 := by simp [dt]
  rw [e1, e2] at h1
  have : c = 0 := by linarith
  apply hf0
  rw [this, zero_smul]
