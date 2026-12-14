import OMAStatements.S_mo_323554

open OMA.S_mo_323554
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323554.main) := by
  intro h
  have hb : ContDiff ℝ ∞ (fun x : ℝ => (1 + x ^ 2)⁻¹) := by
    apply ContDiff.inv (by fun_prop)
    intro x
    positivity
  have hpos : ∀ x : ℝ, 0 < (fun _ : ℝ => (1:ℝ)) x ∧ 0 < (fun x : ℝ => (1 + x ^ 2)⁻¹) x := by
    intro x
    refine ⟨one_pos, ?_⟩
    simp only
    positivity
  obtain ⟨C, hC, h1, -⟩ := h (fun _ => 1) (fun x => (1 + x ^ 2)⁻¹) contDiff_const hb hpos 0
    ⟨1, by
      intro j hj x
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [tensorLength, tensorDer]
      have h0 : 0 < (1 + x ^ 2)⁻¹ := by positivity
      have h1' : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      simp only [div_one, Real.sqrt_one, one_pow, one_mul]
      rw [abs_le]
      constructor <;> linarith⟩
  have key := (h1 id contDiff_id 1 le_rfl le_rfl C).1
  simp only [tensorLength, tensorDer] at key
  simp at key
  have hlt : C < Real.sqrt (1 + C ^ 2) := by
    rw [Real.lt_sqrt hC.le]
    linarith
  linarith
