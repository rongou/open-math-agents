import OMAStatements.S_mo_220498

open OMA.S_mo_220498

theorem OMA.solution : type_of% @OMA.S_mo_220498.main := by
  intro E F _ _ _ _ _ _ j A u f hju hu hAu hf heq t h hh
  have hAtu : ∀ c : E →L[ℝ] F, ∀ a b : ℝ,
      IntervalIntegrable (fun s => c (u s)) MeasureTheory.volume a b := fun c a b =>
    ⟨c.integrable_comp (hu a b).1, c.integrable_comp (hu a b).2⟩
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun s => j (u s)) MeasureTheory.volume a b :=
    fun a b => hju.intervalIntegrable a b
  have key : (fun r => h⁻¹ • (∫ s in r..r+h, j (u s))) =
      fun r => h⁻¹ • ((∫ s in (0:ℝ)..r+h, j (u s)) - ∫ s in (0:ℝ)..r, j (u s)) := by
    funext r
    rw [intervalIntegral.integral_interval_sub_left (hint 0 (r+h)) (hint 0 r)]
  rw [key]
  have d1 : HasDerivAt (fun r => ∫ s in (0:ℝ)..r+h, j (u s)) (j (u (t+h))) t :=
    ((hju.integral_hasStrictDerivAt 0 (t+h)).hasDerivAt.comp_add_const t h)
  have d2 : HasDerivAt (fun r => ∫ s in (0:ℝ)..r, j (u s)) (j (u t)) t :=
    (hju.integral_hasStrictDerivAt 0 t).hasDerivAt
  have d := (d1.sub d2).const_smul h⁻¹
  convert d using 1
  · rfl
  rw [heq t (t+h)]
  have e1 : (∫ s in t..t+h, (A s - A t) (u s)) =
      (∫ s in t..t+h, A s (u s)) - A t (∫ s in t..t+h, u s) := by
    simp only [ContinuousLinearMap.sub_apply]
    rw [intervalIntegral.integral_sub (hAu t (t+h)) (hAtu (A t) t (t+h)),
      (A t).intervalIntegral_comp_comm (hu t (t+h))]
  rw [e1, map_smul, smul_sub, smul_sub]
  exact sub_sub_sub_cancel_right _ _ _
