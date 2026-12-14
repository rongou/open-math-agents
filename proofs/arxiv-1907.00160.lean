import OMAStatements.S_arxiv_1907_00160

open OMA.S_arxiv_1907_00160 Matrix

private noncomputable def p : Process 1 1 where
  changeRate := 1
  shareRate := 1
  changeRate_pos := by norm_num
  shareRate_pos := by norm_num
  changeMixed := 0
  changeExclusive := 0
  offspringMixed := fun _ _ => 3
  offspringExclusive := fun _ _ => 3
  offspringAcross := fun _ _ => 1
  changeMixed_nonneg := by simp
  changeExclusive_nonneg := by simp
  changeMixed_substochastic := by simp
  changeExclusive_substochastic := by simp
  offspringMixed_nonneg := by norm_num
  offspringExclusive_nonneg := by norm_num
  offspringAcross_nonneg := by norm_num
  decomposes := ⟨0, 0, by norm_num⟩
  mixedIrreducible := by
    intro i j
    have : i = j := Subsingleton.elim _ _
    subst j
    exact Relation.ReflTransGen.refl
  exclusiveIrreducible := by
    intro i j
    have : i = j := Subsingleton.elim _ _
    subst j
    exact Relation.ReflTransGen.refl

private noncomputable def curve (a b t : ℝ) : ℝ :=
  (a + b * t) * Real.exp t - a

private theorem renewal (a b t : ℝ) :
    (∫ s in 0..t, Real.exp (-(2:ℝ) * s) *
      ((3*a+b+3*b*(t-s))*Real.exp (t-s)-2*a)) = curve a b t := by
  let F := fun s : ℝ => a * Real.exp (-2*s) - (a+b*(t-s))*Real.exp (t-3*s)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)]
  · simp [F, curve]
    ring
  · intro s _
    have h1 : HasDerivAt (fun x : ℝ => -2*x) (-2) s := by
      simpa using (hasDerivAt_id s).const_mul (-2:ℝ)
    have h2 : HasDerivAt (fun x : ℝ => t-3*x) (-3) s := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id s).const_mul (3:ℝ)).const_sub t
    have h3 : HasDerivAt (fun x : ℝ => a+b*(t-x)) (-b) s := by
      simpa only [id_eq, mul_neg_one] using (((hasDerivAt_id s).const_sub t).const_mul b).const_add a
    convert (h1.exp.const_mul a).sub (h3.mul h2.exp) using 1
    · rfl
    · have he : Real.exp (t-3*s) = Real.exp (-2*s) * Real.exp (t-s) := by
        rw [← Real.exp_add]
        congr 1
        ring
      simp only [Pi.mul_apply, Pi.sub_apply, he]
      ring
  · apply Continuous.intervalIntegrable
    fun_prop

private theorem rates (β : ℝ) (h : IsRate p.mixedGenerator β) : β = 1 := by
  obtain ⟨v, hv, h⟩ := h
  have hn : v 0 ≠ 0 := by
    intro hz
    apply hv
    funext i
    rw [show i = 0 from Subsingleton.elim _ _, hz]
    rfl
  have hh := congrFun h 0
  simp [Process.mixedGenerator, p, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.smul_apply] at hh
  rcases hh with he | hz
  · change (1:ℝ)*3 - (1+1) = β at he
    linarith
  · exact (hn hz).elim

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1907_00160.main) := by
  intro hm
  have hp : IsPerronRate p.exclusiveGenerator 1 := by
    refine ⟨fun _ => 1, by norm_num, ?_⟩
    funext i
    have : i = 0 := Subsingleton.elim _ _
    subst i
    norm_num [Process.exclusiveGenerator, p, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.smul_apply]
    change (1:ℝ)*3-2=1
    norm_num
  let y : ℝ → Fin 1 → ℝ := fun t _ => curve 1 3 t
  let z : ℝ → Fin 1 → ℝ := fun t _ => curve 3 0 t
  have hs : p.expectedShares y z := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      apply Continuous.continuousOn
      dsimp [y, curve]
      fun_prop
    · intro i
      apply Continuous.continuousOn
      dsimp [z, curve]
      fun_prop
    · intro t ht i
      change curve 1 3 t = _
      rw [← renewal 1 3 t]
      apply intervalIntegral.integral_congr
      intro s _
      simp [Process.mixedSource, p, y, z, curve, Fin.sum_univ_one]
      ring
    · intro t ht i
      change curve 3 0 t = _
      rw [← renewal 3 0 t]
      apply intervalIntegral.integral_congr
      intro s _
      simp [Process.exclusiveSource, p, z, curve, Fin.sum_univ_one]
      ring
  obtain ⟨β, hβ, g, h, o, he⟩ := hm 1 1 p 1 (by norm_num) hp y z hs
  have hb := rates β hβ
  subst β
  have e0 := he 0 (by norm_num) 0
  have e1 := he 1 (by norm_num) 0
  have e2 := he 2 (by norm_num) 0
  simp [y, curve] at e0 e1 e2
  rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add] at e2
  have hn : 0 < Real.exp 1 * (Real.exp 1 - 1) := by
    apply mul_pos (Real.exp_pos _)
    have := Real.exp_lt_exp.mpr (show (0:ℝ) < 1 by norm_num)
    simpa using sub_pos.mpr (show 1 < Real.exp 1 by simpa using this)
  have hz : 3 * (Real.exp 1 * (Real.exp 1 - 1)) = 0 := by
    linear_combination e2 - (Real.exp 1 + 1) * e1 + Real.exp 1 * e0
  linarith
