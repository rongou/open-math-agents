import OMAStatements.S_mo_201004

open OMA.S_mo_201004

namespace OMA.P_mo_201004

lemma coll_update {n : ℕ} {X : Type*} [TopologicalSpace X] (φ : Fin n → C(X, ℝ))
    (t : Fin n → X) (i : Fin n) (x : X) :
    (coll φ t).updateCol i (fun j => φ j x) = coll φ (Function.update t i x) := by
  ext j k
  rw [Matrix.updateCol_apply]
  simp only [coll, Matrix.of_apply, Function.update_apply]
  split_ifs <;> rfl

lemma cont_det {n : ℕ} {X : Type*} [TopologicalSpace X] (φ : Fin n → C(X, ℝ)) :
    Continuous fun t : Fin n → X => |(coll φ t).det| := by
  apply Continuous.abs
  apply Continuous.matrix_det
  apply continuous_matrix
  intro j i
  simp only [coll, Matrix.of_apply]
  exact (φ j).continuous.comp (continuous_apply i)

end OMA.P_mo_201004

theorem OMA.solution : type_of% @OMA.S_mo_201004.main := by
  intro n hn X _ _ φ ⟨t1, ht1⟩
  obtain ⟨t0, -, hmax⟩ := (isCompact_univ : IsCompact (Set.univ : Set (Fin n → X))).exists_isMaxOn
    ⟨t1, Set.mem_univ _⟩ (OMA.P_mo_201004.cont_det φ).continuousOn
  have hle : ∀ t, |(coll φ t).det| ≤ |(coll φ t0).det| := fun t => hmax (Set.mem_univ t)
  have hpos : 0 < |(coll φ t0).det| := lt_of_lt_of_le (abs_pos.mpr ht1) (hle t1)
  have hne : (coll φ t0).det ≠ 0 := abs_pos.mp hpos
  refine ⟨t0, hne, ?_⟩
  intro c x
  set M := coll φ t0 with hM
  set w : Fin n → ℝ := fun j => φ j x with hw
  set a := M.cramer w with ha
  set v : Fin n → ℝ := fun i => spline φ c (t0 i) with hv
  have hva : v = Matrix.vecMul c M := by
    funext i
    simp only [hv, spline, Matrix.vecMul, dotProduct, hM, coll, Matrix.of_apply]
  have hai : ∀ i, |a i| ≤ |M.det| := by
    intro i
    rw [ha, Matrix.cramer_apply, hw, hM, OMA.P_mo_201004.coll_update]
    exact hle _
  have key : M.det * spline φ c x = v ⬝ᵥ a := by
    have h1 : spline φ c x = c ⬝ᵥ w := by
      simp only [spline, dotProduct, hw]
    rw [hva, ← Matrix.dotProduct_mulVec, ha, Matrix.mulVec_cramer, h1, dotProduct_smul,
      smul_eq_mul]
  have hb : |v ⬝ᵥ a| ≤ (n : ℝ) * ‖v‖ * |M.det| := by
    calc |v ⬝ᵥ a| = |∑ i, v i * a i| := rfl
      _ ≤ ∑ i, |v i * a i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, ‖v‖ * |M.det| := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul]
          have h1 : |v i| ≤ ‖v‖ := by
            have := norm_le_pi_norm v i
            rwa [Real.norm_eq_abs] at this
          exact mul_le_mul h1 (hai i) (abs_nonneg _) (norm_nonneg _)
      _ = (n : ℝ) * ‖v‖ * |M.det| := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hk : |M.det| * |spline φ c x| ≤ |M.det| * ((n : ℝ) * ‖v‖) := by
    rw [← abs_mul, key]
    linarith [hb]
  exact le_of_mul_le_mul_left hk hpos
