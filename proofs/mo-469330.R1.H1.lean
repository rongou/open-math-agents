import OMAReductions.R_mo_469330_R1

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_469330

theorem OMA.solution : OMA.R_mo_469330_R1.H1 := by
  intro V _ _ ρ hirr
  let z : SL2 := rotation Real.pi
  have hz : (z : Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
    change (rotation Real.pi : Matrix (Fin 2) (Fin 2) ℝ) = -1
    rw [OMA.S_mo_469330.rotation, Matrix.SpecialLinearGroup.coe_mk]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Real.cos_pi, Real.sin_pi, Matrix.one_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
  have hzz : z * z = 1 := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change ((↑(z * z) : Matrix (Fin 2) (Fin 2) ℝ) i j) =
      (↑(1 : SL2) : Matrix (Fin 2) (Fin 2) ℝ) i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one, hz]
    simp
  have hzg (g : SL2) : z * g = g * z := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change ((↑(z * g) : Matrix (Fin 2) (Fin 2) ℝ) i j) =
      (↑(g * z) : Matrix (Fin 2) (Fin 2) ℝ) i j
    simp only [Matrix.SpecialLinearGroup.coe_mul, hz, neg_mul, mul_neg, one_mul, mul_one]
  have hmul (g h : SL2) (v : V) : ρ (g * h) v = ρ g (ρ h v) := by
    rw [map_mul]
    rfl
  have hinvol (v : V) : ρ z (ρ z v) = v := by
    rw [← hmul, hzz, map_one]
    rfl
  -- Irreducibility applies to the closed subspace of fixed vectors.
  let F : V →L[ℂ] V := (ρ z).toContinuousLinearMap - ContinuousLinearMap.id ℂ V
  have hfixed (v : V) : v ∈ F.ker ↔ ρ z v = v := by
    change ρ z v - v = 0 ↔ ρ z v = v
    exact sub_eq_zero
  have hinv (g : SL2) (v : V) (hv : v ∈ F.ker) : ρ g v ∈ F.ker := by
    rw [hfixed] at hv ⊢
    rw [← hmul, hzg, hmul, hv]
  have hsign : ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ v : V, ρ z v = ε • v := by
    rcases hirr F.ker F.isClosed_ker hinv with hbot | htop
    · refine ⟨-1, Or.inr rfl, fun v => ?_⟩
      -- The sum of a vector and its image under an involution is fixed.
      have hw : ρ z v + v ∈ F.ker := by
        rw [hfixed, map_add, hinvol, add_comm v]
      rw [hbot, Submodule.mem_bot] at hw
      simpa only [neg_one_smul] using eq_neg_of_add_eq_zero_left hw
    · refine ⟨1, Or.inl rfl, fun v => ?_⟩
      rw [one_smul, ← hfixed, htop]
      exact Submodule.mem_top
  obtain ⟨ε, hε, hscalar⟩ := hsign
  refine ⟨ε, hε, hscalar, fun m v hdiff hw => ?_⟩
  have hchar : Complex.exp ((m : ℂ) * (Real.pi : ℂ) * Complex.I) = (-1 : ℂ) ^ m := by
    rw [mul_assoc, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have heq : ((-1 : ℂ) ^ m) • v = ε • v := by
    rw [← hchar, ← hw Real.pi]
    exact hscalar v
  have hzero : (((-1 : ℂ) ^ m) - ε) • v = 0 := by
    rw [sub_smul, heq, sub_self]
  exact (smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hdiff)
