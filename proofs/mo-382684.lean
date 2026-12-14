import OMAStatements.S_mo_382684

open OMA.S_mo_382684

private lemma kihara_Δ (c : ℚ) :
    (kiharaCurve c).Δ = c ^ 6 * (1 + c) ^ 3 * (1 + 9 * c) := by
  simp only [kiharaCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private lemma kihara_nonsingular_P (c : ℚ) (hc0 : c ≠ 0) (hc1 : c ≠ -1) :
    (kiharaCurve c).toAffine.Nonsingular (c ^ 2) (c ^ 2 * (c + 1) / 2) := by
  have hc1' : c + 1 ≠ 0 := by
    intro h; exact hc1 (by linarith)
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨?_, Or.inr ?_⟩
  · simp only [WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.toAffine, kiharaCurve]
    ring
  · simp only [WeierstrassCurve.toAffine, kiharaCurve]
    intro h
    apply mul_ne_zero (pow_ne_zero 2 hc0) hc1'
    linarith

private lemma kihara_nonsingular_Q (c : ℚ) (hc0 : c ≠ 0) :
    (kiharaCurve c).toAffine.Nonsingular 0 0 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨?_, Or.inl ?_⟩
  · simp only [WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.toAffine, kiharaCurve]
    ring
  · simp only [WeierstrassCurve.toAffine, kiharaCurve]
    intro h
    apply pow_ne_zero 3 hc0
    linarith

private lemma kihara_P_order_three (c : ℚ) (hc0 : c ≠ 0) (hc1 : c ≠ -1) :
    let P : (kiharaCurve c).toAffine.Point :=
      .some _ _ (kihara_nonsingular_P c hc0 hc1)
    2 • P = -P ∧ P ≠ 0 := by
  intro P
  have hc1' : c + 1 ≠ 0 := by
    intro h; exact hc1 (by linarith)
  have hne : P ≠ 0 := by intro h; dsimp [P] at h; cases h
  refine ⟨?_, hne⟩
  rw [two_nsmul, WeierstrassCurve.Affine.Point.add_def, WeierstrassCurve.Affine.Point.neg_def]
  dsimp only [P]
  have hne_negY : ¬ (c ^ 2 = c ^ 2 ∧
      c ^ 2 * (c + 1) / 2 = (kiharaCurve c).toAffine.negY (c ^ 2) (c ^ 2 * (c + 1) / 2)) := by
    simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, kiharaCurve]
    rintro ⟨_, h⟩
    apply mul_ne_zero (pow_ne_zero 2 hc0) hc1'
    linarith
  have hne_y : c ^ 2 * (c + 1) / 2 ≠ -(c ^ 2 * (c + 1) / 2) := by
    intro h
    apply mul_ne_zero (pow_ne_zero 2 hc0) hc1'
    linarith
  have hslope : (kiharaCurve c).toAffine.slope (c ^ 2) (c ^ 2)
      (c ^ 2 * (c + 1) / 2) (c ^ 2 * (c + 1) / 2) = (3 * c + 1) / 2 := by
    rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg (fun h => hne_negY ⟨rfl, h⟩)]
    simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, kiharaCurve]
    have hden : c ^ 2 * (c + 1) / 2 - (-(c ^ 2 * (c + 1) / 2) - 0 * c ^ 2 - 0) =
        c ^ 2 * (c + 1) := by ring
    rw [hden]
    have hden0 : c ^ 2 * (c + 1) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc0) hc1'
    field_simp [hden0]
    ring
  simp only [WeierstrassCurve.Affine.Point.add, WeierstrassCurve.Affine.Point.neg]
  split_ifs with h
  · exfalso; exact hne_negY ⟨rfl, h.2⟩
  congr 1
  · rw [hslope]
    simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.toAffine, kiharaCurve]
    ring
  · rw [hslope]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.toAffine, kiharaCurve]
    ring

private lemma kihara_Q_order_two (c : ℚ) (hc0 : c ≠ 0) :
    let Q : (kiharaCurve c).toAffine.Point :=
      .some _ _ (kihara_nonsingular_Q c hc0)
    2 • Q = 0 ∧ Q ≠ 0 := by
  intro Q
  have hne : Q ≠ 0 := by intro h; dsimp [Q] at h; cases h
  refine ⟨?_, hne⟩
  rw [two_nsmul, add_eq_zero_iff_eq_neg, WeierstrassCurve.Affine.Point.neg_def]
  dsimp only [Q]
  simp only [WeierstrassCurve.Affine.Point.neg]
  congr 1
  simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, kiharaCurve]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_382684.main := by
  intro c hc0 hc1 hc9
  have hc1' : 1 + c ≠ 0 := by
    intro h; exact hc1 (by linarith)
  refine ⟨?_, ?_⟩
  · rw [kihara_Δ]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 6 hc0) (pow_ne_zero 3 hc1')) hc9
  · let P : (kiharaCurve c).toAffine.Point :=
      .some _ _ (kihara_nonsingular_P c hc0 hc1)
    let Q : (kiharaCurve c).toAffine.Point :=
      .some _ _ (kihara_nonsingular_Q c hc0)
    obtain ⟨h2P, hP0⟩ := kihara_P_order_three c hc0 hc1
    obtain ⟨h2Q, hQ0⟩ := kihara_Q_order_two c hc0
    have h3P : 3 • P = 0 := by
      have : 3 • P = 2 • P + P := by rw [succ_nsmul]
      rw [this, h2P, neg_add_cancel]
    refine ⟨P + Q, ?_, ?_, ?_⟩
    · rw [nsmul_add]
      have h6P : 6 • P = 0 := by
        have : (6 : ℕ) = 2 * 3 := rfl
        rw [this, mul_nsmul', h3P, nsmul_zero]
      have h6Q : 6 • Q = 0 := by
        have : (6 : ℕ) = 3 * 2 := rfl
        rw [this, mul_nsmul', h2Q, nsmul_zero]
      rw [h6P, h6Q, add_zero]
    · rw [nsmul_add, h2P, h2Q, add_zero]
      exact neg_ne_zero.mpr hP0
    · rw [nsmul_add, h3P, zero_add]
      have h3Q : 3 • Q = Q := by
        have : 3 • Q = 2 • Q + Q := by rw [succ_nsmul]
        rw [this, h2Q, zero_add]
      rw [h3Q]
      exact hQ0
