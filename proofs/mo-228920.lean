import OMAStatements.S_mo_228920
import Mathlib.Tactic.Linarith

open OMA.S_mo_228920

theorem OMA.solution : type_of% @OMA.S_mo_228920.main := by
  intro n hn hsurj
  let h : Matrix.GeneralLinearGroup (Fin n) ℂ :=
    ⟨(2 : ℂ) • 1, (2⁻¹ : ℂ) • 1, by simp [smul_smul], by simp [smul_smul]⟩
  obtain ⟨g, hg⟩ := hsurj h
  have hdet_eq : ((Matrix.GeneralLinearGroup.det (langMap n g) : ℂˣ) : ℂ) =
      ((Matrix.GeneralLinearGroup.det h : ℂˣ) : ℂ) := by
    rw [hg]
  have hlhs : Complex.normSq ((Matrix.GeneralLinearGroup.det (langMap n g) : ℂˣ) : ℂ) = 1 := by
    simp only [langMap, map_mul, map_inv, Matrix.GeneralLinearGroup.map_det,
      Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map, MonoidHom.coe_coe,
      Complex.normSq_inv, Complex.normSq_conj]
    have hne : Complex.normSq ((Matrix.GeneralLinearGroup.det g : ℂˣ) : ℂ) ≠ 0 :=
      (Complex.normSq_pos.mpr (Units.ne_zero _)).ne'
    exact inv_mul_cancel₀ hne
  have hrhs : Complex.normSq ((Matrix.GeneralLinearGroup.det h : ℂˣ) : ℂ) = (4 : ℝ) ^ n := by
    change Complex.normSq ((2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det = (4 : ℝ) ^ n
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, map_pow]
    norm_num [Complex.normSq_ofNat]
  rw [hdet_eq, hrhs] at hlhs
  have h4 : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  linarith
