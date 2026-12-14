import OMAStatements.S_mo_363035
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363035.main) := by
  intro h
  have hn : ∀ t : ℝ, ‖Complex.exp ((t : ℂ) ^ 2 * Complex.I)‖ = 1 := by
    intro t
    rw [← Complex.ofReal_pow]
    exact Complex.norm_exp_ofReal_mul_I _
  have hg : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) ^ 2 * Complex.I))
      (Complex.exp ((t : ℂ) ^ 2 * Complex.I) * (2 * (t : ℂ) * Complex.I)) t := by
    intro t
    have h1 := ((hasDerivAt_pow 2 t).ofReal_comp).mul_const Complex.I
    simpa using h1.cexp
  have hgs : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => Complex.exp ((s : ℂ) ^ 2 * Complex.I)) :=
    Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.pow 2).mul contDiff_const)
  have hfs : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℂ => Complex.exp ((x.re : ℂ) ^ 2 * Complex.I)) :=
    hgs.comp Complex.reCLM.contDiff
  obtain ⟨C, hC⟩ := h ℂ 0 (fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ ℂ (Fin 0)
      (Complex.exp ((x.re : ℂ) ^ 2 * Complex.I)))
    ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ ℂ ℂ (Fin 0)).contDiff.comp hfs)
    ⟨1, fun x => by simp [hn]⟩
  have hd : ∀ x : ℂ, fderiv ℝ (fun x : ℂ => Complex.exp ((x.re : ℂ) ^ 2 * Complex.I)) x 1 =
      Complex.exp ((x.re : ℂ) ^ 2 * Complex.I) * (2 * (x.re : ℂ) * Complex.I) := by
    intro x
    have h2 : HasFDerivAt (fun x : ℂ => Complex.exp ((x.re : ℂ) ^ 2 * Complex.I)) _ x :=
      (hg x.re).hasFDerivAt.comp x Complex.reCLM.hasFDerivAt
    rw [h2.fderiv]
    simp
  have key : ∀ t : ℝ, 2 * |t| ≤ C := by
    intro t
    have h3 := hC (t : ℂ)
    rw [extDeriv_constOfIsEmpty] at h3
    have h4 := ContinuousAlternatingMap.le_of_opNorm_le h3 (fun _ => (1 : ℂ))
    simpa [hd, hn] using h4
  have := key (|C| + 1)
  have h5 : |(|C| + 1)| = |C| + 1 := abs_of_nonneg (by positivity)
  rw [h5] at this
  linarith [le_abs_self C, abs_nonneg C]
