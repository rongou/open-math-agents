import OMAStatements.S_mo_462528

noncomputable section
open Set Filter Matrix
open scoped Topology ContDiff SchwartzMap Matrix
namespace OMA.S_mo_462528

def cutoff (t : ℝ) := Real.smoothTransition t * Real.exp (-t)

theorem cutoff_smooth : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.mul (Real.contDiff_exp.comp contDiff_neg)

def profile : SchwartzMap ℝ ℝ where
  toFun := cutoff
  smooth' := cutoff_smooth
  decay' := by
    intro k n
    let H := fun x : ℝ => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n cutoff x‖
    have hH : Continuous H :=
      (continuous_norm.pow _).mul ((cutoff_smooth.continuous_iteratedFDeriv (mod_cast le_top)).norm)
    obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hH.continuousOn
    refine ⟨max M (k.factorial : ℝ),?_⟩
    intro x
    by_cases h0 : x < 0
    · have he : cutoff =ᶠ[𝓝 x] (0 : ℝ → ℝ) := by
        filter_upwards [eventually_lt_nhds h0] with y hy
        simp [cutoff,Real.smoothTransition.zero_of_nonpos hy.le]
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,(he.iteratedDeriv n).eq_of_nhds,
        iteratedDeriv_const_zero,norm_zero,mul_zero]
      exact (by positivity : (0:ℝ) ≤ k.factorial).trans (le_max_right ..)
    by_cases h1 : 1 < x
    · have he : cutoff =ᶠ[𝓝 x] (fun y : ℝ => Real.exp (-1*y)) := by
        filter_upwards [eventually_gt_nhds h1] with y hy
        simp [cutoff,Real.smoothTransition.one_of_one_le hy.le]
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,(he.iteratedDeriv n).eq_of_nhds,
        iteratedDeriv_exp_const_mul]
      have hh := (div_le_iff₀ (by positivity : (0:ℝ) < k.factorial)).mp
        (Real.pow_div_factorial_le_exp x (le_of_not_gt h0) k)
      simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,neg_mul,Real.exp_neg,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.exp_pos x).le),Real.norm_of_nonneg (le_of_not_gt h0)]
      exact ((mul_inv_le_iff₀' (Real.exp_pos x)).mpr (by linarith only [hh])).trans (le_max_right ..)
    exact (hM ⟨x,⟨le_of_not_gt h0,le_of_not_gt h1⟩,rfl⟩).trans (le_max_left ..)


def radiusArg (x : Space) := 1 + ‖x‖^2

def envelope : SchwartzMap Space ℝ :=
  SchwartzMap.compCLM ℝ (g := radiusArg) (by unfold radiusArg; fun_prop)
    (by
      refine ⟨1,1,fun x => ?_⟩
      have hp : 0 ≤ radiusArg x := by unfold radiusArg; positivity
      change ‖x‖ ≤ 1 * (1+‖radiusArg x‖)^1
      rw [Real.norm_of_nonneg hp,pow_one,one_mul]
      unfold radiusArg
      nlinarith [sq_nonneg (‖x‖-1)]) profile

theorem envelope_apply (x : Space) : envelope x = Real.exp (-(radiusArg x)) := by
  change Real.smoothTransition (radiusArg x) * _ = _
  rw [Real.smoothTransition.one_of_one_le (by unfold radiusArg; linarith [sq_nonneg ‖x‖]),one_mul]

def angle (x : Space) := x 0 * x 1 / envelope x

theorem angle_smooth : ContDiff ℝ ∞ angle := by
  exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)).div envelope.smooth'
      (fun x => by rw [envelope_apply]; exact (Real.exp_pos _).ne')

def rotation (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos t, -Real.sin t, 0; Real.sin t, Real.cos t, 0; 0, 0, 1]

theorem rotation_mem (t : ℝ) : rotation t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hs := Real.sin_sq_add_cos_sq t
  rw [Matrix.mem_specialOrthogonalGroup_iff,Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotation,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ,Matrix.one_apply] <;>
      nlinarith only [hs]
  · simp [rotation,Matrix.det_fin_three]
    nlinarith only [hs]

theorem smooth_field (i j : Fin 3) : ContDiff ℝ ∞ (fun x => rotation (angle x) i j) := by
  fin_cases i <;> fin_cases j <;> simp [rotation] <;>
    first | exact Real.contDiff_cos.comp angle_smooth | exact Real.contDiff_sin.comp angle_smooth
          | exact (Real.contDiff_sin.comp angle_smooth).neg | exact contDiff_const

def direction : Space := EuclideanSpace.single (1 : Fin 3) 1

def line (t s : ℝ) : Space := EuclideanSpace.single (0 : Fin 3) t + s • direction

theorem line_deriv (t : ℝ) : HasDerivAt (line t) direction 0 := by
  change HasDerivAt (fun s : ℝ => EuclideanSpace.single (0 : Fin 3) t + s • direction) direction 0
  simpa only [id_eq,one_smul] using (((hasDerivAt_id (0:ℝ)).smul_const direction).const_add
    (EuclideanSpace.single (0 : Fin 3) t))

theorem line_zero (t s : ℝ) : line t s 0 = t := by
  simp [line,direction]

theorem line_one (t s : ℝ) : line t s 1 = s := by
  simp [line,direction]

def output (x : Space) := Real.sin (angle x) * envelope x

theorem output_slope (t : ℝ) : HasDerivAt (fun s => output (line t s)) t 0 := by
  let a := envelope (line t 0)
  have ha : a ≠ 0 := (envelope_apply _).trans_ne (Real.exp_pos _).ne'
  obtain ⟨d,hd⟩ : ∃ d, HasDerivAt (fun s => envelope (line t s)) d 0 :=
    ⟨_,(envelope.hasFDerivAt (line t 0)).comp_hasDerivAt 0 (line_deriv t)⟩
  have hangle : HasDerivAt (fun s => angle (line t s)) (t / a) 0 := by
    have hh := ((hasDerivAt_id (0:ℝ)).const_mul t).fun_div hd ha
    have hder : (t * 1 * envelope (line t 0) - t * id (0:ℝ) * d) / envelope (line t 0)^2 = t / a := by
      change (t * 1 * a - t * 0 * d) / a^2 = t/a
      field_simp
      ring
    rw [hder] at hh
    simpa only [angle,line_zero,line_one,id_eq] using hh
  have hzero : angle (line t 0) = 0 := by simp [angle,line_zero,line_one]
  have hh := hangle.sin.fun_mul hd
  change HasDerivAt (fun s => Real.sin (angle (line t s)) * envelope (line t s)) t 0
  have heq : Real.cos (angle (line t 0)) * (t / a) * envelope (line t 0)
      + Real.sin (angle (line t 0)) * d = t := by
    rw [hzero,Real.cos_zero,Real.sin_zero,one_mul,zero_mul,add_zero]
    change t/a*a = t
    exact div_mul_cancel₀ t ha
  rwa [heq] at hh

theorem not_schwartz : ¬ ∃ F : SchwartzMap Space ℝ, ∀ x, F x = output x := by
  rintro ⟨F,hF⟩
  let D := SchwartzMap.fderivCLM ℝ Space ℝ F
  let C := (SchwartzMap.seminorm ℝ 0 0 D) * ‖direction‖
  have bound (t : ℝ) : ‖t‖ ≤ C := by
    have hh := (F.hasFDerivAt (line t 0)).comp_hasDerivAt 0 (line_deriv t)
    have hh' : HasDerivAt (fun s => output (line t s)) (fderiv ℝ F (line t 0) direction) 0 := by
      simpa only [Function.comp_def,hF] using hh
    have eqt := (output_slope t).unique hh'
    rw [eqt]
    exact ((fderiv ℝ F (line t 0)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (D.norm_le_seminorm ℝ (line t 0)) (norm_nonneg _))
  have h := bound (|C|+1)
  rw [Real.norm_of_nonneg (by positivity)] at h
  linarith [le_abs_self C]

theorem full : ∃ (A : Space → Matrix (Fin 3) (Fin 3) ℝ) (f : Fin 3 → SchwartzMap Space ℝ),
    (∀ x, A x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
    (∀ i j, ContDiff ℝ ∞ (fun x => A x i j)) ∧
    ¬ ∃ h : Fin 3 → SchwartzMap Space ℝ, ∀ j x, h j x = ∑ i, A x j i * f i x := by
  let f : Fin 3 → SchwartzMap Space ℝ := fun i => if i = 0 then envelope else 0
  refine ⟨fun x => rotation (angle x),f,fun x => rotation_mem (angle x),smooth_field,?_⟩
  rintro ⟨h,hh⟩
  apply not_schwartz
  refine ⟨h 1,fun x => ?_⟩
  simpa [f,output,rotation,Fin.sum_univ_succ] using hh 1 x

end OMA.S_mo_462528

theorem OMA.solution : type_of% @OMA.S_mo_462528.main := by
  exact OMA.S_mo_462528.full
