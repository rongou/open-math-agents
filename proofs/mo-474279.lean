import OMAStatements.S_mo_474279

namespace TwoLevel
open OMA.S_mo_474279 Complex Filter Set MeasureTheory
abbrev E := EuclideanSpace ℂ (Fin 2)
abbrev Op := E →L[ℂ] E
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
noncomputable def zmat : Mat := !![1,0;0,-1]
noncomputable def xmat : Mat := !![0,1;1,0]
noncomputable def Z : Op := (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)) zmat
noncomputable def X : Op := (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)) xmat

theorem zself : IsSelfAdjoint Z := by
  change star ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)) zmat) = _
  rw [←map_star]; apply congrArg
  ext i j; fin_cases i <;> fin_cases j <;> simp [zmat]
theorem xself : IsSelfAdjoint X := by
  change star ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)) xmat) = _
  rw [←map_star]; apply congrArg
  ext i j; fin_cases i <;> fin_cases j <;> simp [xmat]
theorem zz : Z*Z = 1 := by
  change (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)) zmat * (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)) zmat = _
  rw [←map_mul, ←map_one (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2))]; apply congrArg
  ext i j; fin_cases i <;> fin_cases j <;> simp [zmat, Matrix.mul_apply,Fin.sum_univ_two]
theorem xx : X*X = 1 := by
  change (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)) xmat * (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)) xmat = _
  rw [←map_mul, ←map_one (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2))]; apply congrArg
  ext i j; fin_cases i <;> fin_cases j <;> simp [xmat, Matrix.mul_apply,Fin.sum_univ_two]
theorem xz : X*Z = -(Z*X) := by
  unfold X Z
  rw [←map_mul, ←map_mul, ←map_neg]; apply congrArg
  ext i j; fin_cases i <;> fin_cases j <;> simp [xmat,zmat, Matrix.mul_apply,Fin.sum_univ_two]

noncomputable def Uform (A : Op) (x : ℝ) : Op :=
  (Real.cos x : ℂ) • (1 : Op) + (-I*(Real.sin x : ℂ)) • A

theorem U_closed (A : Op) (hA : A*A = 1) (w t : ℝ) : U ((w : ℂ) • A) t = Uform A (w*t) := by
  let u : ℂ := ((w*t:ℝ):ℂ)
  have he (n : ℕ) : A^(2*n) = 1 := by rw [pow_mul, sq, hA, one_pow]
  have ho (n : ℕ) : A^(2*n+1) = A := by rw [pow_succ, he, one_mul]
  have hc := (Complex.hasSum_cos u).smul_const (1:Op)
  have hs := ((Complex.hasSum_sin u).mul_left (-I)).smul_const A
  unfold U
  have hE (n : ℕ) : (-((t:ℂ)*I))^(2*n) * (w:ℂ)^(2*n) = (-1:ℂ)^n * u^(2*n) := by
    rw [←mul_pow, show -((t:ℂ)*I)*(w:ℂ) = (-I)*u by dsimp [u]; push_cast; ring,
      mul_pow, pow_mul (-I), neg_sq, I_sq]
  have hO (n : ℕ) : (-((t:ℂ)*I))^(2*n+1) * (w:ℂ)^(2*n+1) = (-I)*((-1:ℂ)^n * u^(2*n+1)) := by
    simp only [pow_succ]
    calc
      _ = ((-((t:ℂ)*I))^(2*n)*(w:ℂ)^(2*n)) * (-((t:ℂ)*I)*(w:ℂ)) := by ring
      _ = _ := by rw [hE]; dsimp [u]; push_cast; ring
  have H := HasSum.even_add_odd (f := fun n : ℕ =>
    ((Nat.factorial n : ℂ)⁻¹ * (-((t : ℂ) * I))^n) • ((w:ℂ) • A)^n)
    (m := Complex.cos u • (1:Op)) (m' := (-I*Complex.sin u) • A)
    (by apply hc.congr_fun; intro n
        rw [smul_pow, he, smul_smul]
        congr 1
        rw [mul_assoc,hE]; ring)
    (by apply hs.congr_fun; intro n
        rw [smul_pow, ho, smul_smul]
        congr 1
        rw [mul_assoc,hO]; ring)
  simpa [Uform,u] using H.tsum_eq

theorem Uform_bound (A : Op) (x : ℝ) : ‖Uform A x‖ ≤ 1+‖A‖ := by
  apply (norm_add_le ..).trans
  simp only [norm_smul, norm_mul, norm_neg, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_one, mul_one]
  exact add_le_add (Real.abs_cos_le_one _) (by simpa using (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one x) (norm_nonneg A)))

theorem Uform_mul (r s : ℝ) : Uform Z r * Uform Z s = Uform Z (r+s) := by
  simp only [Uform, add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, zz,
    Real.cos_add, Real.sin_add, ofReal_add, ofReal_sub, ofReal_mul]
  match_scalars <;> ring_nf <;> simp [I_sq] <;> ring

theorem swap (r : ℝ) : Uform Z r * X = X * Uform Z (-r) := by
  simp only [Uform, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, xz, smul_neg,
    mul_one, one_mul, Real.cos_neg, Real.sin_neg, ofReal_neg, mul_neg, neg_smul, neg_neg]

theorem mix_integrand (a b t s : ℝ) :
    U ((a:ℂ) • Z) (t-s) * ((b:ℂ) • X) * U ((a:ℂ) • Z) s =
    (b:ℂ) • (((Real.cos (a*(2*s-t)) : ℂ) • X) +
       (-I*(Real.sin (a*(2*s-t)):ℂ)) • (X*Z)) := by
  rw [U_closed Z zz, U_closed Z zz, mul_smul_comm, smul_mul_assoc, swap, mul_assoc, Uform_mul]
  rw [show -(a*(t-s))+a*s=a*(2*s-t) by ring]
  simp only [Uform,mul_add,mul_smul_comm,mul_one]

theorem integral_mix {a : ℝ} (ha : 0 < a) (b t : ℝ) :
    (∫ s in 0..t, U ((a:ℂ) • Z) (t-s) * ((b:ℂ) • X) * U ((a:ℂ) • Z) s) =
      ((b*Real.sin (a*t)/a : ℝ):ℂ) • X := by
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ => a*(2*s-t)) (2*a) s := by
    have hd := (((hasDerivAt_id s).const_mul 2).sub_const t).const_mul a
    simpa [mul_comm a, mul_one] using hd
  have hc : (∫ s in 0..t, Real.cos (a*(2*s-t))) = Real.sin (a*t)/a := by
    have hp (s : ℝ) : HasDerivAt (fun s => Real.sin (a*(2*s-t))/(2*a)) (Real.cos (a*(2*s-t))) s := by
      have h := (hd s).sin.div_const (2*a)
      simpa [mul_div_cancel_right₀, ha.ne'] using h
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => hp s)
      (by apply Continuous.intervalIntegrable; fun_prop)
    rw [h, show 2*t-t=t by ring]
    simp [Real.sin_neg]
    <;> ring
  have hs : (∫ s in 0..t, Real.sin (a*(2*s-t))) = 0 := by
    have hp (s : ℝ) : HasDerivAt (fun s => -Real.cos (a*(2*s-t))/(2*a)) (Real.sin (a*(2*s-t))) s := by
      have h := (hd s).cos.neg.div_const (2*a)
      simpa [mul_div_cancel_right₀, ha.ne'] using h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => hp s)
      (by apply Continuous.intervalIntegrable; fun_prop), show 2*t-t=t by ring]
    simp
  simp_rw [mix_integrand]
  rw [intervalIntegral.integral_smul, intervalIntegral.integral_add,
    intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, hc, hs]
  · push_cast; simp [smul_smul, mul_div_assoc]
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop

noncomputable def direction (u v : ℝ) : Op := (u:ℂ) • Z + (v:ℂ) • X

theorem dir_sq {u v : ℝ} (h : u^2+v^2=1) : direction u v * direction u v = 1 := by
  have hc : (u:ℂ)^2+(v:ℂ)^2=1 := by exact_mod_cast h
  simp only [direction, add_mul, mul_add, smul_mul_smul_comm, zz,xx,xz,smul_neg]
  rw [←one_smul ℂ (1:Op)]
  match_scalars <;> first | linear_combination hc | ring

theorem self_real_smul {A : Op} (hA : IsSelfAdjoint A) (u : ℝ) : IsSelfAdjoint ((u:ℂ) • A) := by
  change star ((u:ℂ) • A) = _
  rw [star_smul, hA.star_eq]; simp

theorem contradiction (C : ℝ) (hyp : ∀ H₀ H₁ : Op, IsSelfAdjoint H₀ → IsSelfAdjoint H₁ →
    (⨆ t : Ioo (-1:ℝ) 1, ‖U H₀ t - U H₁ t‖) ≤ C *
      ⨆ t : Ioo (-1:ℝ) 1, ‖∫ s in 0..(t:ℝ), U H₀ ((t:ℝ)-s)*(H₁-H₀)*U H₀ s‖) : False := by
  obtain ⟨m,hm⟩ := exists_nat_gt (|C| *‖X‖+1)
  have hm1 : (1:ℝ) ≤ m := by linarith [mul_nonneg (abs_nonneg C) (norm_nonneg X)]
  let k := m^2
  let a : ℝ := 4*Real.pi*k
  let b : ℝ := 2*Real.pi*Real.sqrt (4*(k:ℝ)+1)
  let w : ℝ := 2*Real.pi*(2*(k:ℝ)+1)
  have hmpos : (0:ℝ) < m := by linarith
  have hk : 0 < (k:ℝ) := by dsimp [k]; push_cast; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hw : 0 < w := by dsimp [w]; positivity
  let A := direction (a/w) (b/w)
  have hA : A*A = 1 := by
    apply dir_sq
    field_simp [hw.ne']
    dsimp [a,b,w]
    ring_nf
    rw [Real.sq_sqrt (by positivity)]
    ring
  let h₀ := (a:ℂ) • Z
  let h₁ := (w:ℂ) • A
  have diff : h₁-h₀ = (b:ℂ) • X := by
    dsimp [h₁,h₀,A,direction]
    push_cast
    rw [smul_add,smul_smul,smul_smul, mul_div_cancel₀ _ (by exact_mod_cast hw.ne' : (w:ℂ) ≠ 0),
      mul_div_cancel₀ _ (by exact_mod_cast hw.ne' : (w:ℂ) ≠ 0)]
    abel
  have hsa : IsSelfAdjoint A := by
    change star ((↑(a/w):ℂ) • Z + (↑(b/w):ℂ) • X) = _
    have hz := (self_real_smul zself (a/w)).star_eq
    have hx := (self_real_smul xself (b/w)).star_eq
    exact (star_add ((↑(a/w):ℂ) • Z : Op) ((↑(b/w):ℂ) • X : Op)).trans (congrArg₂ (·+·) hz hx)
  have H := hyp h₀ h₁ (self_real_smul zself a) (self_real_smul hsa w)
  let time : Ioo (-1:ℝ) 1 := ⟨1/2,by constructor <;> norm_num⟩
  let : Nonempty (Ioo (-1:ℝ) 1) := ⟨time⟩
  have hbdd : BddAbove (range (fun t : Ioo (-1:ℝ) 1 => ‖U h₀ t - U h₁ t‖)) := by
    refine ⟨(1+‖Z‖)+(1+‖A‖), ?_⟩
    rintro _ ⟨t,rfl⟩
    apply (norm_sub_le ..).trans
    rw [show U h₀ t = _ from U_closed Z zz a t, show U h₁ t = _ from U_closed A hA w t]
    exact add_le_add (Uform_bound ..) (Uform_bound ..)
  have hbig := le_ciSup hbdd time
  have hsin : Real.sin (k*(2*Real.pi)) = 0 := by simpa using Real.sin_add_nat_mul_two_pi 0 k
  have hU₀ : U h₀ time = 1 := by
    rw [show U h₀ time = _ from U_closed Z zz a time]
    have he : a*(time:ℝ) = (k:ℝ)*(2*Real.pi) := by dsimp [a,time]; ring
    simp [Uform,he,Real.cos_nat_mul_two_pi,hsin]
  have hU₁ : U h₁ time = -1 := by
    rw [show U h₁ time = _ from U_closed A hA w time]
    have he : w*(time:ℝ) = k*(2*Real.pi)+Real.pi := by dsimp [w,time]; ring
    simp [Uform,he,Real.sin_add,hsin]
    <;> change (-1:ℂ) • (1:Op) + (0:ℂ) • A = -1
    <;> rw [zero_smul ℂ A,add_zero,neg_one_smul ℂ (1:Op)]
  change ‖U h₀ time - U h₁ time‖ ≤ _ at hbig
  rw [hU₀, hU₁,sub_neg_eq_add,←two_smul ℝ (1:Op),norm_smul] at hbig
  norm_num at hbig
  let F (t : Ioo (-1:ℝ) 1) := ‖∫ s in 0..(t:ℝ), U h₀ ((t:ℝ)-s)*(h₁-h₀)*U h₀ s‖
  have hsmall (t : Ioo (-1:ℝ) 1) : F t ≤ (b/a)*‖X‖ := by
    dsimp only [F]
    rw [diff,show (∫ s in 0..(t:ℝ), U h₀ ((t:ℝ)-s)*((b:ℂ) • X)*U h₀ s) = _ from integral_mix ha b t,
      norm_smul, Complex.norm_real,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos ha,abs_of_pos hb]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg X)
    apply div_le_div_of_nonneg_right _ ha.le
    simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (a*t)) hb.le
  have hsup : (⨆ t, F t) ≤ (b/a)*‖X‖ := ciSup_le hsmall
  have hFb : BddAbove (range F) := ⟨_,by rintro _ ⟨t,rfl⟩; exact hsmall t⟩
  have hnn : 0 ≤ ⨆ t, F t := (show 0 ≤ F time from norm_nonneg _).trans (le_ciSup hFb time)
  have hlo : 2 ≤ |C| *((b/a)*‖X‖) :=
    ((hbig.trans H).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hnn)).trans
      (mul_le_mul_of_nonneg_left hsup (abs_nonneg C))
  have hg : Real.sqrt (4*(k:ℝ)+1) ≤ 3*m := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · dsimp [k]; push_cast; nlinarith [sq_nonneg ((m:ℝ)-1)]
  have hratio : b/a = Real.sqrt (4*(k:ℝ)+1)/(2*k) := by
    dsimp [b,a]; field_simp [Real.pi_ne_zero]; ring
  rw [hratio] at hlo
  have prod : 2*(2*(k:ℝ)) ≤ (|C| *‖X‖)*Real.sqrt (4*(k:ℝ)+1) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*(k:ℝ))).mp
    calc
      _ ≤ _ := hlo
      _ = _ := by ring
  have hu := mul_le_mul_of_nonneg_left hg (mul_nonneg (abs_nonneg C) (norm_nonneg X))
  have hv := mul_lt_mul_of_pos_right (show |C| *‖X‖ < m by linarith) (show 0 < (3:ℝ)*m by positivity)
  have strict := prod.trans_lt (hu.trans_lt hv)
  dsimp [k] at strict; push_cast at strict
  nlinarith only [strict,sq_nonneg (m:ℝ)]

end TwoLevel

open TwoLevel in
theorem OMA.solution : type_of% @OMA.S_mo_474279.main := by
  rintro ⟨C,h⟩
  exact contradiction C (h E)
