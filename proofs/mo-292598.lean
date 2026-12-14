import OMAStatements.S_mo_292598

open Real
namespace OMA.S_mo_292598

private noncomputable def mode (n : ℕ) (t : ℝ) : ℂ :=
  let q := (n:ℝ) * (π / 2)
  (((cos (t+q) + 3*(3:ℝ)^n*cos (3*t+q))/4 : ℝ) : ℂ) +
    (((3:ℝ)^n*sin (3*t+q) : ℝ) : ℂ)*Complex.I

private theorem modeD (n : ℕ) (t : ℝ) : HasDerivAt (mode n) (mode (n+1) t) t := by
  let q := (n:ℝ) * (π / 2)
  have h₁ := (hasDerivAt_id t).add_const q
  have h₃ := ((hasDerivAt_id t).const_mul (3:ℝ)).add_const q
  have h := ((h₁.cos.add (h₃.cos.const_mul (3*(3:ℝ)^n))).div_const 4).ofReal_comp.add
    ((h₃.sin.const_mul ((3:ℝ)^n)).ofReal_comp.mul_const Complex.I)
  change HasDerivAt (mode n) _ t at h
  convert h using 1 <;> try rfl
  simp only [mode, Nat.cast_add, Nat.cast_one, pow_succ, id_eq, q]
  rw [show t + (↑n + 1) * (π / 2) = (t + ↑n * (π / 2)) + π/2 by ring,
      show 3*t + (↑n + 1) * (π / 2) = (3*t + ↑n * (π / 2)) + π/2 by ring]
  simp [Real.cos_add,Real.sin_add]
  ring

private theorem iterMode (n : ℕ) : iteratedDeriv n (mode 0) = mode n := by
  induction n with
  | zero => simp
  | succ n ih =>
    ext1 t
    rw [iteratedDeriv_succ,ih]
    exact (modeD n t).deriv

private theorem prodLower {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : -1 ≤ a*b := by
  have h := mul_le_mul ha hb (abs_nonneg _) (by norm_num)
  rw [← abs_mul, one_mul] at h
  exact (abs_le.mp h).1

private theorem positiveMode (n : ℕ) (t : ℝ) :
    0 < (mode n t).re * (mode (n+1) t).im - (mode n t).im * (mode (n+1) t).re := by
  let q := (n:ℝ) * (π/2)
  let k := (3:ℝ)^n
  have hk : 1 ≤ k := one_le_pow₀ (by norm_num)
  have h₁ := prodLower (abs_cos_le_one (t+q)) (abs_cos_le_one (3*t+q))
  have h₂ := prodLower (abs_sin_le_one (t+q)) (abs_sin_le_one (3*t+q))
  have h₃ := sin_sq_add_cos_sq (3*t+q)
  simp only [mode,Nat.cast_add,Nat.cast_one,pow_succ,Complex.add_re,Complex.add_im,
    Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero,zero_add]
  change 0 < _ 
  rw [show t + (↑n + 1) * (π / 2) = (t + q) + π/2 by dsimp [q]; ring,
      show 3*t + (↑n + 1) * (π / 2) = (3*t + q) + π/2 by dsimp [q]; ring]
  simp only [cos_add_pi_div_two,sin_add_pi_div_two]
  change 0 < (cos (t+q) + 3*k*cos (3*t+q))/4*(k*3*cos (3*t+q)) - k*sin (3*t+q)*((-sin (t+q)+3*(k*3)* -sin (3*t+q))/4)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ k by linarith),
    hk,mul_nonneg (show 0 ≤ k by linarith) (show 0 ≤ cos (t+q)*cos (3*t+q)+1 by linarith),
    mul_nonneg (show 0 ≤ k by linarith) (show 0 ≤ sin (t+q)*sin (3*t+q)+1 by linarith),
    congrArg (fun r : ℝ => k^2*r) h₃]

private theorem modeShift (t : ℝ) : mode 0 (t+π) = -mode 0 t := by
  simp only [mode,Nat.cast_zero,zero_mul,add_zero,pow_zero,mul_one]
  rw [show 3*(t+π) = (3*t+π) + 2*π by ring]
  simp [cos_add_pi,sin_add_pi]
  ring

end OMA.S_mo_292598

open OMA.S_mo_292598 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292598.main) := by
  intro h
  have hper : Function.Periodic (mode 0) (2*π) := by
    intro t
    rw [show t+2*π=t+π+π by ring,modeShift,modeShift,neg_neg]
  have hz : mode 0 0 = 1 := by norm_num [mode]
  have hs (n : ℕ) : ContDiff ℝ n (mode 0) := by
    have hr : ContDiff ℝ n (fun t : ℝ => (cos t + 3*cos (3*t))/4) := by fun_prop
    have hi : ContDiff ℝ n (fun t : ℝ => sin (3*t)) := by fun_prop
    change ContDiff ℝ n (fun t => mode 0 t)
    simpa [mode, Function.comp_def] using
      (Complex.ofRealCLM.contDiff.comp hr).add ((Complex.ofRealCLM.contDiff.comp hi).mul
        (contDiff_const (c := Complex.I)))
  obtain ⟨c,d,A,B,C,hA,_,he⟩ := h (mode 0) hs hper hz modeShift
    (fun n t => by rw [iterMode,iterMode]; exact positiveMode n t)
  have eqn (t : ℝ) : A*((mode 0 t).re-c)^2 + 2*B*((mode 0 t).re-c)*((mode 0 t).im-d)
      + C*((mode 0 t).im-d)^2 = 1 := by
    have hm := Set.mem_range_self (f := mode 0) t
    rw [he] at hm
    exact hm
  have ep := eqn 0
  have em := eqn π
  have et := eqn (π/3)
  rw [hz] at ep
  rw [show mode 0 π = -1 by simpa [hz] using modeShift 0] at em
  simp at ep em
  simp only [mode,Nat.cast_zero,zero_mul,add_zero,pow_zero,mul_one,
    show 3*(π/3) = π by ring,Real.cos_pi_div_three,Real.cos_pi,Real.sin_pi,
    mul_zero,Complex.ofReal_zero,zero_mul,Complex.ofReal_re,Complex.ofReal_im] at et
  nlinarith only [ep,em,et,hA]
