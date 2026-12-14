import OMAStatements.S_mo_440177
import Mathlib
open OMA.S_mo_440177
private noncomputable def T (u : ℝ) : V := ![-Real.sin u, Real.cos u,0,0]
private noncomputable def Z (v : ℝ) : V := ![0,0,-Real.sin v, Real.cos v]
private noncomputable def J (i : Fin 3) (q : P) : V := (![U (q 1) + W (q 2), q 0 • T (q 1), q 0 • Z (q 2)] : Fin 3 → V) i
private noncomputable def H (i j : Fin 3) (q : P) : V := (!![0,T (q 1),Z (q 2); T (q 1),(-q 0) • U (q 1),0; Z (q 2),0,(-q 0) • W (q 2)] : Matrix (Fin 3) (Fin 3) V) i j
set_option maxHeartbeats 4000000 in
private lemma jets : D X = J ∧ (∀ i, D (J i) = H i) := by
  constructor
  · funext i q k
    fin_cases i <;> fin_cases k <;> simp [D,X,U,W,T,Z,J,Function.update,deriv_const_mul,deriv_mul_const]
  · intro i; funext j q k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [D,J,H,U,W,T,Z,Function.update,deriv_const_mul,deriv_mul_const]
private lemma metric (q : P) (i : Fin 3) : g q i = (![2,q 0^2,q 0^2] : Fin 3 → ℝ) i := by
  fin_cases i <;> simp [g,jets.1,J,dot,U,W,T,Z,Fin.sum_univ_four] <;> nlinarith [Real.sin_sq_add_cos_sq (q 1),Real.sin_sq_add_cos_sq (q 2), congrArg (fun x : ℝ => q 0^2*x) (Real.sin_sq_add_cos_sq (q 1)), congrArg (fun x : ℝ => q 0^2*x) (Real.sin_sq_add_cos_sq (q 2))]
private lemma coeff (q : P) (i j : Fin 3) : b q i j = (!![0,0,0;0,-q 0 / Real.sqrt 2,0;0,0,q 0 / Real.sqrt 2] : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  fin_cases i <;> fin_cases j <;> simp [b,jets.1,jets.2,H,N,U,W,T,Z,dot,Fin.sum_univ_four] <;> field_simp <;> nlinarith [congrArg (fun x : ℝ => q 0*x) (Real.sin_sq_add_cos_sq (q 1)),congrArg (fun x : ℝ => q 0*x) (Real.sin_sq_add_cos_sq (q 2))]
private lemma dens (q : P) (hr : 0 < q 0) : A2 q * vol q = Real.sqrt 2 ∧ B2 q * area q = 2 := by
  have ar : area q = q 0^2 := by simp [area,metric,Real.sqrt_mul_self (sq_nonneg (q 0))]
  constructor
  · simp [A2,vol,ar,metric,coeff,Fin.sum_univ_three]; field_simp <;> ring_nf <;> simp [Real.sq_sqrt]
  · simp [B2,ar,metric,jets.1,jets.2,H,U,W,dot,Fin.sum_univ_four,Fin.sum_univ_two]
    field_simp
    have hu := congrArg (fun x : ℝ => q 0*x) (Real.sin_sq_add_cos_sq (q 1))
    have hv := congrArg (fun x : ℝ => q 0*x) (Real.sin_sq_add_cos_sq (q 2))
    ring_nf at hu hv ⊢
    nlinarith [congrArg (fun x : ℝ => x^2) (Real.sin_sq_add_cos_sq (q 1)), congrArg (fun x : ℝ => x^2) (Real.sin_sq_add_cos_sq (q 2))]
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_440177.main := by
  constructor
  · intro q hr
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i; fin_cases i <;> simp [metric] <;> positivity
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [jets.1,J,U,W,T,Z,dot,Fin.sum_univ_four] <;> ring
    · simp [N,U,W,dot,Fin.sum_univ_four]; field_simp <;> nlinarith [Real.sin_sq_add_cos_sq (q 1),Real.sin_sq_add_cos_sq (q 2),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    · intro i; fin_cases i <;> simp [N,jets.1,J,U,W,T,Z,dot,Fin.sum_univ_four] <;> field_simp <;> nlinarith [Real.sin_sq_add_cos_sq (q 1),Real.sin_sq_add_cos_sq (q 2)]
    · simp [Fin.sum_univ_three,coeff,metric]; ring
  · rintro ⟨C,h⟩
    have ti (r : ℝ) (hr : 0 < r) (f : P → ℝ) (k : ℝ) (hf : ∀ q, 0 < q 0 → f q = k) : torusIntegral f r = (2*Real.pi)^2*k := by
      unfold OMA.S_mo_440177.torusIntegral
      have hh (u v : ℝ) : f ![r,u,v] = k := hf _ hr
      simp_rw [hh]; simp [intervalIntegral.integral_const]; ring
    have F (r : ℝ) (hr : 0 < r) : face r = (2*Real.pi)^2*2 := ti r hr _ _ (fun q hq => (dens q hq).2)
    let p := (2*Real.pi)^2
    have ha (a : ℝ) (ha : 0 < a) : bulk a = a*(p*Real.sqrt 2) := by
      unfold bulk
      calc
        _ = ∫ _r in a..2*a, p*Real.sqrt 2 := by
          apply intervalIntegral.integral_congr
          intro r hr
          rw [Set.uIcc_of_le (by linarith : a ≤ 2*a)] at hr
          exact ti r (lt_of_lt_of_le ha hr.1) _ _ (fun q hq => (dens q hq).1)
        _ = _ := by rw [intervalIntegral.integral_const]; ring
    have hp : 0 < p := by dsimp [p]; positivity
    let a := (|C|+4*p+1)/(p*Real.sqrt 2)
    have pos : 0 < a := by dsimp [a]; positivity
    have hh := h a pos
    rw [ha a pos,F a pos,F _ (by positivity)] at hh
    change a*(p*Real.sqrt 2) ≤ C+p*2+p*2 at hh
    dsimp [a] at hh
    rw [div_mul_cancel₀ _ (by positivity)] at hh
    linarith [le_abs_self C]
