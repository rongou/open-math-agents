import OMAStatements.S_mo_459156
open OMA.S_mo_459156
noncomputable section
private abbrev X : R := PowerSeries.X
private abbrev f := algebraMap R K
private theorem t2 : (2:K)=0 := by
  let h := (algebraMap R K).comp (PowerSeries.C : ZMod 2 →+* R)
  rw [← map_ofNat h 2, show (2 : ZMod 2) = 0 by decide, map_zero]
private theorem test (A B : M) (ha : A ∈ H 2) (hb : B ∈ H 2) (ta : A.trace = 0) (tb : B.trace = 0) : ∃ z : R, (A*B).trace = f (X^2*z) := by
  obtain ⟨a,b,c,d,rfl,_⟩ := ha
  obtain ⟨e,h,i,j,rfl,_⟩ := hb
  refine ⟨b*i+c*h, ?_⟩
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, map_pow] at *
  linear_combination (f e)*ta + (f d)*tb - (f e * f d)*t2
 theorem OMA.solution : type_of% @OMA.S_mo_459156.main := by
  intro n hn g eq
  let A := (!![(1:R),1;0,1]).map f
  let B := (!![(1:R),0;X^n,1]).map f
  have ha : A ∈ H n := ⟨1,1,0,1,by simp [A],by simp [A, Matrix.det_fin_two]⟩
  have hb : B ∈ H n := ⟨1,0,1,1,by simp [B],by simp [B, Matrix.det_fin_two]⟩
  let C := fun m : M => (g:M)*m*(↑g⁻¹:M)
  have tr (m : M) : (C m).trace = m.trace := by
    rw [Matrix.trace_mul_comm]
    simp
  have h1 : (C A).trace = 0 := by rw [tr]; simpa [A, Matrix.trace, Fin.sum_univ_two, one_add_one_eq_two] using t2
  have h2 : (C B).trace = 0 := by rw [tr]; simpa [B, Matrix.trace, Fin.sum_univ_two, one_add_one_eq_two] using t2
  obtain ⟨z,hz⟩ := test (C A) (C B) (eq ▸ ⟨A,ha,rfl⟩) (eq ▸ ⟨B,hb,rfl⟩) h1 h2
  have hc : C A * C B = C (A*B) := by simp [C,mul_assoc]
  rw [hc, tr] at hz
  have he : X^n = X^2*z := IsFractionRing.injective R K (by
    simp [A,B,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,map_mul,map_pow] at hz ⊢
    linear_combination hz - t2)
  have hh := congrArg (PowerSeries.coeff n) he
  interval_cases n <;> simp [X,PowerSeries.coeff_X_pow_mul'] at hh
