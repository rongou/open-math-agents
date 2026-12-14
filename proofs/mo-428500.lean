import OMAStatements.S_mo_428500

open OMA.S_mo_428500 Filter Topology

namespace QuantumProof
variable {n : ℕ} {q : ℂ}

/-- Cycling two matrix factors also preserves every shifted determinant. -/
private theorem cycle_det (a d : Mat n) (t c : ℂ) :
    (c • 1 + t • (d*a)).det = (c • 1 + t • (a*d)).det := by
  have eq := congrArg (Polynomial.eval c) (Matrix.charpoly_mul_comm ((-t) • d) a)
  simpa [Matrix.eval_charpoly,Algebra.algebraMap_eq_smul_one,Matrix.smul_mul, Matrix.mul_smul,
    sub_eq_add_neg,Matrix.smul_one_eq_diagonal] using eq

private theorem unit_a (x : Rep q n) (hq : ‖q‖ < 1) : IsUnit x.a := by
  let f (t : ℂ) := (1 - t • (x.b*x.c)).det
  have shift (t : ℂ) : f t = f (t*(q^2)) := by
    have h := cycle_det x.a x.d t (1-t)
    rw [x.da,x.ad] at h
    simpa only [smul_sub, smul_smul, sub_smul, one_smul,
      sub_add_sub_cancel] using h
  have iter (k : ℕ) : f ((q^2)^k) = f 1 := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← shift,ih]
  have norm : ‖q^2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q, mul_pos (sub_pos.mpr hq) (by positivity : 0 < 1+‖q‖)]
  have cf : Continuous f := by unfold f; fun_prop
  have limit := cf.continuousAt.tendsto.comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one norm)
  have const : Tendsto (fun k : ℕ => f ((q^2)^k)) atTop (𝓝 (f 1)) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => f 1) atTop _).congr (fun k => (iter k).symm)
  have eq : f 1 = f 0 := tendsto_nhds_unique const limit
  have det : x.d.det * x.a.det = 1 := by
    rw [← Matrix.det_mul,x.da]; simpa [f] using eq
  exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.mpr (by intro hz; simp [hz] at det))

private theorem inverse_relation (a : (Mat n)ˣ) (b : Mat n)
    (ab : (a : Mat n)*b=q • (b*(a : Mat n))) :
    b*(↑a⁻¹ : Mat n)=q • ((↑a⁻¹ : Mat n)*b) := by
  have h := congrArg (fun z : Mat n => (↑a⁻¹ : Mat n)*z*(↑a⁻¹ : Mat n)) ab
  simpa [← mul_assoc, Matrix.mul_smul, Matrix.smul_mul, mul_assoc] using h

private noncomputable def fromData (x : Data q n) : Rep q n := by
  let t : Mat n := 1-x.b*x.c
  let ai : Mat n := ↑x.a⁻¹
  have tia : t*ai*(x.a : Mat n)=t := by simp [ai,mul_assoc]
  have move (z : Mat n) (comm : z*t=t*z) (az : (x.a : Mat n)*z=q • (z*(x.a : Mat n))) :
      z*(t*ai)=q • ((t*ai)*z) := by
    rw [← mul_assoc,comm,mul_assoc,inverse_relation x.a z az,Matrix.mul_smul,mul_assoc]
  have bt : x.b*t=t*x.b := by
    simp only [t,mul_sub,sub_mul,mul_one,one_mul,mul_assoc]; rw [← x.bc]
  have ct : x.c*t=t*x.c := by
    simp only [t,mul_sub,sub_mul,mul_one,one_mul,← mul_assoc]; rw [← x.bc]
  have acyc : (x.a : Mat n)*(x.b*x.c) = q^2 • (x.b*x.c*(x.a : Mat n)) := by
    rw [← mul_assoc,x.ab,Matrix.smul_mul,mul_assoc,x.ac,Matrix.mul_smul,smul_smul,pow_two,mul_assoc]
  refine ⟨(x.a : Mat n),t*ai,x.b,x.c,x.bc,x.ab,x.ac,move _ bt x.ab,move _ ct x.ac,tia,?_⟩
  rw [← mul_assoc]
  simp [t,mul_sub,sub_mul,acyc,mul_assoc,ai]

private noncomputable def encode (hq : ‖q‖ < 1) (x : Rep q n) : Data q n :=
  ⟨(unit_a x hq).unit,x.b,x.c,x.bc,by simpa using x.ab,by simpa using x.ac⟩

private theorem same_rep (x y : Rep q n) (ha : x.a=y.a) (hd : x.d=y.d)
    (hb : x.b=y.b) (hc : x.c=y.c) : x=y := by
  cases x; cases y; congr

private theorem same_data (x y : Data q n) (ha : x.a=y.a)
    (hb : x.b=y.b) (hc : x.c=y.c) : x=y := by
  cases x; cases y; congr

private theorem intertwine {x y : Rep q n} (hq : ‖q‖ < 1) (s : Mat n)
    (ha : s*x.a=y.a*s) (hb : s*x.b=y.b*s) (hc : s*x.c=y.c*s) :
    s*x.d=y.d*s := by
  apply (unit_a x hq).mul_left_inj.mp
  calc s*x.d*x.a = s*(1-x.b*x.c) := by rw [mul_assoc,x.da]
       _ = (1-y.b*y.c)*s := by
          rw [mul_sub,sub_mul,mul_one,one_mul,← mul_assoc,hb,mul_assoc,hc,mul_assoc]
       _ = y.d*s*x.a := by rw [← y.da,mul_assoc,← ha,mul_assoc]

private noncomputable def classification (hq : ‖q‖ < 1) : Rep q n ≃ Data q n where
  toFun := encode hq
  invFun := fromData
  left_inv x := by
    let z := fromData (encode hq x)
    have ha : z.a=x.a := (unit_a x hq).unit_spec
    apply same_rep z x ha _ rfl rfl
    apply (unit_a x hq).mul_left_inj.mp
    rw [← ha,z.da,ha,x.da]
    rfl
  right_inv x := by
    apply same_data (encode hq (fromData x)) x _ rfl rfl
    apply Units.ext
    exact (unit_a (fromData x) hq).unit_spec

end QuantumProof

open QuantumProof in
theorem OMA.solution : type_of% @OMA.S_mo_428500.main := by
  intro r _ hr n
  let q : ℂ := r
  have hq : ‖q‖ < 1 := by simpa [q,Real.norm_eq_abs] using hr
  let e := classification (n := n) hq
  have fields (x : Rep q n) : ((e x).a : Mat n) = x.a ∧ (e x).b=x.b ∧ (e x).c=x.c :=
    ⟨(unit_a x hq).unit_spec,rfl,rfl⟩
  refine ⟨e,fields,?_⟩
  intro x y
  rw [(fields x).1,(fields y).1,(fields x).2.1,(fields y).2.1,(fields x).2.2,(fields y).2.2]
  constructor
  · rintro ⟨s,ha,_,hb,hc⟩; exact ⟨s,ha,hb,hc⟩
  · rintro ⟨s,ha,hb,hc⟩; exact ⟨s,ha,intertwine (x := x) (y := y) hq (s : Mat n) ha hb hc,hb,hc⟩
