import OMAStatements.S_mo_138016

namespace OMA.P_mo_138016
open OMA.S_mo_138016 Set Filter Topology Polynomial
open scoped ContDiff
private abbrev q0 := Space 3
private noncomputable def q1 (x : q0) := (1-x 0^2-x 1^2-x 2^2)/2
private def q2 (i : Fin 3) : q0 := Pi.single i 1
private def q3 (x : q0) : q0 := ![-x 1,x 0,0]
private def q4 (m : ℕ) (v : q0 → q0) (c : ℝ) : Term 3 1 := ⟨m,0,v,fun _ => c⟩
private def q5 := q4 0 (fun _ => 0) 1
private def q6 (i : Fin 3) := q4 2 (fun _ => q2 i) (-1)
private def q7 (_ : Fin 1) : Row 3 1 := [q5,q6 0,q6 1,q6 2]
private def q8 (_ : Fin 1) : Row 3 1 := [q5,q4 1 q3 1]

private lemma q9 : ContDiff ℝ ∞ q1 := by unfold q1; fun_prop

private lemma q10 : IsCompact {x : q0 | 0 ≤ q1 x} := by
  refine (isCompact_Icc (a := (-1 : q0)) (b := 1)).of_isClosed_subset
    (isClosed_le continuous_const q9.continuous) ?_
  intro x hx
  change 0 ≤ (1-x 0^2-x 1^2-x 2^2)/2 at hx
  have h0 := sq_nonneg (x 0)
  have h1 := sq_nonneg (x 1)
  have h2 := sq_nonneg (x 2)
  have b (i : Fin 3) : x i ^ 2 ≤ 1 := by
    fin_cases i <;> first | change x 0^2 ≤ 1 | change x 1^2 ≤ 1 | change x 2^2 ≤ 1
    all_goals linarith
  exact ⟨fun i => (abs_le.mp ((sq_le_one_iff_abs_le_one _).mp (b i))).1,
    fun i => (abs_le.mp ((sq_le_one_iff_abs_le_one _).mp (b i))).2⟩

private lemma q11 {x : q0} (hx : q1 x = 0) : inward q1 x (-x) := by
  constructor
  · intro e
    have : x = 0 := neg_eq_zero.mp e
    subst x
    norm_num [q1] at hx
  · intro v
    have hc (i : Fin 3) : HasDerivAt (fun t : ℝ => x i + t * v i) (v i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x i)
    have H := (((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hc 0).pow 2)).sub
      ((hc 1).pow 2)).sub ((hc 2).pow 2)).div_const 2).deriv
    convert H using 1 <;> simp [q1,pairing,Fin.sum_univ_three] <;> ring

private lemma q12 : ContDiff ℝ ∞ q3 := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [q3] <;> fun_prop

private lemma q13 (i : Fin 1) : regularRow (q7 i) 2 := by
  intro t ht
  simp [q7] at ht
  rcases ht with rfl | rfl | rfl | rfl <;>
    exact ⟨by decide,contDiff_const,contDiff_const⟩

private lemma q14 (i : Fin 1) : regularRow (q8 i) 1 := by
  intro t ht
  simp [q8] at ht
  rcases ht with rfl | rfl
  · exact ⟨by decide,contDiff_const,contDiff_const⟩
  · exact ⟨by decide,q12,contDiff_const⟩

private lemma q15 (v : q0) (i : Fin 3) : pairing v (q2 i) = v i := by
  simp [pairing,q2,Pi.single_apply]

private lemma q16 (x : q0) (ξ : q0) (hn : ξ ≠ 0) (c : Fin 1 → ℂ)
    (h : ∀ i, symbol (q7 i) 2 x ξ c = 0) : c = 0 := by
  have hs : 0 < ξ 0^2+ξ 1^2+ξ 2^2 := by
    by_contra! he
    apply hn
    funext i
    apply sq_eq_zero_iff.mp
    fin_cases i <;> first | change ξ 0^2 = 0 | change ξ 1^2 = 0 | change ξ 2^2 = 0
    all_goals linarith [sq_nonneg (ξ 0),sq_nonneg (ξ 1),sq_nonneg (ξ 2)]
  have hz : ((ξ 0 : ℂ)^2+(ξ 1 : ℂ)^2+(ξ 2 : ℂ)^2)*c 0 = 0 := by
    have H := h 0
    simp [symbol,q7,q6,q4,q5,q15] at H
    linear_combination -H
  have hne : (ξ 0 : ℂ)^2+(ξ 1 : ℂ)^2+(ξ 2 : ℂ)^2 ≠ 0 := by exact_mod_cast hs.ne'
  have hc := (mul_eq_zero.mp hz).resolve_left hne
  funext i
  fin_cases i
  exact hc

private lemma q17 : badBoundary q1 q7 2 q8 (fun _ => 1) := by
  let x : q0 := ![1,0,0]
  let ξ : q0 := ![0,0,1]
  have hx : q1 x = 0 := by norm_num [q1,x,Matrix.cons_val_two]
  refine ⟨x,-x,ξ,hx,q11 hx,?_,?_,1,fun _ => -1,fun _ _ => 1,
    Function.injective_of_subsingleton _,fun _ => by norm_num,⟨0,0,one_ne_zero⟩,?_,?_⟩
  · intro e
    have := congrFun e 2
    norm_num [ξ,Matrix.cons_val_two] at this
  · norm_num [pairing,Fin.sum_univ_three,x,ξ,Matrix.cons_val_two]
  · intro j i
    have hh : (C Complex.I : ℂ[X]) * C Complex.I = -1 := by
      rw [← C_mul,Complex.I_mul_I]
      simp
    norm_num [normalRow,q7,q5,q6,q4,q15,x,ξ,Function.iterate_succ_apply',
      Complex.I_mul_I,Complex.I_sq,Matrix.cons_val_two,hh]
  · intro i
    norm_num [normalRow,q8,q5,q4,q3,pairing,Fin.sum_univ_three,x,ξ,Matrix.cons_val_two]

private lemma q18 {f : ℝ → ℝ} (hm : IsLocalMax f 0) (hc : ContinuousAt f 0) :
    iteratedDeriv 2 f 0 ≤ 0 := by
  rw [show 2 = 1 + 1 by decide,iteratedDeriv_succ,iteratedDeriv_one]
  by_contra! hp
  have hmin := isLocalMin_of_deriv_deriv_pos hp hm.deriv_eq_zero hc
  have e : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [hm,hmin] with y hy hz using le_antisymm hy hz
  have hh := e.deriv.deriv_eq
  simp at hh
  linarith

private noncomputable def q19 (x : q0) (t : ℝ) : q0 :=
  ![Real.cos t * x 0 - Real.sin t * x 1,Real.sin t * x 0 + Real.cos t * x 1,x 2]

private lemma q20 (x : q0) : q19 x 0 = x := by
  funext i
  fin_cases i <;> simp [q19]

private lemma q21 (x : q0) (t : ℝ) : q1 (q19 x t) = q1 x := by
  simp only [q1,q19,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  change (1 - _^2 - _^2 - (x 2)^2)/2 = _
  linear_combination -(x 0^2+x 1^2)/2 * (Real.sin_sq_add_cos_sq t)

private lemma q22 (x : q0) : HasDerivAt (q19 x) (q3 x) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [q19,q3,Pi.sub_def,Pi.add_def] using
      (((Real.hasDerivAt_cos 0).mul_const (x 0)).sub ((Real.hasDerivAt_sin 0).mul_const (x 1)))
  · simpa [q19,q3,Pi.sub_def,Pi.add_def] using
      (((Real.hasDerivAt_sin 0).mul_const (x 0)).add ((Real.hasDerivAt_cos 0).mul_const (x 1)))
  · exact hasDerivAt_const _ _

private lemma q23 (x v : q0) : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x

private lemma q24 (u : Fin 1 → q0 → ℝ) (hs : solves q1 q7 q8 u) :
    ∀ z, 0 ≤ q1 z → u 0 z ≤ 0 := by
  intro z hz
  obtain ⟨x,hx,hm⟩ := q10.exists_isMaxOn ⟨z,hz⟩ (hs.1 0).continuous.continuousOn
  apply (isMaxOn_iff.mp hm z hz).trans
  change 0 ≤ q1 x at hx
  rcases lt_or_eq_of_le hx with hi | hb
  · have H := hs.2.1 x hi 0
    have negSecond (i : Fin 3) : iteratedDeriv 2 (fun t : ℝ => u 0 (x+t • q2 i)) 0 ≤ 0 := by
      apply q18
      · have he : IsLocalMax (u 0) x := hm.isLocalMax
          (Filter.mem_of_superset ((isOpen_lt continuous_const q9.continuous).mem_nhds hi)
            (fun y (hy : 0 < q1 y) => show 0 ≤ q1 y from hy.le))
        have he' : IsLocalMax (u 0) (x + (0 : ℝ) • q2 i) := by simpa using he
        exact he'.comp_continuous (g := fun t : ℝ => x+t • q2 i) (q23 x (q2 i)).continuousAt
      · exact (hs.1 0).continuous.continuousAt.comp (q23 x (q2 i)).continuousAt
    simp [rowValue,q7,q6,q4,q5] at H
    linarith [negSecond 0,negSecond 1,negSecond 2]
  · have H := hs.2.2 x hb.symm 0
    have hmax : IsLocalMax (fun t => u 0 (q19 x t)) 0 := by
      apply Filter.Eventually.of_forall
      intro t
      change u 0 (q19 x t) ≤ u 0 (q19 x 0)
      rw [q20]
      exact isMaxOn_iff.mp hm _ (by change 0 ≤ q1 (q19 x t); rwa [q21])
    have hf := ((hs.1 0).differentiable (by simp)).differentiableAt (x := x) |>.hasFDerivAt
    have hf1 : HasFDerivAt (u 0) (fderiv ℝ (u 0) x) (q19 x 0) := by rwa [q20]
    have hf2 : HasFDerivAt (u 0) (fderiv ℝ (u 0) x) (x + (0 : ℝ) • q3 x) := by simpa using hf
    have ed : deriv (fun t : ℝ => u 0 (x+t • q3 x)) 0 = 0 :=
      (hf2.comp_hasDerivAt 0 (q23 x _)).deriv.trans
        ((hf1.comp_hasDerivAt 0 (q22 x)).deriv.symm.trans hmax.deriv_eq_zero)
    simpa [rowValue,q8,q5,q4,iteratedDeriv_one,ed] using H.le

private lemma q25 {u : Fin 1 → q0 → ℝ} (hu : solves q1 q7 q8 u) :
    solves q1 q7 q8 (fun i x => -u i x) := by
  refine ⟨fun i => (hu.1 i).neg,fun x hx i => ?_,fun x hx i => ?_⟩
  · have H := hu.2.1 x hx i
    simp [rowValue,q7,q5,q6,q4,iteratedDeriv_fun_neg] at H ⊢
    linarith
  · have H := hu.2.2 x hx i
    simp [rowValue,q8,q5,q4,iteratedDeriv_fun_neg] at H ⊢
    linarith

end OMA.P_mo_138016

open OMA.P_mo_138016 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_138016.main) := by
  intro h
  obtain ⟨u,hs,hl⟩ := h 3 1 1 2 q1 q7 q8 (fun _ => 1) (by decide) (by decide)
    (by decide) (by decide) q9 q10 ⟨0,by norm_num [q1]⟩
    (fun x hx => ⟨-x,q11 hx⟩) q13 q14 (fun x _ => q16 x) q17 1
  apply hl.ne_zero (0 : Fin 1)
  funext x i
  fin_cases i
  exact le_antisymm (q24 _ (hs 0) x x.property)
    (by have hn := q24 _ (q25 (hs 0)) x x.property; exact neg_nonpos.mp hn)
