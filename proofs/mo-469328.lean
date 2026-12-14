import OMAStatements.S_mo_469328

/-! # A connection whose alternating part is invisible to its geodesics

For Γ(x,y) = det(x,y) e₁ all geodesics are affine lines. Negation preserves
their exponential map, but sends Γ(e₁,e₂) to −e₁ and Γ(−e₁,−e₂) to e₁.
-/

open OMA.S_mo_469328

namespace ExponentialCounterexample

private noncomputable def coeff : E →ₗ[ℝ] E →ₗ[ℝ] E :=
  let f := LinearMap.fst ℝ ℝ ℝ
  let g := LinearMap.snd ℝ ℝ ℝ
  f.smulRight (g.smulRight (1,0)) - g.smulRight (f.smulRight (1,0))

private theorem coeff_apply (x y : E) : coeff x y = (x.1*y.2 - x.2*y.1) • ((1,0) : E) := by
  simp [coeff, sub_smul]

private theorem diag (v : E) : coeff v v = 0 := by simp [coeff_apply, mul_comm]

private def line (p v : E) (t : ℝ) := p + t • v

private theorem lineDeriv (p v : E) (t : ℝ) : HasDerivAt (line p v) v t := by
  change HasDerivAt (fun t : ℝ => p + t • v) v t
  simpa only [id, one_smul] using (((hasDerivAt_id t).smul_const v).const_add p)

private theorem constant {f : ℝ → E} (h : ∀ t, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun u => (h u).differentiableAt) (fun u => (h u).deriv) t 0

private theorem initialData (p v : E) (c : ℝ → E) :
    Geodesic coeff c ∧ c 0 = p ∧ deriv c 0 = v ↔ c = line p v := by
  constructor
  · rintro ⟨hc,hp,hv⟩
    have velocity (t : ℝ) : deriv c t = v := by
      rw [← hv]
      exact constant (fun u => by simpa [diag] using (hc u).2) t
    have diff (t : ℝ) : HasDerivAt (c - line p v) 0 t := by
      simpa only [velocity t, sub_self] using ((hc t).1.hasDerivAt.sub (lineDeriv p v t))
    funext t
    exact sub_eq_zero.mp (by simpa [Pi.sub_apply, line, hp] using constant diff t)
  · rintro rfl
    have dv : deriv (line p v) = fun _ => v := funext fun t => (lineDeriv p v t).deriv
    refine ⟨fun t => ⟨(lineDeriv p v t).differentiableAt, ?_⟩, by simp [line], by simp [dv]⟩
    simpa only [dv, diag, neg_zero] using (hasDerivAt_const t v)

end ExponentialCounterexample

open ExponentialCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_469328.main) := by
  intro h
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.neg ℝ
  have hcov := h coeff A (· + ·) (fun p v => by simp [initialData])
    (fun p v c hc hp hv => by rw [(initialData p v c).mp ⟨hc, hp, hv⟩]; simp [line])
    A.map_add (fun _ => ((1,0) : E)) (fun _ => ((0,1) : E)) contDiff_const contDiff_const 0
  have push_const (w : E) : Push A (fun _ => w) = fun _ => A w := rfl
  rw [push_const, push_const] at hcov
  have hfirst := congrArg Prod.fst hcov
  norm_num [A, Cov, coeff_apply, Prod.smul_fst] at hfirst
