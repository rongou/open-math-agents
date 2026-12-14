import OMAStatements.S_mo_311221
import Mathlib
namespace H311
open OMA.S_mo_311221

noncomputable def ff (x : Fin 2 → ℝ) : ℝ := 3/2 * (x 0 ^ 2 + x 1 ^ 2) + 1/4 * (x 0 ^ 2 + x 1 ^ 2) ^ 2

lemma pf (i : Fin 2) : partialDeriv i ff = fun x => (3 + x 0 ^ 2 + x 1 ^ 2) * x i := by
  funext x
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) x
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x
  have h : HasFDerivAt ff _ x := ((((h0.pow 2).add (h1.pow 2)).const_mul (3/2)).add
    ((((h0.pow 2).add (h1.pow 2)).pow 2).const_mul (1/4)))
  unfold partialDeriv
  rw [show ff = _ from rfl, h.fderiv]
  fin_cases i <;> simp <;> ring

lemma ppf (i j : Fin 2) (x : Fin 2 → ℝ) : partialDeriv i (partialDeriv j ff) x =
    (3 + x 0 ^ 2 + x 1 ^ 2) * (if i = j then 1 else 0) + 2 * x i * x j := by
  rw [pf]
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) x
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x
  have hj := hasFDerivAt_apply (𝕜 := ℝ) j x
  have h : HasFDerivAt (fun x : Fin 2 → ℝ => (3 + x 0 ^ 2 + x 1 ^ 2) * x j) _ x :=
    (((hasFDerivAt_const (3:ℝ) x).add (h0.pow 2)).add (h1.pow 2)).mul hj
  unfold partialDeriv
  rw [h.fderiv]
  fin_cases i <;> fin_cases j <;> simp <;> ring


noncomputable def gg : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 1

noncomputable def Hv (x v : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  (3 + x 0 ^ 2 + x 1 ^ 2) * x i + (3 + x 0 ^ 2 + x 1 ^ 2) * v i + 2 * (x 0 * v 0 + x 1 * v 1) * x i

noncomputable def Hx (x v : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  (3 + x 0 ^ 2 + x 1 ^ 2) * x i + 2 * x i * (x 0 * v 0 + x 1 * v 1) + (3 + x 0 ^ 2 + x 1 ^ 2) * v i
   + x i * (v 0 ^ 2 + v 1 ^ 2) + 2 * (x 0 * v 0 + x 1 * v 1) * v i

lemma pg (i : Fin 2) (a b : Fin 2) : partialDeriv i (fun y => gg y a b) = fun _ => 0 := by
  funext x; simp [partialDeriv, gg]

lemma tH : taylorHam2 gg ff = fun p => ff p.1 + (3 + p.1 0 ^ 2 + p.1 1 ^ 2) * (p.1 0 * p.2 0 + p.1 1 * p.2 1)
    + 1/2 * ((3 + p.1 0 ^ 2 + p.1 1 ^ 2) * (p.2 0 ^ 2 + p.2 1 ^ 2) + 2 * (p.1 0 * p.2 0 + p.1 1 * p.2 1) ^ 2) := by
  funext p
  simp only [taylorHam2, riemHessian, christoffel, pg, ppf, Fin.sum_univ_two]
  simp only [pf]
  simp
  ring

lemma dH (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (dx dv : Fin 2 → ℝ) :
    fderiv ℝ (taylorHam2 gg ff) p (dx, dv) =
      Hx p.1 p.2 0 * dx 0 + Hx p.1 p.2 1 * dx 1 + Hv p.1 p.2 0 * dv 0 + Hv p.1 p.2 1 * dv 1 := by
  rw [tH]
  have a0 : HasFDerivAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => p.1 0) _ p :=
    (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) p.1).comp p hasFDerivAt_fst
  have a1 : HasFDerivAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => p.1 1) _ p :=
    (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) p.1).comp p hasFDerivAt_fst
  have b0 : HasFDerivAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => p.2 0) _ p :=
    (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) p.2).comp p hasFDerivAt_snd
  have b1 : HasFDerivAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => p.2 1) _ p :=
    (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) p.2).comp p hasFDerivAt_snd
  have r := ((hasFDerivAt_const (3:ℝ) p).add (a0.pow 2)).add (a1.pow 2)
  have xv := (a0.mul b0).add (a1.mul b1)
  have vv := (b0.pow 2).add (b1.pow 2)
  have hf := (((a0.pow 2).add (a1.pow 2)).const_mul (3/2)).add ((((a0.pow 2).add (a1.pow 2)).pow 2).const_mul (1/4))
  have h : HasFDerivAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => ff p.1 + (3 + p.1 0 ^ 2 + p.1 1 ^ 2) * (p.1 0 * p.2 0 + p.1 1 * p.2 1)
    + 1/2 * ((3 + p.1 0 ^ 2 + p.1 1 ^ 2) * (p.2 0 ^ 2 + p.2 1 ^ 2) + 2 * (p.1 0 * p.2 0 + p.1 1 * p.2 1) ^ 2)) _ p :=
    (hf.add (r.mul xv)).add (((r.mul vv).add ((xv.pow 2).const_mul 2)).const_mul (1/2))
  rw [h.fderiv]
  simp [Hx, Hv]
  ring

end H311

open OMA.S_mo_311221 H311 in
theorem OMA.solution : type_of% @OMA.S_mo_311221.main := by
  let xf : ℝ → Fin 2 → ℝ := fun t => ![Real.cos (8/3*t), Real.sin (8/3*t)]
  let vf : ℝ → Fin 2 → ℝ := fun t => ![-2/3 * Real.cos (8/3*t) - 2/3 * Real.sin (8/3*t),
    2/3 * Real.cos (8/3*t) - 2/3 * Real.sin (8/3*t)]
  refine ⟨2, Set.univ, gg, ff, xf, vf, fun t i => Hv (xf t) (vf t) i, fun t i => - Hx (xf t) (vf t) i,
    3 * Real.pi / 4, by norm_num, ?_, ?_, by positivity, fun _ => Set.mem_univ _, ?_, ?_, ?_, ?_⟩
  · refine ⟨isOpen_univ, fun i j => contDiffOn_const, fun x _ => ⟨by simp [gg], fun v hv => ?_⟩⟩
    simp only [gg, Matrix.one_apply, Fin.sum_univ_two]
    simp
    by_contra hc
    apply hv
    funext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  · unfold ff; fun_prop
  · intro t i
    have k := Real.cos_sq_add_sin_sq (8/3*t)
    have hc : HasDerivAt (fun s => Real.cos (8/3*s)) (-Real.sin (8/3*t) * (8/3)) t := by
      simpa using ((hasDerivAt_id t).const_mul (8/3:ℝ)).cos
    have hs : HasDerivAt (fun s => Real.sin (8/3*s)) (Real.cos (8/3*t) * (8/3)) t := by
      simpa using ((hasDerivAt_id t).const_mul (8/3:ℝ)).sin
    fin_cases i
    · constructor
      · refine hc.congr_deriv ?_
        simp [Hv, xf, vf]
        linear_combination (2/3 * Real.sin (8/3*t) + Real.cos (8/3*t)) * k
      · refine (((hc.const_mul (-2/3)).sub (hs.const_mul (2/3)))).congr_deriv ?_
        simp [Hx, xf, vf]
        linear_combination (2/9 * Real.sin (8/3*t) + 7/9 * Real.cos (8/3*t)) * k
    · constructor
      · refine hs.congr_deriv ?_
        simp [Hv, xf, vf]
        linear_combination (Real.sin (8/3*t) - 2/3 * Real.cos (8/3*t)) * k
      · refine (((hc.const_mul (2/3)).sub (hs.const_mul (2/3)))).congr_deriv ?_
        simp [Hx, xf, vf]
        linear_combination (7/9 * Real.sin (8/3*t) - 2/9 * Real.cos (8/3*t)) * k
  · intro t δx δv
    rw [dH]
    simp only [omegaG, pg, Fin.sum_univ_two]
    simp [gg, Matrix.one_apply]
    ring
  · intro t
    have e : 8/3 * (t + 3 * Real.pi / 4) = 8/3 * t + 2 * Real.pi := by ring
    simp only [xf, vf, e, Real.cos_add_two_pi, Real.sin_add_two_pi]
    simp
  · refine ⟨0, 3 * Real.pi / 8, fun h => ?_⟩
    have h1 := congrArg (fun p => p.1 0) h
    have e : 8/3 * (3 * Real.pi / 8) = Real.pi := by ring
    simp [xf, e] at h1
    norm_num at h1
