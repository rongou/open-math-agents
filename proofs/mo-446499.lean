import OMAStatements.S_mo_446499
import Mathlib
open OMA.S_mo_446499 Matrix
private def d : M := !![Complex.I,0,0;0,-Complex.I,0;0,0,1]
private def p : M := !![0,1,0;0,0,1;1,0,0]
private lemma dm : d ∈ S := by
  constructor
  · apply mem_unitaryGroup_iff.mpr
    ext i j; fin_cases i <;> fin_cases j <;> simp [d, Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply]
  · change det d = 1
    simp [d, det_fin_three]
private lemma pm : p ∈ S := by
  constructor
  · apply mem_unitaryGroup_iff.mpr
    ext i j; fin_cases i <;> fin_cases j <;> simp [p, Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply]
  · change det p = 1
    simp [p, det_fin_three]
private lemma fixes {G : Type*} [Group G] (f : MulAut G)
    (h : ∀ g x, f (g*x*g⁻¹) = g*f x*g⁻¹) (a t : G) : f (a*t*a⁻¹*t⁻¹) = a*t*a⁻¹*t⁻¹ := by
  have eqc (g x : G) : f g*x*(f g)⁻¹ = g*x*g⁻¹ := by
    obtain ⟨y,rfl⟩ := f.surjective x
    simpa using h g y
  rw [map_mul, h, map_inv]
  calc
    a * f t * a⁻¹ * (f t)⁻¹ = a * (f t * a⁻¹ * (f t)⁻¹) := by group
    _ = _ := by rw [eqc]; group
set_option maxRecDepth 8000 in
theorem OMA.solution : type_of% @OMA.S_mo_446499.main := by
  rintro ⟨f,b,hf,he⟩
  let a : S := ⟨d,dm⟩
  let t : S := ⟨p,pm⟩
  have h := hf (a*t*a⁻¹*t⁻¹)
  rw [fixes f he] at h
  have ht := congrArg trace h
  rw [trace_mul_cycle] at ht
  simp only [Units.inv_mul, one_mul] at ht
  change (d*p*star d*star p).trace = (cb (d*p*star d*star p)).trace at ht
  simp only [trace_fin_three,cb,Matrix.map_apply,Matrix.mul_apply,Fin.sum_univ_three,Matrix.star_apply] at ht
  simp [d,p] at ht
  have hh := congrArg Complex.im ht
  norm_num at hh
