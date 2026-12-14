import OMAStatements.S_mo_284374
import Mathlib
open OMA.S_mo_284374 Set
noncomputable section
abbrev c (i : Fin 4) := EuclideanSpace.proj (𝕜 := ℝ) i
def u (x : E) := x 0 * x 1
lemma du (x : E) : fderiv ℝ u x = x 0 • c 1 + x 1 • c 0 := ((c 0).hasFDerivAt.mul (c 1).hasFDerivAt).fderiv
lemma ddir (i : Fin 4) (x : E) : fderiv ℝ u x (EuclideanSpace.single i 1) = x 0 * (if 1 = i then 1 else 0) + x 1 * (if 0 = i then 1 else 0) := by simp [du, eq_comm]
lemma lap_zero (x : E) : lap u x = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  simp_rw [ddir]
  fin_cases i <;> norm_num
  · change (fderiv ℝ (c 1) x) _ = 0
    rw [ContinuousLinearMap.fderiv]
    simp [c]
  · change (fderiv ℝ (c 0) x) _ = 0
    rw [ContinuousLinearMap.fderiv]
    simp [c]
lemma sphere_v : (!₂[(3/5:ℝ),4/5,0,0] : E) ∈ Metric.sphere 0 1 := by
  rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_four]
  change Real.sqrt (‖(3/5:ℝ)‖^2 + ‖(4/5:ℝ)‖^2 + ‖(0:ℝ)‖^2 + ‖(0:ℝ)‖^2) = 1
  norm_num
lemma sphere_g (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    (!₂[0,0,t,Real.sqrt (1-t^2)] : E) ∈ Metric.sphere 0 1 := by
  have hh : 0 ≤ 1-t^2 := by nlinarith [mul_pos ht (sub_pos.mpr ht1)]
  rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_four]
  change Real.sqrt (‖(0:ℝ)‖^2 + ‖(0:ℝ)‖^2 + ‖t‖^2 + ‖Real.sqrt (1-t^2)‖^2) = 1
  simp [Real.norm_eq_abs, sq_abs, Real.sq_sqrt hh]
lemma grad_g (t : ℝ) : fderiv ℝ u !₂[0,0,t,Real.sqrt (1-t^2)] = 0 := by
  rw [du]
  simp [PiLp.toLp_apply]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_284374.main) := by
  intro h
  have hc := h u ((c 0).contDiff.mul (c 1).contDiff) (fun x _ => lap_zero x)
    ⟨!₂[(3/5:ℝ),4/5,0,0], sphere_v, EuclideanSpace.single 0 1, by simp, by norm_num [u]⟩
  have hs : (Ioo 0 1) ⊆ (fun x => x 2) '' {x ∈ Metric.sphere 0 1 | fderiv ℝ u x = 0} := by
    intro t ht
    exact ⟨!₂[0,0,t,Real.sqrt (1-t^2)], ⟨sphere_g t ht.1 ht.2, grad_g t⟩, rfl⟩
  have hcnt : (Ioo (0:ℝ) 1).Countable := hc.image (fun x => x 2) |>.mono hs
  have hz := Cardinal.Real.Ioo_countable_iff.mp hcnt
  linarith

