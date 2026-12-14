import OMAStatements.S_mo_162046
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open OMA.S_mo_162046

private lemma ux_eq {x y : ℝ} (hx : 0 < x) :
    ux x y = (4 / 3 : ℝ) * x ^ ((1 : ℝ) / 3) := by
  unfold ux aronsson
  have h : HasDerivAt (fun t : ℝ => t ^ ((4 : ℝ) / 3) - y ^ ((4 : ℝ) / 3))
      ((4 / 3 : ℝ) * x ^ ((4 : ℝ) / 3 - 1)) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).sub_const _
  rw [h.deriv]
  norm_num

private lemma uy_eq {x y : ℝ} (hy : 0 < y) :
    uy x y = -((4 / 3 : ℝ) * y ^ ((1 : ℝ) / 3)) := by
  unfold uy aronsson
  have h : HasDerivAt (fun s : ℝ => x ^ ((4 : ℝ) / 3) - s ^ ((4 : ℝ) / 3))
      (-((4 / 3 : ℝ) * y ^ ((4 : ℝ) / 3 - 1))) y :=
    (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).const_sub (x ^ ((4 : ℝ) / 3))
  rw [h.deriv]
  norm_num

private lemma uxx_eq {x y : ℝ} (hx : 0 < x) :
    uxx x y = (4 / 9 : ℝ) * x ^ (-(2 : ℝ) / 3) := by
  unfold uxx
  have heq : (fun t => ux t y) =ᶠ[nhds x] (fun t => (4 / 3 : ℝ) * t ^ ((1 : ℝ) / 3)) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht => ux_eq ht
  have hd : HasDerivAt (fun t : ℝ => (4 / 3 : ℝ) * t ^ ((1 : ℝ) / 3))
      ((4 / 3 : ℝ) * ((1 / 3 : ℝ) * x ^ ((1 : ℝ) / 3 - 1))) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul (4 / 3 : ℝ)
  rw [heq.deriv_eq, hd.deriv]
  have he : (1 : ℝ) / 3 - 1 = -(2 : ℝ) / 3 := by norm_num
  rw [he]
  ring

private lemma uyy_eq {x y : ℝ} (hy : 0 < y) :
    uyy x y = -((4 / 9 : ℝ) * y ^ (-(2 : ℝ) / 3)) := by
  unfold uyy
  have heq : (fun s => uy x s) =ᶠ[nhds y] (fun s => -((4 / 3 : ℝ) * s ^ ((1 : ℝ) / 3))) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hy) fun s hs => uy_eq hs
  have hd : HasDerivAt (fun s : ℝ => -((4 / 3 : ℝ) * s ^ ((1 : ℝ) / 3)))
      (-((4 / 3 : ℝ) * ((1 / 3 : ℝ) * y ^ ((1 : ℝ) / 3 - 1)))) y :=
    ((Real.hasDerivAt_rpow_const (Or.inl hy.ne')).const_mul (4 / 3 : ℝ)).neg
  rw [heq.deriv_eq, hd.deriv]
  have he : (1 : ℝ) / 3 - 1 = -(2 : ℝ) / 3 := by norm_num
  rw [he]
  ring

private lemma uxy_eq {x y : ℝ} (hx : 0 < x) : uxy x y = 0 := by
  unfold uxy
  have hfun : (fun s => ux x s) = fun _ => (4 / 3 : ℝ) * x ^ ((1 : ℝ) / 3) :=
    funext fun _ => ux_eq hx
  rw [hfun, deriv_const]

private lemma rpow_cancel {t : ℝ} (ht : 0 < t) :
    (t ^ ((1 : ℝ) / 3)) ^ 2 * t ^ (-(2 : ℝ) / 3) = 1 := by
  rw [sq, ← Real.rpow_add ht, ← Real.rpow_add ht]
  have he : (1 : ℝ) / 3 + (1 : ℝ) / 3 + -(2 : ℝ) / 3 = 0 := by norm_num
  rw [he, Real.rpow_zero]

theorem OMA.solution : type_of% @OMA.S_mo_162046.main := by
  intro x y hx hy
  rw [ux_eq hx, uy_eq hy, uxx_eq hx, uyy_eq hy, uxy_eq hx]
  have hx1 := rpow_cancel hx
  have hy1 := rpow_cancel hy
  calc
    ((4 / 3 : ℝ) * x ^ ((1 : ℝ) / 3)) ^ 2 * ((4 / 9 : ℝ) * x ^ (-(2 : ℝ) / 3)) +
        2 * ((4 / 3 : ℝ) * x ^ ((1 : ℝ) / 3)) * -((4 / 3 : ℝ) * y ^ ((1 : ℝ) / 3)) * 0 +
        (-((4 / 3 : ℝ) * y ^ ((1 : ℝ) / 3))) ^ 2 * -((4 / 9 : ℝ) * y ^ (-(2 : ℝ) / 3))
      = (64 / 81 : ℝ) * ((x ^ ((1 : ℝ) / 3)) ^ 2 * x ^ (-(2 : ℝ) / 3)) -
          (64 / 81 : ℝ) * ((y ^ ((1 : ℝ) / 3)) ^ 2 * y ^ (-(2 : ℝ) / 3)) := by ring
    _ = (64 / 81 : ℝ) * 1 - (64 / 81 : ℝ) * 1 := by rw [hx1, hy1]
    _ = 0 := by ring
