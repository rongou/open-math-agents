import OMAStatements.S_mo_69411
import Mathlib

open OMA.S_mo_69411
open Polynomial Real

theorem OMA.solution : type_of% @OMA.S_mo_69411.main := by
  constructor
  · intro p hp z hz
    have h := hz.norm_lt_cauchyBound ((Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).2 hp)
    exact (Complex.re_le_norm z).trans (by exact_mod_cast h.le)
  · let p : Polynomial ℝ := X ^ 8 - C 16
    have he (x : ℝ) : p.eval x = x ^ 8 - 16 := by simp [p]
    have hmono : StrictMonoOn p.eval (Set.Ioi 0) := by
      intro x hx y _ hxy
      simp only [he]
      exact sub_lt_sub_right (pow_lt_pow_left₀ hxy (le_of_lt hx) (by decide)) _
    refine ⟨p, ?_, hmono, ?_, 1 + Complex.I, ?_, by norm_num, by norm_num⟩
    · simpa only [eval_sub, eval_pow, eval_X,
        eval_C, Pi.sub_def, p] using!
        (((convexOn_pow (𝕜 := ℝ) 8).subset Set.Ioi_subset_Ici_self (convex_Ioi _)).sub
          (concaveOn_const (c := (16 : ℝ)) (convex_Ioi _)))
    · have hs := sq_sqrt two_pos.le
      have hr : p.IsRoot (sqrt 2) := by
        change p.eval _ = 0
        rw [he, show (sqrt 2) ^ 8 = ((sqrt 2) ^ 2) ^ 4 by ring, hs]
        norm_num
      refine ⟨sqrt 2, ⟨by positivity, hr⟩, ?_⟩
      intro y hy
      exact hmono.injOn hy.1 (by exact sqrt_pos.2 (by norm_num)) (hy.2.trans hr.symm)
    · norm_num [p, IsRoot, Complex.ext_iff, pow_succ]

