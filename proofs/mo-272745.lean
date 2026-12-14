import OMAStatements.S_mo_272745
import Mathlib

open OMA.S_mo_272745 Finset

theorem OMA.solution : type_of% @OMA.S_mo_272745.main := by
  classical
  intro n L σ m hσ hm hL
  have hp (i) := lt_of_lt_of_le hm (hL i)
  constructor
  · intro d u h
    let c := 1+σ*m
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have h2 : (0:ℝ) ≤ 2 := by norm_num
    have point (i) :
        c^2 * ((d i)^2 / L i) + (2*c) * (u i*d i - σ*(d i)^2) ≤
          (d i + L i*u i)^2 / L i := by
      apply (le_div_iff₀ (hp i)).mpr
      have hs := sq_nonneg (L i*u i - σ*m*d i)
      have hr := mul_nonneg (mul_nonneg (mul_nonneg h2 hc) hσ.le)
        (mul_nonneg (sub_nonneg.mpr (hL i)) (sq_nonneg (d i)))
      field_simp [ne_of_gt (hp i)]
      dsimp [c] at *
      nlinarith
    have hs := sum_le_sum (s := univ) (fun i _ => point i)
    simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib] at hs
    have hh := mul_nonneg (mul_nonneg h2 hc) (sub_nonneg.mpr h)
    change c^2 * (∑ i, (d i)^2/L i) ≤ ∑ i, (d i + L i*u i)^2/L i
    linarith
  · intro j
    have he : energy L (mode j) = 1 / L j := by
      simp [energy,mode,ite_pow,ite_div]
    rw [he]
    refine ⟨one_div_pos.mpr (hp j),?_⟩
    have hf (i) : (mode j i + L i * (σ * mode j i))^2 / L i =
        if i=j then (1+σ*L j)^2 / L j else 0 := by
      by_cases h : i=j <;> simp [mode,h,mul_comm]
    simp [energy,hf,div_eq_mul_inv]
