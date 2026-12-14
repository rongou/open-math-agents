import OMAStatements.S_mo_333178
import Mathlib

open OMA.S_mo_333178 Matrix
open scoped Matrix ComplexOrder

private def L (a b : ℝ) : Mat 3 2 := !![(a:ℂ),0; 0,(b:ℂ); 0,0]
private def channel : Mat 3 3 := (4 : ℂ) • 1

private lemma objective (a b : ℝ) :
    value channel (L a b) = Real.log ((1+16*a^2)*(1+16*b^2)) := by
  have h : 1 + channel * (L a b * (L a b).conjTranspose) * channel.conjTranspose =
      Matrix.diagonal ![1+16*(a:ℂ)^2, 1+16*(b:ℂ)^2, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [channel, L, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;> ring
  simp [value, h, Fin.prod_univ_three, ← Complex.ofReal_pow]

theorem OMA.solution : type_of% @OMA.S_mo_333178.main := by
  refine ⟨3, 2, 3, channel, by decide, by decide, by decide, ?_⟩
  intro h
  have hd (a b : ℝ) (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1) : L a b ∈ domain 3 2 := by
    change (1 - (L a b).conjTranspose * (L a b)).PosSemidef
    have e : 1 - (L a b).conjTranspose * (L a b) = Matrix.diagonal ![((1 - a ^ 2 : ℝ) : ℂ), ((1 - b ^ 2 : ℝ) : ℂ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [L, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, Matrix.conjTranspose_apply] <;> ring
    rw [e]
    apply Matrix.PosSemidef.diagonal
    intro i; fin_cases i
    · simpa using Complex.zero_le_real.2 (sub_nonneg.2 ha)
    · simpa using Complex.zero_le_real.2 (sub_nonneg.2 hb)
  have hx := hd 1 0 (by norm_num) (by norm_num)
  have hy := hd 0 1 (by norm_num) (by norm_num)
  have hm : (1/2:ℝ) • L 1 0 + (1/2:ℝ) • L 0 1 = L (1/2) (1/2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [L, Algebra.smul_def]
  have hmid := (quasiconvexOn_iff_le_max.mp h).2
  have hb := @hmid _ hx _ hy
    (1/2:ℝ) (1/2:ℝ) (by norm_num) (by norm_num) (by norm_num)
  rw [hm, objective, objective, objective] at hb
  norm_num at hb
  exact (not_le_of_gt (Real.log_lt_log (by norm_num : (0:ℝ)<17) (by norm_num : (17:ℝ)<25))) hb
