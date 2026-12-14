import OMAStatements.S_arxiv_2010_02981
import Mathlib

open MeasureTheory Set

private lemma beta_eval (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ x in Ioo (0:ℝ) 1, x ^ (a-1) * (1-x) ^ (b-1)) = Real.Gamma a * Real.Gamma b / Real.Gamma (a+b) := by
  have h := Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ) ha hb
  unfold Complex.betaIntegral at h
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo] at h
  apply Complex.ofReal_injective
  push_cast
  rw [← integral_complex_ofReal]
  rw [← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, Complex.ofReal_add, ← h]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  push_cast
  rw [Complex.ofReal_cpow, Complex.ofReal_cpow]
  · norm_num [hx.1.le, hx.2.le]
  · exact sub_nonneg.mpr hx.2.le
  · exact hx.1.le

private lemma rad_eval (d : ℕ) (γ : ℝ) (hd : 0 < d) (hg : 0 ≤ γ) :
    (∫ y in Ioi (0:ℝ), y ^ (d-1) * OMA.S_arxiv_2010_02981.negativeMoment γ (y^2)) =
    (Real.Gamma (d/2 : ℝ) * Real.Gamma (γ+1) / Real.Gamma ((d:ℝ)/2 + (γ+1))) / 2 := by
  let a := (d : ℝ)/2
  let g := fun x : ℝ => x ^ (a-1) * OMA.S_arxiv_2010_02981.negativeMoment γ x
  have hs := integral_comp_rpow_Ioi_of_pos (g := g) (p := (2:ℝ)) (by norm_num)
  have hpow (y : ℝ) (hy : 0 < y) : y * (y ^ (2:ℝ)) ^ (a-1) = y ^ (d-1) := by
    calc
      y * (y ^ (2:ℝ)) ^ (a-1) = y ^ (1:ℝ) * (y ^ (2:ℝ)) ^ (a-1) := by rw [Real.rpow_one]
      _ = y ^ (1 + 2 * (a-1)) := by
        rw [← Real.rpow_mul hy.le, ← Real.rpow_add hy]
      _ = y ^ ((d:ℝ)-1) := by
        congr 1
        dsimp [a]
        ring
      _ = y ^ (d-1) := by rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have ht : 2 * (∫ y in Ioi (0:ℝ), y ^ (d-1) * OMA.S_arxiv_2010_02981.negativeMoment γ (y^2)) = ∫ x in Ioi 0, g x := by
    rw [← hs, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    simp only [smul_eq_mul, g, show (2:ℝ)-1 = 1 by norm_num, Real.rpow_one]
    rw [← hpow y hy, Real.rpow_two]
    ring
  have ht' : (∫ x in Ioi 0, g x) = ∫ x in Ioo (0:ℝ) 1, x ^ (a-1) * (1-x) ^ ((γ+1)-1) := by
    have hfun : g = (Iio 1).indicator (fun x : ℝ => x ^ (a-1) * (1-x) ^ ((γ+1)-1)) := by
      funext x
      by_cases hh : x < 1 <;> simp [g, OMA.S_arxiv_2010_02981.negativeMoment, hh, Set.indicator, Set.mem_Iio]
    rw [hfun, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    rw [inter_comm, Ioi_inter_Iio]
  rw [ht', beta_eval _ _ (by dsimp [a]; positivity) (by positivity)] at ht
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_02981.main := by
  intro d γ hd hγ h1 h2
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let f : ℝ → ℝ := fun r => OMA.S_arxiv_2010_02981.negativeMoment γ (r ^ 2)
  have hr := MeasureTheory.integral_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) f
  rw [hr]
  simp only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul, f]
  rw [rad_eval d γ hd hγ, Measure.real, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  have ha : 0 < (d:ℝ)/2 := by positivity
  have hga : 0 < Real.Gamma ((d:ℝ)/2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [ENNReal.toReal_ofReal (by positivity)]
  rw [show (d:ℝ)/2 + (γ+1) = γ+(d:ℝ)/2+1 by ring]
  have hsqrt : (Real.sqrt Real.pi)^d = Real.pi ^ ((d:ℝ)/2) := by
    rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_pos.le]
    congr 1
    ring
  have hp : Real.pi ^ d = (Real.sqrt Real.pi ^ d)^2 := by rw [pow_right_comm, Real.sq_sqrt Real.pi_pos.le]
  rw [← hsqrt, mul_pow, hp, Real.Gamma_add_one ha.ne']
  have hG := Real.Gamma_pos_of_pos ha
  have hD := Real.Gamma_pos_of_pos (show 0 < γ+(d:ℝ)/2+1 by positivity)
  have hP : 0 < Real.sqrt Real.pi ^ d := by positivity
  field_simp
