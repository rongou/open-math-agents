import OMAStatements.S_mo_350431
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace OMA.P_mo_350431

open Filter Topology

private lemma cpow_eq_rpow_mul_cexp (n : ℕ) (hn : 0 < n) (σ t : ℝ) :
    (n : ℂ) ^ (-(σ : ℂ) - Complex.I * (t : ℂ)) =
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Complex.cpow_def_of_ne_zero hnC,
    show (Complex.log (n : ℂ)) = (Real.log (n : ℝ) : ℂ) by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log hnR.le]]
  rw [Real.rpow_def_of_pos hnR, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma norm_sq_dirichlet_poly (N : ℕ) (σ t : ℝ) :
    ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(σ : ℂ) - Complex.I * (t : ℂ))‖ ^ 2 =
      (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(2 * σ))) +
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m),
        ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) * Real.cos (Real.log ((n : ℝ) / (m : ℝ)) * t) := by
  let S : ℂ := ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(σ : ℂ) - Complex.I * (t : ℂ))
  have hS_sq : ‖S‖ ^ 2 = (S * starRingEnd ℂ S).re := by
    have h1 : S * starRingEnd ℂ S = ((‖S‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm]
      simpa [Complex.ofReal_pow] using Complex.conj_mul' S
    rw [h1, Complex.ofReal_re]
  rw [hS_sq]
  have hprod : S * starRingEnd ℂ S =
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ) : ℝ) : ℂ) *
          Complex.exp (((Real.log ((n : ℝ) / (m : ℝ)) * t : ℝ) : ℂ) * Complex.I) := by
    dsimp only [S]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hm_pos : 0 < m := Nat.lt_of_lt_of_le Nat.one_pos (Finset.mem_Icc.mp hm).1
    have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.one_pos (Finset.mem_Icc.mp hn).1
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    rw [cpow_eq_rpow_mul_cexp m hm_pos σ t, cpow_eq_rpow_mul_cexp n hn_pos σ t]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
    calc (((m : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.log (m : ℝ) : ℂ) * (t : ℂ)) *
          ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ)))
        = (((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ) : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * (Real.log (m : ℝ) : ℂ) * (t : ℂ)) *
              Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ))) := by
          push_cast; ring
      _ = (((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ) : ℝ) : ℂ) *
            Complex.exp (((Real.log ((n : ℝ) / (m : ℝ)) * t : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add, Real.log_div hnR.ne' hmR.ne']
          congr 2
          push_cast
          ring
  rw [hprod, Complex.re_sum]
  simp_rw [Complex.re_sum]
  have hre_term : ∀ m n : ℕ,
      ((((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ) : ℝ) : ℂ) *
        Complex.exp (((Real.log ((n : ℝ) / (m : ℝ)) * t : ℝ) : ℂ) * Complex.I)).re =
      ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) * Real.cos (Real.log ((n : ℝ) / (m : ℝ)) * t) := by
    intro m n
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  simp_rw [hre_term]
  have hsplit : ∀ m ∈ Finset.Icc 1 N,
      (∑ n ∈ Finset.Icc 1 N,
        ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) * Real.cos (Real.log ((n : ℝ) / (m : ℝ)) * t)) =
      (m : ℝ) ^ (-(2 * σ)) +
      ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m),
        ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) * Real.cos (Real.log ((n : ℝ) / (m : ℝ)) * t) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos (Finset.mem_Icc.mp hm).1
    have hfilt : Finset.Icc 1 N = insert m ((Finset.Icc 1 N).filter (· ≠ m)) := by
      ext n
      simp only [Finset.mem_insert, Finset.mem_filter]
      constructor
      · intro hn; by_cases hnm : n = m
        · exact Or.inl hnm
        · exact Or.inr ⟨hn, hnm⟩
      · rintro (rfl | ⟨hn, _⟩)
        · exact hm
        · exact hn
    have hnot : m ∉ (Finset.Icc 1 N).filter (· ≠ m) := by simp
    conv_lhs => rw [hfilt, Finset.sum_insert hnot]
    congr 1
    rw [div_self hm_pos.ne', Real.log_one, zero_mul, Real.cos_zero, mul_one,
      ← Real.rpow_add hm_pos]
    congr 1
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]

private lemma abs_integral_cos_mul_le (ω T : ℝ) (hω : ω ≠ 0) :
    |∫ t in (0 : ℝ)..T, Real.cos (ω * t)| ≤ 2 / |ω| := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun x : ℝ => Real.sin (ω * x) / ω) (Real.cos (ω * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => ω * x) ω t := by simpa using (hasDerivAt_id t).const_mul ω
    refine (h1.sin.div_const ω).congr_deriv ?_
    field_simp [hω]
  have hcont : Continuous (fun t : ℝ => Real.cos (ω * t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 T)]
  simp only [mul_zero, Real.sin_zero, zero_div, sub_zero, abs_div]
  have hsin : |Real.sin (ω * T)| ≤ 1 := Real.abs_sin_le_one _
  have h1 : |Real.sin (ω * T)| / |ω| ≤ 1 / |ω| :=
    div_le_div_of_nonneg_right hsin (abs_nonneg ω)
  have h2 : 1 / |ω| ≤ 2 / |ω| := div_le_div_of_nonneg_right (by norm_num) (abs_nonneg ω)
  linarith

end OMA.P_mo_350431

theorem OMA.solution : type_of% @OMA.S_mo_350431.main := by
  open Filter Topology in
  intro N σ
  let diag : ℝ := ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(2 * σ))
  let E : ℝ := 2 * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m),
    ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) / |Real.log ((n : ℝ) / (m : ℝ))|
  have hbound : ∀ T : ℝ, 0 < T →
      |(∫ t in (0 : ℝ)..T, ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(σ : ℂ) - Complex.I * (t : ℂ))‖ ^ 2) -
        T * diag| ≤ E := by
    intro T hT
    simp_rw [OMA.P_mo_350431.norm_sq_dirichlet_poly N σ]
    have hcont_off : Continuous (fun t : ℝ =>
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m),
          ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) * Real.cos (Real.log ((n : ℝ) / (m : ℝ)) * t)) := by
      refine continuous_finset_sum _ fun m _ => continuous_finset_sum _ fun n _ => ?_
      exact continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    rw [intervalIntegral.integral_add (intervalIntegrable_const) (hcont_off.intervalIntegrable 0 T),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, add_sub_cancel_left]
    have hint_m : ∀ m ∈ Finset.Icc 1 N, IntervalIntegrable (fun t : ℝ =>
        ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m),
          ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) * Real.cos (Real.log ((n : ℝ) / (m : ℝ)) * t))
        MeasureTheory.volume 0 T := fun m _ =>
      (continuous_finset_sum _ fun n _ =>
        continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 T
    rw [intervalIntegral.integral_finset_sum hint_m]
    have hinner : ∀ m ∈ Finset.Icc 1 N,
        (∫ t in (0 : ℝ)..T, ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m),
          ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) * Real.cos (Real.log ((n : ℝ) / (m : ℝ)) * t)) =
        ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m),
          ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) *
            (∫ t in (0 : ℝ)..T, Real.cos (Real.log ((n : ℝ) / (m : ℝ)) * t)) := by
      intro m _
      have hint_n : ∀ n ∈ (Finset.Icc 1 N).filter (· ≠ m), IntervalIntegrable (fun t : ℝ =>
          ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) * Real.cos (Real.log ((n : ℝ) / (m : ℝ)) * t))
          MeasureTheory.volume 0 T := fun n _ =>
        (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 T
      rw [intervalIntegral.integral_finset_sum hint_n]
      refine Finset.sum_congr rfl fun n _ => intervalIntegral.integral_const_mul _ _
    rw [Finset.sum_congr rfl hinner]
    dsimp only [E]
    rw [Finset.mul_sum]
    calc |∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m),
            ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) *
              (∫ t in (0 : ℝ)..T, Real.cos (Real.log ((n : ℝ) / (m : ℝ)) * t))|
        ≤ ∑ m ∈ Finset.Icc 1 N, |∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m),
            ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) *
              (∫ t in (0 : ℝ)..T, Real.cos (Real.log ((n : ℝ) / (m : ℝ)) * t))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 N, 2 * ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m),
            ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) / |Real.log ((n : ℝ) / (m : ℝ))| := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [Finset.mul_sum]
          calc |∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m),
                  ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) *
                    (∫ t in (0 : ℝ)..T, Real.cos (Real.log ((n : ℝ) / (m : ℝ)) * t))|
              ≤ ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m),
                  |((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) *
                    (∫ t in (0 : ℝ)..T, Real.cos (Real.log ((n : ℝ) / (m : ℝ)) * t))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m),
                  2 * (((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) / |Real.log ((n : ℝ) / (m : ℝ))|) := by
                refine Finset.sum_le_sum fun n hn => ?_
                rw [Finset.mem_filter] at hn
                have hm_pos : (0 : ℝ) < (m : ℝ) := by
                  exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos (Finset.mem_Icc.mp hm).1
                have hn_pos : (0 : ℝ) < (n : ℝ) := by
                  exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos (Finset.mem_Icc.mp hn.1).1
                have hne_div : (n : ℝ) / (m : ℝ) ≠ 1 := by
                  intro h1
                  have hnm : (n : ℝ) = (m : ℝ) := (div_eq_one_iff_eq hm_pos.ne').mp h1
                  exact hn.2 (Nat.cast_injective hnm)
                have hlog_ne : Real.log ((n : ℝ) / (m : ℝ)) ≠ 0 := by
                  intro h0
                  have hdiv_pos : 0 < (n : ℝ) / (m : ℝ) := div_pos hn_pos hm_pos
                  rcases Real.log_eq_zero.mp h0 with h | h | h
                  · linarith
                  · exact hne_div h
                  · linarith
                have hcoeff_nn : 0 ≤ (m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ) :=
                  mul_nonneg (Real.rpow_nonneg hm_pos.le _) (Real.rpow_nonneg hn_pos.le _)
                rw [abs_mul, abs_of_nonneg hcoeff_nn]
                have hcos := OMA.P_mo_350431.abs_integral_cos_mul_le (Real.log ((n : ℝ) / (m : ℝ))) T hlog_ne
                calc ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) *
                      |∫ t in (0 : ℝ)..T, Real.cos (Real.log ((n : ℝ) / (m : ℝ)) * t)|
                    ≤ ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) * (2 / |Real.log ((n : ℝ) / (m : ℝ))|) :=
                      mul_le_mul_of_nonneg_left hcos hcoeff_nn
                  _ = 2 * (((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) / |Real.log ((n : ℝ) / (m : ℝ))|) := by
                      ring
  refine ⟨hbound, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hE_nn : 0 ≤ E := by
    dsimp only [E]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun m hm => Finset.sum_nonneg fun n hn => ?_)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos (Finset.mem_Icc.mp hm).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg hm_pos.le _) (Real.rpow_nonneg hn_pos.le _))
      (abs_nonneg _)
  refine ⟨max 1 (E / ε + 1), fun T hT => ?_⟩
  have hTpos : 0 < T := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) hT)
  have hTgt : E / ε < T := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hT)
  rw [Real.dist_eq]
  have hrew : (1 / T) *
      (∫ t in (0 : ℝ)..T, ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(σ : ℂ) - Complex.I * (t : ℂ))‖ ^ 2) - diag =
      ((∫ t in (0 : ℝ)..T, ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(σ : ℂ) - Complex.I * (t : ℂ))‖ ^ 2) -
        T * diag) / T := by
    field_simp [hTpos.ne']
  rw [hrew, abs_div, abs_of_pos hTpos]
  calc |(∫ t in (0 : ℝ)..T, ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(σ : ℂ) - Complex.I * (t : ℂ))‖ ^ 2) -
        T * diag| / T
      ≤ E / T := div_le_div_of_nonneg_right (hbound T hTpos) hTpos.le
    _ < ε := (div_lt_iff₀ hTpos).mpr ((div_lt_iff₀ hε).mp hTgt |> fun h => by linarith)
