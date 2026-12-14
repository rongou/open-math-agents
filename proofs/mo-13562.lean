import OMAStatements.S_mo_13562
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.PSeries

open MeasureTheory Set

lemma W5_13562_geom (u : ℝ) (hu : 0 < u) :
    ∑' n : ℕ, Real.exp (-(((n + 1 : ℕ) : ℝ) * u)) = Real.exp (-u) / (1 - Real.exp (-u)) := by
  have hr0 : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
  have hr1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h : ∀ n : ℕ, Real.exp (-(((n + 1 : ℕ) : ℝ) * u)) =
      Real.exp (-u) * Real.exp (-u) ^ n := by
    intro n
    rw [← pow_succ', ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  simp_rw [h]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

lemma W5_13562_gamma (c k : ℝ) (hc : 0 < c) (hk : 0 < k) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t) * t ^ (k - 1) = Real.Gamma k * c ^ (-k) := by
  have := Real.integral_rpow_mul_exp_neg_mul_Ioi hk hc
  have e : (fun t : ℝ => Real.exp (-c * t) * t ^ (k - 1)) =
      fun t => t ^ (k-1) * Real.exp (-(c*t)) := by
    funext t; rw [neg_mul, mul_comm]
  rw [e, this, one_div, Real.inv_rpow hc.le, ← Real.rpow_neg hc.le, mul_comm]

lemma W5_13562_int (c k : ℝ) (hc : 0 < c) (hk : 0 < k) :
    IntegrableOn (fun t : ℝ => Real.exp (-c * t) * t ^ (k - 1)) (Set.Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := k - 1) (p := 1) (b := c)
    (by linarith) one_pos hc
  refine this.congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp only [Real.rpow_one]
  ring

lemma W5_13562_part4 (a k : ℝ) (ha : 0 < a) (hk : 1 < k) :
    ∑' n : ℕ, (a * ((n + 1 : ℕ) : ℝ)) ^ (-k) =
        (Real.Gamma k)⁻¹ *
          ∫ t in Set.Ioi (0 : ℝ),
            (Real.exp (-a * t) / (1 - Real.exp (-a * t))) * t ^ (k - 1) := by
  have hk0 : 0 < k := by linarith
  have hc : ∀ n : ℕ, 0 < a * ((n + 1 : ℕ) : ℝ) := fun n => by positivity
  set F : ℕ → ℝ → ℝ := fun n t => Real.exp (-(a * ((n + 1 : ℕ) : ℝ)) * t) * t ^ (k - 1)
    with hF
  have hFint : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) :=
    fun n => W5_13562_int _ _ (hc n) hk0
  have hFval : ∀ n, ∫ t in Ioi (0:ℝ), F n t = Real.Gamma k * (a * ((n + 1 : ℕ) : ℝ)) ^ (-k) :=
    fun n => W5_13562_gamma _ _ (hc n) hk0
  have hFnorm : ∀ n, ∫ t in Ioi (0:ℝ), ‖F n t‖ =
      Real.Gamma k * (a * ((n + 1 : ℕ) : ℝ)) ^ (-k) := by
    intro n
    rw [← hFval n]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht' : 0 < t := ht
    exact Real.norm_of_nonneg (by simp only [hF]; positivity)
  have hsum : Summable (fun n : ℕ => (a * ((n + 1 : ℕ) : ℝ)) ^ (-k)) := by
    have h1 : Summable (fun n : ℕ => ((n : ℝ)) ^ (-k)) := Real.summable_nat_rpow.mpr (by linarith)
    have h2 := (summable_nat_add_iff 1).mpr h1
    have h3 := h2.mul_left (a ^ (-k))
    exact h3.congr (fun n => (Real.mul_rpow ha.le (by positivity)).symm)
  have hsumF : Summable (fun n => ∫ t in Ioi (0:ℝ), ‖F n t‖) := by
    simp_rw [hFnorm]; exact hsum.mul_left _
  have key := integral_tsum_of_summable_integral_norm hFint hsumF
  have hpt : ∀ t ∈ Ioi (0:ℝ), ∑' n, F n t =
      (Real.exp (-a * t) / (1 - Real.exp (-a * t))) * t ^ (k - 1) := by
    intro t ht
    have ht' : 0 < t := ht
    simp only [hF]
    rw [tsum_mul_right]
    congr 1
    rw [show -a * t = -(a*t) by ring, ← W5_13562_geom (a * t) (by positivity)]
    congr 1; funext n; congr 1; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt] at key
  rw [← key]
  simp_rw [hFval]
  rw [tsum_mul_left, ← mul_assoc, inv_mul_cancel₀ (Real.Gamma_pos_of_pos hk0).ne', one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_13562.main := by
  refine ⟨?_, W5_13562_geom, W5_13562_gamma, W5_13562_part4, ?_⟩
  · intro m A t n
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  · intro m a k ha hk
    have h : ∀ j, ∑' n : ℕ, (a j * ((n + 1 : ℕ) : ℝ)) ^ (-k) =
        a j ^ (-k) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-k) := by
      intro j
      rw [← tsum_mul_left]
      congr 1; funext n
      rw [Real.mul_rpow (ha j).le (by positivity)]
    simp_rw [h]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
