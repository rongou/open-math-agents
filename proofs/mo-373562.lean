import OMAStatements.S_mo_373562
import Mathlib
open MeasureTheory Set OMA.S_mo_373562

private noncomputable def F (d : ℝ) (n : ℕ) := (Ici (n : ℝ)).indicator (fun x => coefficient n * x ^ (-(d+1)))

private noncomputable def term (d : ℝ) (n : ℕ) := ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ (1+d) * Real.log n)

private lemma point (d x : ℝ) (hx : 1 < x) : (∑' n, F d n x) = (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, coefficient n) * x ^ (-(d+1)) := by
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊), Finset.sum_mul]
  · apply Finset.sum_congr rfl
    intro n hn
    exact indicator_of_mem ((Nat.le_floor_iff (by linarith : 0 ≤ x)).mp (Finset.mem_Icc.mp hn).2) _
  · intro n hn
    by_cases h : n = 0
    · simp [h,F,coefficient]
    · apply indicator_of_notMem
      intro he
      apply hn
      exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor he⟩

private lemma ints {d : ℝ} (hd : 0 < d) (n : ℕ) : (∫ x in Ioi (1:ℝ), F d n x) = term d n / d := by
  rcases n with _|_|n
  · simp [F, coefficient, term] <;> positivity
  · simp [F, coefficient, term]
  have ha : (1:ℝ) < ↑(n+2 : ℕ) := by norm_cast; omega
  have he : Ici (↑(n+2:ℕ):ℝ) ∩ Ioi 1 = Ici (↑(n+2:ℕ):ℝ) := inter_eq_left.mpr (fun _ hx => lt_of_lt_of_le ha hx)
  rw [F, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, he, integral_const_mul, integral_Ici_eq_integral_Ioi, integral_Ioi_rpow_of_lt]
  all_goals first | positivity | linarith | ring_nf
  unfold coefficient term
  rw [Real.rpow_neg (by positivity), Real.rpow_add (by positivity), Real.rpow_one]
  ring

private lemma tsumable {d : ℝ} (hd : 0 < d) : Summable (term d) := by
  apply Summable.of_nonneg_of_le _ _ (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1+d))
  · intro n
    unfold term
    positivity
  · intro n
    rcases n with _|_|n
    · simp [term]
      positivity
    · simp [term]
    have hn : (1:ℝ) < ↑(n+2 : ℕ) := by norm_cast; omega
    have hl := Real.log_pos hn
    unfold term
    apply (div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos (by positivity) _) hl)).mpr
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos (by positivity) _)), one_mul]
    exact ArithmeticFunction.vonMangoldt_le_log

theorem OMA.solution : type_of% @OMA.S_mo_373562.main := by
  intro d hd
  refine ⟨?_, (log_riemannZeta_eq (by linarith : (1:ℝ)<1+d)).symm⟩
  have hi (n : ℕ) : IntegrableOn (F d n) (Ioi 1) := by
    apply Integrable.indicator _ measurableSet_Ici
    apply Integrable.const_mul
    exact integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)
  have hs : Summable (fun n => ∫ x in Ioi (1:ℝ), ‖F d n x‖) := by
    have heq (n : ℕ) : (∫ x in Ioi (1:ℝ), ‖F d n x‖) = ∫ x in Ioi (1:ℝ), F d n x := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      by_cases hxi : x ∈ Ici (n : ℝ)
      · simp only [F, Set.mem_Ici] at hxi ⊢
        have hc : 0 ≤ coefficient n := by
          rcases n with _|_|n
          · simp [coefficient]
          · simp [coefficient]
          · unfold coefficient
            positivity
        have hxpos : 0 < x := lt_trans zero_lt_one (show 1 < x from hx)
        have hp : 0 ≤ x ^ (-(d+1)) := by positivity
        rw [Set.indicator_of_mem (show x ∈ Ici (n:ℝ) from hxi)]
        exact Real.norm_of_nonneg (mul_nonneg hc hp)
      · simp [F, hxi]
    simp_rw [heq, ints hd]
    exact (tsumable hd).div_const d
  have he := integral_tsum_of_summable_integral_norm hi hs
  simp_rw [ints hd] at he
  rw [tsum_div_const] at he
  have hfun : (∫ x in Ioi (1:ℝ), (∑' n, F d n x)) = ∫ x in Ioi (1:ℝ), (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, coefficient n) * x ^ (-(d+1)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    exact point d x hx
  rw [← hfun, ← he]
  field_simp [hd.ne']
  simp only [term]
