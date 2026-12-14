import OMAStatements.S_mo_205906

open OMA.S_mo_205906 MeasureTheory Set

namespace OMA.P_mo_205906

lemma hexp (y : ℝ) : HasSum (fun n : ℕ => y ^ n / (n.factorial : ℝ)) (Real.exp y) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp y

lemma kernel_nonneg {a b σ : ℝ} (hσ : 0 < σ) (x : ℝ) : 0 ≤ kernel a b σ x := by
  unfold kernel; positivity

lemma kernel_le {a b σ : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hσ : 0 < σ) (x : ℝ) :
    kernel a b σ x ≤ (σ * Real.sqrt b)⁻¹ * (x ^ (2:ℝ) * Real.exp (-(1 / σ ^ 2) * x ^ 2)) := by
  unfold kernel
  have h1 : Real.sqrt b ≤ Real.sqrt (a * x ^ 2 + b) :=
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
  have h2 : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have he : Real.exp (-(1 / σ ^ 2) * x ^ 2) = Real.exp (-(x ^ 2 / σ ^ 2)) := by
    congr 1; ring
  rw [Real.rpow_two, he, div_eq_mul_inv, mul_comm (σ * Real.sqrt b)⁻¹]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left h1 hσ.le)

lemma kernel_meas (a b σ : ℝ) : Measurable (kernel a b σ) := by
  unfold kernel; fun_prop

lemma kernel_integrable {a b σ : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hσ : 0 < σ) :
    Integrable (kernel a b σ) := by
  have hI := (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / σ ^ 2) (by positivity)
    (s := 2) (by norm_num)).const_mul (σ * Real.sqrt b)⁻¹
  refine hI.mono' (kernel_meas a b σ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg hσ x)]
  exact kernel_le ha hb hσ x

theorem part1 (a b σ l : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hσ : 0 < σ) :
    HasSum (fun n : ℕ ↦ (1 / (2 * Real.pi)) * ((-l) ^ n / (n.factorial : ℝ) * moment a b σ n))
      ((1 / (2 * Real.pi)) *
        (∫ x in Ioi (0 : ℝ), kernel a b σ x * Real.exp (-l / (a * x ^ 2 + b)))) := by
  apply HasSum.mul_left
  have hD : ∀ x : ℝ, b ≤ a * x ^ 2 + b := fun x => by nlinarith [sq_nonneg x]
  have hDpos : ∀ x : ℝ, 0 < a * x ^ 2 + b := fun x => lt_of_lt_of_le hb (hD x)
  have hk := (kernel_integrable ha hb hσ).integrableOn (s := Ioi (0 : ℝ))
  have hmeas := kernel_meas a b σ
  have hbs : ∀ x : ℝ, HasSum (fun n : ℕ => |l| ^ n / (n.factorial : ℝ) * (kernel a b σ x / b ^ n))
      (kernel a b σ x * Real.exp (|l| / b)) := by
    intro x
    have h := (hexp (|l| / b)).mul_left (kernel a b σ x)
    have e : (fun n : ℕ => kernel a b σ x * ((|l| / b) ^ n / (n.factorial : ℝ))) =
        fun n : ℕ => |l| ^ n / (n.factorial : ℝ) * (kernel a b σ x / b ^ n) := by
      funext n; rw [div_pow]; ring
    rw [e] at h; exact h
  have key : HasSum (fun n : ℕ ↦ ∫ x in Ioi (0 : ℝ),
        (-l) ^ n / (n.factorial : ℝ) * (kernel a b σ x / (a * x ^ 2 + b) ^ n))
      (∫ x in Ioi (0 : ℝ), kernel a b σ x * Real.exp (-l / (a * x ^ 2 + b))) := by
    refine hasSum_integral_of_dominated_convergence
      (fun n x => |l| ^ n / (n.factorial : ℝ) * (kernel a b σ x / b ^ n)) ?_ ?_ ?_ ?_ ?_
    · intro n
      exact (Measurable.const_mul (hmeas.div
        ((by fun_prop : Measurable fun x : ℝ => a * x ^ 2 + b).pow_const n)) _).aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_div, abs_pow, abs_neg, Nat.abs_cast,
        abs_of_nonneg (kernel_nonneg hσ x), abs_of_pos (pow_pos (hDpos x) n)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left (kernel_nonneg hσ x) (pow_pos hb n)
        (pow_le_pow_left₀ hb.le (hD x) n)
    · exact Filter.Eventually.of_forall fun x => (hbs x).summable
    · have : (fun x => ∑' n : ℕ, |l| ^ n / (n.factorial : ℝ) * (kernel a b σ x / b ^ n)) =
          fun x => kernel a b σ x * Real.exp (|l| / b) := by
        funext x; exact (hbs x).tsum_eq
      rw [this]
      exact hk.mul_const _
    · refine Filter.Eventually.of_forall fun x => ?_
      have h := (hexp (-l / (a * x ^ 2 + b))).mul_left (kernel a b σ x)
      have e : (fun n : ℕ => kernel a b σ x * ((-l / (a * x ^ 2 + b)) ^ n / (n.factorial : ℝ))) =
          fun n : ℕ => (-l) ^ n / (n.factorial : ℝ) * (kernel a b σ x / (a * x ^ 2 + b) ^ n) := by
        funext n; rw [div_pow]; ring
      rw [e] at h; exact h
  have e : (fun n : ℕ ↦ ∫ x in Ioi (0 : ℝ),
        (-l) ^ n / (n.factorial : ℝ) * (kernel a b σ x / (a * x ^ 2 + b) ^ n)) =
      fun n : ℕ ↦ (-l) ^ n / (n.factorial : ℝ) * moment a b σ n := by
    funext n; unfold moment; rw [integral_const_mul]
  rw [e] at key; exact key

theorem part2 (a b σ : ℝ) (ha : 0 < a) (hb : 0 < b) (hσ : 0 < σ) (n : ℕ) :
    moment a b σ n = b / a * Real.sqrt (b / a) / (2 * σ * Real.sqrt b * b ^ n) *
        tricomiKernelIntegral (b / a / σ ^ 2) n := by
  set c := b / a with hc
  have hcpos : 0 < c := div_pos hb ha
  have hac : a * c = b := by rw [hc]; field_simp
  set g : ℝ → ℝ := fun y => Real.sqrt y * Real.exp (-(y / σ ^ 2)) /
    (2 * σ * Real.sqrt (a * y + b) * (a * y + b) ^ n) with hg
  have step1 : moment a b σ n =
      ∫ x in Ioi (0 : ℝ), (|(2:ℝ)| * x ^ ((2:ℝ) - 1)) • g (x ^ (2:ℝ)) := by
    unfold moment
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx : 0 < x := hx
    have h1 : x ^ ((2:ℝ) - 1) = x := by norm_num
    rw [h1, Real.rpow_two, smul_eq_mul, abs_two]
    simp only [hg, kernel]
    rw [Real.sqrt_sq hx.le]
    have hD : 0 < a * x ^ 2 + b := by positivity
    have hs : 0 < Real.sqrt (a * x ^ 2 + b) := Real.sqrt_pos.mpr hD
    field_simp
  rw [step1, integral_comp_rpow_Ioi g (by norm_num : (2:ℝ) ≠ 0)]
  have step2 := integral_comp_mul_left_Ioi' g 0 hcpos
  rw [mul_zero] at step2
  rw [← step2, smul_eq_mul]
  unfold tricomiKernelIntegral
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
  have hu : 0 < u := hu
  simp only [hg]
  have e1 : a * (c * u) + b = b * (1 + u) := by rw [← mul_assoc, hac]; ring
  rw [e1, Real.sqrt_mul hcpos.le, Real.sqrt_mul hb.le, mul_pow]
  have e2 : -(c * u / σ ^ 2) = -(c / σ ^ 2 * u) := by ring
  rw [e2]
  have : 0 < Real.sqrt c := Real.sqrt_pos.mpr hcpos
  have : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have : 0 < Real.sqrt (1 + u) := Real.sqrt_pos.mpr (by linarith)
  field_simp

end OMA.P_mo_205906

theorem OMA.solution : type_of% @OMA.S_mo_205906.main := by
  intro a b σ l ha hb hσ
  exact ⟨OMA.P_mo_205906.part1 a b σ l ha hb hσ,
    fun ha' n => OMA.P_mo_205906.part2 a b σ ha' hb hσ n⟩
