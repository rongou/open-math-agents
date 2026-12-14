import OMAStatements.S_mo_385446

open OMA.S_mo_385446
open MeasureTheory Filter Finset Set

namespace OMA.P_mo_385446

lemma lik_succ {Ω : Type} (Y : ℕ → Ω → ℝ) (p : ℕ → ℝ) (i : ℕ) :
    likelihood Y p (i + 1) =
      likelihood Y p i * (fun ω ↦ Real.exp (Y i ω / 2 - p i / 8)) := by
  funext ω
  simp only [likelihood, score, precision, Finset.sum_range_succ, Pi.mul_apply, ← Real.exp_add]
  congr 1
  ring

lemma prec_mono (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) {m n : ℕ} (h : m ≤ n) :
    precision p m ≤ precision p n := by
  unfold precision
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun i _ _ => hp i)

end OMA.P_mo_385446

theorem OMA.solution : type_of% @OMA.S_mo_385446.main := by
  intro Ω _ μ _ ℱ Y p hp hadp hint hXint hcond m N
  have hpos : ∀ n ω, 0 < likelihood Y p n ω := fun n ω => Real.exp_pos _
  have hsup : Supermartingale (likelihood Y p) ℱ μ := by
    refine supermartingale_nat hadp hint fun i => ?_
    rw [OMA.P_mo_385446.lik_succ]
    have h1 := condExp_mul_of_stronglyMeasurable_left (m := ℱ i) (μ := μ) (hadp i)
      (by rw [← OMA.P_mo_385446.lik_succ]; exact hint (i + 1)) (hXint i)
    filter_upwards [h1, hcond i] with ω h1 h2
    rw [h1, Pi.mul_apply]
    calc likelihood Y p i ω * (μ[(fun ω ↦ Real.exp (Y i ω / 2 - p i / 8)) | ℱ i]) ω
        ≤ likelihood Y p i ω * 1 := mul_le_mul_of_nonneg_left h2 (hpos i ω).le
      _ = likelihood Y p i ω := mul_one _
  have hsub := hsup.neg
  have hτ : IsStoppingTime ℱ (fun ω ↦
      (hittingBtwn (likelihood Y p) {y : ℝ | Real.exp (precision p m / 8) ≤ y} m N ω : ℕ)) :=
    hadp.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hbdd : ∀ ω, ((hittingBtwn (likelihood Y p)
      {y : ℝ | Real.exp (precision p m / 8) ≤ y} m N ω : ℕ) : WithTop ℕ) ≤ N :=
    fun ω => mod_cast hittingBtwn_le ω
  have hos := hsub.expected_stoppedValue_mono (isStoppingTime_const ℱ 0) hτ
    (fun ω => (WithTop.coe_le_coe.mpr (Nat.zero_le _) : ((0 : ℕ) : WithTop ℕ) ≤ _)) hbdd
  have hint_sv := integrable_stoppedValue ℕ hτ hsup.integrable hbdd
  have hkey : ∫ ω, stoppedValue (likelihood Y p) (fun ω ↦
      (hittingBtwn (likelihood Y p) {y : ℝ | Real.exp (precision p m / 8) ≤ y} m N ω : ℕ))
      ω ∂μ ≤ 1 := by
    have hL0 : ∀ ω, likelihood Y p 0 ω = 1 := by
      intro ω; simp [likelihood, score, precision]
    have h2 : ∫ ω, -likelihood Y p 0 ω ∂μ ≤ ∫ ω, -stoppedValue (likelihood Y p) (fun ω ↦
        (hittingBtwn (likelihood Y p) {y : ℝ | Real.exp (precision p m / 8) ≤ y} m N ω : ℕ))
        ω ∂μ := hos
    simp only [hL0, integral_neg, integral_const, smul_eq_mul, mul_one,
      probReal_univ] at h2
    linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => (hpos _ ω).le) hint_sv (Real.exp (precision p m / 8))
  have hsubset : {ω | ∃ n ∈ Set.Icc m N, precision p n / 2 ≤ score Y n ω} ⊆
      {ω | Real.exp (precision p m / 8) ≤ stoppedValue (likelihood Y p) (fun ω ↦
        (hittingBtwn (likelihood Y p) {y : ℝ | Real.exp (precision p m / 8) ≤ y} m N ω : ℕ))
        ω} := by
    intro ω hω
    obtain ⟨n, hn, hle⟩ := hω
    have hmn := OMA.P_mo_385446.prec_mono p hp hn.1
    have hmem : ∃ j ∈ Set.Icc m N,
        likelihood Y p j ω ∈ {y : ℝ | Real.exp (precision p m / 8) ≤ y} := by
      refine ⟨n, hn, ?_⟩
      show Real.exp (precision p m / 8) ≤ Real.exp (score Y n ω / 2 - precision p n / 8)
      exact Real.exp_le_exp.mpr (by linarith)
    exact stoppedValue_hittingBtwn_mem hmem
  have hA := measureReal_mono (μ := μ) hsubset
  have hc := Real.exp_pos (precision p m / 8)
  calc μ.real {ω | ∃ n ∈ Set.Icc m N, precision p n / 2 ≤ score Y n ω}
      = Real.exp (-(precision p m / 8)) * (Real.exp (precision p m / 8) *
          μ.real {ω | ∃ n ∈ Set.Icc m N, precision p n / 2 ≤ score Y n ω}) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (-(precision p m / 8)) * 1 := by
        gcongr
        calc _ ≤ _ := mul_le_mul_of_nonneg_left hA hc.le
          _ ≤ _ := hmarkov
          _ ≤ 1 := hkey
    _ = _ := mul_one _
