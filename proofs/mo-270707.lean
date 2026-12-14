import OMAStatements.S_mo_270707
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

private lemma finMean (D : ℕ) (hd : 0 < D) : (∫ x : Fin D, (x.val : ℝ) ∂uniformOn Set.univ) = (D - 1 : ℝ)/2 := by
  classical
  rw [integral_fintype (by apply Integrable.of_finite)]
  simp [Measure.real, uniformOn_univ, ← Finset.mul_sum]
  have hsum (k : ℕ) : 2 * (∑ i : Fin k, (i.val : ℝ)) = k * ((k : ℝ) - 1) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]; linarith
  field_simp [Nat.cast_ne_zero.mpr hd.ne']
  linarith [hsum D]

private lemma vbound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n D : ℕ} {Y : Fin n → Ω → ℝ} (hmem : ∀ i, MemLp (Y i) 2 P) (hind : ∀ i j, i ≠ j → IndepFun (Y i) (Y j) P) (hb : ∀ i ω, |Y i ω| ≤ D) : variance (∑ i, Y i) P ≤ (n : ℝ)*D^2 := by
  rw [variance_sum hmem]
  calc
    _ = ∑ i, variance (Y i) P := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single i, covariance_self (hmem i).aestronglyMeasurable.aemeasurable]
      · intro j hj hji
        exact (hind i j hji.symm).covariance_eq_zero (hmem i) (hmem j)
      · simp
    _ ≤ ∑ _i : Fin n, (D : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      rw [variance_eq_sub (hmem i)]
      have h := integral_mono_of_nonneg (μ := P) (f := fun ω => Y i ω ^ 2) (g := fun _ => (D : ℝ)^2) (by filter_upwards [] with ω; positivity) (integrable_const _) (by filter_upwards [] with ω; exact sq_le_sq.mpr (by simpa using hb i ω))
      simp at h
      simp only [Pi.pow_apply]
      nlinarith
    _ = _ := by simp

theorem OMA.solution : type_of% @OMA.S_mo_270707.main := by
  constructor
  · intro Ω hΩ P hP n D hn hD X ε hε hLaw hInd
    let f := fun x : Fin D => (x.val : ℝ)
    let Y := fun i => f ∘ X i
    have hf : Measurable f := measurable_of_finite _
    have hmem : ∀ i, MemLp (Y i) 2 P := by
      intro i
      apply MemLp.of_bound (hf.comp_aemeasurable (hLaw i).aemeasurable).aestronglyMeasurable (D : ℝ)
      filter_upwards [] with ω
      dsimp [Y,f]
      norm_num
    have hi : ∀ i, ∫ ω, Y i ω ∂P = (D - 1 : ℝ)/2 := by
      intro i
      rw [← finMean D hD]
      exact (hLaw i).integral_comp hf.aestronglyMeasurable
    have hv := vbound hmem (fun i j hij => (hInd i j hij).comp hf hf) (D := D) (by intro i ω; dsimp [Y,f]; norm_num)
    have hs : MemLp (∑ i, Y i) 2 P := by simpa only [← Finset.sum_apply] using memLp_finsetSum Finset.univ (fun i _ => hmem i)
    have hmean : (∫ ω, (∑ i, Y i) ω ∂P) = n * (D - 1 : ℝ)/2 := by
      simp only [Finset.sum_apply, integral_finset_sum _ (fun i _ => (hmem i).integrable (by norm_num)), hi]
      simp
      ring
    by_cases he : (n : ℝ)/4 ≤ ε
    · apply le_trans (measure_mono (Set.subset_univ _))
      rw [measure_univ]
      have h : (1 : ℝ) ≤ 16 * (ε + (D : ℝ)^2) / n := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      simpa using ENNReal.ofReal_le_ofReal h
    · refine le_trans (measure_mono ?_) ((meas_ge_le_variance_div_sq hs (c := (n : ℝ)/4) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_))
      · intro ω hω
        change |(∑ i, ((X i ω).val : ℝ)) - n * D / 2| ≤ ε at hω
        change (n : ℝ)/4 ≤ |(∑ i, Y i) ω - _|
        rw [hmean, Finset.sum_apply]
        apply le_trans _ (le_abs_self _)
        dsimp [Y,f]
        linarith [(abs_le.mp hω).1]
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right hv (show 0 ≤ (n : ℝ) by positivity), mul_nonneg hε (sq_nonneg (n : ℝ))]
  · intro n hn
    refine ⟨fun _ x => x, fun _ => HasLaw.id, ?_⟩
    have he : {ω : Fin 2 | (∑ _i : Fin n, (ω.val : ℝ)) = (n : ℝ) * 2 / 2} = {1} := by
      ext ω
      fin_cases ω <;> simp [hn.ne', Ne.symm hn.ne']
    rw [he, uniformOn_univ]
    simp
