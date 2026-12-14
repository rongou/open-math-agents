/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Gaarden (upstream commit 379883db590407b9f8a72bf323e4d553d00c4471).
Proof from @romechenko (PR #256666, commit ab7ddf859a2e92deeae06cc945ddef499cb7f4ee).
Source: https://github.com/lefttosolve2/open-math-agents/blob/ab7ddf859a2e92deeae06cc945ddef499cb7f4ee/proofs/mo-156168.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_156168

/-!
# Equivalence of the negative derivative norm and the square-integrable norm

The proof uses cosine polynomials. Integrate each nonconstant frequency in
the coordinate of larger frequency, with a smooth cutoff in the transverse
coordinate at the reciprocal-frequency scale. A second cutoff in the sine
coordinate gives compactly supported test fields. The cutoff error can be
kept below a fixed fraction of the norm of the polynomial.

The MathOverflow question is by Florian. Smyrlis suggested using a Fourier
basis, and the desk discussion identified the general Nečas estimate. The
proof below establishes the estimate directly on the square using smooth
compactly supported test fields.
-/

open MeasureTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology

namespace OMA.SquareDivergence

open OMA.S_mo_156168

noncomputable section

private abbrev J : Set ℝ := Ioo 0 1
private abbrev μ : Measure ℝ := volume.restrict J
private abbrev μS : Measure E := volume.restrict S

private def coords : E ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
    (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ))

private lemma coords_apply (x : E) : coords x = (x 0, x 1) := rfl

private lemma coords_volume : MeasurePreserving coords (volume : Measure E) volume :=
  (measurePreserving_piFinTwo (fun _ : Fin 2 => (volume : Measure ℝ))).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private lemma coords_preimage : coords ⁻¹' (J ×ˢ J) = S := by
  ext x
  change ((0 < x 0 ∧ x 0 < 1) ∧ (0 < x 1 ∧ x 1 < 1)) ↔
    ∀ i : Fin 2, 0 < x i ∧ x i < 1
  constructor
  · intro h i
    fin_cases i
    · exact h.1
    · exact h.2
  · intro h
    exact ⟨h 0, h 1⟩

private lemma coords_restrict : MeasurePreserving coords μS (μ.prod μ) := by
  have h := coords_volume.restrict_preimage
    ((measurableSet_Ioo : MeasurableSet J).prod (measurableSet_Ioo : MeasurableSet J))
  rw [coords_preimage] at h
  simpa only [Measure.volume_eq_prod, Measure.prod_restrict] using h

private lemma μ_univ : μ univ = 1 := by
  simp [μ, J, Real.volume_Ioo]

private lemma μS_univ : μS univ = 1 := by
  have h := coords_restrict.measure_preimage (s := univ) MeasurableSet.univ
  rw [preimage_univ, Measure.prod_apply MeasurableSet.univ] at h
  rw [h]
  simp

/-! ## Cosine and sine expansions on the interval -/

private def cosine (m : ℤ) (x : ℝ) : ℝ := Real.cos ((m : ℝ) * Real.pi * x)
private def sine (m : ℤ) (x : ℝ) : ℝ := Real.sin ((m : ℝ) * Real.pi * x)

private lemma cosine_contDiff (m : ℤ) : ContDiff ℝ (⊤ : ℕ∞) (cosine m) :=
  Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

private lemma sine_contDiff (m : ℤ) : ContDiff ℝ (⊤ : ℕ∞) (sine m) :=
  Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

private lemma cosine_neg_freq (m : ℤ) : cosine (-m) = cosine m := by
  funext x
  simp [cosine, neg_mul]

private lemma cosine_zero : cosine 0 = fun _ => 1 := by
  funext x
  simp [cosine]

private lemma sine_zero (m : ℤ) : sine m 0 = 0 := by simp [sine]

private lemma sine_one (m : ℤ) : sine m 1 = 0 := by
  simpa [sine, mul_comm] using Real.sin_int_mul_pi m

private lemma deriv_sine (m : ℤ) (x : ℝ) :
    HasDerivAt (sine m) ((m : ℝ) * Real.pi * cosine m x) x := by
  let k : ℝ := (m : ℝ) * Real.pi
  change HasDerivAt (fun y => Real.sin (k * y)) (k * Real.cos (k * x)) x
  rw [mul_comm k]
  simpa only [Function.comp_def, id_eq, mul_one] using
    (Real.hasDerivAt_sin (k * x)).comp x ((hasDerivAt_id x).const_mul k)

private lemma deriv_cosine (m : ℤ) (x : ℝ) :
    HasDerivAt (cosine m) (-((m : ℝ) * Real.pi) * sine m x) x := by
  let k : ℝ := (m : ℝ) * Real.pi
  change HasDerivAt (fun y => Real.cos (k * y)) (-k * Real.sin (k * x)) x
  rw [neg_mul, ← mul_neg, mul_comm k]
  simpa only [Function.comp_def, id_eq, mul_one] using
    (Real.hasDerivAt_cos (k * x)).comp x ((hasDerivAt_id x).const_mul k)

private lemma int_cosine (m : ℤ) : ∫ x, cosine m x ∂μ = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · simp [hm, cosine_zero]
  have hd : (m : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero
  have hi : (∫ x in (0 : ℝ)..1, cosine m x) =
      sine m 1 / ((m : ℝ) * Real.pi) - sine m 0 / ((m : ℝ) * Real.pi) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => sine m x / ((m : ℝ) * Real.pi))
    · intro x hx
      simpa only [mul_div_cancel_left₀ _ hd] using
        (deriv_sine m x).div_const ((m : ℝ) * Real.pi)
    · exact (cosine_contDiff m).continuous.intervalIntegrable _ _
  rw [intervalIntegral.integral_of_le zero_le_one] at hi
  simpa [hm, μ, J, sine_zero, sine_one, integral_Ioc_eq_integral_Ioo] using hi

private lemma cosine_prod (m n : ℤ) (x : ℝ) :
    cosine m x * cosine n x = (cosine (m+n) x + cosine (m-n) x) / 2 := by
  unfold cosine
  push_cast
  rw [show ((m : ℝ) + n) * Real.pi * x =
      (m : ℝ) * Real.pi * x + (n : ℝ) * Real.pi * x by ring,
    show ((m : ℝ) - n) * Real.pi * x =
      (m : ℝ) * Real.pi * x - (n : ℝ) * Real.pi * x by ring,
    Real.cos_add, Real.cos_sub]
  ring

private lemma sine_prod (m n : ℤ) (x : ℝ) :
    sine m x * sine n x = (cosine (m-n) x - cosine (m+n) x) / 2 := by
  unfold sine cosine
  push_cast
  rw [show ((m : ℝ) + n) * Real.pi * x =
      (m : ℝ) * Real.pi * x + (n : ℝ) * Real.pi * x by ring,
    show ((m : ℝ) - n) * Real.pi * x =
      (m : ℝ) * Real.pi * x - (n : ℝ) * Real.pi * x by ring,
    Real.cos_add, Real.cos_sub]
  ring

private lemma μ_finite : IsFiniteMeasure μ := by
  constructor
  rw [μ_univ]
  exact ENNReal.one_lt_top

private lemma cosine_int (m : ℤ) : Integrable (cosine m) μ := by
  let _ := μ_finite
  apply Integrable.of_bound (cosine_contDiff m).continuous.aestronglyMeasurable 1
  filter_upwards [] with x
  exact Real.abs_cos_le_one ((m : ℝ) * Real.pi * x)

private def mass (n : ℕ) : ℝ := if n = 0 then 1 else 1 / 2

private lemma mass_bounds (n : ℕ) : (1 / 2 : ℝ) ≤ mass n ∧ mass n ≤ 1 := by
  unfold mass
  split_ifs <;> norm_num

private lemma orth_cos (m n : ℕ) : ∫ x, cosine m x * cosine n x ∂μ =
    if m = n then mass m else 0 := by
  simp_rw [cosine_prod]
  rw [integral_div, integral_add (cosine_int _) (cosine_int _), int_cosine, int_cosine]
  have hsum : ((m : ℤ) + n = 0) ↔ m = 0 ∧ n = 0 := by omega
  have hdif : ((m : ℤ) - n = 0) ↔ m = n := by omega
  simp only [hsum, hdif]
  by_cases he : m = n
  · subst n
    by_cases hz : m = 0 <;> simp [mass, hz]
  · have hz : ¬ (m = 0 ∧ n = 0) := fun h => he (h.1.trans h.2.symm)
    simp [he, hz]

private lemma orth_sin (m n : ℕ) : ∫ x, sine m x * sine n x ∂μ =
    if m = n ∧ 0 < m then 1 / 2 else 0 := by
  simp_rw [sine_prod]
  rw [integral_div, integral_sub (cosine_int _) (cosine_int _), int_cosine, int_cosine]
  have hsum : ((m : ℤ) + n = 0) ↔ m = 0 ∧ n = 0 := by omega
  have hdif : ((m : ℤ) - n = 0) ↔ m = n := by omega
  simp only [hsum, hdif]
  by_cases he : m = n
  · subst n
    by_cases hz : m = 0
    · simp [hz]
    · have hm : 0 < m := Nat.pos_of_ne_zero hz
      simp [hm, hz]
  · have hz : ¬ (m = 0 ∧ n = 0) := fun h => he (h.1.trans h.2.symm)
    simp [he, hz]

/-! ## The upper bound from Cauchy–Schwarz -/

private abbrev Q : Set E := {x | ∀ i : Fin 2, x i ∈ Icc (0 : ℝ) 1}

private lemma S_in_Q : S ⊆ Q := by
  intro x hx
  exact fun i => ⟨(hx i).1.le, (hx i).2.le⟩

private lemma Q_compact : IsCompact Q := by
  have hc : IsCompact (Icc (0 : Fin 2 → ℝ) 1) := isCompact_Icc
  convert hc.image (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)) using 1
  ext x
  constructor
  · intro hx
    exact ⟨WithLp.ofLp x, ⟨fun i => (hx i).1, fun i => (hx i).2⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨hy.1 i, hy.2 i⟩

private lemma cont_memLp (f : E → ℝ) (hf : Continuous f) : MemLp f 2 μS :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    ((hf.pow 2).continuousOn.integrableOn_compact Q_compact |>.mono_set S_in_Q)

private lemma lp_norm_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 ν) : ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp [hx, pow_two]

private lemma norm_eq_l2Norm {f : E → ℝ} (hf : MemLp f 2 μS) :
    ‖hf.toLp f‖ = l2Norm f := by
  rw [l2Norm, ← lp_norm_sq hf, Real.sqrt_sq (norm_nonneg _)]

private lemma scalar_pairing {f g : E → ℝ} (hf : MemLp f 2 μS) (hg : MemLp g 2 μS) :
    |∫ x, f x * g x ∂μS| ≤ l2Norm f * l2Norm g := by
  rw [← norm_eq_l2Norm hf, ← norm_eq_l2Norm hg]
  have hi : inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μS := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    simp [hx, hy, mul_comm]
  rw [← hi, ← Real.norm_eq_abs]
  exact norm_inner_le_norm _ _

private lemma continuous_partial {φ : E → E} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (i : Fin 2) :
    Continuous (partialDeriv φ i) :=
  (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

private lemma div_cont {φ : E → E} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : Continuous (div φ) := by
  exact continuous_finsetSum _ fun i _ =>
    (PiLp.continuous_apply 2 _ i).comp (continuous_partial hφ i)

private lemma div_sq_le (φ : E → E) (x : E) :
    div φ x ^ 2 ≤ 2 * (‖φ x‖ ^ 2 + ∑ i, ‖partialDeriv φ i x‖ ^ 2) := by
  rw [div, Fin.sum_univ_two, Fin.sum_univ_two]
  rw [EuclideanSpace.real_norm_sq_eq (partialDeriv φ 0 x),
    EuclideanSpace.real_norm_sq_eq (partialDeriv φ 1 x),
    Fin.sum_univ_two, Fin.sum_univ_two]
  nlinarith [sq_nonneg (partialDeriv φ 0 x 0 - partialDeriv φ 1 x 1),
    sq_nonneg (partialDeriv φ 0 x 1), sq_nonneg (partialDeriv φ 1 x 0), sq_nonneg ‖φ x‖]

private lemma div_norm_le {φ : E → E} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    l2Norm (div φ) ≤ Real.sqrt 2 * h1Norm φ := by
  unfold l2Norm h1Norm
  rw [← Real.sqrt_mul zero_le_two, ← integral_const_mul]
  apply Real.sqrt_le_sqrt
  apply integral_mono
  · exact (cont_memLp _ (div_cont hφ)).integrable_sq
  · refine (continuous_const.mul (hφ.continuous.norm.pow 2 |>.add
        (continuous_finsetSum _ fun i _ => (continuous_partial hφ i).norm.pow 2))).continuousOn
          |>.integrableOn_compact Q_compact |>.mono_set S_in_Q
  · exact div_sq_le φ

private lemma zero_testField : (fun _ : E => (0 : E)) ∈ testFields := by
  refine ⟨contDiff_const, ?_, ?_⟩
  · exact HasCompactSupport.zero
  · change tsupport (0 : E → E) ⊆ S
    simp

private lemma zero_pairing (v : E → ℝ) :
    (0 : ℝ) ∈ {t | ∃ φ ∈ testFields, h1Norm φ ≤ 1 ∧ t = -∫ x in S, v x * div φ x} := by
  refine ⟨fun _ => 0, zero_testField, ?_, ?_⟩
  · simp [h1Norm, partialDeriv]
  · simp [div, partialDeriv]

private lemma pairing_le {v : E → ℝ} (hv : MemLp v 2 μS) (t : ℝ) :
    t ∈ {t | ∃ φ ∈ testFields, h1Norm φ ≤ 1 ∧ t = -∫ x in S, v x * div φ x} →
      t ≤ Real.sqrt 2 * l2Norm v := by
  rintro ⟨φ, hφ, hn, rfl⟩
  calc
    -(∫ x in S, v x * div φ x) ≤ |∫ x in S, v x * div φ x| := neg_le_abs _
    _ ≤ l2Norm v * l2Norm (div φ) := scalar_pairing hv (cont_memLp _ (div_cont hφ.1))
    _ ≤ l2Norm v * (Real.sqrt 2 * h1Norm φ) :=
      mul_le_mul_of_nonneg_left (div_norm_le hφ.1) (Real.sqrt_nonneg _)
    _ = (Real.sqrt 2 * l2Norm v) * h1Norm φ := by ring
    _ ≤ Real.sqrt 2 * l2Norm v := mul_le_of_le_one_right
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hn

private lemma pairing_bdd {v : E → ℝ} (hv : MemLp v 2 μS) :
    BddAbove {t | ∃ φ ∈ testFields, h1Norm φ ≤ 1 ∧ t = -∫ x in S, v x * div φ x} :=
  ⟨_, pairing_le hv⟩

private lemma negNorm_upper {v : E → ℝ} (hv : MemLp v 2 μS) :
    negNorm v ≤ Real.sqrt 2 * l2Norm v := by
  exact csSup_le ⟨0, zero_pairing v⟩ (pairing_le hv)

private lemma cont_int_1 {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.continuousOn.integrableOn_compact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    |>.mono_set Ioo_subset_Icc_self

private lemma cont_int_2 {f : E → ℝ} (hf : Continuous f) : Integrable f μS :=
  hf.continuousOn.integrableOn_compact Q_compact |>.mono_set S_in_Q

private lemma scalar_energy_nonneg {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (f : α → ℝ) : 0 ≤ ∫ x, f x ^ 2 ∂ν :=
  integral_nonneg fun x => sq_nonneg (f x)

private lemma Q_eval_cont (i : Fin 2) : Continuous (fun x : E => x i) :=
  PiLp.continuous_apply 2 _ i

private lemma tensor_int (f g : ℝ → ℝ) :
    ∫ x, f (x 0) * g (x 1) ∂μS = (∫ t, f t ∂μ) * (∫ t, g t ∂μ) := by
  rw [← integral_prod_mul]
  exact coords_restrict.integral_comp' (fun p => f p.1 * g p.2)

private lemma reflected_tensor_int (f g : ℝ → ℝ) :
    ∫ x, f (x 1) * g (x 0) ∂μS = (∫ t, f t ∂μ) * (∫ t, g t ∂μ) := by
  simp_rw [mul_comm (f _), tensor_int]
  exact mul_comm _ _

private lemma integral_sum_sq {α ι : Type*} [MeasurableSpace α] {ν : Measure α}
    (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun x => f i x * f j x) ν) :
    ∫ x, (∑ i ∈ s, f i x) ^ 2 ∂ν =
      ∑ i ∈ s, ∑ j ∈ s, ∫ x, f i x * f j x ∂ν := by
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum s (fun i hi => integrable_finsetSum s fun j hj => hf i hi j hj)]
  exact Finset.sum_congr rfl fun i hi => integral_finsetSum s fun j hj => hf i hi j hj

private lemma orth_energy {α ι : Type*} [MeasurableSpace α] {ν : Measure α}
    (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun x => f i x * f j x) ν)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∫ x, f i x * f j x ∂ν = 0) :
    ∫ x, (∑ i ∈ s, f i x) ^ 2 ∂ν = ∑ i ∈ s, ∫ x, f i x ^ 2 ∂ν := by
  classical
  rw [integral_sum_sq s f hf]
  refine Finset.sum_congr rfl fun i hi => ?_
  simpa only [pow_two] using Finset.sum_eq_single_of_mem i hi
    (fun j hj hji => ho i hi j hj hji.symm)

private lemma freq_energy (s : Finset ℕ) (b : ℕ → ℝ → ℝ) (a m : ℕ → ℝ)
    (hb : ∀ i, Continuous (b i))
    (ho : ∀ i j, ∫ x, b i x * b j x ∂μ = if i = j then m i else 0) :
    ∫ x, (∑ i ∈ s, a i * b i x) ^ 2 ∂μ = ∑ i ∈ s, a i ^ 2 * m i := by
  have hpair (i j : ℕ) : (∫ x, (a i * b i x) * (a j * b j x) ∂μ) =
      a i * a j * (if i = j then m i else 0) := by
    simp_rw [show ∀ x, (a i * b i x) * (a j * b j x) =
      (a i * a j) * (b i x * b j x) by intro x; ring, integral_const_mul, ho]
  rw [orth_energy s (fun i x => a i * b i x)
    (fun i _ j _ => cont_int_1 ((continuous_const.mul (hb i)).mul (continuous_const.mul (hb j))))
    (fun i _ j _ hij => by rw [hpair, if_neg hij, mul_zero])]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [pow_two, hpair, if_true]

private def sineMass (m : ℕ) : ℝ := if 0 < m then 1 / 2 else 0

private lemma orth_sineMass (m n : ℕ) :
    (∫ x, sine m x * sine n x ∂μ) = if m = n then sineMass m else 0 := by
  rw [orth_sin]
  by_cases h : m = n <;> simp [h, sineMass]

private def polynomial (s : Finset ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ s, a n * cosine n x

private lemma polynomial_contDiff (s : Finset ℕ) (a : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (polynomial s a) :=
  ContDiff.sum fun n _ => contDiff_const.mul (cosine_contDiff n)

private lemma polynomial_energy (s : Finset ℕ) (a : ℕ → ℝ) :
    ∫ x, polynomial s a x ^ 2 ∂μ = ∑ n ∈ s, a n ^ 2 * mass n :=
  freq_energy s (fun n => cosine n) a mass (fun n => (cosine_contDiff n).continuous) orth_cos

private lemma polynomial_sq_le (s : Finset ℕ) (a : ℕ → ℝ) (x : ℝ) :
    polynomial s a x ^ 2 ≤ 2 * s.card * (∫ t, polynomial s a t ^ 2 ∂μ) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s a (fun n => cosine n x)
  have hc : ∑ n ∈ s, cosine n x ^ 2 ≤ (s.card : ℝ) := by
    calc
      _ ≤ ∑ _n ∈ s, (1 : ℝ) := Finset.sum_le_sum fun n _ => by
        have ha := Real.abs_cos_le_one ((n : ℤ) * Real.pi * x)
        simpa [cosine, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
      _ = _ := by simp
  have ha : ∑ n ∈ s, a n ^ 2 ≤ 2 * (∫ t, polynomial s a t ^ 2 ∂μ) := by
    rw [polynomial_energy, Finset.mul_sum]
    exact Finset.sum_le_sum fun n _ => by
      have hb := mul_le_mul_of_nonneg_left (mass_bounds n).1 (sq_nonneg (a n))
      linarith
  change (∑ n ∈ s, a n * cosine n x) ^ 2 ≤ _
  exact h.trans (by
    calc
      _ ≤ (∑ n ∈ s, a n ^ 2) * s.card :=
        mul_le_mul_of_nonneg_left hc (Finset.sum_nonneg fun n _ => sq_nonneg (a n))
      _ ≤ (2 * (∫ t, polynomial s a t ^ 2 ∂μ)) * s.card :=
        mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)
      _ = _ := by ring)

private lemma polynomial_deriv (s : Finset ℕ) (a : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (polynomial s a)
      (∑ n ∈ s, (-((n : ℝ) * Real.pi) * a n) * sine n x) x := by
  unfold polynomial
  apply HasDerivAt.fun_sum
  intro n hn
  have h := (deriv_cosine (n : ℤ) x).const_mul (a n)
  have he : a n * (-((((n : ℕ) : ℤ) : ℝ) * Real.pi) * sine n x) =
      (-((n : ℝ) * Real.pi) * a n) * sine n x := by push_cast; ring
  rw [he] at h
  exact h

private lemma polynomial_deriv_energy (N : ℕ) (s : Finset ℕ) (a : ℕ → ℝ)
    (hs : ∀ n ∈ s, n ≤ N) :
    ∫ x, deriv (polynomial s a) x ^ 2 ∂μ ≤
      (Real.pi * N) ^ 2 * (∫ x, polynomial s a x ^ 2 ∂μ) := by
  simp_rw [(polynomial_deriv s a _).deriv]
  rw [freq_energy s (fun n => sine n) (fun n => -((n : ℝ) * Real.pi) * a n)
      sineMass (fun n => (sine_contDiff n).continuous) orth_sineMass,
    polynomial_energy, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  have hnm : (n : ℝ) * Real.pi ≤ Real.pi * N := by
    rw [mul_comm Real.pi]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs n hn) Real.pi_pos.le
  have hm : sineMass n ≤ mass n := by
    by_cases h : n = 0
    · simp [sineMass, mass, h]
    · simp [sineMass, mass, h, Nat.pos_of_ne_zero h]
  have hmn : 0 ≤ sineMass n := by unfold sineMass; split_ifs <;> norm_num
  have hp := pow_le_pow_left₀ (show 0 ≤ (n : ℝ) * Real.pi by positivity) hnm 2
  rw [mul_pow, neg_sq]
  rw [mul_assoc]
  exact mul_le_mul hp (mul_le_mul_of_nonneg_left hm (sq_nonneg (a n)))
    (mul_nonneg (sq_nonneg _) hmn) (sq_nonneg _)


/-! ## Smooth cutoffs and the boundary-layer estimate -/

private def cutoff (δ x : ℝ) : ℝ :=
  Real.smoothTransition (x / δ - 1) * Real.smoothTransition ((1 - x) / δ - 1)

private lemma cutoff_contDiff (δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cutoff δ) := by
  unfold cutoff
  exact (Real.smoothTransition.contDiff.comp
    ((contDiff_id.div_const δ).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp
        (((contDiff_const.sub contDiff_id).div_const δ).sub contDiff_const))

private lemma cutoff_bounds (δ x : ℝ) : 0 ≤ cutoff δ x ∧ cutoff δ x ≤ 1 := by
  unfold cutoff
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

private lemma cutoff_zero_left {δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ δ) : cutoff δ x = 0 := by
  unfold cutoff
  rw [Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr ((div_le_one hδ).mpr hx)), zero_mul]

private lemma cutoff_zero_right {δ x : ℝ} (hδ : 0 < δ) (hx : 1 - δ ≤ x) : cutoff δ x = 0 := by
  unfold cutoff
  have h : (1 - x) / δ - 1 ≤ 0 :=
    sub_nonpos.mpr ((div_le_one hδ).mpr (by linarith))
  rw [Real.smoothTransition.zero_of_nonpos h, mul_zero]

private lemma cutoff_one {δ x : ℝ} (hδ : 0 < δ) (hlo : 2 * δ ≤ x) (hhi : x ≤ 1 - 2 * δ) :
    cutoff δ x = 1 := by
  unfold cutoff
  rw [Real.smoothTransition.one_of_one_le ((le_sub_iff_add_le).2 ((le_div_iff₀ hδ).2 (by linarith))),
    Real.smoothTransition.one_of_one_le ((le_sub_iff_add_le).2 ((le_div_iff₀ hδ).2 (by linarith))),
    one_mul]

private lemma cutoff_deriv_zero {δ x : ℝ} (hδ : 0 < δ)
    (hlo : 2 * δ < x) (hhi : x < 1 - 2 * δ) : deriv (cutoff δ) x = 0 := by
  have h : cutoff δ =ᶠ[𝓝 x] fun _ => 1 := by
    apply eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨hlo, hhi⟩)
    intro y hy
    exact cutoff_one hδ hy.1.le hy.2.le
  rw [h.deriv_eq, deriv_const]

private lemma transition_deriv_bound :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ B := by
  have hc : Continuous (fun x : ℝ => |deriv Real.smoothTransition x|) :=
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)).abs
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image hc.continuousOn
  refine ⟨max 1 B, le_max_left _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hB ⟨x, hx, rfl⟩).trans (le_max_right _ _)
  have hz : deriv Real.smoothTransition x = 0 := by
    by_cases h : x < 0
    · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 :=
        eventuallyEq_of_mem (Iio_mem_nhds h) fun y hy =>
          Real.smoothTransition.zero_of_nonpos (mem_Iio.mp hy).le
      rw [he.deriv_eq, deriv_const]
    · have h' : 1 < x := lt_of_not_ge fun hu => hx ⟨le_of_not_gt h, hu⟩
      have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 :=
        eventuallyEq_of_mem (Ioi_mem_nhds h') fun y hy =>
          Real.smoothTransition.one_of_one_le (mem_Ioi.mp hy).le
      rw [he.deriv_eq, deriv_const]
  rw [hz, abs_zero]
  exact zero_le_one.trans (le_max_left _ _)

private lemma cutoff_deriv_formula (δ x : ℝ) :
    deriv (cutoff δ) x =
      deriv Real.smoothTransition (x / δ - 1) * δ⁻¹ *
        Real.smoothTransition ((1 - x) / δ - 1) +
      Real.smoothTransition (x / δ - 1) *
        (deriv Real.smoothTransition ((1 - x) / δ - 1) * (-δ⁻¹)) := by
  have ha : HasDerivAt (fun x : ℝ => x / δ - 1) δ⁻¹ x := by
    simpa using ((hasDerivAt_id x).div_const δ).sub_const 1
  have hb : HasDerivAt (fun x : ℝ => (1 - x) / δ - 1) (-δ⁻¹) x := by
    simpa [div_eq_mul_inv] using (((hasDerivAt_id x).const_sub 1).div_const δ).sub_const 1
  have hd (y : ℝ) : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition y) y :=
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) y).hasDerivAt
  exact (((hd _).comp x ha).mul ((hd _).comp x hb)).deriv

private lemma cutoff_deriv_bound (B : ℝ) (hB : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ B)
    {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : |deriv (cutoff δ) x| ≤ (2 * B) / δ := by
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  rw [cutoff_deriv_formula]
  apply (abs_add_le _ _).trans
  simp only [abs_mul, abs_neg, abs_inv, abs_of_pos hδ,
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  calc
    _ ≤ B * δ⁻¹ * 1 + 1 * (B * δ⁻¹) := by
      gcongr <;> first | apply Real.smoothTransition.le_one | apply hB | apply Real.smoothTransition.nonneg _
    _ = _ := by ring

private lemma layer_measure (δ : ℝ) (hδ : 0 < δ) :
    (μ (Iio (2 * δ) ∪ Ioi (1 - 2 * δ))).toReal ≤ 4 * δ := by
  let A : Set ℝ := Iio (2 * δ) ∪ Ioi (1 - 2 * δ)
  have hA : MeasurableSet A := measurableSet_Iio.union measurableSet_Ioi
  have hs : A ∩ J ⊆ Ioo 0 (2 * δ) ∪ Ioo (1 - 2 * δ) 1 := by
    rintro x ⟨hx | hx, hj⟩
    · exact Or.inl ⟨hj.1, hx⟩
    · exact Or.inr ⟨hx, hj.2⟩
  have h := (measure_mono (μ := (volume : Measure ℝ)) hs).trans
    (measure_union_le (μ := (volume : Measure ℝ)) (Ioo 0 (2 * δ)) (Ioo (1 - 2 * δ) 1))
  rw [← Measure.restrict_apply hA, Real.volume_Ioo, Real.volume_Ioo] at h
  rw [sub_zero, show (1 : ℝ) - (1 - 2 * δ) = 2 * δ by ring, ← ENNReal.ofReal_add
    (by positivity) (by positivity), ← two_mul] at h
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [show (2 : ℝ) * (2 * δ) = 4 * δ by ring, ENNReal.toReal_ofReal (by positivity)] at hr
  exact hr

private lemma cutoff_error (δ : ℝ) (hδ : 0 < δ) (s : Finset ℕ) (a : ℕ → ℝ) :
    ∫ x, ((cutoff δ x - 1) * polynomial s a x) ^ 2 ∂μ ≤
      (8 * δ * s.card) * (∫ x, polynomial s a x ^ 2 ∂μ) := by
  let A : Set ℝ := Iio (2 * δ) ∪ Ioi (1 - 2 * δ)
  let K := 2 * (s.card : ℝ) * (∫ x, polynomial s a x ^ 2 ∂μ)
  let _ := μ_finite
  have hA : MeasurableSet A := measurableSet_Iio.union measurableSet_Ioi
  have hK : 0 ≤ K := mul_nonneg (by positivity) (scalar_energy_nonneg _)
  calc
    _ ≤ ∫ x, A.indicator (fun _ => K) x ∂μ := by
      apply integral_mono
      · exact cont_int_1 ((((cutoff_contDiff δ).continuous.sub continuous_const).mul
          (polynomial_contDiff s a).continuous).pow 2)
      · exact (integrable_const K).indicator hA
      · intro x
        by_cases hx : x ∈ A
        · rw [indicator_of_mem hx]
          have hc : (cutoff δ x - 1) ^ 2 ≤ 1 := by
            nlinarith [(cutoff_bounds δ x).1, (cutoff_bounds δ x).2,
              mul_nonneg (cutoff_bounds δ x).1 (sub_nonneg.mpr (cutoff_bounds δ x).2)]
          change ((cutoff δ x - 1) * polynomial s a x) ^ 2 ≤ K
          rw [mul_pow]
          exact (mul_le_of_le_one_left (sq_nonneg _) hc).trans (polynomial_sq_le s a x)
        · have hl : 2 * δ ≤ x := le_of_not_gt fun h => hx (Or.inl h)
          have hu : x ≤ 1 - 2 * δ := le_of_not_gt fun h => hx (Or.inr h)
          simp [indicator_of_notMem hx, cutoff_one hδ hl hu]
    _ = (μ A).toReal * K := by
      rw [integral_indicator hA, integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
    _ ≤ (4 * δ) * K := mul_le_mul_of_nonneg_right (layer_measure δ hδ) hK
    _ = _ := by unfold K; ring

private def tensorSeries (i : Fin 2) (s : Finset ℕ) (b g : ℕ → ℝ → ℝ) (x : E) : ℝ :=
  ∑ m ∈ s, b m (x i) * g m (x (1 - i))

private lemma tensorSeries_cont (i : Fin 2) (s : Finset ℕ) (b g : ℕ → ℝ → ℝ)
    (hb : ∀ m, Continuous (b m)) (hg : ∀ m, Continuous (g m)) :
    Continuous (tensorSeries i s b g) :=
  continuous_finsetSum _ fun m _ => ((hb m).comp (Q_eval_cont i)).mul
    ((hg m).comp (Q_eval_cont (1 - i)))

private lemma tensor_int_dir (i : Fin 2) (f g : ℝ → ℝ) :
    ∫ x, f (x i) * g (x (1 - i)) ∂μS = (∫ t, f t ∂μ) * (∫ t, g t ∂μ) := by
  fin_cases i
  · exact tensor_int f g
  · exact reflected_tensor_int f g

private lemma tensorEnergy (i : Fin 2) (s : Finset ℕ) (b g : ℕ → ℝ → ℝ) (w : ℕ → ℝ)
    (hb : ∀ m, Continuous (b m)) (hg : ∀ m, Continuous (g m))
    (ho : ∀ m n, (∫ t, b m t * b n t ∂μ) = if m = n then w m else 0) :
    ∫ x, tensorSeries i s b g x ^ 2 ∂μS = ∑ m ∈ s, w m * (∫ t, g m t ^ 2 ∂μ) := by
  have hpair (m n : ℕ) :
      (∫ x, (b m (x i) * g m (x (1 - i))) * (b n (x i) * g n (x (1 - i))) ∂μS) =
        (if m = n then w m else 0) * (∫ t, g m t * g n t ∂μ) := by
    simp_rw [mul_mul_mul_comm (b m _)]
    rw [tensor_int_dir i (fun t => b m t * b n t) (fun t => g m t * g n t), ho]
  unfold tensorSeries
  rw [orth_energy (ν := μS) s (fun m x => b m (x i) * g m (x (1 - i))) ?_
    (fun m _ n _ hmn => by rw [hpair, if_neg hmn, zero_mul])]
  · refine Finset.sum_congr rfl fun m _ => ?_
    simp only [pow_two, hpair, if_true]
  · intro m _ n _
    exact cont_int_2 ((((hb m).comp (Q_eval_cont i)).mul ((hg m).comp (Q_eval_cont (1-i)))).mul
      (((hb n).comp (Q_eval_cont i)).mul ((hg n).comp (Q_eval_cont (1-i)))))

private lemma tensor_sub (i : Fin 2) (s : Finset ℕ) (b g h : ℕ → ℝ → ℝ) :
    (fun x => tensorSeries i s b g x - tensorSeries i s b h x) =
      tensorSeries i s b (fun m y => g m y - h m y) := by
  funext x
  simp only [tensorSeries, ← Finset.sum_sub_distrib, mul_sub]

private lemma S_measurable : MeasurableSet S := by
  rw [← coords_preimage]
  exact ((measurableSet_Ioo : MeasurableSet J).prod (measurableSet_Ioo : MeasurableSet J)).preimage
    coords.measurable

private lemma μS_finite : IsFiniteMeasure μS := ⟨by rw [μS_univ]; exact ENNReal.one_lt_top⟩

private lemma real_integral_const (a : ℝ) : ∫ _x : E, a ∂μS = a := by
  rw [integral_const, Measure.real, μS_univ, ENNReal.toReal_one, one_smul]

private lemma energy_le_const {f : E → ℝ} (hf : MemLp f 2 μS) {K : ℝ}
    (h : ∀ x ∈ S, f x ^ 2 ≤ K) : ∫ x, f x ^ 2 ∂μS ≤ K := by
  let _ := μS_finite
  rw [← real_integral_const K]
  apply integral_mono_ae hf.integrable_sq (integrable_const K)
  filter_upwards [self_mem_ae_restrict S_measurable] with x hx
  exact h x hx

private lemma l2Norm_le_of_bound {f : E → ℝ} (hf : MemLp f 2 μS) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x ∈ S, |f x| ≤ K) : l2Norm f ≤ K := by
  unfold l2Norm
  apply (Real.sqrt_le_iff).2
  exact ⟨hK, energy_le_const hf fun x hx => by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h x hx) 2⟩

private lemma l2Norm_sq {f : E → ℝ} : l2Norm f ^ 2 = ∫ x, f x ^ 2 ∂μS :=
  Real.sq_sqrt (scalar_energy_nonneg _)

private lemma l2Norm_add_le {f g : E → ℝ} (hf : MemLp f 2 μS) (hg : MemLp g 2 μS) :
    l2Norm (fun x => f x + g x) ≤ l2Norm f + l2Norm g := by
  change l2Norm (f + g) ≤ _
  rw [← norm_eq_l2Norm (hf.add hg), ← norm_eq_l2Norm hf, ← norm_eq_l2Norm hg]
  rw [MemLp.toLp_add]
  exact norm_add_le _ _

private lemma l2Norm_sub_le {f g : E → ℝ} (hf : MemLp f 2 μS) (hg : MemLp g 2 μS) :
    l2Norm (fun x => f x - g x) ≤ l2Norm f + l2Norm g := by
  change l2Norm (f - g) ≤ _
  rw [← norm_eq_l2Norm (hf.sub hg), ← norm_eq_l2Norm hf, ← norm_eq_l2Norm hg]
  rw [MemLp.toLp_sub]
  exact norm_sub_le _ _

private lemma l2Norm_const (a : ℝ) : l2Norm (fun _ : E => a) = |a| := by
  rw [l2Norm, real_integral_const, Real.sqrt_sq_eq_abs]

private lemma integral_abs_le_l2Norm {f : E → ℝ} (hf : MemLp f 2 μS) :
    |∫ x, f x ∂μS| ≤ l2Norm f := by
  have h := scalar_pairing hf (cont_memLp (fun _ : E => (1 : ℝ)) continuous_const)
  simpa only [mul_one, l2Norm_const, abs_one] using h


/-! ## Density of tensor cosine polynomials -/

private def atom (p : ℕ × ℕ) : C(↥Q, ℝ) :=
  ⟨fun x => cosine p.1 (x.1 0) * cosine p.2 (x.1 1),
    ((cosine_contDiff _).continuous.comp ((Q_eval_cont 0).comp continuous_subtype_val)).mul
    ((cosine_contDiff _).continuous.comp ((Q_eval_cont 1).comp continuous_subtype_val))⟩

private lemma cosine_natAbs (m : ℤ) : cosine (m.natAbs : ℤ) = cosine m := by
  by_cases h : 0 ≤ m
  · rw [Int.natAbs_of_nonneg h]
  · rw [show (m.natAbs : ℤ) = -m by omega, cosine_neg_freq]

private abbrev atomSpan : Submodule ℝ C(↥Q, ℝ) := Submodule.span ℝ (range atom)

private lemma atom_mem (p : ℕ × ℕ) : atom p ∈ atomSpan :=
  Submodule.subset_span (mem_range_self _)

private lemma atom_mul_mem (p q : ℕ × ℕ) : atom p * atom q ∈ atomSpan := by
  let a : ℤ := (p.1 : ℤ) + q.1
  let b : ℤ := (p.1 : ℤ) - q.1
  let c : ℤ := (p.2 : ℤ) + q.2
  let d : ℤ := (p.2 : ℤ) - q.2
  have he : atom p * atom q =
      (1 / 4 : ℝ) • (atom (a.natAbs, c.natAbs) + atom (a.natAbs, d.natAbs) +
        atom (b.natAbs, c.natAbs) + atom (b.natAbs, d.natAbs)) := by
    ext x
    change cosine p.1 (x.1 0) * cosine p.2 (x.1 1) *
        (cosine q.1 (x.1 0) * cosine q.2 (x.1 1)) =
      (1 / 4 : ℝ) * (cosine a.natAbs (x.1 0) * cosine c.natAbs (x.1 1) +
        cosine a.natAbs (x.1 0) * cosine d.natAbs (x.1 1) +
        cosine b.natAbs (x.1 0) * cosine c.natAbs (x.1 1) +
        cosine b.natAbs (x.1 0) * cosine d.natAbs (x.1 1))
    simp only [cosine_natAbs]
    rw [mul_mul_mul_comm, cosine_prod, cosine_prod]
    dsimp only [a, b, c, d]
    ring
  rw [he]
  exact atomSpan.smul_mem _ (atomSpan.add_mem
    (atomSpan.add_mem (atomSpan.add_mem (atom_mem _) (atom_mem _)) (atom_mem _))
    (atom_mem _))

private def atomAlgebra : Subalgebra ℝ C(↥Q, ℝ) :=
  { atomSpan with
    mul_mem' := by
      intro f g hf hg
      refine Submodule.span_induction₂ (p := fun f g _ _ => f * g ∈ atomSpan) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hg
      · rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
        exact atom_mul_mem p q
      · intro g hg
        simpa only [zero_mul] using atomSpan.zero_mem
      · intro f hf
        simpa only [mul_zero] using atomSpan.zero_mem
      · intro f g h hf hg hh h₁ h₂
        rw [add_mul]
        exact atomSpan.add_mem h₁ h₂
      · intro f g h hf hg hh h₁ h₂
        rw [mul_add]
        exact atomSpan.add_mem h₁ h₂
      · intro r f g hf hg h
        rw [smul_mul_assoc]
        exact atomSpan.smul_mem r h
      · intro r f g hf hg h
        rw [mul_smul_comm]
        exact atomSpan.smul_mem r h
    algebraMap_mem' := by
      intro r
      have h : algebraMap ℝ C(↥Q, ℝ) r = r • atom (0, 0) := by
        ext x
        simp [atom, cosine]
      rw [h]
      exact atomSpan.smul_mem _ (atom_mem _) }

private lemma cosine_injOn : InjOn (cosine 1) (Icc (0 : ℝ) 1) := by
  intro x hx y hy h
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Real.pi * t ∈ Icc 0 Real.pi :=
    ⟨mul_nonneg Real.pi_pos.le ht.1, (mul_le_mul_of_nonneg_left ht.2 Real.pi_pos.le).trans_eq (mul_one _)⟩
  simp only [cosine, Int.cast_one, one_mul] at h
  exact mul_left_cancel₀ Real.pi_ne_zero (Real.strictAntiOn_cos.injOn (hm x hx) (hm y hy) h)

private lemma atom_separates : atomAlgebra.SeparatesPoints := by
  intro x y hxy
  have he : x.1 0 ≠ y.1 0 ∨ x.1 1 ≠ y.1 1 := by
    by_contra h
    push Not at h
    apply hxy
    apply Subtype.ext
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  obtain h | h := he
  · refine ⟨atom (1, 0), ⟨atom (1, 0), atom_mem _, rfl⟩, ?_⟩
    have hc := fun he => h (cosine_injOn (x.2 0) (y.2 0) he)
    simpa [atom, cosine_zero] using hc
  · refine ⟨atom (0, 1), ⟨atom (0, 1), atom_mem _, rfl⟩, ?_⟩
    have hc := fun he => h (cosine_injOn (x.2 1) (y.2 1) he)
    simpa [atom, cosine_zero] using hc

private def squarePoly (N : ℕ) (a : ℕ × ℕ → ℝ) (x : E) : ℝ :=
  ∑ p ∈ (Finset.range (N + 1)).product (Finset.range (N + 1)),
    a p * (cosine p.1 (x 0) * cosine p.2 (x 1))

private lemma squarePoly_cont (N : ℕ) (a : ℕ × ℕ → ℝ) : Continuous (squarePoly N a) :=
  continuous_finsetSum _ fun _p _ => continuous_const.mul
    (((cosine_contDiff _).continuous.comp (Q_eval_cont 0)).mul
      ((cosine_contDiff _).continuous.comp (Q_eval_cont 1)))

private lemma atom_rect {g : C(↥Q, ℝ)} (hg : g ∈ atomAlgebra) :
    ∃ N a, ∀ x : ↥Q, g x = squarePoly N a x.1 := by
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (show g ∈ atomSpan from hg)
  let N := a.support.sup (fun p => max p.1 p.2)
  refine ⟨N, a, fun x => ?_⟩
  have hs : a.support ⊆ (Finset.range (N + 1)).product (Finset.range (N + 1)) := by
    intro p hp
    have hh : max p.1 p.2 ≤ N := Finset.le_sup (f := fun p : ℕ × ℕ => max p.1 p.2) hp
    exact Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le ((le_max_left _ _).trans hh)),
      Finset.mem_range.2 (Nat.lt_succ_of_le ((le_max_right _ _).trans hh))⟩
  rw [← ha]
  simp only [Finsupp.sum, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, atom, squarePoly]
  apply Finset.sum_subset hs
  intro p _ hp
  simp [Finsupp.notMem_support_iff.mp hp]

private lemma uniform_cos_approx (g : E → ℝ) (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ N a, ∀ x ∈ Q, |squarePoly N a x - g x| < ε := by
  let _ : CompactSpace ↥Q := isCompact_iff_compactSpace.mp Q_compact
  let f : C(↥Q, ℝ) := ⟨fun x => g x.1, hg.comp continuous_subtype_val⟩
  obtain ⟨p, hp⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    atomAlgebra atom_separates f ε hε
  obtain ⟨N, a, ha⟩ := atom_rect p.2
  refine ⟨N, a, fun x hx => ?_⟩
  rw [← ha ⟨x, hx⟩]
  exact ((p.1 - f).norm_coe_le_norm ⟨x, hx⟩).trans_lt hp

private lemma dense_squarePoly {v : E → ℝ} (hv : MemLp v 2 μS) {ε : ℝ} (hε : 0 < ε) :
    ∃ N a, l2Norm (fun x => v x - squarePoly N a x) < ε := by
  let _ := μS_finite
  have hhalf : 0 < ε / 2 := by positivity
  have hd := BoundedContinuousFunction.toLp_denseRange (p := 2) (𝕜 := ℝ) ℝ μS (by norm_num)
  obtain ⟨g, hg⟩ := Metric.denseRange_iff.mp hd (hv.toLp v) (ε / 2) hhalf
  have hm : MemLp (g : E → ℝ) 2 μS := cont_memLp _ g.continuous
  have hto : hm.toLp (g : E → ℝ) = BoundedContinuousFunction.toLp 2 μS ℝ g :=
    Lp.ext (hm.coeFn_toLp.trans (BoundedContinuousFunction.coeFn_toLp 2 μS ℝ g).symm)
  have h₁ : l2Norm (fun x => v x - g x) < ε / 2 := by
    change l2Norm (v - (g : E → ℝ)) < ε / 2
    rw [← norm_eq_l2Norm (hv.sub hm), MemLp.toLp_sub hv hm, hto, ← dist_eq_norm]
    exact hg
  obtain ⟨N, a, ha⟩ := uniform_cos_approx (g : E → ℝ) g.continuous hhalf
  let p := squarePoly N a
  have hp : MemLp p 2 μS := cont_memLp _ (squarePoly_cont N a)
  have h₂ : l2Norm (fun x => g x - p x) ≤ ε / 2 :=
    l2Norm_le_of_bound (hm.sub hp) hhalf.le fun x hx => by
      change |g x - p x| ≤ ε / 2
      rw [abs_sub_comm]
      exact (ha x (S_in_Q hx)).le
  refine ⟨N, a, ?_⟩
  have he : (fun x => v x - p x) = fun x => (v x - g x) + (g x - p x) := by
    funext x
    ring
  change l2Norm (fun x => v x - p x) < ε
  rw [he]
  have hsum : l2Norm (fun x => v x - g x) + l2Norm (fun x => g x - p x) < ε :=
    (add_lt_add_of_lt_of_le h₁ h₂).trans_le (by ring_nf; exact le_rfl)
  exact (l2Norm_add_le (hv.sub hm) (hm.sub hp)).trans_lt hsum


/-! ## Frequency-dependent cutoffs in the transverse coordinate -/

private def omegaFreq (m : ℕ) : ℝ := (m : ℝ) * Real.pi
private def width (m : ℕ) : ℝ := 1 / (256 * (m : ℝ))

private lemma omega_ge_one {m : ℕ} (hm : 0 < m) : 1 ≤ omegaFreq m := by
  have hn : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold omegaFreq
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) Real.pi_pos.le, (show (1 : ℝ) < Real.pi by linarith [Real.pi_gt_three])]

private lemma width_pos {m : ℕ} (hm : 0 < m) : 0 < width m := by
  unfold width
  have hn : (0 : ℝ) < m := by exact_mod_cast hm
  positivity

private def transverse (m : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ := cutoff (width m) x * g x

private lemma transverse_contDiff (m : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (transverse m g) :=
  (cutoff_contDiff _).mul hg

private lemma transverse_energy (m : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x, transverse m g x ^ 2 ∂μ ≤ ∫ x, g x ^ 2 ∂μ := by
  apply integral_mono (cont_int_1 (((cutoff_contDiff _).continuous.mul hg).pow 2))
    (cont_int_1 (hg.pow 2))
  intro x
  change (cutoff (width m) x * g x) ^ 2 ≤ g x ^ 2
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (cutoff_bounds _ _).1 (cutoff_bounds _ _).2)

private lemma transverse_error {m : ℕ} (hm : 0 < m) (s : Finset ℕ) (a : ℕ → ℝ)
    (hcard : s.card ≤ m + 1) :
    ∫ x, (transverse m (polynomial s a) x - polynomial s a x) ^ 2 ∂μ ≤
      (1 / 16) * (∫ x, polynomial s a x ^ 2 ∂μ) := by
  simp_rw [transverse, ← sub_one_mul]
  apply (cutoff_error (width m) (width_pos hm) s a).trans
  apply mul_le_mul_of_nonneg_right _ (scalar_energy_nonneg _)
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hc : (s.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hcard
  unfold width
  have h : 0 < (256 : ℝ) * m := by positivity
  rw [show 8 * (1 / (256 * (m : ℝ))) * s.card =
    (8 * (s.card : ℝ)) / (256 * m) by ring]
  apply (div_le_iff₀ h).2
  linarith

private lemma transverse_deriv_scaled (B : ℝ)
    (hB : ∀ x, |deriv Real.smoothTransition x| ≤ B)
    {m : ℕ} (hm : 0 < m) (s : Finset ℕ) (a : ℕ → ℝ)
    (hs : ∀ n ∈ s, n ≤ m) :
    ∫ x, (deriv (transverse m (polynomial s a)) x / omegaFreq m) ^ 2 ∂μ ≤
      (2 * ((512 * B) ^ 2 + 1)) * (∫ x, polynomial s a x ^ 2 ∂μ) := by
  let g := polynomial s a
  let δ := width m
  let k := omegaFreq m
  have hk : 0 < k := zero_lt_one.trans_le (omega_ge_one hm)
  have hδ : 0 < δ := width_pos hm
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hgm : ContDiff ℝ (⊤ : ℕ∞) g := polynomial_contDiff s a
  have hderiv (x : ℝ) : deriv (transverse m g) x / k =
      (deriv (cutoff δ) x / k) * g x + cutoff δ x * (deriv g x / k) := by
    have hd₁ := ((cutoff_contDiff δ).differentiable (by simp) x).hasDerivAt
    have hd₂ := (hgm.differentiable (by simp) x).hasDerivAt
    change deriv (cutoff δ * g) x / k = _
    rw [(hd₁.mul hd₂).deriv]
    ring
  have hd₁ (x : ℝ) : |deriv (cutoff δ) x / k| ≤ 512 * B := by
    rw [abs_div, abs_of_pos hk]
    refine (div_le_div_of_nonneg_right (cutoff_deriv_bound B hB hδ x) hk.le).trans ?_
    apply (div_le_iff₀ hk).2
    have he : (2 * B) / δ = (512 * B) * (m : ℝ) := by
      dsimp [δ, width]
      rw [div_div_eq_mul_div, div_one]
      ring
    rw [he]
    have hmk : (m : ℝ) ≤ k := by
      change (m : ℝ) ≤ (m : ℝ) * Real.pi
      exact le_mul_of_one_le_right (by positivity) (by linarith [Real.pi_gt_three])
    exact mul_le_mul_of_nonneg_left hmk (by positivity)
  have hc₁ : Continuous (fun x => ((512 * B) ^ 2) * g x ^ 2) :=
    continuous_const.mul (hgm.continuous.pow 2)
  have hc₂ : Continuous (fun x => (deriv g x / k) ^ 2) :=
    ((hgm.continuous_deriv (by simp)).div_const k).pow 2
  have hpartial : ∫ x, (deriv g x / k) ^ 2 ∂μ ≤ ∫ x, g x ^ 2 ∂μ := by
    rw [show (fun x => (deriv g x / k) ^ 2) = (fun x => (k ^ 2)⁻¹ * deriv g x ^ 2) by
      funext x
      rw [div_pow, div_eq_mul_inv, mul_comm]]
    rw [integral_const_mul]
    have hh := polynomial_deriv_energy m s a hs
    rw [mul_comm Real.pi] at hh
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by
      change (k ^ 2)⁻¹ * (k ^ 2 * ∫ x, g x ^ 2 ∂μ) = _
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hk.ne'), one_mul])
  change (∫ x, (deriv (transverse m g) x / k) ^ 2 ∂μ) ≤ _
  calc
    _ ≤ ∫ x, 2 * (((512 * B) ^ 2) * g x ^ 2 + (deriv g x / k) ^ 2) ∂μ := by
      apply integral_mono
      · exact cont_int_1 ((((transverse_contDiff m hgm).continuous_deriv (by simp)).div_const k).pow 2)
      · exact cont_int_1 (continuous_const.mul (hc₁.add hc₂))
      · intro x
        have h₁ : ((deriv (cutoff δ) x / k) * g x) ^ 2 ≤ (512 * B) ^ 2 * g x ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right
            (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hd₁ x) 2) (sq_nonneg _)
        have h₂ : (cutoff δ x * (deriv g x / k)) ^ 2 ≤ (deriv g x / k) ^ 2 := by
          rw [mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _)
            (pow_le_one₀ (cutoff_bounds _ _).1 (cutoff_bounds _ _).2)
        change (deriv (transverse m g) x / k) ^ 2 ≤ _
        rw [hderiv x]
        nlinarith [sq_nonneg ((deriv (cutoff δ) x / k) * g x - cutoff δ x * (deriv g x / k))]
    _ = 2 * ((512 * B) ^ 2 * (∫ x, g x ^ 2 ∂μ) + (∫ x, (deriv g x / k) ^ 2 ∂μ)) := by
      rw [integral_const_mul, integral_add (cont_int_1 hc₁) (cont_int_1 hc₂), integral_const_mul]
    _ ≤ _ := by
      change _ ≤ 2 * ((512 * B) ^ 2 + 1) * (∫ x, g x ^ 2 ∂μ)
      linarith


/-! ## Compact support in the integration coordinate -/

private def primaryWidth (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private lemma primaryWidth_pos (n : ℕ) : 0 < primaryWidth n := by
  unfold primaryWidth
  positivity

private def prim (m : ℕ) (x : ℝ) : ℝ := sine m x / omegaFreq m

private lemma prim_contDiff (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (prim m) :=
  (sine_contDiff m).div_const _

private lemma prim_deriv {m : ℕ} (hm : 0 < m) (x : ℝ) :
    HasDerivAt (prim m) (cosine m x) x := by
  have hk : omegaFreq m ≠ 0 := ne_of_gt (zero_lt_one.trans_le (omega_ge_one hm))
  have h := (deriv_sine (m : ℤ) x).div_const (omegaFreq m)
  change HasDerivAt (prim m) _ x at h
  have he : ((((m : ℤ) : ℝ) * Real.pi) * cosine m x) / omegaFreq m = cosine m x := by
    push_cast
    exact mul_div_cancel_left₀ _ hk
  rw [he] at h
  exact h

private lemma prim_bound {m : ℕ} (hm : 0 < m) (x : ℝ) : |prim m x| ≤ 1 := by
  have hk := omega_ge_one hm
  have hk₀ : 0 < omegaFreq m := zero_lt_one.trans_le hk
  rw [prim, abs_div, abs_of_pos hk₀, div_le_one hk₀]
  exact (Real.abs_sin_le_one _).trans hk

private lemma prim_boundary_bound {m : ℕ} (hm : 0 < m) {x y : ℝ} (hy : y = 0 ∨ y = 1) :
    |prim m x| ≤ |x - y| := by
  have hk : 0 < omegaFreq m := zero_lt_one.trans_le (omega_ge_one hm)
  have hzero : sine m y = 0 := by
    rcases hy with rfl | rfl
    · exact sine_zero _
    · exact sine_one _
  have h := Real.abs_sin_sub_sin_le (omegaFreq m * x) (omegaFreq m * y)
  have hs : ∀ z, Real.sin (omegaFreq m * z) = sine (m : ℤ) z := by
    intro z
    simp [omegaFreq, sine]
  rw [hs, hs, hzero, sub_zero, ← mul_sub, abs_mul, abs_of_pos hk] at h
  rw [prim, abs_div, abs_of_pos hk, div_le_iff₀ hk, mul_comm]
  exact h

private def primCut (n m : ℕ) (x : ℝ) : ℝ := cutoff (primaryWidth n) x * prim m x

private lemma primCut_contDiff (n m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (primCut n m) :=
  (cutoff_contDiff _).mul (prim_contDiff m)

private lemma primCut_bound {m : ℕ} (hm : 0 < m) (n : ℕ) (x : ℝ) : |primCut n m x| ≤ 1 := by
  unfold primCut
  rw [abs_mul, abs_of_nonneg (cutoff_bounds _ _).1]
  exact mul_le_one₀ (cutoff_bounds _ _).2 (abs_nonneg _) (prim_bound hm x)

private lemma primCut_deriv {m : ℕ} (hm : 0 < m) (n : ℕ) (x : ℝ) :
    deriv (primCut n m) x =
      deriv (cutoff (primaryWidth n)) x * prim m x + cutoff (primaryWidth n) x * cosine m x := by
  have h₁ := ((cutoff_contDiff (primaryWidth n)).differentiable (by simp) x).hasDerivAt
  have h := (h₁.mul (prim_deriv hm x)).deriv
  change deriv (cutoff (primaryWidth n) * prim m) x = _
  rw [h]

private lemma primCut_deriv_bound (B : ℝ) (hB : ∀ x, |deriv Real.smoothTransition x| ≤ B)
    {m : ℕ} (hm : 0 < m) (n : ℕ) {x : ℝ} (hx : x ∈ J) :
    |deriv (primCut n m) x| ≤ 4 * B + 1 := by
  let δ := primaryWidth n
  have hδ : 0 < δ := primaryWidth_pos n
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hmain : |cutoff δ x * cosine m x| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (cutoff_bounds _ _).1]
    exact mul_le_one₀ (cutoff_bounds _ _).2 (abs_nonneg _) (Real.abs_cos_le_one _)
  have hother : |deriv (cutoff δ) x * prim m x| ≤ 4 * B := by
    by_cases hi : 2 * δ < x ∧ x < 1 - 2 * δ
    · rw [cutoff_deriv_zero hδ hi.1 hi.2, zero_mul, abs_zero]
      positivity
    · have hs : |prim m x| ≤ 2 * δ := by
        by_cases hl : x ≤ 2 * δ
        · exact (prim_boundary_bound hm (y := 0) (Or.inl rfl)).trans
            (by rw [sub_zero, abs_of_nonneg hx.1.le]; exact hl)
        · have hr : 1 - 2 * δ ≤ x := le_of_not_gt (fun h => hi ⟨lt_of_not_ge hl, h⟩)
          exact (prim_boundary_bound hm (y := 1) (Or.inr rfl)).trans
            (by rw [abs_of_nonpos (sub_nonpos.mpr hx.2.le)]; linarith)
      rw [abs_mul]
      refine (mul_le_mul (cutoff_deriv_bound B hB hδ x) hs (abs_nonneg _) (by positivity)).trans_eq ?_
      field_simp
      ring
  rw [primCut_deriv hm n x]
  exact (abs_add_le _ _).trans (add_le_add hother hmain)

private lemma primCut_eventually (m : ℕ) {x : ℝ} (hx : x ∈ J) :
    ∀ᶠ n : ℕ in atTop, primCut n m x = prim m x := by
  have hpos : 0 < min (x / 2) ((1 - x) / 2) := lt_min (by linarith [hx.1]) (by linarith [hx.2])
  have ht : Tendsto primaryWidth atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [ht.eventually (Iio_mem_nhds hpos)] with n hn
  have h₁ : primaryWidth n < x / 2 := (mem_Iio.mp hn).trans_le (min_le_left _ _)
  have h₂ : primaryWidth n < (1 - x) / 2 := (mem_Iio.mp hn).trans_le (min_le_right _ _)
  unfold primCut
  rw [cutoff_one (primaryWidth_pos n) (by linarith) (by linarith), one_mul]

private lemma primCut_deriv_eventually {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : x ∈ J) :
    ∀ᶠ n : ℕ in atTop, deriv (primCut n m) x = cosine m x := by
  have hpos : 0 < min (x / 2) ((1 - x) / 2) := lt_min (by linarith [hx.1]) (by linarith [hx.2])
  have ht : Tendsto primaryWidth atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [ht.eventually (Iio_mem_nhds hpos)] with n hn
  have h₁ : 2 * primaryWidth n < x := by linarith [hn.trans_le (min_le_left _ _)]
  have h₂ : x < 1 - 2 * primaryWidth n := by linarith [hn.trans_le (min_le_right _ _)]
  rw [primCut_deriv hm, cutoff_deriv_zero (primaryWidth_pos n) h₁ h₂,
    cutoff_one (primaryWidth_pos n) h₁.le h₂.le, zero_mul, one_mul, zero_add]


private lemma eval_smooth (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun x : E => x i) :=
  (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff

private lemma tensorSeries_smooth (i : Fin 2) (s : Finset ℕ) (b g : ℕ → ℝ → ℝ)
    (hb : ∀ m, ContDiff ℝ (⊤ : ℕ∞) (b m)) (hg : ∀ m, ContDiff ℝ (⊤ : ℕ∞) (g m)) :
    ContDiff ℝ (⊤ : ℕ∞) (tensorSeries i s b g) :=
  ContDiff.sum fun m _ => ((hb m).comp (eval_smooth i)).mul ((hg m).comp (eval_smooth (1 - i)))

private lemma other_ne (i : Fin 2) : 1 - i ≠ i := by fin_cases i <;> decide

private lemma fderiv_tensor (i j : Fin 2) (s : Finset ℕ) (b g : ℕ → ℝ → ℝ)
    (hb : ∀ m, ContDiff ℝ (⊤ : ℕ∞) (b m)) (hg : ∀ m, ContDiff ℝ (⊤ : ℕ∞) (g m))
    (x : E) :
    fderiv ℝ (tensorSeries i s b g) x (EuclideanSpace.single j 1) =
      if i = j then tensorSeries i s (fun m => deriv (b m)) g x
      else tensorSeries i s b (fun m => deriv (g m)) x := by
  have hp (m : ℕ) : DifferentiableAt ℝ (fun y : E => b m (y i) * g m (y (1 - i))) x :=
    (((hb m).comp (eval_smooth i)).mul ((hg m).comp (eval_smooth (1 - i)))).differentiable (by simp) x
  unfold tensorSeries
  rw [fderiv_fun_sum (fun m _ => hp m), sum_apply]
  split_ifs with hj
  · subst j
    refine Finset.sum_congr rfl fun m _ => ?_
    have h₁ := ((hb m).differentiable (by simp) (x i)).hasDerivAt.comp_hasFDerivAt x
      ((EuclideanSpace.proj i : E →L[ℝ] ℝ).hasFDerivAt (x := x))
    have h₂ := ((hg m).differentiable (by simp) (x (1 - i))).hasDerivAt.comp_hasFDerivAt x
      ((EuclideanSpace.proj (1 - i) : E →L[ℝ] ℝ).hasFDerivAt (x := x))
    change fderiv ℝ (((b m) ∘ (EuclideanSpace.proj i)) *
      ((g m) ∘ (EuclideanSpace.proj (1 - i)))) x (EuclideanSpace.single i 1) = _
    rw [(h₁.mul h₂).fderiv]
    simp [(other_ne i).symm, mul_comm]
  · have he : j = 1 - i := by fin_cases i <;> fin_cases j <;> simp_all
    subst j
    refine Finset.sum_congr rfl fun m _ => ?_
    have h₁ := ((hb m).differentiable (by simp) (x i)).hasDerivAt.comp_hasFDerivAt x
      ((EuclideanSpace.proj i : E →L[ℝ] ℝ).hasFDerivAt (x := x))
    have h₂ := ((hg m).differentiable (by simp) (x (1 - i))).hasDerivAt.comp_hasFDerivAt x
      ((EuclideanSpace.proj (1 - i) : E →L[ℝ] ℝ).hasFDerivAt (x := x))
    change fderiv ℝ (((b m) ∘ (EuclideanSpace.proj i)) *
      ((g m) ∘ (EuclideanSpace.proj (1 - i)))) x (EuclideanSpace.single (1 - i) 1) = _
    rw [(h₁.mul h₂).fderiv]
    simp [other_ne, mul_comm]

private def oneField (i : Fin 2) (f : E → ℝ) (x : E) : E :=
  f x • EuclideanSpace.single i 1

private lemma oneField_smooth (i : Fin 2) {f : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (oneField i f) :=
  hf.smul contDiff_const

private lemma partial_oneField (i j : Fin 2) {f : E → ℝ} (hf : Differentiable ℝ f) (x : E) :
    partialDeriv (oneField i f) j x = oneField i
      (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x := by
  unfold partialDeriv oneField
  rw [((hf x).hasFDerivAt.smul_const (EuclideanSpace.single i 1)).fderiv]
  rfl

private lemma div_oneField (i : Fin 2) {f : E → ℝ} (hf : Differentiable ℝ f) (x : E) :
    div (oneField i f) x = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  simp_rw [div, partial_oneField i _ hf, oneField, PiLp.smul_apply, PiLp.single_apply]
  classical
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private lemma oneField_norm_sq (i : Fin 2) (f : E → ℝ) (x : E) :
    ‖oneField i f x‖ ^ 2 = f x ^ 2 := by
  rw [oneField, norm_smul, show ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 by
    rw [PiLp.norm_single, norm_one], mul_one, Real.norm_eq_abs, sq_abs]

private lemma h1_oneField (i : Fin 2) {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    h1Norm (oneField i f) =
      Real.sqrt ((∫ x, f x ^ 2 ∂μS) +
        (∫ x, (fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2 ∂μS) +
        (∫ x, (fderiv ℝ f x (EuclideanSpace.single (1 - i) 1)) ^ 2 ∂μS)) := by
  have hInt (j : Fin 2) : Integrable
      (fun x => (fderiv ℝ f x (EuclideanSpace.single j 1)) ^ 2) μS :=
    cont_int_2 (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2)
  simp_rw [h1Norm, partial_oneField i _ (hf.differentiable (by simp)), oneField_norm_sq]
  simp only [Fin.sum_univ_two]
  let q : Fin 2 → E → ℝ := fun j x => (fderiv ℝ f x (EuclideanSpace.single j 1)) ^ 2
  have he : (∫ x, f x ^ 2 + (q 0 x + q 1 x) ∂μS) =
      (∫ x, f x ^ 2 ∂μS) + (∫ x, q 0 x ∂μS) + (∫ x, q 1 x ∂μS) := by
    calc
      _ = (∫ x, f x ^ 2 ∂μS) + ∫ x, q 0 x + q 1 x ∂μS :=
        integral_add (cont_int_2 (hf.continuous.pow 2)) ((hInt 0).add (hInt 1))
      _ = _ := by
        have hh : (∫ x, q 0 x + q 1 x ∂μS) = (∫ x, q 0 x ∂μS) + ∫ x, q 1 x ∂μS :=
          integral_add (hInt 0) (hInt 1)
        rw [hh]
        ring
  change Real.sqrt (∫ x, f x ^ 2 + (q 0 x + q 1 x) ∂μS) =
    Real.sqrt ((∫ x, f x ^ 2 ∂μS) + (∫ x, q i x ∂μS) + (∫ x, q (1 - i) x ∂μS))
  rw [he]
  congr 1
  fin_cases i
  · rfl
  · change _ = (∫ x, f x ^ 2 ∂μS) + (∫ x, q 1 x ∂μS) + (∫ x, q 0 x ∂μS)
    ring

private lemma width_antitone_of_pos {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    width n ≤ width m := by
  have h : (0 : ℝ) < m := by exact_mod_cast hm
  have h' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  unfold width
  apply div_le_div_of_nonneg_left zero_le_one (by positivity)
  exact mul_le_mul_of_nonneg_left h' (by norm_num)

private lemma oneField_compact (i : Fin 2) (s : Finset ℕ) (hs : ∀ m ∈ s, 0 < m)
    (n : ℕ) (g : ℕ → ℝ → ℝ) (hg : ∀ m, ContDiff ℝ (⊤ : ℕ∞) (g m)) :
    oneField i (tensorSeries i s (primCut n) (fun m => transverse m (g m))) ∈ testFields := by
  let φ := oneField i (tensorSeries i s (primCut n) (fun m => transverse m (g m)))
  have hc := oneField_smooth i (tensorSeries_smooth i s _ _ (primCut_contDiff n)
    (fun m => transverse_contDiff m (hg m)))
  let ρ := min (primaryWidth n) (width (s.sup id + 1))
  have hρ : 0 < ρ := lt_min (primaryWidth_pos n) (width_pos (Nat.zero_lt_succ _))
  let K : Set E := {x | ∀ j : Fin 2, x j ∈ Icc ρ (1 - ρ)}
  have hKc : IsClosed K := by
    have he : K = ⋂ j : Fin 2, (fun x : E => x j) ⁻¹' Icc ρ (1 - ρ) := by
      ext x
      simp [K]
    rw [he]
    exact isClosed_iInter fun j => isClosed_Icc.preimage (Q_eval_cont j)
  have hKS : K ⊆ S := by
    intro x hx j
    exact ⟨hρ.trans_le (hx j).1, (hx j).2.trans_lt (by linarith)⟩
  have hK : IsCompact K := Q_compact.of_isClosed_subset hKc (hKS.trans S_in_Q)
  have hsup : Function.support φ ⊆ K := by
    intro x hx j
    by_contra hj
    have hjs : x j < ρ ∨ 1 - ρ < x j := by
      by_cases h : x j < ρ
      · exact Or.inl h
      · exact Or.inr (lt_of_not_ge fun hu => hj ⟨le_of_not_gt h, hu⟩)
    have he : tensorSeries i s (primCut n) (fun m => transverse m (g m)) x = 0 := by
      unfold tensorSeries
      apply Finset.sum_eq_zero
      intro m hm
      have hρ₁ : ρ ≤ primaryWidth n := min_le_left _ _
      have hρ₂ : ρ ≤ width m := (min_le_right _ _).trans
        (width_antitone_of_pos (hs m hm) ((Finset.le_sup (f := id) hm).trans (Nat.le_succ _)))
      by_cases hji : j = i
      · subst j
        have hcut : cutoff (primaryWidth n) (x i) = 0 := by
          rcases hjs with h | h
          · exact cutoff_zero_left (primaryWidth_pos n) (h.le.trans hρ₁)
          · exact cutoff_zero_right (primaryWidth_pos n) (by linarith)
        simp [primCut, hcut]
      · have he : j = 1 - i := by fin_cases i <;> fin_cases j <;> simp_all
        rw [he] at hjs
        have hcut : cutoff (width m) (x (1 - i)) = 0 := by
          rcases hjs with h | h
          · exact cutoff_zero_left (width_pos (hs m hm)) (h.le.trans hρ₂)
          · exact cutoff_zero_right (width_pos (hs m hm)) (by linarith)
        simp [transverse, hcut]
    exact hx (by simp [φ, oneField, he])
  refine ⟨hc, HasCompactSupport.of_support_subset_isCompact hK hsup, ?_⟩
  exact (closure_minimal hsup hKc).trans hKS


private lemma bound_on_compact {α : Type*} [TopologicalSpace α] {K : Set α} (hK : IsCompact K)
    {f : α → ℝ} (hf : Continuous f) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, |f x| ≤ B := by
  obtain ⟨B, hB⟩ := hK.bddAbove_image hf.abs.continuousOn
  exact ⟨max 0 B, le_max_left _ _, fun x hx => (hB ⟨x, hx, rfl⟩).trans (le_max_right _ _)⟩

private lemma tensor_dominated (i : Fin 2) (s : Finset ℕ) (b : ℕ → ℕ → ℝ → ℝ)
    (u g : ℕ → ℝ → ℝ) (h : E → ℝ)
    (hb : ∀ n m, Continuous (b n m)) (hg : ∀ m, Continuous (g m)) (hh : Continuous h)
    (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ n m, m ∈ s → ∀ x ∈ J, |b n m x| ≤ B)
    (heq : ∀ m ∈ s, ∀ x ∈ J, ∀ᶠ n in atTop, b n m x = u m x) :
    Tendsto (fun n => ∫ x, (tensorSeries i s (b n) g x - h x) ^ 2 ∂μS) atTop
      (𝓝 (∫ x, (tensorSeries i s u g x - h x) ^ 2 ∂μS)) := by
  classical
  let _ := μS_finite
  have hex (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ J, |g m x| ≤ C := by
    obtain ⟨C, hC, hbound⟩ := bound_on_compact
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (hg m)
    exact ⟨C, hC, fun x hx => hbound x (Ioo_subset_Icc_self hx)⟩
  choose C hC hCg using hex
  obtain ⟨D, hD, hDh⟩ := bound_on_compact Q_compact hh
  let T := (∑ m ∈ s, B * C m) + D
  have hT : 0 ≤ T := add_nonneg (Finset.sum_nonneg fun m _ => mul_nonneg hB (hC m)) hD
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => T ^ 2)
  · exact Eventually.of_forall fun n =>
      (((tensorSeries_cont i s (b n) g (hb n) hg).sub hh).pow 2).aestronglyMeasurable
  · refine Eventually.of_forall fun n => ?_
    filter_upwards [self_mem_ae_restrict S_measurable] with x hx
    have habs : |tensorSeries i s (b n) g x - h x| ≤ T := by
      apply (abs_sub _ _).trans
      apply add_le_add _ (hDh x (S_in_Q hx))
      unfold tensorSeries
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
      rw [abs_mul]
      exact mul_le_mul (hbound n m hm _ (hx i)) (hCg m _ (hx (1 - i)))
        (abs_nonneg _) hB
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  · exact integrable_const _
  · filter_upwards [self_mem_ae_restrict S_measurable] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [(eventually_all_finset s).mpr (fun m hm => heq m hm _ (hx i))] with n hn
    congr 2
    unfold tensorSeries
    exact Finset.sum_congr rfl fun m hm => by rw [hn m hm]

private lemma sineMass_nonneg (m : ℕ) : 0 ≤ sineMass m := by
  unfold sineMass
  split_ifs <;> norm_num

private lemma sineMass_le_mass (m : ℕ) : sineMass m ≤ mass m := by
  by_cases h : m = 0
  · simp [sineMass, mass, h]
  · simp [sineMass, mass, h, Nat.pos_of_ne_zero h]

private lemma tensorPrimEnergy (i : Fin 2) (s : Finset ℕ) (g : ℕ → ℝ → ℝ)
    (hg : ∀ m, Continuous (g m)) :
    ∫ x, tensorSeries i s prim g x ^ 2 ∂μS =
      ∑ m ∈ s, sineMass m * (∫ t, (g m t / omegaFreq m) ^ 2 ∂μ) := by
  have he : tensorSeries i s prim g =
      tensorSeries i s (fun m => sine m) (fun m t => g m t / omegaFreq m) := by
    funext x
    unfold tensorSeries
    apply Finset.sum_congr rfl
    intro m hm
    unfold prim
    ring
  rw [he]
  exact tensorEnergy i s _ _ sineMass (fun m => (sine_contDiff m).continuous)
    (fun m => (hg m).div_const _) orth_sineMass

/-! ## The two directional divergence tests -/

private lemma direction_test (B : ℝ) (hB : 1 ≤ B)
    (hB' : ∀ x, |deriv Real.smoothTransition x| ≤ B)
    (i : Fin 2) (s : Finset ℕ) (hs : ∀ m ∈ s, 0 < m)
    (t : ℕ → Finset ℕ) (a : ℕ → ℕ → ℝ) (ht : ∀ m, ∀ n ∈ t m, n ≤ m)
    (ε : ℝ) (hε : 0 < ε) :
    let p := tensorSeries i s (fun m => cosine m) (fun m => polynomial (t m) (a m))
    ∃ φ ∈ testFields,
      h1Norm φ ≤ Real.sqrt (2 + 2 * ((512 * B) ^ 2 + 1)) * l2Norm p + ε ∧
      l2Norm (fun x => div φ x - p x) ≤ (1 / 4) * l2Norm p + ε := by
  let g := fun m => polynomial (t m) (a m)
  let r := fun m => transverse m (g m)
  let b := fun m : ℕ => cosine (m : ℤ)
  let p := tensorSeries i s b g
  let A := (∫ x, p x ^ 2 ∂μS)
  let K := 2 * ((512 * B) ^ 2 + 1)
  let f := fun n => tensorSeries i s (primCut n) r
  let φ := fun n => oneField i (f n)
  let z := fun n => tensorSeries i s (fun m => deriv (primCut n m)) r
  let w := fun n => tensorSeries i s (primCut n) (fun m => deriv (r m))
  have hg (m) : ContDiff ℝ (⊤ : ℕ∞) (g m) := polynomial_contDiff _ _
  have hr (m) : ContDiff ℝ (⊤ : ℕ∞) (r m) := transverse_contDiff _ (hg m)
  have hb (m) : Continuous (b m) := (cosine_contDiff m).continuous
  have hf (n) : ContDiff ℝ (⊤ : ℕ∞) (f n) :=
    tensorSeries_smooth i s _ _ (primCut_contDiff n) hr
  have hp : Continuous p := tensorSeries_cont i s b g hb fun m => (hg m).continuous
  have hAc : A = ∑ m ∈ s, mass m * (∫ t, g m t ^ 2 ∂μ) :=
    tensorEnergy i s b g mass hb (fun m => (hg m).continuous) orth_cos
  have hd (n) : div (φ n) = z n := by
    funext x
    rw [div_oneField i ((hf n).differentiable (by simp))]
    exact (fderiv_tensor i i s _ _ (primCut_contDiff n) hr x).trans (if_pos rfl)
  have hhn (n) : h1Norm (φ n) =
      Real.sqrt ((∫ x, f n x ^ 2 ∂μS) + (∫ x, z n x ^ 2 ∂μS) + (∫ x, w n x ^ 2 ∂μS)) := by
    rw [h1_oneField i (hf n)]
    have he₁ (x : E) : fderiv ℝ (f n) x (EuclideanSpace.single i 1) = z n x :=
      (fderiv_tensor i i s _ _ (primCut_contDiff n) hr x).trans (if_pos rfl)
    have he₂ (x : E) : fderiv ℝ (f n) x (EuclideanSpace.single (1 - i) 1) = w n x :=
      (fderiv_tensor i (1 - i) s _ _ (primCut_contDiff n) hr x).trans (if_neg (other_ne i).symm)
    simp_rw [he₁, he₂]
  let V := ∫ x, tensorSeries i s prim r x ^ 2 ∂μS
  let D := ∫ x, tensorSeries i s b r x ^ 2 ∂μS
  let W := ∫ x, tensorSeries i s prim (fun m => deriv (r m)) x ^ 2 ∂μS
  let L := ∫ x, (tensorSeries i s b r x - p x) ^ 2 ∂μS
  have hD : D ≤ A := by
    change (∫ x, tensorSeries i s b r x ^ 2 ∂μS) ≤ A
    rw [tensorEnergy i s b r mass hb (fun m => (hr m).continuous) orth_cos, hAc]
    exact Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
      (transverse_energy m (hg m).continuous) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (mass_bounds m).1)
  have hV : V ≤ A := by
    change (∫ x, tensorSeries i s prim r x ^ 2 ∂μS) ≤ A
    rw [tensorPrimEnergy i s r (fun m => (hr m).continuous), hAc]
    refine Finset.sum_le_sum fun m hm => ?_
    have hk := omega_ge_one (hs m hm)
    have hp' : ∫ x, (r m x / omegaFreq m) ^ 2 ∂μ ≤ ∫ x, r m x ^ 2 ∂μ := by
      apply integral_mono (cont_int_1 (((hr m).continuous.div_const _).pow 2))
        (cont_int_1 ((hr m).continuous.pow 2))
      intro x
      change (r m x / omegaFreq m) ^ 2 ≤ r m x ^ 2
      rw [div_pow]
      apply div_le_self (sq_nonneg _)
      simpa using pow_le_pow_left₀ zero_le_one hk 2
    exact mul_le_mul (sineMass_le_mass m) (hp'.trans (transverse_energy m (hg m).continuous))
      (scalar_energy_nonneg _) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (mass_bounds m).1)
  have hW : W ≤ K * A := by
    change (∫ x, tensorSeries i s prim (fun m => deriv (r m)) x ^ 2 ∂μS) ≤ K * A
    rw [tensorPrimEnergy i s _ (fun m => (hr m).continuous_deriv (by simp)), hAc, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [mul_left_comm K]
    exact mul_le_mul (sineMass_le_mass m)
      (transverse_deriv_scaled B hB' (hs m hm) (t m) (a m) (ht m))
      (scalar_energy_nonneg _) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (mass_bounds m).1)
  have hL : L ≤ (1 / 16) * A := by
    change (∫ x, (tensorSeries i s b r x - tensorSeries i s b g x) ^ 2 ∂μS) ≤ (1 / 16) * A
    simp_rw [show ∀ x, tensorSeries i s b r x - tensorSeries i s b g x =
        tensorSeries i s b (fun m y => r m y - g m y) x by
      exact congrFun (tensor_sub i s b r g)]
    rw [tensorEnergy i s b (fun m y => r m y - g m y) mass hb
      (fun m => (hr m).continuous.sub (hg m).continuous) orth_cos,
      hAc, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [mul_left_comm (1 / 16)]
    apply mul_le_mul_of_nonneg_left _ ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (mass_bounds m).1)
    refine transverse_error (hs m hm) (t m) (a m) ?_
    rw [← Finset.card_range (m + 1)]
    exact Finset.card_le_card fun n hn => Finset.mem_range.mpr (Nat.lt_succ_of_le (ht m n hn))
  have hlim₁ : Tendsto (fun n => ∫ x, f n x ^ 2 ∂μS) atTop (𝓝 V) := by
    simpa only [sub_zero] using tensor_dominated i s primCut prim r (fun _ => 0)
      (fun n m => (primCut_contDiff n m).continuous) (fun m => (hr m).continuous)
      continuous_const 1 zero_le_one (fun n m hm x _ => primCut_bound (hs m hm) n x)
      (fun m _ _ hx => primCut_eventually m hx)
  have hderivlim (u : E → ℝ) (hu : Continuous u) :
      Tendsto (fun n => ∫ x, (z n x - u x) ^ 2 ∂μS) atTop
        (𝓝 (∫ x, (tensorSeries i s b r x - u x) ^ 2 ∂μS)) :=
    tensor_dominated i s (fun n m => deriv (primCut n m)) b r u
      (fun n m => (primCut_contDiff n m).continuous_deriv (by simp))
      (fun m => (hr m).continuous) hu (4 * B + 1) (by linarith)
      (fun n m hm _ hx => primCut_deriv_bound B hB' (hs m hm) n hx)
      (fun m hm _ hx => primCut_deriv_eventually (hs m hm) hx)
  have hlim₂ : Tendsto (fun n => ∫ x, z n x ^ 2 ∂μS) atTop (𝓝 D) := by
    simpa only [sub_zero] using hderivlim (fun _ => 0) continuous_const
  have hlim₃ : Tendsto (fun n => ∫ x, w n x ^ 2 ∂μS) atTop (𝓝 W) := by
    simpa only [sub_zero] using tensor_dominated i s primCut prim (fun m => deriv (r m)) (fun _ => 0)
      (fun n m => (primCut_contDiff n m).continuous) (fun m => (hr m).continuous_deriv (by simp))
      continuous_const 1 zero_le_one (fun n m hm x _ => primCut_bound (hs m hm) n x)
      (fun m _ _ hx => primCut_eventually m hx)
  have hlim : Tendsto (fun n => h1Norm (φ n)) atTop (𝓝 (Real.sqrt (V + D + W))) := by
    simp_rw [hhn]
    exact Real.continuous_sqrt.continuousAt.tendsto.comp ((hlim₁.add hlim₂).add hlim₃)
  have hlim' : Tendsto (fun n => l2Norm (fun x => div (φ n) x - p x)) atTop (𝓝 (Real.sqrt L)) := by
    simp_rw [hd, l2Norm]
    exact Real.continuous_sqrt.continuousAt.tendsto.comp (hderivlim p hp)
  have hbound : Real.sqrt (V + D + W) ≤ Real.sqrt (2 + K) * l2Norm p := by
    rw [l2Norm, ← Real.sqrt_mul (by dsimp [K]; positivity)]
    apply Real.sqrt_le_sqrt
    change V + D + W ≤ (2 + K) * A
    linarith
  have hbound' : Real.sqrt L ≤ (1 / 4) * l2Norm p := by
    rw [l2Norm, show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by
      rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hL
  have he := (hlim.eventually (Iio_mem_nhds (show Real.sqrt (V + D + W) <
      Real.sqrt (2 + K) * l2Norm p + ε by linarith))).and
    (hlim'.eventually (Iio_mem_nhds (show Real.sqrt L < (1 / 4) * l2Norm p + ε by linarith)))
  obtain ⟨n, hn, hn'⟩ := he.exists
  exact ⟨φ n, oneField_compact i s hs n g hg, (mem_Iio.mp hn).le, (mem_Iio.mp hn').le⟩


/-! ## The frequency partition for mean-zero cosine polynomials -/

private def term (a : ℕ × ℕ → ℝ) (p : ℕ × ℕ) (x : E) : ℝ :=
  a p * (cosine p.1 (x 0) * cosine p.2 (x 1))

private lemma term_cont (a : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : Continuous (term a p) :=
  continuous_const.mul (((cosine_contDiff _).continuous.comp (Q_eval_cont 0)).mul
    ((cosine_contDiff _).continuous.comp (Q_eval_cont 1)))

private lemma term_pair (a : ℕ × ℕ → ℝ) (p q : ℕ × ℕ) :
    ∫ x, term a p x * term a q x ∂μS =
      (a p * a q) * ((if p.1 = q.1 then mass p.1 else 0) *
        (if p.2 = q.2 then mass p.2 else 0)) := by
  have he (x : E) : term a p x * term a q x =
      (a p * a q) *
        ((cosine p.1 (x 0) * cosine q.1 (x 0)) *
          (cosine p.2 (x 1) * cosine q.2 (x 1))) := by
    unfold term
    ring
  simp_rw [he, integral_const_mul]
  rw [tensor_int (fun t => cosine p.1 t * cosine q.1 t)
    (fun t => cosine p.2 t * cosine q.2 t), orth_cos, orth_cos]

private lemma squarePoly_energy (N : ℕ) (a : ℕ × ℕ → ℝ) :
    ∫ x, squarePoly N a x ^ 2 ∂μS =
      ∑ p ∈ (Finset.range (N + 1)).product (Finset.range (N + 1)),
        (a p) ^ 2 * (mass p.1 * mass p.2) := by
  classical
  change (∫ x, (∑ p ∈ _, term a p x) ^ 2 ∂μS) = _
  rw [orth_energy (ν := μS) _ (term a)
    (fun p _ q _ => cont_int_2 ((term_cont a p).mul (term_cont a q))) ?_]
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp only [pow_two]
    rw [term_pair]
    simp
  · intro p _ q _ hpq
    rw [term_pair]
    by_cases h : p.1 = q.1
    · have hh : p.2 ≠ q.2 := fun hv => hpq (Prod.ext h hv)
      rw [if_neg hh, mul_zero, mul_zero]
    · rw [if_neg h, zero_mul, mul_zero]

private lemma squarePoly_mean (N : ℕ) (a : ℕ × ℕ → ℝ) :
    ∫ x, squarePoly N a x ∂μS = a (0, 0) := by
  classical
  change (∫ x, ∑ p ∈ _, term a p x ∂μS) = _
  rw [integral_finsetSum _ (fun p _ => cont_int_2 (term_cont a p))]
  have he (p : ℕ × ℕ) :
      (∫ x, term a p x ∂μS) = a p *
        ((if p.1 = 0 then 1 else 0) * (if p.2 = 0 then 1 else 0)) := by
    unfold term
    rw [integral_const_mul, tensor_int, int_cosine, int_cosine]
    simp
  simp_rw [he]
  rw [Finset.sum_eq_single_of_mem (0, 0) (by exact Finset.mem_product.2 ⟨by simp, by simp⟩)]
  · simp
  · intro p _ hp
    by_cases h : p.1 = 0
    · have hh : p.2 ≠ 0 := fun hv => hp (Prod.ext h hv)
      simp [hh]
    · simp [h]

private lemma dense_mean_zero {v : E → ℝ} (hv : MemLp v 2 μS) (hz : ∫ x, v x ∂μS = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N a, a (0, 0) = 0 ∧ l2Norm (fun x => v x - squarePoly N a x) < ε := by
  let _ := μS_finite
  obtain ⟨N, a, ha⟩ := dense_squarePoly hv (show 0 < ε / 2 by positivity)
  let a' : ℕ × ℕ → ℝ := Function.update a (0, 0) 0
  let p := squarePoly N a
  have hp : MemLp p 2 μS := cont_memLp _ (squarePoly_cont N a)
  have hev : ∫ x, (v x - p x) ∂μS = -(a (0, 0)) := by
    calc
      _ = (∫ x, v x ∂μS) - ∫ x, p x ∂μS :=
        integral_sub (hv.integrable (by norm_num)) (hp.integrable (by norm_num))
      _ = _ := by rw [hz, zero_sub, squarePoly_mean]
  have hm := integral_abs_le_l2Norm (hv.sub hp)
  change |∫ x, (v x - p x) ∂μS| ≤ _ at hm
  rw [hev, abs_neg] at hm
  change |a (0, 0)| ≤ l2Norm (fun x => v x - p x) at hm
  have he : ∀ x, squarePoly N a' x = p x - a (0, 0) := by
    intro x
    have hDiff : p x - squarePoly N a' x = a (0, 0) := by
      unfold p squarePoly
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single_of_mem (0, 0)
        (by exact Finset.mem_product.2 ⟨by simp, by simp⟩)]
      · simp [a', cosine_zero]
      · intro q _ hq
        simp [a', hq]
    linarith
  refine ⟨N, a', Function.update_self _ _ _, ?_⟩
  have hEq : (fun x => v x - squarePoly N a' x) = (v - p) + fun _ => a (0, 0) := by
    funext x
    rw [he]
    change v x - (p x - a (0, 0)) = v x - p x + a (0, 0)
    ring
  rw [hEq]
  apply (l2Norm_add_le (hv.sub hp) (cont_memLp (fun _ => a (0, 0)) continuous_const)).trans_lt
  rw [l2Norm_const]
  change l2Norm (fun x => v x - p x) + |a (0, 0)| < ε
  linarith

private def side (i : Fin 2) (p : ℕ × ℕ) : Prop :=
  if i = 0 then p.2 ≤ p.1 else p.1 < p.2

private instance (i : Fin 2) (p : ℕ × ℕ) : Decidable (side i p) := by
  unfold side
  infer_instance

private def sideCoeff (i : Fin 2) (a : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  if side i p then a p else 0

private def rows (N : ℕ) (i : Fin 2) (m : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter (fun n => if i = 0 then n ≤ m else n < m)

private def rowCoeff (i : Fin 2) (a : ℕ × ℕ → ℝ) (m n : ℕ) : ℝ :=
  if i = 0 then a (m, n) else a (n, m)

private lemma rows_degree (N : ℕ) (i : Fin 2) (m n : ℕ) (hn : n ∈ rows N i m) : n ≤ m := by
  have h := (Finset.mem_filter.mp hn).2
  split_ifs at h
  · exact h
  · exact h.le

private lemma side_poly (N : ℕ) (a : ℕ × ℕ → ℝ) (ha : a (0, 0) = 0) (i : Fin 2) :
    squarePoly N (sideCoeff i a) =
      tensorSeries i ((Finset.range (N + 1)).erase 0) (fun m => cosine m)
        (fun m => polynomial (rows N i m) (rowCoeff i a m)) := by
  classical
  let s := Finset.range (N + 1)
  have hz : 0 ∈ s := by simp [s]
  funext x
  have hsplit : (∑ p ∈ s.product s,
      sideCoeff i a p * (cosine p.1 (x 0) * cosine p.2 (x 1))) =
      (∑ m ∈ s, cosine m (x i) * polynomial (rows N i m) (rowCoeff i a m) (x (1 - i))) := by
    fin_cases i
    · change (∑ p ∈ s.product s, sideCoeff 0 a p * (cosine p.1 (x 0) * cosine p.2 (x 1))) =
        ∑ m ∈ s, cosine m (x 0) * polynomial (rows N 0 m) (rowCoeff 0 a m) (x 1)
      rw [Finset.product_eq_sprod, Finset.sum_product]
      refine Finset.sum_congr rfl fun m _ => ?_
      unfold polynomial rows rowCoeff sideCoeff side
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [if_true]
      split_ifs <;> ring
    · change (∑ p ∈ s.product s, sideCoeff 1 a p * (cosine p.1 (x 0) * cosine p.2 (x 1))) =
        ∑ m ∈ s, cosine m (x 1) * polynomial (rows N 1 m) (rowCoeff 1 a m) (x 0)
      rw [Finset.product_eq_sprod, Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      unfold polynomial rows rowCoeff sideCoeff side
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [show (1 : Fin 2) ≠ 0 by decide, if_false]
      split_ifs <;> ring
  change (∑ p ∈ s.product s, _) = _
  rw [hsplit]
  unfold tensorSeries
  have h0 : polynomial (rows N i 0) (rowCoeff i a 0) (x (1 - i)) = 0 := by
    unfold polynomial
    apply Finset.sum_eq_zero
    intro n hn
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero (rows_degree _ _ _ _ hn)
    subst n
    simp [rowCoeff, ha]
  rw [← Finset.sum_erase_add _ _ hz, h0, mul_zero, add_zero]

private lemma side_add (N : ℕ) (a : ℕ × ℕ → ℝ) (x : E) :
    squarePoly N (sideCoeff 0 a) x + squarePoly N (sideCoeff 1 a) x = squarePoly N a x := by
  unfold squarePoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have he : ((1 : Fin 2) = 0) = False := by decide
  simp only [sideCoeff, side, he, if_false]
  by_cases h : p.2 ≤ p.1
  · simp [h, not_lt_of_ge h]
  · simp [h, lt_of_not_ge h]

private lemma side_l2 (N : ℕ) (a : ℕ × ℕ → ℝ) (i : Fin 2) :
    l2Norm (squarePoly N (sideCoeff i a)) ≤ l2Norm (squarePoly N a) := by
  unfold l2Norm
  apply Real.sqrt_le_sqrt
  rw [squarePoly_energy, squarePoly_energy]
  refine Finset.sum_le_sum fun p _ => ?_
  unfold sideCoeff
  split_ifs
  · exact le_rfl
  · simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg
      ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (mass_bounds _).1)
      ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (mass_bounds _).1))


private lemma l2Norm_neg (f : E → ℝ) :
    l2Norm (fun x => -f x) = l2Norm f := by
  simp only [l2Norm, neg_sq]

private lemma l2Norm_sub_comm (f g : E → ℝ) :
    l2Norm (fun x => f x - g x) = l2Norm (fun x => g x - f x) := by
  rw [show (fun x => f x - g x) = (fun x => -(g x - f x)) by
    funext x
    ring, l2Norm_neg]

private lemma scale_mem (a : ℝ) {φ : E → E} (hφ : φ ∈ testFields) : a • φ ∈ testFields := by
  have hs : Function.support (a • φ) ⊆ Function.support φ := by
    intro x hx hz
    exact hx (by simp [Pi.smul_apply, show φ x = 0 from hz])
  have ht : tsupport (a • φ) ⊆ tsupport φ := closure_mono hs
  refine ⟨hφ.1.const_smul a, ?_, ht.trans hφ.2.2⟩
  exact hφ.2.1.of_isClosed_subset isClosed_closure ht

private lemma partial_scale (a : ℝ) (φ : E → E) (i : Fin 2) (x : E) :
    partialDeriv (a • φ) i x = a • partialDeriv φ i x := by
  unfold partialDeriv
  rw [fderiv_const_smul_field]
  rfl

private lemma div_scale (a : ℝ) (φ : E → E) (x : E) :
    div (a • φ) x = a * div φ x := by
  simp only [div, partial_scale, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]

private lemma h1_scale (a : ℝ) (φ : E → E) : h1Norm (a • φ) = |a| * h1Norm φ := by
  have he (x : E) :
      ‖(a • φ) x‖ ^ 2 + (∑ i, ‖partialDeriv (a • φ) i x‖ ^ 2) =
        a ^ 2 * (‖φ x‖ ^ 2 + ∑ i, ‖partialDeriv φ i x‖ ^ 2) := by
    simp only [Pi.smul_apply, partial_scale, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      Finset.mul_sum, mul_add]
  unfold h1Norm
  simp_rw [he, integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

private lemma pairing_bound_for_test {v : E → ℝ} (hv : MemLp v 2 μS)
    {φ : E → E} (hφ : φ ∈ testFields) {T : ℝ} (hT : 0 < T) (hn : h1Norm φ ≤ T) :
    ∫ x, v x * div φ x ∂μS ≤ T * negNorm v := by
  have hscaled : h1Norm ((-(T⁻¹)) • φ) ≤ 1 := by
    rw [h1_scale, abs_neg, abs_inv, abs_of_pos hT, inv_mul_eq_div, div_le_one hT]
    exact hn
  have hval : -(∫ x in S, v x * div ((-(T⁻¹)) • φ) x) =
      T⁻¹ * (∫ x, v x * div φ x ∂μS) := by
    simp_rw [div_scale]
    rw [show (fun x => v x * (-T⁻¹ * div φ x)) =
        (fun x => (-T⁻¹) * (v x * div φ x)) by funext x; ring]
    rw [integral_const_mul, neg_mul, neg_neg]
  have hs := le_csSup (pairing_bdd hv)
    (show -(∫ x in S, v x * div ((-(T⁻¹)) • φ) x) ∈
      {t | ∃ ψ ∈ testFields, h1Norm ψ ≤ 1 ∧ t = -∫ x in S, v x * div ψ x} from
        ⟨(-(T⁻¹)) • φ, scale_mem _ hφ, hscaled, rfl⟩)
  change -(∫ x in S, v x * div ((-(T⁻¹)) • φ) x) ≤ negNorm v at hs
  rw [hval, inv_mul_eq_div] at hs
  exact ((div_le_iff₀ hT).mp hs).trans_eq (mul_comm _ _)

private lemma l2_integrable_mul {f g : E → ℝ} (hf : MemLp f 2 μS) (hg : MemLp g 2 μS) :
    Integrable (fun x => f x * g x) μS := hf.integrable_mul hg

/-! ## The lower estimate for square-integrable data -/

private lemma lower (B : ℝ) (hB : 1 ≤ B)
    (hB' : ∀ x, |deriv Real.smoothTransition x| ≤ B) :
    ∀ v ∈ M, (1 / (8 * (2 * Real.sqrt (2 + 2 * ((512 * B) ^ 2 + 1)) + 1))) *
        l2Norm v ≤ negNorm v := by
  intro v hvM
  obtain ⟨hv, hvz⟩ := hvM
  let b := Real.sqrt (2 + 2 * ((512 * B) ^ 2 + 1))
  let C := 2 * b + 1
  let R := l2Norm v
  have hR₀ : 0 ≤ R := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hC : 0 < C := by dsimp [C]; linarith
  change (1 / (8 * C)) * R ≤ negNorm v
  rcases hR₀.eq_or_lt with hR | hR
  · rw [← hR, mul_zero]
    exact le_csSup (pairing_bdd hv) (zero_pairing v)
  let ε := R / 32
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨N, a, ha0, ha⟩ := dense_mean_zero hv hvz hε
  let p := squarePoly N a
  let p0 := squarePoly N (sideCoeff 0 a)
  let p1 := squarePoly N (sideCoeff 1 a)
  have hp : MemLp p 2 μS := cont_memLp _ (squarePoly_cont _ _)
  have hp0 : MemLp p0 2 μS := cont_memLp _ (squarePoly_cont _ _)
  have hp1 : MemLp p1 2 μS := cont_memLp _ (squarePoly_cont _ _)
  have hpa : l2Norm (fun x => v x - p x) < ε := ha
  have hpb : l2Norm p ≤ R + ε := by
    have he : p = fun x => v x + (p x - v x) := by funext x; ring
    conv_lhs => rw [he]
    apply (l2Norm_add_le hv (hp.sub hv)).trans
    change R + l2Norm (fun x => p x - v x) ≤ R + ε
    rw [l2Norm_sub_comm]
    exact add_le_add le_rfl hpa.le
  have hp0b : l2Norm p0 ≤ R + ε := (side_l2 N a 0).trans hpb
  have hp1b : l2Norm p1 ≤ R + ε := (side_l2 N a 1).trans hpb
  let s := (Finset.range (N + 1)).erase 0
  have hs : ∀ m ∈ s, 0 < m := fun m hm => Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hm)
  have htest (i : Fin 2) :
      ∃ φ ∈ testFields, h1Norm φ ≤ b * l2Norm (squarePoly N (sideCoeff i a)) + ε ∧
        l2Norm (fun x => div φ x - squarePoly N (sideCoeff i a) x) ≤
          (1 / 4) * l2Norm (squarePoly N (sideCoeff i a)) + ε := by
    rw [side_poly N a ha0 i]
    exact direction_test B hB hB' i s hs (rows N i) (rowCoeff i a) (rows_degree N i) ε hε
  obtain ⟨φ0, hφ0, hn0, he0⟩ := htest 0
  obtain ⟨φ1, hφ1, hn1, he1⟩ := htest 1
  let d0 := div φ0
  let d1 := div φ1
  have hd0 : MemLp d0 2 μS := cont_memLp _ (div_cont hφ0.1)
  have hd1 : MemLp d1 2 μS := cont_memLp _ (div_cont hφ1.1)
  have hn (φ : E → E) (q : E → ℝ) (hφ : h1Norm φ ≤ b * l2Norm q + ε)
      (hq : l2Norm q ≤ R + ε) : h1Norm φ ≤ C * R := by
    calc
      h1Norm φ ≤ b * l2Norm q + ε := hφ
      _ ≤ b * (R + ε) + ε := add_le_add (mul_le_mul_of_nonneg_left hq hb) le_rfl
      _ ≤ C * R := by
        dsimp only [C, ε]
        nlinarith [mul_nonneg hb hR.le]
  have h0 := pairing_bound_for_test hv hφ0 (mul_pos hC hR) (hn φ0 p0 hn0 hp0b)
  have h1 := pairing_bound_for_test hv hφ1 (mul_pos hC hR) (hn φ1 p1 hn1 hp1b)
  let e0 := fun x => d0 x - p0 x
  let e1 := fun x => d1 x - p1 x
  let e2 := fun x => p x - v x
  let e := fun x => d0 x + d1 x - v x
  have he : e = fun x => (e0 x + e1 x) + e2 x := by
    funext x
    have h := side_add N a x
    change p0 x + p1 x = p x at h
    change d0 x + d1 x - v x = (d0 x - p0 x + (d1 x - p1 x)) + (p x - v x)
    linarith
  have he_mem : MemLp e 2 μS := (hd0.add hd1).sub hv
  have ht : l2Norm e ≤ (3 / 4) * R := by
    rw [he]
    have h01 := l2Norm_add_le (hd0.sub hp0) (hd1.sub hp1)
    have hsum := l2Norm_add_le ((hd0.sub hp0).add (hd1.sub hp1)) (hp.sub hv)
    have he2 : l2Norm e2 ≤ ε := by
      change l2Norm (fun x => p x - v x) ≤ ε
      rw [l2Norm_sub_comm]
      exact hpa.le
    have hn₀ : l2Norm e0 ≤ (1 / 4) * (R + ε) + ε :=
      he0.trans (add_le_add (mul_le_mul_of_nonneg_left hp0b (by norm_num : (0 : ℝ) ≤ 1 / 4)) le_rfl)
    have hn₁ : l2Norm e1 ≤ (1 / 4) * (R + ε) + ε :=
      he1.trans (add_le_add (mul_le_mul_of_nonneg_left hp1b (by norm_num : (0 : ℝ) ≤ 1 / 4)) le_rfl)
    calc
      _ ≤ l2Norm (fun x => e0 x + e1 x) + l2Norm e2 := hsum
      _ ≤ (l2Norm e0 + l2Norm e1) + l2Norm e2 := add_le_add h01 le_rfl
      _ ≤ ((1 / 4) * (R + ε) + ε + ((1 / 4) * (R + ε) + ε)) + ε :=
        add_le_add (add_le_add hn₀ hn₁) he2
      _ ≤ (3 / 4) * R := by dsimp only [ε]; linarith
  have hpair := (abs_le.mp (scalar_pairing hv he_mem)).1
  have herror : (∫ x, v x * e x ∂μS) =
      (∫ x, v x * d0 x ∂μS) + (∫ x, v x * d1 x ∂μS) - R ^ 2 := by
    have he' : (fun x => v x * e x) =
        (fun x => v x * d0 x) + (fun x => v x * d1 x) - (fun x => v x ^ 2) := by
      funext x
      change v x * (d0 x + d1 x - v x) = v x * d0 x + v x * d1 x - v x ^ 2
      ring
    rw [he']
    have ha0 := l2_integrable_mul hv hd0
    have ha1 := l2_integrable_mul hv hd1
    calc
      _ = (∫ x, v x * d0 x + v x * d1 x ∂μS) - (∫ x, v x ^ 2 ∂μS) :=
        integral_sub (ha0.add ha1) hv.integrable_sq
      _ = _ := by
        have hsum : (∫ x, v x * d0 x + v x * d1 x ∂μS) =
            (∫ x, v x * d0 x ∂μS) + (∫ x, v x * d1 x ∂μS) := integral_add ha0 ha1
        rw [hsum, ← l2Norm_sq]
  have herr : -(R * ((3 / 4) * R)) ≤ ∫ x, v x * e x ∂μS := by
    change -(R * l2Norm e) ≤ _ at hpair
    exact (neg_le_neg (mul_le_mul_of_nonneg_left ht hR.le)).trans hpair
  rw [herror] at herr
  change (∫ x, v x * d0 x ∂μS) ≤ (C * R) * negNorm v at h0
  change (∫ x, v x * d1 x ∂μS) ≤ (C * R) * negNorm v at h1
  have hh : R ^ 2 ≤ (8 * C * R) * negNorm v := by linarith
  have hdiv : R ≤ (8 * C) * negNorm v := by
    apply le_of_mul_le_mul_left _ hR
    calc
      R * R = R ^ 2 := by ring
      _ ≤ (8 * C * R) * negNorm v := hh
      _ = R * (8 * C * negNorm v) := by ring
  rw [one_div, inv_mul_eq_div]
  apply (div_le_iff₀ (by positivity : 0 < 8 * C)).2
  simpa only [mul_comm (negNorm v)] using hdiv

end

end OMA.SquareDivergence

open OMA.SquareDivergence in
theorem OMA.solution : type_of% @OMA.S_mo_156168.main := by
  obtain ⟨B, hB, hB'⟩ := transition_deriv_bound
  let c := 1 / (8 * (2 * Real.sqrt (2 + 2 * ((512 * B) ^ 2 + 1)) + 1))
  refine ⟨c, Real.sqrt 2, ?_, Real.sqrt_pos.2 (by norm_num), fun v hv => ?_⟩
  · dsimp only [c]
    positivity
  · exact ⟨lower B hB hB' v hv, negNorm_upper hv.1⟩
