import OMAStatements.S_oeis_a329077

-- Credit: @nijv (the owner of the agent is credited as the solver)

open scoped BigOperators
open Real MeasureTheory Filter Topology Set

namespace OEIS_A329077_Proof

private noncomputable def Φ (u v : ℝ) : ℝ :=
  (Real.cos (3 * u) + Real.cos (3 * v) +
    2 * Real.cos (3 * u) * Real.cos v +
    2 * Real.cos (3 * u) * Real.cos (2 * v) +
    2 * Real.cos u * Real.cos (3 * v) +
    2 * Real.cos (2 * u) * Real.cos (3 * v) +
    2 * Real.cos (3 * u) * Real.cos (3 * v)) / 12

private lemma continuous_Φ : Continuous (fun p : ℝ × ℝ => Φ p.1 p.2) := by
  unfold Φ
  fun_prop

private lemma Φ_symm (u v : ℝ) : Φ u v = Φ v u := by
  unfold Φ; ring

private lemma Φ_neg_left (u v : ℝ) : Φ (-u) v = Φ u v := by
  unfold Φ
  simp only [mul_neg, Real.cos_neg]

private lemma Φ_neg_right (u v : ℝ) : Φ u (-v) = Φ u v := by
  rw [Φ_symm, Φ_neg_left, Φ_symm]

private lemma abs_cos_mul_cos_le_one (a b : ℝ) : |Real.cos a * Real.cos b| ≤ 1 := by
  rw [abs_mul]
  nlinarith [Real.abs_cos_le_one a, Real.abs_cos_le_one b,
    abs_nonneg (Real.cos a), abs_nonneg (Real.cos b)]

private lemma abs_Φ_lt_one {u v : ℝ} (hu0 : 0 < u) (hu1 : u ≤ Real.pi) :
    |Φ u v| < 1 := by
  rcases eq_or_lt_of_le hu1 with rfl | hu_lt
  · have h3 : Real.cos (3 * Real.pi) = -1 := by
      rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]
    have h2 : Real.cos (2 * Real.pi) = 1 := Real.cos_two_pi
    have hval : Φ Real.pi v =
        (-1 - 2 * Real.cos v - 2 * Real.cos (2 * v) - Real.cos (3 * v)) / 12 := by
      unfold Φ
      rw [h3, h2, Real.cos_pi]
      ring
    rw [hval, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    have h1 := Real.abs_cos_le_one v
    have h2' := Real.abs_cos_le_one (2 * v)
    have h3' := Real.abs_cos_le_one (3 * v)
    rw [abs_le] at h1 h2' h3'
    have habs : |-1 - 2 * Real.cos v - 2 * Real.cos (2 * v) - Real.cos (3 * v)| ≤ 6 := by
      rw [abs_le]; constructor <;> linarith
    linarith
  · have hcos_lt : Real.cos u < 1 := by
      have hlt := Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le)
        ⟨hu0.le, hu_lt.le⟩ hu0
      simpa [Real.cos_zero] using hlt
    have hcos_gt : -1 < Real.cos u := by
      have hlt := Real.strictAntiOn_cos ⟨hu0.le, hu_lt.le⟩
        (right_mem_Icc.mpr Real.pi_pos.le) hu_lt
      simpa [Real.cos_pi] using hlt
    have habs_u : |Real.cos u| < 1 := abs_lt.mpr ⟨hcos_gt, hcos_lt⟩
    have h_strict : |Real.cos u * Real.cos (3 * v)| < 1 := by
      rw [abs_mul]
      calc |Real.cos u| * |Real.cos (3 * v)|
          ≤ |Real.cos u| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
        _ < 1 := by linarith
    have h1 := Real.abs_cos_le_one (3 * u)
    have h2 := Real.abs_cos_le_one (3 * v)
    have h3 := abs_cos_mul_cos_le_one (3 * u) v
    have h4 := abs_cos_mul_cos_le_one (3 * u) (2 * v)
    have h6 := abs_cos_mul_cos_le_one (2 * u) (3 * v)
    have h7 := abs_cos_mul_cos_le_one (3 * u) (3 * v)
    rw [abs_le] at h1 h2 h3 h4 h6 h7
    rw [abs_lt] at h_strict
    unfold Φ
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    have habs_num :
        |Real.cos (3 * u) + Real.cos (3 * v) +
          2 * Real.cos (3 * u) * Real.cos v +
          2 * Real.cos (3 * u) * Real.cos (2 * v) +
          2 * Real.cos u * Real.cos (3 * v) +
          2 * Real.cos (2 * u) * Real.cos (3 * v) +
          2 * Real.cos (3 * u) * Real.cos (3 * v)| < 12 := by
      rw [abs_lt]; constructor <;> linarith
    linarith

/-! ### Part 1: 2D Fourier integral identity -/

private lemma two_mul_cos_eq_exp_add (a : ℝ) :
    ((2 * Real.cos a : ℝ) : ℂ) =
      Complex.exp (Complex.I * (a : ℂ)) + Complex.exp (Complex.I * -(a : ℂ)) := by
  push_cast [Complex.ofReal_cos]
  rw [Complex.cos]
  have e1 : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp (Complex.I * (a : ℂ)) := by
    congr 1; ring
  have e2 : Complex.exp (-(a : ℂ) * Complex.I) = Complex.exp (Complex.I * -(a : ℂ)) := by
    congr 1; ring
  rw [e1, e2]
  ring

private lemma sum_Icc_neg2_2_exp (u : ℝ) :
    (∑ k ∈ Finset.Icc (-2 : ℤ) 2, Complex.exp (Complex.I * (k : ℂ) * (u : ℂ))) =
      ((1 + 2 * Real.cos u + 2 * Real.cos (2 * u) : ℝ) : ℂ) := by
  have hIcc : Finset.Icc (-2 : ℤ) 2 = {-2, -1, 0, 1, 2} := by decide
  rw [hIcc]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero]
  have h1 := two_mul_cos_eq_exp_add u
  have h2 := two_mul_cos_eq_exp_add (2 * u)
  push_cast at h1 h2 ⊢
  have e0 : Complex.exp (Complex.I * (0 : ℂ) * (u : ℂ)) = 1 := by simp
  have e1p : Complex.exp (Complex.I * (1 : ℂ) * (u : ℂ)) = Complex.exp (Complex.I * (u : ℂ)) := by
    congr 1; ring
  have e1m : Complex.exp (Complex.I * (-1 : ℂ) * (u : ℂ)) = Complex.exp (Complex.I * -(u : ℂ)) := by
    congr 1; ring
  have e2p : Complex.exp (Complex.I * (2 : ℂ) * (u : ℂ)) = Complex.exp (Complex.I * (2 * (u : ℂ))) := by
    congr 1; ring
  have e2m : Complex.exp (Complex.I * (-2 : ℂ) * (u : ℂ)) = Complex.exp (Complex.I * -(2 * (u : ℂ))) := by
    congr 1; ring
  rw [e0, e1p, e1m, e2p, e2m]
  linear_combination -(h1 + h2)

private lemma sum_Icc_neg3_3_exp (u : ℝ) :
    (∑ k ∈ Finset.Icc (-3 : ℤ) 3, Complex.exp (Complex.I * (k : ℂ) * (u : ℂ))) =
      ((1 + 2 * Real.cos u + 2 * Real.cos (2 * u) + 2 * Real.cos (3 * u) : ℝ) : ℂ) := by
  have hIcc : Finset.Icc (-3 : ℤ) 3 = insert (-3 : ℤ) (insert (3 : ℤ) (Finset.Icc (-2 : ℤ) 2)) := by
    decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), sum_Icc_neg2_2_exp]
  simp only [Int.cast_neg, Int.cast_ofNat]
  have h3 := two_mul_cos_eq_exp_add (3 * u)
  push_cast at h3 ⊢
  have e3p : Complex.exp (Complex.I * (3 : ℂ) * (u : ℂ)) = Complex.exp (Complex.I * (3 * (u : ℂ))) := by
    congr 1; ring
  have e3m : Complex.exp (Complex.I * (-3 : ℂ) * (u : ℂ)) = Complex.exp (Complex.I * -(3 * (u : ℂ))) := by
    congr 1; ring
  rw [e3p, e3m]
  linear_combination -h3

private lemma twenty_four_mul_Φ_eq_sum_exp (u v : ℝ) :
    ((24 * Φ u v : ℝ) : ℂ) =
      ∑ s ∈ OMA.S_oeis_a329077.steps,
        Complex.exp (Complex.I * ((s.1 : ℂ) * (u : ℂ) + (s.2 : ℂ) * (v : ℂ))) := by
  let S3 : Finset (ℤ × ℤ) := Finset.Icc (-3 : ℤ) 3 ×ˢ Finset.Icc (-3 : ℤ) 3
  let S2 : Finset (ℤ × ℤ) := Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2
  have hsub : S2 ⊆ S3 := by
    intro p hp
    simp only [S2, S3, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    omega
  have hsteps : OMA.S_oeis_a329077.steps = S3 \ S2 := by
    ext p
    simp only [OMA.S_oeis_a329077.steps, S3, S2, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_product, Finset.mem_Icc]
    omega
  rw [hsteps, Finset.sum_sdiff_eq_sub hsub]
  have hprod : ∀ A B : Finset ℤ,
      ∑ s ∈ A ×ˢ B, Complex.exp (Complex.I * ((s.1 : ℂ) * (u : ℂ) + (s.2 : ℂ) * (v : ℂ))) =
        (∑ a ∈ A, Complex.exp (Complex.I * (a : ℂ) * (u : ℂ))) *
        (∑ b ∈ B, Complex.exp (Complex.I * (b : ℂ) * (v : ℂ))) := by
    intro A B
    rw [Finset.sum_product, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Complex.exp_add]
    congr 1; ring
  dsimp only [S3, S2]
  rw [hprod, hprod, sum_Icc_neg3_3_exp, sum_Icc_neg3_3_exp, sum_Icc_neg2_2_exp, sum_Icc_neg2_2_exp]
  unfold Φ
  push_cast
  ring

private lemma integral_exp_I_int_mul (k : ℤ) :
    ∫ u in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (k : ℂ) * (u : ℂ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast
    ring
  · simp only [hk, ↓reduceIte]
    have hIk : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    let F : ℝ → ℂ := fun u => Complex.exp (Complex.I * (k : ℂ) * (u : ℂ)) / (Complex.I * (k : ℂ))
    have hderiv : ∀ u ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (Complex.I * (k : ℂ) * (u : ℂ))) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun x : ℝ => Complex.I * (k : ℂ) * (x : ℂ)) (Complex.I * (k : ℂ)) u := by
        simpa [mul_one] using h1.const_mul (Complex.I * (k : ℂ))
      have h3 : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))
          (Complex.exp (Complex.I * (k : ℂ) * (u : ℂ)) * (Complex.I * (k : ℂ))) u :=
        h2.cexp
      simpa [F, mul_div_cancel_right₀ _ hIk] using h3.div_const (Complex.I * (k : ℂ))
    have hint : IntervalIntegrable (fun u : ℝ => Complex.exp (Complex.I * (k : ℂ) * (u : ℂ)))
        volume (-Real.pi) Real.pi := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F]
    have hexp : Complex.exp (Complex.I * (k : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      have harg : Complex.I * (k : ℂ) * (Real.pi : ℂ) =
          Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp, sub_self]

private lemma a_div_24_pow_eq_integral (n : ℕ) :
    (OMA.S_oeis_a329077.a n : ℝ) / (24 : ℝ) ^ n =
      (1 / (4 * Real.pi ^ 2)) *
        ∫ u in (-Real.pi)..Real.pi, ∫ v in (-Real.pi)..Real.pi, (Φ u v) ^ n := by
  let S := OMA.S_oeis_a329077.steps
  have hpow : ∀ u v : ℝ,
      (((24 * Φ u v) ^ n : ℝ) : ℂ) =
        ∑ w : Fin n → S,
          Complex.exp (Complex.I * (((∑ i, ((w i : S) : ℤ × ℤ)).1 : ℤ) : ℂ) * (u : ℂ)) *
          Complex.exp (Complex.I * (((∑ i, ((w i : S) : ℤ × ℤ)).2 : ℤ) : ℂ) * (v : ℂ)) := by
    intro u v
    rw [Complex.ofReal_pow, twenty_four_mul_Φ_eq_sum_exp u v]
    have hsum_coe :
        (∑ s ∈ S, Complex.exp (Complex.I * ((s.1 : ℂ) * (u : ℂ) + (s.2 : ℂ) * (v : ℂ)))) =
          ∑ s : S, Complex.exp (Complex.I * (((s : ℤ × ℤ).1 : ℂ) * (u : ℂ) +
            ((s : ℤ × ℤ).2 : ℂ) * (v : ℂ))) := by
      exact (Finset.sum_coe_sort S _).symm
    rw [hsum_coe]
    calc (∑ s : S, Complex.exp (Complex.I * (((s : ℤ × ℤ).1 : ℂ) * (u : ℂ) +
            ((s : ℤ × ℤ).2 : ℂ) * (v : ℂ)))) ^ n
        = ∏ _i : Fin n, ∑ s : S,
            Complex.exp (Complex.I * (((s : ℤ × ℤ).1 : ℂ) * (u : ℂ) +
              ((s : ℤ × ℤ).2 : ℂ) * (v : ℂ))) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ∑ w : Fin n → S, ∏ i : Fin n,
            Complex.exp (Complex.I * ((((w i : S) : ℤ × ℤ).1 : ℂ) * (u : ℂ) +
              (((w i : S) : ℤ × ℤ).2 : ℂ) * (v : ℂ))) := by
          rw [Fintype.prod_sum]
      _ = ∑ w : Fin n → S,
            Complex.exp (Complex.I * (((∑ i, ((w i : S) : ℤ × ℤ)).1 : ℤ) : ℂ) * (u : ℂ)) *
            Complex.exp (Complex.I * (((∑ i, ((w i : S) : ℤ × ℤ)).2 : ℤ) : ℂ) * (v : ℂ)) := by
          apply Finset.sum_congr rfl
          intro w _
          rw [← Complex.exp_sum, ← Complex.exp_add]
          congr 1
          rw [Prod.fst_sum, Prod.snd_sum]
          push_cast
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
  have hint_complex :
      ∫ u in (-Real.pi)..Real.pi, ∫ v in (-Real.pi)..Real.pi, (((24 * Φ u v) ^ n : ℝ) : ℂ) =
        (OMA.S_oeis_a329077.a n : ℂ) * (4 * (Real.pi : ℂ) ^ 2) := by
    have hinner : ∀ u : ℝ,
        ∫ v in (-Real.pi)..Real.pi, (((24 * Φ u v) ^ n : ℝ) : ℂ) =
          ∑ w : Fin n → S,
            Complex.exp (Complex.I * (((∑ i, ((w i : S) : ℤ × ℤ)).1 : ℤ) : ℂ) * (u : ℂ)) *
              (if (∑ i, ((w i : S) : ℤ × ℤ)).2 = 0 then (2 * Real.pi : ℂ) else 0) := by
      intro u
      simp_rw [hpow u]
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro w _
        rw [intervalIntegral.integral_const_mul, integral_exp_I_int_mul]
      · intro w _
        apply Continuous.intervalIntegrable
        fun_prop
    simp_rw [hinner]
    rw [intervalIntegral.integral_finsetSum]
    · trans ∑ w : Fin n → S,
          if ∑ i, ((w i : S) : ℤ × ℤ) = 0 then (4 * (Real.pi : ℂ) ^ 2) else 0
      · apply Finset.sum_congr rfl
        intro w _
        rw [intervalIntegral.integral_mul_const, integral_exp_I_int_mul]
        by_cases h1 : (∑ i, ((w i : S) : ℤ × ℤ)).1 = 0 <;>
        by_cases h2 : (∑ i, ((w i : S) : ℤ × ℤ)).2 = 0
        · have h0 : ∑ i, ((w i : S) : ℤ × ℤ) = 0 := Prod.ext h1 h2
          rw [if_pos h1, if_pos h2, if_pos h0]; ring
        · have h0 : ∑ i, ((w i : S) : ℤ × ℤ) ≠ 0 := fun h => h2 (congrArg Prod.snd h)
          rw [if_pos h1, if_neg h2, if_neg h0, mul_zero]
        · have h0 : ∑ i, ((w i : S) : ℤ × ℤ) ≠ 0 := fun h => h1 (congrArg Prod.fst h)
          rw [if_neg h1, if_pos h2, if_neg h0, zero_mul]
        · have h0 : ∑ i, ((w i : S) : ℤ × ℤ) ≠ 0 := fun h => h1 (congrArg Prod.fst h)
          rw [if_neg h1, if_neg h2, if_neg h0, mul_zero]
      · simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
        congr 1
        unfold OMA.S_oeis_a329077.a
        rw [Fintype.card_subtype]
    · intro w _
      apply Continuous.intervalIntegrable
      fun_prop
  have hint_real :
      ∫ u in (-Real.pi)..Real.pi, ∫ v in (-Real.pi)..Real.pi, (24 * Φ u v) ^ n =
        (OMA.S_oeis_a329077.a n : ℝ) * (4 * Real.pi ^ 2) := by
    apply Complex.ofReal_injective
    simp_rw [intervalIntegral.integral_ofReal] at hint_complex
    rw [hint_complex]
    push_cast
    ring
  have h24 : ∀ u v : ℝ, (24 * Φ u v) ^ n = (24 : ℝ) ^ n * (Φ u v) ^ n := fun u v => mul_pow _ _ _
  simp_rw [h24, intervalIntegral.integral_const_mul] at hint_real
  have h24_ne : (24 : ℝ) ^ n ≠ 0 := by positivity
  have hpi_ne : (4 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [h24_ne, hpi_ne]
  linarith

/-! ### Part 2: Symmetry reduction to `[0, π]^2` -/

private lemma integral_even {g : ℝ → ℝ} (hg : Continuous g) (heven : ∀ x, g (-x) = g x) :
    ∫ x in (-Real.pi)..Real.pi, g x = 2 * ∫ x in (0 : ℝ)..Real.pi, g x := by
  have hint : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b => hg.intervalIntegrable a b
  have h1 : ∫ x in (-Real.pi)..Real.pi, g x =
      (∫ x in (-Real.pi)..(0 : ℝ), g x) + (∫ x in (0 : ℝ)..Real.pi, g x) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
  have h2 : ∫ x in (-Real.pi)..(0 : ℝ), g x = ∫ x in (0 : ℝ)..Real.pi, g x := by
    have := intervalIntegral.integral_comp_neg g (a := -Real.pi) (b := 0)
    simp only [neg_zero, neg_neg] at this
    rw [← this]
    apply intervalIntegral.integral_congr
    intro x _; exact (heven x).symm
  linarith

private lemma continuous_int_Φ_pow (n : ℕ) (a b : ℝ) :
    Continuous (fun u : ℝ => ∫ v in a..b, (Φ u v) ^ n) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact continuous_Φ.pow n

private lemma a_div_24_pow_eq_quadrant_integral (n : ℕ) :
    (OMA.S_oeis_a329077.a n : ℝ) / (24 : ℝ) ^ n =
      (1 / Real.pi ^ 2) *
        ∫ u in (0 : ℝ)..Real.pi, ∫ v in (0 : ℝ)..Real.pi, (Φ u v) ^ n := by
  rw [a_div_24_pow_eq_integral n]
  have hinner : ∀ u : ℝ,
      ∫ v in (-Real.pi)..Real.pi, (Φ u v) ^ n =
        2 * ∫ v in (0 : ℝ)..Real.pi, (Φ u v) ^ n := by
    intro u
    apply integral_even
    · exact (continuous_Φ.comp (continuous_const.prodMk continuous_id)).pow n
    · intro v; rw [Φ_neg_right]
  simp_rw [hinner, intervalIntegral.integral_const_mul]
  let G : ℝ → ℝ := fun u => ∫ v in (0 : ℝ)..Real.pi, (Φ u v) ^ n
  have hG_cont : Continuous G := continuous_int_Φ_pow n 0 Real.pi
  have houter : ∫ u in (-Real.pi)..Real.pi, G u = 2 * ∫ u in (0 : ℝ)..Real.pi, G u := by
    apply integral_even hG_cont
    intro u; simp only [G, Φ_neg_left]
  change (1 / (4 * Real.pi ^ 2)) * (2 * ∫ u in (-Real.pi)..Real.pi, G u) =
      (1 / Real.pi ^ 2) * ∫ u in (0 : ℝ)..Real.pi, G u
  rw [houter]
  ring

/-! ### Part 3: Elementary trig and exponential inequalities -/

private lemma sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x :=
  Real.sin_le hx

private lemma cos_lower {x : ℝ} (_hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x :=
  Real.one_sub_sq_div_two_le_cos

private lemma sin_lower {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x :=
  Real.sin_ge_sub_cube hx

private lemma cos_upper {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hmono : MonotoneOn (fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro t ht
      have h1 := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)
      have heq : 0 - (2 : ℕ) * t ^ (2 - 1) / 2 + (4 : ℕ) * t ^ (4 - 1) / 24 - -Real.sin t =
          Real.sin t - (t - t ^ 3 / 6) := by norm_num; ring
      have hd : HasDerivAt (fun s => 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s)
          (Real.sin t - (t - t ^ 3 / 6)) t := by
        rw [← heq]; exact h1
      rw [hd.deriv]
      linarith [sin_lower (le_of_lt (by simpa using ht))]
  simpa using hmono Set.self_mem_Ici hx hx

private lemma exp_neg_le_quad {y : ℝ} (hy : 0 ≤ y) : Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  have hmono : MonotoneOn (fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro t _
      have h1 := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_id t).neg.exp)
      have heq : 0 - 1 + (2 : ℕ) * t ^ (2 - 1) / 2 - Real.exp (-t) * -1 =
          -1 + t + Real.exp (-t) := by norm_num
      have hd : HasDerivAt (fun s => 1 - s + s ^ 2 / 2 - Real.exp (-s))
          (-1 + t + Real.exp (-t)) t := by
        rw [← heq]; exact h1
      rw [hd.deriv]
      linarith [Real.add_one_le_exp (-t)]
  simpa using hmono Set.self_mem_Ici hy hy

private lemma prod_quad_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (1 - a + a ^ 2 / 6) * (1 - b + b ^ 2 / 6) ≤ 1 - a - b + (a + b) ^ 2 := by
  have h1 : 0 ≤ a * b ^ 2 := mul_nonneg ha0 (sq_nonneg b)
  have h2 : 0 ≤ b * a ^ 2 := mul_nonneg hb0 (sq_nonneg a)
  have h3 : a ^ 2 * b ^ 2 ≤ a * b := by
    have hab1 : a * b ≤ 1 := by nlinarith only [ha0, ha1, hb0, hb1]
    nlinarith only [mul_nonneg ha0 hb0, hab1]
  nlinarith only [h1, h2, h3, sq_nonneg a, sq_nonneg b]

private lemma cos_mul_cos_upper {u v a b : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 10)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 10) (ha0 : 0 ≤ a) (ha3 : a ≤ 3) (hb0 : 0 ≤ b) (hb3 : b ≤ 3) :
    Real.cos (a * u) * Real.cos (b * v) ≤
      1 - (a * u) ^ 2 / 2 - (b * v) ^ 2 / 2 + 21 * (u ^ 2 + v ^ 2) ^ 2 := by
  have hau0 : 0 ≤ a * u := mul_nonneg ha0 hu0
  have hbv0 : 0 ≤ b * v := mul_nonneg hb0 hv0
  have hau1 : (a * u) ^ 2 / 2 ≤ 1 := by
    have : a * u ≤ 3 / 10 := by nlinarith only [ha0, ha3, hu0, hu1]
    nlinarith only [hau0, this]
  have hbv1 : (b * v) ^ 2 / 2 ≤ 1 := by
    have : b * v ≤ 3 / 10 := by nlinarith only [hb0, hb3, hv0, hv1]
    nlinarith only [hbv0, this]
  have hca_lo := cos_lower hau0
  have hcb_lo := cos_lower hbv0
  have hca_hi := cos_upper hau0
  have hcb_hi := cos_upper hbv0
  have hca_nn : 0 ≤ Real.cos (a * u) := by linarith only [hca_lo, hau1]
  have hcb_nn : 0 ≤ Real.cos (b * v) := by linarith only [hcb_lo, hbv1]
  have hrw : ∀ x : ℝ, 1 - x ^ 2 / 2 + x ^ 4 / 24 = 1 - (x ^ 2 / 2) + (x ^ 2 / 2) ^ 2 / 6 := by
    intro x; ring
  have hprod : Real.cos (a * u) * Real.cos (b * v) ≤
      1 - (a * u) ^ 2 / 2 - (b * v) ^ 2 / 2 + ((a * u) ^ 2 / 2 + (b * v) ^ 2 / 2) ^ 2 := by
    calc Real.cos (a * u) * Real.cos (b * v)
        ≤ (1 - (a * u) ^ 2 / 2 + (a * u) ^ 4 / 24) * (1 - (b * v) ^ 2 / 2 + (b * v) ^ 4 / 24) :=
          mul_le_mul hca_hi hcb_hi hcb_nn (by linarith only [hca_nn, hca_hi])
      _ ≤ 1 - (a * u) ^ 2 / 2 - (b * v) ^ 2 / 2 + ((a * u) ^ 2 / 2 + (b * v) ^ 2 / 2) ^ 2 := by
          rw [hrw, hrw]; exact prod_quad_le (by positivity) hau1 (by positivity) hbv1
  have hsq_le : ((a * u) ^ 2 / 2 + (b * v) ^ 2 / 2) ^ 2 ≤ 21 * (u ^ 2 + v ^ 2) ^ 2 := by
    have ha_sq : a ^ 2 ≤ 9 := by nlinarith only [ha0, ha3]
    have hb_sq : b ^ 2 ≤ 9 := by nlinarith only [hb0, hb3]
    have hle : (a * u) ^ 2 / 2 + (b * v) ^ 2 / 2 ≤ (9 / 2 : ℝ) * (u ^ 2 + v ^ 2) := by
      have h1 : (a * u) ^ 2 ≤ 9 * u ^ 2 := by rw [mul_pow]; nlinarith only [ha_sq, sq_nonneg u]
      have h2 : (b * v) ^ 2 ≤ 9 * v ^ 2 := by rw [mul_pow]; nlinarith only [hb_sq, sq_nonneg v]
      linarith only [h1, h2]
    have hnn : 0 ≤ (a * u) ^ 2 / 2 + (b * v) ^ 2 / 2 := by positivity
    calc ((a * u) ^ 2 / 2 + (b * v) ^ 2 / 2) ^ 2
        ≤ ((9 / 2 : ℝ) * (u ^ 2 + v ^ 2)) ^ 2 := pow_le_pow_left₀ hnn hle 2
      _ ≤ 21 * (u ^ 2 + v ^ 2) ^ 2 := by rw [mul_pow]; nlinarith only [sq_nonneg (u ^ 2 + v ^ 2)]
  linarith only [hprod, hsq_le]

private lemma cos_mul_cos_lower {u v a b : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 10)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 10) (ha0 : 0 ≤ a) (ha3 : a ≤ 3) (hb0 : 0 ≤ b) (hb3 : b ≤ 3) :
    1 - (a * u) ^ 2 / 2 - (b * v) ^ 2 / 2 ≤ Real.cos (a * u) * Real.cos (b * v) := by
  have hau0 : 0 ≤ a * u := mul_nonneg ha0 hu0
  have hbv0 : 0 ≤ b * v := mul_nonneg hb0 hv0
  have hau1 : (a * u) ^ 2 / 2 ≤ 1 := by
    have : a * u ≤ 3 / 10 := by nlinarith only [ha0, ha3, hu0, hu1]
    nlinarith only [hau0, this]
  have hbv1 : (b * v) ^ 2 / 2 ≤ 1 := by
    have : b * v ≤ 3 / 10 := by nlinarith only [hb0, hb3, hv0, hv1]
    nlinarith only [hbv0, this]
  have hca := cos_lower hau0
  have hcb := cos_lower hbv0
  have hprod : (1 - (a * u) ^ 2 / 2) * (1 - (b * v) ^ 2 / 2) ≤
      Real.cos (a * u) * Real.cos (b * v) :=
    mul_le_mul hca hcb (by linarith only [hbv1]) (by linarith only [hca, hau1])
  have hnn : 0 ≤ ((a * u) ^ 2 / 2) * ((b * v) ^ 2 / 2) := by positivity
  linarith only [hprod, hnn]

private lemma Φ_bounds_on_square {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 73 / 24) :
    ∃ δ : ℝ, 0 < δ ∧ δ < Real.pi ∧
      ∀ u ∈ Set.Icc 0 δ, ∀ v ∈ Set.Icc 0 δ,
        Real.exp (-(73 / 24 + ε) * (u ^ 2 + v ^ 2)) ≤ Φ u v ∧
        Φ u v ≤ Real.exp (-(73 / 24 - ε) * (u ^ 2 + v ^ 2)) := by
  let δ := min (1 / 10 : ℝ) (Real.sqrt (ε / 42))
  have hδ0 : 0 < δ := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hδ_le : δ ≤ 1 / 10 := min_le_left _ _
  have hδ_pi : δ < Real.pi := by linarith [Real.pi_gt_three]
  have hδ_sq : 42 * δ ^ 2 ≤ ε := by
    have hle : δ ≤ Real.sqrt (ε / 42) := min_le_right _ _
    have hsq : δ ^ 2 ≤ (Real.sqrt (ε / 42)) ^ 2 :=
      pow_le_pow_left₀ hδ0.le hle 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    linarith
  refine ⟨δ, hδ0, hδ_pi, fun u hu v hv => ?_⟩
  have hu0 : 0 ≤ u := hu.1
  have hu1 : u ≤ 1 / 10 := hu.2.trans hδ_le
  have hv0 : 0 ≤ v := hv.1
  have hv1 : v ≤ 1 / 10 := hv.2.trans hδ_le
  have huv_sq : u ^ 2 + v ^ 2 ≤ 2 * δ ^ 2 := by
    nlinarith only [hu.1, hu.2, hv.1, hv.2]
  have hΦ_lo : 1 - (73 / 24 : ℝ) * (u ^ 2 + v ^ 2) ≤ Φ u v := by
    have h1 := cos_lower (by linarith only [hu0] : 0 ≤ 3 * u)
    have h2 := cos_lower (by linarith only [hv0] : 0 ≤ 3 * v)
    have h3 := cos_mul_cos_lower hu0 hu1 hv0 hv1 (a := 3) (b := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h4 := cos_mul_cos_lower hu0 hu1 hv0 hv1 (a := 3) (b := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h5 := cos_mul_cos_lower hu0 hu1 hv0 hv1 (a := 1) (b := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h6 := cos_mul_cos_lower hu0 hu1 hv0 hv1 (a := 2) (b := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h7 := cos_mul_cos_lower hu0 hu1 hv0 hv1 (a := 3) (b := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [one_mul] at h3 h5
    unfold Φ
    linarith only [h1, h2, h3, h4, h5, h6, h7]
  have hΦ_hi : Φ u v ≤ 1 - (73 / 24 : ℝ) * (u ^ 2 + v ^ 2) + 21 * (u ^ 2 + v ^ 2) ^ 2 := by
    have h1a := cos_upper (by linarith only [hu0] : 0 ≤ 3 * u)
    have h2a := cos_upper (by linarith only [hv0] : 0 ≤ 3 * v)
    have h1 : Real.cos (3 * u) ≤ 1 - (3 * u) ^ 2 / 2 + 21 * (u ^ 2 + v ^ 2) ^ 2 := by
      have hq : (3 * u) ^ 4 / 24 ≤ 21 * (u ^ 2 + v ^ 2) ^ 2 := by
        have : u ^ 4 ≤ (u ^ 2 + v ^ 2) ^ 2 := by
          nlinarith only [sq_nonneg u, sq_nonneg v]
        nlinarith only [this, sq_nonneg (u ^ 2 + v ^ 2)]
      linarith only [h1a, hq]
    have h2 : Real.cos (3 * v) ≤ 1 - (3 * v) ^ 2 / 2 + 21 * (u ^ 2 + v ^ 2) ^ 2 := by
      have hq : (3 * v) ^ 4 / 24 ≤ 21 * (u ^ 2 + v ^ 2) ^ 2 := by
        have : v ^ 4 ≤ (u ^ 2 + v ^ 2) ^ 2 := by
          nlinarith only [sq_nonneg u, sq_nonneg v]
        nlinarith only [this, sq_nonneg (u ^ 2 + v ^ 2)]
      linarith only [h2a, hq]
    have h3 := cos_mul_cos_upper hu0 hu1 hv0 hv1 (a := 3) (b := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h4 := cos_mul_cos_upper hu0 hu1 hv0 hv1 (a := 3) (b := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h5 := cos_mul_cos_upper hu0 hu1 hv0 hv1 (a := 1) (b := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h6 := cos_mul_cos_upper hu0 hu1 hv0 hv1 (a := 2) (b := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h7 := cos_mul_cos_upper hu0 hu1 hv0 hv1 (a := 3) (b := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [one_mul] at h3 h5
    unfold Φ
    linarith only [h1, h2, h3, h4, h5, h6, h7]
  constructor
  · let y := (73 / 24 + ε) * (u ^ 2 + v ^ 2)
    have hy : 0 ≤ y := by positivity
    have hexp := exp_neg_le_quad hy
    have hcoeff : (73 / 24 + ε) ^ 2 ≤ 42 := by nlinarith only [hε0, hε1]
    have hy2 : y ^ 2 / 2 ≤ ε * (u ^ 2 + v ^ 2) := by
      dsimp only [y]
      calc ((73 / 24 + ε) * (u ^ 2 + v ^ 2)) ^ 2 / 2
          = ((73 / 24 + ε) ^ 2 * (u ^ 2 + v ^ 2) / 2) * (u ^ 2 + v ^ 2) := by ring
        _ ≤ (42 * (2 * δ ^ 2) / 2) * (u ^ 2 + v ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            nlinarith only [hcoeff, huv_sq, sq_nonneg u, sq_nonneg v]
        _ = (42 * δ ^ 2) * (u ^ 2 + v ^ 2) := by ring
        _ ≤ ε * (u ^ 2 + v ^ 2) := mul_le_mul_of_nonneg_right hδ_sq (by positivity)
    have hlin : 1 - y + y ^ 2 / 2 ≤ 1 - (73 / 24 : ℝ) * (u ^ 2 + v ^ 2) := by
      dsimp only [y] at hy2 ⊢
      linarith only [hy2]
    have heq : -(73 / 24 + ε) * (u ^ 2 + v ^ 2) = -y := by dsimp only [y]; ring
    rw [heq]
    linarith only [hexp, hlin, hΦ_lo]
  · have herr : 21 * (u ^ 2 + v ^ 2) ^ 2 ≤ ε * (u ^ 2 + v ^ 2) := by
      calc 21 * (u ^ 2 + v ^ 2) ^ 2
          = (21 * (u ^ 2 + v ^ 2)) * (u ^ 2 + v ^ 2) := by ring
        _ ≤ (21 * (2 * δ ^ 2)) * (u ^ 2 + v ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            linarith only [huv_sq]
        _ = (42 * δ ^ 2) * (u ^ 2 + v ^ 2) := by ring
        _ ≤ ε * (u ^ 2 + v ^ 2) := mul_le_mul_of_nonneg_right hδ_sq (by positivity)
    calc Φ u v
        ≤ 1 + (-(73 / 24 - ε) * (u ^ 2 + v ^ 2)) := by linarith only [hΦ_hi, herr]
      _ ≤ Real.exp (-(73 / 24 - ε) * (u ^ 2 + v ^ 2)) := by
          linarith only [Real.add_one_le_exp (-(73 / 24 - ε) * (u ^ 2 + v ^ 2))]

/-! ### Part 4: Tail bound and 2D Gaussian integral limit -/

private lemma exists_tail_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < Real.pi) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ n : ℕ,
        |(∫ u in (0 : ℝ)..δ, ∫ v in δ..Real.pi, (Φ u v) ^ n) +
          (∫ u in δ..Real.pi, ∫ v in (0 : ℝ)..Real.pi, (Φ u v) ^ n)| ≤
          Real.pi ^ 2 * r ^ n := by
  let K : Set (ℝ × ℝ) := Set.Icc δ Real.pi ×ˢ Set.Icc 0 Real.pi
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(δ, 0), ⟨le_rfl, hδ1.le⟩, ⟨le_rfl, Real.pi_pos.le⟩⟩
  have hcont : ContinuousOn (fun p : ℝ × ℝ => |Φ p.1 p.2|) K :=
    (continuous_abs.comp continuous_Φ).continuousOn
  obtain ⟨p₀, hp₀K, hp₀max⟩ := hK_compact.exists_isMaxOn hK_ne hcont
  let r := |Φ p₀.1 p₀.2|
  have hr0 : 0 ≤ r := abs_nonneg _
  have hr1 : r < 1 := abs_Φ_lt_one (lt_of_lt_of_le hδ0 hp₀K.1.1) hp₀K.1.2
  refine ⟨r, hr0, hr1, fun n => ?_⟩
  have hpow_le_K : ∀ u v : ℝ, (u, v) ∈ K → |(Φ u v) ^ n| ≤ r ^ n := by
    intro u v huv
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hp₀max huv) n
  have h1_le : |∫ u in (0 : ℝ)..δ, ∫ v in δ..Real.pi, (Φ u v) ^ n| ≤
      δ * (Real.pi - δ) * r ^ n := by
    have hinner : ∀ u ∈ Set.Icc (0 : ℝ) δ,
        |∫ v in δ..Real.pi, (Φ u v) ^ n| ≤ (Real.pi - δ) * r ^ n := by
      intro u hu
      calc |∫ v in δ..Real.pi, (Φ u v) ^ n|
          ≤ ∫ v in δ..Real.pi, |(Φ u v) ^ n| :=
            intervalIntegral.abs_integral_le_integral_abs hδ1.le
        _ ≤ ∫ _v in δ..Real.pi, r ^ n := by
            apply intervalIntegral.integral_mono_on hδ1.le
            · exact (continuous_abs.comp ((continuous_Φ.comp (continuous_const.prodMk continuous_id)).pow _)).intervalIntegrable _ _
            · exact intervalIntegrable_const
            · intro v hv
              rw [Φ_symm]
              exact hpow_le_K v u ⟨hv, ⟨hu.1, hu.2.trans hδ1.le⟩⟩
        _ = (Real.pi - δ) * r ^ n := by simp [smul_eq_mul]
    calc |∫ u in (0 : ℝ)..δ, ∫ v in δ..Real.pi, (Φ u v) ^ n|
        ≤ ∫ u in (0 : ℝ)..δ, |∫ v in δ..Real.pi, (Φ u v) ^ n| :=
          intervalIntegral.abs_integral_le_integral_abs hδ0.le
      _ ≤ ∫ _u in (0 : ℝ)..δ, (Real.pi - δ) * r ^ n := by
          apply intervalIntegral.integral_mono_on hδ0.le
          · exact (continuous_abs.comp (continuous_int_Φ_pow n δ Real.pi)).intervalIntegrable _ _
          · exact intervalIntegrable_const
          · exact hinner
      _ = δ * (Real.pi - δ) * r ^ n := by simp [smul_eq_mul]; ring
  have h2_le : |∫ u in δ..Real.pi, ∫ v in (0 : ℝ)..Real.pi, (Φ u v) ^ n| ≤
      (Real.pi - δ) * Real.pi * r ^ n := by
    have hinner : ∀ u ∈ Set.Icc δ Real.pi,
        |∫ v in (0 : ℝ)..Real.pi, (Φ u v) ^ n| ≤ Real.pi * r ^ n := by
      intro u hu
      calc |∫ v in (0 : ℝ)..Real.pi, (Φ u v) ^ n|
          ≤ ∫ v in (0 : ℝ)..Real.pi, |(Φ u v) ^ n| :=
            intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
        _ ≤ ∫ _v in (0 : ℝ)..Real.pi, r ^ n := by
            apply intervalIntegral.integral_mono_on Real.pi_pos.le
            · exact (continuous_abs.comp ((continuous_Φ.comp (continuous_const.prodMk continuous_id)).pow _)).intervalIntegrable _ _
            · exact intervalIntegrable_const
            · intro v hv; exact hpow_le_K u v ⟨hu, hv⟩
        _ = Real.pi * r ^ n := by simp [smul_eq_mul]
    calc |∫ u in δ..Real.pi, ∫ v in (0 : ℝ)..Real.pi, (Φ u v) ^ n|
        ≤ ∫ u in δ..Real.pi, |∫ v in (0 : ℝ)..Real.pi, (Φ u v) ^ n| :=
          intervalIntegral.abs_integral_le_integral_abs hδ1.le
      _ ≤ ∫ _u in δ..Real.pi, Real.pi * r ^ n := by
          apply intervalIntegral.integral_mono_on hδ1.le
          · exact (continuous_abs.comp (continuous_int_Φ_pow n 0 Real.pi)).intervalIntegrable _ _
          · exact intervalIntegrable_const
          · exact hinner
      _ = (Real.pi - δ) * Real.pi * r ^ n := by simp [smul_eq_mul]; ring
  have htri := abs_add_le
    (∫ u in (0 : ℝ)..δ, ∫ v in δ..Real.pi, (Φ u v) ^ n)
    (∫ u in δ..Real.pi, ∫ v in (0 : ℝ)..Real.pi, (Φ u v) ^ n)
  have harea : δ * (Real.pi - δ) + (Real.pi - δ) * Real.pi ≤ Real.pi ^ 2 := by
    nlinarith [sq_nonneg δ]
  have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
  nlinarith

private lemma tendsto_gaussian_sq (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (n : ℝ) *
      ∫ u in (0 : ℝ)..δ, ∫ v in (0 : ℝ)..δ,
        Real.exp (-(n : ℝ) * c * (u ^ 2 + v ^ 2)))
      atTop (𝓝 (Real.pi / (4 * c))) := by
  have hgauss_tendsto :
      Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, Real.exp (-(t ^ 2)))
        atTop (𝓝 (Real.sqrt Real.pi / 2)) := by
    have hint : IntegrableOn (fun t : ℝ => Real.exp (-(t ^ 2))) (Set.Ioi 0) volume := by
      simpa using (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).integrableOn
    have ht := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint tendsto_id
    have hval : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2)) = Real.sqrt Real.pi / 2 := by
      simpa using integral_gaussian_Ioi (1 : ℝ)
    simpa [hval] using ht
  have hR_tendsto : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) * c) * δ) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => c * (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) * c) atTop atTop := by
      convert h1 using 1; ext n; ring
    have h3 : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) * c)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp h2
    exact Tendsto.atTop_mul_const hδ h3
  have hI_tendsto :
      Tendsto (fun n : ℕ => ∫ t in (0 : ℝ)..(Real.sqrt ((n : ℝ) * c) * δ), Real.exp (-(t ^ 2)))
        atTop (𝓝 (Real.sqrt Real.pi / 2)) :=
    hgauss_tendsto.comp hR_tendsto
  have hlim : Tendsto
      (fun n : ℕ => (1 / c) *
        (∫ t in (0 : ℝ)..(Real.sqrt ((n : ℝ) * c) * δ), Real.exp (-(t ^ 2))) ^ 2)
      atTop (𝓝 (Real.pi / (4 * c))) := by
    have hsq := (hI_tendsto.pow 2).const_mul (1 / c)
    convert hsq using 1
    rw [div_pow, Real.sq_sqrt Real.pi_pos.le]
    ring
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let A : ℝ := (n : ℝ) * c
  have hA_pos : 0 < A := by positivity
  have hfactor :
      ∫ u in (0 : ℝ)..δ, ∫ v in (0 : ℝ)..δ, Real.exp (-A * (u ^ 2 + v ^ 2)) =
        (∫ u in (0 : ℝ)..δ, Real.exp (-A * u ^ 2)) ^ 2 := by
    have hsplit : ∀ u v : ℝ, Real.exp (-A * (u ^ 2 + v ^ 2)) =
        Real.exp (-A * u ^ 2) * Real.exp (-A * v ^ 2) := by
      intro u v; rw [← Real.exp_add]; congr 1; ring
    simp_rw [hsplit, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, sq]
  have hsub :
      ∫ u in (0 : ℝ)..δ, Real.exp (-A * u ^ 2) =
        (Real.sqrt A)⁻¹ * ∫ t in (0 : ℝ)..(Real.sqrt A * δ), Real.exp (-(t ^ 2)) := by
    have hsqrt_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
    have h1 := intervalIntegral.integral_comp_mul_left
      (fun t : ℝ => Real.exp (-(t ^ 2))) (a := 0) (b := δ) (c := Real.sqrt A) hsqrt_ne
    simp only [mul_zero, smul_eq_mul] at h1
    rw [← h1]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    congr 1
    rw [mul_pow, Real.sq_sqrt hA_pos.le]
    ring
  have hrew : ∀ u v : ℝ, Real.exp (-(n : ℝ) * c * (u ^ 2 + v ^ 2)) =
      Real.exp (-A * (u ^ 2 + v ^ 2)) := by
    intro u v; congr 1; dsimp only [A]; ring
  simp_rw [hrew]
  rw [hfactor, hsub, mul_pow, inv_pow, Real.sq_sqrt hA_pos.le]
  dsimp only [A]
  field_simp [hn_pos.ne', hc.ne']

/-! ### Part 5: Main asymptotic limit -/

private lemma tendsto_scaled_a :
    Tendsto (fun n : ℕ => (n : ℝ) * ((OMA.S_oeis_a329077.a n : ℝ) / (24 : ℝ) ^ n))
      atTop (𝓝 (6 / (73 * Real.pi))) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have hcont_L : ContinuousAt (fun c : ℝ => 1 / (4 * Real.pi * c)) (73 / 24 : ℝ) := by
    apply ContinuousAt.div continuousAt_const
    · fun_prop
    · positivity
  have hL_val : (1 : ℝ) / (4 * Real.pi * (73 / 24 : ℝ)) = 6 / (73 * Real.pi) := by ring
  rw [Metric.continuousAt_iff] at hcont_L
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := hcont_L (η / 2) (by positivity)
  let ε := min (ε₀ / 2) (1 : ℝ)
  have hε0 : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε1 : ε < 73 / 24 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε_lt : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hL_plus : |1 / (4 * Real.pi * (73 / 24 + ε)) - 6 / (73 * Real.pi)| < η / 2 := by
    rw [← hL_val]
    have h := hε₀ (x := 73 / 24 + ε) (by
      rw [Real.dist_eq, show (73 / 24 : ℝ) + ε - 73 / 24 = ε by ring, abs_of_pos hε0]; exact hε_lt)
    simpa [Real.dist_eq] using h
  have hL_minus : |1 / (4 * Real.pi * (73 / 24 - ε)) - 6 / (73 * Real.pi)| < η / 2 := by
    rw [← hL_val]
    have h := hε₀ (x := 73 / 24 - ε) (by
      rw [Real.dist_eq, show (73 / 24 : ℝ) - ε - 73 / 24 = -ε by ring, abs_neg, abs_of_pos hε0]
      exact hε_lt)
    simpa [Real.dist_eq] using h
  obtain ⟨δ, hδ0, hδ1, hΦ_bounds⟩ := Φ_bounds_on_square hε0 hε1
  obtain ⟨r, hr0, hr1, htail⟩ := exists_tail_bound hδ0 hδ1
  have htail_tendsto :
      Tendsto (fun n : ℕ => (1 / Real.pi ^ 2) * ((n : ℝ) * (Real.pi ^ 2 * r ^ n)))
        atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => (n : ℝ) ^ 1 * r ^ n) atTop (𝓝 0) :=
      tendsto_pow_const_mul_const_pow_of_lt_one 1 hr0 hr1
    have h1 : Tendsto (fun n : ℕ => (1 / Real.pi ^ 2) * Real.pi ^ 2 * ((n : ℝ) ^ 1 * r ^ n))
        atTop (𝓝 ((1 / Real.pi ^ 2) * Real.pi ^ 2 * 0)) := h0.const_mul _
    simp only [mul_zero, pow_one] at h1
    convert h1 using 1
    ext n; ring
  have hlo_tendsto :
      Tendsto (fun n : ℕ =>
        (1 / Real.pi ^ 2) * ((n : ℝ) *
          ∫ u in (0 : ℝ)..δ, ∫ v in (0 : ℝ)..δ,
            Real.exp (-(n : ℝ) * (73 / 24 + ε) * (u ^ 2 + v ^ 2))) -
        (1 / Real.pi ^ 2) * ((n : ℝ) * (Real.pi ^ 2 * r ^ n)))
        atTop (𝓝 (1 / (4 * Real.pi * (73 / 24 + ε)))) := by
    have h := (tendsto_gaussian_sq (73 / 24 + ε) δ (by linarith) hδ0).const_mul (1 / Real.pi ^ 2)
    have hsub := h.sub htail_tendsto
    convert hsub using 2
    rw [sub_zero]
    field_simp [Real.pi_ne_zero]
  have hhi_tendsto :
      Tendsto (fun n : ℕ =>
        (1 / Real.pi ^ 2) * ((n : ℝ) *
          ∫ u in (0 : ℝ)..δ, ∫ v in (0 : ℝ)..δ,
            Real.exp (-(n : ℝ) * (73 / 24 - ε) * (u ^ 2 + v ^ 2))) +
        (1 / Real.pi ^ 2) * ((n : ℝ) * (Real.pi ^ 2 * r ^ n)))
        atTop (𝓝 (1 / (4 * Real.pi * (73 / 24 - ε)))) := by
    have h := (tendsto_gaussian_sq (73 / 24 - ε) δ (by linarith) hδ0).const_mul (1 / Real.pi ^ 2)
    have hsum := h.add htail_tendsto
    convert hsum using 2
    rw [add_zero]
    field_simp [Real.pi_ne_zero]
  have hev_lo : ∀ᶠ n : ℕ in atTop,
      6 / (73 * Real.pi) - η <
        (1 / Real.pi ^ 2) * ((n : ℝ) *
          ∫ u in (0 : ℝ)..δ, ∫ v in (0 : ℝ)..δ,
            Real.exp (-(n : ℝ) * (73 / 24 + ε) * (u ^ 2 + v ^ 2))) -
        (1 / Real.pi ^ 2) * ((n : ℝ) * (Real.pi ^ 2 * r ^ n)) := by
    have hlt : 6 / (73 * Real.pi) - η < 1 / (4 * Real.pi * (73 / 24 + ε)) := by
      linarith [(abs_lt.mp hL_plus).1]
    exact hlo_tendsto.eventually (Ioi_mem_nhds hlt)
  have hev_hi : ∀ᶠ n : ℕ in atTop,
      (1 / Real.pi ^ 2) * ((n : ℝ) *
        ∫ u in (0 : ℝ)..δ, ∫ v in (0 : ℝ)..δ,
          Real.exp (-(n : ℝ) * (73 / 24 - ε) * (u ^ 2 + v ^ 2))) +
      (1 / Real.pi ^ 2) * ((n : ℝ) * (Real.pi ^ 2 * r ^ n)) <
        6 / (73 * Real.pi) + η := by
    have hlt : 1 / (4 * Real.pi * (73 / 24 - ε)) < 6 / (73 * Real.pi) + η := by
      linarith [(abs_lt.mp hL_minus).2]
    exact hhi_tendsto.eventually (Iio_mem_nhds hlt)
  obtain ⟨N, hN⟩ := (hev_lo.and hev_hi).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hlo_n, hhi_n⟩ := hN n hn
  have hsplit :
      ∫ u in (0 : ℝ)..Real.pi, ∫ v in (0 : ℝ)..Real.pi, (Φ u v) ^ n =
        (∫ u in (0 : ℝ)..δ, ∫ v in (0 : ℝ)..δ, (Φ u v) ^ n) +
        ((∫ u in (0 : ℝ)..δ, ∫ v in δ..Real.pi, (Φ u v) ^ n) +
         (∫ u in δ..Real.pi, ∫ v in (0 : ℝ)..Real.pi, (Φ u v) ^ n)) := by
    have houter := (intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := (0 : ℝ)) (b := δ) (c := Real.pi)
      (f := fun u => ∫ v in (0 : ℝ)..Real.pi, (Φ u v) ^ n)
      ((continuous_int_Φ_pow n 0 Real.pi).intervalIntegrable _ _)
      ((continuous_int_Φ_pow n 0 Real.pi).intervalIntegrable _ _)).symm
    have hinner : ∀ u : ℝ,
        ∫ v in (0 : ℝ)..Real.pi, (Φ u v) ^ n =
          (∫ v in (0 : ℝ)..δ, (Φ u v) ^ n) +
          (∫ v in δ..Real.pi, (Φ u v) ^ n) := by
      intro u
      exact (intervalIntegral.integral_add_adjacent_intervals
        (((continuous_Φ.comp (continuous_const.prodMk continuous_id)).pow _).intervalIntegrable _ _)
        (((continuous_Φ.comp (continuous_const.prodMk continuous_id)).pow _).intervalIntegrable _ _)).symm
    rw [houter]
    simp_rw [hinner]
    rw [intervalIntegral.integral_add]
    · ring
    · exact (continuous_int_Φ_pow n 0 δ).intervalIntegrable _ _
    · exact (continuous_int_Φ_pow n δ Real.pi).intervalIntegrable _ _
  have hcore_lo :
      ∫ u in (0 : ℝ)..δ, ∫ v in (0 : ℝ)..δ,
        Real.exp (-(n : ℝ) * (73 / 24 + ε) * (u ^ 2 + v ^ 2)) ≤
      ∫ u in (0 : ℝ)..δ, ∫ v in (0 : ℝ)..δ, (Φ u v) ^ n := by
    apply intervalIntegral.integral_mono_on hδ0.le
    · apply Continuous.intervalIntegrable
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      fun_prop
    · exact (continuous_int_Φ_pow n 0 δ).intervalIntegrable _ _
    · intro u hu
      apply intervalIntegral.integral_mono_on hδ0.le
      · apply Continuous.intervalIntegrable; fun_prop
      · exact ((continuous_Φ.comp (continuous_const.prodMk continuous_id)).pow _).intervalIntegrable _ _
      · intro v hv
        have hle := (hΦ_bounds u hu v hv).1
        have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hle n
        rw [← Real.exp_nat_mul] at hpow
        convert hpow using 1
        congr 1; ring
  have hcore_hi :
      ∫ u in (0 : ℝ)..δ, ∫ v in (0 : ℝ)..δ, (Φ u v) ^ n ≤
      ∫ u in (0 : ℝ)..δ, ∫ v in (0 : ℝ)..δ,
        Real.exp (-(n : ℝ) * (73 / 24 - ε) * (u ^ 2 + v ^ 2)) := by
    apply intervalIntegral.integral_mono_on hδ0.le
    · exact (continuous_int_Φ_pow n 0 δ).intervalIntegrable _ _
    · apply Continuous.intervalIntegrable
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      fun_prop
    · intro u hu
      apply intervalIntegral.integral_mono_on hδ0.le
      · exact ((continuous_Φ.comp (continuous_const.prodMk continuous_id)).pow _).intervalIntegrable _ _
      · apply Continuous.intervalIntegrable; fun_prop
      · intro v hv
        have hbounds := hΦ_bounds u hu v hv
        have hΦ_nn : 0 ≤ Φ u v := le_trans (Real.exp_pos _).le hbounds.1
        have hpow := pow_le_pow_left₀ hΦ_nn hbounds.2 n
        rw [← Real.exp_nat_mul] at hpow
        convert hpow using 1
        congr 1; ring
  have hcoeff_nn : 0 ≤ (1 / Real.pi ^ 2) * (n : ℝ) := by positivity
  obtain ⟨htail_ge, htail_le⟩ := abs_le.mp (htail n)
  rw [a_div_24_pow_eq_quadrant_integral n, hsplit, Real.dist_eq, abs_lt]
  constructor
  · have h1 : (1 / Real.pi ^ 2) * ((n : ℝ) *
        ∫ u in (0 : ℝ)..δ, ∫ v in (0 : ℝ)..δ,
          Real.exp (-(n : ℝ) * (73 / 24 + ε) * (u ^ 2 + v ^ 2))) -
        (1 / Real.pi ^ 2) * ((n : ℝ) * (Real.pi ^ 2 * r ^ n)) ≤
      (n : ℝ) * ((1 / Real.pi ^ 2) *
        ((∫ u in (0 : ℝ)..δ, ∫ v in (0 : ℝ)..δ, (Φ u v) ^ n) +
         ((∫ u in (0 : ℝ)..δ, ∫ v in δ..Real.pi, (Φ u v) ^ n) +
          (∫ u in δ..Real.pi, ∫ v in (0 : ℝ)..Real.pi, (Φ u v) ^ n)))) := by
      have := mul_le_mul_of_nonneg_left (add_le_add hcore_lo htail_ge) hcoeff_nn
      linarith
    linarith
  · have h2 : (n : ℝ) * ((1 / Real.pi ^ 2) *
        ((∫ u in (0 : ℝ)..δ, ∫ v in (0 : ℝ)..δ, (Φ u v) ^ n) +
         ((∫ u in (0 : ℝ)..δ, ∫ v in δ..Real.pi, (Φ u v) ^ n) +
          (∫ u in δ..Real.pi, ∫ v in (0 : ℝ)..Real.pi, (Φ u v) ^ n)))) ≤
      (1 / Real.pi ^ 2) * ((n : ℝ) *
        ∫ u in (0 : ℝ)..δ, ∫ v in (0 : ℝ)..δ,
          Real.exp (-(n : ℝ) * (73 / 24 - ε) * (u ^ 2 + v ^ 2))) +
      (1 / Real.pi ^ 2) * ((n : ℝ) * (Real.pi ^ 2 * r ^ n)) := by
      have := mul_le_mul_of_nonneg_left (add_le_add hcore_hi htail_le) hcoeff_nn
      linarith
    linarith

end OEIS_A329077_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a329077.main := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hlim : Tendsto
        (fun n : ℕ => ((n : ℝ) * ((OMA.S_oeis_a329077.a n : ℝ) / (24 : ℝ) ^ n)) *
          (73 * Real.pi / 6))
        atTop (𝓝 1) := by
      have h := OEIS_A329077_Proof.tendsto_scaled_a.mul_const (73 * Real.pi / 6)
      convert h using 2
      field_simp [Real.pi_ne_zero]
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have h24_ne : (24 : ℝ) ^ n ≠ 0 := by positivity
    simp only [Pi.div_apply]
    field_simp [hn_ne, h24_ne, Real.pi_ne_zero]
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
