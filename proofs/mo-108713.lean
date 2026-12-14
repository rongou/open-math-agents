import OMAStatements.S_mo_108713

namespace OMA.S_mo_108713.Proof

open MeasureTheory
open scoped BigOperators

private lemma norm_mFourierCoeff_le_L1 {n : ℕ}
    (f : MeasureTheory.Lp ℂ 2 (torusMeasure n)) (ξ : Fin n → ℤ) :
    ‖UnitAddTorus.mFourierCoeff f ξ‖ ≤ ∫ t, ‖f t‖ ∂(torusMeasure n) := by
  unfold UnitAddTorus.mFourierCoeff
  change ‖∫ t, UnitAddTorus.mFourier (-ξ) t • f t ∂(torusMeasure n)‖ ≤
    ∫ t, ‖f t‖ ∂(torusMeasure n)
  have h1 : ‖∫ t, UnitAddTorus.mFourier (-ξ) t • f t ∂(torusMeasure n)‖ ≤
      ∫ t, ‖UnitAddTorus.mFourier (-ξ) t • f t‖ ∂(torusMeasure n) :=
    MeasureTheory.norm_integral_le_integral_norm _
  have h2 : ∀ t : UnitAddTorus (Fin n), ‖UnitAddTorus.mFourier (-ξ) t • f t‖ = ‖f t‖ := by
    intro t
    rw [norm_smul]
    have hnorm : ‖UnitAddTorus.mFourier (-ξ) t‖ = 1 := by
      simp [UnitAddTorus.mFourier, Circle.norm_coe]
    rw [hnorm, one_mul]
  simpa only [h2] using h1

private lemma cutoff_bound {n : ℕ}
    (f : MeasureTheory.Lp ℂ 2 (torusMeasure n))
    (g : Fin n → MeasureTheory.Lp ℂ 2 (torusMeasure n))
    (hgrad : ∀ (j : Fin n) (ξ : Fin n → ℤ),
      UnitAddTorus.mFourierCoeff (g j) ξ =
        (2 * Real.pi * Complex.I * (ξ j : ℂ)) * UnitAddTorus.mFourierCoeff f ξ)
    (K : ℕ) :
    ∫ t, ‖f t‖ ^ 2 ∂(torusMeasure n) ≤
      ((2 * K + 1 : ℕ) : ℝ) ^ n * (∫ t, ‖f t‖ ∂(torusMeasure n)) ^ 2 +
        (∑ j : Fin n, ∫ t, ‖g j t‖ ^ 2 ∂(torusMeasure n)) / ((K + 1 : ℕ) : ℝ) ^ 2 := by
  classical
  set I₁ : ℝ := ∫ t, ‖f t‖ ∂(torusMeasure n)
  set I₂ : ℝ := ∫ t, ‖f t‖ ^ 2 ∂(torusMeasure n)
  set G₂ : ℝ := ∑ j : Fin n, ∫ t, ‖g j t‖ ^ 2 ∂(torusMeasure n)
  have hf_sum : HasSum (fun ξ : Fin n → ℤ => ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2) I₂ :=
    UnitAddTorus.hasSum_sq_mFourierCoeff f
  have hg_sum : ∀ j : Fin n,
      HasSum (fun ξ : Fin n → ℤ => ‖UnitAddTorus.mFourierCoeff (g j) ξ‖ ^ 2)
        (∫ t, ‖g j t‖ ^ 2 ∂(torusMeasure n)) :=
    fun j => UnitAddTorus.hasSum_sq_mFourierCoeff (g j)
  have hG_sum : HasSum (fun ξ : Fin n → ℤ => ∑ j : Fin n, ‖UnitAddTorus.mFourierCoeff (g j) ξ‖ ^ 2)
      G₂ := hasSum_sum fun j _ => hg_sum j
  let box : Finset (Fin n → ℤ) :=
    Fintype.piFinset (fun _ : Fin n => Finset.Icc (-(K : ℤ)) (K : ℤ))
  have hbox_card : box.card = (2 * K + 1) ^ n := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Int.card_Icc]
    omega
  have hI₁_nn : 0 ≤ I₁ := MeasureTheory.integral_nonneg fun _ => norm_nonneg _
  have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  refine le_of_tendsto hf_sum (Filter.Eventually.of_forall fun S => ?_)
  have hsplit : (∑ ξ ∈ S, ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2) =
      (∑ ξ ∈ S ∩ box, ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2) +
      (∑ ξ ∈ S \ box, ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2) := by
    have hdisj : Disjoint (S ∩ box) (S \ box) :=
      Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hunion : (S ∩ box) ∪ (S \ box) = S := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [← Finset.sum_union hdisj, hunion]
  rw [hsplit]
  have hlow : ∑ ξ ∈ S ∩ box, ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2 ≤
      ((2 * K + 1 : ℕ) : ℝ) ^ n * I₁ ^ 2 := by
    calc ∑ ξ ∈ S ∩ box, ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2
        ≤ ∑ _ξ ∈ S ∩ box, I₁ ^ 2 := by
            refine Finset.sum_le_sum fun ξ _ => ?_
            have hle := norm_mFourierCoeff_le_L1 f ξ
            nlinarith [norm_nonneg (UnitAddTorus.mFourierCoeff f ξ)]
      _ = ((S ∩ box).card : ℝ) * I₁ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (box.card : ℝ) * I₁ ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg I₁)
            exact_mod_cast Finset.card_le_card Finset.inter_subset_right
      _ = ((2 * K + 1 : ℕ) : ℝ) ^ n * I₁ ^ 2 := by rw [hbox_card]; push_cast; rfl
  have hhigh : ∑ ξ ∈ S \ box, ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2 ≤
      G₂ / ((K + 1 : ℕ) : ℝ) ^ 2 := by
    have hpt : ∀ ξ ∈ S \ box,
        ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2 ≤
          (∑ j : Fin n, ‖UnitAddTorus.mFourierCoeff (g j) ξ‖ ^ 2) / ((K + 1 : ℕ) : ℝ) ^ 2 := by
      intro ξ hξ
      have hnot : ξ ∉ box := (Finset.mem_sdiff.mp hξ).2
      have hex : ∃ j : Fin n, ¬ (-(K : ℤ) ≤ ξ j ∧ ξ j ≤ (K : ℤ)) := by
        by_contra hall
        push_neg at hall
        exact hnot (Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr (hall j))
      obtain ⟨j, hj⟩ := hex
      have habs : ((K + 1 : ℕ) : ℝ) ≤ |(ξ j : ℝ)| := by
        have h1 : (K : ℤ) + 1 ≤ |ξ j| := by
          rcases le_or_gt 0 (ξ j) with hpos | hneg
          · rw [abs_of_nonneg hpos]; omega
          · rw [abs_of_neg hneg]; omega
        have h2 : ((K + 1 : ℕ) : ℤ) ≤ |ξ j| := by push_cast; exact h1
        have h3 : (((K + 1 : ℕ) : ℤ) : ℝ) ≤ (|ξ j| : ℝ) := by exact_mod_cast h2
        simpa [Int.cast_abs] using h3
      have hgj : ‖UnitAddTorus.mFourierCoeff (g j) ξ‖ =
          2 * Real.pi * |(ξ j : ℝ)| * ‖UnitAddTorus.mFourierCoeff f ξ‖ := by
        rw [hgrad j ξ, norm_mul, norm_mul, norm_mul, norm_mul]
        simp [abs_of_pos Real.pi_pos, Complex.norm_real]
      have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      have hle1 : ((K + 1 : ℕ) : ℝ) * ‖UnitAddTorus.mFourierCoeff f ξ‖ ≤
          ‖UnitAddTorus.mFourierCoeff (g j) ξ‖ := by
        rw [hgj]
        have hprod : ((K + 1 : ℕ) : ℝ) ≤ 2 * Real.pi * |(ξ j : ℝ)| := by
          calc ((K + 1 : ℕ) : ℝ) = 1 * ((K + 1 : ℕ) : ℝ) := (one_mul _).symm
            _ ≤ (2 * Real.pi) * |(ξ j : ℝ)| :=
                mul_le_mul hpi habs (le_of_lt hK1_pos) (by positivity)
        exact mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
      have hsq : ((K + 1 : ℕ) : ℝ) ^ 2 * ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2 ≤
          ‖UnitAddTorus.mFourierCoeff (g j) ξ‖ ^ 2 := by
        have hnn : 0 ≤ ((K + 1 : ℕ) : ℝ) * ‖UnitAddTorus.mFourierCoeff f ξ‖ :=
          mul_nonneg (le_of_lt hK1_pos) (norm_nonneg _)
        nlinarith
      have hsum_ge : ‖UnitAddTorus.mFourierCoeff (g j) ξ‖ ^ 2 ≤
          ∑ i : Fin n, ‖UnitAddTorus.mFourierCoeff (g i) ξ‖ ^ 2 :=
        Finset.single_le_sum (f := fun i : Fin n => ‖UnitAddTorus.mFourierCoeff (g i) ξ‖ ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ j)
      rw [le_div_iff₀ (sq_pos_of_pos hK1_pos)]
      linarith
    calc ∑ ξ ∈ S \ box, ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2
        ≤ ∑ ξ ∈ S \ box,
            (∑ j : Fin n, ‖UnitAddTorus.mFourierCoeff (g j) ξ‖ ^ 2) / ((K + 1 : ℕ) : ℝ) ^ 2 :=
          Finset.sum_le_sum hpt
      _ = (∑ ξ ∈ S \ box, ∑ j : Fin n, ‖UnitAddTorus.mFourierCoeff (g j) ξ‖ ^ 2) /
            ((K + 1 : ℕ) : ℝ) ^ 2 := (Finset.sum_div _ _ _).symm
      _ ≤ G₂ / ((K + 1 : ℕ) : ℝ) ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          exact sum_le_hasSum (S \ box) (fun ξ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hG_sum
  exact add_le_add hlow hhigh

end OMA.S_mo_108713.Proof

theorem OMA.solution : type_of% @OMA.S_mo_108713.main := by
  intro n hn
  refine ⟨32, 64, by norm_num, by norm_num, fun f g hgrad => ?_⟩
  set I₁ : ℝ := ∫ t, ‖f t‖ ∂(OMA.S_mo_108713.torusMeasure n)
  set I₂ : ℝ := ∫ t, ‖f t‖ ^ 2 ∂(OMA.S_mo_108713.torusMeasure n)
  set G₂ : ℝ := ∑ j : Fin n, ∫ t, ‖g j t‖ ^ 2 ∂(OMA.S_mo_108713.torusMeasure n)
  have hI₁_nn : 0 ≤ I₁ := MeasureTheory.integral_nonneg fun _ => norm_nonneg _
  have hI₂_nn : 0 ≤ I₂ := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have hG₂_nn : 0 ≤ G₂ :=
    Finset.sum_nonneg fun _ _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  set A : ℝ := 32 * I₂ + 64 * G₂
  have hA_nn : 0 ≤ A := by positivity
  by_cases hI₂_zero : I₂ = 0
  · rw [hI₂_zero, Real.sqrt_zero, Real.zero_rpow (by positivity)]
    exact mul_nonneg hI₁_nn (Real.rpow_nonneg (by positivity) _)
  · have hI₂_pos : 0 < I₂ := lt_of_le_of_ne hI₂_nn (Ne.symm hI₂_zero)
    let K : ℕ := Nat.floor (Real.sqrt (2 * G₂ / I₂))
    have hK_le : (K : ℝ) ≤ Real.sqrt (2 * G₂ / I₂) := Nat.floor_le (Real.sqrt_nonneg _)
    have hK_gt : Real.sqrt (2 * G₂ / I₂) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
    have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
    have htail : G₂ / ((K + 1 : ℕ) : ℝ) ^ 2 ≤ I₂ / 2 := by
      have hsq : 2 * G₂ / I₂ ≤ ((K + 1 : ℕ) : ℝ) ^ 2 := by
        have h1 : Real.sqrt (2 * G₂ / I₂) ^ 2 ≤ ((K : ℝ) + 1) ^ 2 := by
          nlinarith [Real.sqrt_nonneg (2 * G₂ / I₂)]
        rw [Real.sq_sqrt (by positivity)] at h1
        simpa using h1
      rw [div_le_iff₀ (sq_pos_of_pos hK1_pos)]
      have hmul := (div_le_iff₀ hI₂_pos).mp hsq
      linarith
    have hcut := OMA.S_mo_108713.Proof.cutoff_bound f g hgrad K
    have hI₂_le : I₂ ≤ 2 * ((2 * K + 1 : ℕ) : ℝ) ^ n * I₁ ^ 2 := by linarith
    have hbox_sq : ((2 * K + 1 : ℕ) : ℝ) ^ 2 ≤ A / (4 * I₂) := by
      have h1 : ((2 * K + 1 : ℕ) : ℝ) ≤ 1 + 2 * Real.sqrt (2 * G₂ / I₂) := by
        push_cast; linarith
      have h2 : ((2 * K + 1 : ℕ) : ℝ) ^ 2 ≤ 2 + 16 * G₂ / I₂ := by
        have hsq1 : ((2 * K + 1 : ℕ) : ℝ) ^ 2 ≤ (1 + 2 * Real.sqrt (2 * G₂ / I₂)) ^ 2 := by
          nlinarith [Real.sqrt_nonneg (2 * G₂ / I₂)]
        have hsq2 : (1 + 2 * Real.sqrt (2 * G₂ / I₂)) ^ 2 ≤
            2 * (1 ^ 2 + (2 * Real.sqrt (2 * G₂ / I₂)) ^ 2) := by
          nlinarith [sq_nonneg (1 - 2 * Real.sqrt (2 * G₂ / I₂))]
        have hsq3 : (2 * Real.sqrt (2 * G₂ / I₂)) ^ 2 = 8 * G₂ / I₂ := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        rw [hsq3] at hsq2
        have hlin : 2 * ((1 : ℝ) ^ 2 + 8 * G₂ / I₂) = 2 + 16 * G₂ / I₂ := by ring
        linarith
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * I₂)]
      have hmul := mul_le_mul_of_nonneg_right h2 (le_of_lt (show (0 : ℝ) < 4 * I₂ by positivity))
      have hrhs : (2 + 16 * G₂ / I₂) * (4 * I₂) = 8 * I₂ + 64 * G₂ := by
        field_simp [ne_of_gt hI₂_pos]; ring
      linarith
    have hbox_pow : (((2 * K + 1 : ℕ) : ℝ) ^ n) ^ 2 ≤ A ^ n / (4 ^ n * I₂ ^ n) := by
      calc (((2 * K + 1 : ℕ) : ℝ) ^ n) ^ 2
          = (((2 * K + 1 : ℕ) : ℝ) ^ 2) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm n 2]
        _ ≤ (A / (4 * I₂)) ^ n := pow_le_pow_left₀ (sq_nonneg _) hbox_sq n
        _ = A ^ n / (4 ^ n * I₂ ^ n) := by rw [div_pow, mul_pow]
    have h4_le : (4 : ℝ) ≤ (4 : ℝ) ^ n := by
      calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one 4).symm
        _ ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
    have h4box : 4 * (((2 * K + 1 : ℕ) : ℝ) ^ n) ^ 2 ≤ A ^ n / I₂ ^ n := by
      have h1 : 4 * (A ^ n / (4 ^ n * I₂ ^ n)) ≤ A ^ n / I₂ ^ n := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have hAn_nn : 0 ≤ A ^ n := pow_nonneg hA_nn n
        have hIn_nn : 0 ≤ I₂ ^ n := pow_nonneg hI₂_nn n
        nlinarith [mul_le_mul_of_nonneg_left h4_le (mul_nonneg hAn_nn hIn_nn)]
      linarith
    have hI₂_sq : I₂ ^ 2 ≤ (A ^ n / I₂ ^ n) * I₁ ^ 4 := by
      have h1 : I₂ ^ 2 ≤ (2 * ((2 * K + 1 : ℕ) : ℝ) ^ n * I₁ ^ 2) ^ 2 := by
        nlinarith [hI₂_nn]
      have h2 : (2 * ((2 * K + 1 : ℕ) : ℝ) ^ n * I₁ ^ 2) ^ 2 =
          (4 * (((2 * K + 1 : ℕ) : ℝ) ^ n) ^ 2) * I₁ ^ 4 := by ring
      have h3 := mul_le_mul_of_nonneg_right h4box (pow_nonneg hI₁_nn 4)
      linarith
    have hpoly : I₂ ^ (n + 2) ≤ I₁ ^ 4 * A ^ n := by
      have hmul := mul_le_mul_of_nonneg_right hI₂_sq (pow_nonneg hI₂_nn n)
      have hlhs : I₂ ^ 2 * I₂ ^ n = I₂ ^ (n + 2) := by rw [← pow_add, add_comm]
      have hrhs : (A ^ n / I₂ ^ n) * I₁ ^ 4 * I₂ ^ n = I₁ ^ 4 * A ^ n := by
        field_simp [ne_of_gt (pow_pos hI₂_pos n)]
      linarith
    have hrpow : (I₂ ^ (n + 2)) ^ ((1 : ℝ) / 4) ≤ (I₁ ^ 4 * A ^ n) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (pow_nonneg hI₂_nn _) hpoly (by norm_num)
    have hlhs_eq : (I₂ ^ (n + 2)) ^ ((1 : ℝ) / 4) =
        (Real.sqrt I₂) ^ (1 + (n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast I₂ (n + 2),
        ← Real.rpow_mul hI₂_nn, ← Real.rpow_mul hI₂_nn]
      congr 1
      push_cast
      ring
    have hrhs_eq : (I₁ ^ 4 * A ^ n) ^ ((1 : ℝ) / 4) = I₁ * A ^ ((n : ℝ) / 4) := by
      rw [Real.mul_rpow (pow_nonneg hI₁_nn 4) (pow_nonneg hA_nn n),
        ← Real.rpow_natCast I₁ 4, ← Real.rpow_mul hI₁_nn,
        ← Real.rpow_natCast A n, ← Real.rpow_mul hA_nn]
      push_cast
      have h1 : (4 : ℝ) * (1 / 4 : ℝ) = 1 := by norm_num
      have h2 : (n : ℝ) * (1 / 4 : ℝ) = (n : ℝ) / 4 := by ring
      rw [h1, Real.rpow_one, h2]
    rw [hlhs_eq, hrhs_eq] at hrpow
    exact hrpow
