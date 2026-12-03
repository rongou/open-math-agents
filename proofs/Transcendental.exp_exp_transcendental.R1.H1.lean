import OMAReductions.R_Transcendental_exp_exp_transcendental_R1

-- Credit: @Oceanswave

/-!
Proves `Transcendental.exp_exp_transcendental.R1.H1`: proves `15 < Real.exp (Real.exp 1) < 16`
using `Real.exp_one_gt_d9`, `Real.exp_one_lt_d9`, `Real.sum_le_exp_of_nonneg`, and
`Real.exp_bound'` on `u = Real.exp 1 / 3` (hence `e ^ e ∉ ℤ`), then clears denominators of
`minpoly ℚ (Real.exp (Real.exp 1))` via `IsLocalization.integerNormalization` and `primPart`
and invokes Gauss's lemma (`Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast`).
-/

private lemma exp_exp_bounds : (15 : ℝ) < Real.exp (Real.exp 1) ∧ Real.exp (Real.exp 1) < 16 := by
  set u : ℝ := Real.exp 1 / 3
  have hu_gt : (906 / 1000 : ℝ) < u := by dsimp only [u]; linarith [Real.exp_one_gt_d9]
  have hu_lt : u < (907 / 1000 : ℝ) := by dsimp only [u]; linarith [Real.exp_one_lt_d9]
  have hexp_eq : Real.exp (Real.exp 1) = (Real.exp u) ^ 3 := by
    rw [← Real.exp_nat_mul]
    congr 1
    simp only [u]
    push_cast
    ring
  rw [hexp_eq]
  constructor
  · have hsum5 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 906 / 1000 by norm_num) 5
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum5
    have hlo_u : (2468 / 1000 : ℝ) < Real.exp u :=
      lt_of_le_of_lt (by linarith) (Real.exp_lt_exp.mpr hu_gt)
    have hpow : (2468 / 1000 : ℝ) ^ 3 < (Real.exp u) ^ 3 :=
      pow_lt_pow_left₀ hlo_u (by norm_num) (by decide)
    linarith [show (15 : ℝ) < (2468 / 1000 : ℝ) ^ 3 by norm_num]
  · have hbd5 := Real.exp_bound' (show (0 : ℝ) ≤ 907 / 1000 by norm_num)
      (show (907 / 1000 : ℝ) ≤ 1 by norm_num) (show 0 < 5 by decide)
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hbd5
    have hhi_u : Real.exp u < (248 / 100 : ℝ) :=
      lt_of_lt_of_le (Real.exp_lt_exp.mpr hu_lt) (by linarith)
    have hpow : (Real.exp u) ^ 3 < (248 / 100 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hhi_u (Real.exp_pos u).le (by decide)
    linarith [show (248 / 100 : ℝ) ^ 3 < (16 : ℝ) by norm_num]

private lemma exp_exp_ne_int (m : ℤ) : Real.exp (Real.exp 1) ≠ (m : ℝ) := by
  intro hm
  obtain ⟨h15, h16⟩ := exp_exp_bounds
  rw [hm] at h15 h16
  have h15z : (15 : ℤ) < m := by exact_mod_cast h15
  have h16z : m < (16 : ℤ) := by exact_mod_cast h16
  omega

theorem OMA.solution : OMA.R_Transcendental_exp_exp_transcendental_R1.H1 := by
  intro h2 halg
  set α : ℝ := Real.exp (Real.exp 1)
  have hint : IsIntegral ℚ α := isAlgebraic_iff_isIntegral.mp halg
  set q : Polynomial ℚ := minpoly ℚ α
  have hq_irred : Irreducible q := minpoly.irreducible hint
  have hq_ne : q ≠ 0 := minpoly.ne_zero hint
  have hq_aeval : Polynomial.aeval α q = 0 := minpoly.aeval ℚ α
  set P₀ : Polynomial ℤ := IsLocalization.integerNormalization (nonZeroDivisors ℤ) q
  obtain ⟨b, hb_nzd, hspec⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) q
  have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb_nzd
  have hP₀_ne : P₀ ≠ 0 :=
    (IsFractionRing.integerNormalization_eq_zero_iff (A := ℤ) (K := ℚ)).not.mpr hq_ne
  have hP₀_aeval : Polynomial.aeval α P₀ = 0 :=
    IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors ℤ) q hq_aeval
  set P₁ : Polynomial ℤ := P₀.primPart
  have hP₁_prim : P₁.IsPrimitive := P₀.isPrimitive_primPart
  have hcont_ne : P₀.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hP₀_ne
  have hP₀_eq : P₀ = Polynomial.C P₀.content * P₁ := P₀.eq_C_content_mul_primPart
  have hP₁_aeval : Polynomial.aeval α P₁ = 0 := by
    rw [hP₀_eq, map_mul, Polynomial.aeval_C] at hP₀_aeval
    have hcont_r : (algebraMap ℤ ℝ) P₀.content ≠ 0 := by
      simp [hcont_ne]
    exact (mul_eq_zero.mp hP₀_aeval).resolve_left hcont_r
  have hP₁_irred : Irreducible P₁ := by
    have hmap_P₀ : P₀.map (Int.castRingHom ℚ) =
        Polynomial.C (P₀.content : ℚ) * P₁.map (Int.castRingHom ℚ) := by
      have hm := congrArg (Polynomial.map (Int.castRingHom ℚ)) hP₀_eq
      rwa [Polynomial.map_mul, Polynomial.map_C] at hm
    have hbq : b • q = Polynomial.C (b : ℚ) * q := by
      rw [zsmul_eq_mul, ← map_intCast (Polynomial.C : ℚ →+* Polynomial ℚ) b]
    have hcomb : Polynomial.C (P₀.content : ℚ) * P₁.map (Int.castRingHom ℚ) =
        Polynomial.C (b : ℚ) * q := by
      rw [← hmap_P₀, ← hbq]
      exact hspec
    have hcont_q_ne : (P₀.content : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hcont_ne
    have hmul := congrArg (fun f : Polynomial ℚ => Polynomial.C ((P₀.content : ℚ)⁻¹) * f) hcomb
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcont_q_ne, map_one, one_mul,
      ← mul_assoc, ← map_mul] at hmul
    have hu_ne : (P₀.content : ℚ)⁻¹ * (b : ℚ) ≠ 0 :=
      mul_ne_zero (inv_ne_zero hcont_q_ne) (Int.cast_ne_zero.mpr hb_ne)
    obtain ⟨u, hu⟩ := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hu_ne)
    have hassoc : Associated q (P₁.map (Int.castRingHom ℚ)) :=
      ⟨u, by rw [hu, mul_comm, ← hmul]⟩
    exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hP₁_prim).mpr
      (hassoc.irreducible hq_irred)
  have hP₁_ne : P₁ ≠ 0 := hP₁_irred.ne_zero
  have hlc_ne : P₁.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP₁_ne
  set P : Polynomial ℤ := if 0 < P₁.leadingCoeff then P₁ else -P₁
  have hP_irred : Irreducible P := by
    by_cases hpos : 0 < P₁.leadingCoeff
    · simp only [P, if_pos hpos]
      exact hP₁_irred
    · simp only [P, if_neg hpos]
      have hassoc : Associated P₁ (-P₁) := ⟨-1, by simp⟩
      exact hassoc.irreducible hP₁_irred
  have hP_lc : 0 < P.leadingCoeff := by
    by_cases hpos : 0 < P₁.leadingCoeff
    · simp only [P, if_pos hpos]
      exact hpos
    · simp only [P, if_neg hpos, Polynomial.leadingCoeff_neg]
      omega
  have hP_aeval : Polynomial.aeval α P = 0 := by
    by_cases hpos : 0 < P₁.leadingCoeff
    · simp only [P, if_pos hpos]
      exact hP₁_aeval
    · simp only [P, if_neg hpos, map_neg, hP₁_aeval, neg_zero]
  have hP_deg : 1 ≤ P.natDegree := by
    by_contra hlt
    have hd0 : P.natDegree = 0 := by omega
    have hP_C : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hc0 : P.coeff 0 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hP_C
      exact hP_irred.ne_zero hP_C
    rw [hP_C, Polynomial.aeval_C] at hP_aeval
    have hcr : (algebraMap ℤ ℝ) (P.coeff 0) ≠ 0 := by
      simp [hc0]
    exact hcr hP_aeval
  have hP_no_int : ∀ m : ℤ, P.eval m ≠ 0 := by
    intro m hm
    have hdvd : Polynomial.X - Polynomial.C m ∣ P := Polynomial.dvd_iff_isRoot.mpr hm
    obtain ⟨R, hPR⟩ := hdvd
    rcases hP_irred.isUnit_or_isUnit hPR with hunitX | hunitR
    · have hd0 := Polynomial.natDegree_eq_zero_of_isUnit hunitX
      rw [Polynomial.natDegree_X_sub_C] at hd0
      omega
    · have hRa_ne : Polynomial.aeval α R ≠ 0 :=
        (hunitR.map (Polynomial.aeval α)).ne_zero
      rw [hPR, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hP_aeval
      have hsub0 : α - (algebraMap ℤ ℝ) m = 0 := (mul_eq_zero.mp hP_aeval).resolve_right hRa_ne
      have hαm : α = (m : ℝ) := by
        have h1 : α = (algebraMap ℤ ℝ) m := sub_eq_zero.mp hsub0
        simpa using h1
      exact exp_exp_ne_int m hαm
  exact h2 P hP_irred hP_deg hP_lc hP_no_int hP_aeval
