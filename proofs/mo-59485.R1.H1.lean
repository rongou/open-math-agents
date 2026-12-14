import OMAReductions.R_mo_59485_R1

/-!
Credit: @bigdegenenergy

Step H1 (quadratic case) of Lang's conjecture: Liouville-type bound
`|α - p/q| ≥ 1 / (A q²)` for a quadratic irrational, built from `Liouville` machinery in Mathlib.
-/

open Polynomial in
theorem OMA.solution : OMA.R_mo_59485_R1.H1 := by
  intro α hα hirr hdeg ε hε
  classical
  have hQ : IsAlgebraic ℚ α :=
    hα.extendScalars (RingHom.injective_int (algebraMap ℤ ℚ))
  have hint : IsIntegral ℚ α := hQ.isIntegral
  have hp0 : minpoly ℚ α ≠ 0 := minpoly.ne_zero hint
  have hfa : aeval α (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ α)) = 0 :=
    IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors ℤ) (minpoly ℚ α)
      (minpoly.aeval ℚ α)
  obtain ⟨b, hb, hbf⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ α)
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hfdeg : (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ α)).natDegree
      = 2 := by
    have h1 := congrArg Polynomial.natDegree hbf
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)] at h1
    rw [h1, ← hdeg]
    have hb0' : (b : ℤ) ≠ 0 := hb0
    rw [Polynomial.natDegree_smul]
    exact hb0'
  have hf0 : IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ α) ≠ 0 := by
    intro h
    rw [h] at hfdeg
    simp at hfdeg
  have hfa' : eval α (map (algebraMap ℤ ℝ)
      (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ α))) = 0 := by
    rwa [aeval_def, eval₂_eq_eval_map] at hfa
  obtain ⟨A, hA, hAf⟩ := Liouville.exists_pos_real_of_irrational_root hirr hf0 hfa'
  rw [hfdeg] at hAf
  -- general finiteness lemma
  have hfin : ∀ (N : ℕ) (B : ℝ), {r : ℚ | r.den ≤ N ∧ |α - (r : ℝ)| < B}.Finite := by
    intro N B
    set M : ℤ := ⌈(|α| + B) * N⌉ with hM
    refine Set.Finite.subset
      (((Set.finite_Icc (-M) M).prod (Set.finite_Icc 0 N)).image
        (fun z : ℤ × ℕ => (z.1 : ℚ) / z.2)) ?_
    rintro r ⟨hr1, hr2⟩
    refine ⟨(r.num, r.den), ?_, ?_⟩
    · have hden : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
      have hnum : (r.num : ℝ) = (r : ℝ) * r.den := by
        rw [Rat.cast_def]; field_simp
      have hrb : |(r : ℝ)| ≤ |α| + B := by
        have : |(r : ℝ)| ≤ |α| + |α - (r : ℝ)| := by
          have := abs_sub_abs_le_abs_sub (r : ℝ) α
          have h2 : |(r : ℝ) - α| = |α - (r : ℝ)| := abs_sub_comm _ _
          linarith
        linarith
      have hN : (r.den : ℝ) ≤ N := by exact_mod_cast hr1
      have habs : |(r.num : ℝ)| ≤ (|α| + B) * N := by
        rw [hnum, abs_mul, abs_of_pos hden]
        have h0 : 0 ≤ |α| + B := le_trans (abs_nonneg _) hrb
        calc |(r : ℝ)| * r.den ≤ (|α| + B) * r.den :=
              mul_le_mul_of_nonneg_right hrb hden.le
          _ ≤ (|α| + B) * N := mul_le_mul_of_nonneg_left hN h0
      have hle : (|r.num| : ℤ) ≤ M := by
        have h3 : ((|r.num| : ℤ) : ℝ) ≤ M := by
          push_cast
          exact habs.trans (Int.le_ceil _)
        exact_mod_cast h3
      exact ⟨⟨(abs_le.mp hle).1, (abs_le.mp hle).2⟩, Nat.zero_le _, hr1⟩
    · simp only
      exact Rat.num_div_den r
  -- the bound
  have hL0 : 0 < (Real.log 2) ^ (1 + ε) :=
    Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) _
  set L0 := (Real.log 2) ^ (1 + ε) with hL0def
  set N : ℕ := ⌈Real.exp (max 1 A)⌉₊ with hNdef
  refine Set.Finite.subset (hfin N (1 / L0)) ?_
  rintro r ⟨h2, hr⟩
  have hq2 : (2 : ℝ) ≤ r.den := by exact_mod_cast h2
  have hq0 : (0 : ℝ) < r.den := by linarith
  have hlogq : Real.log 2 ≤ Real.log r.den := Real.log_le_log (by norm_num) hq2
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogqpos : 0 < Real.log r.den := lt_of_lt_of_le hlog2pos hlogq
  set L := Real.log r.den ^ (1 + ε) with hLdef
  have hLpos : 0 < L := Real.rpow_pos_of_pos hlogqpos _
  have hLL0 : L0 ≤ L := Real.rpow_le_rpow hlog2pos.le hlogq (by linarith)
  -- Liouville
  have hLiou : 1 ≤ (r.den : ℝ) ^ 2 * (|α - (r : ℝ)| * A) := by
    have := hAf r.num (r.den - 1)
    have hc : ((r.den - 1 : ℕ) : ℝ) + 1 = r.den := by
      have : 1 ≤ r.den := r.den_pos
      rw [Nat.cast_sub this]; simp
    rw [hc] at this
    have hr' : (r.num : ℝ) / r.den = (r : ℝ) := by
      rw [Rat.cast_def]
    rw [hr'] at this
    exact this
  set d := |α - (r : ℝ)| with hd
  have hd0 : 0 ≤ d := abs_nonneg _
  have hlt : d * (r.den ^ 2 * L) < 1 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < r.den ^ 2 * L)).mp hr
    simpa using this
  have hLA : L < A := by
    by_contra hcon
    push_neg at hcon
    have h2' : (r.den : ℝ) ^ 2 * d * A ≤ (r.den : ℝ) ^ 2 * d * L :=
      mul_le_mul_of_nonneg_left hcon (by positivity)
    have e1 : (r.den : ℝ) ^ 2 * (d * A) = (r.den : ℝ) ^ 2 * d * A := by ring
    have e2 : d * ((r.den : ℝ) ^ 2 * L) = (r.den : ℝ) ^ 2 * d * L := by ring
    linarith
  refine ⟨?_, ?_⟩
  · have hlt' : Real.log r.den < max 1 A := by
      by_cases h1 : 1 ≤ Real.log r.den
      · have := Real.self_le_rpow_of_one_le h1 (by linarith : (1 : ℝ) ≤ 1 + ε)
        exact lt_max_of_lt_right (lt_of_le_of_lt this hLA)
      · exact lt_max_of_lt_left (not_le.mp h1)
    have h3 : (r.den : ℝ) < Real.exp (max 1 A) := (Real.log_lt_iff_lt_exp hq0).mp hlt'
    have h4 : (r.den : ℝ) ≤ N := h3.le.trans (Nat.le_ceil _)
    exact_mod_cast h4
  · have hq1 : (1 : ℝ) ≤ (r.den : ℝ) ^ 2 := by nlinarith
    have h5 : L0 ≤ (r.den : ℝ) ^ 2 * L := by nlinarith
    have h6 : d * L0 ≤ d * ((r.den : ℝ) ^ 2 * L) := mul_le_mul_of_nonneg_left h5 hd0
    exact (lt_div_iff₀ hL0).mpr (by linarith)
