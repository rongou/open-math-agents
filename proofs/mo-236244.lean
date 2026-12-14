import OMAStatements.S_mo_236244

open OMA.S_mo_236244

theorem OMA.solution : type_of% @OMA.S_mo_236244.main := by
  intro q b _ hb
  intro x d
  have hx : Int.fract x ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  refine ⟨?_, ?_⟩
  · exact Real.hasSum_ofDigitsTerm_digits (Int.fract x) hb hx
  · intro N a
    have h1 : ∑ n ∈ Finset.range N, Real.ofDigitsTerm d n ≤ Int.fract x :=
      Real.sum_ofDigitsTerm_digits_le (b := b) hx N
    have h2 : Int.fract x - ((b : ℝ)⁻¹) ^ N ≤ ∑ n ∈ Finset.range N, Real.ofDigitsTerm d n :=
      Real.le_sum_ofDigitsTerm_digits (b := b) hx N
    have hf : Int.fract x = x - ⌊x⌋ := rfl
    refine ⟨?_, ?_⟩
    · show (⌊x⌋ : ℝ) + ∑ n ∈ Finset.range N, Real.ofDigitsTerm d n ≤ x
      linarith
    · show x - ((⌊x⌋ : ℝ) + ∑ n ∈ Finset.range N, Real.ofDigitsTerm d n) ≤ ((b : ℝ)⁻¹) ^ N
      linarith
