import OMAReductions.R_ElliottHalberstamConjecture_elliott_halberstam_R1

-- Step ElliottHalberstamConjecture.elliott_halberstam.R1.H1: hypothesis H1 of reduction ElliottHalberstamConjecture.elliott_halberstam.R1
-- Credit: @ryanchard
-- H1 := (∀ k m : ℕ, ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →     ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ (1 - 1 / ((k : ℝ) + 2))⌋₊, E x q ≤       (x : ℝ) / Real.log (x : ℝ) ^ m) →   (∀ (θ : ℝ), θ < 1 → ∀ (A : ℝ), 0 < A →     ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →       ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, E x q ≤ C * x / Real.log x ^ A)

open ElliottHalberstamConjecture

lemma E_nonneg' (x q : ℕ) : 0 ≤ E x q := by
  unfold E
  exact Real.iSup_nonneg (fun _ => abs_nonneg _)

lemma sum_nonneg' (x : ℕ) (t : ℝ) : 0 ≤ ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ t⌋₊, E x q :=
  Finset.sum_nonneg (fun q _ => E_nonneg' x q)

lemma log_gt_one {x : ℕ} (hx : 3 ≤ x) : 1 < Real.log (x : ℝ) := by
  have h3 : (3 : ℝ) ≤ x := by exact_mod_cast hx
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

theorem OMA.solution : OMA.R_ElliottHalberstamConjecture_elliott_halberstam_R1.H1 := by
  intro h θ hθ A hA
  set k : ℕ := ⌈1 / (1 - θ)⌉₊ with hk
  set m : ℕ := ⌈A⌉₊ with hm
  obtain ⟨X₀, hX⟩ := h k m
  set N : ℕ := max X₀ 3 with hN
  let g : ℕ → ℝ := fun y =>
    (∑ q ∈ Finset.Icc 1 ⌊(y : ℝ) ^ θ⌋₊, E y q) * Real.log (y : ℝ) ^ A / (y : ℝ)
  have hg : ∀ y, 0 ≤ g y := by
    intro y
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply mul_nonneg (sum_nonneg' y θ)
    exact Real.rpow_nonneg (Real.log_natCast_nonneg y) A
  refine ⟨1 + ∑ y ∈ Finset.range N, g y, ?_, ?_⟩
  · have := Finset.sum_nonneg (fun y (_ : y ∈ Finset.range N) => hg y)
    linarith
  intro x hx
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hL0 : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hLA : 0 < Real.log (x : ℝ) ^ A := Real.rpow_pos_of_pos hL0 A
  have hS0 := Finset.sum_nonneg (fun y (_ : y ∈ Finset.range N) => hg y)
  by_cases hxN : x < N
  · -- finite prefix
    have hgx : g x ≤ 1 + ∑ y ∈ Finset.range N, g y := by
      have := Finset.single_le_sum (fun y (_ : y ∈ Finset.range N) => hg y)
        (Finset.mem_range.mpr hxN)
      linarith
    rw [le_div_iff₀ hLA]
    have : g x * x = (∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, E x q) * Real.log (x : ℝ) ^ A := by
      simp only [g]
      field_simp
    calc (∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, E x q) * Real.log (x : ℝ) ^ A = g x * x := this.symm
      _ ≤ (1 + ∑ y ∈ Finset.range N, g y) * x := by gcongr
      _ = _ := by ring
  · push Not at hxN
    have hX0 : X₀ ≤ x := le_trans (le_max_left _ _) hxN
    have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hxN
    have hL1 := log_gt_one hx3
    -- exponent comparison
    have hθk : θ ≤ 1 - 1 / ((k : ℝ) + 2) := by
      have h1 : 0 < 1 - θ := by linarith
      have hk1 : 1 / (1 - θ) ≤ (k : ℝ) := Nat.le_ceil _
      have hk2 : 1 / (1 - θ) < (k : ℝ) + 2 := by linarith
      have hpos : 0 < (k : ℝ) + 2 := by positivity
      have : 1 / ((k : ℝ) + 2) < 1 - θ := by
        rw [div_lt_iff₀ hpos]
        rw [div_lt_iff₀ h1] at hk2
        linarith
      linarith
    have hsub : ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, E x q ≤
        ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ (1 - 1 / ((k : ℝ) + 2))⌋₊, E x q := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · apply Finset.Icc_subset_Icc le_rfl
        apply Nat.floor_le_floor
        exact Real.rpow_le_rpow_of_exponent_le hx1 hθk
      · intro q _ _
        exact E_nonneg' x q
    have hmain := hX x hX0
    have hpow : Real.log (x : ℝ) ^ A ≤ Real.log (x : ℝ) ^ m := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hL1.le (Nat.le_ceil A)
    have hmpos : 0 < Real.log (x : ℝ) ^ m := pow_pos hL0 m
    have h2 : (x : ℝ) / Real.log (x : ℝ) ^ m ≤ (x : ℝ) / Real.log (x : ℝ) ^ A :=
      div_le_div_of_nonneg_left hx0.le hLA hpow
    have h3 : (x : ℝ) / Real.log (x : ℝ) ^ A ≤
        (1 + ∑ y ∈ Finset.range N, g y) * x / Real.log (x : ℝ) ^ A := by
      rw [mul_div_assoc]
      have : 0 ≤ (x : ℝ) / Real.log (x : ℝ) ^ A := div_nonneg hx0.le hLA.le
      nlinarith
    linarith
