import OMAStatements.S_mo_321194

section

open OMA.S_mo_321194

private lemma norm_le_iff_surface_nonpos {d k : ℕ}
    (x : EuclideanSpace ℝ (Fin d))
    (μ : Fin k → EuclideanSpace ℝ (Fin d))
    (j j' : Fin k) :
    ‖x - μ j‖ ≤ ‖x - μ j'‖ ↔ voronoiSurface x μ j j' ≤ 0 := by
  unfold voronoiSurface
  have h1 : 0 ≤ ‖x - μ j‖ := norm_nonneg _
  have h2 : 0 ≤ ‖x - μ j'‖ := norm_nonneg _
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

private lemma choose_two_le_sq_div_two (k : ℕ) :
    (Nat.choose k 2 : ℝ) ≤ (k : ℝ) ^ 2 / 2 := by
  have h : 2 * Nat.choose k 2 ≤ k * k := by
    rw [Nat.choose_two_right]
    have hmul : 2 * (k * (k - 1) / 2) ≤ k * (k - 1) := Nat.mul_div_le _ _
    have hsub : k * (k - 1) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
    omega
  have hr : (2 : ℝ) * (Nat.choose k 2 : ℝ) ≤ (k : ℝ) * (k : ℝ) := by
    exact_mod_cast h
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_321194.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro d n k x μ₁ μ₂ hsign i j
    constructor
    · intro h j'
      have hj := h j'
      rcases lt_trichotomy j j' with hlt | rfl | hgt
      · rw [norm_le_iff_surface_nonpos] at hj ⊢
        exact (hsign i j j' hlt).1.mp hj
      · exact le_rfl
      · have hsurf : 0 ≤ voronoiSurface (x i) μ₁ j' j := by
          unfold voronoiSurface
          have h1 : 0 ≤ ‖x i - μ₁ j‖ := norm_nonneg _
          have h2 : 0 ≤ ‖x i - μ₁ j'‖ := norm_nonneg _
          nlinarith
        have hsurf2 : 0 ≤ voronoiSurface (x i) μ₂ j' j := (hsign i j' j hgt).2.mp hsurf
        unfold voronoiSurface at hsurf2
        have h1 : 0 ≤ ‖x i - μ₂ j‖ := norm_nonneg _
        have h2 : 0 ≤ ‖x i - μ₂ j'‖ := norm_nonneg _
        nlinarith
    · intro h j'
      have hj := h j'
      rcases lt_trichotomy j j' with hlt | rfl | hgt
      · rw [norm_le_iff_surface_nonpos] at hj ⊢
        exact (hsign i j j' hlt).1.mpr hj
      · exact le_rfl
      · have hsurf : 0 ≤ voronoiSurface (x i) μ₂ j' j := by
          unfold voronoiSurface
          have h1 : 0 ≤ ‖x i - μ₂ j‖ := norm_nonneg _
          have h2 : 0 ≤ ‖x i - μ₂ j'‖ := norm_nonneg _
          nlinarith
        have hsurf1 : 0 ≤ voronoiSurface (x i) μ₁ j' j := (hsign i j' j hgt).2.mpr hsurf
        unfold voronoiSurface at hsurf1
        have h1 : 0 ≤ ‖x i - μ₁ j‖ := norm_nonneg _
        have h2 : 0 ≤ ‖x i - μ₁ j'‖ := norm_nonneg _
        nlinarith
  · intro d k
    refine ⟨(Nat.choose k 2 : ℝ) ^ (d * k), by positivity, ?_⟩
    intro n
    rw [mul_pow, mul_comm]
  · intro d c hc n k hk
    have hbase : (n : ℝ) * (Nat.choose k 2 : ℝ) ≤ (c ^ 2 / 2) * (n : ℝ) ^ 3 := by
      have hch : (Nat.choose k 2 : ℝ) ≤ (k : ℝ) ^ 2 / 2 := choose_two_le_sq_div_two k
      have hksq : (k : ℝ) ^ 2 ≤ (c * (n : ℝ)) ^ 2 := by
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have hnonneg : (0 : ℝ) ≤ (n : ℝ) * (Nat.choose k 2 : ℝ) := by positivity
    calc
      ((n : ℝ) * (Nat.choose k 2 : ℝ)) ^ (d * k)
          ≤ ((c ^ 2 / 2) * (n : ℝ) ^ 3) ^ (d * k) := pow_le_pow_left₀ hnonneg hbase (d * k)
      _ = (c ^ 2 / 2) ^ (d * k) * ((n : ℝ) ^ 3) ^ (d * k) := mul_pow _ _ _
      _ = (c ^ 2 / 2) ^ (d * k) * (n : ℝ) ^ (3 * d * k) := by
          rw [← pow_mul, mul_assoc]

end
