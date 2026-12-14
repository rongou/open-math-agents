import OMAStatements.S_mo_378825

open MeasureTheory OMA.S_mo_378825

theorem OMA.solution : type_of% @OMA.S_mo_378825.main := by
  intro n a _ _ U V hU hV _ hIntV hIntDiff hIntCross hWeak
  have hgrad : ∀ p, gradient U p = gradient V p + gradient (U - V) p := by
    intro p
    have h1 : gradient (U - V) p = gradient U p - gradient V p := by
      simp [gradient, fderiv_sub (hU p) (hV p)]
    rw [h1, add_sub_cancel]
  have hpt : ∀ p, (p (Fin.last n)) ^ a * ‖gradient U p‖ ^ 2 =
      (p (Fin.last n)) ^ a * ‖gradient V p‖ ^ 2 +
      2 * ((p (Fin.last n)) ^ a * inner ℝ (gradient V p) (gradient (U - V) p)) +
      (p (Fin.last n)) ^ a * ‖gradient (U - V) p‖ ^ 2 := by
    intro p
    rw [hgrad p, norm_add_sq_real]
    ring
  have hIntCross2 : IntegrableOn
      (fun p => 2 * ((p (Fin.last n)) ^ a * inner ℝ (gradient V p) (gradient (U - V) p)))
      (upperHalfSpace n) := hIntCross.const_mul 2
  have hInt1 : IntegrableOn
      (fun p => (p (Fin.last n)) ^ a * ‖gradient V p‖ ^ 2 +
        2 * ((p (Fin.last n)) ^ a * inner ℝ (gradient V p) (gradient (U - V) p)))
      (upperHalfSpace n) := hIntV.add hIntCross2
  have hsum : weightedEnergy n a U =
      weightedEnergy n a V +
      2 * (∫ p in upperHalfSpace n,
        (p (Fin.last n)) ^ a * inner ℝ (gradient V p) (gradient (U - V) p)) +
      weightedEnergy n a (U - V) := by
    unfold weightedEnergy
    simp_rw [hpt]
    rw [integral_add hInt1 hIntDiff, integral_add hIntV hIntCross2, integral_const_mul]
  have hnonneg : 0 ≤ weightedEnergy n a (U - V) := by
    unfold weightedEnergy
    apply setIntegral_nonneg
    · exact isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last n)).continuous |>.measurableSet
    · intro p hp
      exact mul_nonneg (Real.rpow_nonneg (le_of_lt hp) a) (sq_nonneg _)
  linarith
