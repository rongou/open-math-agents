import OMAStatements.S_arxiv_1804_03438

open scoped InnerProductSpace

namespace OMA.Frame

theorem cancel {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : (H →L[ℂ] H)ˣ) (m : ℤ) (z : H) :
    (↑(T ^ m) : H →L[ℂ] H) ((↑(T ^ (-m)) : H →L[ℂ] H) z) = z := by
  rw [← ContinuousLinearMap.mul_apply, ← Units.val_mul, ← zpow_add]
  simp

theorem adj_cancel {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : (H →L[ℂ] H)ˣ) (m : ℤ) (w : H) :
    (↑(T ^ (-m)) : H →L[ℂ] H).adjoint ((↑(T ^ m) : H →L[ℂ] H).adjoint w) = w := by
  apply ext_inner_right ℂ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left, cancel]

end OMA.Frame

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_03438.main := by
  intro H _ _ _ T f A B hA hB hfr
  have hAB : 0 ≤ A / B := (div_pos hA hB).le
  have hc : 0 < Real.sqrt (A / B) := Real.sqrt_pos.mpr (div_pos hA hB)
  have hadj : ∀ (n : ℤ) (x : H),
      Real.sqrt (A / B) * ‖x‖ ≤ ‖(↑(T ^ n) : H →L[ℂ] H).adjoint x‖ := by
    intro n x
    obtain ⟨-, hlow, -⟩ := hfr x
    obtain ⟨-, -, hup⟩ := hfr ((↑(T ^ n) : H →L[ℂ] H).adjoint x)
    dsimp only at hlow hup
    have hre : (∑' j : ℤ, ‖⟪(↑(T ^ n) : H →L[ℂ] H).adjoint x, (↑(T ^ j) : H →L[ℂ] H) f⟫_ℂ‖ ^ 2)
        = ∑' j : ℤ, ‖⟪x, (↑(T ^ j) : H →L[ℂ] H) f⟫_ℂ‖ ^ 2 := by
      rw [← (Equiv.addLeft n).tsum_eq (fun j : ℤ => ‖⟪x, (↑(T ^ j) : H →L[ℂ] H) f⟫_ℂ‖ ^ 2)]
      congr 1
      funext j
      rw [ContinuousLinearMap.adjoint_inner_left]
      simp only [Equiv.coe_addLeft, zpow_add, Units.val_mul, ContinuousLinearMap.mul_apply]
    rw [hre] at hup
    have h2 : (Real.sqrt (A / B) * ‖x‖) ^ 2 ≤ ‖(↑(T ^ n) : H →L[ℂ] H).adjoint x‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hAB, div_mul_eq_mul_div, div_le_iff₀ hB]
      linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp h2
  have hnorm : ∀ m : ℤ, ‖(↑(T ^ m) : H →L[ℂ] H)‖ ≤ 1 / Real.sqrt (A / B) := by
    intro m
    have e : ‖(↑(T ^ m) : H →L[ℂ] H)‖ = ‖(↑(T ^ m) : H →L[ℂ] H).adjoint‖ :=
      (LinearIsometryEquiv.norm_map _ _).symm
    rw [e]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    have h := hadj (-m) ((↑(T ^ m) : H →L[ℂ] H).adjoint w)
    rw [OMA.Frame.adj_cancel] at h
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc]
    linarith
  intro n x
  refine ⟨?_, hadj n x⟩
  have h1 := (↑(T ^ (-n)) : H →L[ℂ] H).le_opNorm ((↑(T ^ n) : H →L[ℂ] H) x)
  have h2 : (↑(T ^ (-n)) : H →L[ℂ] H) ((↑(T ^ n) : H →L[ℂ] H) x) = x := by
    have h3 := OMA.Frame.cancel T (-n) x
    rwa [neg_neg] at h3
  rw [h2] at h1
  have h4 := hnorm (-n)
  have h5 : ‖x‖ ≤ 1 / Real.sqrt (A / B) * ‖(↑(T ^ n) : H →L[ℂ] H) x‖ :=
    le_trans h1 (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc] at h5
  linarith
