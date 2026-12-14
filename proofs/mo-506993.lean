import OMAStatements.S_mo_506993
import Mathlib.LinearAlgebra.LinearIndependent.Basic

theorem OMA.solution : type_of% @OMA.S_mo_506993.main := by
  constructor
  · intro H _ _ G L B C hC hG hL hsym hpsd hlow
    have hM1 : 1 ≤ max 1 C := le_max_left 1 C
    have hMC : C ≤ max 1 C := le_max_right 1 C
    have hMpos : 0 ≤ max 1 C := le_trans zero_le_one hM1
    have hdiag : ∀ φ : H, B φ φ ≤ max 1 C * (G φ + L φ) := by
      intro φ
      have h1 : B φ φ ≤ G φ + C * L φ := by linarith [hlow φ]
      have h2 : G φ ≤ max 1 C * G φ := by nlinarith [hG φ]
      have h3 : C * L φ ≤ max 1 C * L φ := mul_le_mul_of_nonneg_right hMC (hL φ)
      linarith
    have hcs : ∀ φ ψ : H, B φ ψ ^ 2 ≤ B φ φ * B ψ ψ := by
      intro φ ψ
      have hquad : ∀ t : ℝ, 0 ≤ B φ φ * t ^ 2 + 2 * B φ ψ * t + B ψ ψ := by
        intro t
        have h := hpsd (t • φ + ψ)
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h
        rw [hsym ψ φ] at h
        linarith
      rcases eq_or_lt_of_le (hpsd φ) with h0 | hpos
      · have hzero : B φ ψ = 0 := by
          by_contra hne
          have h := hquad (-(B ψ ψ + 1) / (2 * B φ ψ))
          rw [← h0, zero_mul, zero_add] at h
          have hcancel : 2 * B φ ψ * (-(B ψ ψ + 1) / (2 * B φ ψ)) = -(B ψ ψ + 1) := by
            field_simp [hne]
          linarith
        rw [hzero, ← h0]
        norm_num
      · have h := hquad (-(B φ ψ) / B φ φ)
        have hsimp : B φ φ * (-(B φ ψ) / B φ φ) ^ 2 + 2 * B φ ψ * (-(B φ ψ) / B φ φ) + B ψ ψ =
            (B φ φ * B ψ ψ - B φ ψ ^ 2) / B φ φ := by
          field_simp [hpos.ne']
          ring
        rw [hsimp, div_nonneg_iff] at h
        rcases h with ⟨hnum, _⟩ | ⟨_, hden⟩
        · linarith
        · linarith
    refine ⟨hdiag, ?_⟩
    intro φ ψ
    have hsq_le : B φ ψ ^ 2 ≤ (max 1 C * Real.sqrt (G φ + L φ) * Real.sqrt (G ψ + L ψ)) ^ 2 := by
      have hprod : B φ φ * B ψ ψ ≤ (max 1 C * (G φ + L φ)) * (max 1 C * (G ψ + L ψ)) :=
        mul_le_mul (hdiag φ) (hdiag ψ) (hpsd ψ) (mul_nonneg hMpos (add_nonneg (hG φ) (hL φ)))
      have hrhs : (max 1 C * Real.sqrt (G φ + L φ) * Real.sqrt (G ψ + L ψ)) ^ 2 =
          (max 1 C * (G φ + L φ)) * (max 1 C * (G ψ + L ψ)) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (add_nonneg (hG φ) (hL φ)),
          Real.sq_sqrt (add_nonneg (hG ψ) (hL ψ))]
        ring
      linarith [hcs φ ψ]
    have hnonneg : 0 ≤ max 1 C * Real.sqrt (G φ + L φ) * Real.sqrt (G ψ + L ψ) := by
      positivity
    rw [← Real.sqrt_sq_eq_abs (B φ ψ)]
    calc Real.sqrt (B φ ψ ^ 2)
        ≤ Real.sqrt ((max 1 C * Real.sqrt (G φ + L φ) * Real.sqrt (G ψ + L ψ)) ^ 2) :=
          Real.sqrt_le_sqrt hsq_le
      _ = max 1 C * Real.sqrt (G φ + L φ) * Real.sqrt (G ψ + L ψ) := Real.sqrt_sq hnonneg
  · intro U W Z _ _ _ _ _ _ A B T P ν u w hT hAu hPinj hBw hlin
    constructor
    · intro k
      rw [hT u (w k), hAu, hBw k, map_smul, map_smul, LinearMap.smul_apply, neg_smul, neg_add_cancel]
    · have hker : LinearMap.ker (P u) = ⊥ := by
        rw [LinearMap.ker_eq_bot']
        exact hPinj
      exact hlin.map' (P u) hker
