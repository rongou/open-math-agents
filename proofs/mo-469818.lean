import OMAStatements.S_mo_469818
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_469818.main := by
  refine ⟨?_, ?_⟩
  · intro n hn P hP U₁ h₁ U₂ h₂ h
    have k1 : U₁.conjTranspose * U₁ = 1 := by
      have := Matrix.mem_unitaryGroup_iff'.mp h₁
      rwa [Matrix.star_eq_conjTranspose] at this
    have k2 : U₂.conjTranspose * U₂ = 1 := by
      have := Matrix.mem_unitaryGroup_iff'.mp h₂
      rwa [Matrix.star_eq_conjTranspose] at this
    have e : U₁.conjTranspose * P * U₁ = -(U₂.conjTranspose * P * U₂) :=
      eq_neg_of_add_eq_zero_left h
    have d := congrArg Matrix.det e
    rw [Matrix.det_neg, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
      Fintype.card_fin, hn.neg_one_pow] at d
    have u1 := congrArg Matrix.det k1
    have u2 := congrArg Matrix.det k2
    rw [Matrix.det_mul, Matrix.det_one] at u1 u2
    apply hP
    linear_combination (d - P.det * u1 - P.det * u2) / 2
  · intro U₁ h₁ U₂ h₂ h
    have k1 : U₁ * U₁.conjTranspose = 1 := by
      have := Matrix.mem_unitaryGroup_iff.mp h₁
      rwa [Matrix.star_eq_conjTranspose] at this
    have k2 : U₂ * U₂.conjTranspose = 1 := by
      have := Matrix.mem_unitaryGroup_iff.mp h₂
      rwa [Matrix.star_eq_conjTranspose] at this
    have hX := h !![0, 1; 1, 0] (by simp)
    have hZ := h !![1, 0; 0, -1] (by simp)
    have hY := h !![0, -1; 1, 0] (by simp)
    have hXZ : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, -1] = !![0, -1; 1, 0] := by
      rw [Matrix.mul_fin_two]; simp
    set X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    set Z : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    set Y : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]
    have mulc : ∀ U : Matrix (Fin 2) (Fin 2) ℂ, U * U.conjTranspose = 1 →
        U.conjTranspose * Y * U = (U.conjTranspose * X * U) * (U.conjTranspose * Z * U) := by
      intro U k
      rw [← hXZ]
      calc U.conjTranspose * (X * Z) * U = U.conjTranspose * X * (U * U.conjTranspose) * Z * U := by
            rw [k]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    have fX := eq_neg_of_add_eq_zero_left hX
    have fZ := eq_neg_of_add_eq_zero_left hZ
    have gY : U₂.conjTranspose * Y * U₂ = 0 := by
      have h1 := mulc U₁ k1
      have h2 := mulc U₂ k2
      rw [fX, fZ, neg_mul_neg, ← h2] at h1
      rw [h1] at hY
      have : (2 : ℂ) • (U₂.conjTranspose * Y * U₂) = 0 := by rw [two_smul]; exact hY
      exact (smul_eq_zero.mp this).resolve_left (by norm_num)
    have : Y = U₂ * (U₂.conjTranspose * Y * U₂) * U₂.conjTranspose := by
      simp only [← Matrix.mul_assoc, k2, Matrix.one_mul]
      rw [Matrix.mul_assoc, k2, Matrix.mul_one]
    rw [gY, Matrix.mul_zero, Matrix.zero_mul] at this
    have := congrFun (congrFun this 0) 1
    simp [Y] at this

