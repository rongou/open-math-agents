import OMAStatements.S_mo_491822

theorem OMA.solution : type_of% @OMA.S_mo_491822.main := by
  intro B _ _ _ M q hq hq_idem hq_star τ hτ_re hτ_im Φ hΦ_ext hΦ_cent hΦ_pos
  have hτ_ne : τ ⟨q, hq⟩ ≠ 0 := by
    intro h0
    rw [h0] at hτ_re
    simp at hτ_re
  have hτ_eq : τ ⟨q, hq⟩ = ((τ ⟨q, hq⟩).re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [hτ_im]
  let Ψ : B →ₗ[ℂ] ℂ :=
    { toFun := fun T => (τ ⟨q, hq⟩)⁻¹ * Φ (q * T * q)
      map_add' := fun T₁ T₂ => by
        simp only [mul_add, add_mul, map_add]
      map_smul' := fun c T => by
        simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, map_smul, smul_eq_mul,
          RingHom.id_apply]
        ring }
  refine ⟨Ψ, ?_, ?_, ?_, ?_⟩
  · change (τ ⟨q, hq⟩)⁻¹ * Φ (q * q * q) = 1
    rw [hq_idem, hq_idem, hΦ_ext ⟨q, hq⟩, inv_mul_cancel₀ hτ_ne]
  · intro a hqa haq
    change (τ ⟨q, hq⟩)⁻¹ * Φ (q * (a : B) * q) = (τ ⟨q, hq⟩)⁻¹ * τ a
    rw [hqa, haq, hΦ_ext a]
  · intro a ha hqa haq T hqT hTq
    change (τ ⟨q, hq⟩)⁻¹ * Φ (q * (a * T) * q) = (τ ⟨q, hq⟩)⁻¹ * Φ (q * (T * a) * q)
    have h1 : q * (a * T) * q = a * T := by rw [← mul_assoc, hqa, mul_assoc, hTq]
    have h2 : q * (T * a) * q = T * a := by rw [← mul_assoc, hqT, mul_assoc, haq]
    rw [h1, h2, hΦ_cent a ha T]
  · intro T
    change 0 ≤ ((τ ⟨q, hq⟩)⁻¹ * Φ (q * (star T * T) * q)).re ∧
      ((τ ⟨q, hq⟩)⁻¹ * Φ (q * (star T * T) * q)).im = 0
    have hstar : q * (star T * T) * q = star (T * q) * (T * q) := by
      rw [star_mul, hq_star]
      simp only [mul_assoc]
    rw [hstar]
    obtain ⟨hre, him⟩ := hΦ_pos (T * q)
    rw [hτ_eq, ← Complex.ofReal_inv, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    refine ⟨?_, ?_⟩
    · simp only [zero_mul, sub_zero]
      exact mul_nonneg (inv_nonneg.mpr hτ_re.le) hre
    · simp only [him, mul_zero, zero_mul, add_zero]
