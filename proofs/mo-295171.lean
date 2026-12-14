import OMAStatements.S_mo_295171

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_295171.main := by
  intro p hp
  have hp_prime : p.Prime := hp.out
  refine ⟨?_, ?_, ?_⟩
  · -- Special fiber (ZMod p)[X] / (p X) ≅ (ZMod p)[X] is not finite over ZMod p
    have hzero : (p : Polynomial (ZMod p)) * X = 0 := by
      rw [← map_natCast C, ZMod.natCast_self, map_zero, zero_mul]
    rw [hzero, Ideal.span_singleton_zero]
    intro hfin
    have hfin_poly : Module.Finite (ZMod p) (Polynomial (ZMod p)) := by
      have e : Polynomial (ZMod p) ≃ₗ[ZMod p]
          (Polynomial (ZMod p) ⧸ (⊥ : Ideal (Polynomial (ZMod p)))) :=
        (Submodule.quotEquivOfEqBot ⊥ rfl).symm
      exact Module.Finite.equiv e.symm
    have hfin_nat : Finite ℕ := Module.Finite.finite_basis (Polynomial.basisMonomials (ZMod p))
    exact not_finite ℕ
  · -- ℤ[X] / (p X) has nontrivial p-torsion: the image of X
    refine ⟨Ideal.Quotient.mk (Ideal.span {(p : Polynomial ℤ) * X}) X, ?_, ?_⟩
    · intro h0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
      obtain ⟨q, hq⟩ := h0
      have hcoeff := congr_arg (fun f => coeff f 1) hq
      simp only [coeff_X_one, mul_assoc, coeff_natCast_mul] at hcoeff
      have hdvd : (p : ℤ) ∣ 1 := ⟨coeff (X * q) 1, hcoeff⟩
      have hunit : IsUnit (p : ℤ) := isUnit_of_dvd_one hdvd
      rw [Int.isUnit_iff] at hunit
      have hp2 : 2 ≤ p := hp_prime.two_le
      omega
    · rw [zsmul_eq_mul, Int.cast_natCast,
        ← map_natCast (Ideal.Quotient.mk (R := Polynomial ℤ) (Ideal.span {(p : Polynomial ℤ) * X})),
        ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  · -- Generic fiber ℚ[X] / (p X) ≃ₐ[ℚ] ℚ via evaluation at 0
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    let φ : Polynomial ℚ →ₐ[ℚ] ℚ := Polynomial.aeval 0
    have hker : RingHom.ker φ.toRingHom = Ideal.span {(p : Polynomial ℚ) * X} := by
      ext f
      simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        φ, Ideal.mem_span_singleton]
      constructor
      · intro hf
        have hf0 : f.coeff 0 = 0 := by
          simpa [Polynomial.aeval_def, Polynomial.eval₂_at_zero] using hf
        have hdvd : X ∣ f := Polynomial.X_dvd_iff.mpr hf0
        obtain ⟨q, rfl⟩ := hdvd
        refine ⟨C ((p : ℚ)⁻¹) * q, ?_⟩
        have h1 : C (p : ℚ)⁻¹ * (p : Polynomial ℚ) = 1 := by
          rw [← map_natCast C, ← map_mul, inv_mul_cancel₀ hp_ne, map_one]
        calc X * q = 1 * (X * q) := (one_mul _).symm
          _ = (C (p : ℚ)⁻¹ * (p : Polynomial ℚ)) * (X * q) := by rw [h1]
          _ = ((p : Polynomial ℚ) * X) * (C (p : ℚ)⁻¹ * q) := by ring
      · rintro ⟨q, rfl⟩
        simp
    have hsurj : Function.Surjective φ := fun r => ⟨C r, by simp [φ]⟩
    exact ⟨(Ideal.quotientEquivAlgOfEq ℚ hker.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective hsurj)⟩
