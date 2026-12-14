import OMAStatements.S_mo_127212
namespace W127212
open MvPolynomial OMA.S_mo_127212

lemma fiber_surj (p : ℕ) : Function.Surjective (toFiber p) :=
  MvPolynomial.map_surjective _ (ZMod.intCast_surjective)

lemma fiber_ker_le (P : Ideal ZXY) (p : ℕ) (hmem : (C (p : ℤ) : ZXY) ∈ P) :
    RingHom.ker (toFiber p) ≤ P := by
  unfold toFiber
  rw [MvPolynomial.ker_map, ZMod.ker_intCastRingHom, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨x, hx, rfl⟩
  rw [Set.mem_singleton_iff] at hx
  rw [hx]; exact hmem

lemma fiber_comap_map (P : Ideal ZXY) (p : ℕ) (hmem : (C (p : ℤ) : ZXY) ∈ P) :
    Ideal.comap (toFiber p) (Ideal.map (toFiber p) P) = P := by
  rw [Ideal.comap_map_of_surjective _ (fiber_surj p)]
  exact sup_eq_left.mpr (fiber_ker_le P p hmem)

lemma mem_of_char (P : Ideal ZXY) (p : ℕ) [CharP (ZXY ⧸ P) p] : (C (p : ℤ) : ZXY) ∈ P := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have h : (Ideal.Quotient.mk P) (C (p : ℤ)) = ((p : ℕ) : ZXY ⧸ P) := by
    simp
  rw [h]
  exact CharP.cast_eq_zero _ p

end W127212

open MvPolynomial OMA.S_mo_127212 W127212 in
theorem OMA.solution : type_of% @OMA.S_mo_127212.main := by
  refine ⟨fun P => ⟨fun hP => ?_, ?_⟩, fun I _ P => ⟨?_, ?_⟩⟩
  · -- prime: split by characteristic of the quotient domain
    haveI := hP
    obtain ⟨q, hq⟩ := CharP.exists (ZXY ⧸ P)
    haveI := hq
    rcases CharP.char_is_prime_or_zero (ZXY ⧸ P) q with hqp | hq0
    · right
      have hmem := mem_of_char P q
      refine ⟨q, hqp, Ideal.map (toFiber q) P, ?_, fiber_comap_map P q hmem⟩
      exact Ideal.map_isPrime_of_surjective (fiber_surj q) (fiber_ker_le P q hmem)
    · left
      subst hq0
      letI := MvPolynomial.algebraMvPolynomial (σ := Fin 2) (R := ℤ) (S := ℚ)
      have hloc : IsLocalization ((nonZeroDivisors ℤ).map (C (σ := Fin 2)))
          (MvPolynomial (Fin 2) ℚ) := MvPolynomial.isLocalization (nonZeroDivisors ℤ) ℚ
      have hdisj : Disjoint (((nonZeroDivisors ℤ).map (C (σ := Fin 2)) : Submonoid ZXY) : Set ZXY)
          (P : Set ZXY) := by
        rw [Set.disjoint_left]
        rintro _ ⟨n, hn, rfl⟩ hnP
        have h0 : (Ideal.Quotient.mk P) (C n) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hnP
        have h1 : (Ideal.Quotient.mk P) (C n) = ((n : ℤ) : ZXY ⧸ P) := by simp
        rw [h1] at h0
        have h2 : n = 0 := by
          have := (CharP.intCast_eq_zero_iff (ZXY ⧸ P) 0 n).mp h0
          simpa using this
        exact (mem_nonZeroDivisors_iff_ne_zero.mp hn) h2
      refine ⟨Ideal.map toGeneric P, ?_, ?_⟩
      · exact IsLocalization.isPrime_of_isPrime_disjoint
          ((nonZeroDivisors ℤ).map (C (σ := Fin 2))) (MvPolynomial (Fin 2) ℚ) P hP hdisj
      · exact IsLocalization.under_map_of_isPrime_disjoint
          ((nonZeroDivisors ℤ).map (C (σ := Fin 2))) (MvPolynomial (Fin 2) ℚ) hP hdisj
  · rintro (⟨J, hJ, rfl⟩ | ⟨p, _, J, hJ, rfl⟩)
    · exact Ideal.comap_isPrime _ J
    · exact Ideal.comap_isPrime _ J
  · rintro ⟨hIP, hPmax⟩
    haveI := hPmax
    haveI : P.IsPrime := hPmax.isPrime
    obtain ⟨q, hq⟩ := CharP.exists (ZXY ⧸ P)
    haveI := hq
    letI : Field (ZXY ⧸ P) := Ideal.Quotient.field P
    rcases CharP.char_is_prime_or_zero (ZXY ⧸ P) q with hqp | hq0
    · have hmem := mem_of_char P q
      refine ⟨q, hqp, Ideal.map (toFiber q) P, ?_, Ideal.map_mono hIP, fiber_comap_map P q hmem⟩
      rcases Ideal.map_eq_top_or_isMaximal_of_surjective (toFiber q) (fiber_surj q) hPmax with h | h
      · exfalso
        have := fiber_comap_map P q hmem
        rw [h, Ideal.comap_top] at this
        exact hPmax.ne_top this.symm
      · exact h
    · exfalso
      subst hq0
      haveI : CharZero (ZXY ⧸ P) := CharP.charP_to_charZero _
      have hfin : Module.Finite ℤ (ZXY ⧸ P) :=
        Module.Finite.of_surjective (Ideal.Quotient.factor hIP).toIntAlgHom.toLinearMap
          (Ideal.Quotient.factor_surjective hIP)
      haveI : Algebra.IsIntegral ℤ (ZXY ⧸ P) := Algebra.IsIntegral.of_finite ℤ _
      have hinj : Function.Injective (algebraMap ℤ (ZXY ⧸ P)) :=
        (algebraMap ℤ (ZXY ⧸ P)).injective_int
      exact Int.not_isField
        (isField_of_isIntegral_of_isField hinj (Field.toIsField (ZXY ⧸ P)))
  · rintro ⟨p, _, J, hJ, hIJ, rfl⟩
    haveI := hJ
    exact ⟨Ideal.map_le_iff_le_comap.mp hIJ, Ideal.comap_isMaximal_of_surjective _ (fiber_surj p)⟩
