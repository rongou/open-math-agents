import OMAStatements.S_mo_302643

open Polynomial
open scoped nonZeroDivisors

/-- Clear denominators on a finite generating family by scalar conjugation, as in
Matt Papanikolas's answer to https://mathoverflow.net/questions/302643. -/
theorem OMA.solution : type_of% @OMA.S_mo_302643.main := by
  classical
  intro F A R K _ _ _ _ _ _ _ _ _ φ hadd hmul hF h0 h1
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := F) (A := A)
  let cs := s.biUnion fun a => (φ a).coeffs
  obtain ⟨den, hden⟩ := IsLocalization.exist_integer_multiples_of_finset R⁰ cs
  let d : K := algebraMap R K (den : R)
  have hd : d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2
    (mem_nonZeroDivisors_iff_ne_zero.mp den.property)
  refine ⟨d, hd, ?_⟩
  have hgen : ∀ a ∈ s, ∃ P : R[X],
      (φ a).comp (C d * X) = C d * P.map (algebraMap R K) := by
    intro a ha
    let q := C d⁻¹ * (φ a).comp (C d * X)
    have hq : q ∈ Polynomial.lifts (algebraMap R K) := by
      rw [lifts_iff_coeff_lifts]
      intro n
      simp only [q, coeff_C_mul, comp_C_mul_X_coeff]
      rcases n with _ | (_ | n)
      · exact ⟨0, by simp [h0 a]⟩
      · rw [pow_one, mul_comm ((φ a).coeff 1), ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
        exact h1 a
      · by_cases hc : (φ a).coeff (n + 2) = 0
        · exact ⟨0, by simp [hc]⟩
        have hmem : (φ a).coeff (n + 2) ∈ cs :=
          Finset.mem_biUnion.mpr ⟨a, ha, coeff_mem_coeffs hc⟩
        obtain ⟨r, hr⟩ := hden _ hmem
        rw [Algebra.smul_def] at hr
        change algebraMap R K r = d * (φ a).coeff (n + 2) at hr
        refine ⟨r * (den : R) ^ n, ?_⟩
        rw [map_mul, map_pow, hr]
        change (d * (φ a).coeff (n + 2)) * d ^ n = _
        field_simp
        ring
    obtain ⟨P, hP⟩ := (mem_lifts q).mp hq
    exact ⟨P, by rw [hP]; simp only [q, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hd, map_one, one_mul]⟩
  intro a
  have ha : a ∈ Algebra.adjoin F (↑s : Set A) := by simp [hs]
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact hgen a ha
  | algebraMap c =>
    obtain ⟨r, hr⟩ := hF c
    refine ⟨C r * X, ?_⟩
    rw [hr]
    simp only [C_mul_comp, X_comp, Polynomial.map_mul, map_C, map_X]
    ac_rfl
  | add a b _ _ ha hb =>
    obtain ⟨P, hP⟩ := ha
    obtain ⟨Q, hQ⟩ := hb
    exact ⟨P + Q, by rw [hadd, add_comp, hP, hQ, Polynomial.map_add, mul_add]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨P, hP⟩ := ha
    obtain ⟨Q, hQ⟩ := hb
    exact ⟨P.comp Q, by
      rw [hmul, comp_assoc, hQ, Polynomial.map_comp, ← C_mul_comp, ← hP, comp_assoc, C_mul_comp, X_comp]⟩
