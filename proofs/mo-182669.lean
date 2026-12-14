import OMAStatements.S_mo_182669

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_182669.main := by
  intro p hp
  rintro ⟨z, hz, hroot⟩
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hpdeg : p.natDegree ≠ 0 := by
    intro hd
    have he := eq_C_of_natDegree_eq_zero hd
    rw [he, eval₂_C] at hroot
    change (p.coeff 0 : ℂ) = 0 at hroot
    have h0 : p.coeff 0 = 0 := by exact_mod_cast hroot
    exact hp.ne_zero (by rw [he, h0, C_0])
  let q := p.map (Int.castRingHom ℚ)
  have hqdeg : q.natDegree = p.natDegree :=
    natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)) _
  have hprim : IsPrimitive p := hp.isPrimitive hpdeg
  have hq : Irreducible q := IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim |>.mp hp
  have hqroot : q.eval₂ (algebraMap ℚ ℂ) z = 0 := by
    have hc : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := Subsingleton.elim _ _
    simpa only [q, eval₂_map, hc] using hroot
  have hinv : q.eval₂ (algebraMap ℚ ℂ) z⁻¹ = 0 := by
    have he := congrArg (starRingEnd ℂ) hqroot
    have hc : (starRingEnd ℂ).comp (algebraMap ℚ ℂ) = algebraMap ℚ ℂ := Subsingleton.elim _ _
    rwa [hom_eval₂, map_zero, hc, ← Complex.inv_eq_conj hz] at he
  have hrevroot : q.reverse.eval₂ (algebraMap ℚ ℂ) z = 0 := by
    let _ : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz0)
    simpa only [invOf_eq_inv, inv_inv] using
      (eval₂_reverse_eq_zero_iff (algebraMap ℚ ℂ) z⁻¹ q).mpr hinv
  have hmin := minpoly.dvd ℚ z (p := q) (by simpa only [aeval_def] using hqroot)
  have hminrev := minpoly.dvd ℚ z (p := q.reverse) (by simpa only [aeval_def] using hrevroot)
  have hdiv : q ∣ q.reverse := by
    rcases hq.dvd_iff.mp hmin with hu | ha
    · exact (minpoly.not_isUnit ℚ z hu).elim
    · exact ha.dvd_dvd.1.trans hminrev
  obtain ⟨r, hr⟩ := hdiv
  have hr0 : r ≠ 0 := by
    intro h
    apply hq.ne_zero
    simpa [h, reverse] using hr
  have hrd : r.natDegree = 0 := by
    have hbound := q.reverse_natDegree_le
    rw [hr, natDegree_mul hq.ne_zero hr0] at hbound
    omega
  let k := r.coeff 0
  have hrC : r = C k := eq_C_of_natDegree_eq_zero hrd
  rw [hrC, mul_comm] at hr
  have hsym (i : ℕ) (hi : i ≤ q.natDegree) :
      q.coeff (q.natDegree - i) = k * q.coeff i := by
    simpa only [coeff_reverse, revAt_le hi, coeff_C_mul] using
      congrArg (fun f : Polynomial ℚ ↦ f.coeff i) hr
  have h0 : q.leadingCoeff = k * q.coeff 0 := by simpa using hsym 0 (Nat.zero_le _)
  have hn : q.coeff 0 = k * q.leadingCoeff := by simpa using hsym _ le_rfl
  have hk : k * k = 1 := by
    apply mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hq.ne_zero)
    rw [mul_assoc, ← hn, ← h0, one_mul]
  have hsign := sq_eq_one_iff.mp (by simpa only [pow_two] using hk : k ^ 2 = 1)
  obtain ⟨ε, he, hkε⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ k = (ε : ℚ) := by
    rcases hsign with h | h
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
  refine ⟨ε, he, fun ℓ _ i hi ↦ ?_⟩
  have hs := hsym i (by rwa [hqdeg])
  rw [hqdeg, hkε] at hs
  simp only [q, coeff_map] at hs
  change (p.coeff (p.natDegree - i) : ℚ) = (ε : ℚ) * (p.coeff i : ℚ) at hs
  have hZ : p.coeff (p.natDegree - i) = ε * p.coeff i := by exact_mod_cast hs
  simpa only [coeff_map, Int.coe_castRingHom, Int.cast_mul] using
    congrArg (fun a : ℤ ↦ (a : ZMod ℓ)) hZ
