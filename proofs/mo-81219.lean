import OMAStatements.S_mo_81219

open OMA.S_mo_81219

theorem OMA.solution : type_of% @OMA.S_mo_81219.main := by
  intro p hp A _ hpA hroot σ f hf
  classical
  rcases subsingleton_or_nontrivial A with hA | hA
  · refine ⟨f, ?_⟩
    ext m
    exact Subsingleton.elim _ _
  have : CharP A p := (CharP.charP_iff_prime_eq_zero hp).2 hpA
  have : Fact p.Prime := ⟨hp⟩
  have hd : ∀ i, MvPolynomial.pderiv i f = 0 := by
    intro i
    have h := KaehlerDifferential.mvPolynomialBasis_repr_apply A σ f i
    rw [hf, map_zero] at h
    simpa using h.symm
  have hdiv : ∀ m ∈ f.support, ∀ i, p ∣ m i := by
    intro m hm i
    by_contra h
    have hmi : 0 < m i := by
      rcases Nat.eq_zero_or_pos (m i) with h0 | h0
      · exact absurd (h0 ▸ dvd_zero p) h
      · exact h0
    have hc := MvPolynomial.coeff_pderiv (i := i) f (m - Finsupp.single i 1)
    rw [hd i, MvPolynomial.coeff_zero] at hc
    have hm' : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_same]
        omega
      · simp [Ne.symm hj]
    have hn : ((m - Finsupp.single i 1 : σ →₀ ℕ) i) + 1 = m i := by
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
      omega
    rw [hm'] at hc
    have hunit : ((((m - Finsupp.single i 1 : σ →₀ ℕ) i) : ℕ) : A) + 1 = ((m i : ℕ) : A) := by
      rw [← hn]
      push_cast
      ring
    rw [hunit] at hc
    have hz : ((m i : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
      exact h
    have hu : IsUnit ((m i : ℕ) : A) := by
      have := (IsUnit.mk0 _ hz).map (ZMod.castHom (dvd_refl p) A)
      simpa using this
    exact (MvPolynomial.mem_support_iff.1 hm) ((hu.mul_left_eq_zero).1 hc.symm)
  choose r hr using hroot
  refine ⟨∑ m ∈ f.support,
    MvPolynomial.monomial (m.mapRange (fun k => k / p) (Nat.zero_div p))
      (r (MvPolynomial.coeff m f)), ?_⟩
  conv_lhs => rw [MvPolynomial.as_sum f]
  rw [sum_pow_char p]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm2 : p • m.mapRange (fun k => k / p) (Nat.zero_div p) = m := by
    ext i
    rw [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
    exact Nat.mul_div_cancel' (hdiv m hm i)
  rw [MvPolynomial.monomial_pow, hr, hm2]
