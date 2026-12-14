import OMAStatements.S_mo_506320

open OMA.S_mo_506320 Polynomial

private noncomputable def a (j : ℕ) : ℚ := (1 - (j : ℚ)) / j.factorial

private noncomputable def F (z : ℂ) := (1-z) * Complex.exp z

private lemma dF (j : ℕ) :
    iteratedDeriv j F = fun z => (1 - (j : ℂ) - z) * Complex.exp z := by
  induction j with
  | zero => simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero]; rfl
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    have h : HasDerivAt (fun w : ℂ => 1 - (j : ℂ) - w) (-1) z := by
      exact (hasDerivAt_id z).const_sub (1 - (j : ℂ))
    change deriv ((fun w : ℂ => 1 - (j : ℂ) - w) * Complex.exp) z = _
    rw [(h.mul (Complex.hasDerivAt_exp z)).deriv]
    push_cast
    ring

private noncomputable def P (p : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range (p+1), monomial j (a j)

private noncomputable def Q (p : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range (p+1), monomial j ((1-(j : ℤ)) * (p.factorial / j.factorial : ℕ))

private lemma cQ (p j : ℕ) (hj : j ≤ p) :
    (Q p).coeff j = (1-(j : ℤ)) * (p.factorial / j.factorial : ℕ) := by
  simp [Q, coeff_sum, coeff_monomial, hj, Nat.lt_succ_iff, eq_comm]

private lemma cP (p j : ℕ) (hj : j ≤ p) : (P p).coeff j = a j := by
  simp [P, coeff_sum, coeff_monomial, hj, Nat.lt_succ_iff, eq_comm]

private lemma degQ (p : ℕ) (hp : 1 < p) : (Q p).natDegree = p := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_monomial_le _).trans (by simpa using hj)
  · rw [cQ p p le_rfl, Nat.div_self (Nat.factorial_pos _)]
    push_cast
    omega

private lemma Qmap (p : ℕ) :
    (Q p).map (Int.castRingHom ℚ) = C (p.factorial : ℚ) * P p := by
  ext j
  by_cases hj : j ≤ p
  · rw [coeff_map, cQ p j hj, coeff_C_mul, cP p j hj, a]
    have h := Nat.div_mul_cancel (Nat.factorial_dvd_factorial hj)
    have h' : (↑(p.factorial / j.factorial) : ℚ) * j.factorial = p.factorial := by exact_mod_cast h
    simp only [map_mul, map_sub, map_one, map_natCast]
    field_simp
    linear_combination (1 - (j : ℚ)) * h'
  · simp [Q, P, coeff_sum, coeff_C_mul, coeff_monomial, Nat.lt_succ_iff, hj, eq_comm]

private lemma irrQ (p : ℕ) (hp : p.Prime) : Irreducible (Q p) := by
  have hp1 := hp.one_lt
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hd := degQ p hp1
  have hlead : (Q p).leadingCoeff = 1 - (p : ℤ) := by
    simp [leadingCoeff, hd, cQ p p le_rfl, Nat.div_self (Nat.factorial_pos _)]
  have hstep : p.factorial = p * (p-1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ p by omega), Nat.factorial_succ]
    congr 1 <;> omega
  have hprev : (Q p).coeff (p-1) = (1-(p-1 : ℕ) : ℤ) * p := by
    rw [cQ p (p-1) (by omega), hstep, Nat.mul_div_cancel _ (Nat.factorial_pos _)]
  apply irreducible_of_eisenstein_criterion (P := Ideal.span {(p : ℤ)})
  · exact Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp)
  · rw [hlead, Ideal.mem_span_singleton]
    intro h
    have h' : (p : ℤ) ∣ 1 := by simpa using dvd_add h (dvd_refl (p : ℤ))
    exact hp.not_dvd_one (by exact_mod_cast h')
  · intro j hj
    have hj' : j < p := by simpa [degree_eq_natDegree (show Q p ≠ 0 from by
      intro h; simp [h] at hd; omega), hd] using hj
    rw [cQ p j (by omega), Ideal.mem_span_singleton]
    obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial (show j ≤ p-1 by omega)
    have he : p.factorial / j.factorial = p*k := by
      rw [hstep, hk, mul_left_comm, Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]
    rw [he]
    push_cast
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  · exact natDegree_pos_iff_degree_pos.mp (by omega)
  · rw [cQ p 0 (Nat.zero_le _), Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp only [Nat.cast_zero, sub_zero, Nat.factorial_zero, Nat.div_one, one_mul]
    intro h
    have hn : p^2 ∣ p.factorial := by exact_mod_cast h
    rw [hstep, pow_two, mul_dvd_mul_iff_left hp.ne_zero] at hn
    exact (hp.dvd_factorial.mp hn).not_gt (by omega)
  · rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    have h₁ := (C_dvd_iff_dvd_coeff _ _).mp hr p
    have h₂ := (C_dvd_iff_dvd_coeff _ _).mp hr (p-1)
    rw [cQ p p le_rfl, Nat.div_self (Nat.factorial_pos _)] at h₁
    rw [hprev] at h₂
    have hcast : (↑(p-1) : ℤ) = (p : ℤ) - 1 := by omega
    rw [hcast] at h₂
    apply isUnit_iff_dvd_one.mpr
    have hh := dvd_add h₂ (dvd_mul_of_dvd_right h₁ (1-(p : ℤ)))
    convert hh using 1 <;> push_cast <;> ring

private lemma irrP (p : ℕ) (hp : p.Prime) : Irreducible (P p) := by
  have h := irrQ p hp
  have h' := ((h.isPrimitive (by rw [degQ p hp.one_lt]; exact hp.ne_zero)).irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp h
  change Irreducible ((Q p).map (Int.castRingHom ℚ)) at h'
  rw [Qmap, mul_comm] at h'
  exact (irreducible_mul_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by positivity)))).mp h'

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506320.main) := by
  classical
  intro hm
  have ha (j : ℕ) : (a j : ℂ) = iteratedDeriv j F 0 / j.factorial := by
    rw [dF]
    simp [a]
  have hnorm : normalized F := by
    refine ⟨0, Or.inl ⟨[(1,1)], by simp, ?_⟩⟩
    intro z
    simp [F, primary, Finset.sum_range_succ]
  have hf : Differentiable ℂ F := by unfold F; fun_prop
  have hnon (m : ℕ) : ∃ n ≥ m, iteratedDeriv n F 0 ≠ 0 := by
    refine ⟨m+2, by omega, ?_⟩
    rw [dF]
    simp
    intro h
    have : (m+2 : ℕ) = 1 := by exact_mod_cast (sub_eq_zero.mp h).symm
    omega
  have h := hm F (fun _ => 0) F hf (by fun_prop) hnon hnorm (by simp) (fun j => (a j : ℂ)) ha
  have hZ : {z : ℂ | z ≠ 0 ∧ F z = 0} = {1} := by
    ext z
    simp [F, Complex.exp_ne_zero, sub_eq_zero]
    aesop
  have hfin : finiteZeroExtension F (fun j => (a j : ℂ)) := by
    unfold finiteZeroExtension
    rw [hZ]
    have hc : Subfield.closure (Set.range fun j => (a j : ℂ)) = ⊥ :=
      bot_unique (Subfield.closure_le.mpr (by rintro _ ⟨j,rfl⟩; exact SubfieldClass.ratCast_mem _ _))
    have hz : Subfield.closure ({1} : Set ℂ) = ⊥ :=
      bot_unique (Subfield.closure_le.mpr (by simp))
    rw [hc, hz]
    refine ⟨le_rfl, 1, fun _ => 1, by simp, ?_⟩
    intro z hz
    exact ⟨fun _ => z, by simpa, by simp⟩
  obtain ⟨H, hH, hfinite, n, hn, hs⟩ := h.mpr hfin
  obtain ⟨p, hpbound, hp⟩ := Nat.exists_infinite_primes (max n (Nat.card H + 1))
  have hpres : presents (Rat.castHom ℂ) (P p) (fun j => (a j : ℂ)) p := by
    constructor
    · apply le_antisymm
      · rintro _ ⟨r, rfl⟩
        exact SubfieldClass.ratCast_mem _ _
      · apply Subfield.closure_le.mpr
        rintro _ ⟨j, hj, rfl⟩
        exact ⟨a j, rfl⟩
    · simp [P, Polynomial.map_sum, map_monomial]
  obtain ⟨e⟩ := hs p (by omega) ℚ (Rat.castHom ℂ) (P p) hpres
  have hdeg : (P p).natDegree = p := by
    have hmap := congrArg natDegree (Qmap p)
    rw [natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective) _,
      degQ p hp.one_lt, natDegree_C_mul (by positivity)] at hmap
    exact hmap.symm
  have hdiv := Gal.prime_degree_dvd_card (irrP p hp) (by rw [hdeg]; exact hp)
  rw [hdeg, Nat.card_congr e.toEquiv] at hdiv
  have hpos := Nat.card_pos (α := H)
  have := Nat.le_of_dvd hpos hdiv
  omega
