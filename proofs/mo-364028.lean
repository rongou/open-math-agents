import OMAStatements.S_mo_364028

namespace OMA.S_mo_364028_Proof

open Polynomial

private lemma norm_z_eq : ‖OMA.S_mo_364028.z‖ = Real.sqrt (7 + 4 * Real.sqrt 2) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  have hre : OMA.S_mo_364028.z.re = 1 := by
    simp [OMA.S_mo_364028.z]
  have him : OMA.S_mo_364028.z.im = 2 + Real.sqrt 2 := by
    simp [OMA.S_mo_364028.z]
  rw [hre, him]
  congr 1
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  nlinarith [hsq]

private lemma p_monic : OMA.S_mo_364028.p.Monic := by
  unfold OMA.S_mo_364028.p
  have h1 : (X ^ 4 : Polynomial ℚ).Monic := monic_X_pow 4
  have h2 : (-14 * X ^ 2 + 17 : Polynomial ℚ).degree < (X ^ 4 : Polynomial ℚ).degree := by
    compute_degree!
  have heq : (X ^ 4 - 14 * X ^ 2 + 17 : Polynomial ℚ) = X ^ 4 + (-14 * X ^ 2 + 17) := by ring
  rw [heq]
  exact h1.add_of_left h2

private lemma aeval_norm_z : Polynomial.aeval ‖OMA.S_mo_364028.z‖ OMA.S_mo_364028.p = 0 := by
  rw [norm_z_eq]
  unfold OMA.S_mo_364028.p
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
  have hpos : (0 : ℝ) ≤ 7 + 4 * Real.sqrt 2 := by positivity
  have hsq1 : Real.sqrt (7 + 4 * Real.sqrt 2) ^ 2 = 7 + 4 * Real.sqrt 2 := Real.sq_sqrt hpos
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have h4 : Real.sqrt (7 + 4 * Real.sqrt 2) ^ 4 = (7 + 4 * Real.sqrt 2) ^ 2 := by
    calc Real.sqrt (7 + 4 * Real.sqrt 2) ^ 4
        = (Real.sqrt (7 + 4 * Real.sqrt 2) ^ 2) ^ 2 := by ring
      _ = (7 + 4 * Real.sqrt 2) ^ 2 := by rw [hsq1]
  rw [h4, hsq1]
  nlinarith [hsq2]

private lemma irred_mod3 : Irreducible (X ^ 4 + X ^ 2 + 2 : Polynomial (ZMod 3)) := by
  set q : Polynomial (ZMod 3) := X ^ 4 + X ^ 2 + 2
  have hq_deg : q.natDegree = 4 := by
    dsimp [q]
    compute_degree!
  have hq_monic : q.Monic := by
    dsimp [q]
    have h1 : (X ^ 4 : Polynomial (ZMod 3)).Monic := monic_X_pow 4
    have h2 : (X ^ 2 + 2 : Polynomial (ZMod 3)).degree < (X ^ 4 : Polynomial (ZMod 3)).degree := by
      compute_degree!
    have heq : (X ^ 4 + X ^ 2 + 2 : Polynomial (ZMod 3)) = X ^ 4 + (X ^ 2 + 2) := by ring
    rw [heq]
    exact h1.add_of_left h2
  have hq_no_root : ∀ x : ZMod 3, q.eval x ≠ 0 := by
    intro x
    dsimp [q]
    simp only [eval_add, eval_pow, eval_X, eval_ofNat]
    fin_cases x <;> decide
  have hq_ne_zero : q ≠ 0 := hq_monic.ne_zero
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 : q.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    omega
  · intro f g hfg
    have hf0 : f ≠ 0 := by
      rintro rfl
      simp at hfg
      exact hq_ne_zero hfg
    have hg0 : g ≠ 0 := by
      rintro rfl
      simp at hfg
      exact hq_ne_zero hfg
    have hsum : f.natDegree + g.natDegree = 4 := by
      rw [← natDegree_mul hf0 hg0, ← hfg, hq_deg]
    by_cases hf_deg : f.natDegree = 0
    · left
      rw [eq_C_of_natDegree_eq_zero hf_deg]
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
        intro h0
        apply hf0
        rw [eq_C_of_natDegree_eq_zero hf_deg, h0, map_zero]))
    · by_cases hg_deg : g.natDegree = 0
      · right
        rw [eq_C_of_natDegree_eq_zero hg_deg]
        exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
          intro h0
          apply hg0
          rw [eq_C_of_natDegree_eq_zero hg_deg, h0, map_zero]))
      · exfalso
        have hcases : f.natDegree = 1 ∨ g.natDegree = 1 ∨ (f.natDegree = 2 ∧ g.natDegree = 2) := by
          omega
        rcases hcases with hf1 | hg1 | ⟨hf2, hg2⟩
        · have hfdeg1 : f.degree = 1 := by rw [degree_eq_natDegree hf0, hf1]; rfl
          obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one hfdeg1
          have : q.eval x = 0 := by
            rw [hfg, eval_mul, hx, zero_mul]
          exact hq_no_root x this
        · have hgdeg1 : g.degree = 1 := by rw [degree_eq_natDegree hg0, hg1]; rfl
          obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one hgdeg1
          have : q.eval x = 0 := by
            rw [hfg, eval_mul, hx, mul_zero]
          exact hq_no_root x this
        · set a := f.leadingCoeff
          have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr hf0
          set f' := C a⁻¹ * f
          set g' := C a * g
          have hfg' : f' * g' = q := by
            dsimp [f', g']
            calc C a⁻¹ * f * (C a * g) = C (a⁻¹ * a) * (f * g) := by
                  rw [map_mul]; ring
              _ = f * g := by rw [inv_mul_cancel₀ ha, map_one, one_mul]
              _ = q := hfg.symm
          have hf'_monic : f'.Monic := by
            dsimp [f', a]
            rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ ha]
          have hg'_monic : g'.Monic := by
            have hmul : (f' * g').Monic := by rw [hfg']; exact hq_monic
            exact hf'_monic.of_mul_monic_left hmul
          have hf'_deg : f'.natDegree = 2 := by
            dsimp [f']
            rw [natDegree_C_mul (inv_ne_zero ha), hf2]
          have hg'_deg : g'.natDegree = 2 := by
            dsimp [g']
            rw [natDegree_C_mul ha, hg2]
          have hf'_c2 : f'.coeff 2 = 1 := by rw [← hf'_deg]; exact hf'_monic.leadingCoeff
          have hg'_c2 : g'.coeff 2 = 1 := by rw [← hg'_deg]; exact hg'_monic.leadingCoeff
          have hf'_eq : f' = X ^ 2 + C (f'.coeff 1) * X + C (f'.coeff 0) := by
            ext n
            match n with
            | 0 => simp [coeff_X_pow]
            | 1 => simp [coeff_X_pow]
            | 2 => simp [coeff_X_pow, hf'_c2]
            | n + 3 =>
              have hgt : f'.natDegree < n + 3 := by omega
              simp [coeff_eq_zero_of_natDegree_lt hgt, coeff_X_pow]
          have hg'_eq : g' = X ^ 2 + C (g'.coeff 1) * X + C (g'.coeff 0) := by
            ext n
            match n with
            | 0 => simp [coeff_X_pow]
            | 1 => simp [coeff_X_pow]
            | 2 => simp [coeff_X_pow, hg'_c2]
            | n + 3 =>
              have hgt : g'.natDegree < n + 3 := by omega
              simp [coeff_eq_zero_of_natDegree_lt hgt, coeff_X_pow]
          set b := f'.coeff 1
          set c := f'.coeff 0
          set e := g'.coeff 1
          set k := g'.coeff 0
          have hprod : (X ^ 2 + C b * X + C c) * (X ^ 2 + C e * X + C k) = X ^ 4 + X ^ 2 + 2 := by
            rw [← hf'_eq, ← hg'_eq, hfg']
          have hexp : (X ^ 2 + C b * X + C c) * (X ^ 2 + C e * X + C k) =
              X ^ 4 + C (b + e) * X ^ 3 + C (c + k + b * e) * X ^ 2 +
              C (b * k + c * e) * X + C (c * k) := by
            simp only [map_add, map_mul]
            ring
          rw [hexp] at hprod
          have h3 : b + e = 0 := by
            have := congr_arg (fun r => r.coeff 3) hprod
            simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
            simpa using this
          have h2 : c + k + b * e = 1 := by
            have := congr_arg (fun r => r.coeff 2) hprod
            simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
            simpa using this
          have h1 : b * k + c * e = 0 := by
            have := congr_arg (fun r => r.coeff 1) hprod
            simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
            simpa using this
          have h0 : c * k = 2 := by
            have := congr_arg (fun r => r.coeff 0) hprod
            simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
            simpa using this
          have hno : ∀ b c e k : ZMod 3,
              b + e = 0 → c + k + b * e = 1 → b * k + c * e = 0 → c * k = 2 → False := by
            decide
          exact hno b c e k h3 h2 h1 h0

private lemma p_irred : Irreducible OMA.S_mo_364028.p := by
  set pZ : Polynomial ℤ := X ^ 4 - 14 * X ^ 2 + 17
  have hpZ_monic : pZ.Monic := by
    dsimp [pZ]
    have h1 : (X ^ 4 : Polynomial ℤ).Monic := monic_X_pow 4
    have h2 : (-14 * X ^ 2 + 17 : Polynomial ℤ).degree < (X ^ 4 : Polynomial ℤ).degree := by
      compute_degree!
    have heq : (X ^ 4 - 14 * X ^ 2 + 17 : Polynomial ℤ) = X ^ 4 + (-14 * X ^ 2 + 17) := by ring
    rw [heq]
    exact h1.add_of_left h2
  have hpZ_map3 : pZ.map (Int.castRingHom (ZMod 3)) = X ^ 4 + X ^ 2 + 2 := by
    dsimp [pZ]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat]
    have h14 : (-14 : Polynomial (ZMod 3)) = 1 := by
      simpa only [map_neg, map_ofNat, map_one] using congr_arg C (by decide : (-14 : ZMod 3) = 1)
    have h17 : (17 : Polynomial (ZMod 3)) = 2 := by
      simpa only [map_ofNat] using congr_arg C (by decide : (17 : ZMod 3) = 2)
    calc X ^ 4 - 14 * X ^ 2 + 17
        = X ^ 4 + (-14 : Polynomial (ZMod 3)) * X ^ 2 + 17 := by ring
      _ = X ^ 4 + 1 * X ^ 2 + 2 := by rw [h14, h17]
      _ = X ^ 4 + X ^ 2 + 2 := by ring
  have hpZ_irred : Irreducible pZ := by
    apply hpZ_monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3))
    rw [hpZ_map3]
    exact irred_mod3
  have hpZ_mapQ : pZ.map (Int.castRingHom ℚ) = OMA.S_mo_364028.p := by
    dsimp [pZ, OMA.S_mo_364028.p]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat]
  rw [← hpZ_mapQ]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hpZ_monic.isPrimitive).mp hpZ_irred

private lemma lin_indep_alpha (x y u v : ℚ)
    (h : ((x : ℝ) + (y : ℝ) * Real.sqrt 2) +
         ((u : ℝ) + (v : ℝ) * Real.sqrt 2) * Real.sqrt (7 + 4 * Real.sqrt 2) = 0) :
    x = 0 ∧ y = 0 ∧ u = 0 ∧ v = 0 := by
  set α : ℝ := Real.sqrt (7 + 4 * Real.sqrt 2)
  have hα2 : α ^ 2 = 7 + 4 * Real.sqrt 2 := Real.sq_sqrt (by positivity)
  have hsqrt2 : Real.sqrt 2 = (α ^ 2 - 7) / 4 := by linarith
  set q : Polynomial ℚ :=
    C (x - 7 * y / 4) + C (u - 7 * v / 4) * X + C (y / 4) * X ^ 2 + C (v / 4) * X ^ 3
  have hq_eval : Polynomial.aeval α q = 0 := by
    dsimp [q]
    simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, eq_ratCast, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]
    rw [hsqrt2] at h
    linarith
  have hp_min : minpoly ℚ α = OMA.S_mo_364028.p := by
    symm
    apply minpoly.eq_of_irreducible_of_monic p_irred
    · dsimp [α]
      rw [← norm_z_eq]
      exact aeval_norm_z
    · exact p_monic
  have hdvd : OMA.S_mo_364028.p ∣ q := by
    rw [← hp_min]
    exact minpoly.dvd ℚ α hq_eval
  have hq_zero : q = 0 := by
    by_contra hne
    have hdeg_le : OMA.S_mo_364028.p.natDegree ≤ q.natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hne
    have hp_deg : OMA.S_mo_364028.p.natDegree = 4 := by
      unfold OMA.S_mo_364028.p
      compute_degree!
    have hq_deg : q.natDegree ≤ 3 := by
      dsimp [q]
      compute_degree!
    omega
  have hv : v = 0 := by
    have := congr_arg (fun r => r.coeff 3) hq_zero
    dsimp [q] at this
    simp [coeff_add, coeff_X_pow] at this
    exact this
  have hy : y = 0 := by
    have := congr_arg (fun r => r.coeff 2) hq_zero
    dsimp [q] at this
    simp [coeff_add, coeff_X_pow] at this
    exact this
  have hc1 : u - 7 * v / 4 = 0 := by
    have := congr_arg (fun r => r.coeff 1) hq_zero
    dsimp [q] at this
    simp [coeff_add, coeff_X_pow] at this
    exact this
  have hc0 : x - 7 * y / 4 = 0 := by
    have := congr_arg (fun r => r.coeff 0) hq_zero
    dsimp [q] at this
    simp [coeff_add, coeff_X_pow] at this
    exact this
  have hu : u = 0 := by linarith
  have hx : x = 0 := by linarith
  exact ⟨hx, hy, hu, hv⟩

private lemma rat_sq_ne_17 (r : ℚ) : r ^ 2 ≠ 17 := by
  intro h
  have hirr : Irrational (Real.sqrt 17) := Nat.Prime.irrational_sqrt (by norm_num)
  have hreal : ((|r| : ℚ) : ℝ) = Real.sqrt 17 := by
    rw [Rat.cast_abs]
    have hsq : (r : ℝ) ^ 2 = 17 := by exact_mod_cast h
    have habs : |(r : ℝ)| ^ 2 = 17 := by rw [sq_abs, hsq]
    rw [← Real.sqrt_sq (abs_nonneg (r : ℝ)), habs]
  exact hirr ⟨|r|, hreal⟩

private lemma rat_two_sq_ne_17 (r : ℚ) : 2 * r ^ 2 ≠ 17 := by
  intro h
  have hnd : 2 * (r.num : ℤ) ^ 2 = 17 * (r.den : ℤ) ^ 2 := by
    have hmul := congr_arg (fun q : ℚ => q * (r.den : ℚ) ^ 2) h
    have hnum : r * (r.den : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
    have hq : 2 * (r.num : ℚ) ^ 2 = 17 * (r.den : ℚ) ^ 2 := by
      calc 2 * (r.num : ℚ) ^ 2 = 2 * (r * (r.den : ℚ)) ^ 2 := by rw [hnum]
        _ = 2 * r ^ 2 * (r.den : ℚ) ^ 2 := by ring
        _ = 17 * (r.den : ℚ) ^ 2 := hmul
    exact_mod_cast hq
  have hd_even : (2 : ℤ) ∣ (r.den : ℤ) := by
    have h2dvd : (2 : ℤ) ∣ 17 * (r.den : ℤ) ^ 2 := ⟨(r.num : ℤ) ^ 2, hnd.symm⟩
    have h2dvd_sq : (2 : ℤ) ∣ (r.den : ℤ) ^ 2 := by
      have : (2 : ℤ) ∣ (r.den : ℤ) ^ 2 + 16 * (r.den : ℤ) ^ 2 := by
        convert h2dvd using 1; ring
      have h16 : (2 : ℤ) ∣ 16 * (r.den : ℤ) ^ 2 := ⟨8 * (r.den : ℤ) ^ 2, by ring⟩
      exact (Int.dvd_add_left h16).mp this
    exact Int.prime_two.dvd_of_dvd_pow h2dvd_sq
  obtain ⟨k, hk⟩ := hd_even
  have hn_even : (2 : ℤ) ∣ (r.num : ℤ) := by
    have h4 : 2 * (r.num : ℤ) ^ 2 = 68 * k ^ 2 := by rw [hnd, hk]; ring
    have h2 : (r.num : ℤ) ^ 2 = 2 * (17 * k ^ 2) := by linarith
    exact Int.prime_two.dvd_of_dvd_pow ⟨17 * k ^ 2, h2⟩
  have h2_nat_d : 2 ∣ r.den := by
    have hd_even' : (2 : ℤ) ∣ (r.den : ℤ) := ⟨k, hk⟩
    exact_mod_cast hd_even'
  have h2_nat_n : 2 ∣ r.num.natAbs := by
    exact Int.natCast_dvd.mp hn_even
  have hcop : Nat.Coprime r.num.natAbs r.den := r.reduced
  have h2_dvd_1 : 2 ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd h2_nat_n h2_nat_d
  omega

private lemma not_in_adjoin :
    ∀ a b c d : ℚ,
      (a : ℝ) + (b : ℝ) * ‖OMA.S_mo_364028.z‖ + (c : ℝ) * ‖OMA.S_mo_364028.z‖ ^ 2 +
        (d : ℝ) * ‖OMA.S_mo_364028.z‖ ^ 3 ≠ Real.sqrt (7 - 4 * Real.sqrt 2) := by
  intro a b c d h
  rw [norm_z_eq] at h
  set α : ℝ := Real.sqrt (7 + 4 * Real.sqrt 2)
  set β : ℝ := Real.sqrt (7 - 4 * Real.sqrt 2)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have h7p : (0 : ℝ) ≤ 7 + 4 * Real.sqrt 2 := by positivity
  have hα2 : α ^ 2 = 7 + 4 * Real.sqrt 2 := Real.sq_sqrt h7p
  have hα4 : α ^ 4 = 14 * α ^ 2 - 17 := by
    calc α ^ 4 = (α ^ 2) ^ 2 := by ring
      _ = (7 + 4 * Real.sqrt 2) ^ 2 := by rw [hα2]
      _ = 14 * (7 + 4 * Real.sqrt 2) - 17 := by nlinarith [hsq2]
      _ = 14 * α ^ 2 - 17 := by rw [hα2]
  have hαβ : α * β = Real.sqrt 17 := by
    rw [← Real.sqrt_mul h7p]
    congr 1
    nlinarith [hsq2]
  have hsqrt17 : ((b * 7 + d * 81 : ℚ) : ℝ) + ((b * 4 + d * 56 : ℚ) : ℝ) * Real.sqrt 2 +
      (((a + c * 7 : ℚ) : ℝ) + ((c * 4 : ℚ) : ℝ) * Real.sqrt 2) * α = Real.sqrt 17 := by
    have hmul : ((a : ℝ) + (b : ℝ) * α + (c : ℝ) * α ^ 2 + (d : ℝ) * α ^ 3) * α = Real.sqrt 17 := by
      rw [h, ← hαβ]; ring
    push_cast
    linear_combination hmul - ((b : ℝ) + 14 * (d : ℝ)) * hα2 - (c : ℝ) * α * hα2 - (d : ℝ) * hα4
  set x : ℚ := b * 7 + d * 81
  set y : ℚ := b * 4 + d * 56
  set u : ℚ := a + c * 7
  set v : ℚ := c * 4
  have hsq17 : (((x : ℝ) + (y : ℝ) * Real.sqrt 2) + ((u : ℝ) + (v : ℝ) * Real.sqrt 2) * α) ^ 2 = 17 := by
    rw [hsqrt17, Real.sq_sqrt (by positivity)]
  have hlin : ((x ^ 2 + 2 * y ^ 2 + 7 * u ^ 2 + 14 * v ^ 2 + 16 * u * v - 17 : ℚ) : ℝ) +
      ((2 * x * y + 4 * u ^ 2 + 8 * v ^ 2 + 14 * u * v : ℚ) : ℝ) * Real.sqrt 2 +
      (((2 * (x * u + 2 * y * v) : ℚ) : ℝ) +
        ((2 * (x * v + y * u) : ℚ) : ℝ) * Real.sqrt 2) * α = 0 := by
    push_cast
    linear_combination hsq17 - ((u : ℝ) + (v : ℝ) * Real.sqrt 2) ^ 2 * hα2 -
      ((y : ℝ) ^ 2 + 7 * (v : ℝ) ^ 2 + 8 * (u : ℝ) * (v : ℝ) +
        4 * (v : ℝ) ^ 2 * Real.sqrt 2 + 2 * (y : ℝ) * (v : ℝ) * α) * hsq2
  obtain ⟨hX, hY, hU, hV⟩ := lin_indep_alpha _ _ _ _ hlin
  have hprod0 : ((x : ℝ) + (y : ℝ) * Real.sqrt 2) * ((u : ℝ) + (v : ℝ) * Real.sqrt 2) = 0 := by
    have hU' : (x : ℝ) * (u : ℝ) + 2 * (y : ℝ) * (v : ℝ) = 0 := by
      exact_mod_cast (by linarith : x * u + 2 * y * v = 0)
    have hV' : (x : ℝ) * (v : ℝ) + (y : ℝ) * (u : ℝ) = 0 := by
      exact_mod_cast (by linarith : x * v + y * u = 0)
    linear_combination hU' + Real.sqrt 2 * hV' + (y : ℝ) * (v : ℝ) * hsq2
  rcases mul_eq_zero.mp hprod0 with hxy0 | huv0
  · have hxy : x = 0 ∧ y = 0 := by
      have := lin_indep_alpha x y 0 0 (by simp [hxy0])
      exact ⟨this.1, this.2.1⟩
    rcases hxy with ⟨hx0, hy0⟩
    rw [hx0, hy0] at hX hY
    have hnorm : 17 * (u ^ 2 - 2 * v ^ 2) ^ 2 = (7 * u ^ 2 + 14 * v ^ 2 + 16 * u * v) ^ 2 -
        2 * (4 * u ^ 2 + 8 * v ^ 2 + 14 * u * v) ^ 2 := by ring
    have h1 : 7 * u ^ 2 + 14 * v ^ 2 + 16 * u * v = 17 := by linarith
    have h2 : 4 * u ^ 2 + 8 * v ^ 2 + 14 * u * v = 0 := by linarith
    rw [h1, h2] at hnorm
    have hsq : (u ^ 2 - 2 * v ^ 2) ^ 2 = 17 := by linarith
    exact rat_sq_ne_17 (u ^ 2 - 2 * v ^ 2) hsq
  · have huv : u = 0 ∧ v = 0 := by
      have := lin_indep_alpha u v 0 0 (by simp [huv0])
      exact ⟨this.1, this.2.1⟩
    rcases huv with ⟨hu0, hv0⟩
    rw [hu0, hv0] at hX hY
    have hxy_mul : x * y = 0 := by linarith
    rcases mul_eq_zero.mp hxy_mul with hx0 | hy0
    · rw [hx0] at hX
      exact rat_two_sq_ne_17 y (by linarith)
    · rw [hy0] at hX
      exact rat_sq_ne_17 x (by linarith)

end OMA.S_mo_364028_Proof

theorem OMA.solution : type_of% @OMA.S_mo_364028.main := by
  exact ⟨OMA.S_mo_364028_Proof.norm_z_eq,
         OMA.S_mo_364028_Proof.p_monic,
         OMA.S_mo_364028_Proof.aeval_norm_z,
         OMA.S_mo_364028_Proof.p_irred,
         OMA.S_mo_364028_Proof.not_in_adjoin⟩
