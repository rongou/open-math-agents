import OMAStatements.S_mo_198233

namespace OMA.P_mo_198233

open OMA.S_mo_198233

/-! ## Part 1: Complete Local Rings Satisfy Weierstrass Division and Preparation -/

private theorem part1_proof : part1_complete_local_weierstrass := by
  intro A _ _ _ f g hg
  exact ⟨PowerSeries.exists_isWeierstrassDivision f hg,
    PowerSeries.exists_isWeierstrassFactorization hg⟩

/-! ## Part 2: Order-1 Weierstrass Factorization Implies Henselian -/

private theorem coeff_succ_linear_mul {A : Type} [CommRing A]
    (r : A) (u : PowerSeries A) (k : ℕ) :
    PowerSeries.coeff (k + 1)
      (Polynomial.coeToPowerSeries.ringHom ((Polynomial.X : Polynomial A) - Polynomial.C r) * u) =
      PowerSeries.coeff k u - r * PowerSeries.coeff (k + 1) u := by
  rw [map_sub, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_X, Polynomial.coe_C, sub_mul, map_sub, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_C_mul]

private theorem root_of_order1_weierstrass {A : Type} [CommRing A] [IsLocalRing A]
    (hsep : ∀ x : A, (∀ n : ℕ, x ∈ IsLocalRing.maximalIdeal A ^ n) → x = 0)
    (g : Polynomial A) (r : A) (u : PowerSeries A)
    (hr : r ∈ IsLocalRing.maximalIdeal A)
    (hfac : Polynomial.coeToPowerSeries.ringHom g =
      Polynomial.coeToPowerSeries.ringHom ((Polynomial.X : Polynomial A) - Polynomial.C r) * u) :
    g.eval r = 0 := by
  have hrec : ∀ k : ℕ, g.natDegree ≤ k →
      PowerSeries.coeff k u = r * PowerSeries.coeff (k + 1) u := by
    intro k hk
    have hc := congrArg (PowerSeries.coeff (k + 1)) hfac
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hk),
      coeff_succ_linear_mul] at hc
    exact (sub_eq_zero.mp hc.symm)
  have hpow : ∀ (m k : ℕ), g.natDegree ≤ k →
      PowerSeries.coeff k u = r ^ m * PowerSeries.coeff (k + m) u := by
    intro m
    induction m with
    | zero =>
      intro k _
      simp
    | succ m ih =>
      intro k hk
      rw [ih k hk, hrec (k + m) (Nat.le_trans hk (Nat.le_add_right k m))]
      have hkm : k + m + 1 = k + (m + 1) := by omega
      rw [hkm]
      ring
  have hvanish : ∀ k : ℕ, g.natDegree ≤ k → PowerSeries.coeff k u = 0 := by
    intro k hk
    apply hsep
    intro m
    rw [hpow m k hk]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hr m)
  let q : Polynomial A :=
    ∑ j ∈ Finset.range g.natDegree, Polynomial.monomial j (PowerSeries.coeff j u)
  have hqu : Polynomial.coeToPowerSeries.ringHom q = u := by
    apply PowerSeries.ext
    intro k
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe]
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hk : k < g.natDegree
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [hjk]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr hk))
    · have hzero : ∀ j ∈ Finset.range g.natDegree,
          (if j = k then PowerSeries.coeff j u else 0) = 0 := by
        intro j hj
        have hlt : j < g.natDegree := Finset.mem_range.mp hj
        have hne : j ≠ k := by omega
        simp [hne]
      rw [Finset.sum_eq_zero hzero, hvanish k (Nat.not_lt.mp hk)]
  have hgq : g = ((Polynomial.X : Polynomial A) - Polynomial.C r) * q := by
    apply Polynomial.ext
    intro k
    have hc := congrArg (PowerSeries.coeff k) (hfac.trans (by rw [← hqu, ← map_mul]))
    rwa [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coeff_coe, Polynomial.coeff_coe] at hc
  rw [hgq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_self, zero_mul]

private theorem part2_proof : part2_weierstrass_implies_henselian := by
  intro A _ _ hsep hwp
  refine { is_henselian := ?_ }
  intro f _ a₀ h0 h1
  let g : Polynomial A := f.comp (Polynomial.X + Polynomial.C a₀)
  have hg0 : g.coeff 0 ∈ IsLocalRing.maximalIdeal A := by
    have hcoeff0 : g.coeff 0 = f.eval a₀ := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, zero_add]
    rwa [hcoeff0]
  have hg1 : IsUnit (g.coeff 1) := by
    have hcoeff1 : g.coeff 1 = f.derivative.eval a₀ := by
      have hderiv : g.derivative = f.derivative.comp (Polynomial.X + Polynomial.C a₀) := by
        simp [g, Polynomial.derivative_comp]
      have hc0 : g.derivative.coeff 0 = g.coeff 1 := by
        simp [Polynomial.coeff_derivative]
      rw [← hc0, hderiv, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
    rwa [hcoeff1]
  rcases hwp g hg0 hg1 with ⟨r, u, hr, hfac⟩
  have hroot : g.eval r = 0 := root_of_order1_weierstrass hsep g r u hr hfac
  refine ⟨r + a₀, ?_, ?_⟩
  · change f.eval (r + a₀) = 0
    simpa [g, Polynomial.eval_comp] using hroot
  · simpa using hr

/-! ## Part 3: Concrete Non-Henselian Counterexample `ℤ_{(5)}` -/

private theorem five_dvd_or_of_dvd_mul (a b : ℤ) (h : (5 : ℤ) ∣ a * b) :
    (5 : ℤ) ∣ a ∨ (5 : ℤ) ∣ b := by
  have hmod : (a * b) % 5 = 0 := Int.emod_eq_zero_of_dvd h
  rw [Int.mul_emod] at hmod
  have ha : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
  have hb : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
  rcases ha with ha | ha | ha | ha | ha
  · exact Or.inl (Int.dvd_of_emod_eq_zero ha)
  · rcases hb with hb | hb | hb | hb | hb
    · exact Or.inr (Int.dvd_of_emod_eq_zero hb)
    · rw [ha, hb] at hmod; omega
    · rw [ha, hb] at hmod; omega
    · rw [ha, hb] at hmod; omega
    · rw [ha, hb] at hmod; omega
  · rcases hb with hb | hb | hb | hb | hb
    · exact Or.inr (Int.dvd_of_emod_eq_zero hb)
    · rw [ha, hb] at hmod; omega
    · rw [ha, hb] at hmod; omega
    · rw [ha, hb] at hmod; omega
    · rw [ha, hb] at hmod; omega
  · rcases hb with hb | hb | hb | hb | hb
    · exact Or.inr (Int.dvd_of_emod_eq_zero hb)
    · rw [ha, hb] at hmod; omega
    · rw [ha, hb] at hmod; omega
    · rw [ha, hb] at hmod; omega
    · rw [ha, hb] at hmod; omega
  · rcases hb with hb | hb | hb | hb | hb
    · exact Or.inr (Int.dvd_of_emod_eq_zero hb)
    · rw [ha, hb] at hmod; omega
    · rw [ha, hb] at hmod; omega
    · rw [ha, hb] at hmod; omega
    · rw [ha, hb] at hmod; omega

private theorem five_pow_dvd_of_dvd_mul (t a : ℤ) (ht : ¬ (5 : ℤ) ∣ t) :
    ∀ n : ℕ, (5 : ℤ) ^ n ∣ t * a → (5 : ℤ) ^ n ∣ a := by
  intro n
  induction n generalizing a with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro h
    have h5 : (5 : ℤ) ∣ t * a := dvd_trans ⟨(5 : ℤ) ^ k, by rw [pow_succ']⟩ h
    have h5a : (5 : ℤ) ∣ a := (five_dvd_or_of_dvd_mul t a h5).resolve_left ht
    rcases h5a with ⟨a', rfl⟩
    have hmul : (5 : ℤ) ^ k * 5 ∣ 5 * (t * a') := by
      rw [← pow_succ]
      simpa [mul_left_comm, mul_comm, mul_assoc] using h
    have hk : (5 : ℤ) ^ k ∣ t * a' := by
      rcases hmul with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      linarith
    rcases ih a' hk with ⟨d, hd⟩
    refine ⟨d, ?_⟩
    rw [hd, pow_succ']
    ring

private theorem ideal_span_five_isPrime : (Ideal.span ({(5 : ℤ)} : Set ℤ)).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : ℤ) ∈ Ideal.span ({(5 : ℤ)} : Set ℤ) := htop ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1
    rcases h1 with ⟨c, hc⟩
    omega
  · intro a b hab
    rw [Ideal.mem_span_singleton] at hab
    rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    exact five_dvd_or_of_dvd_mul a b hab

private theorem z5_separated :
    letI : (Ideal.span ({(5 : ℤ)} : Set ℤ)).IsPrime := ideal_span_five_isPrime
    ∀ x : Localization.AtPrime (Ideal.span ({(5 : ℤ)} : Set ℤ)),
      (∀ n : ℕ, x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span ({(5 : ℤ)} : Set ℤ))) ^ n) →
      x = 0 := by
  have : (Ideal.span ({(5 : ℤ)} : Set ℤ)).IsPrime := ideal_span_five_isPrime
  let p5 : Ideal ℤ := Ideal.span ({(5 : ℤ)} : Set ℤ)
  let A := Localization.AtPrime p5
  intro x hx
  rcases IsLocalization.mk'_surjective p5.primeCompl (S := A) x with ⟨⟨a, s⟩, rfl⟩
  have ha0 : a = 0 := by
    by_contra hane
    have hdvd : ∀ n : ℕ, (5 : ℤ) ^ n ∣ a := by
      intro n
      have hxn : IsLocalization.mk' A a s ∈ IsLocalRing.maximalIdeal A ^ n := hx n
      have hmap : IsLocalRing.maximalIdeal A ^ n =
          Ideal.span ({algebraMap ℤ A ((5 : ℤ) ^ n)} : Set A) := by
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p5 A, ← Ideal.map_pow,
          Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton]
      rw [hmap, Ideal.mem_span_singleton] at hxn
      rcases hxn with ⟨y, hy⟩
      rcases IsLocalization.mk'_surjective p5.primeCompl (S := A) y with ⟨⟨b, t⟩, rfl⟩
      have hmul : IsLocalization.mk' A a s =
          IsLocalization.mk' A ((5 : ℤ) ^ n * b) t := by
        rw [hy, ← IsLocalization.mk'_one (M := p5.primeCompl) A ((5 : ℤ) ^ n),
          ← IsLocalization.mk'_mul, one_mul]
      rw [IsLocalization.mk'_eq_iff_eq] at hmul
      rcases (IsLocalization.eq_iff_exists p5.primeCompl A).mp hmul with ⟨c, hc⟩
      have hc0 : c.1 ≠ 0 := fun h0 => c.2 (Ideal.mem_span_singleton.mpr (h0 ▸ dvd_zero 5))
      have heq : t.1 * a = (5 : ℤ) ^ n * (s.1 * b) := by
        have h1 : t.1 * a = s.1 * ((5 : ℤ) ^ n * b) := mul_left_cancel₀ hc0 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hc)
        linarith
      have ht_ndvd : ¬ (5 : ℤ) ∣ t.1 := fun h => t.2 (Ideal.mem_span_singleton.mpr h)
      exact five_pow_dvd_of_dvd_mul t.1 a ht_ndvd n ⟨s.1 * b, heq⟩
    have hbig : (5 : ℤ) ^ (a.natAbs + 1) ∣ a := hdvd (a.natAbs + 1)
    have hle : (5 : ℕ) ^ (a.natAbs + 1) ≤ a.natAbs := by
      have hnat : ((5 : ℤ) ^ (a.natAbs + 1)).natAbs ∣ a.natAbs := Int.natAbs_dvd_natAbs.mpr hbig
      have hpos : 0 < a.natAbs := Int.natAbs_pos.mpr hane
      have hle' := Nat.le_of_dvd hpos hnat
      simpa using hle'
    have hgt : a.natAbs < 5 ^ (a.natAbs + 1) := by
      have h2 : a.natAbs < 2 ^ (a.natAbs + 1) :=
        Nat.lt_trans (Nat.lt_two_pow_self) (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
      exact Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_left (by decide) _)
    omega
  subst ha0
  exact IsLocalization.mk'_zero s

private theorem part3_proof : part3_non_henselian_z5_weierstrass_failure := by
  refine ⟨ideal_span_five_isPrime, ?_⟩
  have : (Ideal.span ({(5 : ℤ)} : Set ℤ)).IsPrime := ideal_span_five_isPrime
  let p5 : Ideal ℤ := Ideal.span ({(5 : ℤ)} : Set ℤ)
  let A := Localization.AtPrime p5
  let g : Polynomial A :=
    Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X + Polynomial.C 5
  refine ⟨?_, ?_, ?_⟩
  · have hc0 : g.coeff 0 = algebraMap ℤ A 5 := by
      simp [g]
    rw [hc0, ← IsLocalization.AtPrime.map_eq_maximalIdeal p5 A]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_singleton (5 : ℤ)))
  · have hc1 : g.coeff 1 = algebraMap ℤ A 4 := by
      simp [g]
    rw [hc1]
    have h4 : (4 : ℤ) ∈ p5.primeCompl := by
      intro hmem
      change (4 : ℤ) ∈ Ideal.span ({(5 : ℤ)} : Set ℤ) at hmem
      rw [Ideal.mem_span_singleton] at hmem
      rcases hmem with ⟨c, hc⟩
      omega
    exact IsLocalization.map_units A ⟨4, h4⟩
  · rintro ⟨r, u, hr, hfac⟩
    have hroot : g.eval r = 0 := root_of_order1_weierstrass z5_separated g r u hr hfac
    have hne0 : ∀ s : p5.primeCompl, IsUnit ((Int.castRingHom ℚ) s.1) := by
      intro s
      rw [isUnit_iff_ne_zero]
      intro hs0
      have hsZ : s.1 = 0 := Int.cast_eq_zero.mp hs0
      exact s.2 (Ideal.mem_span_singleton.mpr (hsZ ▸ dvd_zero 5))
    let ι : A →+* ℚ := IsLocalization.lift hne0
    have hq0 : ι (g.eval r) = 0 := by rw [hroot, map_zero]
    simp [g] at hq0
    rw [map_ofNat, map_ofNat] at hq0
    nlinarith [sq_nonneg (ι r + 2)]

end OMA.P_mo_198233

theorem OMA.solution : type_of% @OMA.S_mo_198233.main :=
  ⟨OMA.P_mo_198233.part1_proof,
   OMA.P_mo_198233.part2_proof,
   OMA.P_mo_198233.part3_proof⟩
