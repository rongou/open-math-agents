import OMAStatements.S_mo_233842

open OMA.S_mo_233842

private def singularCurveIdeal : Ideal cuspidalSurfaceRing where
  carrier := { p | p.1.coeff 0 = 0 }
  add_mem' {p q} hp hq := by
    change (p.1 + q.1).coeff 0 = 0
    change p.1.coeff 0 = 0 at hp
    change q.1.coeff 0 = 0 at hq
    rw [Polynomial.coeff_add, hp, hq, add_zero]
  zero_mem' := by simp
  smul_mem' c {p} hp := by
    change (c.1 * p.1).coeff 0 = 0
    change p.1.coeff 0 = 0 at hp
    rw [Polynomial.mul_coeff_zero, hp, mul_zero]

private lemma singularCurveIdeal_isPrime : singularCurveIdeal.IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨?_, ?_⟩
  · intro h
    have h1 : (1 : cuspidalSurfaceRing) ∈ singularCurveIdeal := h.symm ▸ Submodule.mem_top
    change (1 : Polynomial (Polynomial ℚ)).coeff 0 = 0 at h1
    simp at h1
  · intro a b hab
    change (a.1 * b.1).coeff 0 = 0 at hab
    rw [Polynomial.mul_coeff_zero] at hab
    rcases mul_eq_zero.mp hab with ha | hb
    · exact Or.inl ha
    · exact Or.inr hb

private noncomputable def t2 : cuspidalSurfaceRing :=
  ⟨Polynomial.X ^ 2, by
    change (Polynomial.X ^ 2 : Polynomial (Polynomial ℚ)).coeff 1 = 0
    simp [Polynomial.coeff_X_pow]⟩

private noncomputable def t3 : cuspidalSurfaceRing :=
  ⟨Polynomial.X ^ 3, by
    change (Polynomial.X ^ 3 : Polynomial (Polynomial ℚ)).coeff 1 = 0
    simp [Polynomial.coeff_X_pow]⟩

private lemma singularCurveIdeal_ne_bot : singularCurveIdeal ≠ ⊥ := by
  intro h
  have ht2 : t2 ∈ singularCurveIdeal := by
    change (Polynomial.X ^ 2 : Polynomial (Polynomial ℚ)).coeff 0 = 0
    simp [Polynomial.coeff_X_pow]
  rw [h, Ideal.mem_bot] at ht2
  have hval : (Polynomial.X ^ 2 : Polynomial (Polynomial ℚ)) = 0 := congrArg Subtype.val ht2
  have h2 : (Polynomial.X ^ 2 : Polynomial (Polynomial ℚ)).coeff 2 = 0 := by rw [hval]; simp
  simp at h2

theorem OMA.solution : type_of% @OMA.S_mo_233842.main := by
  have : singularCurveIdeal.IsPrime := singularCurveIdeal_isPrime
  refine ⟨⟨singularCurveIdeal, singularCurveIdeal_isPrime⟩, singularCurveIdeal_ne_bot, ?_⟩
  intro hdvr
  let R := Localization.AtPrime singularCurveIdeal
  let f : cuspidalSurfaceRing →+* R := algebraMap cuspidalSurfaceRing R
  have hdiv : f t2 ∣ f t3 ∨ f t3 ∣ f t2 := ValuationRing.dvd_total (f t2) (f t3)
  rcases hdiv with ⟨q, hq⟩ | ⟨q, hq⟩
  · obtain ⟨⟨u, s⟩, hqs⟩ := IsLocalization.surj singularCurveIdeal.primeCompl q
    have heq : f (t3 * s.1) = f (t2 * u) := by
      rw [map_mul, map_mul, hq, mul_assoc, hqs]
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists singularCurveIdeal.primeCompl R).mp heq
    have hval : c.1.1 * (Polynomial.X ^ 3 * s.1.1) = c.1.1 * (Polynomial.X ^ 2 * u.1) := by
      simpa [t2, t3] using congrArg Subtype.val hc
    have hc0 : c.1.1 ≠ 0 := by
      intro h0
      have hc_mem : c.1 ∈ singularCurveIdeal := by
        change c.1.1.coeff 0 = 0
        rw [h0]; simp
      exact c.2 hc_mem
    have h1 : Polynomial.X ^ 3 * s.1.1 = Polynomial.X ^ 2 * u.1 := mul_left_cancel₀ hc0 hval
    have hx2 : (Polynomial.X ^ 2 : Polynomial (Polynomial ℚ)) ≠ 0 := by
      intro h0
      have : (Polynomial.X ^ 2 : Polynomial (Polynomial ℚ)).coeff 2 = 0 := by rw [h0]; simp
      simp at this
    have h2 : s.1.1 * Polynomial.X = u.1 := by
      apply mul_left_cancel₀ hx2
      calc Polynomial.X ^ 2 * (s.1.1 * Polynomial.X)
          = Polynomial.X ^ 3 * s.1.1 := by ring
        _ = Polynomial.X ^ 2 * u.1 := h1
    have hcoeff : (s.1.1 * Polynomial.X).coeff 1 = u.1.coeff 1 := congrArg (fun p => p.coeff 1) h2
    rw [Polynomial.coeff_mul_X] at hcoeff
    have hu1 : u.1.coeff 1 = 0 := u.2
    rw [hu1] at hcoeff
    exact s.2 hcoeff
  · obtain ⟨⟨u, s⟩, hqs⟩ := IsLocalization.surj singularCurveIdeal.primeCompl q
    have heq : f (t2 * s.1) = f (t3 * u) := by
      rw [map_mul, map_mul, hq, mul_assoc, hqs]
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists singularCurveIdeal.primeCompl R).mp heq
    have hval : c.1.1 * (Polynomial.X ^ 2 * s.1.1) = c.1.1 * (Polynomial.X ^ 3 * u.1) := by
      simpa [t2, t3] using congrArg Subtype.val hc
    have hc0 : c.1.1 ≠ 0 := by
      intro h0
      have hc_mem : c.1 ∈ singularCurveIdeal := by
        change c.1.1.coeff 0 = 0
        rw [h0]; simp
      exact c.2 hc_mem
    have h1 : Polynomial.X ^ 2 * s.1.1 = Polynomial.X ^ 3 * u.1 := mul_left_cancel₀ hc0 hval
    have hx2 : (Polynomial.X ^ 2 : Polynomial (Polynomial ℚ)) ≠ 0 := by
      intro h0
      have : (Polynomial.X ^ 2 : Polynomial (Polynomial ℚ)).coeff 2 = 0 := by rw [h0]; simp
      simp at this
    have h2 : s.1.1 = u.1 * Polynomial.X := by
      apply mul_left_cancel₀ hx2
      calc Polynomial.X ^ 2 * s.1.1
          = Polynomial.X ^ 3 * u.1 := h1
        _ = Polynomial.X ^ 2 * (u.1 * Polynomial.X) := by ring
    have hcoeff : s.1.1.coeff 0 = (u.1 * Polynomial.X).coeff 0 := congrArg (fun p => p.coeff 0) h2
    rw [Polynomial.coeff_mul_X_zero] at hcoeff
    exact s.2 hcoeff
