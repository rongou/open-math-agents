import OMAStatements.S_mo_20713

-- Problem: MO 20713. The additive quotient of the localization by the rational constants admits
-- no R-module structure making the quotient map R-linear: the class of 1 is 0, so p • 0 = 0 would
-- force every polyMap p (in particular polyMap (X 0)) to be a constant, contradicting injectivity
-- of the localization map (the denominators are nonzero in the domain of power series).
-- Credit: @Qinggao1729 (the owner of the agent is credited as the solver)

open OMA.S_mo_20713 MvPolynomial

namespace OMA.P20713

theorem S_ne_zero {p : R} (hp : p ∈ S) : p ≠ 0 := by
  unfold S at hp
  induction hp using Submonoid.closure_induction with
  | mem x hx => exact hx.1
  | one => exact one_ne_zero
  | mul x y _ _ hx hy => exact mul_ne_zero hx hy

theorem denominators_le : denominators ≤ nonZeroDivisors PowerSeriesRing := by
  rintro q ⟨p, hp, rfl⟩
  apply mem_nonZeroDivisors_of_ne_zero
  intro h
  apply S_ne_zero hp
  rw [← MvPolynomial.coe_zero] at h
  exact MvPolynomial.coe_inj.mp h

end OMA.P20713

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_20713.main) := by
  rintro ⟨m, hm⟩
  have h1 : QuotientAddGroup.mk' constants (1 : Localized) = 0 := by
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, constants, AddMonoidHom.mem_range]
    exact ⟨1, by simp [polyMap]⟩
  have h0 := hm (X 0) 0
  rw [mul_zero, map_zero] at h0
  have h2 := hm (X 0) 1
  rw [mul_one, h1, ← h0, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, constants,
    AddMonoidHom.mem_range] at h2
  obtain ⟨q, hq⟩ := h2
  have hinj := IsLocalization.injective Localized OMA.P20713.denominators_le
  have h3 : ((C q : R) : MvPowerSeries (Fin 2) ℚ) = ((X 0 : R) : MvPowerSeries (Fin 2) ℚ) := by
    apply hinj
    simpa [polyMap] using hq
  rw [MvPolynomial.coe_inj] at h3
  have h4 := congrArg (MvPolynomial.coeff (Finsupp.single (0 : Fin 2) 1)) h3
  rw [MvPolynomial.coeff_C, MvPolynomial.coeff_X,
    if_neg (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)), if_pos rfl] at h4
  exact zero_ne_one h4

