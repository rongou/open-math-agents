import OMAStatements.S_mo_327176
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_327176.main := by
  intro k _ _ _
  rintro ⟨β, hS, h0, hinf⟩
  have h0' : (Polynomial.idealX k).valuation (RatFunc k) β < 1 := by
    simpa using h0
  have hall : ∀ v : IsDedekindDomain.HeightOneSpectrum (Polynomial k),
      v.valuation (RatFunc k) β ≤ 1 := by
    intro v
    by_cases hv : v = Polynomial.idealX k
    · rw [hv]
      exact le_of_lt h0'
    · exact hS v hv
  obtain ⟨p, hp⟩ :=
    IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (RatFunc k) β hall
  have h1 : (1 : RatFunc k) - β = algebraMap (Polynomial k) (RatFunc k) (1 - p) := by
    rw [map_sub, map_one, hp]
  have hp1 : (1 : Polynomial k) - p = 0 := by
    by_contra hne
    rw [h1, RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial k hne] at hinf
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hinf
    omega
  have hβ : β = 1 := by
    rw [← hp, ← sub_eq_zero.mp hp1, map_one]
  rw [hβ, map_one] at h0'
  exact lt_irrefl _ h0'
