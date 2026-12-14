import Mathlib

namespace OMA.S_mo_296201

/-- The Hilbert space `ℓ²(ℕ+)` for the regular representation of the Bost-Connes system. -/
noncomputable abbrev BostConnesSpace := lp (fun _ : ℕ+ => ℂ) 2

/-- In the regular representation `π` of the Bost-Connes system on `ℓ²(ℕ+)` defined by
`π(μ_n) ε_k = ε_{nk}` and `π(e_γ) ε_k = exp(2π i k γ) ε_k`, the commutant of the
generators in `B(ℓ²(ℕ+))` consists only of scalar multiples of the identity (i.e. `π`
is irreducible). -/
theorem main :
    ∀ (μ : ℕ+ → (BostConnesSpace →L[ℂ] BostConnesSpace))
      (e : ℚ → (BostConnesSpace →L[ℂ] BostConnesSpace)),
      (∀ n k : ℕ+, μ n (lp.single 2 k (1 : ℂ)) = lp.single 2 (n * k) (1 : ℂ)) →
      (∀ (q : ℚ) (k : ℕ+),
        e q (lp.single 2 k (1 : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (q : ℂ)) • lp.single 2 k (1 : ℂ)) →
      ∀ T : BostConnesSpace →L[ℂ] BostConnesSpace,
        (∀ n : ℕ+, T.comp (μ n) = (μ n).comp T) →
        (∀ q : ℚ, T.comp (e q) = (e q).comp T) →
        ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ BostConnesSpace := by
  sorry

end OMA.S_mo_296201
