import Mathlib

namespace OMA.S_mo_456476

/-- Under the Birch--Swinnerton-Dyer formula for a rank-0 elliptic curve `E / ℚ` with
`E(ℚ) ≅ ℤ/3ℤ` and good reduction at `p = 3`, the Hasse bound on `|E(𝔽_3)|` together with
the integrality of `c_0(E) * L(E) * |E(𝔽_3)|` forces `3` to divide at least one of:
the Manin constant `c_0`, the Tamagawa product `c_tam`, or the order of the
Tate--Shafarevich group `sha`. -/
theorem main :
    ∀ (c_0 c_tam sha N_3 : ℕ) (L : ℚ),
      0 < N_3 →
      3 ∣ N_3 →
      |(N_3 : ℝ) - 4| ≤ 2 * Real.sqrt 3 →
      L = ((sha * c_tam : ℕ) : ℚ) / 9 →
      (∃ k : ℤ, (c_0 : ℚ) * L * (N_3 : ℚ) = (k : ℚ)) →
      3 ∣ c_0 ∨ 3 ∣ c_tam ∨ 3 ∣ sha := by
  sorry

end OMA.S_mo_456476
