import OMAReductions.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1

/-!
Reduction `ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture.R1.H1.R2`
of the Four Exponentials Conjecture.

Unconditionally extracts from `LinearIndependent ℚ x` and `LinearIndependent ℚ y`:
1. All entries `x 0, x 1, y 0, y 1` are nonzero.
2. The ratios `a = x 1 / x 0` and `b = y 1 / y 0` are irrational (`∉ ℚ`), and `z = x 0 * y 0 ≠ 0`.
3. The four products `x i * y j` are `z, a * z, b * z, a * b * z`, all nonzero.

Splits into:
- `H1`: Lindemann-Weierstrass theorem (`w ≠ 0` algebraic over `ℚ` implies `Complex.exp w`
  transcendental over `ℚ`).
- `H2`: Four Exponentials with all four exponents `z, a * z, b * z, a * b * z` transcendental
  over `ℚ` and `a, b ∉ ℚ`.
-/

-- Reduction ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture.R1.H1.R2 of step ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture.R1.H1
-- Credit: @danwahl

namespace OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1_H1_R2

private lemma linIndep_ne_zero {v : Fin 2 → ℂ} (hv : LinearIndependent ℚ v) (i : Fin 2) :
    v i ≠ 0 :=
  hv.ne_zero i

private lemma linIndep_ratio_irrational {v : Fin 2 → ℂ} (hv : LinearIndependent ℚ v) (q : ℚ) :
    v 1 / v 0 ≠ (q : ℂ) := by
  intro heq
  have h0 : v 0 ≠ 0 := linIndep_ne_zero hv 0
  have hmul : v 1 = (q : ℂ) * v 0 := (div_eq_iff h0).mp heq
  have hrel : (q • v 0 + (-1 : ℚ) • v 1 : ℂ) = 0 := by
    simp only [Algebra.smul_def, eq_ratCast, map_neg, map_one, hmul]
    ring
  have hcoeff := (Fintype.linearIndependent_iff.mp hv) (fun i => if i = 0 then q else -1) (by
    rw [Fin.sum_univ_two]
    simpa using hrel) 1
  simp at hcoeff

/-- Lindemann-Weierstrass theorem: `Complex.exp w` is transcendental over `ℚ` for every
nonzero algebraic `w : ℂ`. -/
def H1 : Prop :=
  ∀ w : ℂ, w ≠ 0 → IsAlgebraic ℚ w → Transcendental ℚ (Complex.exp w)

/-- Four Exponentials Conjecture with all four exponents `z, a * z, b * z, a * b * z`
transcendental over `ℚ` and `a, b ∉ ℚ`. -/
def H2 : Prop :=
  ∀ a b z : ℂ,
    (∀ q : ℚ, a ≠ (q : ℂ)) → (∀ q : ℚ, b ≠ (q : ℂ)) →
    Transcendental ℚ z → Transcendental ℚ (a * z) →
    Transcendental ℚ (b * z) → Transcendental ℚ (a * b * z) →
    Transcendental ℚ (Complex.exp z) ∨
    Transcendental ℚ (Complex.exp (a * z)) ∨
    Transcendental ℚ (Complex.exp (b * z)) ∨
    Transcendental ℚ (Complex.exp (a * b * z))

theorem main : H1 → H2 →
    OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1.H1 := by
  intro h1 h2 x y hx hy
  have hx0 : x 0 ≠ 0 := linIndep_ne_zero hx 0
  have hx1 : x 1 ≠ 0 := linIndep_ne_zero hx 1
  have hy0 : y 0 ≠ 0 := linIndep_ne_zero hy 0
  have hy1 : y 1 ≠ 0 := linIndep_ne_zero hy 1
  let a : ℂ := x 1 / x 0
  let b : ℂ := y 1 / y 0
  let z : ℂ := x 0 * y 0
  have ha_irr : ∀ q : ℚ, a ≠ (q : ℂ) := linIndep_ratio_irrational hx
  have hb_irr : ∀ q : ℚ, b ≠ (q : ℂ) := linIndep_ratio_irrational hy
  have hz_eq : z = x 0 * y 0 := rfl
  have haz_eq : a * z = x 1 * y 0 := by dsimp only [a, z]; field_simp
  have hbz_eq : b * z = x 0 * y 1 := by dsimp only [b, z]; field_simp
  have habz_eq : a * b * z = x 1 * y 1 := by dsimp only [a, b, z]; field_simp
  have hz_ne : z ≠ 0 := mul_ne_zero hx0 hy0
  have haz_ne : a * z ≠ 0 := by rw [haz_eq]; exact mul_ne_zero hx1 hy0
  have hbz_ne : b * z ≠ 0 := by rw [hbz_eq]; exact mul_ne_zero hx0 hy1
  have habz_ne : a * b * z ≠ 0 := by rw [habz_eq]; exact mul_ne_zero hx1 hy1
  by_cases hza : IsAlgebraic ℚ z
  · exact ⟨0, 0, hz_eq ▸ h1 z hz_ne hza⟩
  · by_cases haza : IsAlgebraic ℚ (a * z)
    · exact ⟨1, 0, haz_eq ▸ h1 (a * z) haz_ne haza⟩
    · by_cases hbza : IsAlgebraic ℚ (b * z)
      · exact ⟨0, 1, hbz_eq ▸ h1 (b * z) hbz_ne hbza⟩
      · by_cases habza : IsAlgebraic ℚ (a * b * z)
        · exact ⟨1, 1, habz_eq ▸ h1 (a * b * z) habz_ne habza⟩
        · rcases h2 a b z ha_irr hb_irr hza haza hbza habza with ht | ht | ht | ht
          · exact ⟨0, 0, hz_eq ▸ ht⟩
          · exact ⟨1, 0, haz_eq ▸ ht⟩
          · exact ⟨0, 1, hbz_eq ▸ ht⟩
          · exact ⟨1, 1, habz_eq ▸ ht⟩

end OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1_H1_R2
