import FormalConjectures.LittProblems.«1»

-- Reduction LamLitt.lam_litt.variants.integrality_implies_algebraicity.R1 of Lam--Litt conjecture — integrality implies algebraicity
-- Credit: @UCHAkerman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of Lam–Litt integrality implies algebraicity

A uniform degree bound gives a fixed, finite set of monomials. A nonzero kernel
vector over the rationals then supplies the coefficients of an annihilating polynomial.
-/

namespace OMA.R_LamLitt_lam_litt_variants_integrality_implies_algebraicity_R1

open LamLitt PowerSeries
open scoped BigOperators

private lemma algebraic_of_monomial_relation {d : ℕ} (f : PowerSeries ℚ)
    (c : Fin (d + 1) × Fin (d + 1) → ℚ) (hc : c ≠ 0)
    (h : ∀ r : ℕ, ∑ j, coeff r (X ^ (j.2 : ℕ) * f ^ (j.1 : ℕ)) * c j = 0) :
    IsAlgebraic (Polynomial ℚ) f := by
  classical
  let p : Polynomial (Polynomial ℚ) :=
    ∑ j : Fin (d + 1), Polynomial.monomial (j : ℕ)
      (∑ i : Fin (d + 1), Polynomial.monomial (i : ℕ) (c (j, i)))
  have hp (j i : Fin (d + 1)) : (p.coeff j).coeff i = c (j, i) := by
    simp [p, Polynomial.coeff_monomial, ← Fin.ext_iff]
  refine ⟨p, ?_, ?_⟩
  · intro hp0
    apply hc
    funext j
    simpa [hp0] using (hp j.1 j.2).symm
  · ext r
    rw [map_zero]
    have hmap (i : ℕ) (a : ℚ) :
        algebraMap (Polynomial ℚ) (PowerSeries ℚ) (Polynomial.monomial i a) =
          a • (X : PowerSeries ℚ) ^ i := by
      rw [PowerSeries.algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id, id_eq,
        ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_pow, Polynomial.coe_X, Algebra.smul_def, PowerSeries.algebraMap_eq]
    simp only [p, map_sum, Polynomial.aeval_monomial, hmap, smul_mul_assoc,
      coeff_smul, smul_eq_mul]
    simpa only [Fintype.sum_prod_type, mul_comm] using h r

/-- One degree bound works for nonzero relations modulo arbitrarily large primes on
arbitrarily long truncations of the monomial coefficient matrix. Clear denominators
by a nonzero integer in each row before reducing the entries. -/
def H1 : Prop :=
  ∀ (n : ℕ) (f : PowerSeries ℚ) (g : MvRatFunc (Fin (n + 1)) ℚ),
    IsSolutionOfAlgebraicODE n f g →
    ∀ N : ℕ, IsCoeffIntegralAdjointInvNat f N →
    ∃ (d : ℕ) (scale : ℕ → ℤ) (A : ℕ → Fin (d + 1) × Fin (d + 1) → ℤ),
      (∀ r, scale r ≠ 0) ∧
      (∀ r j, (A r j : ℚ) =
        (scale r : ℚ) * coeff r (X ^ (j.2 : ℕ) * f ^ (j.1 : ℕ))) ∧
      ∀ K : ℕ, ∃ p : ℕ, K < p ∧ p.Prime ∧
        ∃ v : Fin (d + 1) × Fin (d + 1) → ZMod p, v ≠ 0 ∧
          ∀ r < K, ∑ j, (A r j : ZMod p) * v j = 0

/-- An integer matrix with finitely many columns has a nonzero rational kernel vector
if arbitrarily long initial row segments have nonzero kernel vectors modulo
arbitrarily large primes. -/
def H2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (A : ℕ → ι → ℤ),
    (∀ K : ℕ, ∃ p : ℕ, K < p ∧ p.Prime ∧
      ∃ v : ι → ZMod p, v ≠ 0 ∧ ∀ r < K, ∑ j, (A r j : ZMod p) * v j = 0) →
    ∃ c : ι → ℚ, c ≠ 0 ∧ ∀ r, ∑ j, (A r j : ℚ) * c j = 0

theorem main : H1 → H2 → type_of% @LamLitt.lam_litt.variants.integrality_implies_algebraicity := by
  intro h1 h2 n f g hODE N hN
  obtain ⟨d, scale, A, hscale, hA, hmod⟩ := h1 n f g hODE N hN
  obtain ⟨c, hc, hker⟩ := h2 _ A hmod
  apply algebraic_of_monomial_relation f c hc
  intro r
  have hzero := hker r
  simp only [hA, mul_assoc, ← Finset.mul_sum] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (by exact_mod_cast hscale r)

end OMA.R_LamLitt_lam_litt_variants_integrality_implies_algebraicity_R1
