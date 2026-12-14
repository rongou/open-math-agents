import OMAStatements.S_oeis_a073226

-- Reduction oeis-a073226.R1 of A073226: Decimal expansion of e^e.
-- Credit: @jwiedeman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- This is the Marques–Sondow (2012) argument cited by the OEIS entry:
--   H1 = e is irrational (classical, Fourier 1815; absent from the pinned Mathlib),
--   H2 = the n = 2 case of Schanuel's conjecture (open): if x, y are ℚ-linearly independent
--        then two of x, y, e^x, e^y are algebraically independent over ℚ.

namespace OMA.R_oeis_a073226_R1

def H1 : Prop := Irrational (Real.exp 1)

def H2 : Prop := ∀ x y : ℂ, LinearIndependent ℚ ![x, y] →
  ∃ i j : Fin 4, AlgebraicIndependent ℚ
    ![(![x, y, Complex.exp x, Complex.exp y]) i, (![x, y, Complex.exp x, Complex.exp y]) j]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a073226.main := by
  intro h1 h2
  have hli : LinearIndependent ℚ ![(1 : ℂ), ((Real.exp 1 : ℝ) : ℂ)] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hr : (s : ℝ) + (t : ℝ) * Real.exp 1 = 0 := by
      have : (((s : ℝ) + (t : ℝ) * Real.exp 1 : ℝ) : ℂ) = 0 := by
        rw [← hst]; simp [Rat.smul_def]
      exact_mod_cast this
    have ht : t = 0 := by
      by_contra ht
      apply h1
      refine ⟨-s / t, ?_⟩
      have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht
      push_cast
      field_simp
      linarith
    subst ht
    refine ⟨?_, rfl⟩
    simpa using hr
  obtain ⟨i, j, hAI⟩ := h2 _ _ hli
  have key : Transcendental ℚ (Complex.exp ((Real.exp 1 : ℝ) : ℂ)) := by
    have t0 := hAI.transcendental 0
    have t1 := hAI.transcendental 1
    have hinj := hAI.injective
    have hne : (![(![(1 : ℂ), ((Real.exp 1 : ℝ) : ℂ), Complex.exp 1,
        Complex.exp ((Real.exp 1 : ℝ) : ℂ)]) i,
        (![(1 : ℂ), ((Real.exp 1 : ℝ) : ℂ), Complex.exp 1,
        Complex.exp ((Real.exp 1 : ℝ) : ℂ)]) j]) 0 ≠ _ :=
      hinj.ne (show (0 : Fin 2) ≠ 1 by decide)
    have one_alg : ¬ Transcendental ℚ (1 : ℂ) := fun h => h isAlgebraic_one
    have he : Complex.exp 1 = ((Real.exp 1 : ℝ) : ℂ) := by simp
    fin_cases i <;> fin_cases j <;> simp at t0 t1 hne <;>
      first
        | exact absurd t0 one_alg
        | exact absurd t1 one_alg
        | exact absurd he hne
        | exact absurd he.symm hne
        | simpa using t0
        | simpa using t1
  have key' : Transcendental ℚ (algebraMap ℝ ℂ (Real.exp (Real.exp 1))) := by
    simpa using key
  exact (transcendental_algebraMap_iff (algebraMap ℝ ℂ).injective).mp key'

end OMA.R_oeis_a073226_R1
