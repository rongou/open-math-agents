import FormalConjectures.Paper.PfisterPythagorasNumber

-- Reduction PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R2
-- Credit: @perturbedmuffin

namespace OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R2

/-- Pfister's upper bound for rational function fields over the reals. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ^ n ∈ pythagorasBounds (MvRatFunc (Fin n) ℝ)

/-- Cassels' obstruction for the sum of two squares `1 + X^2`. -/
def H2 : Prop :=
  ¬ IsSumSqOfLength 1 (algebraMap (MvPolynomial (Fin 1) ℝ) (MvRatFunc (Fin 1) ℝ)
    (1 + ∑ i, MvPolynomial.X i * MvPolynomial.X i))

/-- The Cassels–Ellison–Pfister lower bound in two variables. -/
def H3 : Prop :=
  ∀ p ∈ pythagorasBounds (MvRatFunc (Fin 2) ℝ), 4 ≤ p

/-- For at least three variables, find a nonreal quadratic extension of maximal level
by adjoining a square root of the negative of a sum of squares. This is the level
criterion of Benoist, *On Hilbert's 17th problem in low degree*, Proposition 3.2. -/
def H4 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    let F := MvRatFunc (Fin n) ℝ
    ∃ (E : Type) (hE : Field E), letI : Field E := hE
      ∃ hAlgebra : Algebra F E, letI : Algebra F E := hAlgebra
        Module.finrank F E = 2 ∧
          ∃ (a : F) (u : E), IsSumSq a ∧ u ≠ 0 ∧
            u * u = -(algebraMap F E a) ∧ ¬ IsSumSqOfLength (2 ^ n - 1) (-1 : E)

/-- Dividing by the square of a root of `-a` converts an expression for `a`
to a sum of the same number of squares representing `-1`. -/
private theorem neg_one_of_squares {F E : Type} [Field F] [Field E] [Algebra F E]
    {m : ℕ} {a : F} {u : E} (hu : u ≠ 0) (hsq : u * u = -(algebraMap F E a))
    (ha : IsSumSqOfLength m a) : IsSumSqOfLength m (-1 : E) := by
  obtain ⟨f, hf⟩ := ha
  refine ⟨fun i ↦ algebraMap F E (f i) / u, ?_⟩
  simp_rw [div_mul_div_comm]
  rw [← Finset.sum_div]
  simp only [← map_mul, ← map_sum, ← hf]
  apply (eq_div_iff (mul_ne_zero hu hu)).2
  rw [hsq, neg_one_mul, neg_neg]

theorem main : H1 → H2 → H3 → H4 →
    type_of% @PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow := by
  intro hUpper hCassels hTwo hLevel n
  refine ⟨hUpper n, fun p hp ↦ ?_⟩
  rcases Nat.lt_or_ge n 3 with hn | hn
  · interval_cases n
    · change 1 ≤ p
      by_contra! h
      have hp0 : p = 0 := by omega
      subst p
      obtain ⟨f, hf⟩ := hp 1 IsSumSq.one
      simp at hf
    · change 2 ≤ p
      by_contra! h
      have hs : IsSumSqOfLength 2 (algebraMap (MvPolynomial (Fin 1) ℝ) (MvRatFunc (Fin 1) ℝ)
          (1 + ∑ i, MvPolynomial.X i * MvPolynomial.X i)) :=
        ⟨Fin.cons 1 fun i ↦ algebraMap (MvPolynomial (Fin 1) ℝ) (MvRatFunc (Fin 1) ℝ)
          (MvPolynomial.X i), by simp [Fin.sum_univ_succ, map_sum]⟩
      exact hCassels ((hp _ hs.isSumSq).of_le (by omega))
    · exact hTwo p hp
  · by_contra! h
    obtain ⟨E, hE, hAlgebra, _, a, u, ha, hu, hsq, hneg⟩ := hLevel n hn
    letI : Field E := hE
    letI : Algebra (MvRatFunc (Fin n) ℝ) E := hAlgebra
    exact hneg (neg_one_of_squares hu hsq ((hp a ha).of_le (by omega)))

end OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R2
