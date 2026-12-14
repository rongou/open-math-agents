import OMAReductions.R_wp_which_transcendental_numbers_are_exponential_periods_R1_H2_R1
import Mathlib

-- Step wp-which-transcendental-numbers-are-exponential-periods.R1.H2.R1.H1

/-!
Multivariate Polynomial Period Integrals over Rational Hyperrectangles for Euler's Number `e`

Proves hypothesis `H1` of reduction
`wp-which-transcendental-numbers-are-exponential-periods.R1.H2.R1`:
for every dimension `n`, every pair of rational box endpoints `a, b : Fin n → ℚ`, every
multivariate rational polynomial `A : MvPolynomial (Fin n) ℚ`, and every constant denominator
`MvPolynomial.C b₀`, the Bochner integral

  `∫ x in Set.Icc (fun i => (a i : ℝ)) (fun i => (b i : ℝ)), A(x) / b₀`

is a rational number `(r : ℝ)` (`r : ℚ`), and therefore can never equal any irrational target
`(q : ℝ) * Real.exp 1` (`q ≠ 0`).

Proof outline:
1. Pull out division by `(b₀ : ℝ)` via `MeasureTheory.integral_div`.
2. Induct on `A : MvPolynomial (Fin n) ℚ` via `MvPolynomial.induction_on'` into sums of monomials,
   using continuity of polynomial evaluation on compact boxes (`Continuous.integrableOn_Icc`) for
   `MeasureTheory.integral_add`.
3. Factor each `n`-dimensional monomial integral over `Set.Icc a b = Set.univ.pi (Icc (a i) (b i))`
   into a product of `1`-dimensional monomial integrals via `Measure.restrict_pi_pi` and
   `MeasureTheory.integral_fintype_prod_eq_prod`.
4. Evaluate each `1`-dimensional factor `∫ t in Icc (a i) (b i), t ^ (s i)` explicitly in `ℚ` via
   `integral_pow` when `a i ≤ b i` (and `0` when `¬ a i ≤ b i`).
-/

namespace BoxPolyPeriod

open MeasureTheory Set

/-- Evaluation of any `p : MvPolynomial (Fin n) ℚ` on `Fin n → ℝ` is continuous. -/
private lemma continuous_aeval (n : ℕ) (p : MvPolynomial (Fin n) ℚ) :
    Continuous (fun x : Fin n → ℝ => (MvPolynomial.aeval x p : ℝ)) := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    have hconst : (fun x : Fin n → ℝ => (MvPolynomial.aeval x (MvPolynomial.C q) : ℝ)) =
        fun _ => (q : ℝ) := by
      funext x
      rw [MvPolynomial.aeval_C]
      rfl
    rw [hconst]
    exact continuous_const
  | add p₁ p₂ hp₁ hp₂ =>
    have hadd : (fun x : Fin n → ℝ => (MvPolynomial.aeval x (p₁ + p₂) : ℝ)) =
        fun x => MvPolynomial.aeval x p₁ + MvPolynomial.aeval x p₂ := by
      funext x
      exact map_add _ p₁ p₂
    rw [hadd]
    exact hp₁.add hp₂
  | mul_X p₁ i hp₁ =>
    have hmul : (fun x : Fin n → ℝ => (MvPolynomial.aeval x (p₁ * MvPolynomial.X i) : ℝ)) =
        fun x => MvPolynomial.aeval x p₁ * x i := by
      funext x
      rw [map_mul, MvPolynomial.aeval_X]
    rw [hmul]
    exact hp₁.mul (continuous_apply i)

/-- Every `p : MvPolynomial (Fin n) ℚ` is Lebesgue integrable on any closed hyperrectangle
`Set.Icc (fun i => (a i : ℝ)) (fun i => (b i : ℝ))`. -/
private lemma integrableOn_aeval_box (n : ℕ) (a b : Fin n → ℚ)
    (p : MvPolynomial (Fin n) ℚ) :
    IntegrableOn (fun x : Fin n → ℝ => (MvPolynomial.aeval x p : ℝ))
      (Set.Icc (fun i : Fin n => (a i : ℝ)) (fun i : Fin n => (b i : ℝ))) volume :=
  (continuous_aeval n p).integrableOn_Icc

/-- Every `1`-dimensional monomial integral `∫ t in Icc (u : ℝ) (v : ℝ), t ^ k` with rational
endpoints `u, v : ℚ` evaluates to a rational number. -/
private lemma integral_pow_Icc_rat (u v : ℚ) (k : ℕ) :
    ∃ r : ℚ, (∫ t in Set.Icc (u : ℝ) (v : ℝ), t ^ k) = (r : ℝ) := by
  by_cases huv : u ≤ v
  · refine ⟨(v ^ (k + 1) - u ^ (k + 1)) / ((k : ℚ) + 1), ?_⟩
    have huv' : (u : ℝ) ≤ (v : ℝ) := Rat.cast_le.mpr huv
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le huv',
      integral_pow]
    push_cast
    rfl
  · refine ⟨0, ?_⟩
    have hvu : ¬ ((u : ℝ) ≤ (v : ℝ)) := by exact_mod_cast huv
    rw [Set.Icc_eq_empty hvu, MeasureTheory.setIntegral_empty, Rat.cast_zero]

/-- Every `n`-dimensional monomial integral over a rational hyperrectangle evaluates to a rational
number by Fubini factorization across coordinates. -/
private lemma integral_monomial_box_rat (n : ℕ) (a b : Fin n → ℚ)
    (s : Fin n →₀ ℕ) (c : ℚ) :
    ∃ r : ℚ,
      (∫ x in Set.Icc (fun i : Fin n => (a i : ℝ)) (fun i : Fin n => (b i : ℝ)),
        (MvPolynomial.aeval x (MvPolynomial.monomial s c) : ℝ)) = (r : ℝ) := by
  have hfn :
      (fun x : Fin n → ℝ => (MvPolynomial.aeval x (MvPolynomial.monomial s c) : ℝ)) =
        fun x : Fin n → ℝ => (c : ℝ) * ∏ i : Fin n, x i ^ s i := by
    funext x
    rw [MvPolynomial.aeval_monomial]
    congr 1
    exact s.prod_fintype _ (fun i => pow_zero (x i))
  choose r hr using fun i : Fin n => integral_pow_Icc_rat (a i) (b i) (s i)
  refine ⟨c * ∏ i : Fin n, r i, ?_⟩
  rw [hfn, MeasureTheory.integral_const_mul, ← Set.pi_univ_Icc]
  have hvol :
      (volume : Measure (Fin n → ℝ)).restrict
          (Set.univ.pi fun i : Fin n => Set.Icc (a i : ℝ) (b i : ℝ)) =
        Measure.pi (fun i : Fin n => (volume : Measure ℝ).restrict (Set.Icc (a i : ℝ) (b i : ℝ))) :=
    Measure.restrict_pi_pi (fun _ : Fin n => (volume : Measure ℝ))
      (fun i : Fin n => Set.Icc (a i : ℝ) (b i : ℝ))
  change (c : ℝ) * (∫ x : Fin n → ℝ, (∏ i : Fin n, x i ^ s i)
      ∂(volume : Measure (Fin n → ℝ)).restrict
        (Set.univ.pi fun i : Fin n => Set.Icc (a i : ℝ) (b i : ℝ))) = _
  rw [hvol, MeasureTheory.integral_fintype_prod_eq_prod (fun (i : Fin n) (t : ℝ) => t ^ s i)]
  push_cast
  congr 1
  exact Finset.prod_congr rfl fun i _ => hr i

/-- Every multivariate `ℚ`-polynomial integral over a rational hyperrectangle evaluates to a
rational number. -/
private lemma integral_poly_box_rat (n : ℕ) (a b : Fin n → ℚ)
    (A : MvPolynomial (Fin n) ℚ) :
    ∃ r : ℚ,
      (∫ x in Set.Icc (fun i : Fin n => (a i : ℝ)) (fun i : Fin n => (b i : ℝ)),
        (MvPolynomial.aeval x A : ℝ)) = (r : ℝ) := by
  refine MvPolynomial.induction_on' A (fun s c => integral_monomial_box_rat n a b s c) ?_
  intro P Q ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩
  refine ⟨r₁ + r₂, ?_⟩
  have hfn :
      (fun x : Fin n → ℝ => (MvPolynomial.aeval x (P + Q) : ℝ)) =
        fun x : Fin n → ℝ => (MvPolynomial.aeval x P : ℝ) + (MvPolynomial.aeval x Q : ℝ) := by
    funext x
    exact map_add (MvPolynomial.aeval x) P Q
  rw [hfn,
    MeasureTheory.integral_add (integrableOn_aeval_box n a b P)
      (integrableOn_aeval_box n a b Q),
    hr₁, hr₂, Rat.cast_add]

/-- Dividing a multivariate `ℚ`-polynomial by a constant denominator `MvPolynomial.C b₀` preserves
rationality of its integral over any rational hyperrectangle. -/
lemma integral_poly_div_const_box_rat (n : ℕ) (a b : Fin n → ℚ)
    (A : MvPolynomial (Fin n) ℚ) (b₀ : ℚ) :
    ∃ r : ℚ,
      (∫ x in Set.Icc (fun i : Fin n => (a i : ℝ)) (fun i : Fin n => (b i : ℝ)),
        (MvPolynomial.aeval x A / MvPolynomial.aeval x (MvPolynomial.C b₀) : ℝ)) =
        (r : ℝ) := by
  rcases integral_poly_box_rat n a b A with ⟨r, hr⟩
  refine ⟨r / b₀, ?_⟩
  have hfn :
      (fun x : Fin n → ℝ =>
        (MvPolynomial.aeval x A / MvPolynomial.aeval x (MvPolynomial.C b₀) : ℝ)) =
        fun x : Fin n → ℝ => (MvPolynomial.aeval x A : ℝ) / (b₀ : ℝ) := by
    funext x
    rw [MvPolynomial.aeval_C]
    rfl
  rw [hfn, MeasureTheory.integral_div (b₀ : ℝ), hr, Rat.cast_div]

end BoxPolyPeriod

theorem OMA.solution :
    OMA.R_wp_which_transcendental_numbers_are_exponential_periods_R1_H2_R1.H1 := by
  intro q _ hirr n _ a b A b₀ _ _ heq
  rcases BoxPolyPeriod.integral_poly_div_const_box_rat n a b A b₀ with ⟨r, hr⟩
  exact hirr ⟨r, hr.symm.trans heq⟩
