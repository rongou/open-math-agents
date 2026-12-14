import OMAStatements.S_aist_border_rank_3x3_matrix_multiplication

/-!
# Border rank of `⟨3,3,3⟩`: degenerations and equations

`main` records `17 ≤ R̲(⟨3,3,3⟩) ≤ 20`: `⟨3,3,3⟩` is a limit of tensors of rank at most 20
(Smirnov, 2013) and not a limit of tensors of rank at most 16 (Conner, Harper and Landsberg,
arXiv:1911.07981). Both halves are statements about a Euclidean closure. This reduction replaces
each half by a finite algebraic certificate, the form in which such bounds are found and checked,
and proves the analysis that connects the certificates to the closure.

* `H1`, the degeneration principle (provable). Let `a b c : Fin r → ℂ⁹ → ℂ[t]` satisfy
  `∑_l a_l ⊗ b_l ⊗ c_l = t^h (⟨3,3,3⟩ + t E(t))` coordinatewise, an approximate bilinear
  algorithm of order `h` in the sense of Bini, Capovani, Lotti and Romani. Then `⟨3,3,3⟩` has
  border rank at most `r`: for `t ≠ 0`, evaluating at `t` and dividing the first factor by `t^h`
  writes `⟨3,3,3⟩ + t E(t)` as a sum of `r` decomposable tensors, and these tensors tend to
  `⟨3,3,3⟩` as `t → 0`.
* `H2`, an equation of the 16th secant variety (the open core): a polynomial in the 729
  coordinates that vanishes on every tensor of rank at most 16 but not at `⟨3,3,3⟩`.
* `H3`, an approximate algorithm with 20 terms: an order-`h` degeneration of `⟨3,3,3⟩` with 20
  terms, which is a finite polynomial identity in `t`.
* `main`. The upper bound is `H1` applied to `H3`. For the lower bound, a polynomial map on the
  tensor space is continuous, so its zero set is closed; by `H2` it contains the tensors of rank
  at most 16, hence their closure, so border rank at most 16 would make the polynomial vanish
  at `⟨3,3,3⟩`, contradicting `H2`.

Nothing is lost. Over `ℂ` the Euclidean closure of the set of tensors of rank at most `r` (a
constructible set) is its Zariski closure, the secant variety `σ_r`; so `¬ R̲ ≤ 16` provides a
polynomial vanishing on `σ₁₆` but not at `⟨3,3,3⟩`, which is `H2`. By the algebraic description
of border rank (Bini; Strassen), every tensor of border rank at most `r` is an order-`h`
degeneration of a sum of `r` decomposable tensors for some `h`, so `R̲ ≤ 20` gives `H3`, and
Smirnov's approximate algorithm, written with polynomial coefficients, is such a certificate.
Conner, Harper and Landsberg prove `R̲ ≥ 17` by border apolarity, which does not produce an
explicit equation; the explicit equations known for `⟨3,3,3⟩` (Koszul flattenings and their
refinements) give weaker lower bounds. `H2` asks for such an equation.

Credit: @pix3l-p33p3r
-/

namespace OMA.R_aist_border_rank_3x3_matrix_multiplication_R2

open OMA.S_aist_border_rank_3x3_matrix_multiplication

/-- The degeneration principle: an approximate bilinear algorithm of order `h` with `r` terms,
`∑_l a_l ⊗ b_l ⊗ c_l = t^h (⟨3,3,3⟩ + t E(t))` in `ℂ[t]`, shows border rank at most `r`. -/
def H1 : Prop :=
  ∀ (r h : ℕ) (a b c : Fin r → (Fin 3 × Fin 3) → Polynomial ℂ)
    (E : (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → Polynomial ℂ),
    (∀ p q s, ∑ l : Fin r, a l p * b l q * c l s =
      Polynomial.X ^ h * (Polynomial.C (matMul p q s) + Polynomial.X * E p q s)) →
    HasBorderRankLE r

/-- An equation of the 16th secant variety not vanishing at `⟨3,3,3⟩`: a polynomial in the 729
coordinates of `ℂ⁹ ⊗ ℂ⁹ ⊗ ℂ⁹` that vanishes on every tensor of rank at most 16 but not at the
matrix multiplication tensor. -/
def H2 : Prop :=
  ∃ P : MvPolynomial ((Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3)) ℂ,
    (∀ T ∈ RankLE 16, MvPolynomial.eval (fun x => T x.1 x.2.1 x.2.2) P = 0) ∧
      MvPolynomial.eval (fun x => matMul x.1 x.2.1 x.2.2) P ≠ 0

/-- An approximate bilinear algorithm for `⟨3,3,3⟩` with 20 terms (Smirnov): polynomials
`a b c` in `t` with `∑_l a_l ⊗ b_l ⊗ c_l = t^h (⟨3,3,3⟩ + t E(t))`. -/
def H3 : Prop :=
  ∃ (h : ℕ) (a b c : Fin 20 → (Fin 3 × Fin 3) → Polynomial ℂ)
    (E : (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → Polynomial ℂ),
    ∀ p q s, ∑ l : Fin 20, a l p * b l q * c l s =
      Polynomial.X ^ h * (Polynomial.C (matMul p q s) + Polynomial.X * E p q s)

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_aist_border_rank_3x3_matrix_multiplication.main := by
  intro h1 h2 h3
  obtain ⟨P, hP0, hP1⟩ := h2
  obtain ⟨h, a, b, c, E, hE⟩ := h3
  refine ⟨h1 20 h a b c E hE, fun hbr => hP1 ?_⟩
  have hg : Continuous fun T : Tensor =>
      fun x : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) => T x.1 x.2.1 x.2.2 := by
    first
      | fun_prop
      | continuity
  have hcont : Continuous fun T : Tensor =>
      MvPolynomial.eval (fun x : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) =>
        T x.1 x.2.1 x.2.2) P :=
    (MvPolynomial.continuous_eval P).comp hg
  have hclosed : IsClosed ((fun T : Tensor =>
      MvPolynomial.eval (fun x : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) =>
        T x.1 x.2.1 x.2.2) P) ⁻¹' {0}) :=
    isClosed_singleton.preimage hcont
  have hsub : RankLE 16 ⊆ (fun T : Tensor =>
      MvPolynomial.eval (fun x : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) =>
        T x.1 x.2.1 x.2.2) P) ⁻¹' {0} :=
    fun T hT => hP0 T hT
  exact closure_minimal hsub hclosed hbr

end OMA.R_aist_border_rank_3x3_matrix_multiplication_R2
