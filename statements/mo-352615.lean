import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analytic continuation of $f(x)=\sqrt{\frac{1-x}{1-x^p}}$ over the p-adics

Source: https://mathoverflow.net/questions/352615

The question asks for a single Mittag-Leffler expression for the branch of
`√((1 - x) / (1 - x^p))` normalized to have value `1` at `0`, with a denominator
nonvanishing at every Teichmüller representative and with values there.

The source specifies Krasner analytic continuation in the comments. The domain is
infraconnected, meaning that the closure of the set of distances from each point of
it is an interval. A Krasner analytic element is uniformly approximable there by
rational functions without poles there. The continuation contains a neighborhood
of `0` and every `λ` with `λ^(p^k) = λ` for some positive integer `k`. Its square
satisfies the algebraic equation of the germ on the domain. We cancel `1 - x` in
that equation, so it has its regular meaning at the Teichmüller point `1` as well.

The variable and the coefficients of the Mittag-Leffler expression lie in the
algebraic closure of `ℚ_[p]`. Limits are taken in its completion. The coefficient
bounds are written using the absolute value `‖z‖ = p^(-ord_p(z))`, including zero.
-/

namespace OMA.S_mo_352615

open Polynomial Set

/-- The Teichmüller representatives in the algebraic closure. -/
def IsTeichmuller (p : ℕ) [Fact p.Prime] (x : PadicAlgCl p) : Prop :=
  ∃ k : ℕ, 0 < k ∧ x ^ (p ^ k) = x

/-- A single Krasner continuation of the normalized branch in the requested form. -/
def HasContinuation (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (D : Set (PadicAlgCl p)) (F : PadicAlgCl p → PadicComplex p)
    (g : ℕ → PadicAlgCl p) (h : Polynomial (PadicAlgCl p))
    (a : ℕ → Polynomial (PadicAlgCl p)) (R r m δ : ℝ),
    1 < R ∧ 0 < r ∧ 0 < δ ∧
    {x : PadicAlgCl p | ‖x‖ < δ} ⊆ D ∧ F 0 = 1 ∧
    (∀ c ∈ D, (closure ((fun x : PadicAlgCl p => ‖x - c‖) '' D)).OrdConnected) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ P Q : Polynomial (PadicComplex p), Q ≠ 0 ∧
        ∀ x ∈ D, Q.eval (x : PadicComplex p) ≠ 0 ∧
          ‖P.eval (x : PadicComplex p) / Q.eval (x : PadicComplex p) - F x‖ < ε) ∧
    (∀ x ∈ D, (cyclotomic p (PadicComplex p)).eval (x : PadicComplex p) * (F x) ^ 2 = 1) ∧
    (∀ x : PadicComplex p, ‖x‖ < R →
      Summable (fun n : ℕ => (g n : PadicComplex p) * x ^ n)) ∧
    (∀ j : ℕ, ‖h.coeff j‖ ≤ 1) ∧
    (∀ n j : ℕ, ‖(a n).coeff j‖ ≤ (p : ℝ) ^ (m - r * n)) ∧
    (∀ x, IsTeichmuller p x → x ∈ D ∧ h.eval x ≠ 0) ∧
    (∀ x ∈ D, h.eval x ≠ 0 ∧
      ∃ G : PadicComplex p,
        HasSum (fun n : ℕ => (g n : PadicComplex p) * (x : PadicComplex p) ^ n) G ∧
        HasSum (fun n : ℕ => algebraMap (PadicAlgCl p) (PadicComplex p) ((a n).eval x) /
            (algebraMap (PadicAlgCl p) (PadicComplex p) (h.eval x)) ^ n)
          (F x - G))

theorem main : ∀ (p : ℕ) [Fact p.Prime], HasContinuation p := by
  sorry

end OMA.S_mo_352615
