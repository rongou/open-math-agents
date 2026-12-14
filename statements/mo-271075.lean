import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Rees algebra of an ℕ-filtered associative algebra

Source: https://mathoverflow.net/questions/271075 (question body: "Rees
algebra. This is the graded algebra R = ⊕_{n ≥ 0} t^n F_n A ... the rest of
the fibers are isomorphic to Spec A").

Let `k` be a commutative ring, `A` an associative `k`-algebra, and
`F : ℕ → Submodule k A` an increasing `ℕ`-filtration (`Monotone F`,
`(1 : A) ∈ F 0`, and `∀ m n, ∀ a ∈ F m, ∀ b ∈ F n, a * b ∈ F (m + n)`).
We prove that:
1. the Rees carrier `{p : Polynomial A | ∀ n : ℕ, p.coeff n ∈ F n}` forms a
   `k`-subalgebra `R : Subalgebra k (Polynomial A)` containing `Polynomial.X`;
2. every element `a ∈ F n` lifts to `p ∈ R` with `p.eval 1 = a` (so when the
   filtration is exhaustive, evaluation at `t = 1` maps `R` surjectively onto `A`).

Credit: @yhay81

Not stated: flatness of `R` over `k[t]`, identification of `R / tR` with `gr A`,
`K`-theory equality under almost-commutative degenerations, or `D`-modules.
-/

namespace OMA.S_mo_271075

/-- For an `ℕ`-filtered `k`-algebra `(A, F)`, `{p : Polynomial A | ∀ n, p.coeff n ∈ F n}`
is a `k`-subalgebra containing `X`, and evaluation at `1` surjects onto `⋃ n, F n`. -/
theorem main :
    ∀ (k A : Type) [CommRing k] [Ring A] [Algebra k A] (F : ℕ → Submodule k A),
      Monotone F →
      (1 : A) ∈ F 0 →
      (∀ m n : ℕ, ∀ a ∈ F m, ∀ b ∈ F n, a * b ∈ F (m + n)) →
      ∃ R : Subalgebra k (Polynomial A),
        (∀ p : Polynomial A, p ∈ R ↔ ∀ n : ℕ, p.coeff n ∈ F n) ∧
        Polynomial.X ∈ R ∧
        (∀ (n : ℕ) (a : A), a ∈ F n → ∃ p : Polynomial A, p ∈ R ∧ p.eval 1 = a) := by
  sorry

end OMA.S_mo_271075
