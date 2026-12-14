import Mathlib

/-!
# Inequality for the global dimension

Source: https://mathoverflow.net/questions/297110 (posed by Mare, 2018-04-05)
Listed on the desk as https://lefttosolve.com/p/mo-297110

Source statement (verbatim): "Let `A` be a finite dimensional algebra with finite global
dimension `g` and Loewy length `l` and dimension of the Jacobson radical being `r`.
Do we have `g ≤ r-(l-2)` ?" The question adds: "`g ≤ r` was proven in [AMS, Proc. 1990]
for monomial algebras."

Which part is stated. The question is asked as a yes/no question, and the answer is not
known to the source. `main` states the question itself, in its natural universal reading:
for EVERY finite-dimensional algebra `A` over EVERY field `k`, if `A` has finite global
dimension `g` and Loewy length `l`, then `g ≤ r - (l - 2)` where `r` is the `k`-dimension of
the Jacobson radical of `A`. A proof answers the question yes; a counterexample refutes it.

Conventions (all choices below are the standard reading of the source; none is a
simplification).
- `k` is a field and `A` is an (associative, unital) `k`-algebra, finite dimensional over `k`.
  The source does not name the ground field, so every field is allowed.
- Modules are left modules. Global dimension is the supremum of the projective dimensions
  of all left `A`-modules, computed in Mathlib's `CategoryTheory.projectiveDimension` on
  `ModuleCat A`, with values in `WithBot ℕ∞` (`⊥` for the zero module, `⊤` if infinite).
  "Finite global dimension `g`" is the hypothesis `globalDim A = (g : WithBot ℕ∞)` for a
  natural number `g`; for finite-dimensional algebras left and right global dimensions agree.
- The Jacobson radical is `Ring.jacobson A`, a two-sided ideal; `r` is its dimension over `k`,
  `Module.finrank k (Ring.jacobson A)`.
- The Loewy length `l` is the least `n` with `(Ring.jacobson A) ^ n = ⊥`, stated as
  `IsLeast {n | (Ring.jacobson A) ^ n = ⊥} l`. Hence `l ≥ 1` for every nonzero algebra
  (`l = 1` for semisimple `A`), and `l - 2` can be negative, so the inequality is written in `ℤ`
  with no truncated natural subtraction: `(g : ℤ) ≤ (r : ℤ) - ((l : ℤ) - 2)`.
- The zero algebra is excluded automatically: its global dimension is `⊥`, which is not a
  natural number, so the hypothesis `globalDim A = g` is false for it.
-/

namespace OMA.S_mo_297110

open CategoryTheory

/-- The global dimension of a ring `A`: the supremum, over all left `A`-modules `M`, of the
projective dimension of `M`. Values lie in `WithBot ℕ∞`. -/
noncomputable def globalDim (A : Type) [Ring A] : WithBot ℕ∞ :=
  ⨆ M : ModuleCat.{0} A, CategoryTheory.projectiveDimension M

/-- For every field `k` and every finite-dimensional `k`-algebra `A` of finite global dimension
`g` with Loewy length `l` (least `n` with `J ^ n = 0`, where `J` is the Jacobson radical of `A`),
the inequality `g ≤ r - (l - 2)` holds, where `r = dim_k J`. -/
theorem main : ∀ (k : Type) [Field k] (A : Type) [Ring A] [Algebra k A]
    [FiniteDimensional k A] (g l : ℕ),
    globalDim A = ((g : ℕ∞) : WithBot ℕ∞) →
    IsLeast {n : ℕ | (Ring.jacobson A) ^ n = ⊥} l →
    (g : ℤ) ≤ (Module.finrank k (Ring.jacobson A) : ℤ) - ((l : ℤ) - 2) := by
  sorry

end OMA.S_mo_297110
