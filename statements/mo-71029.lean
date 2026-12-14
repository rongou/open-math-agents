import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Rat.Cast.CharZero

namespace OMA.S_mo_71029

/-!
# Residue Obstruction and Characterization of Jacobian Pair Members in Puiseux Rings (MO 71029)

In the bivariate Puiseux polynomial ring `AddMonoidAlgebra K (ℚ × ℚ)` over a field `K` of
characteristic zero, a pair `(F, G)` is a Jacobian pair if `J(F, G) = ∂_X F · ∂_Y G - ∂_Y F · ∂_X G = 1`.
We formalize the residue obstruction at exponent `(-1, -1)` (Lemma 3.6 of arXiv:1107.1115) and
the complete monomial equivalence:
1. Commuting Puiseux derivations `dX`, `dY` and Jacobian `jac`: Leibniz rules, `dX ∘ dY = dY ∘ dX`,
   double-residue vanishing `(dX F).coeff (-1, -1) = 0`, `(dY F).coeff (-1, -1) = 0`,
   divergence identity `jac F G = dX (F * dY G) - dY (F * dX G)`, skew-symmetry, and
   constant-shift invariance.
2. Universal chain-rule residue obstruction: if `jac F G = 1` and `(P, Q)` satisfies the chain
   rule `dX Q = P * dX F` and `dY Q = P * dY F` (covering all powers `(F - c)^n` and fractional
   powers `(F - c)^a`, `a ≠ -1`), then `P * jac F G = dX (Q * dY G) - dY (Q * dX G)` and hence
   `P.coeff (-1, -1) = 0`; in particular, `((F - single (0, 0) c) ^ n).coeff (-1, -1) = 0`
   for all `c : K` and `n : ℕ`.
3. Exact characterization for non-constant Puiseux monomials `F = single (p, q) c` (`c ≠ 0`,
   `(p, q) ≠ (0, 0)`): `∃ G, jac F G = 1` iff `p ≠ q` iff `∀ a : ℚ, (a * p, a * q) ≠ (-1, -1)`.
-/

/-- Partial derivative `∂_X` on bivariate Puiseux polynomials `AddMonoidAlgebra K (ℚ × ℚ)`. -/
noncomputable def dX {K : Type*} [Field K] (F : AddMonoidAlgebra K (ℚ × ℚ)) :
    AddMonoidAlgebra K (ℚ × ℚ) :=
  F.coeff.sum fun e c => AddMonoidAlgebra.single (e.1 - 1, e.2) ((e.1 : K) * c)

/-- Partial derivative `∂_Y` on bivariate Puiseux polynomials `AddMonoidAlgebra K (ℚ × ℚ)`. -/
noncomputable def dY {K : Type*} [Field K] (F : AddMonoidAlgebra K (ℚ × ℚ)) :
    AddMonoidAlgebra K (ℚ × ℚ) :=
  F.coeff.sum fun e c => AddMonoidAlgebra.single (e.1, e.2 - 1) ((e.2 : K) * c)

/-- Bivariate Jacobian determinant `J(F, G) = ∂_X F · ∂_Y G - ∂_Y F · ∂_X G`. -/
noncomputable def jac {K : Type*} [Field K] (F G : AddMonoidAlgebra K (ℚ × ℚ)) :
    AddMonoidAlgebra K (ℚ × ℚ) :=
  dX F * dY G - dY F * dX G

theorem main :
    (∀ {K : Type*} [Field K] [CharZero K] (F G : AddMonoidAlgebra K (ℚ × ℚ)) (c : K),
      dX (F * G) = dX F * G + F * dX G ∧
      dY (F * G) = dY F * G + F * dY G ∧
      dX (dY F) = dY (dX F) ∧
      (dX F).coeff (-1, -1) = 0 ∧
      (dY F).coeff (-1, -1) = 0 ∧
      jac F G = dX (F * dY G) - dY (F * dX G) ∧
      (jac F G).coeff (-1, -1) = 0 ∧
      jac F G = -jac G F ∧
      jac (F - AddMonoidAlgebra.single (0, 0) c) G = jac F G) ∧
    (∀ {K : Type*} [Field K] [CharZero K] (F G P Q : AddMonoidAlgebra K (ℚ × ℚ)),
      jac F G = 1 →
      dX Q = P * dX F →
      dY Q = P * dY F →
      P * jac F G = dX (Q * dY G) - dY (Q * dX G) ∧
      P.coeff (-1, -1) = 0) ∧
    (∀ {K : Type*} [Field K] [CharZero K] (F G : AddMonoidAlgebra K (ℚ × ℚ)),
      jac F G = 1 →
      ∀ (c : K) (n : ℕ), ((F - AddMonoidAlgebra.single (0, 0) c) ^ n).coeff (-1, -1) = 0) ∧
    (∀ {K : Type*} [Field K] [CharZero K] (p q : ℚ) (c : K),
      c ≠ 0 → (p, q) ≠ (0, 0) →
      ((∃ G : AddMonoidAlgebra K (ℚ × ℚ), jac (AddMonoidAlgebra.single (p, q) c) G = 1) ↔ p ≠ q) ∧
      (p ≠ q ↔ ∀ a : ℚ, (a * p, a * q) ≠ (-1, -1))) := by
  sorry

end OMA.S_mo_71029
