import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs

/-!
# Underlying DGLA of a DGA via the graded commutator and degree-1 Maurer-Cartan equation

Source: https://mathoverflow.net/questions/473419 (comments 2, 4, and 7 on the question).

In the discussion on obtaining a differential graded Lie algebra (DGLA) from a differential
graded algebra (DGA) controlling deformations of a group representation, comments 2 and 4 note
that every DGA has an underlying DGLA given by the graded commutator bracket, which in degree
`1` is an anti-commutator; comment 7 writes the DGA Maurer-Cartan equation `d ξ + ξ · ξ = 0`
in degree `1`.

Here we formalize the algebraic identities for an associative `k`-algebra `A` over a field `k`
with `(2 : k) ≠ 0`, equipped with an additive differential `d : A →+ A` and a grading predicate
`P : ℤ → A → Prop` satisfying the graded Leibniz rule `d (a * b) = d a * b + (-1)^m * (a * d b)`
for `P m a`. Using the Koszul sign `koszulSign n = 1` if `n % 2 = 0` else `-1` and the graded
commutator `gradedComm m n a b = a * b - (-1)^(m * n) * (b * a)`, we state:
1. Graded skew-symmetry: `[b, a] = -(-1)^(m * n) [a, b]`.
2. Graded Jacobi identity:
   `(-1)^(m * p) [a, [b, c]] + (-1)^(n * m) [b, [c, a]] + (-1)^(p * n) [c, [a, b]] = 0`.
3. Graded Leibniz rule for `d` with respect to the graded commutator.
4. For any `ξ : A` (in degree `1`), `[ξ, ξ] = 2 * (ξ * ξ)` and the DGLA Maurer-Cartan equation
   `d ξ + (2 : k)⁻¹ • [ξ, ξ] = 0` is equivalent to the DGA Maurer-Cartan equation
   `d ξ + ξ * ξ = 0`.

Credit: @yhay81

Not stated here: the bar construction for group cohomology `Ext_G^*(ρ, ρ)` or Lurie's
equivalence between formal moduli problems and DGLAs.
-/

namespace OMA.S_mo_473419

/-- The Koszul sign `(-1)^n` as an integer. -/
def koszulSign (n : ℤ) : ℤ :=
  if n % 2 = 0 then 1 else -1

/-- The graded commutator `[a, b] = a * b - (-1)^(m * n) * (b * a)` for elements of degrees
`m` and `n` in an associative ring `A`. -/
def gradedComm {A : Type} [Ring A] (m n : ℤ) (a b : A) : A :=
  a * b - (koszulSign (m * n) : A) * (b * a)

theorem main :
    ∀ (k A : Type) [Field k] [Ring A] [Algebra k A] (_h2 : (2 : k) ≠ 0)
      (P : ℤ → A → Prop) (d : A →+ A)
      (_hLeibniz : ∀ (m : ℤ) (a b : A), P m a → d (a * b) = d a * b + (koszulSign m : A) * (a * d b)),
      (∀ (m n : ℤ) (a b : A),
        gradedComm n m b a = -((koszulSign (m * n) : A) * gradedComm m n a b)) ∧
      (∀ (m n p : ℤ) (a b c : A),
        (koszulSign (m * p) : A) * gradedComm m (n + p) a (gradedComm n p b c) +
        (koszulSign (n * m) : A) * gradedComm n (p + m) b (gradedComm p m c a) +
        (koszulSign (p * n) : A) * gradedComm p (m + n) c (gradedComm m n a b) = 0) ∧
      (∀ (m n : ℤ) (a b : A), P m a → P n b →
        d (gradedComm m n a b) =
          gradedComm (m + 1) n (d a) b + (koszulSign m : A) * gradedComm m (n + 1) a (d b)) ∧
      (∀ (ξ : A),
        gradedComm 1 1 ξ ξ = (2 : A) * (ξ * ξ) ∧
        (d ξ + (2 : k)⁻¹ • gradedComm 1 1 ξ ξ = 0 ↔ d ξ + ξ * ξ = 0)) := by
  sorry

end OMA.S_mo_473419
