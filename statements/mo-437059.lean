import Mathlib

/-!
# Summing over roots of a simple Lie algebra and Deligne series (the classical types)

Source: https://mathoverflow.net/questions/437059 (Lelouch, 22 December 2022)
Credit: @sobrien032

“I wonder: what are the Lie algebras which admit a solution of $N$?”
The question proposes the coefficient $N=h^\vee+6$ in the listed Deligne types and asks
“if there are more, or how to prove that they are the only possibilities.”

Scope: narrower than the question. main classifies the classical types A, B, C and D in their standard real root coordinates and specifies N in each positive case. The exceptional types are outside the statement.

`main` states that the quartic identity for every weight holds exactly for
`A₁`, `A₂`, and `D₄`, with the respective real constants 8, 9, and 12.

Conventions:
* The types are those of finite-dimensional complex simple Lie algebras. The identity
  depends only on their roots, weights and pairing, so the statement uses the
  standard Euclidean realizations of the classical root systems and their weights.
  Type `A` in `n` coordinates has rank `n-1` and lives on the zero-sum hyperplane.
  The other types have rank `n` in `n` coordinates. The bounds are `n ≥ 2` for
  `A`, `B`, and `C`, and `n ≥ 4` for `D`. The two coordinate realizations of
  the coincident types `B₂` and `C₂` are both included. The type `D₃=A₃` is
  covered by `A₃`, and the rank-one type by `A₁`.
* Write `e_i` for the coordinate vectors. The roots are `e_i-e_j` for distinct
  indices in `A`, all `±e_i±e_j` for unordered distinct pairs in `D`, and those
  of `D` together with `±e_i` in `B` or `±2e_i` in `C`. In the fourth-power
  sum for the signed pairs, each ordered pair contributes the plus and minus
  terms. The reversed order supplies the other two fourth powers for that pair.
  The `A` diagonal terms are zero. The two signs of each axial root contribute
  equally.
* The pairing is the usual dot product in `A`, `B`, and `D`, and half the dot
  product in `C`. These are the pairings from the question's Killing-form
  normalization, with long roots of squared length 2. In `C` the factor
  `1/16` applies to the raw quartic sum, and `1/2` to the squared norm.
* Weights are all elements of the weight lattice. For each root `α` the coroot
  pairing `2 (λ, α) / (α, α)` must be integral. Thus `A` requires zero sum and
  integral differences, `D` requires integral signed pairings, `B` also requires
  each doubled coordinate to be integral, and `C` requires integral coordinates
  which already imply integral signed pairings. The constant is a single real
  number for the entire lattice. For `A₁`, `A₂`, and `D₄` the stated constants
  equal `h^∨+6` since the dual Coxeter numbers are 2, 3, and 6.
* The motivating trace and quadratic identities are background. Exceptional
  types and a formal Lie-algebra-to-root-system classification are outside this
  coordinate statement.
-/

namespace OMA.S_mo_437059

open scoped BigOperators

def Integral (x : ℝ) : Prop := ∃ z : ℤ, (z : ℝ) = x

def weightA {n : ℕ} (x : Fin n → ℝ) : Prop :=
  (∑ i, x i) = 0 ∧ ∀ i j, Integral (x i - x j)

def weightD {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∀ i j, i ≠ j → Integral (x i + x j) ∧ Integral (x i - x j)

def weightB {n : ℕ} (x : Fin n → ℝ) : Prop :=
  weightD x ∧ ∀ i, Integral (2 * x i)

def weightC {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∀ i, Integral (x i)

noncomputable def squaredNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i, x i ^ 2

noncomputable def quarticA {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (x i - x j) ^ 4

noncomputable def quarticD {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else (x i + x j) ^ 4 + (x i - x j) ^ 4

noncomputable def quarticB {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  quarticD x + ∑ i, 2 * x i ^ 4

noncomputable def quarticC {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (quarticD x + ∑ i, 2 * (2 * x i) ^ 4) / 16

theorem main :
    (∀ n : ℕ, 2 ≤ n → ∀ N : ℝ,
      ((∀ x : Fin n → ℝ, weightA x → quarticA x = N * squaredNorm x ^ 2) ↔
        (n = 2 ∧ N = 8) ∨ (n = 3 ∧ N = 9)) ∧
      ¬ (∀ x : Fin n → ℝ, weightB x → quarticB x = N * squaredNorm x ^ 2) ∧
      ¬ (∀ x : Fin n → ℝ, weightC x → quarticC x = N * (squaredNorm x / 2) ^ 2)) ∧
    (∀ n : ℕ, 4 ≤ n → ∀ N : ℝ,
      (∀ x : Fin n → ℝ, weightD x → quarticD x = N * squaredNorm x ^ 2) ↔
        n = 4 ∧ N = 12) := by
  sorry

end OMA.S_mo_437059
