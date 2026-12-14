import Mathlib

/-!
# Proof of Theorem Concerning Conway's Nim Field

Asked by interstice at https://mathoverflow.net/questions/447895.
Credit: @evnsnclr

Conway's Theorem 44 gives two evaluations of the same expression. If the
ordinals below Δ form a subring of the nim field that is not a field, take Γ
to be the largest ordinal whose initial segment is an additive subgroup
and whose nonzero members have inverses below Δ. Evaluate the polynomial
in Δ with coefficients γ₁ through γₙ below Γ and constant term δ below Δ
using nim arithmetic. The result is the ordinary ordinal Δ times the
base-Γ expansion with digits γₙ through γ₁, plus δ.

The opening paragraph of the post identifies a ring ordinal with the
subring of all smaller ordinals, with the ambient unit 1. It describes
the least-excluded-ordinal recursion and uses brackets for ordinary
ordinal arithmetic. We use the recursions of Conway, pp. 54–55, with
nim subtraction equal to nim addition in characteristic two. For the
same reason an additive initial segment is a subgroup when it contains
zero and is closed under nim addition.

The post calls Γ the largest additive subgroup and uses Γ as an ordinal
in the formula. The proof of Theorem 43, invoked in the printed statement
of Theorem 44, specifies that Γ is the largest group ordinal at most the
first nonzero element of Δ without an inverse in Δ. This is exactly the
greatest initial segment in `IsLargestInvertibleSegment`.

The quantifier sentence following the formula on p. 58 gives every
natural n, all γᵢ < Γ, and δ < Δ. The printed γ₀ is unused in the formula.
Index i of `Fin n` denotes γᵢ₊₁. Both sums run in decreasing degree
as displayed, and the empty sums for n = 0 leave δ on both sides.
See https://kyl.neocities.org/books/%5BTEC%20CON%5D%20on%20numbers%20and%20games.pdf#page=69.

Not stated here: The excludent coefficient assertion and subquestions
(a) and (b) concern steps in Conway's argument. The statement is the
displayed identity whose validity the post asks about.

For the finite control, computed both mex tables on 0 through 15.
Nim addition agreed with XOR. Comparing closure under both operations
and the existence of inverses gave the same initial endpoints 2, 4 and 16
for subrings and subfields. Thus the finite table has no eligible Δ.
For n = 1, checked the digit convention against Conway's Theorems 40 and
42, which give the ordinal product Δγ₁ and the subsequent addition of δ.
-/

namespace OMA.S_mo_447895

universe u

/-- The least ordinal outside the set of excludents. -/
noncomputable def mex (excludents : Set Ordinal.{u}) : Ordinal.{u} :=
  sInf excludentsᶜ

noncomputable def nimAdd (a b : Ordinal.{u}) : Ordinal.{u} :=
  mex {x | (∃ a' : Set.Iio a, x = nimAdd a'.val b) ∨ (∃ b' : Set.Iio b, x = nimAdd a b'.val)}
termination_by (a, b)
decreasing_by
  · exact Prod.Lex.left _ _ a'.property
  · exact Prod.Lex.right _ b'.property

noncomputable def nimMul (a b : Ordinal.{u}) : Ordinal.{u} :=
  mex {x | ∃ (a' : Set.Iio a) (b' : Set.Iio b),
    x = nimAdd (nimAdd (nimMul a'.val b) (nimMul a b'.val)) (nimMul a'.val b'.val)}
termination_by (a, b)
decreasing_by
  · exact Prod.Lex.left _ _ a'.property
  · exact Prod.Lex.right _ b'.property
  · exact Prod.Lex.left _ _ a'.property

noncomputable def nimPow (a : Ordinal.{u}) : ℕ → Ordinal.{u}
  | 0 => 1
  | n + 1 => nimMul (nimPow a n) a

def IsNimAddSubgroup (Γ : Ordinal.{u}) : Prop :=
  0 < Γ ∧ ∀ a < Γ, ∀ b < Γ, nimAdd a b < Γ

def IsNimSubring (Δ : Ordinal.{u}) : Prop :=
  IsNimAddSubgroup Δ ∧ 1 < Δ ∧ ∀ a < Δ, ∀ b < Δ, nimMul a b < Δ

def HasNimInverseBelow (Δ a : Ordinal.{u}) : Prop :=
  ∃ b < Δ, nimMul a b = 1

def IsLargestInvertibleSegment (Δ Γ : Ordinal.{u}) : Prop :=
  IsGreatest {G : Ordinal.{u} | IsNimAddSubgroup G ∧
    ∀ a < G, a ≠ 0 → HasNimInverseBelow Δ a} Γ

theorem main :
    ∀ (Δ Γ : Ordinal.{u}),
      IsNimSubring Δ →
      (¬ ∀ a < Δ, a ≠ 0 → HasNimInverseBelow Δ a) →
      IsLargestInvertibleSegment Δ Γ →
      ∀ (n : ℕ) (γ : Fin n → Ordinal.{u}), (∀ i, γ i < Γ) →
        ∀ δ < Δ,
          nimAdd
            ((List.ofFn fun i : Fin n => nimMul (nimPow Δ (i.rev.val + 1)) (γ i.rev)).foldr
              nimAdd 0)
            δ =
          Δ * (List.ofFn fun i : Fin n => Γ ^ i.rev.val * γ i.rev).sum + δ := by
  sorry

end OMA.S_mo_447895
