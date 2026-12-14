import Mathlib

/-!
# Beaumont–Pierce principal theorem for noncommutative rings

Source: https://mathoverflow.net/questions/224081

The Beaumont–Pierce principal theorem says: any torsion-free ring `R` of finite rank is
quasi-equal to `S ⊕ N`, where `N` is the nilradical of `R` and `S` is a subring of `R`.
The question asks whether `R` needs to be commutative. The answer on MathOverflow says no:
the theorem holds for noncommutative rings (e.g. endomorphism rings of torsion-free groups of
finite rank). For noncommutative rings the nilradical is the largest nil two-sided ideal.

Formalized here: the theorem for arbitrary associative rings, not necessarily commutative and
not necessarily unital (as usual in abelian group theory, rings need not have an identity).
Conventions:
* `R` is a `NonUnitalRing`; torsion-free means `n • x = 0` with `n : ℤ` forces `n = 0` or
  `x = 0`; finite rank means the rank of the additive group as a `ℤ`-module is finite.
* An element `x` is nil if some power `x ^ (k + 1)` vanishes; since `R` may lack an identity,
  this power is written as `(fun y => x * y)^[k] x`.
* The nilradical `nilRadical R` is the union of all nil two-sided ideals. As the sum of two nil
  ideals in an associative ring is nil, this union is the largest nil two-sided ideal (the
  upper nilradical).
* `R` quasi-equal to `S ⊕ N` means: `S ∩ N = 0` (so the sum `S + N` is direct) and
  `n • R ⊆ S + N` for some positive integer `n` (the inclusion `S + N ⊆ R` is automatic).
-/

namespace OMA.S_mo_224081

universe u

/-- `x` is nil: some positive power `x ^ (k + 1)` (written without an identity) vanishes. -/
def IsNilElem {R : Type u} [NonUnitalRing R] (x : R) : Prop :=
  ∃ k : ℕ, (fun y => x * y)^[k] x = 0

/-- The nilradical: the union of all nil two-sided ideals, i.e. the largest nil ideal. -/
def nilRadical (R : Type u) [NonUnitalRing R] : Set R :=
  {x | ∃ I : TwoSidedIdeal R, x ∈ I ∧ ∀ y ∈ I, IsNilElem y}

theorem main : ∀ (R : Type u) [NonUnitalRing R],
    (∀ (n : ℤ) (x : R), n • x = 0 → n = 0 ∨ x = 0) →
    Module.rank ℤ R < Cardinal.aleph0 →
    ∃ S : NonUnitalSubring R,
      (∀ x ∈ S, x ∈ nilRadical R → x = 0) ∧
      ∃ n : ℕ, 0 < n ∧ ∀ r : R, ∃ s ∈ S, ∃ t ∈ nilRadical R, n • r = s + t := by
  sorry

end OMA.S_mo_224081
