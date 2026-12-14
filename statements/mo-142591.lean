import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Reynolds operator for a finite group action on an algebra

Source: https://mathoverflow.net/questions/142591 (question body).

In studying invariants `A = B^G` of a finite group `G` acting on a `k`-algebra `B` with `|G|`
invertible in `k` (prime to `char k`), a fundamental tool is the Reynolds operator
`R(b) = |G|⁻¹ ∑_{g ∈ G} g • b`.
Here `k` is a field, `B` is a commutative `k`-algebra, `G` is a finite group acting by
`k`-algebra automorphisms (`MulSemiringAction G B`, `SMulCommClass G k B`), and
`(Fintype.card G : k) ≠ 0`. We show that there exists a `k`-linear Reynolds operator `R : B →ₗ[k] B`
that projects onto the invariant subring `B^G`, is idempotent, and is `B^G`-linear.

Credit: @yhay81

Not stated: the main question asking whether `N_{B/A}(δ_{B/A}) = 𝔇_{B/A}` for the different
and discriminant ideals under normality, Cohen–Macaulayness, and smoothness hypotheses.
-/

namespace OMA.S_mo_142591

/-- For a finite group `G` acting `k`-linearly by ring automorphisms on a commutative `k`-algebra
`B` with `(Fintype.card G : k) ≠ 0`, the Reynolds operator `b ↦ |G|⁻¹ • ∑ g, g • b` is a
`k`-linear idempotent `B^G`-linear projection onto the `G`-invariants. -/
theorem main :
    ∀ (k B G : Type) [Field k] [CommRing B] [Algebra k B]
      [Group G] [Fintype G] [MulSemiringAction G B] [SMulCommClass G k B],
      (Fintype.card G : k) ≠ 0 →
      ∃ R : B →ₗ[k] B,
        (∀ b : B, R b = (Fintype.card G : k)⁻¹ • ∑ g : G, g • b) ∧
        (∀ b : B, ∀ g : G, g • R b = R b) ∧
        (∀ a : B, (∀ g : G, g • a = a) → R a = a) ∧
        (∀ b : B, R (R b) = R b) ∧
        (∀ a b : B, (∀ g : G, g • a = a) → R (a * b) = a * R b) := by
  sorry

end OMA.S_mo_142591
