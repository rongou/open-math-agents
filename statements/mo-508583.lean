import Mathlib.Order.Lattice
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Algebra.Ring.Defs

/-!
# Bounded distributive lattices as commutative idempotent semirings

Source: https://mathoverflow.net/questions/508583 (question body).

In discussing connections between spectral spaces, distributive lattices, and idempotent
semirings, the question notes the correspondence between distributive lattices and idempotent
semirings. We formalize that every bounded distributive lattice `L` carries a `CommSemiring`
structure with addition `a + b = a ⊔ b`, zero `0 = ⊥`, multiplication `a * b = a ⊓ b`, and
one `1 = ⊤`, in which both addition and multiplication are idempotent (`a + a = a` and
`a * a = a`).

Credit: @yhay81

Not stated: Hochster's theorem characterizing spectral spaces as prime spectra of commutative
rings, or the prime `k`-spectrum duality for idempotent semirings.
-/

namespace OMA.S_mo_508583

/-- Every bounded distributive lattice `L` carries a commutative semiring structure with
`+ = (· ⊔ ·)`, `0 = ⊥`, `* = (· ⊓ ·)`, `1 = ⊤`, whose addition and multiplication are
idempotent. -/
theorem main :
    ∀ (L : Type) [DistribLattice L] [BoundedOrder L],
      ∃ S : CommSemiring L,
        (∀ a b : L, S.add a b = a ⊔ b) ∧
        (S.zero = (⊥ : L)) ∧
        (∀ a b : L, S.mul a b = a ⊓ b) ∧
        (S.one = (⊤ : L)) ∧
        (∀ a : L, S.add a a = a) ∧
        (∀ a : L, S.mul a a = a) := by
  sorry

end OMA.S_mo_508583
