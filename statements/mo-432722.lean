import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Sign

/-!
# The double transposition `(12)(34)` in `S_4` generates an even cyclic subgroup of order 2

Source: https://mathoverflow.net/questions/432722, third comment on the question ("the
cyclic subgroup $H = \langle (12)(34) \rangle \subset S_4$").

In Mathlib, `S_4` is `Equiv.Perm (Fin 4)` and `(12)(34)` is
`doubleTransposition := Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3`. We state:
1. `doubleTransposition ≠ 1` and `doubleTransposition * doubleTransposition = 1`
   (so `orderOf doubleTransposition = 2`),
2. `Equiv.Perm.sign doubleTransposition = 1` (it is an even permutation), and
3. `Nat.card (Subgroup.zpowers doubleTransposition) = 2`.

Credit: @yhay81

Not stated here: smoothness of quotients of the Kontsevich moduli space
`M̄_{0,4}(ℙ¹, 1)` or resolutions of configuration spaces of `ℙ¹` with Tate-type boundary.
-/

namespace OMA.S_mo_432722

def doubleTransposition : Equiv.Perm (Fin 4) :=
  Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3

theorem main :
    doubleTransposition ≠ 1 ∧
    doubleTransposition * doubleTransposition = 1 ∧
    orderOf doubleTransposition = 2 ∧
    Equiv.Perm.sign doubleTransposition = 1 ∧
    Nat.card (Subgroup.zpowers doubleTransposition) = 2 := by
  sorry

end OMA.S_mo_432722
