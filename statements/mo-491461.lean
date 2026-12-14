import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Nat.GCD.Basic

/-!
# Coprime decomposition of n-torsion subgroups

Source: https://mathoverflow.net/questions/491461 (question body).
Conventions: For an additive abelian group `A` (`AddCommGroup A`) and `n : ℕ`, `torsionSubgroup A n`
is the `n`-torsion subgroup `A[n] = {a : A | n • a = 0}` as an `AddSubgroup A`. This formalizes
the coprime torsion decomposition `A[m] ⊓ A[n] = ⊥` and `A[m] ⊔ A[n] = A[m * n]` when
`Nat.Coprime m n`.
Credit: @yhay81

Not stated here: the open question on lower bounds for `#(D(𝔽̄_p) ∩ A[n](𝔽̄_p))` for an ample
divisor `D` on an abelian variety `A` over `𝔽̄_p`.
-/

namespace OMA.S_mo_491461

/-- The `n`-torsion subgroup `A[n] = {a : A | n • a = 0}` of an additive abelian group `A`. -/
def torsionSubgroup (A : Type) [AddCommGroup A] (n : ℕ) : AddSubgroup A where
  carrier := {a : A | n • a = 0}
  add_mem' {a b} ha hb := by
    show n • (a + b) = 0
    rw [nsmul_add, ha, hb, add_zero]
  zero_mem' := by
    show n • (0 : A) = 0
    exact nsmul_zero n
  neg_mem' {a} ha := by
    show n • (-a) = 0
    rw [← add_zero (n • -a), ← ha, ← nsmul_add, neg_add_cancel, nsmul_zero]
    exact ha.symm

/-- If `m` and `n` are coprime, then `A[m] ⊓ A[n] = ⊥` and `A[m] ⊔ A[n] = A[m * n]`. -/
theorem main :
    ∀ (A : Type) [AddCommGroup A] (m n : ℕ),
      Nat.Coprime m n →
        torsionSubgroup A m ⊓ torsionSubgroup A n = ⊥ ∧
        torsionSubgroup A m ⊔ torsionSubgroup A n = torsionSubgroup A (m * n) := by
  sorry

end OMA.S_mo_491461
