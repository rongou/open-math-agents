import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Data.PNat.Defs

/-!
# Kernel of the canonical map into the product of n-adic quotients

Source: https://mathoverflow.net/questions/464650 (question body and comments on profinite
completion).
Conventions: For an additive abelian group `A` (`AddCommGroup A`) and `n : ℕ+`, `nMulSubgroup A n`
is the subgroup `nA = {a : A | ∃ b : A, (n : ℕ) • b = a}`, and `toQuotientProd A` is the canonical
homomorphism `A →+ ∀ n : ℕ+, A ⧸ nMulSubgroup A n` sending `a` to `(a mod nA)_{n ≥ 1}`. This
formalizes that its kernel consists precisely of the infinitely divisible elements of `A`.
Credit: @yhay81

Not stated here: Milne's Arithmetic Duality Theorems Remark 6.14(b), the 6-term Poitou–Tate exact
sequence for elliptic curves, and injectivity of `E(ℚ)^ → E(ℚ_p)^`.
-/

namespace OMA.S_mo_464650

/-- The subgroup `nA = {a : A | ∃ b : A, (n : ℕ) • b = a}` of an additive abelian group `A`. -/
def nMulSubgroup (A : Type) [AddCommGroup A] (n : ℕ+) : AddSubgroup A where
  carrier := {a : A | ∃ b : A, (n : ℕ) • b = a}
  add_mem' := by
    rintro _ _ ⟨b, rfl⟩ ⟨c, rfl⟩
    exact ⟨b + c, nsmul_add b c (n : ℕ)⟩
  zero_mem' := ⟨0, nsmul_zero (n : ℕ)⟩
  neg_mem' := by
    rintro _ ⟨b, rfl⟩
    refine ⟨-b, ?_⟩
    rw [← add_zero ((n : ℕ) • (-b)), ← add_neg_cancel ((n : ℕ) • b), ← add_assoc, ← nsmul_add,
      neg_add_cancel, nsmul_zero, zero_add]

/-- The canonical homomorphism `A →+ ∀ n : ℕ+, A ⧸ nA`. -/
def toQuotientProd (A : Type) [AddCommGroup A] : A →+ ∀ n : ℕ+, A ⧸ nMulSubgroup A n where
  toFun a _ := QuotientAddGroup.mk a
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The kernel of `A →+ ∀ n : ℕ+, A ⧸ nA` is the set of infinitely divisible elements of `A`. -/
theorem main :
    ∀ (A : Type) [AddCommGroup A] (a : A),
      a ∈ (toQuotientProd A).ker ↔ ∀ n : ℕ+, ∃ b : A, (n : ℕ) • b = a := by
  sorry

end OMA.S_mo_464650
