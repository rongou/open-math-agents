import Mathlib

namespace OMA.S_mo_263248

/-- A positive integer `D > 1` is a positive fundamental discriminant if either
`D ≡ 1 [MOD 4]` and `D` is squarefree, or `4 ∣ D`, `D / 4` is squarefree, and
`D / 4 ≡ 2 [MOD 4]` or `D / 4 ≡ 3 [MOD 4]`. -/
def IsPosFundDisc (D : ℕ) : Prop :=
  1 < D ∧ ((D % 4 = 1 ∧ Squarefree D) ∨
    (4 ∣ D ∧ Squarefree (D / 4) ∧ ((D / 4) % 4 = 2 ∨ (D / 4) % 4 = 3)))

/-- The quadratic Dirichlet character `χ_D(a)` for a positive fundamental discriminant `D`,
computed via the Jacobi symbol and the 2-adic character. -/
def quadChar (D a : ℕ) : ℤ :=
  if D % 4 = 1 then
    jacobiSym (a : ℤ) D
  else if a % 2 = 0 then
    0
  else if (D / 4) % 4 = 3 then
    (if a % 4 = 1 then 1 else -1) * jacobiSym (a : ℤ) (D / 4)
  else
    let c2 : ℤ := if a % 8 = 1 ∨ a % 8 = 7 then 1 else -1
    let c4 : ℤ := if (D / 8) % 4 = 3 ∧ a % 4 = 3 then -1 else 1
    c2 * c4 * jacobiSym (a : ℤ) (D / 8)

/-- The special value `L(-1, χ_D) = -B_{2, χ_D} / 2` of the Dirichlet L-function
associated to the real quadratic field `ℚ(√D)`. -/
def LValNegOne (D : ℕ) : ℚ :=
  -(D : ℚ) / 2 * ∑ a ∈ Finset.range D,
    (quadChar D a : ℚ) * (((a : ℚ) / D) ^ 2 - (a : ℚ) / D + 1 / 6)

/-- For `k = 2` and any prime `p` with `(p - 1) ∣ 2`, there exists a positive fundamental
discriminant `D` such that `p` does not divide `L(-1, χ_D)` (as a `p`-adic unit). -/
theorem main :
    ∀ p : ℕ, Nat.Prime p → (p - 1) ∣ 2 →
      ∃ D : ℕ, IsPosFundDisc D ∧
        ¬ ((p : ℤ) ∣ (LValNegOne D).num) ∧ ¬ (p ∣ (LValNegOne D).den) := by
  sorry

end OMA.S_mo_263248
