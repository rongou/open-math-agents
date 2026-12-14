import OMAReductions.R_Erdos324_erdos_324_variants_quintic_R1
import Mathlib

-- Reduction Erdos324.erdos_324.variants.quintic.R1.H1.R1 of step Erdos324.erdos_324.variants.quintic.R1.H1
-- Credit: @EN1AK

/-!
The square-product normalization removes the auxiliary integer `m` and
makes the two gaps primitive up to one common squarefree factor.  After that
normalization, the congruence modulo five splits into two disjoint cores:
the common factor vanishes modulo five, or it can be cancelled and the two
primitive squares agree modulo five.
-/

namespace OMA.R_Erdos324_erdos_324_variants_quintic_R1_H1_R1

/-- Primitive square-product normalization of the two positive gaps. -/
def H1 : Prop :=
  ∀ h k m : ℤ, 0 < k → k < h → m ^ 2 = h * k →
    ∃ d a b : ℕ, 0 < d ∧ 0 < b ∧ b < a ∧ a.Coprime b ∧
      h = (d : ℤ) * (a : ℤ) ^ 2 ∧ k = (d : ℤ) * (b : ℤ) ^ 2

/-- Normalized centered-quintic core in which five divides the common factor. -/
def H2 : Prop :=
  ∀ d a b : ℕ, 0 < d → 0 < b → b < a → a.Coprime b → (d : ZMod 5) = 0 →
    ∀ x y : ℤ, 0 ≤ x → x + (d : ℤ) * (a : ℤ) ^ 2 < y →
      5 * ((x + (d : ℤ) * (a : ℤ) ^ 2) ^ 2 + x ^ 2) ≤
        ((d : ℤ) * (a : ℤ) ^ 2) ^ 5 - ((d : ℤ) * (b : ℤ) ^ 2) ^ 5 →
      (x + (d : ℤ) * (a : ℤ) ^ 2) ^ 5 - x ^ 5 ≠
        (y + (d : ℤ) * (b : ℤ) ^ 2) ^ 5 - y ^ 5

/-- Normalized centered-quintic core in which the common factor is invertible
modulo five, so the two primitive squares have the same residue. -/
def H3 : Prop :=
  ∀ d a b : ℕ, 0 < d → 0 < b → b < a → a.Coprime b → (d : ZMod 5) ≠ 0 →
    (a : ZMod 5) ^ 2 = (b : ZMod 5) ^ 2 →
    ∀ x y : ℤ, 0 ≤ x → x + (d : ℤ) * (a : ℤ) ^ 2 < y →
      5 * ((x + (d : ℤ) * (a : ℤ) ^ 2) ^ 2 + x ^ 2) ≤
        ((d : ℤ) * (a : ℤ) ^ 2) ^ 5 - ((d : ℤ) * (b : ℤ) ^ 2) ^ 5 →
      (x + (d : ℤ) * (a : ℤ) ^ 2) ^ 5 - x ^ 5 ≠
        (y + (d : ℤ) * (b : ℤ) ^ 2) ^ 5 - y ^ 5

theorem main : H1 → H2 → H3 → OMA.R_Erdos324_erdos_324_variants_quintic_R1.H1 := by
  intro normalize zeroCase nonzeroCase h k m x y hk hkh hmod hx hxy hm hineq
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨d, a, b, hd, hb, hba, hcop, rfl, rfl⟩ := normalize h k m hk hkh hm
  by_cases hd5 : (d : ZMod 5) = 0
  · exact zeroCase d a b hd hb hba hcop hd5 x y hx hxy hineq
  · apply nonzeroCase d a b hd hb hba hcop hd5
    · apply mul_left_cancel₀ hd5
      simpa using hmod
    · exact hx
    · exact hxy
    · exact hineq

end OMA.R_Erdos324_erdos_324_variants_quintic_R1_H1_R1
