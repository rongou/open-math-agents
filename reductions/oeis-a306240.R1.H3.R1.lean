import OMAReductions.R_oeis_a306240_R1
import Mathlib

/-!
Reduce the two products of consecutive integers to the classical
sum-of-two-squares prime-factor criterion for the odd number `2*t+1`.
Source: https://oeis.org/A306240
-/
namespace OMA.R_oeis_a306240_R1_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, ∃ x y : ℕ, x ≤ 2 ∧ x^6 + y^3 ≤ n ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * (n - (x^6 + y^3)) + 1).factorization p))

def H2 : Prop :=
  ∀ t : ℕ, (∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((2 * t + 1).factorization p)) → ∃ z w : ℕ, t = z * (z + 1) + w * (w + 1)

theorem main : H1 → H2 → OMA.R_oeis_a306240_R1.H3 := by
  intro find convert n
  obtain ⟨x, y, hx, hle, hg⟩ := find n
  obtain ⟨z, w, hw⟩ := convert (n - (x^6 + y^3)) hg
  refine ⟨x, y, z, w, hx, ?_⟩
  have hs := Nat.sub_add_cancel hle
  omega

end OMA.R_oeis_a306240_R1_H3_R1
