import OMAReductions.R_oeis_a306227_R1_H2_R1
import Mathlib

/-!
A sum-of-two-squares reduction for the remaining A306227 range.
Source: https://oeis.org/A306227

The unshifted case is discharged by the two-squares criterion whenever
4*n+1 is nonsquare and every prime congruent to 3 modulo 4 has even
valuation. The first hypothesis concerns only the complementary values.
-/
namespace OMA.R_oeis_a306227_R1_H2_R1_H2_R1


/-- Cover the integers outside the unshifted two-squares family by a fourth-power shift. -/
def H1 : Prop := ∀ n : ℕ, 350 < n → ¬ (¬ IsSquare (4*n+1) ∧ ∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((4*n+1).factorization p)) →
  ∃ w x r : ℕ, w ≤ 1 ∧ w ≤ x ∧ 1 ≤ x ∧
    n = w + x^4 + r ∧ (¬ IsSquare (4*r+1) ∧ ∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((4*r+1).factorization p))

/-- The nonsquare two-squares criterion yields two distinct triangular numbers. -/
def H2 : Prop := ∀ r : ℕ, (¬ IsSquare (4*r+1) ∧ ∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((4*r+1).factorization p)) →
  ∃ y z : ℕ, y < z ∧ r = y*(y+1)/2 + z*(z+1)/2

theorem main : H1 → H2 → OMA.R_oeis_a306227_R1_H2_R1.H2 := by
  intro cover triangular n hn _
  by_cases good : (¬ IsSquare (4*n+1) ∧ ∀ p : ℕ, p.Prime → p % 4 = 3 → Even ((4*n+1).factorization p))
  · obtain ⟨y,z,hy,eq⟩ := triangular n good
    refine ⟨0,0,y,z,by decide,by decide,hy,?_⟩
    simpa using eq
  · obtain ⟨w,x,r,hw,hx,_,eq,hr⟩ := cover n hn good
    obtain ⟨y,z,hy,tri⟩ := triangular r hr
    refine ⟨w,x,y,z,hw,hx,hy,?_⟩
    simpa [tri, Nat.add_assoc] using eq

end OMA.R_oeis_a306227_R1_H2_R1_H2_R1
