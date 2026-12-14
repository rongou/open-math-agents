import OMAReductions.R_oeis_a373867_R1_H3_R1

/-!
# Split by the parity of the perfect-power exponent

For even `x, y`, put `N = x^y + y^x`.  If `N` is a perfect power with an
even exponent, it is literally a square, giving the first hypothesis.  The
remaining case has an odd exponent at least three.  These are disjoint and
exhaustive cases, and the square formulation exposes the sum-of-two-squares
structure `N = (x^(y/2))^2 + (y^(x/2))^2` directly to a subsequent reduction.
-/

namespace OMA.R_oeis_a373867_R1_H3_R1_H1_R1

/-- The square case of the non-dyadic even Leyland assertion. -/
def H1 : Prop := ∀ x y : ℕ, 1 < x → x < y → x % 2 = 0 → y % 2 = 0 →
  ¬ ((x = 2 ∧ y = 4) ∨ (x = 2 ∧ y = 6)) →
  (¬ ∃ a : ℕ, x = 2^a) → ∀ z : ℕ, x^y + y^x ≠ z^2

/-- The odd-exponent case of the non-dyadic even Leyland assertion. -/
def H2 : Prop := ∀ x y : ℕ, 1 < x → x < y → x % 2 = 0 → y % 2 = 0 →
  ¬ ((x = 2 ∧ y = 4) ∨ (x = 2 ∧ y = 6)) →
  (¬ ∃ a : ℕ, x = 2^a) → ∀ z n : ℕ, Odd n → 2 ≤ n → x^y + y^x ≠ z^n

theorem main : H1 → H2 → OMA.R_oeis_a373867_R1_H3_R1.H1 := by
  intro h₁ h₂ x y hx hxy hx2 hy2 he hxp
  rintro ⟨_, z, n, hn, hz⟩
  rcases Nat.even_or_odd n with heven | hodd
  · obtain ⟨k, rfl⟩ := heven
    apply h₁ x y hx hxy hx2 hy2 he hxp (z^k)
    calc
      x^y + y^x = z^(k+k) := hz.symm
      _ = (z^k)^2 := by rw [pow_add, pow_two]
  · exact h₂ x y hx hxy hx2 hy2 he hxp z n hodd hn hz.symm

end OMA.R_oeis_a373867_R1_H3_R1_H1_R1
