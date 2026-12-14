import OMAReductions.R_oeis_a387889_R1
import Mathlib

/-!
# Reduction of oeis-a387889.R1.H4: the two perfect powers are not both squares

`H4` of `oeis-a387889.R1` says that no two consecutive odd perfect powers above `121` differ by
`6` or by `8`.

We prove that two squares above `121` differ by more than `8`: if `s = a * a` and
`s + g = c * c` with `0 < g ≤ 8`, then `a < c`, so `a * a + 2 * a + 1 ≤ c * c = a * a + g`, which
gives `2 * a + 1 ≤ 8`, while `121 < s` forces `11 < a`.

So in a gap of size `6` or `8` above `121` at least one of the two perfect powers is not a
square, hence it is a perfect power with an odd exponent. This removes the square-square case and
leaves the Pillai-type core:

* `H1`: no gap of size `6` above `121` in which one end is not a square.
* `H2`: no gap of size `8` above `121` in which one end is not a square.
-/

namespace OMA.R_oeis_a387889_R1_H4_R1

open OMA.S_oeis_a387889

/-- Two squares above `121` differ by more than `8`. -/
lemma not_both_sq {s g : ℕ} (hs : 121 < s) (hg0 : 0 < g) (hg : g ≤ 8)
    (h1 : IsSquare s) (h2 : IsSquare (s + g)) : False := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨c, hc⟩ := h2
  have hac : a < c := by
    by_contra hle
    have hle' : c ≤ a := Nat.le_of_not_lt hle
    have hmul : c * c ≤ a * a := Nat.mul_le_mul hle' hle'
    omega
  have ha11 : 11 < a := by
    by_contra hle
    have hle' : a ≤ 11 := Nat.le_of_not_lt hle
    have hmul : a * a ≤ 11 * 11 := Nat.mul_le_mul hle' hle'
    omega
  have hac' : a + 1 ≤ c := hac
  have h3 : (a + 1) * (a + 1) ≤ c * c := Nat.mul_le_mul hac' hac'
  have h4 : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by ring
  omega

/-- No gap of size `6` above `121` in which one of the two perfect powers is not a square. -/
def H1 : Prop :=
  ∀ s : ℕ, 121 < s → GapAt s 6 → (¬ IsSquare s ∨ ¬ IsSquare (s + 6)) → False

/-- No gap of size `8` above `121` in which one of the two perfect powers is not a square. -/
def H2 : Prop :=
  ∀ s : ℕ, 121 < s → GapAt s 8 → (¬ IsSquare s ∨ ¬ IsSquare (s + 8)) → False

theorem main : H1 → H2 → OMA.R_oeis_a387889_R1.H4 := by
  intro h1 h2 s hs
  have h1' : ∀ s : ℕ, 121 < s → GapAt s 6 → (¬ IsSquare s ∨ ¬ IsSquare (s + 6)) → False := h1
  have h2' : ∀ s : ℕ, 121 < s → GapAt s 8 → (¬ IsSquare s ∨ ¬ IsSquare (s + 8)) → False := h2
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · refine h1' s hs hg ?_
    by_contra hcon
    rcases not_or.mp hcon with ⟨ha, hb⟩
    exact not_both_sq hs (by norm_num) (by norm_num) (not_not.mp ha) (not_not.mp hb)
  · refine h2' s hs hg ?_
    by_contra hcon
    rcases not_or.mp hcon with ⟨ha, hb⟩
    exact not_both_sq hs (by norm_num) (by norm_num) (not_not.mp ha) (not_not.mp hb)

end OMA.R_oeis_a387889_R1_H4_R1
