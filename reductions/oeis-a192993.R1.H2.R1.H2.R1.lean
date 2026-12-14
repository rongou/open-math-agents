import OMAReductions.R_oeis_a192993_R1_H2_R1

/-!
Split the non-consecutive-length case according to whether the first gap is
at least two, or the first gap is one and the second is at least two.  The two
strict length inequalities are proved here from the concatenation identities.
-/

namespace OMA.R_oeis_a192993_R1_H2_R1_H2_R1

private lemma prefix_square_eq {N x y a b d : ℕ} (hx : x^2 < 10^d) (hy : y^2 < 10^d)
    (ha : a^2*10^d+x^2=N) (hb : b^2*10^d+y^2=N) : a^2=b^2 := by
  have ha' : N / 10^d = a^2 := by
    apply Nat.div_eq_of_lt_le (k := a^2)
    · omega
    · calc
        N = a^2*10^d+x^2 := ha.symm
        _ < a^2*10^d+10^d := Nat.add_lt_add_left hx _
        _ = (a^2+1)*10^d := by ring
  have hb' : N / 10^d = b^2 := by
    apply Nat.div_eq_of_lt_le (k := b^2)
    · omega
    · calc
        N = b^2*10^d+y^2 := hb.symm
        _ < b^2*10^d+10^d := Nat.add_lt_add_left hy _
        _ = (b^2+1)*10^d := by ring
  exact ha'.symm.trans hb'

private lemma digits_strict {N x y : ℕ}
    (sx : ∃ a : ℕ, 0 < a ∧ a^2*10^((Nat.digits 10 (x^2)).length)+x^2=N)
    (sy : ∃ a : ℕ, 0 < a ∧ a^2*10^((Nat.digits 10 (y^2)).length)+y^2=N)
    (hxy : x < y) :
    (Nat.digits 10 (x^2)).length < (Nat.digits 10 (y^2)).length := by
  obtain ⟨a, _, hax⟩ := sx
  obtain ⟨b, _, hby⟩ := sy
  have hle : (Nat.digits 10 (x^2)).length ≤ (Nat.digits 10 (y^2)).length :=
    Nat.le_length_digits_le 10 _ _ (Nat.pow_le_pow_left hxy.le 2)
  apply lt_of_le_of_ne hle
  intro heq
  have hxlt := Nat.lt_base_pow_length_digits (m := x^2) (by decide : 1 < 10)
  have hylt := Nat.lt_base_pow_length_digits (m := y^2) (by decide : 1 < 10)
  rw [← heq] at hylt hby
  have hsquares := prefix_square_eq hxlt hylt hax hby
  have hab : a = b := by nlinarith
  rw [hsquares] at hax
  have : x^2 = y^2 := by omega
  nlinarith

/-- The first length gap is at least two. -/
def H1 : Prop := ∀ N x y z : ℕ,
  (0<x ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 (x^2)).length)+x^2=N) →
  (0<y ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 (y^2)).length)+y^2=N) →
  (0<z ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 (z^2)).length)+z^2=N) →
  x<y → y<z → ¬10 ∣ x → (∀ k : ℕ, 2*k+2 ≤ (Nat.digits 10 (x^2)).length →
    if 5 ∣ x then 2^(2*k+1)*5^(k+1) ≤ 2*z else 5^(2*k+2) ≤ 2*z) →
  (Nat.digits 10 (x^2)).length+2 ≤ (Nat.digits 10 (y^2)).length → False

/-- The first length is consecutive and the second length jump is at least two. -/
def H2 : Prop := ∀ N x y z : ℕ,
  (0<x ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 (x^2)).length)+x^2=N) →
  (0<y ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 (y^2)).length)+y^2=N) →
  (0<z ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 (z^2)).length)+z^2=N) →
  x<y → y<z → ¬10 ∣ x → (∀ k : ℕ, 2*k+2 ≤ (Nat.digits 10 (x^2)).length →
    if 5 ∣ x then 2^(2*k+1)*5^(k+1) ≤ 2*z else 5^(2*k+2) ≤ 2*z) →
  (Nat.digits 10 (y^2)).length=(Nat.digits 10 (x^2)).length+1 →
  (Nat.digits 10 (x^2)).length+3 ≤ (Nat.digits 10 (z^2)).length → False

theorem main : H1 → H2 → OMA.R_oeis_a192993_R1_H2_R1.H2 := by
  intro first second N x y z sx sy sz xy yz primitive bound nonconsecutive
  have hxy : (Nat.digits 10 (x^2)).length < (Nat.digits 10 (y^2)).length :=
    digits_strict sx.2 sy.2 xy
  have hyz : (Nat.digits 10 (y^2)).length < (Nat.digits 10 (z^2)).length :=
    digits_strict sy.2 sz.2 yz
  by_cases hfirst : (Nat.digits 10 (x^2)).length+2 ≤ (Nat.digits 10 (y^2)).length
  · exact first N x y z sx sy sz xy yz primitive bound hfirst
  apply second N x y z sx sy sz xy yz primitive bound (by omega)
  omega

end OMA.R_oeis_a192993_R1_H2_R1_H2_R1
