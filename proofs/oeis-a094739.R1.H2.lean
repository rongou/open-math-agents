import OMAReductions.R_oeis_a094739_R1
import Mathlib

/-!
# Lifting a sum of three squares through an odd prime square (step H2 of oeis-a094739.R1)

If `k > 0` is `x^2 + y^2 + z^2` and `p` is an odd prime, then `p^2 k = u^2 + v^2 + w^2` with
`u, v, w` not all divisible by `p`.

Proof. Write `p = s^2 + t^2 + r^2 + q^2` (Lagrange). The Euler-Rodrigues matrix of the quaternion
`s + t i + r j + q k` (rotation by conjugation) sends `(a, b, c)` to `(F, G, H)` with
`F^2 + G^2 + H^2 = p^2 (a^2 + b^2 + c^2)` (a polynomial identity). Suppose `p ∤ a`. Among the six
quaternions `σ` and `σ i`, where `σ` permutes `t, r, q`, the first coordinates satisfy
`F(σ) + F(σ i) = 2 a (s^2 + t'^2 - r'^2 - q'^2)`. If `p` divided all six, then mod `p` the sum of
the three gives `8 a s^2 = 0`, so `p ∣ s`, and then `p ∣ t, r, q`, so `p^2 ∣ p`: impossible. If `p`
divides `x, y, z`, divide by `p` and use induction on `k`.
-/

namespace OMA.A094739_H2

/-- First coordinate of the rotation of `(a, b, c)` by the quaternion `s + t i + r j + q k`. -/
def F (s t r q a b c : ℤ) : ℤ :=
  (s ^ 2 + t ^ 2 - r ^ 2 - q ^ 2) * a + 2 * (t * r - s * q) * b + 2 * (t * q + s * r) * c

/-- Second coordinate. -/
def G (s t r q a b c : ℤ) : ℤ :=
  2 * (t * r + s * q) * a + (s ^ 2 - t ^ 2 + r ^ 2 - q ^ 2) * b + 2 * (r * q - s * t) * c

/-- Third coordinate. -/
def H (s t r q a b c : ℤ) : ℤ :=
  2 * (t * q - s * r) * a + 2 * (r * q + s * t) * b + (s ^ 2 - t ^ 2 - r ^ 2 + q ^ 2) * c

theorem rot_norm (s t r q a b c : ℤ) :
    F s t r q a b c ^ 2 + G s t r q a b c ^ 2 + H s t r q a b c ^ 2 =
      (s ^ 2 + t ^ 2 + r ^ 2 + q ^ 2) ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  unfold F G H
  ring

/-- Some quaternion of norm `p` gives a first coordinate not divisible by `p`. -/
theorem exists_quat (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (a b c : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    ∃ s t r q : ℤ, s ^ 2 + t ^ 2 + r ^ 2 + q ^ 2 = p ∧ ¬ (p : ℤ) ∣ F s t r q a b c := by
  obtain ⟨s, t, r, q, h4⟩ := Nat.sum_four_squares p
  have hN : (s : ℤ) ^ 2 + (t : ℤ) ^ 2 + (r : ℤ) ^ 2 + (q : ℤ) ^ 2 = p := by exact_mod_cast h4
  by_contra hall
  push Not at hall
  have d1 := hall s t r q hN
  have d2 := hall (-(t : ℤ)) s q (-(r : ℤ)) (by rw [← hN]; ring)
  have d3 := hall s r t q (by rw [← hN]; ring)
  have d4 := hall (-(r : ℤ)) s q (-(t : ℤ)) (by rw [← hN]; ring)
  have d5 := hall s q r t (by rw [← hN]; ring)
  have d6 := hall (-(q : ℤ)) s t (-(r : ℤ)) (by rw [← hN]; ring)
  have e1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 d1
  have e2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 d2
  have e3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 d3
  have e4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 d4
  have e5 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 d5
  have e6 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 d6
  simp only [F] at e1 e2 e3 e4 e5 e6
  push_cast at e1 e2 e3 e4 e5 e6
  have eN : (s : ZMod p) ^ 2 + (t : ZMod p) ^ 2 + (r : ZMod p) ^ 2 + (q : ZMod p) ^ 2 = 0 := by
    have h := congrArg (Nat.cast : ℕ → ZMod p) h4
    push_cast at h
    rw [h, ZMod.natCast_self]
  have ha' : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).1 h)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).1 h'
    have hle := Nat.le_of_dvd (by norm_num) hd
    have := hp.out.two_le
    omega
  have h2a : (2 : ZMod p) * a ≠ 0 := mul_ne_zero h2 ha'
  have m1 : (2 * a : ZMod p) * (s ^ 2 + t ^ 2 - r ^ 2 - q ^ 2) = 0 := by
    linear_combination e1 + e2
  have m3 : (2 * a : ZMod p) * (s ^ 2 + r ^ 2 - t ^ 2 - q ^ 2) = 0 := by
    linear_combination e3 + e4
  have m5 : (2 * a : ZMod p) * (s ^ 2 + q ^ 2 - r ^ 2 - t ^ 2) = 0 := by
    linear_combination e5 + e6
  have n1 := (mul_eq_zero.1 m1).resolve_left h2a
  have n3 := (mul_eq_zero.1 m3).resolve_left h2a
  have n5 := (mul_eq_zero.1 m5).resolve_left h2a
  have hs4 : (2 : ZMod p) * 2 * (s : ZMod p) ^ 2 = 0 := by
    linear_combination n1 + n3 + n5 + eN
  have hs : (s : ZMod p) = 0 := by
    have h22 : (2 : ZMod p) * 2 ≠ 0 := mul_ne_zero h2 h2
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 hs4).resolve_left h22)
  have hq2 : (2 : ZMod p) * (q : ZMod p) ^ 2 = 0 := by
    linear_combination (-1 : ZMod p) * n1 - n3 + 2 * (s : ZMod p) * hs
  have hq : (q : ZMod p) = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 hq2).resolve_left h2)
  have ht2 : (2 : ZMod p) * (t : ZMod p) ^ 2 = 0 := by
    linear_combination n1 - n5 + 2 * (q : ZMod p) * hq
  have ht : (t : ZMod p) = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 ht2).resolve_left h2)
  have hr2 : (r : ZMod p) ^ 2 = 0 := by
    linear_combination eN - (s : ZMod p) * hs - (t : ZMod p) * ht - (q : ZMod p) * hq
  have hr : (r : ZMod p) = 0 := pow_eq_zero_iff two_ne_zero |>.1 hr2
  obtain ⟨s1, rfl⟩ := (ZMod.natCast_eq_zero_iff s p).1 hs
  obtain ⟨t1, rfl⟩ := (ZMod.natCast_eq_zero_iff t p).1 ht
  obtain ⟨r1, rfl⟩ := (ZMod.natCast_eq_zero_iff r p).1 hr
  obtain ⟨q1, rfl⟩ := (ZMod.natCast_eq_zero_iff q p).1 hq
  have hp1 : p * (p * (s1 ^ 2 + t1 ^ 2 + r1 ^ 2 + q1 ^ 2)) = p * 1 := by
    rw [mul_one]; nth_rewrite 3 [← h4]; ring
  have hp1' := Nat.eq_of_mul_eq_mul_left hp.out.pos hp1
  exact hp.out.one_lt.ne' (Nat.eq_one_of_mul_eq_one_right hp1')

/-- If `p ∤ a`, then `p^2 (a^2 + b^2 + c^2)` is a sum of three squares with first term prime to `p`. -/
theorem lift_core (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a b c : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = (p : ℤ) ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2) ∧ ¬ (p : ℤ) ∣ u := by
  obtain ⟨s, t, r, q, hN, hF⟩ := exists_quat p hp2 a b c ha
  refine ⟨F s t r q a b c, G s t r q a b c, H s t r q a b c, ?_, hF⟩
  rw [rot_norm, hN]

/-- The same over `ℕ`, when `x, y, z` are not all divisible by `p`. -/
theorem lift_nat (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x y z : ℕ)
    (hn : ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z)) :
    ∃ u v w : ℕ, u ^ 2 + v ^ 2 + w ^ 2 = p ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) ∧
      ¬ (p ∣ u ∧ p ∣ v ∧ p ∣ w) := by
  have key : ∀ a b c : ℕ, ¬ p ∣ a →
      ∃ u v w : ℕ, u ^ 2 + v ^ 2 + w ^ 2 = p ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2) ∧ ¬ p ∣ u := by
    intro a b c ha
    have ha' : ¬ (p : ℤ) ∣ (a : ℤ) := by exact_mod_cast ha
    obtain ⟨u, v, w, huvw, hu⟩ := lift_core p hp2 a b c ha'
    refine ⟨u.natAbs, v.natAbs, w.natAbs, ?_, ?_⟩
    · have : ((u.natAbs ^ 2 + v.natAbs ^ 2 + w.natAbs ^ 2 : ℕ) : ℤ) =
          ((p ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2) : ℕ) : ℤ) := by
        push_cast
        rw [sq_abs, sq_abs, sq_abs, huvw]
      exact_mod_cast this
    · intro h
      exact hu (Int.natCast_dvd.2 h)
  by_cases hx : p ∣ x
  · by_cases hy : p ∣ y
    · have hz : ¬ p ∣ z := fun hz => hn ⟨hx, hy, hz⟩
      obtain ⟨u, v, w, h, hu⟩ := key z y x hz
      exact ⟨u, v, w, by rw [h]; ring, fun h' => hu h'.1⟩
    · obtain ⟨u, v, w, h, hu⟩ := key y x z hy
      exact ⟨u, v, w, by rw [h]; ring, fun h' => hu h'.1⟩
  · obtain ⟨u, v, w, h, hu⟩ := key x y z hx
    exact ⟨u, v, w, h, fun h' => hu h'.1⟩

theorem lift (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    ∀ k x y z : ℕ, 0 < k → x ^ 2 + y ^ 2 + z ^ 2 = k →
      ∃ u v w : ℕ, u ^ 2 + v ^ 2 + w ^ 2 = p ^ 2 * k ∧ ¬ (p ∣ u ∧ p ∣ v ∧ p ∣ w) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x y z hk hxyz
    by_cases hd : p ∣ x ∧ p ∣ y ∧ p ∣ z
    · obtain ⟨⟨x1, rfl⟩, ⟨y1, rfl⟩, ⟨z1, rfl⟩⟩ := hd
      have hp1 : 1 < p := hp.out.one_lt
      set k1 := x1 ^ 2 + y1 ^ 2 + z1 ^ 2 with hk1
      have hkk : k = p ^ 2 * k1 := by rw [← hxyz, hk1]; ring
      have hk1pos : 0 < k1 := by
        rcases Nat.eq_zero_or_pos k1 with h | h
        · rw [hkk, h] at hk; simp at hk
        · exact h
      have hlt : k1 < k := by
        rw [hkk]
        have : 1 < p ^ 2 := by nlinarith
        nlinarith
      obtain ⟨u, v, w, huvw, hn⟩ := ih k1 hlt x1 y1 z1 hk1pos rfl
      obtain ⟨u', v', w', h', hn'⟩ := lift_nat p hp2 u v w hn
      exact ⟨u', v', w', by rw [h', huvw, hkk], hn'⟩
    · obtain ⟨u, v, w, h, hn⟩ := lift_nat p hp2 x y z hd
      exact ⟨u, v, w, by rw [h, hxyz], hn⟩

end OMA.A094739_H2

theorem OMA.solution : OMA.R_oeis_a094739_R1.H2 := by
  intro p k x y z hp hp2 hk hxyz
  have : Fact p.Prime := ⟨hp⟩
  exact OMA.A094739_H2.lift p hp2 k x y z hk hxyz
