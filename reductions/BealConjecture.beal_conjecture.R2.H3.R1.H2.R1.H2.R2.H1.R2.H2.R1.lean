import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2_H1_R2
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H2.R2.H1.R2.H2.R1 of step BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H2.R2.H1.R2.H2
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Reduces the second repaired Poonen R2 system (x + y = 25*a^3, x^4 - x^3*y + x^2*y^2 - x*y^3 + y^4 = 5*b^3,
-- gcd(|x|, |y|) = 1 -> x * y * (x + y) = 0):
-- normalizes 0 < a : N via negation symmetry (x, y, a, b) |-> (-x, -y, -a, b), proves 0 < b : N via
-- the exact sum-of-squares identity 4*Q(x,y) = (2*x^2 - x*y)^2 + (x*y - 2*y^2)^2 + 2*(x*y)^2,
-- normalizes y < x (hence 0 < x and -x < y < x), proves (5 : Z) | x + y, not (5 : Z) | x,
-- not (5 : Z) | y, not 5 | b (since not 25 | Q), exact 25-adic congruence ((b : Z)^3 - x^4) % 25 = 0,
-- b % 2 = 1, b % 5 = 1, b % 10 = 1, 11 <= b (eliminating b = 1 via |x*y| <= 3 vs x + y >= 25),
-- full pairwise coprimality, the cyclotomic prime-divisor theorem (forall p prime, p | b -> p % 5 = 1),
-- and splits the exact 3-adic dichotomy on a:
--   H1: 3 | a (forcing b % 30 = 1 and 31 <= b).
--   H2: not 3 | a (forcing b % 30 = 11 and 11 <= b).

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2_H1_R2_H2_R1

private theorem equal_or_split {q p : ℕ} [Fact q.Prime] (hp : p.Prime)
    {x y : ZMod q} (hy : y ≠ 0) (he : x ^ p = y ^ p) : x = y ∨ p ∣ q - 1 := by
  have hx : x ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at he
    exact pow_ne_zero _ hy he.symm
  have h1 : (x / y) ^ p = 1 := by
    rw [div_pow, he, div_self (pow_ne_zero _ hy)]
  rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one h1) with h | h
  · left
    have hh := pow_orderOf_eq_one (x / y)
    rw [h, pow_one] at hh
    exact (div_eq_one_iff_eq hy).mp hh
  · right
    simpa [h] using ZMod.orderOf_dvd_card_sub_one (div_ne_zero hx hy)

private theorem zmod2_phi : ∀ X Y : ZMod 2, ¬ (X = 0 ∧ Y = 0) →
    X ^ 4 - X ^ 3 * Y + X ^ 2 * Y ^ 2 - X * Y ^ 3 + Y ^ 4 = 1 := by decide

private theorem zmod5_pow4_one : ∀ X : ZMod 5, X ≠ 0 → X ^ 4 = 1 := by decide

private theorem zmod5_cube_one : ∀ B : ZMod 5, B ^ 3 = 1 → B = 1 := by decide

private theorem zmod9_h2_dvd3 : ∀ X B : ZMod 9, (3 : ZMod 9) * X ≠ 0 →
    X ^ 4 - X ^ 3 * (-X) + X ^ 2 * (-X) ^ 2 - X * (-X) ^ 3 + (-X) ^ 4 = 5 * B ^ 3 →
    B.val % 3 = 1 := by decide

private theorem zmod9_h2_ndvd3 : ∀ s X B : ZMod 9, (s = 2 ∨ s = 7) →
    X ^ 4 - X ^ 3 * (s - X) + X ^ 2 * (s - X) ^ 2 - X * (s - X) ^ 3 + (s - X) ^ 4 = 5 * B ^ 3 →
    B.val % 3 = 2 := by decide

private theorem not_dvd3_25cube_mod9 {a : ℕ} (ha : a % 3 ≠ 0) :
    (25 * a ^ 3) % 9 = 7 ∨ (25 * a ^ 3) % 9 = 2 := by
  have h9 : a % 9 = 1 ∨ a % 9 = 2 ∨ a % 9 = 4 ∨ a % 9 = 5 ∨ a % 9 = 7 ∨ a % 9 = 8 := by omega
  rcases h9 with h | h | h | h | h | h
  · left; rw [Nat.mul_mod, Nat.pow_mod, h]
  · right; rw [Nat.mul_mod, Nat.pow_mod, h]
  · left; rw [Nat.mul_mod, Nat.pow_mod, h]
  · right; rw [Nat.mul_mod, Nat.pow_mod, h]
  · left; rw [Nat.mul_mod, Nat.pow_mod, h]
  · right; rw [Nat.mul_mod, Nat.pow_mod, h]

private theorem zmod_eq_of_mod {m n r : ℕ} (h : n % m = r) :
    (n : ZMod m) = (r : ZMod m) := by
  rw [← ZMod.natCast_mod n m, h]

private theorem pos_b_of_5phi_eq {x y b : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hphi : x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4 = 5 * b ^ 3) : 0 < b := by
  have hsos : 4 * (5 * b ^ 3) =
      (2 * x ^ 2 - x * y) ^ 2 + (x * y - 2 * y ^ 2) ^ 2 + 2 * (x * y) ^ 2 := by
    rw [← hphi]; ring
  have hsq1 : 0 ≤ (2 * x ^ 2 - x * y) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (x * y - 2 * y ^ 2) ^ 2 := sq_nonneg _
  have hxypos : 0 < (x * y) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hx hy)
  have hb3pos : 0 < b ^ 3 := by omega
  by_contra hle
  have hb0 : b ≤ 0 := by omega
  have hb3le : b ^ 3 ≤ 0 := by
    rw [pow_succ]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) hb0
  omega

private theorem prime_dvd_b_mod5 {x y : ℤ} {a b p : ℕ} (hp : p.Prime) (hpb : p ∣ b)
    (hpne5 : p ≠ 5) (hpy : ¬ p ∣ y.natAbs) (hpa : ¬ p ∣ a)
    (hsum : x + y = 25 * (a : ℤ) ^ 3)
    (hphi : x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4 = 5 * (b : ℤ) ^ 3) :
    p % 5 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpow5 : x ^ 5 + y ^ 5 = 125 * (a : ℤ) ^ 3 * (b : ℤ) ^ 3 := by
    calc x ^ 5 + y ^ 5 = (x + y) * (x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4) := by ring
      _ = 25 * (a : ℤ) ^ 3 * (5 * (b : ℤ) ^ 3) := by rw [hsum, hphi]
      _ = 125 * (a : ℤ) ^ 3 * (b : ℤ) ^ 3 := by ring
  have hbZ : (b : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff b p).mpr hpb
  have hpowZ : (x : ZMod p) ^ 5 = (-(y : ZMod p)) ^ 5 := by
    have hcast := congrArg (fun t : ℤ => (t : ZMod p)) hpow5
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, hbZ,
      zero_pow (by decide : 3 ≠ 0), mul_zero] at hcast
    have hneg5 : (-(y : ZMod p)) ^ 5 = -((y : ZMod p) ^ 5) := by ring
    rw [hneg5]
    exact eq_neg_of_add_eq_zero_left hcast
  have hyZ : -(y : ZMod p) ≠ 0 := by
    intro h
    have hy0 : (y : ZMod p) = 0 := neg_eq_zero.mp h
    have hpyZ : ((p : ℕ) : ℤ) ∣ y := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy0
    exact hpy (Int.natCast_dvd.mp hpyZ)
  rcases equal_or_split Nat.prime_five hyZ hpowZ with heqZ | h5p
  · exfalso
    have hsumZ : ((x + y : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_add, heqZ, neg_add_cancel]
    rw [hsum] at hsumZ
    have h25a3Z : ((25 * a ^ 3 : ℕ) : ZMod p) = 0 := by
      simpa only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hsumZ
    have hp25a3 : p ∣ 25 * a ^ 3 := (ZMod.natCast_eq_zero_iff (25 * a ^ 3) p).mp h25a3Z
    have hpa3 : p ∣ a ^ 3 := by
      rcases hp.dvd_mul.mp hp25a3 with hp25 | hpa3
      · exfalso
        have hp52 : p ∣ 5 ^ 2 := by rw [show (25 : ℕ) = 5 ^ 2 by decide] at hp25; exact hp25
        exact hpne5 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp (hp.dvd_of_dvd_pow hp52))
      · exact hpa3
    exact hpa (hp.dvd_of_dvd_pow hpa3)
  · obtain ⟨k, hk⟩ := h5p
    have hp2 := hp.two_le
    omega

private theorem not_dvd5_u_h2 {u v : ℤ} (huv : u.natAbs.Coprime v.natAbs)
    (h5sum : (5 : ℤ) ∣ u + v) : ¬ (5 : ℤ) ∣ u := by
  intro h5u'
  have h5uZ : ((5 : ℕ) : ℤ) ∣ u := h5u'
  have h5vZ : ((5 : ℕ) : ℤ) ∣ v := by
    have : v = (u + v) - u := by ring
    rw [this]
    exact dvd_sub h5sum h5uZ
  have h5g : 5 ∣ u.natAbs.gcd v.natAbs :=
    Nat.dvd_gcd (Int.natCast_dvd.mp h5uZ) (Int.natCast_dvd.mp h5vZ)
  rw [huv.gcd_eq_one] at h5g
  exact (by decide : ¬ 5 ∣ 1) h5g

private theorem cong25_h2 {u v : ℤ} {a b : ℕ}
    (hsum : u + v = 25 * (a : ℤ) ^ 3)
    (hphi : u ^ 4 - u ^ 3 * v + u ^ 2 * v ^ 2 - u * v ^ 3 + v ^ 4 = 5 * (b : ℤ) ^ 3) :
    ((b : ℤ) ^ 3 - u ^ 4) % 25 = 0 := by
  set m : ℤ := (a : ℤ) ^ 3
  have hv_eq : v = 25 * m - u := eq_sub_of_add_eq' hsum
  have h5mul : 5 * (b : ℤ) ^ 3 =
      5 * (u ^ 4 + 25 * (3125 * m ^ 4 - 625 * m ^ 3 * u + 50 * m ^ 2 * u ^ 2 - 2 * m * u ^ 3)) := by
    rw [← hphi, hv_eq]
    ring
  have hcancel : (b : ℤ) ^ 3 =
      u ^ 4 + 25 * (3125 * m ^ 4 - 625 * m ^ 3 * u + 50 * m ^ 2 * u ^ 2 - 2 * m * u ^ 3) :=
    mul_left_cancel₀ (by decide : (5 : ℤ) ≠ 0) h5mul
  omega

private theorem b_mod5_h2 {u : ℤ} {b : ℕ} (h5u : ¬ (5 : ℤ) ∣ u)
    (h25cong : ((b : ℤ) ^ 3 - u ^ 4) % 25 = 0) : b % 5 = 1 := by
  have huZ_ne : (u : ZMod 5) ≠ 0 := by
    intro h0
    exact h5u ((ZMod.intCast_zmod_eq_zero_iff_dvd u 5).mp h0)
  have hu4 : (u : ZMod 5) ^ 4 = 1 := zmod5_pow4_one (u : ZMod 5) huZ_ne
  have h5div : ((5 : ℕ) : ℤ) ∣ (b : ℤ) ^ 3 - u ^ 4 := ⟨((b : ℤ) ^ 3 - u ^ 4) / 5, by omega⟩
  have hZ0 : (((b : ℤ) ^ 3 - u ^ 4 : ℤ) : ZMod 5) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h5div
  have hb3Z : (b : ZMod 5) ^ 3 = 1 := by
    simp only [Int.cast_sub, Int.cast_pow, Int.cast_natCast] at hZ0
    rw [hu4] at hZ0
    exact sub_eq_zero.mp hZ0
  have hb1Z : (b : ZMod 5) = 1 := zmod5_cube_one (b : ZMod 5) hb3Z
  have hval := congrArg ZMod.val hb1Z
  rw [ZMod.val_natCast] at hval
  exact hval

private theorem b_odd_h2 {u v : ℤ} {b : ℕ} (huv : u.natAbs.Coprime v.natAbs)
    (hphi : u ^ 4 - u ^ 3 * v + u ^ 2 * v ^ 2 - u * v ^ 3 + v ^ 4 = 5 * (b : ℤ) ^ 3) :
    b % 2 = 1 := by
  have hnot2 : ¬ ((u : ZMod 2) = 0 ∧ (v : ZMod 2) = 0) := by
    rintro ⟨hu0, hv0⟩
    have h2u : 2 ∣ u.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd u 2).mp hu0)
    have h2v : 2 ∣ v.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd v 2).mp hv0)
    have h2g : 2 ∣ u.natAbs.gcd v.natAbs := Nat.dvd_gcd h2u h2v
    rw [huv.gcd_eq_one] at h2g
    exact (by decide : ¬ 2 ∣ 1) h2g
  have hphi2 := zmod2_phi (u : ZMod 2) (v : ZMod 2) hnot2
  have hcast := congrArg (fun t : ℤ => (t : ZMod 2)) hphi
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    Int.cast_ofNat] at hcast
  rw [hphi2] at hcast
  by_contra hbe
  have hb0' : b % 2 = 0 := by omega
  have hbZ0 : (b : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff b 2).mpr (Nat.dvd_of_mod_eq_zero hb0')
  rw [hbZ0, zero_pow (by decide : 3 ≠ 0), mul_zero] at hcast
  exact (by decide : (1 : ZMod 2) ≠ 0) hcast

private theorem b_ne_one_h2 {u v : ℤ} {a : ℕ} (hapos : 0 < a) (hupos : 0 < u) (hvne : v ≠ 0)
    (hsum : u + v = 25 * (a : ℤ) ^ 3)
    (hphi : u ^ 4 - u ^ 3 * v + u ^ 2 * v ^ 2 - u * v ^ 3 + v ^ 4 = 5 * ((1 : ℕ) : ℤ) ^ 3) :
    False := by
  have hsos : 4 * (5 : ℤ) =
      (2 * u ^ 2 - u * v) ^ 2 + (u * v - 2 * v ^ 2) ^ 2 + 2 * (u * v) ^ 2 := by
    calc 4 * (5 : ℤ) = 4 * (5 * ((1 : ℕ) : ℤ) ^ 3) := by ring
      _ = 4 * (u ^ 4 - u ^ 3 * v + u ^ 2 * v ^ 2 - u * v ^ 3 + v ^ 4) := by rw [← hphi]
      _ = (2 * u ^ 2 - u * v) ^ 2 + (u * v - 2 * v ^ 2) ^ 2 + 2 * (u * v) ^ 2 := by ring
  have hsq1 : 0 ≤ (2 * u ^ 2 - u * v) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (u * v - 2 * v ^ 2) ^ 2 := sq_nonneg _
  have huvsq : (u * v) ^ 2 ≤ 10 := by omega
  have huvabs : (u * v).natAbs ≤ 3 := by
    by_contra hgt
    have h4 : 4 ≤ (u * v).natAbs := by omega
    have h16N : 16 ≤ (u * v).natAbs ^ 2 := by
      calc 16 = 4 ^ 2 := by decide
        _ ≤ (u * v).natAbs ^ 2 := Nat.pow_le_pow_left h4 2
    have h16 : (16 : ℤ) ≤ (u * v) ^ 2 := by
      rw [← Int.natAbs_sq (u * v)]
      exact_mod_cast h16N
    omega
  rw [Int.natAbs_mul] at huvabs
  have hposu : 0 < u.natAbs := by omega
  have hposv : 0 < v.natAbs := by omega
  have hu_le : u.natAbs ≤ 3 := le_trans (Nat.le_mul_of_pos_right u.natAbs hposv) huvabs
  have hv_le : v.natAbs ≤ 3 := le_trans (Nat.le_mul_of_pos_left v.natAbs hposu) huvabs
  have ha3pos : (0 : ℤ) < (a : ℤ) ^ 3 := by
    have : (0 : ℤ) < (a : ℤ) := by exact_mod_cast hapos
    positivity
  omega

private theorem coprime_u_b_h2 {u v : ℤ} {b : ℕ} (huv : u.natAbs.Coprime v.natAbs)
    (hphi : u ^ 4 - u ^ 3 * v + u ^ 2 * v ^ 2 - u * v ^ 3 + v ^ 4 = 5 * (b : ℤ) ^ 3) :
    u.natAbs.Coprime b := by
  refine Nat.coprime_of_dvd ?_
  intro p hp hpu hpb
  have hpuZ : (p : ℤ) ∣ u := Int.natCast_dvd.mpr hpu
  have hp5b3Z : (p : ℤ) ∣ 5 * (b : ℤ) ^ 3 :=
    dvd_mul_of_dvd_right (dvd_pow (Int.natCast_dvd_natCast.mpr hpb) (by decide : 3 ≠ 0)) 5
  have hpv4 : (p : ℤ) ∣ v ^ 4 := by
    have hid : v ^ 4 = 5 * (b : ℤ) ^ 3 - u * (u ^ 3 - u ^ 2 * v + u * v ^ 2 - v ^ 3) := by
      rw [← hphi]; ring
    rw [hid]
    exact dvd_sub hp5b3Z (dvd_mul_of_dvd_left hpuZ _)
  have hpv4N : p ∣ v.natAbs ^ 4 := by
    simpa only [Int.natAbs_pow] using Int.natCast_dvd.mp hpv4
  have hpv : p ∣ v.natAbs := hp.dvd_of_dvd_pow hpv4N
  have hpg : p ∣ u.natAbs.gcd v.natAbs := Nat.dvd_gcd hpu hpv
  rw [huv.gcd_eq_one] at hpg
  exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)

private theorem coprime_a_b_h2 {u v : ℤ} {a b : ℕ} (h5b : ¬ 5 ∣ b) (hub : u.natAbs.Coprime b)
    (hsum : u + v = 25 * (a : ℤ) ^ 3)
    (hphi : u ^ 4 - u ^ 3 * v + u ^ 2 * v ^ 2 - u * v ^ 3 + v ^ 4 = 5 * (b : ℤ) ^ 3) :
    a.Coprime b := by
  refine Nat.coprime_of_dvd ?_
  intro p hp hpa hpb
  have hpne5 : p ≠ 5 := by
    rintro rfl
    exact h5b hpb
  have hpsum : (p : ℤ) ∣ u + v := by
    rw [hsum]
    exact dvd_mul_of_dvd_right (dvd_pow (Int.natCast_dvd_natCast.mpr hpa) (by decide : 3 ≠ 0)) 25
  have hp5b3Z : (p : ℤ) ∣ 5 * (b : ℤ) ^ 3 :=
    dvd_mul_of_dvd_right (dvd_pow (Int.natCast_dvd_natCast.mpr hpb) (by decide : 3 ≠ 0)) 5
  have hp5u4 : (p : ℤ) ∣ 5 * u ^ 4 := by
    obtain ⟨k, hk⟩ := hpsum
    have hv_eq : v = (p : ℤ) * k - u := eq_sub_of_add_eq' hk
    have hid : 5 * u ^ 4 = 5 * (b : ℤ) ^ 3 - (p : ℤ) * k *
        ((p : ℤ) ^ 3 * k ^ 3 - 5 * (p : ℤ) ^ 2 * k ^ 2 * u + 10 * (p : ℤ) * k * u ^ 2 - 10 * u ^ 3) := by
      rw [← hphi, hv_eq]
      ring
    rw [hid]
    exact dvd_sub hp5b3Z (dvd_mul_of_dvd_left (dvd_mul_right (p : ℤ) k) _)
  have hp5u4N : p ∣ 5 * u.natAbs ^ 4 := by
    have h1 := Int.natCast_dvd.mp hp5u4
    simpa only [Int.natAbs_mul, Int.natAbs_pow, show (5 : ℤ).natAbs = 5 by decide] using h1
  have hpu4N : p ∣ u.natAbs ^ 4 :=
    (hp.dvd_mul.mp hp5u4N).resolve_left
      (fun h => hpne5 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp h))
  have hpu : p ∣ u.natAbs := hp.dvd_of_dvd_pow hpu4N
  have hpg : p ∣ u.natAbs.gcd b := Nat.dvd_gcd hpu hpb
  rw [hub.gcd_eq_one] at hpg
  exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)

private theorem b_mod3_dvd3_h2 {u v : ℤ} {a b : ℕ} (huv : u.natAbs.Coprime v.natAbs)
    (ha3 : 3 ∣ a) (hsum : u + v = 25 * (a : ℤ) ^ 3)
    (hphi : u ^ 4 - u ^ 3 * v + u ^ 2 * v ^ 2 - u * v ^ 3 + v ^ 4 = 5 * (b : ℤ) ^ 3) :
    b % 3 = 1 := by
  have h3u_ne : (3 : ZMod 9) * (u : ZMod 9) ≠ 0 := by
    intro h0
    have h93u : (9 : ℤ) ∣ 3 * u :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (3 * u) 9).mp
        (by simpa only [Int.cast_mul, Int.cast_ofNat] using h0)
    obtain ⟨k, hk⟩ := h93u
    have h3uZ : ((3 : ℕ) : ℤ) ∣ u := ⟨k, by omega⟩
    have h3uN : 3 ∣ u.natAbs := Int.natCast_dvd.mp h3uZ
    have h3sum : (3 : ℤ) ∣ u + v := by
      rw [hsum]
      exact dvd_mul_of_dvd_right (dvd_pow (Int.natCast_dvd_natCast.mpr ha3) (by decide : 3 ≠ 0)) 25
    have h3vZ : ((3 : ℕ) : ℤ) ∣ v := by
      have : v = (u + v) - u := by ring
      rw [this]
      exact dvd_sub h3sum h3uZ
    have h3vN : 3 ∣ v.natAbs := Int.natCast_dvd.mp h3vZ
    have h3g : 3 ∣ u.natAbs.gcd v.natAbs := Nat.dvd_gcd h3uN h3vN
    rw [huv.gcd_eq_one] at h3g
    exact (by decide : ¬ 3 ∣ 1) h3g
  have hv9 : (v : ZMod 9) = -(u : ZMod 9) := by
    have h9sum : ((9 : ℕ) : ℤ) ∣ u + v := by
      rw [hsum]
      have h27 : 27 ∣ a ^ 3 := by
        rw [show (27 : ℕ) = 3 ^ 3 by decide]
        exact pow_dvd_pow_of_dvd ha3 3
      have h9N : 9 ∣ 25 * a ^ 3 := dvd_mul_of_dvd_right (dvd_trans (by decide : 9 ∣ 27) h27) 25
      exact_mod_cast h9N
    have hsumZ : ((u + v : ℤ) : ZMod 9) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr h9sum
    rw [Int.cast_add] at hsumZ
    exact eq_neg_of_add_eq_zero_right hsumZ
  have hphi9 : (u : ZMod 9) ^ 4 - (u : ZMod 9) ^ 3 * (-(u : ZMod 9)) +
      (u : ZMod 9) ^ 2 * (-(u : ZMod 9)) ^ 2 - (u : ZMod 9) * (-(u : ZMod 9)) ^ 3 +
      (-(u : ZMod 9)) ^ 4 = 5 * (b : ZMod 9) ^ 3 := by
    have hcast := congrArg (fun t : ℤ => (t : ZMod 9)) hphi
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Int.cast_ofNat] at hcast
    rw [hv9] at hcast
    exact hcast
  have hval := zmod9_h2_dvd3 (u : ZMod 9) (b : ZMod 9) h3u_ne hphi9
  rw [ZMod.val_natCast] at hval
  omega

private theorem b_mod3_ndvd3_h2 {u v : ℤ} {a b : ℕ} (ha3 : ¬ 3 ∣ a)
    (hsum : u + v = 25 * (a : ℤ) ^ 3)
    (hphi : u ^ 4 - u ^ 3 * v + u ^ 2 * v ^ 2 - u * v ^ 3 + v ^ 4 = 5 * (b : ℤ) ^ 3) :
    b % 3 = 2 := by
  have ha3ne : a % 3 ≠ 0 := fun h => ha3 (Nat.dvd_of_mod_eq_zero h)
  have hs9 : ((25 * a ^ 3 : ℕ) : ZMod 9) = 2 ∨ ((25 * a ^ 3 : ℕ) : ZMod 9) = 7 := by
    rcases not_dvd3_25cube_mod9 ha3ne with h7' | h2'
    · right; simpa only [Nat.cast_ofNat] using zmod_eq_of_mod h7'
    · left; simpa only [Nat.cast_ofNat] using zmod_eq_of_mod h2'
  have hv9 : (v : ZMod 9) = ((25 * a ^ 3 : ℕ) : ZMod 9) - (u : ZMod 9) := by
    have hcast := congrArg (fun t : ℤ => (t : ZMod 9)) hsum
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat] at hcast
    have : (u : ZMod 9) + (v : ZMod 9) = ((25 * a ^ 3 : ℕ) : ZMod 9) := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    exact eq_sub_of_add_eq' this
  have hphi9 : (u : ZMod 9) ^ 4 - (u : ZMod 9) ^ 3 * (((25 * a ^ 3 : ℕ) : ZMod 9) - (u : ZMod 9)) +
      (u : ZMod 9) ^ 2 * (((25 * a ^ 3 : ℕ) : ZMod 9) - (u : ZMod 9)) ^ 2 -
      (u : ZMod 9) * (((25 * a ^ 3 : ℕ) : ZMod 9) - (u : ZMod 9)) ^ 3 +
      (((25 * a ^ 3 : ℕ) : ZMod 9) - (u : ZMod 9)) ^ 4 = 5 * (b : ZMod 9) ^ 3 := by
    have hcast := congrArg (fun t : ℤ => (t : ZMod 9)) hphi
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Int.cast_ofNat] at hcast
    rw [hv9] at hcast
    exact hcast
  have hval := zmod9_h2_ndvd3 ((25 * a ^ 3 : ℕ) : ZMod 9) (u : ZMod 9) (b : ZMod 9) hs9 hphi9
  rw [ZMod.val_natCast] at hval
  omega

def H1 : Prop :=
  ∀ (x y : ℤ) (a b : ℕ), 0 < x → y < x → -x < y → y ≠ 0 →
    0 < a → 3 ∣ a → 31 ≤ b → ¬ 5 ∣ b → b % 30 = 1 →
    (5 : ℤ) ∣ x + y → ¬ (5 : ℤ) ∣ x → ¬ (5 : ℤ) ∣ y →
    ((b : ℤ) ^ 3 - x ^ 4) % 25 = 0 →
    x.natAbs.Coprime y.natAbs → a.Coprime b → x.natAbs.Coprime b → y.natAbs.Coprime b →
    (∀ p : ℕ, p.Prime → p ∣ b → p % 5 = 1) →
    x + y = 25 * (a : ℤ) ^ 3 →
    x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4 ≠ 5 * (b : ℤ) ^ 3

def H2 : Prop :=
  ∀ (x y : ℤ) (a b : ℕ), 0 < x → y < x → -x < y → y ≠ 0 →
    0 < a → ¬ 3 ∣ a → 11 ≤ b → ¬ 5 ∣ b → b % 30 = 11 →
    (5 : ℤ) ∣ x + y → ¬ (5 : ℤ) ∣ x → ¬ (5 : ℤ) ∣ y →
    ((b : ℤ) ^ 3 - x ^ 4) % 25 = 0 →
    x.natAbs.Coprime y.natAbs → a.Coprime b → x.natAbs.Coprime b → y.natAbs.Coprime b →
    (∀ p : ℕ, p.Prime → p ∣ b → p % 5 = 1) →
    x + y = 25 * (a : ℤ) ^ 3 →
    x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4 ≠ 5 * (b : ℤ) ^ 3

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2_H1_R2.H2 := by
  intro h1 h2 x0 y0 a0 b0 hcop0 hsum0 hphi0
  by_contra hnz
  have hx0 : x0 ≠ 0 := fun h => hnz (by rw [h]; ring)
  have hy0 : y0 ≠ 0 := fun h => hnz (by rw [h]; ring)
  have hxy0 : x0 + y0 ≠ 0 := fun h => hnz (by rw [h]; ring)
  have ha0_ne : a0 ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 3 ≠ 0), mul_zero] at hsum0
    exact hxy0 hsum0
  have hcore_pos_a : ∀ (x y : ℤ) (a : ℕ), x ≠ 0 → y ≠ 0 → 0 < a →
      x.natAbs.Coprime y.natAbs → x + y = 25 * (a : ℤ) ^ 3 →
      x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4 = 5 * b0 ^ 3 → False := by
    intro x y a hx hy hapos hxy hsum hphi
    have hbposZ : 0 < b0 := pos_b_of_5phi_eq hx hy hphi
    set b : ℕ := b0.toNat
    have hb_eq : (b : ℤ) = b0 := Int.toNat_of_nonneg (le_of_lt hbposZ)
    rw [← hb_eq] at hphi
    have hcore_ord : ∀ (u v : ℤ), 0 < u → v < u → -u < v → v ≠ 0 →
        u.natAbs.Coprime v.natAbs → u + v = 25 * (a : ℤ) ^ 3 →
        u ^ 4 - u ^ 3 * v + u ^ 2 * v ^ 2 - u * v ^ 3 + v ^ 4 = 5 * (b : ℤ) ^ 3 → False := by
      intro u v hupos hvlt hnegv hvne huv hsum_uv hphi_uv
      have h5sum : (5 : ℤ) ∣ u + v := ⟨5 * (a : ℤ) ^ 3, by rw [hsum_uv]; ring⟩
      have h5u : ¬ (5 : ℤ) ∣ u := not_dvd5_u_h2 huv h5sum
      have h5v : ¬ (5 : ℤ) ∣ v := not_dvd5_u_h2 huv.symm (by rw [add_comm]; exact h5sum)
      have h25cong : ((b : ℤ) ^ 3 - u ^ 4) % 25 = 0 := cong25_h2 hsum_uv hphi_uv
      have hb_mod5 : b % 5 = 1 := b_mod5_h2 h5u h25cong
      have h5b : ¬ 5 ∣ b := fun h => by
        have := Nat.mod_eq_zero_of_dvd h
        omega
      have hb_odd : b % 2 = 1 := b_odd_h2 huv hphi_uv
      have hbne1 : b ≠ 1 := by
        intro hb1
        rw [hb1] at hphi_uv
        exact b_ne_one_h2 hapos hupos hvne hsum_uv hphi_uv
      have hb11 : 11 ≤ b := by omega
      have hub : u.natAbs.Coprime b := coprime_u_b_h2 huv hphi_uv
      have hvb : v.natAbs.Coprime b := coprime_u_b_h2 huv.symm (by rw [← hphi_uv]; ring)
      have hab : a.Coprime b := coprime_a_b_h2 h5b hub hsum_uv hphi_uv
      have hp5 : ∀ p : ℕ, p.Prime → p ∣ b → p % 5 = 1 := by
        intro p hp hpb
        have hpne5 : p ≠ 5 := by
          rintro rfl
          exact h5b hpb
        have hpv : ¬ p ∣ v.natAbs := fun h =>
          hp.ne_one (Nat.eq_one_of_dvd_one (hvb.gcd_eq_one ▸ Nat.dvd_gcd h hpb))
        have hpa : ¬ p ∣ a := fun h =>
          hp.ne_one (Nat.eq_one_of_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd h hpb))
        exact prime_dvd_b_mod5 hp hpb hpne5 hpv hpa hsum_uv hphi_uv
      by_cases ha3 : 3 ∣ a
      · have hb3 : b % 3 = 1 := b_mod3_dvd3_h2 huv ha3 hsum_uv hphi_uv
        have hb30 : b % 30 = 1 := by omega
        have hb31 : 31 ≤ b := by omega
        exact h1 u v a b hupos hvlt hnegv hvne hapos ha3 hb31 h5b hb30 h5sum h5u h5v h25cong
          huv hab hub hvb hp5 hsum_uv hphi_uv
      · have hb3 : b % 3 = 2 := b_mod3_ndvd3_h2 ha3 hsum_uv hphi_uv
        have hb30 : b % 30 = 11 := by omega
        exact h2 u v a b hupos hvlt hnegv hvne hapos ha3 hb11 h5b hb30 h5sum h5u h5v h25cong
          huv hab hub hvb hp5 hsum_uv hphi_uv
    have ha3pos : (0 : ℤ) < (a : ℤ) ^ 3 := by
      have : (0 : ℤ) < (a : ℤ) := by exact_mod_cast hapos
      positivity
    rcases lt_trichotomy y x with hlt | heq_yx | hgt
    · exact hcore_ord x y (by omega) hlt (by omega) hy hxy hsum hphi
    · subst heq_yx
      have hx1 : y.natAbs = 1 := by simpa using hxy
      omega
    · exact hcore_ord y x (by omega) hgt (by omega) hx hxy.symm
        (by rw [add_comm]; exact hsum)
        (by rw [← hphi]; ring)
  rcases lt_or_gt_of_ne ha0_ne with haneg | hapos
  · have hpos : 0 < (-a0).toNat := by omega
    have hcast : (((-a0).toNat : ℕ) : ℤ) = -a0 := Int.toNat_of_nonneg (by omega)
    apply hcore_pos_a (-x0) (-y0) (-a0).toNat (by omega) (by omega) hpos
    · simpa only [Int.natAbs_neg] using hcop0
    · rw [hcast]; linear_combination -hsum0
    · linear_combination hphi0
  · have hpos : 0 < a0.toNat := by omega
    have hcast : ((a0.toNat : ℕ) : ℤ) = a0 := Int.toNat_of_nonneg (by omega)
    apply hcore_pos_a x0 y0 a0.toNat hx0 hy0 hpos hcop0
    · rw [hcast]; exact hsum0
    · exact hphi0

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2_H1_R2_H2_R1
