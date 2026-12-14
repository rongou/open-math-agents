import OMAReductions.R_OeisA1146_conjecture_R2_H2_R1
import Mathlib

-- Reduction OeisA1146.conjecture.R2.H2.R1.H2.R1 of step OeisA1146.conjecture.R2.H2.R1.H2
-- Credit: @Ho2ru

/-!
At t = 7 and t = 8, factor the predecessor using the explicit Fermat factorization.
Every eligible proper divisor has a checked modular witness against the order
condition modulo k²+1. The remaining t ≥ 9 split is by the presence of an odd prime
in either of the two other orders. The odd prime cannot be 3 because k ≡ 1 mod 3.
-/

namespace FermatCertificates

private theorem folded_pow (m b : ℕ) (digits : List Bool) (e r : ℕ)
    (hr : (b : ZMod m) ^ e = (r : ZMod m)) :
    let step (s : ℕ × ℕ) (d : Bool) :=
      (s.1 * 2 + d.toNat, (s.2 ^ 2 * (if d then b else 1)) % m)
    let result := digits.foldl step (e, r)
    (b : ZMod m) ^ result.1 = (result.2 : ZMod m) := by
  induction digits generalizing e r with
  | nil => exact hr
  | cons d ds ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [pow_add, pow_mul, hr, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow]
    cases d <;> simp

theorem pow_eq_of_bits (m b k r : ℕ) (digits : List Bool)
    (hk : digits.foldl (fun e d => e * 2 + d.toNat) 0 = k)
    (hr : digits.foldl (fun x d => (x ^ 2 * (if d then b else 1)) % m) 1 = r) :
    (b : ZMod m) ^ k = (r : ZMod m) := by
  have parts (e x : ℕ) :
      digits.foldl (fun (s : ℕ × ℕ) d =>
        (s.1 * 2 + d.toNat, (s.2 ^ 2 * (if d then b else 1)) % m)) (e, x) =
      (digits.foldl (fun e d => e * 2 + d.toNat) e,
       digits.foldl (fun x d => (x ^ 2 * (if d then b else 1)) % m) x) := by
    clear hk hr
    induction digits generalizing e x with
    | nil => rfl
    | cons d ds ih =>
      simp only [List.foldl_cons]
      exact ih _ _
  have proved := folded_pow m b digits 0 1 (by simp)
  dsimp only at proved
  rw [parts, hk, hr] at proved
  exact proved

end FermatCertificates

/- Lucas certificates for the prime factors needed at t = 7 and t = 8. -/

namespace FermatCertificates

private theorem prime_dvd_power_eq {p q e : ℕ} (hq : q.Prime) (hp : p.Prime)
    (h : q ∣ p ^ e) : q = p :=
  (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)

theorem prime_2 : Nat.Prime 2 := by norm_num
theorem prime_3 : Nat.Prime 3 := by norm_num
theorem prime_5 : Nat.Prime 5 := by norm_num
theorem prime_7 : Nat.Prime 7 := by norm_num
theorem prime_11 : Nat.Prime 11 := by norm_num
theorem prime_17 : Nat.Prime 17 := by norm_num
theorem prime_47 : Nat.Prime 47 := by norm_num
theorem prime_71 : Nat.Prime 71 := by norm_num
theorem prime_139 : Nat.Prime 139 := by norm_num
theorem prime_181 : Nat.Prime 181 := by norm_num
theorem prime_257 : Nat.Prime 257 := by norm_num
theorem prime_347 : Nat.Prime 347 := by norm_num
theorem prime_367 : Nat.Prime 367 := by norm_num
theorem prime_373 : Nat.Prime 373 := by norm_num
theorem prime_449 : Nat.Prime 449 := by norm_num
theorem prime_641 : Nat.Prime 641 := by norm_num
theorem prime_727 : Nat.Prime 727 := by norm_num
theorem prime_823 : Nat.Prime 823 := by norm_num

theorem prime_17449 : Nat.Prime 17449 := by
  apply lucas_primality 17449 ((14 : ℕ) : ZMod 17449)
  · change ((14 : ℕ) : ZMod 17449) ^ (17448 : ℕ) = 1
    simpa only [Nat.cast_one] using
      (pow_eq_of_bits 17449 14 17448 1
        ((List.range 15).reverse.map (fun i => (17448 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel))
  · intro q hq hdiv
    have hfactor : 17449 - 1 = 2^3 * (3^1 * (727^1)) := by decide +kernel
    rw [hfactor] at hdiv
    simp only [hq.dvd_mul] at hdiv
    rcases hdiv with hdiv | hdiv | hdiv
    · have heq : q = 2 := prime_dvd_power_eq hq prime_2 hdiv
      subst q
      change ((14 : ℕ) : ZMod 17449) ^ (8724 : ℕ) ≠ 1
      rw [pow_eq_of_bits 17449 14 8724 17448
        ((List.range 14).reverse.map (fun i => (8724 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 3 := prime_dvd_power_eq hq prime_3 hdiv
      subst q
      change ((14 : ℕ) : ZMod 17449) ^ (5816 : ℕ) ≠ 1
      rw [pow_eq_of_bits 17449 14 5816 16645
        ((List.range 13).reverse.map (fun i => (5816 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 727 := prime_dvd_power_eq hq prime_727 hdiv
      subst q
      change ((14 : ℕ) : ZMod 17449) ^ (24 : ℕ) ≠ 1
      rw [pow_eq_of_bits 17449 14 24 6599
        ((List.range 5).reverse.map (fun i => (24 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem prime_6700417 : Nat.Prime 6700417 := by
  apply lucas_primality 6700417 ((5 : ℕ) : ZMod 6700417)
  · change ((5 : ℕ) : ZMod 6700417) ^ (6700416 : ℕ) = 1
    simpa only [Nat.cast_one] using
      (pow_eq_of_bits 6700417 5 6700416 1
        ((List.range 23).reverse.map (fun i => (6700416 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel))
  · intro q hq hdiv
    have hfactor : 6700417 - 1 = 2^7 * (3^1 * (17449^1)) := by decide +kernel
    rw [hfactor] at hdiv
    simp only [hq.dvd_mul] at hdiv
    rcases hdiv with hdiv | hdiv | hdiv
    · have heq : q = 2 := prime_dvd_power_eq hq prime_2 hdiv
      subst q
      change ((5 : ℕ) : ZMod 6700417) ^ (3350208 : ℕ) ≠ 1
      rw [pow_eq_of_bits 6700417 5 3350208 6700416
        ((List.range 22).reverse.map (fun i => (3350208 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 3 := prime_dvd_power_eq hq prime_3 hdiv
      subst q
      change ((5 : ℕ) : ZMod 6700417) ^ (2233472 : ℕ) ≠ 1
      rw [pow_eq_of_bits 6700417 5 2233472 660974
        ((List.range 22).reverse.map (fun i => (2233472 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 17449 := prime_dvd_power_eq hq prime_17449 hdiv
      subst q
      change ((5 : ℕ) : ZMod 6700417) ^ (384 : ℕ) ≠ 1
      rw [pow_eq_of_bits 6700417 5 384 1909498
        ((List.range 9).reverse.map (fun i => (384 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem prime_65537 : Nat.Prime 65537 := by
  apply lucas_primality 65537 ((3 : ℕ) : ZMod 65537)
  · change ((3 : ℕ) : ZMod 65537) ^ (65536 : ℕ) = 1
    simpa only [Nat.cast_one] using
      (pow_eq_of_bits 65537 3 65536 1
        ((List.range 17).reverse.map (fun i => (65536 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel))
  · intro q hq hdiv
    have hfactor : 65537 - 1 = 2^16 := by decide +kernel
    rw [hfactor] at hdiv
    have heq : q = 2 := prime_dvd_power_eq hq prime_2 hdiv
    subst q
    change ((3 : ℕ) : ZMod 65537) ^ (32768 : ℕ) ≠ 1
    rw [pow_eq_of_bits 65537 3 32768 65536
      ((List.range 16).reverse.map (fun i => (32768 : ℕ).testBit i))
      (by decide +kernel) (by decide +kernel)]
    decide +kernel

theorem prime_274177 : Nat.Prime 274177 := by
  apply lucas_primality 274177 ((5 : ℕ) : ZMod 274177)
  · change ((5 : ℕ) : ZMod 274177) ^ (274176 : ℕ) = 1
    simpa only [Nat.cast_one] using
      (pow_eq_of_bits 274177 5 274176 1
        ((List.range 19).reverse.map (fun i => (274176 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel))
  · intro q hq hdiv
    have hfactor : 274177 - 1 = 2^8 * (3^2 * (7^1 * (17^1))) := by decide +kernel
    rw [hfactor] at hdiv
    simp only [hq.dvd_mul] at hdiv
    rcases hdiv with hdiv | hdiv | hdiv | hdiv
    · have heq : q = 2 := prime_dvd_power_eq hq prime_2 hdiv
      subst q
      change ((5 : ℕ) : ZMod 274177) ^ (137088 : ℕ) ≠ 1
      rw [pow_eq_of_bits 274177 5 137088 274176
        ((List.range 18).reverse.map (fun i => (137088 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 3 := prime_dvd_power_eq hq prime_3 hdiv
      subst q
      change ((5 : ℕ) : ZMod 274177) ^ (91392 : ℕ) ≠ 1
      rw [pow_eq_of_bits 274177 5 91392 135453
        ((List.range 17).reverse.map (fun i => (91392 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 7 := prime_dvd_power_eq hq prime_7 hdiv
      subst q
      change ((5 : ℕ) : ZMod 274177) ^ (39168 : ℕ) ≠ 1
      rw [pow_eq_of_bits 274177 5 39168 2009
        ((List.range 16).reverse.map (fun i => (39168 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 17 := prime_dvd_power_eq hq prime_17 hdiv
      subst q
      change ((5 : ℕ) : ZMod 274177) ^ (16128 : ℕ) ≠ 1
      rw [pow_eq_of_bits 274177 5 16128 216812
        ((List.range 14).reverse.map (fun i => (16128 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem prime_16657 : Nat.Prime 16657 := by
  apply lucas_primality 16657 ((5 : ℕ) : ZMod 16657)
  · change ((5 : ℕ) : ZMod 16657) ^ (16656 : ℕ) = 1
    simpa only [Nat.cast_one] using
      (pow_eq_of_bits 16657 5 16656 1
        ((List.range 15).reverse.map (fun i => (16656 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel))
  · intro q hq hdiv
    have hfactor : 16657 - 1 = 2^4 * (3^1 * (347^1)) := by decide +kernel
    rw [hfactor] at hdiv
    simp only [hq.dvd_mul] at hdiv
    rcases hdiv with hdiv | hdiv | hdiv
    · have heq : q = 2 := prime_dvd_power_eq hq prime_2 hdiv
      subst q
      change ((5 : ℕ) : ZMod 16657) ^ (8328 : ℕ) ≠ 1
      rw [pow_eq_of_bits 16657 5 8328 16656
        ((List.range 14).reverse.map (fun i => (8328 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 3 := prime_dvd_power_eq hq prime_3 hdiv
      subst q
      change ((5 : ℕ) : ZMod 16657) ^ (5552 : ℕ) ≠ 1
      rw [pow_eq_of_bits 16657 5 5552 9949
        ((List.range 13).reverse.map (fun i => (5552 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 347 := prime_dvd_power_eq hq prime_347 hdiv
      subst q
      change ((5 : ℕ) : ZMod 16657) ^ (48 : ℕ) ≠ 1
      rw [pow_eq_of_bits 16657 5 48 14602
        ((List.range 6).reverse.map (fun i => (48 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem prime_166571 : Nat.Prime 166571 := by
  apply lucas_primality 166571 ((2 : ℕ) : ZMod 166571)
  · change ((2 : ℕ) : ZMod 166571) ^ (166570 : ℕ) = 1
    simpa only [Nat.cast_one] using
      (pow_eq_of_bits 166571 2 166570 1
        ((List.range 18).reverse.map (fun i => (166570 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel))
  · intro q hq hdiv
    have hfactor : 166571 - 1 = 2^1 * (5^1 * (16657^1)) := by decide +kernel
    rw [hfactor] at hdiv
    simp only [hq.dvd_mul] at hdiv
    rcases hdiv with hdiv | hdiv | hdiv
    · have heq : q = 2 := prime_dvd_power_eq hq prime_2 hdiv
      subst q
      change ((2 : ℕ) : ZMod 166571) ^ (83285 : ℕ) ≠ 1
      rw [pow_eq_of_bits 166571 2 83285 166570
        ((List.range 17).reverse.map (fun i => (83285 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 5 := prime_dvd_power_eq hq prime_5 hdiv
      subst q
      change ((2 : ℕ) : ZMod 166571) ^ (33314 : ℕ) ≠ 1
      rw [pow_eq_of_bits 166571 2 33314 36866
        ((List.range 16).reverse.map (fun i => (33314 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 16657 := prime_dvd_power_eq hq prime_16657 hdiv
      subst q
      change ((2 : ℕ) : ZMod 166571) ^ (10 : ℕ) ≠ 1
      rw [pow_eq_of_bits 166571 2 10 1024
        ((List.range 4).reverse.map (fun i => (10 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem prime_2998279 : Nat.Prime 2998279 := by
  apply lucas_primality 2998279 ((3 : ℕ) : ZMod 2998279)
  · change ((3 : ℕ) : ZMod 2998279) ^ (2998278 : ℕ) = 1
    simpa only [Nat.cast_one] using
      (pow_eq_of_bits 2998279 3 2998278 1
        ((List.range 22).reverse.map (fun i => (2998278 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel))
  · intro q hq hdiv
    have hfactor : 2998279 - 1 = 2^1 * (3^2 * (166571^1)) := by decide +kernel
    rw [hfactor] at hdiv
    simp only [hq.dvd_mul] at hdiv
    rcases hdiv with hdiv | hdiv | hdiv
    · have heq : q = 2 := prime_dvd_power_eq hq prime_2 hdiv
      subst q
      change ((3 : ℕ) : ZMod 2998279) ^ (1499139 : ℕ) ≠ 1
      rw [pow_eq_of_bits 2998279 3 1499139 2998278
        ((List.range 21).reverse.map (fun i => (1499139 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 3 := prime_dvd_power_eq hq prime_3 hdiv
      subst q
      change ((3 : ℕ) : ZMod 2998279) ^ (999426 : ℕ) ≠ 1
      rw [pow_eq_of_bits 2998279 3 999426 2714024
        ((List.range 20).reverse.map (fun i => (999426 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 166571 := prime_dvd_power_eq hq prime_166571 hdiv
      subst q
      change ((3 : ℕ) : ZMod 2998279) ^ (18 : ℕ) ≠ 1
      rw [pow_eq_of_bits 2998279 3 18 642498
        ((List.range 5).reverse.map (fun i => (18 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem prime_67280421310721 : Nat.Prime 67280421310721 := by
  apply lucas_primality 67280421310721 ((3 : ℕ) : ZMod 67280421310721)
  · change ((3 : ℕ) : ZMod 67280421310721) ^ (67280421310720 : ℕ) = 1
    simpa only [Nat.cast_one] using
      (pow_eq_of_bits 67280421310721 3 67280421310720 1
        ((List.range 46).reverse.map (fun i => (67280421310720 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel))
  · intro q hq hdiv
    have hfactor : 67280421310721 - 1 = 2^8 * (5^1 * (47^1 * (373^1 * (2998279^1)))) := by decide +kernel
    rw [hfactor] at hdiv
    simp only [hq.dvd_mul] at hdiv
    rcases hdiv with hdiv | hdiv | hdiv | hdiv | hdiv
    · have heq : q = 2 := prime_dvd_power_eq hq prime_2 hdiv
      subst q
      change ((3 : ℕ) : ZMod 67280421310721) ^ (33640210655360 : ℕ) ≠ 1
      rw [pow_eq_of_bits 67280421310721 3 33640210655360 67280421310720
        ((List.range 45).reverse.map (fun i => (33640210655360 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 5 := prime_dvd_power_eq hq prime_5 hdiv
      subst q
      change ((3 : ℕ) : ZMod 67280421310721) ^ (13456084262144 : ℕ) ≠ 1
      rw [pow_eq_of_bits 67280421310721 3 13456084262144 8348471219631
        ((List.range 44).reverse.map (fun i => (13456084262144 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 47 := prime_dvd_power_eq hq prime_47 hdiv
      subst q
      change ((3 : ℕ) : ZMod 67280421310721) ^ (1431498325760 : ℕ) ≠ 1
      rw [pow_eq_of_bits 67280421310721 3 1431498325760 29801263682154
        ((List.range 41).reverse.map (fun i => (1431498325760 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 373 := prime_dvd_power_eq hq prime_373 hdiv
      subst q
      change ((3 : ℕ) : ZMod 67280421310721) ^ (180376464640 : ℕ) ≠ 1
      rw [pow_eq_of_bits 67280421310721 3 180376464640 65541179653181
        ((List.range 38).reverse.map (fun i => (180376464640 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 2998279 := prime_dvd_power_eq hq prime_2998279 hdiv
      subst q
      change ((3 : ℕ) : ZMod 67280421310721) ^ (22439680 : ℕ) ≠ 1
      rw [pow_eq_of_bits 67280421310721 3 22439680 61150258807256
        ((List.range 25).reverse.map (fun i => (22439680 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem prime_52673 : Nat.Prime 52673 := by
  apply lucas_primality 52673 ((3 : ℕ) : ZMod 52673)
  · change ((3 : ℕ) : ZMod 52673) ^ (52672 : ℕ) = 1
    simpa only [Nat.cast_one] using
      (pow_eq_of_bits 52673 3 52672 1
        ((List.range 16).reverse.map (fun i => (52672 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel))
  · intro q hq hdiv
    have hfactor : 52673 - 1 = 2^6 * (823^1) := by decide +kernel
    rw [hfactor] at hdiv
    simp only [hq.dvd_mul] at hdiv
    rcases hdiv with hdiv | hdiv
    · have heq : q = 2 := prime_dvd_power_eq hq prime_2 hdiv
      subst q
      change ((3 : ℕ) : ZMod 52673) ^ (26336 : ℕ) ≠ 1
      rw [pow_eq_of_bits 52673 3 26336 52672
        ((List.range 15).reverse.map (fun i => (26336 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 823 := prime_dvd_power_eq hq prime_823 hdiv
      subst q
      change ((3 : ℕ) : ZMod 52673) ^ (64 : ℕ) ≠ 1
      rw [pow_eq_of_bits 52673 3 64 26011
        ((List.range 7).reverse.map (fun i => (64 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem prime_1896229 : Nat.Prime 1896229 := by
  apply lucas_primality 1896229 ((2 : ℕ) : ZMod 1896229)
  · change ((2 : ℕ) : ZMod 1896229) ^ (1896228 : ℕ) = 1
    simpa only [Nat.cast_one] using
      (pow_eq_of_bits 1896229 2 1896228 1
        ((List.range 21).reverse.map (fun i => (1896228 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel))
  · intro q hq hdiv
    have hfactor : 1896229 - 1 = 2^2 * (3^2 * (52673^1)) := by decide +kernel
    rw [hfactor] at hdiv
    simp only [hq.dvd_mul] at hdiv
    rcases hdiv with hdiv | hdiv | hdiv
    · have heq : q = 2 := prime_dvd_power_eq hq prime_2 hdiv
      subst q
      change ((2 : ℕ) : ZMod 1896229) ^ (948114 : ℕ) ≠ 1
      rw [pow_eq_of_bits 1896229 2 948114 1896228
        ((List.range 20).reverse.map (fun i => (948114 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 3 := prime_dvd_power_eq hq prime_3 hdiv
      subst q
      change ((2 : ℕ) : ZMod 1896229) ^ (632076 : ℕ) ≠ 1
      rw [pow_eq_of_bits 1896229 2 632076 1634291
        ((List.range 20).reverse.map (fun i => (632076 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 52673 := prime_dvd_power_eq hq prime_52673 hdiv
      subst q
      change ((2 : ℕ) : ZMod 1896229) ^ (36 : ℕ) ≠ 1
      rw [pow_eq_of_bits 1896229 2 36 137776
        ((List.range 6).reverse.map (fun i => (36 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem prime_18533742247 : Nat.Prime 18533742247 := by
  apply lucas_primality 18533742247 ((6 : ℕ) : ZMod 18533742247)
  · change ((6 : ℕ) : ZMod 18533742247) ^ (18533742246 : ℕ) = 1
    simpa only [Nat.cast_one] using
      (pow_eq_of_bits 18533742247 6 18533742246 1
        ((List.range 35).reverse.map (fun i => (18533742246 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel))
  · intro q hq hdiv
    have hfactor : 18533742247 - 1 = 2^1 * (3^3 * (181^1 * (1896229^1))) := by decide +kernel
    rw [hfactor] at hdiv
    simp only [hq.dvd_mul] at hdiv
    rcases hdiv with hdiv | hdiv | hdiv | hdiv
    · have heq : q = 2 := prime_dvd_power_eq hq prime_2 hdiv
      subst q
      change ((6 : ℕ) : ZMod 18533742247) ^ (9266871123 : ℕ) ≠ 1
      rw [pow_eq_of_bits 18533742247 6 9266871123 18533742246
        ((List.range 34).reverse.map (fun i => (9266871123 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 3 := prime_dvd_power_eq hq prime_3 hdiv
      subst q
      change ((6 : ℕ) : ZMod 18533742247) ^ (6177914082 : ℕ) ≠ 1
      rw [pow_eq_of_bits 18533742247 6 6177914082 17436423204
        ((List.range 33).reverse.map (fun i => (6177914082 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 181 := prime_dvd_power_eq hq prime_181 hdiv
      subst q
      change ((6 : ℕ) : ZMod 18533742247) ^ (102396366 : ℕ) ≠ 1
      rw [pow_eq_of_bits 18533742247 6 102396366 4318986892
        ((List.range 27).reverse.map (fun i => (102396366 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 1896229 := prime_dvd_power_eq hq prime_1896229 hdiv
      subst q
      change ((6 : ℕ) : ZMod 18533742247) ^ (9774 : ℕ) ≠ 1
      rw [pow_eq_of_bits 18533742247 6 9774 16378712013
        ((List.range 14).reverse.map (fun i => (9774 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  apply lucas_primality 116503103764643 ((2 : ℕ) : ZMod 116503103764643)
  · change ((2 : ℕ) : ZMod 116503103764643) ^ (116503103764642 : ℕ) = 1
    simpa only [Nat.cast_one] using
      (pow_eq_of_bits 116503103764643 2 116503103764642 1
        ((List.range 47).reverse.map (fun i => (116503103764642 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel))
  · intro q hq hdiv
    have hfactor : 116503103764643 - 1 = 2^1 * (7^1 * (449^1 * (18533742247^1))) := by decide +kernel
    rw [hfactor] at hdiv
    simp only [hq.dvd_mul] at hdiv
    rcases hdiv with hdiv | hdiv | hdiv | hdiv
    · have heq : q = 2 := prime_dvd_power_eq hq prime_2 hdiv
      subst q
      change ((2 : ℕ) : ZMod 116503103764643) ^ (58251551882321 : ℕ) ≠ 1
      rw [pow_eq_of_bits 116503103764643 2 58251551882321 116503103764642
        ((List.range 46).reverse.map (fun i => (58251551882321 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 7 := prime_dvd_power_eq hq prime_7 hdiv
      subst q
      change ((2 : ℕ) : ZMod 116503103764643) ^ (16643300537806 : ℕ) ≠ 1
      rw [pow_eq_of_bits 116503103764643 2 16643300537806 10593569056013
        ((List.range 44).reverse.map (fun i => (16643300537806 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 449 := prime_dvd_power_eq hq prime_449 hdiv
      subst q
      change ((2 : ℕ) : ZMod 116503103764643) ^ (259472391458 : ℕ) ≠ 1
      rw [pow_eq_of_bits 116503103764643 2 259472391458 12829831376547
        ((List.range 38).reverse.map (fun i => (259472391458 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 18533742247 := prime_dvd_power_eq hq prime_18533742247 hdiv
      subst q
      change ((2 : ℕ) : ZMod 116503103764643) ^ (6286 : ℕ) ≠ 1
      rw [pow_eq_of_bits 116503103764643 2 6286 65489195555553
        ((List.range 13).reverse.map (fun i => (6286 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem prime_59649589127497217 : Nat.Prime 59649589127497217 := by
  apply lucas_primality 59649589127497217 ((3 : ℕ) : ZMod 59649589127497217)
  · change ((3 : ℕ) : ZMod 59649589127497217) ^ (59649589127497216 : ℕ) = 1
    simpa only [Nat.cast_one] using
      (pow_eq_of_bits 59649589127497217 3 59649589127497216 1
        ((List.range 56).reverse.map (fun i => (59649589127497216 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel))
  · intro q hq hdiv
    have hfactor : 59649589127497217 - 1 = 2^9 * (116503103764643^1) := by decide +kernel
    rw [hfactor] at hdiv
    simp only [hq.dvd_mul] at hdiv
    rcases hdiv with hdiv | hdiv
    · have heq : q = 2 := prime_dvd_power_eq hq prime_2 hdiv
      subst q
      change ((3 : ℕ) : ZMod 59649589127497217) ^ (29824794563748608 : ℕ) ≠ 1
      rw [pow_eq_of_bits 59649589127497217 3 29824794563748608 59649589127497216
        ((List.range 55).reverse.map (fun i => (29824794563748608 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 116503103764643 := prime_dvd_power_eq hq prime_116503103764643 hdiv
      subst q
      change ((3 : ℕ) : ZMod 59649589127497217) ^ (512 : ℕ) ≠ 1
      rw [pow_eq_of_bits 59649589127497217 3 512 20416608684428934
        ((List.range 10).reverse.map (fun i => (512 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem prime_12497 : Nat.Prime 12497 := by
  apply lucas_primality 12497 ((3 : ℕ) : ZMod 12497)
  · change ((3 : ℕ) : ZMod 12497) ^ (12496 : ℕ) = 1
    simpa only [Nat.cast_one] using
      (pow_eq_of_bits 12497 3 12496 1
        ((List.range 14).reverse.map (fun i => (12496 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel))
  · intro q hq hdiv
    have hfactor : 12497 - 1 = 2^4 * (11^1 * (71^1)) := by decide +kernel
    rw [hfactor] at hdiv
    simp only [hq.dvd_mul] at hdiv
    rcases hdiv with hdiv | hdiv | hdiv
    · have heq : q = 2 := prime_dvd_power_eq hq prime_2 hdiv
      subst q
      change ((3 : ℕ) : ZMod 12497) ^ (6248 : ℕ) ≠ 1
      rw [pow_eq_of_bits 12497 3 6248 12496
        ((List.range 13).reverse.map (fun i => (6248 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 11 := prime_dvd_power_eq hq prime_11 hdiv
      subst q
      change ((3 : ℕ) : ZMod 12497) ^ (1136 : ℕ) ≠ 1
      rw [pow_eq_of_bits 12497 3 1136 5687
        ((List.range 11).reverse.map (fun i => (1136 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 71 := prime_dvd_power_eq hq prime_71 hdiv
      subst q
      change ((3 : ℕ) : ZMod 12497) ^ (176 : ℕ) ≠ 1
      rw [pow_eq_of_bits 12497 3 176 9013
        ((List.range 8).reverse.map (fun i => (176 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem prime_2203 : Nat.Prime 2203 := by
  apply lucas_primality 2203 ((5 : ℕ) : ZMod 2203)
  · change ((5 : ℕ) : ZMod 2203) ^ (2202 : ℕ) = 1
    simpa only [Nat.cast_one] using
      (pow_eq_of_bits 2203 5 2202 1
        ((List.range 12).reverse.map (fun i => (2202 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel))
  · intro q hq hdiv
    have hfactor : 2203 - 1 = 2^1 * (3^1 * (367^1)) := by decide +kernel
    rw [hfactor] at hdiv
    simp only [hq.dvd_mul] at hdiv
    rcases hdiv with hdiv | hdiv | hdiv
    · have heq : q = 2 := prime_dvd_power_eq hq prime_2 hdiv
      subst q
      change ((5 : ℕ) : ZMod 2203) ^ (1101 : ℕ) ≠ 1
      rw [pow_eq_of_bits 2203 5 1101 2202
        ((List.range 11).reverse.map (fun i => (1101 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 3 := prime_dvd_power_eq hq prime_3 hdiv
      subst q
      change ((5 : ℕ) : ZMod 2203) ^ (734 : ℕ) ≠ 1
      rw [pow_eq_of_bits 2203 5 734 285
        ((List.range 10).reverse.map (fun i => (734 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 367 := prime_dvd_power_eq hq prime_367 hdiv
      subst q
      change ((5 : ℕ) : ZMod 2203) ^ (6 : ℕ) ≠ 1
      rw [pow_eq_of_bits 2203 5 6 204
        ((List.range 3).reverse.map (fun i => (6 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem prime_1783 : Nat.Prime 1783 := by
  apply lucas_primality 1783 ((10 : ℕ) : ZMod 1783)
  · change ((10 : ℕ) : ZMod 1783) ^ (1782 : ℕ) = 1
    simpa only [Nat.cast_one] using
      (pow_eq_of_bits 1783 10 1782 1
        ((List.range 11).reverse.map (fun i => (1782 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel))
  · intro q hq hdiv
    have hfactor : 1783 - 1 = 2^1 * (3^4 * (11^1)) := by decide +kernel
    rw [hfactor] at hdiv
    simp only [hq.dvd_mul] at hdiv
    rcases hdiv with hdiv | hdiv | hdiv
    · have heq : q = 2 := prime_dvd_power_eq hq prime_2 hdiv
      subst q
      change ((10 : ℕ) : ZMod 1783) ^ (891 : ℕ) ≠ 1
      rw [pow_eq_of_bits 1783 10 891 1782
        ((List.range 10).reverse.map (fun i => (891 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 3 := prime_dvd_power_eq hq prime_3 hdiv
      subst q
      change ((10 : ℕ) : ZMod 1783) ^ (594 : ℕ) ≠ 1
      rw [pow_eq_of_bits 1783 10 594 1589
        ((List.range 10).reverse.map (fun i => (594 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 11 := prime_dvd_power_eq hq prime_11 hdiv
      subst q
      change ((10 : ℕ) : ZMod 1783) ^ (162 : ℕ) ≠ 1
      rw [pow_eq_of_bits 1783 10 162 367
        ((List.range 8).reverse.map (fun i => (162 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem prime_6939437 : Nat.Prime 6939437 := by
  apply lucas_primality 6939437 ((2 : ℕ) : ZMod 6939437)
  · change ((2 : ℕ) : ZMod 6939437) ^ (6939436 : ℕ) = 1
    simpa only [Nat.cast_one] using
      (pow_eq_of_bits 6939437 2 6939436 1
        ((List.range 23).reverse.map (fun i => (6939436 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel))
  · intro q hq hdiv
    have hfactor : 6939437 - 1 = 2^2 * (7^1 * (139^1 * (1783^1))) := by decide +kernel
    rw [hfactor] at hdiv
    simp only [hq.dvd_mul] at hdiv
    rcases hdiv with hdiv | hdiv | hdiv | hdiv
    · have heq : q = 2 := prime_dvd_power_eq hq prime_2 hdiv
      subst q
      change ((2 : ℕ) : ZMod 6939437) ^ (3469718 : ℕ) ≠ 1
      rw [pow_eq_of_bits 6939437 2 3469718 6939436
        ((List.range 22).reverse.map (fun i => (3469718 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 7 := prime_dvd_power_eq hq prime_7 hdiv
      subst q
      change ((2 : ℕ) : ZMod 6939437) ^ (991348 : ℕ) ≠ 1
      rw [pow_eq_of_bits 6939437 2 991348 4173844
        ((List.range 20).reverse.map (fun i => (991348 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 139 := prime_dvd_power_eq hq prime_139 hdiv
      subst q
      change ((2 : ℕ) : ZMod 6939437) ^ (49924 : ℕ) ≠ 1
      rw [pow_eq_of_bits 6939437 2 49924 4771566
        ((List.range 16).reverse.map (fun i => (49924 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 1783 := prime_dvd_power_eq hq prime_1783 hdiv
      subst q
      change ((2 : ℕ) : ZMod 6939437) ^ (3892 : ℕ) ≠ 1
      rw [pow_eq_of_bits 6939437 2 3892 1814079
        ((List.range 12).reverse.map (fun i => (3892 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem prime_55515497 : Nat.Prime 55515497 := by
  apply lucas_primality 55515497 ((3 : ℕ) : ZMod 55515497)
  · change ((3 : ℕ) : ZMod 55515497) ^ (55515496 : ℕ) = 1
    simpa only [Nat.cast_one] using
      (pow_eq_of_bits 55515497 3 55515496 1
        ((List.range 26).reverse.map (fun i => (55515496 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel))
  · intro q hq hdiv
    have hfactor : 55515497 - 1 = 2^3 * (6939437^1) := by decide +kernel
    rw [hfactor] at hdiv
    simp only [hq.dvd_mul] at hdiv
    rcases hdiv with hdiv | hdiv
    · have heq : q = 2 := prime_dvd_power_eq hq prime_2 hdiv
      subst q
      change ((3 : ℕ) : ZMod 55515497) ^ (27757748 : ℕ) ≠ 1
      rw [pow_eq_of_bits 55515497 3 27757748 55515496
        ((List.range 25).reverse.map (fun i => (27757748 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 6939437 := prime_dvd_power_eq hq prime_6939437 hdiv
      subst q
      change ((3 : ℕ) : ZMod 55515497) ^ (8 : ℕ) ≠ 1
      rw [pow_eq_of_bits 55515497 3 8 6561
        ((List.range 4).reverse.map (fun i => (8 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem prime_733803839347 : Nat.Prime 733803839347 := by
  apply lucas_primality 733803839347 ((2 : ℕ) : ZMod 733803839347)
  · change ((2 : ℕ) : ZMod 733803839347) ^ (733803839346 : ℕ) = 1
    simpa only [Nat.cast_one] using
      (pow_eq_of_bits 733803839347 2 733803839346 1
        ((List.range 40).reverse.map (fun i => (733803839346 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel))
  · intro q hq hdiv
    have hfactor : 733803839347 - 1 = 2^1 * (3^1 * (2203^1 * (55515497^1))) := by decide +kernel
    rw [hfactor] at hdiv
    simp only [hq.dvd_mul] at hdiv
    rcases hdiv with hdiv | hdiv | hdiv | hdiv
    · have heq : q = 2 := prime_dvd_power_eq hq prime_2 hdiv
      subst q
      change ((2 : ℕ) : ZMod 733803839347) ^ (366901919673 : ℕ) ≠ 1
      rw [pow_eq_of_bits 733803839347 2 366901919673 733803839346
        ((List.range 39).reverse.map (fun i => (366901919673 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 3 := prime_dvd_power_eq hq prime_3 hdiv
      subst q
      change ((2 : ℕ) : ZMod 733803839347) ^ (244601279782 : ℕ) ≠ 1
      rw [pow_eq_of_bits 733803839347 2 244601279782 401179229705
        ((List.range 38).reverse.map (fun i => (244601279782 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 2203 := prime_dvd_power_eq hq prime_2203 hdiv
      subst q
      change ((2 : ℕ) : ZMod 733803839347) ^ (333092982 : ℕ) ≠ 1
      rw [pow_eq_of_bits 733803839347 2 333092982 589562106673
        ((List.range 29).reverse.map (fun i => (333092982 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 55515497 := prime_dvd_power_eq hq prime_55515497 hdiv
      subst q
      change ((2 : ℕ) : ZMod 733803839347) ^ (13218 : ℕ) ≠ 1
      rw [pow_eq_of_bits 733803839347 2 13218 232562832822
        ((List.range 14).reverse.map (fun i => (13218 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  apply lucas_primality 5704689200685129054721 ((21 : ℕ) : ZMod 5704689200685129054721)
  · change ((21 : ℕ) : ZMod 5704689200685129054721) ^ (5704689200685129054720 : ℕ) = 1
    simpa only [Nat.cast_one] using
      (pow_eq_of_bits 5704689200685129054721 21 5704689200685129054720 1
        ((List.range 73).reverse.map (fun i => (5704689200685129054720 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel))
  · intro q hq hdiv
    have hfactor : 5704689200685129054721 - 1 = 2^9 * (3^5 * (5^1 * (12497^1 * (733803839347^1)))) := by decide +kernel
    rw [hfactor] at hdiv
    simp only [hq.dvd_mul] at hdiv
    rcases hdiv with hdiv | hdiv | hdiv | hdiv | hdiv
    · have heq : q = 2 := prime_dvd_power_eq hq prime_2 hdiv
      subst q
      change ((21 : ℕ) : ZMod 5704689200685129054721) ^ (2852344600342564527360 : ℕ) ≠ 1
      rw [pow_eq_of_bits 5704689200685129054721 21 2852344600342564527360 5704689200685129054720
        ((List.range 72).reverse.map (fun i => (2852344600342564527360 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 3 := prime_dvd_power_eq hq prime_3 hdiv
      subst q
      change ((21 : ℕ) : ZMod 5704689200685129054721) ^ (1901563066895043018240 : ℕ) ≠ 1
      rw [pow_eq_of_bits 5704689200685129054721 21 1901563066895043018240 2079877874432748107725
        ((List.range 71).reverse.map (fun i => (1901563066895043018240 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 5 := prime_dvd_power_eq hq prime_5 hdiv
      subst q
      change ((21 : ℕ) : ZMod 5704689200685129054721) ^ (1140937840137025810944 : ℕ) ≠ 1
      rw [pow_eq_of_bits 5704689200685129054721 21 1140937840137025810944 10029027896913374990
        ((List.range 70).reverse.map (fun i => (1140937840137025810944 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 12497 := prime_dvd_power_eq hq prime_12497 hdiv
      subst q
      change ((21 : ℕ) : ZMod 5704689200685129054721) ^ (456484692380981760 : ℕ) ≠ 1
      rw [pow_eq_of_bits 5704689200685129054721 21 456484692380981760 1509085296944985134886
        ((List.range 59).reverse.map (fun i => (456484692380981760 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have heq : q = 733803839347 := prime_dvd_power_eq hq prime_733803839347 hdiv
      subst q
      change ((21 : ℕ) : ZMod 5704689200685129054721) ^ (7774133760 : ℕ) ≠ 1
      rw [pow_eq_of_bits 5704689200685129054721 21 7774133760 5188443542004454288865
        ((List.range 33).reverse.map (fun i => (7774133760 : ℕ).testBit i))
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

end FermatCertificates

namespace FermatFiniteTiers

private theorem dvd_bit_choice {a q : ℕ} (hq : q.Prime) (h : a ∣ q) :
    ∃ b : Bool, a = if b then q else 1 := by
  rcases (Nat.dvd_prime hq).mp h with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

private theorem two_pow_eq_one_from_divisor {m n : ℕ} (h : m ∣ 2 ^ n - 1) :
    (2 : ZMod m) ^ n = 1 := by
  have hc := (ZMod.natCast_eq_zero_iff (2^n-1) m).mpr h
  have ht : (2^n - 1 : ℕ) + 1 = 2^n := Nat.sub_add_cancel (Nat.one_le_pow n 2 (by decide))
  have hh : (((2^n - 1 : ℕ) + 1 : ℕ) : ZMod m) = 1 := by
    rw [Nat.cast_add, hc, Nat.cast_one, zero_add]
  rw [ht, Nat.cast_pow] at hh
  exact hh

private theorem not_order_of_certificate (n k w r : ℕ) (hw : w ∣ n)
    (hpow : (2 : ZMod w) ^ k = (r : ZMod w)) (hres : r % w ≠ 1 % w)
    (horder : orderOf (2 : ZMod n) ∣ k) : False := by
  have hz := orderOf_dvd_iff_pow_eq_one.mp horder
  have heq : (2 : ZMod w) ^ k = 1 := by
    let f := ZMod.castHom hw (ZMod w)
    simpa only [map_pow, map_ofNat, map_one] using congrArg f hz
  rw [hpow, ← Nat.cast_one] at heq
  exact hres ((ZMod.natCast_eq_natCast_iff' r 1 w).mp heq)


private theorem finite_choices_t7 (d : ℕ)
    (hbase : 65535 ∣ d) (hcap : d ∣ (2 : ℕ) ^ 2 ^ 7 - 1) :
    ∃ b0 b1 b2 b3 b4 : Bool, d = 65535 * ((if b0 then 65537 else 1) * (if b1 then 641 else 1) * (if b2 then 6700417 else 1) * (if b3 then 274177 else 1) * (if b4 then 67280421310721 else 1)) := by
  obtain ⟨w, rfl⟩ := hbase
  have hfactor : (2 : ℕ) ^ 2 ^ 7 - 1 = 65535 * (65537 * (641 * (6700417 * (274177 * 67280421310721)))) :=
    by decide +kernel
  rw [hfactor] at hcap
  have hrest0 := (mul_dvd_mul_iff_left (by decide : (65535 : ℕ) ≠ 0)).mp hcap
  obtain ⟨d0, r1, hd0, hrest1, rfl⟩ := dvd_mul.mp hrest0
  obtain ⟨d1, r2, hd1, hrest2, rfl⟩ := dvd_mul.mp hrest1
  obtain ⟨d2, r3, hd2, hrest3, rfl⟩ := dvd_mul.mp hrest2
  obtain ⟨d3, r4, hd3, hrest4, rfl⟩ := dvd_mul.mp hrest3
  obtain ⟨b0, hb0⟩ := dvd_bit_choice FermatCertificates.prime_65537 hd0
  obtain ⟨b1, hb1⟩ := dvd_bit_choice FermatCertificates.prime_641 hd1
  obtain ⟨b2, hb2⟩ := dvd_bit_choice FermatCertificates.prime_6700417 hd2
  obtain ⟨b3, hb3⟩ := dvd_bit_choice FermatCertificates.prime_274177 hd3
  obtain ⟨b4, hb4⟩ := dvd_bit_choice FermatCertificates.prime_67280421310721 hrest4
  refine ⟨b0, b1, b2, b3, b4, ?_⟩
  rw [hb0, hb1, hb2, hb3, hb4]
  simp only [Nat.mul_assoc]

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 4096 in
private theorem checked_t7 (b0 b1 b2 b3 b4 : Bool) :
    let k := 65535 * ((if b0 then 65537 else 1) * (if b1 then 641 else 1) * (if b2 then 6700417 else 1) * (if b3 then 274177 else 1) * (if b4 then 67280421310721 else 1)) + 1
    2 ^ 7 ∣ k → k - 1 < (2 : ℕ) ^ 2 ^ 7 - 1 →
    ¬ k - 1 ∣ (2 : ℕ) ^ 2 ^ 6 - 1 →
    orderOf (2 : ZMod (k ^ 2 + 1)) ∣ k → False := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4
  all_goals dsimp only
  · intro divisibility strict_top contains_top order_squared
    exact contains_top (by decide +kernel : (65536-1 : ℕ) ∣ 2^2^6-1)
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 73) (r := 16) (k := 4409222410598100736) (n := 4409222410598100736^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 73 2 4409222410598100736 16
        [true, true, true, true, false, true, false, false, true, true, false, false, false, false, true, false, true, true, false, true, false, false, false, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, false, false, true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 61) (r := 22) (k := 17968189696) (n := 17968189696^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 61 2 17968189696 22
        [true, false, false, false, false, true, false, true, true, true, false, true, true, true, true, true, true, false, false, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 37) (r := 16) (k := 1208907372870555465220096) (n := 1208907372870555465220096^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 37 2 1208907372870555465220096 16
        [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    exact contains_top (by decide +kernel : (439111828096-1 : ℕ) ∣ 2^2^6-1)
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 101) (r := 19) (k := 29543628796752494332506496) (n := 29543628796752494332506496^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 101 2 29543628796752494332506496 19
        [true, true, false, false, false, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true, true, false, true, false, true, false, false, true, true, true, false, false, false, false, false, true, true, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, false, false, false, true, true, true, false, false, false, true, true, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 14494802808705930440966871099129857) (r := 8861671175856612952284556803856067) (k := 120394363691602816) (n := 120394363691602816^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 14494802808705930440966871099129857 2 120394363691602816 8861671175856612952284556803856067
        [true, true, false, true, false, true, false, true, true, true, false, true, true, true, false, true, false, false, false, false, false, true, false, false, true, false, false, true, true, false, false, false, false, true, true, false, false, true, true, false, false, false, false, false, true, false, false, true, true, true, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 13) (r := 3) (k := 8100183512607208638603633279616) (n := 8100183512607208638603633279616^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 13 2 8100183512607208638603633279616 3
        [true, true, false, false, true, true, false, false, false, true, true, true, true, false, true, false, false, false, true, true, false, true, false, true, true, false, false, false, false, true, false, false, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, true, true, false, false, false, true, true, true, true, false, true, false, false, false, true, true, false, true, false, true, true, false, false, false, false, true, false, true, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    exact contains_top (by decide +kernel : (42007936-1 : ℕ) ∣ 2^2^6-1)
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 29) (r := 23) (k := 2826311565193382571136) (n := 2826311565193382571136^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 29 2 2826311565193382571136 23
        [true, false, false, true, true, false, false, true, false, false, true, true, false, true, true, false, true, true, true, true, false, false, true, true, true, true, false, false, false, false, true, false, false, false, false, true, true, false, true, false, false, true, false, true, true, false, false, true, true, true, false, true, true, false, false, true, true, false, true, false, true, true, false, false, true, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 13) (r := 3) (k := 11517609594496) (n := 11517609594496^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 13 2 11517609594496 3
        [true, false, true, false, false, true, true, true, true, false, false, true, true, false, true, false, false, true, true, true, false, false, false, false, false, true, true, true, false, true, false, false, true, true, true, false, true, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 600484928482998446280461017833100957013636311696162817) (r := 507230352333474813958447568870379316527006911679981701) (k := 774909626010026053206080896) (n := 774909626010026053206080896^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 600484928482998446280461017833100957013636311696162817 2 774909626010026053206080896 507230352333474813958447568870379316527006911679981701
        [true, false, true, false, false, false, false, false, false, false, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, true, true, true, true, true, true, false, true, true, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    exact contains_top (by decide +kernel : (281470681808896-1 : ℕ) ∣ 2^2^6-1)
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 13) (r := 3) (k := 18937466058718348867136663296) (n := 18937466058718348867136663296^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 13 2 18937466058718348867136663296 3
        [true, true, true, true, false, true, false, false, true, true, false, false, false, false, true, false, true, true, false, true, false, false, false, true, true, false, true, true, false, false, false, false, false, true, true, true, false, false, true, false, false, true, false, true, false, false, true, true, true, false, false, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, true, true, true, false, true, true, false, false, true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 457) (r := 215) (k := 77172787126317404416) (n := 77172787126317404416^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 457 2 77172787126317404416 215
        [true, false, false, false, false, true, false, true, true, true, false, true, true, true, true, true, true, false, false, true, true, false, true, false, false, false, true, false, false, false, false, false, false, true, true, false, false, true, false, true, true, true, false, true, true, true, true, true, true, false, false, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 26959123933702901281228137806286399503591993687091930515665013702657) (r := 14790248091254414584169010621989154919341487063644722423746201051657) (k := 5192217631581220737344928932233216) (n := 5192217631581220737344928932233216^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 26959123933702901281228137806286399503591993687091930515665013702657 2 5192217631581220737344928932233216 14790248091254414584169010621989154919341487063644722423746201051657
        [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    exact contains_top (by decide +kernel : (4294967296-1 : ℕ) ∣ 2^2^6-1)
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 83502047948548137021574733876659367158355132417) (r := 47844192518504458890688098801730230046381270169) (k := 288967209123367727869696) (n := 288967209123367727869696^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 83502047948548137021574733876659367158355132417 2 288967209123367727869696 47844192518504458890688098801730230046381270169
        [true, true, true, true, false, true, false, false, true, true, false, false, false, false, true, true, true, true, false, false, false, true, true, false, false, true, true, true, false, false, true, false, false, true, false, false, true, true, true, true, false, true, false, false, false, false, false, false, false, false, true, true, true, false, false, true, true, false, false, false, true, true, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 13) (r := 3) (k := 1177581248041216) (n := 1177581248041216^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 13 2 1177581248041216 3
        [true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 6277101732463677490194830687404655816049831296334095712257) (r := 4963318175676031303590055464524910695620263066809438181467) (k := 79228162495817593524129366016) (n := 79228162495817593524129366016^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 6277101732463677490194830687404655816049831296334095712257 2 79228162495817593524129366016 4963318175676031303590055464524910695620263066809438181467
        [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    exact contains_top (by decide +kernel : (28778071877862016-1 : ℕ) ∣ 2^2^6-1)
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 13) (r := 3) (k := 1936200800452768221069478162816) (n := 1936200800452768221069478162816^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 13 2 1936200800452768221069478162816 3
        [true, true, false, false, false, false, true, true, true, false, false, false, false, false, false, true, true, false, false, true, true, true, true, false, false, false, false, true, true, true, false, false, true, true, true, true, false, true, true, true, true, false, true, false, false, false, false, false, false, false, true, false, false, true, true, false, false, true, false, true, false, true, true, false, false, true, false, false, true, true, false, false, true, true, false, true, true, true, true, false, false, false, true, true, true, false, true, true, true, false, false, false, true, true, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 41) (r := 18) (k := 7890285413256573686656) (n := 7890285413256573686656^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 41 2 7890285413256573686656 18
        [true, true, false, true, false, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true, false, true, false, false, true, true, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, false, false, true, false, false, false, true, false, false, true, false, true, true, false, false, false, true, false, false, true, true, true, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 2521) (r := 738) (k := 530861726865738632548166314246128256) (n := 530861726865738632548166314246128256^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 2521 2 530861726865738632548166314246128256 738
        [true, true, false, false, true, true, false, false, false, true, true, true, true, false, true, true, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, false, false, true, true, false, false, true, true, true, false, false, false, false, true, false, false, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, true, true, false, false, true, true, false, false, false, true, true, true, true, false, true, true, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, false, false, true, true, false, false, true, true, true, false, false, false, false, true, false, true, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    exact contains_top (by decide +kernel : (2753074036096-1 : ℕ) ∣ 2^2^6-1)
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 34309404963147407087561411138159935896638752634454017) (r := 10516587872160571492825327206548665381138187186823685) (k := 185227981048078713564474496) (n := 185227981048078713564474496^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 34309404963147407087561411138159935896638752634454017 2 185227981048078713564474496 10516587872160571492825327206548665381138187186823685
        [true, false, false, true, true, false, false, true, false, false, true, true, false, true, true, true, true, false, false, false, true, true, false, false, true, true, true, true, true, false, false, true, false, false, false, false, true, true, true, false, false, false, false, true, true, false, true, true, true, true, true, true, false, true, false, false, false, false, false, false, false, true, true, false, false, true, false, true, true, false, false, false, true, false, true, false, true, true, false, false, true, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 569767694834550714450785709614841857) (r := 555556645508010980870253630154643207) (k := 754829579994418816) (n := 754829579994418816^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 569767694834550714450785709614841857 2 754829579994418816 555556645508010980870253630154643207
        [true, false, true, false, false, true, true, true, true, false, false, true, true, false, true, true, false, false, false, true, true, false, false, false, false, false, false, false, true, true, true, true, false, true, false, true, true, false, false, false, false, true, true, false, false, true, false, false, true, true, true, false, true, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 61) (r := 22) (k := 50785252159819077448966923615616) (n := 50785252159819077448966923615616^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 61 2 50785252159819077448966923615616 22
        [true, false, true, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    exact contains_top (by decide +kernel : (18446744073709551616-1 : ℕ) ∣ 2^2^6-1)
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 3389) (r := 1980) (k := 1241104713090224429705535502364416) (n := 1241104713090224429705535502364416^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 3389 2 1241104713090224429705535502364416 1980
        [true, true, true, true, false, true, false, false, true, true, false, false, false, false, true, true, true, true, false, false, false, true, true, false, false, true, true, true, false, false, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, true, false, true, true, false, false, true, true, true, true, false, false, false, false, true, true, true, false, false, true, true, false, false, false, true, true, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 2089) (r := 1681) (k := 5057672949897463733145856) (n := 5057672949897463733145856^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 2089 2 5057672949897463733145856 1681
        [true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (340282366920938463463374607431768211456 - 1 : ℕ) < 2^2^7-1) strict_top

private theorem exclude_t7 (k : ℕ) (hk : 1 < k)
    (horder : orderOf (2 : ZMod (k - 1)) = 2 ^ 7) (hdyadic : 2 ^ 7 ∣ k)
    (hbase : 65535 ∣ k - 1) (hcap : k - 1 ∣ (2 : ℕ) ^ 2 ^ 7 - 1)
    (hbound : k - 1 < (2 : ℕ) ^ 2 ^ 7 - 1)
    (hsquared : orderOf (2 : ZMod (k ^ 2 + 1)) ∣ k) : False := by
  have hlast : ¬ k - 1 ∣ (2 : ℕ) ^ 2 ^ 6 - 1 := by
    intro hd
    have hh := orderOf_dvd_of_pow_eq_one (two_pow_eq_one_from_divisor hd)
    rw [horder] at hh
    exact (by decide +kernel : ¬ (2^7 : ℕ) ∣ 2^6) hh
  obtain ⟨b0, b1, b2, b3, b4, hd⟩ := finite_choices_t7 (k - 1) hbase hcap
  have hkeq : k = 65535 * ((if b0 then 65537 else 1) * (if b1 then 641 else 1) * (if b2 then 6700417 else 1) * (if b3 then 274177 else 1) * (if b4 then 67280421310721 else 1)) + 1 := by omega
  rw [hkeq] at hdyadic hbound hlast hsquared
  exact checked_t7 b0 b1 b2 b3 b4 hdyadic hbound hlast hsquared

private theorem finite_choices_t8 (d : ℕ)
    (hbase : 65535 ∣ d) (hcap : d ∣ (2 : ℕ) ^ 2 ^ 8 - 1) :
    ∃ b0 b1 b2 b3 b4 b5 b6 : Bool, d = 65535 * ((if b0 then 65537 else 1) * (if b1 then 641 else 1) * (if b2 then 6700417 else 1) * (if b3 then 274177 else 1) * (if b4 then 67280421310721 else 1) * (if b5 then 59649589127497217 else 1) * (if b6 then 5704689200685129054721 else 1)) := by
  obtain ⟨w, rfl⟩ := hbase
  have hfactor : (2 : ℕ) ^ 2 ^ 8 - 1 = 65535 * (65537 * (641 * (6700417 * (274177 * (67280421310721 * (59649589127497217 * 5704689200685129054721)))))) :=
    by decide +kernel
  rw [hfactor] at hcap
  have hrest0 := (mul_dvd_mul_iff_left (by decide : (65535 : ℕ) ≠ 0)).mp hcap
  obtain ⟨d0, r1, hd0, hrest1, rfl⟩ := dvd_mul.mp hrest0
  obtain ⟨d1, r2, hd1, hrest2, rfl⟩ := dvd_mul.mp hrest1
  obtain ⟨d2, r3, hd2, hrest3, rfl⟩ := dvd_mul.mp hrest2
  obtain ⟨d3, r4, hd3, hrest4, rfl⟩ := dvd_mul.mp hrest3
  obtain ⟨d4, r5, hd4, hrest5, rfl⟩ := dvd_mul.mp hrest4
  obtain ⟨d5, r6, hd5, hrest6, rfl⟩ := dvd_mul.mp hrest5
  obtain ⟨b0, hb0⟩ := dvd_bit_choice FermatCertificates.prime_65537 hd0
  obtain ⟨b1, hb1⟩ := dvd_bit_choice FermatCertificates.prime_641 hd1
  obtain ⟨b2, hb2⟩ := dvd_bit_choice FermatCertificates.prime_6700417 hd2
  obtain ⟨b3, hb3⟩ := dvd_bit_choice FermatCertificates.prime_274177 hd3
  obtain ⟨b4, hb4⟩ := dvd_bit_choice FermatCertificates.prime_67280421310721 hd4
  obtain ⟨b5, hb5⟩ := dvd_bit_choice FermatCertificates.prime_59649589127497217 hd5
  obtain ⟨b6, hb6⟩ := dvd_bit_choice FermatCertificates.prime_5704689200685129054721 hrest6
  refine ⟨b0, b1, b2, b3, b4, b5, b6, ?_⟩
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6]
  simp only [Nat.mul_assoc]

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 4096 in
private theorem checked_t8 (b0 b1 b2 b3 b4 b5 b6 : Bool) :
    let k := 65535 * ((if b0 then 65537 else 1) * (if b1 then 641 else 1) * (if b2 then 6700417 else 1) * (if b3 then 274177 else 1) * (if b4 then 67280421310721 else 1) * (if b5 then 59649589127497217 else 1) * (if b6 then 5704689200685129054721 else 1)) + 1
    2 ^ 8 ∣ k → k - 1 < (2 : ℕ) ^ 2 ^ 8 - 1 →
    ¬ k - 1 ∣ (2 : ℕ) ^ 2 ^ 7 - 1 →
    orderOf (2 : ZMod (k ^ 2 + 1)) ∣ k → False := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6
  all_goals dsimp only
  · intro divisibility strict_top contains_top order_squared
    exact contains_top (by decide +kernel : (65536-1 : ℕ) ∣ 2^2^7-1)
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 139768911965943155235891001658532635483030088478621697) (r := 13559345089085208302559847526375349655207839558667154) (k := 373856806766899932601140736) (n := 373856806766899932601140736^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 139768911965943155235891001658532635483030088478621697 2 373856806766899932601140736 13559345089085208302559847526375349655207839558667154
        [true, false, false, true, true, false, true, false, true, false, false, true, true, true, true, true, true, false, true, false, false, false, false, true, false, false, false, false, true, true, false, true, false, true, true, false, true, false, false, false, true, false, true, true, true, false, false, false, false, true, true, true, false, true, false, false, true, true, true, true, false, true, true, false, true, true, true, false, false, true, true, true, false, false, true, false, false, false, true, true, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 113) (r := 106) (k := 3909135823470530116096) (n := 3909135823470530116096^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 113 2 3909135823470530116096 106
        [true, true, false, true, false, false, true, true, true, true, true, false, true, false, true, false, false, false, true, false, true, false, false, false, false, true, false, false, true, true, true, true, true, true, true, true, false, true, false, true, false, false, false, false, true, false, true, true, false, false, false, false, true, true, true, true, true, false, true, true, true, false, true, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 13) (r := 3) (k := 22300404916163702203072254898040929737834496) (n := 22300404916163702203072254898040929737834496^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 13 2 22300404916163702203072254898040929737834496 3
        [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    exact contains_top (by decide +kernel : (4409222410598100736-1 : ℕ) ∣ 2^2^7-1)
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 29) (r := 7) (k := 25153243469157837185694287688808485319936) (n := 25153243469157837185694287688808485319936^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 29 2 25153243469157837185694287688808485319936 7
        [true, false, false, true, false, false, true, true, true, true, false, true, false, true, true, false, false, true, true, false, false, true, false, false, true, true, true, true, false, true, false, true, true, false, false, false, true, false, true, false, false, true, true, false, false, false, false, true, false, false, false, true, true, true, false, true, false, true, false, false, false, true, true, true, false, false, true, true, false, true, false, true, true, false, true, true, true, false, false, true, true, false, false, false, true, true, true, false, true, true, false, true, false, false, false, false, true, true, true, false, true, true, true, false, false, false, false, true, false, true, true, false, true, false, true, false, true, true, true, false, true, true, true, false, true, false, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 69173368585202685678067228153379396405523965436232226166944692285014017) (r := 14170711421543527230353317437529559664943220318446697333424670955012425) (k := 263008305163929539508637064198154496) (n := 263008305163929539508637064198154496^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 69173368585202685678067228153379396405523965436232226166944692285014017 2 263008305163929539508637064198154496 14170711421543527230353317437529559664943220318446697333424670955012425
        [true, true, false, false, true, false, true, false, true, false, false, true, true, true, false, true, false, false, true, true, true, true, true, false, false, false, false, false, true, true, true, true, false, true, true, true, false, false, false, false, false, false, true, false, false, false, false, true, true, false, true, false, true, false, false, false, false, false, true, true, true, false, false, true, true, true, false, false, false, false, true, false, false, false, true, true, false, false, false, true, true, true, true, false, true, true, false, true, false, false, true, false, false, false, false, true, false, false, true, true, false, false, true, true, true, false, true, false, false, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 13) (r := 3) (k := 1500380638159167705096630515200319942167100180992067120896) (n := 1500380638159167705096630515200319942167100180992067120896^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 13 2 1500380638159167705096630515200319942167100180992067120896 3
        [true, true, true, true, false, true, false, false, true, true, false, false, false, false, true, false, true, true, false, true, false, false, false, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, false, false, true, false, false, false, false, true, false, true, true, true, false, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, true, false, false, true, true, false, false, false, false, true, false, true, true, false, true, false, false, false, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, false, false, true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    exact contains_top (by decide +kernel : (17968189696-1 : ℕ) ∣ 2^2^7-1)
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 173) (r := 52) (k := 102502937708928322820782963300096) (n := 102502937708928322820782963300096^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 173 2 102502937708928322820782963300096 52
        [true, false, true, false, false, false, false, true, true, false, true, true, true, false, false, false, true, false, false, true, true, false, true, true, false, true, false, true, true, false, false, true, true, false, true, false, true, true, true, false, true, false, false, false, true, false, true, false, false, true, false, false, false, true, true, false, true, false, false, false, false, false, true, true, false, true, false, true, true, false, false, true, false, true, true, true, true, true, false, false, true, false, false, true, false, true, false, false, true, false, false, false, false, false, true, false, true, true, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 13) (r := 3) (k := 1071795132671679535640578816) (n := 1071795132671679535640578816^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 13 2 1071795132671679535640578816 3
        [true, true, false, true, true, true, false, true, true, false, true, false, false, true, false, false, false, true, false, true, true, true, false, false, true, false, true, false, false, true, false, false, false, false, true, false, true, false, true, false, true, false, false, true, true, true, true, false, false, true, false, false, true, true, true, false, true, true, true, true, false, true, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, false, true, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 337) (r := 104) (k := 6114258118699015378931741631180167992730248335616) (n := 6114258118699015378931741631180167992730248335616^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 337 2 6114258118699015378931741631180167992730248335616 104
        [true, false, false, false, false, true, false, true, true, true, false, true, true, true, true, true, true, false, false, true, true, false, true, false, false, false, false, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, true, true, true, false, true, true, true, true, true, true, false, false, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    exact contains_top (by decide +kernel : (1208907372870555465220096-1 : ℕ) ∣ 2^2^7-1)
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 13) (r := 3) (k := 6896440834643288326062102715654444079563818496) (n := 6896440834643288326062102715654444079563818496^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 13 2 6896440834643288326062102715654444079563818496 3
        [true, false, false, true, true, false, true, false, true, false, false, true, true, true, true, true, true, false, true, false, false, false, false, true, false, false, false, false, true, true, false, true, false, true, true, false, true, false, false, false, true, false, true, true, true, false, false, false, false, true, true, true, false, true, false, false, true, true, true, true, false, true, true, true, true, false, false, false, false, false, false, true, true, true, false, false, false, false, true, false, true, false, true, false, false, false, false, false, true, false, false, false, true, true, false, true, false, true, true, false, true, false, false, false, true, false, true, true, true, false, false, false, false, true, true, true, false, true, false, false, true, true, true, true, false, true, true, false, true, true, true, false, false, true, true, true, false, false, true, false, false, false, true, true, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 5199971527094431555481544637873267530155860618274412208830631471721164673554579457) (r := 2805182336428268742106571521086633038524949374177908929771133753976877290814520435) (k := 72110828084930709353859584350657404975616) (n := 72110828084930709353859584350657404975616^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 5199971527094431555481544637873267530155860618274412208830631471721164673554579457 2 72110828084930709353859584350657404975616 2805182336428268742106571521086633038524949374177908929771133753976877290814520435
        [true, true, false, true, false, false, true, true, true, true, true, false, true, false, true, false, false, false, true, false, true, false, false, false, false, true, false, false, true, true, true, true, true, true, true, true, false, true, false, true, false, false, false, false, true, false, true, true, false, false, false, false, true, true, true, true, true, false, true, true, true, false, true, false, true, true, false, true, false, false, true, false, true, true, true, false, true, false, true, false, false, false, true, false, true, false, false, false, false, true, false, false, true, true, true, true, true, true, true, true, false, true, false, true, false, false, false, false, true, false, true, true, false, false, false, false, true, true, true, true, true, false, true, true, true, false, true, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 169225163549949473729252915226331421987634225377261244441712803644907499117675504227743505753972030376679460978876863066669057) (r := 137610118368870704575887368734712949644867759080543680891182872468590678659942389943496237986575326565550468223553502967266036) (k := 411369862228566123880278864766078120783549026323861987005628416) (n := 411369862228566123880278864766078120783549026323861987005628416^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 169225163549949473729252915226331421987634225377261244441712803644907499117675504227743505753972030376679460978876863066669057 2 411369862228566123880278864766078120783549026323861987005628416 137610118368870704575887368734712949644867759080543680891182872468590678659942389943496237986575326565550468223553502967266036
        [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 439111828096) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 2504996503626651345699537600186496) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 26192840126890938988894911616) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 149422012207146845024402788947166712311191793484416) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 29543628796752494332506496) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 168537220145884147962258162032983084781942912896) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 1762265319061581273325843431783405746924416) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 10053175934392535997080449746766982145935454893422323401985913216) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 120394363691602816) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 686812426374844386009862120606332639616) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 7181474327470576979158240181865856) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 40968079040918900528255683465167327681345632362176451456) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 8100183512607208638603633279616) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 46209029407938078035848056091717203236258762028812416) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 483172618384347168776659774596078837474495331456) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 2756349618163942342071526470219330863826145216313852363386291727549056) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 42007936) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 239642213137582856797331211136) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 2505756062844609804416896) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 14294559551260933112169315389644235961951911296) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 2826311565193382571136) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 16123229063730173636030038408526239090078336) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 168588323610078834825036358151017031296) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 961743989060026498966940160243405082929111216015915024493696) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 11517609594496) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 65704383071423054928121879475360896) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 687020680042546582345611020416) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 3919239454086068857895246385586487683340089183129216) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 774909626010026053206080896) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 4420618575006347817005807840734498655000407655296) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 46223040802440584695823993568771396589369216) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 263688081688510885407258752315056075422254925873595533670607814016) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact contains_top (by decide +kernel : (281470681808896-1 : ℕ) ∣ 2^2^7-1)
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 1481) (r := 1455) (k := 1605702758824683512593403601719543296) (n := 1605702758824683512593403601719543296^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 1481 2 1605702758824683512593403601719543296 1455
        [true, false, false, true, true, false, true, false, true, false, false, true, true, true, true, true, true, false, true, false, false, false, false, true, false, false, false, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true, false, true, true, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, true, false, false, false, true, false, false, true, true, true, true, true, true, false, true, true, false, true, true, false, true, true, true, false, true, false, false, false, true, true, true, false, true, true, false, true, true, true, false, false, true, true, true, false, false, true, false, false, false, true, true, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 521) (r := 411) (k := 16789610521337091891881638345216) (n := 16789610521337091891881638345216^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 521 2 16789610521337091891881638345216 411
        [true, true, false, true, false, false, true, true, true, true, true, false, true, false, true, false, false, false, true, false, true, false, false, false, false, true, false, true, false, false, false, false, true, true, false, false, true, false, false, false, true, true, true, true, false, true, false, true, false, false, true, true, true, false, false, false, false, false, false, false, true, false, false, true, true, true, true, true, false, true, false, false, false, false, false, false, true, false, true, true, false, false, false, false, true, true, true, true, true, false, true, true, true, false, true, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 37) (r := 9) (k := 95779509824781127660642187715133862591473939623510016) (n := 95779509824781127660642187715133862591473939623510016^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 37 2 95779509824781127660642187715133862591473939623510016 9
        [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    exact contains_top (by decide +kernel : (18937466058718348867136663296-1 : ℕ) ∣ 2^2^7-1)
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 1129) (r := 209) (k := 108032358113511738843807481863142157345225407165696) (n := 108032358113511738843807481863142157345225407165696^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 1129 2 108032358113511738843807481863142157345225407165696 209
        [true, false, false, true, false, false, true, true, true, true, false, true, false, true, true, false, false, true, true, false, false, true, false, false, true, true, true, true, false, true, true, false, false, false, false, true, true, true, true, false, false, false, true, true, false, true, true, true, true, false, false, false, false, false, true, false, false, false, true, true, true, true, false, false, true, true, false, false, false, false, false, false, false, false, false, true, true, false, true, false, true, false, true, false, true, true, false, false, false, false, false, true, true, false, false, false, false, false, true, false, false, false, true, true, true, true, false, true, false, false, false, false, false, false, true, true, true, true, false, true, true, false, true, true, true, false, true, false, true, true, true, false, true, true, false, false, false, false, false, true, false, true, true, false, true, false, true, false, true, true, true, false, true, true, true, false, true, false, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 181) (r := 129) (k := 1129612069518473596201865639773163083778550016) (n := 1129612069518473596201865639773163083778550016^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 181 2 1129612069518473596201865639773163083778550016 129
        [true, true, false, false, true, false, true, false, true, false, false, true, true, true, false, true, false, false, true, true, true, true, true, false, false, false, false, true, false, false, false, false, false, false, true, true, true, false, true, false, true, false, true, true, true, true, true, false, true, true, true, false, false, true, true, false, false, true, false, false, true, false, false, true, false, false, true, true, false, false, true, false, false, true, false, true, false, false, true, true, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, true, true, true, true, false, true, false, true, true, true, false, true, false, true, false, true, true, true, true, false, true, false, false, true, false, false, true, false, false, false, false, true, false, false, true, true, false, false, true, true, true, false, true, false, false, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 3061) (r := 2059) (k := 6444085773945615574128568287677635555544626586683709300672970370816) (n := 6444085773945615574128568287677635555544626586683709300672970370816^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 3061 2 6444085773945615574128568287677635555544626586683709300672970370816 2059
        [true, true, true, true, false, true, false, false, true, true, false, false, false, false, true, false, true, true, false, true, false, false, false, true, true, false, true, true, false, false, false, false, false, true, true, true, false, false, true, false, false, true, false, true, false, false, true, true, true, false, false, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, true, true, true, false, true, true, false, false, true, false, false, false, false, true, false, true, true, true, false, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, true, false, false, true, true, false, false, false, false, true, false, true, true, false, true, false, false, false, true, true, false, true, true, false, false, false, false, false, true, true, true, false, false, true, false, false, true, false, true, false, false, true, true, true, false, false, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, true, true, true, false, true, true, false, false, true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    exact contains_top (by decide +kernel : (77172787126317404416-1 : ℕ) ∣ 2^2^7-1)
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 193817214362638602379086948320329344059734473793015171632477611594865395675950022657) (r := 55740463379686999211126975263305221248140738996949651595034478458951190771029445158) (k := 440246765306275251432321619308659221993216) (n := 440246765306275251432321619308659221993216^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 193817214362638602379086948320329344059734473793015171632477611594865395675950022657 2 440246765306275251432321619308659221993216 55740463379686999211126975263305221248140738996949651595034478458951190771029445158
        [true, false, true, false, false, false, false, true, true, false, true, true, true, false, false, false, true, false, false, true, true, false, true, true, false, true, false, true, true, false, true, false, false, true, false, true, false, false, false, false, false, true, false, false, false, false, true, false, true, true, true, false, false, false, false, true, true, true, false, true, true, true, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, true, true, false, true, true, false, true, true, false, true, true, false, false, false, false, false, true, true, false, false, false, true, true, true, false, false, true, false, true, false, true, true, true, false, false, true, false, false, true, false, true, false, false, true, false, false, false, false, false, true, false, true, true, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 37) (r := 9) (k := 4603325043908639843640431956576013056) (n := 4603325043908639843640431956576013056^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 37 2 4603325043908639843640431956576013056 9
        [true, true, false, true, true, true, false, true, true, false, true, false, false, true, false, false, false, true, false, true, true, true, false, false, true, false, true, false, false, true, false, true, false, false, false, false, true, false, false, false, false, true, false, false, false, false, true, false, true, false, true, false, true, false, true, true, true, false, false, true, true, false, false, true, true, false, true, true, false, true, true, true, false, false, false, false, false, false, false, true, false, false, false, false, true, true, true, false, true, false, true, true, false, true, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, false, true, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 101) (r := 37) (k := 26260538665229015238611893101172257043742550344155105382656) (n := 26260538665229015238611893101172257043742550344155105382656^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 101 2 26260538665229015238611893101172257043742550344155105382656 37
        [true, false, false, false, false, true, false, true, true, true, false, true, true, true, true, true, true, false, false, true, true, false, true, false, false, false, true, false, false, false, false, false, false, true, true, false, false, true, false, true, true, true, false, true, true, true, true, true, true, false, false, true, true, false, true, false, false, false, false, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, true, true, true, false, true, true, true, true, true, true, false, false, true, true, false, true, false, false, false, true, false, false, false, false, false, false, true, true, false, false, true, false, true, true, true, false, true, true, true, true, true, true, false, false, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    exact contains_top (by decide +kernel : (5192217631581220737344928932233216-1 : ℕ) ∣ 2^2^7-1)
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 3581) (r := 1538) (k := 29619987850488308020978603954790727274441866460468758016) (n := 29619987850488308020978603954790727274441866460468758016^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 3581 2 29619987850488308020978603954790727274441866460468758016 1538
        [true, false, false, true, true, false, true, false, true, false, false, true, true, true, true, true, true, false, true, false, false, false, false, true, false, false, false, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true, false, true, true, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, true, false, false, true, true, true, false, true, false, true, false, false, true, true, true, true, false, true, true, false, false, false, true, false, true, false, true, true, false, false, false, false, true, false, false, true, true, true, false, true, false, true, false, false, true, true, true, true, false, true, true, false, false, false, true, false, true, false, true, true, false, false, false, false, true, false, false, false, true, false, false, true, true, true, true, true, true, false, true, true, false, true, true, false, true, true, true, false, true, false, false, false, true, true, true, false, true, true, false, true, true, true, false, false, true, true, true, false, false, true, false, false, false, true, true, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 3557) (r := 530) (k := 309713648384366535185838915516086534821151507462656) (n := 309713648384366535185838915516086534821151507462656^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 3557 2 309713648384366535185838915516086534821151507462656 530
        [true, true, false, true, false, false, true, true, true, true, true, false, true, false, true, false, false, false, true, false, true, false, false, false, false, true, false, true, false, false, false, false, true, true, false, false, true, false, false, false, true, true, true, true, false, true, false, true, false, false, true, true, true, false, false, false, false, false, false, false, true, false, true, false, true, true, false, false, false, true, true, true, true, true, true, true, false, true, false, true, false, false, true, true, true, false, false, false, false, false, false, false, true, false, true, false, true, true, false, false, false, true, true, true, true, true, true, true, false, true, false, true, false, false, true, true, true, false, false, false, false, false, false, false, true, false, false, true, true, true, true, true, false, true, false, false, false, false, false, false, true, false, true, true, false, false, false, false, true, true, true, true, true, false, true, true, true, false, true, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 13) (r := 3) (k := 1766820105243087041267848467410591083712559083657179364930612997358944256) (n := 1766820105243087041267848467410591083712559083657179364930612997358944256^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 13 2 1766820105243087041267848467410591083712559083657179364930612997358944256 3
        [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    exact contains_top (by decide +kernel : (4294967296-1 : ℕ) ∣ 2^2^7-1)
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 13) (r := 3) (k := 24501453545082320882880960349696) (n := 24501453545082320882880960349696^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 13 2 24501453545082320882880960349696 3
        [true, false, false, true, true, false, true, false, true, false, true, false, false, false, false, false, false, false, true, true, true, false, true, true, true, false, true, false, true, true, false, true, false, false, false, false, true, false, false, true, true, true, false, false, false, true, false, true, true, true, false, true, true, true, false, true, true, false, true, false, true, true, true, true, false, true, false, true, true, true, false, false, false, false, false, true, true, false, false, true, true, true, true, false, false, true, true, false, true, false, true, false, false, false, true, true, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 157) (r := 130) (k := 256193034462788132218518016) (n := 256193034462788132218518016^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 157 2 256193034462788132218518016 130
        [true, true, false, true, false, false, true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, false, false, false, false, true, true, true, false, true, false, false, false, false, true, true, true, false, true, false, true, false, true, true, false, true, true, false, false, false, false, false, true, false, false, true, true, false, false, false, true, false, true, false, false, false, false, true, true, true, false, true, false, true, true, true, false, true, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 2135987034926263609691240511096103813745188030632278734458625930616940299200569731599498379001857) (r := 1411492322130588315543680594900306679482516105536753563163084370672996596880444170000284287202654) (k := 1461501636990620551282746369252908412228459298816) (n := 1461501636990620551282746369252908412228459298816^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 2135987034926263609691240511096103813745188030632278734458625930616940299200569731599498379001857 2 1461501636990620551282746369252908412228459298816 1411492322130588315543680594900306679482516105536753563163084370672996596880444170000284287202654
        [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    exact contains_top (by decide +kernel : (288967209123367727869696-1 : ℕ) ∣ 2^2^7-1)
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 13) (r := 3) (k := 1648468117238197175638846532261441702412580096) (n := 1648468117238197175638846532261441702412580096^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 13 2 1648468117238197175638846532261441702412580096 3
        [true, false, false, true, false, false, true, true, true, true, false, true, false, true, true, false, true, true, true, true, true, false, false, false, true, true, false, false, true, false, true, true, true, true, true, false, true, true, true, true, false, true, false, true, false, true, true, false, true, false, true, false, false, true, true, true, true, false, true, false, true, false, false, false, false, true, false, true, false, false, true, true, false, false, false, false, false, false, false, false, true, true, false, false, false, true, false, false, true, false, false, false, true, false, true, false, false, true, true, true, true, true, false, false, true, true, true, false, false, true, true, true, true, false, false, true, true, true, false, true, false, false, false, false, false, false, false, false, true, false, true, false, true, true, false, false, true, true, true, false, true, false, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 929) (r := 521) (k := 17236775295528450230777547276354451138816) (n := 17236775295528450230777547276354451138816^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 929 2 17236775295528450230777547276354451138816 521
        [true, true, false, false, true, false, true, false, true, false, false, true, true, true, true, false, false, false, false, false, true, false, false, false, true, false, true, false, true, true, false, false, true, false, true, false, true, true, true, false, false, false, true, true, false, false, false, true, false, false, false, true, true, false, false, false, false, true, false, true, true, false, true, true, false, true, true, false, true, false, true, false, false, true, true, false, true, false, true, true, true, false, true, false, true, true, true, true, false, true, false, true, false, false, true, true, false, false, true, false, false, false, false, false, true, true, false, false, false, true, false, true, false, false, true, false, true, true, true, true, true, false, true, false, false, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 37) (r := 16) (k := 98330445883037373888917874074683368049805244561677102902095616) (n := 98330445883037373888917874074683368049805244561677102902095616^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 37 2 98330445883037373888917874074683368049805244561677102902095616 16
        [true, true, true, true, false, true, false, false, true, true, false, false, false, false, true, true, true, true, false, false, false, true, true, false, false, true, true, true, false, false, true, false, false, true, false, false, true, true, true, true, false, true, false, false, false, false, false, false, false, false, true, true, true, false, false, true, true, false, false, false, true, true, false, false, true, false, true, true, true, false, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, true, false, false, true, true, false, false, false, false, true, true, true, true, false, false, false, true, true, false, false, true, true, true, false, false, true, false, false, true, false, false, true, true, true, true, false, true, false, false, false, false, false, false, false, false, true, true, true, false, false, true, true, false, false, false, true, true, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    exact contains_top (by decide +kernel : (1177581248041216-1 : ℕ) ∣ 2^2^7-1)
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 313) (r := 78) (k := 6717735028630035492705653065798326016) (n := 6717735028630035492705653065798326016^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 313 2 6717735028630035492705653065798326016 78
        [true, false, true, false, false, false, false, true, true, false, true, true, true, false, false, true, false, false, true, true, true, true, false, true, false, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, true, true, true, false, false, false, true, true, true, true, true, true, false, true, false, true, false, false, false, false, true, true, false, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, false, false, true, true, false, false, false, true, false, true, true, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 2153) (r := 279) (k := 70242237609903861727276613798656) (n := 70242237609903861727276613798656^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 2153 2 70242237609903861727276613798656 279
        [true, true, false, true, true, true, false, true, true, false, true, false, false, true, false, true, false, false, true, true, true, false, true, false, false, true, false, false, true, false, false, false, true, false, false, false, false, true, true, true, false, true, false, false, false, false, true, false, false, true, true, true, true, false, false, true, true, false, false, true, false, false, true, true, true, true, false, true, true, false, true, true, false, true, false, true, true, false, false, false, false, true, false, false, true, true, false, false, false, false, true, false, false, false, true, false, true, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 157) (r := 153) (k := 400710134325177370889049551282654669739562285171200256) (n := 400710134325177370889049551282654669739562285171200256^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 157 2 400710134325177370889049551282654669739562285171200256 153
        [true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, false, false, false, false, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    exact contains_top (by decide +kernel : (79228162495817593524129366016-1 : ℕ) ∣ 2^2^7-1)
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 353) (r := 337) (k := 451972042980017187025132025675845301642373972706816) (n := 451972042980017187025132025675845301642373972706816^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 353 2 451972042980017187025132025675845301642373972706816 337
        [true, false, false, true, true, false, true, false, true, false, true, false, false, false, false, false, false, false, true, true, true, false, true, true, true, false, true, false, true, true, false, true, false, false, false, false, true, false, false, true, true, true, false, false, false, true, false, true, true, true, false, true, true, true, false, true, true, false, true, false, true, true, true, true, true, true, true, true, false, true, true, false, true, false, true, true, true, false, true, false, false, false, true, false, false, false, true, false, false, true, false, true, false, false, false, false, false, false, false, false, true, false, false, true, false, true, false, false, false, true, false, true, true, true, false, true, true, true, false, true, true, false, true, false, true, true, true, true, false, true, false, true, true, true, false, false, false, false, false, true, true, false, false, true, true, true, true, false, false, true, true, false, true, false, true, false, false, false, true, true, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 37) (r := 16) (k := 4725927340202103898923895579589034349886880256) (n := 4725927340202103898923895579589034349886880256^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 37 2 4725927340202103898923895579589034349886880256 16
        [true, true, false, true, false, false, true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, false, false, false, false, true, true, true, false, true, false, false, false, false, true, true, true, false, true, false, true, false, true, true, false, true, true, false, false, false, false, false, true, false, false, true, true, false, false, false, true, false, true, true, true, true, false, false, false, true, false, true, false, true, false, false, true, false, false, true, true, true, true, true, false, true, true, false, false, true, true, true, false, true, false, false, false, false, true, true, true, false, true, false, true, false, true, true, false, true, true, false, false, false, false, false, true, false, false, true, true, false, false, false, true, false, true, false, false, false, false, true, true, true, false, true, false, true, true, true, false, true, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 41) (r := 18) (k := 26959946660873538060741835960174461801791452538186943042387869433856) (n := 26959946660873538060741835960174461801791452538186943042387869433856^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 41 2 26959946660873538060741835960174461801791452538186943042387869433856 18
        [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 28778071877862016) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 164169955858179849243110595703422322816) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 1716600163396051468515205822512256) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 9792670414019782782364285579230464824738576569588105856) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 1936200800452768221069478162816) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 11045423796700809405002513165155612427354192682399616) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 115493582215338851909955800988789062436185385856) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 658854991212283631640661435053867708898171907350218808795950794371456) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 7890285413256573686656) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 45011625987328176525928333798177222202448256) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 470652282999439203483093586798942539136) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 2684924996104701983920292727256671154252348708119958099006336) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 530861726865738632548166314246128256) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 3028401160308037820235374052082870348494690487082279241856) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 31665683891054960400115951647703218771566000537566336) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 180642884925610289272341630278764286822574079041560942339247400948382417536) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 2753074036096) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 15705431722397767685926695584154496) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 164219735090647192752070047616) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 936822549310987773372240422691114292238442410540416) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 185227981048078713564474496) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 1056668063149684389584500627179584131246463840896) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 11048772964433736597928407804143203179980416) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 63029815811026956662796357281872038919925161764035022960243289216) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 754829579994418816) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 4306068153351852750824323615176726975616) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 45025274307948375367184309444937856) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 256855196102438694739880762372181643303059424794739363456) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 50785252159819077448966923615616) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 289714079550191016883109628458216838352761716505068416) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 3029319425069548599210217066516571018277490243456) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 17281325809619937896935516850471830014948321076977830490170624307101056) divisibility
  · intro divisibility strict_top contains_top order_squared
    exact contains_top (by decide +kernel : (18446744073709551616-1 : ℕ) ∣ 2^2^7-1)
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 11073972019907561272812231077040569762708504003459020709624395163216620803600941057) (r := 3262955913672895632488304030981769569333446055822543692879166174100265851931550487) (k := 105232941705093283364833891845893708924416) (n := 105232941705093283364833891845893708924416^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 11073972019907561272812231077040569762708504003459020709624395163216620803600941057 2 105232941705093283364833891845893708924416 3262955913672895632488304030981769569333446055822543692879166174100265851931550487
        [true, false, false, true, true, false, true, false, true, false, true, false, false, false, false, false, false, false, true, true, true, false, true, true, true, false, true, false, true, true, false, true, true, false, true, false, false, true, false, false, false, true, true, false, false, true, true, false, false, false, false, true, true, false, false, true, false, true, false, true, true, true, false, false, false, true, true, false, false, true, false, true, true, true, false, true, true, true, true, true, true, true, false, false, false, true, false, false, false, true, false, true, false, false, true, false, false, true, false, true, true, false, true, true, true, false, false, true, true, false, false, true, true, true, true, false, false, true, true, false, true, false, true, false, false, false, true, true, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 89) (r := 67) (k := 1100340704736868991318246932230355456) (n := 1100340704736868991318246932230355456^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 89 2 1100340704736868991318246932230355456 67
        [true, true, false, true, false, false, true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, false, false, false, false, true, true, true, false, true, false, true, true, true, true, false, false, false, true, false, true, false, false, false, true, true, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, false, false, true, false, true, true, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, false, true, true, true, true, false, false, false, true, false, true, false, false, false, false, true, true, true, false, true, false, true, true, true, false, true, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 13) (r := 3) (k := 6277101735386680763495507056286727952657427581105975853056) (n := 6277101735386680763495507056286727952657427581105975853056^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 13 2 6277101735386680763495507056286727952657427581105975853056 3
        [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    exact contains_top (by decide +kernel : (1241104713090224429705535502364416-1 : ℕ) ∣ 2^2^7-1)
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 157) (r := 153) (k := 7080116653685218828606610938864747565934037509418153216) (n := 7080116653685218828606610938864747565934037509418153216^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 157 2 7080116653685218828606610938864747565934037509418153216 153
        [true, false, false, true, false, false, true, true, true, true, false, true, false, true, true, false, true, true, true, true, true, false, false, false, true, true, false, false, true, true, false, false, true, false, false, false, false, false, true, true, false, false, true, false, true, true, false, true, true, false, true, false, false, false, false, false, false, true, true, true, false, true, false, false, false, true, false, false, false, false, true, false, false, true, false, true, false, true, true, true, false, true, true, false, true, true, false, false, false, false, true, true, false, false, true, false, true, true, false, false, true, true, true, true, true, true, true, false, true, false, false, false, false, true, true, false, false, false, false, true, true, false, false, false, true, false, true, true, false, false, true, false, true, false, false, true, true, true, false, true, false, false, false, true, true, false, false, true, true, false, true, true, false, false, false, false, false, false, false, false, true, false, true, false, true, true, false, false, true, true, true, false, true, false, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 5480646142698318664520720403910435847104265688579782292458015347880255509727803401860800844110299137) (r := 4082897867391361634662689066551745417304004701138884212929655129519914489274590038665561535390504699) (k := 74031386200032204074281668433813789021594832333056) (n := 74031386200032204074281668433813789021594832333056^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 5480646142698318664520720403910435847104265688579782292458015347880255509727803401860800844110299137 2 74031386200032204074281668433813789021594832333056 4082897867391361634662689066551745417304004701138884212929655129519914489274590038665561535390504699
        [true, true, false, false, true, false, true, false, true, false, false, true, true, true, true, false, false, false, false, false, true, false, false, false, true, false, true, false, true, true, false, true, false, true, true, true, true, false, false, false, true, true, false, false, true, true, true, true, false, false, true, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, true, true, false, false, false, true, false, false, true, true, true, false, false, true, true, false, false, false, true, true, true, true, false, true, false, true, true, true, false, true, false, false, false, true, false, true, true, false, false, true, true, false, false, false, false, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, false, false, false, true, true, true, false, false, true, true, false, false, false, true, false, true, false, false, true, false, true, true, true, true, true, false, true, false, false, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 13) (r := 3) (k := 422326049367073807881663979869529201403728192611490256438204459192102656) (n := 422326049367073807881663979869529201403728192611490256438204459192102656^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 13 2 422326049367073807881663979869529201403728192611490256438204459192102656 3
        [true, true, true, true, false, true, false, false, true, true, false, false, false, false, true, true, true, true, false, false, false, true, true, false, false, true, true, true, false, false, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, true, false, true, true, false, false, true, true, true, true, false, false, false, false, true, true, true, false, false, true, true, false, false, false, true, true, false, false, true, false, true, true, true, false, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, true, false, false, true, true, false, false, false, false, true, true, true, true, false, false, false, true, true, false, false, true, true, true, false, false, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, true, false, true, true, false, false, true, true, true, true, false, false, false, false, true, true, true, false, false, true, true, false, false, false, true, true, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    exact contains_top (by decide +kernel : (5057672949897463733145856-1 : ℕ) ∣ 2^2^7-1)
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 832464001293092435614855871439833855213801595212830362769428595237360021549311873961191079937) (r := 248298626819557650780009504186386565835244277214613587019353425712931916453127045210676104244) (k := 28852452257877361153120061964631599431769331456) (n := 28852452257877361153120061964631599431769331456^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 832464001293092435614855871439833855213801595212830362769428595237360021549311873961191079937 2 28852452257877361153120061964631599431769331456 248298626819557650780009504186386565835244277214613587019353425712931916453127045210676104244
        [true, false, true, false, false, false, false, true, true, false, true, true, true, false, false, true, false, false, true, true, true, true, false, true, false, false, false, true, false, false, true, false, true, true, true, false, true, false, true, true, true, false, false, true, true, true, false, true, false, false, true, true, false, false, true, false, false, false, false, true, true, true, true, true, true, true, true, false, true, false, false, true, true, true, true, false, false, false, true, true, true, true, true, false, false, false, true, true, false, false, false, false, true, true, false, true, false, false, false, true, false, true, false, false, false, true, true, false, false, false, true, false, true, true, false, false, true, true, false, true, true, true, false, true, true, true, true, true, false, true, true, true, false, true, false, false, false, true, true, false, false, false, true, false, true, true, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 13) (r := 3) (k := 301688113402640529432662989138122167585536) (n := 301688113402640529432662989138122167585536^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 13 2 301688113402640529432662989138122167585536 3
        [true, true, false, true, true, true, false, true, true, false, true, false, false, true, false, true, false, false, true, true, true, false, true, false, false, true, false, false, true, false, false, true, false, true, true, false, false, true, false, false, true, true, true, false, false, true, true, true, true, false, true, true, false, false, true, true, true, true, false, true, true, true, false, false, false, true, true, false, false, false, true, false, true, false, false, true, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, true, false, true, false, false, true, true, false, true, true, false, false, false, true, true, false, false, false, false, true, false, false, true, true, false, false, false, false, true, false, false, false, true, false, true, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 2961968088618989526768237450170638220807329027886185978256115102004774923126697162022033950087110159687533760960048797224861697) (r := 2402338082573778536987420966399149869788494962557663877883063366597732894867683640665643871148548641581908866194600861688316369) (k := 1721036922503113971692907638171526209875755521904893141463060736) (n := 1721036922503113971692907638171526209875755521904893141463060736^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 2961968088618989526768237450170638220807329027886185978256115102004774923126697162022033950087110159687533760960048797224861697 2 1721036922503113971692907638171526209875755521904893141463060736 2402338082573778536987420966399149869788494962557663877883063366597732894867683640665643871148548641581908866194600861688316369
        [true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, false, false, false, false, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    exact contains_top (by decide +kernel : (340282366920938463463374607431768211456-1 : ℕ) ∣ 2^2^7-1)
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 13) (r := 3) (k := 1941205143757452242770874767385119893385096602219740994029056) (n := 1941205143757452242770874767385119893385096602219740994029056^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 13 2 1941205143757452242770874767385119893385096602219740994029056 3
        [true, false, false, true, true, false, true, false, true, false, true, false, false, false, false, false, false, false, true, true, true, false, true, true, true, false, true, false, true, true, false, true, true, false, true, false, false, true, false, false, false, true, true, false, false, true, true, false, false, false, false, true, true, false, false, true, false, true, false, true, true, true, false, true, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, false, true, false, true, false, true, false, true, true, true, true, true, true, true, false, false, false, true, false, false, false, true, false, true, false, false, true, false, false, true, false, true, true, false, true, true, true, false, false, true, true, false, false, true, true, true, true, false, false, true, true, false, true, false, true, false, false, false, true, true, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    apply not_order_of_certificate (w := 411996762265639142770366897609927112402670230120073847181576027530961236723205202890397042996273122422189981697) (r := 396126878026512807623620286138823322525406114695469874282592754227604100230864054965690025877682585742160080308) (k := 20297703374166229616474325006177763232573806344580020736) (n := 20297703374166229616474325006177763232573806344580020736^2+1)
    · decide +kernel
    · exact FermatCertificates.pow_eq_of_bits 411996762265639142770366897609927112402670230120073847181576027530961236723205202890397042996273122422189981697 2 20297703374166229616474325006177763232573806344580020736 396126878026512807623620286138823322525406114695469874282592754227604100230864054965690025877682585742160080308
        [true, true, false, true, false, false, true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, false, false, false, false, true, true, true, false, true, false, true, true, true, true, false, false, false, true, false, true, false, false, false, true, true, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, false, true, true, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, false, true, true, true, true, false, false, false, true, false, true, false, false, false, false, true, true, true, false, true, false, true, true, true, false, true, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · decide +kernel
    · exact order_squared
  · intro divisibility strict_top contains_top order_squared
    exact (by decide +kernel : ¬ (115792089237316195423570985008687907853269984665640564039457584007913129639936 - 1 : ℕ) < 2^2^8-1) strict_top

private theorem exclude_t8 (k : ℕ) (hk : 1 < k)
    (horder : orderOf (2 : ZMod (k - 1)) = 2 ^ 8) (hdyadic : 2 ^ 8 ∣ k)
    (hbase : 65535 ∣ k - 1) (hcap : k - 1 ∣ (2 : ℕ) ^ 2 ^ 8 - 1)
    (hbound : k - 1 < (2 : ℕ) ^ 2 ^ 8 - 1)
    (hsquared : orderOf (2 : ZMod (k ^ 2 + 1)) ∣ k) : False := by
  have hlast : ¬ k - 1 ∣ (2 : ℕ) ^ 2 ^ 7 - 1 := by
    intro hd
    have hh := orderOf_dvd_of_pow_eq_one (two_pow_eq_one_from_divisor hd)
    rw [horder] at hh
    exact (by decide +kernel : ¬ (2^8 : ℕ) ∣ 2^7) hh
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, hd⟩ := finite_choices_t8 (k - 1) hbase hcap
  have hkeq : k = 65535 * ((if b0 then 65537 else 1) * (if b1 then 641 else 1) * (if b2 then 6700417 else 1) * (if b3 then 274177 else 1) * (if b4 then 67280421310721 else 1) * (if b5 then 59649589127497217 else 1) * (if b6 then 5704689200685129054721 else 1)) + 1 := by omega
  rw [hkeq] at hdyadic hbound hlast hsquared
  exact checked_t8 b0 b1 b2 b3 b4 b5 b6 hdyadic hbound hlast hsquared

end FermatFiniteTiers

namespace OMA.R_OeisA1146_conjecture_R2_H2_R1_H2_R1

private theorem dyadic_or_odd_prime (n : ℕ) (hn : n ≠ 0) :
    (∃ e : ℕ, n = 2 ^ e) ∨ ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ n := by
  obtain ⟨e, u, hu, hex⟩ := Nat.exists_eq_two_pow_mul_odd hn
  by_cases hunit : u = 1
  · exact Or.inl ⟨e, by simpa [hunit] using hex⟩
  · have hd : u.minFac ∣ u := Nat.minFac_dvd u
    refine Or.inr ⟨u.minFac, Nat.minFac_prime hunit, ?_, ?_⟩
    · intro heq
      exact hu.not_two_dvd_nat (heq ▸ hd)
    · rw [hex]
      exact dvd_mul_of_dvd_right hd _

private theorem odd_order_prime_ge_five {k q : ℕ} (hk : 1 < k)
    (hbase : 65535 ∣ k - 1) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqk : q ∣ k) : 5 ≤ q := by
  have hq3 : q ≠ 3 := by
    intro heq
    have h3k : 3 ∣ k := heq ▸ hqk
    have h3prev : 3 ∣ k - 1 := (by decide : 3 ∣ 65535).trans hbase
    have h1 := Nat.mod_eq_zero_of_dvd h3k
    have h2 := Nat.mod_eq_zero_of_dvd h3prev
    omega
  have hq4 : q ≠ 4 := by
    intro heq
    exact (by decide : ¬ Nat.Prime 4) (heq ▸ hq)
  have hmin := hq.two_le
  omega

/-- The tail where both remaining orders are powers of two. -/
def H1 : Prop :=
  ∀ k t : ℕ, 9 ≤ t → 1 < k →
    orderOf (2 : ZMod (k - 1)) = 2 ^ t →
    2 ^ t ∣ k →
    65535 ∣ k - 1 →
    k - 1 ∣ 2 ^ 2 ^ t - 1 →
    k - 1 < 2 ^ 2 ^ t - 1 →
    (∃ q : ℕ, q.Prime ∧ q ∣ k - 1 ∧ q ∣ 2 ^ 2 ^ (t - 1) + 1 ∧ 2 ^ (t + 1) ∣ q - 1) →
    orderOf (2 : ZMod (k + 1)) ∣ k →
    orderOf (2 : ZMod (k ^ 2 + 1)) ∣ k →
    (∃ a b : ℕ, orderOf (2 : ZMod (k + 1)) = 2 ^ a ∧
      orderOf (2 : ZMod (k ^ 2 + 1)) = 2 ^ b) →
    False

/-- The tail where an odd prime at least five divides one remaining order. -/
def H2 : Prop :=
  ∀ k t : ℕ, 9 ≤ t → 1 < k →
    orderOf (2 : ZMod (k - 1)) = 2 ^ t →
    2 ^ t ∣ k →
    65535 ∣ k - 1 →
    k - 1 ∣ 2 ^ 2 ^ t - 1 →
    k - 1 < 2 ^ 2 ^ t - 1 →
    (∃ q : ℕ, q.Prime ∧ q ∣ k - 1 ∧ q ∣ 2 ^ 2 ^ (t - 1) + 1 ∧ 2 ^ (t + 1) ∣ q - 1) →
    orderOf (2 : ZMod (k + 1)) ∣ k →
    orderOf (2 : ZMod (k ^ 2 + 1)) ∣ k →
    (∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧
      (q ∣ orderOf (2 : ZMod (k + 1)) ∨ q ∣ orderOf (2 : ZMod (k ^ 2 + 1)))) →
    False

theorem main : H1 → H2 → OMA.R_OeisA1146_conjecture_R2_H2_R1.H2 := by
  intro hDyadic hOdd k t ht hk hord htwodvd hbase hcap hbound htop hplus hsq
  by_cases atSeven : t = 7
  · subst t
    exact FermatFiniteTiers.exclude_t7 k hk hord htwodvd hbase hcap hbound hsq
  by_cases atEight : t = 8
  · subst t
    exact FermatFiniteTiers.exclude_t8 k hk hord htwodvd hbase hcap hbound hsq
  have htail : 9 ≤ t := by omega
  have hplusNe : orderOf (2 : ZMod (k + 1)) ≠ 0 := by
    intro heq
    rw [heq] at hplus
    exact (by omega : k ≠ 0) (Nat.zero_dvd.mp hplus)
  have hsqNe : orderOf (2 : ZMod (k ^ 2 + 1)) ≠ 0 := by
    intro heq
    rw [heq] at hsq
    exact (by omega : k ≠ 0) (Nat.zero_dvd.mp hsq)
  have useOdd (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
      (hd : q ∣ orderOf (2 : ZMod (k + 1)) ∨ q ∣ orderOf (2 : ZMod (k ^ 2 + 1))) :
      False := by
    have hqk : q ∣ k := hd.elim (fun h => h.trans hplus) (fun h => h.trans hsq)
    exact hOdd k t htail hk hord htwodvd hbase hcap hbound htop hplus hsq
      ⟨q, hq, odd_order_prime_ge_five hk hbase hq hq2 hqk, hd⟩
  rcases dyadic_or_odd_prime _ hplusNe with ⟨a, ha⟩ | ⟨q, hq, hq2, hd⟩
  · rcases dyadic_or_odd_prime _ hsqNe with ⟨b, hb⟩ | ⟨q, hq, hq2, hd⟩
    · exact hDyadic k t htail hk hord htwodvd hbase hcap hbound htop hplus hsq ⟨a, b, ha, hb⟩
    · exact useOdd q hq hq2 (Or.inr hd)
  · exact useOdd q hq hq2 (Or.inl hd)

end OMA.R_OeisA1146_conjecture_R2_H2_R1_H2_R1
