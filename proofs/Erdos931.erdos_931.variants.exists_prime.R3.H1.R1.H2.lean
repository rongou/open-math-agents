import OMAReductions.R_Erdos931_erdos_931_variants_exists_prime_R3_H1_R1
import Mathlib

-- Step Erdos931.erdos_931.variants.exists_prime.R3.H1.R1.H2: hypothesis H2 of reduction Erdos931.erdos_931.variants.exists_prime.R3.H1.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Finset


namespace OMA.AuxStep

structure Good (a b n : ℕ) : Prop where
  low : a < n
  high : n < 100000
  base : n ∣ b.factorial ^ 18
  odd : 2*n+1 ∣ (2*b-1).factorial ^ 18
  run : ∀ i : ℕ, 1 ≤ i → i ≤ a →
    (b ≤ 2*i → (n+i) ∣ (2*a+b-2).factorial ^ 18) ∧ ¬ (n+i).Prime

lemma primeTest {x : ℕ} (hx : 2 ≤ x) (hu : x < 100080)
    (h : Nat.gcd x (min 317 (x-1)).factorial = 1) : x.Prime := by
  by_contra hn
  have sq := Nat.minFac_sq_le_self (by omega : 0 < x) hn
  have hp := Nat.minFac_prime (by omega : x ≠ 1)
  have hl : x.minFac ≤ min 317 (x-1) := by
    have := hp.two_le
    apply le_min
    · nlinarith
    · have : x.minFac < x := by nlinarith
      omega
  have hd := Nat.dvd_gcd (Nat.minFac_dvd x) (Nat.dvd_factorial hp.pos hl)
  rw [h] at hd
  exact hp.ne_one (Nat.eq_one_of_dvd_one hd)


def failRun (a b n : ℕ) : ℕ → Bool
  | 0 => false
  | i+1 =>
    let x := n+(i+1)
    (if b ≤ 2*(i+1) ∧ 2*a+b-2 < x then
      (2*a+b-2).factorial ^ 18 % x != 0
    else Nat.gcd x (min 317 (x-1)).factorial == 1) || failRun a b n i

lemma runFalse {a b n : ℕ} (g : Good a b n) (ha : a ≤ 80) (i : ℕ) (hi : i ≤ a) :
    failRun a b n i = false := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [failRun, ih (by omega), Bool.or_false]
    obtain ⟨hd,hp⟩ := g.run (i+1) (by omega) hi
    have := g.low
    have := g.high
    split
    · rename_i h
      simp [Nat.mod_eq_zero_of_dvd (hd h.1)]
    · by_contra! h
      exact hp (primeTest (by omega) (by omega) (by simpa using h))

def reject (a b n : ℕ) : Bool :=
  n ≤ a || b.factorial ^ 18 % n != 0 ||
    (2*b-1).factorial ^ 18 % (2*n+1) != 0 || failRun a b n a

lemma rejectFalse {a b n : ℕ} (g : Good a b n) (ha : a ≤ 80) : reject a b n = false := by
  simp [reject, Nat.not_le.mpr g.low, Nat.mod_eq_zero_of_dvd g.base,
    Nat.mod_eq_zero_of_dvd g.odd, runFalse g ha a le_rfl]

def allSmall (n : ℕ) : Bool :=
  (79 : ℕ).factorial ^ 18 % n != 0 || (157 : ℕ).factorial ^ 18 % (2*n+1) != 0 ||
    (reject 3 4 n && reject 5 8 n && reject 9 14 n && reject 15 24 n && reject 25 40 n && reject 41 64 n && reject 65 79 n)

def checkRange : ℕ → ℕ → Bool
  | 0, l => allSmall l
  | d+1, l => checkRange d l && checkRange d (l + 2^d)

lemma checked {n d l : ℕ} (hl : l ≤ n) (hu : n < l+2^d)
    (h : checkRange d l = true) : allSmall n = true := by
  induction d generalizing l with
  | zero =>
    rw [pow_zero] at hu
    rwa [show n = l by omega]
  | succ d ih =>
    rw [checkRange, Bool.and_eq_true] at h
    rw [pow_succ] at hu
    by_cases hn : n < l+2^d
    · exact ih hl hn h.1
    · exact ih (by omega) (by omega) h.2


lemma merge {d l r : ℕ} (h : checkRange d l = true) (h' : checkRange d r = true)
    (e : l+2^d = r) : checkRange (d+1) l = true := by
  rw [checkRange, e, h, h', Bool.and_self]

lemma check4_7 : checkRange 7 4 = true := by decide +kernel
lemma check132_7 : checkRange 7 132 = true := by decide +kernel
lemma check4_8 : checkRange 8 4 = true := merge check4_7 check132_7 (by decide)
lemma check260_7 : checkRange 7 260 = true := by decide +kernel
lemma check388_7 : checkRange 7 388 = true := by decide +kernel
lemma check260_8 : checkRange 8 260 = true := merge check260_7 check388_7 (by decide)
lemma check4_9 : checkRange 9 4 = true := merge check4_8 check260_8 (by decide)
lemma check516_7 : checkRange 7 516 = true := by decide +kernel
lemma check644_7 : checkRange 7 644 = true := by decide +kernel
lemma check516_8 : checkRange 8 516 = true := merge check516_7 check644_7 (by decide)
lemma check772_7 : checkRange 7 772 = true := by decide +kernel
lemma check900_7 : checkRange 7 900 = true := by decide +kernel
lemma check772_8 : checkRange 8 772 = true := merge check772_7 check900_7 (by decide)
lemma check516_9 : checkRange 9 516 = true := merge check516_8 check772_8 (by decide)
lemma check4_10 : checkRange 10 4 = true := merge check4_9 check516_9 (by decide)
lemma check1028_9 : checkRange 9 1028 = true := by decide +kernel
lemma check1540_9 : checkRange 9 1540 = true := by decide +kernel
lemma check1028_10 : checkRange 10 1028 = true := merge check1028_9 check1540_9 (by decide)
lemma check4_11 : checkRange 11 4 = true := merge check4_10 check1028_10 (by decide)
lemma check2052_9 : checkRange 9 2052 = true := by decide +kernel
lemma check2564_9 : checkRange 9 2564 = true := by decide +kernel
lemma check2052_10 : checkRange 10 2052 = true := merge check2052_9 check2564_9 (by decide)
lemma check3076_9 : checkRange 9 3076 = true := by decide +kernel
lemma check3588_9 : checkRange 9 3588 = true := by decide +kernel
lemma check3076_10 : checkRange 10 3076 = true := merge check3076_9 check3588_9 (by decide)
lemma check2052_11 : checkRange 11 2052 = true := merge check2052_10 check3076_10 (by decide)
lemma check4_12 : checkRange 12 4 = true := merge check4_11 check2052_11 (by decide)
lemma check4100_9 : checkRange 9 4100 = true := by decide +kernel
lemma check4612_9 : checkRange 9 4612 = true := by decide +kernel
lemma check4100_10 : checkRange 10 4100 = true := merge check4100_9 check4612_9 (by decide)
lemma check5124_9 : checkRange 9 5124 = true := by decide +kernel
lemma check5636_9 : checkRange 9 5636 = true := by decide +kernel
lemma check5124_10 : checkRange 10 5124 = true := merge check5124_9 check5636_9 (by decide)
lemma check4100_11 : checkRange 11 4100 = true := merge check4100_10 check5124_10 (by decide)
lemma check6148_9 : checkRange 9 6148 = true := by decide +kernel
lemma check6660_9 : checkRange 9 6660 = true := by decide +kernel
lemma check6148_10 : checkRange 10 6148 = true := merge check6148_9 check6660_9 (by decide)
lemma check7172_9 : checkRange 9 7172 = true := by decide +kernel
lemma check7684_9 : checkRange 9 7684 = true := by decide +kernel
lemma check7172_10 : checkRange 10 7172 = true := merge check7172_9 check7684_9 (by decide)
lemma check6148_11 : checkRange 11 6148 = true := merge check6148_10 check7172_10 (by decide)
lemma check4100_12 : checkRange 12 4100 = true := merge check4100_11 check6148_11 (by decide)
lemma check4_13 : checkRange 13 4 = true := merge check4_12 check4100_12 (by decide)
lemma check8196_10 : checkRange 10 8196 = true := by decide +kernel
lemma check9220_10 : checkRange 10 9220 = true := by decide +kernel
lemma check8196_11 : checkRange 11 8196 = true := merge check8196_10 check9220_10 (by decide)
lemma check10244_10 : checkRange 10 10244 = true := by decide +kernel
lemma check11268_10 : checkRange 10 11268 = true := by decide +kernel
lemma check10244_11 : checkRange 11 10244 = true := merge check10244_10 check11268_10 (by decide)
lemma check8196_12 : checkRange 12 8196 = true := merge check8196_11 check10244_11 (by decide)
lemma check12292_10 : checkRange 10 12292 = true := by decide +kernel
lemma check13316_10 : checkRange 10 13316 = true := by decide +kernel
lemma check12292_11 : checkRange 11 12292 = true := merge check12292_10 check13316_10 (by decide)
lemma check14340_10 : checkRange 10 14340 = true := by decide +kernel
lemma check15364_10 : checkRange 10 15364 = true := by decide +kernel
lemma check14340_11 : checkRange 11 14340 = true := merge check14340_10 check15364_10 (by decide)
lemma check12292_12 : checkRange 12 12292 = true := merge check12292_11 check14340_11 (by decide)
lemma check8196_13 : checkRange 13 8196 = true := merge check8196_12 check12292_12 (by decide)
lemma check4_14 : checkRange 14 4 = true := merge check4_13 check8196_13 (by decide)
lemma check16388_10 : checkRange 10 16388 = true := by decide +kernel
lemma check17412_10 : checkRange 10 17412 = true := by decide +kernel
lemma check16388_11 : checkRange 11 16388 = true := merge check16388_10 check17412_10 (by decide)
lemma check18436_10 : checkRange 10 18436 = true := by decide +kernel
lemma check19460_10 : checkRange 10 19460 = true := by decide +kernel
lemma check18436_11 : checkRange 11 18436 = true := merge check18436_10 check19460_10 (by decide)
lemma check16388_12 : checkRange 12 16388 = true := merge check16388_11 check18436_11 (by decide)
lemma check20484_10 : checkRange 10 20484 = true := by decide +kernel
lemma check21508_10 : checkRange 10 21508 = true := by decide +kernel
lemma check20484_11 : checkRange 11 20484 = true := merge check20484_10 check21508_10 (by decide)
lemma check22532_10 : checkRange 10 22532 = true := by decide +kernel
lemma check23556_10 : checkRange 10 23556 = true := by decide +kernel
lemma check22532_11 : checkRange 11 22532 = true := merge check22532_10 check23556_10 (by decide)
lemma check20484_12 : checkRange 12 20484 = true := merge check20484_11 check22532_11 (by decide)
lemma check16388_13 : checkRange 13 16388 = true := merge check16388_12 check20484_12 (by decide)
lemma check24580_10 : checkRange 10 24580 = true := by decide +kernel
lemma check25604_10 : checkRange 10 25604 = true := by decide +kernel
lemma check24580_11 : checkRange 11 24580 = true := merge check24580_10 check25604_10 (by decide)
lemma check26628_10 : checkRange 10 26628 = true := by decide +kernel
lemma check27652_10 : checkRange 10 27652 = true := by decide +kernel
lemma check26628_11 : checkRange 11 26628 = true := merge check26628_10 check27652_10 (by decide)
lemma check24580_12 : checkRange 12 24580 = true := merge check24580_11 check26628_11 (by decide)
lemma check28676_10 : checkRange 10 28676 = true := by decide +kernel
lemma check29700_10 : checkRange 10 29700 = true := by decide +kernel
lemma check28676_11 : checkRange 11 28676 = true := merge check28676_10 check29700_10 (by decide)
lemma check30724_10 : checkRange 10 30724 = true := by decide +kernel
lemma check31748_10 : checkRange 10 31748 = true := by decide +kernel
lemma check30724_11 : checkRange 11 30724 = true := merge check30724_10 check31748_10 (by decide)
lemma check28676_12 : checkRange 12 28676 = true := merge check28676_11 check30724_11 (by decide)
lemma check24580_13 : checkRange 13 24580 = true := merge check24580_12 check28676_12 (by decide)
lemma check16388_14 : checkRange 14 16388 = true := merge check16388_13 check24580_13 (by decide)
lemma check4_15 : checkRange 15 4 = true := merge check4_14 check16388_14 (by decide)
lemma check32772_10 : checkRange 10 32772 = true := by decide +kernel
lemma check33796_10 : checkRange 10 33796 = true := by decide +kernel
lemma check32772_11 : checkRange 11 32772 = true := merge check32772_10 check33796_10 (by decide)
lemma check34820_10 : checkRange 10 34820 = true := by decide +kernel
lemma check35844_10 : checkRange 10 35844 = true := by decide +kernel
lemma check34820_11 : checkRange 11 34820 = true := merge check34820_10 check35844_10 (by decide)
lemma check32772_12 : checkRange 12 32772 = true := merge check32772_11 check34820_11 (by decide)
lemma check36868_10 : checkRange 10 36868 = true := by decide +kernel
lemma check37892_10 : checkRange 10 37892 = true := by decide +kernel
lemma check36868_11 : checkRange 11 36868 = true := merge check36868_10 check37892_10 (by decide)
lemma check38916_10 : checkRange 10 38916 = true := by decide +kernel
lemma check39940_10 : checkRange 10 39940 = true := by decide +kernel
lemma check38916_11 : checkRange 11 38916 = true := merge check38916_10 check39940_10 (by decide)
lemma check36868_12 : checkRange 12 36868 = true := merge check36868_11 check38916_11 (by decide)
lemma check32772_13 : checkRange 13 32772 = true := merge check32772_12 check36868_12 (by decide)
lemma check40964_10 : checkRange 10 40964 = true := by decide +kernel
lemma check41988_10 : checkRange 10 41988 = true := by decide +kernel
lemma check40964_11 : checkRange 11 40964 = true := merge check40964_10 check41988_10 (by decide)
lemma check43012_10 : checkRange 10 43012 = true := by decide +kernel
lemma check44036_10 : checkRange 10 44036 = true := by decide +kernel
lemma check43012_11 : checkRange 11 43012 = true := merge check43012_10 check44036_10 (by decide)
lemma check40964_12 : checkRange 12 40964 = true := merge check40964_11 check43012_11 (by decide)
lemma check45060_10 : checkRange 10 45060 = true := by decide +kernel
lemma check46084_10 : checkRange 10 46084 = true := by decide +kernel
lemma check45060_11 : checkRange 11 45060 = true := merge check45060_10 check46084_10 (by decide)
lemma check47108_10 : checkRange 10 47108 = true := by decide +kernel
lemma check48132_10 : checkRange 10 48132 = true := by decide +kernel
lemma check47108_11 : checkRange 11 47108 = true := merge check47108_10 check48132_10 (by decide)
lemma check45060_12 : checkRange 12 45060 = true := merge check45060_11 check47108_11 (by decide)
lemma check40964_13 : checkRange 13 40964 = true := merge check40964_12 check45060_12 (by decide)
lemma check32772_14 : checkRange 14 32772 = true := merge check32772_13 check40964_13 (by decide)
lemma check49156_10 : checkRange 10 49156 = true := by decide +kernel
lemma check50180_10 : checkRange 10 50180 = true := by decide +kernel
lemma check49156_11 : checkRange 11 49156 = true := merge check49156_10 check50180_10 (by decide)
lemma check51204_10 : checkRange 10 51204 = true := by decide +kernel
lemma check52228_10 : checkRange 10 52228 = true := by decide +kernel
lemma check51204_11 : checkRange 11 51204 = true := merge check51204_10 check52228_10 (by decide)
lemma check49156_12 : checkRange 12 49156 = true := merge check49156_11 check51204_11 (by decide)
lemma check53252_10 : checkRange 10 53252 = true := by decide +kernel
lemma check54276_10 : checkRange 10 54276 = true := by decide +kernel
lemma check53252_11 : checkRange 11 53252 = true := merge check53252_10 check54276_10 (by decide)
lemma check55300_10 : checkRange 10 55300 = true := by decide +kernel
lemma check56324_10 : checkRange 10 56324 = true := by decide +kernel
lemma check55300_11 : checkRange 11 55300 = true := merge check55300_10 check56324_10 (by decide)
lemma check53252_12 : checkRange 12 53252 = true := merge check53252_11 check55300_11 (by decide)
lemma check49156_13 : checkRange 13 49156 = true := merge check49156_12 check53252_12 (by decide)
lemma check57348_10 : checkRange 10 57348 = true := by decide +kernel
lemma check58372_10 : checkRange 10 58372 = true := by decide +kernel
lemma check57348_11 : checkRange 11 57348 = true := merge check57348_10 check58372_10 (by decide)
lemma check59396_10 : checkRange 10 59396 = true := by decide +kernel
lemma check60420_10 : checkRange 10 60420 = true := by decide +kernel
lemma check59396_11 : checkRange 11 59396 = true := merge check59396_10 check60420_10 (by decide)
lemma check57348_12 : checkRange 12 57348 = true := merge check57348_11 check59396_11 (by decide)
lemma check61444_10 : checkRange 10 61444 = true := by decide +kernel
lemma check62468_10 : checkRange 10 62468 = true := by decide +kernel
lemma check61444_11 : checkRange 11 61444 = true := merge check61444_10 check62468_10 (by decide)
lemma check63492_10 : checkRange 10 63492 = true := by decide +kernel
lemma check64516_10 : checkRange 10 64516 = true := by decide +kernel
lemma check63492_11 : checkRange 11 63492 = true := merge check63492_10 check64516_10 (by decide)
lemma check61444_12 : checkRange 12 61444 = true := merge check61444_11 check63492_11 (by decide)
lemma check57348_13 : checkRange 13 57348 = true := merge check57348_12 check61444_12 (by decide)
lemma check49156_14 : checkRange 14 49156 = true := merge check49156_13 check57348_13 (by decide)
lemma check32772_15 : checkRange 15 32772 = true := merge check32772_14 check49156_14 (by decide)
lemma check4_16 : checkRange 16 4 = true := merge check4_15 check32772_15 (by decide)
lemma check65540_10 : checkRange 10 65540 = true := by decide +kernel
lemma check66564_10 : checkRange 10 66564 = true := by decide +kernel
lemma check65540_11 : checkRange 11 65540 = true := merge check65540_10 check66564_10 (by decide)
lemma check67588_10 : checkRange 10 67588 = true := by decide +kernel
lemma check68612_10 : checkRange 10 68612 = true := by decide +kernel
lemma check67588_11 : checkRange 11 67588 = true := merge check67588_10 check68612_10 (by decide)
lemma check65540_12 : checkRange 12 65540 = true := merge check65540_11 check67588_11 (by decide)
lemma check69636_10 : checkRange 10 69636 = true := by decide +kernel
lemma check70660_10 : checkRange 10 70660 = true := by decide +kernel
lemma check69636_11 : checkRange 11 69636 = true := merge check69636_10 check70660_10 (by decide)
lemma check71684_10 : checkRange 10 71684 = true := by decide +kernel
lemma check72708_10 : checkRange 10 72708 = true := by decide +kernel
lemma check71684_11 : checkRange 11 71684 = true := merge check71684_10 check72708_10 (by decide)
lemma check69636_12 : checkRange 12 69636 = true := merge check69636_11 check71684_11 (by decide)
lemma check65540_13 : checkRange 13 65540 = true := merge check65540_12 check69636_12 (by decide)
lemma check73732_10 : checkRange 10 73732 = true := by decide +kernel
lemma check74756_10 : checkRange 10 74756 = true := by decide +kernel
lemma check73732_11 : checkRange 11 73732 = true := merge check73732_10 check74756_10 (by decide)
lemma check75780_10 : checkRange 10 75780 = true := by decide +kernel
lemma check76804_10 : checkRange 10 76804 = true := by decide +kernel
lemma check75780_11 : checkRange 11 75780 = true := merge check75780_10 check76804_10 (by decide)
lemma check73732_12 : checkRange 12 73732 = true := merge check73732_11 check75780_11 (by decide)
lemma check77828_10 : checkRange 10 77828 = true := by decide +kernel
lemma check78852_10 : checkRange 10 78852 = true := by decide +kernel
lemma check77828_11 : checkRange 11 77828 = true := merge check77828_10 check78852_10 (by decide)
lemma check79876_10 : checkRange 10 79876 = true := by decide +kernel
lemma check80900_10 : checkRange 10 80900 = true := by decide +kernel
lemma check79876_11 : checkRange 11 79876 = true := merge check79876_10 check80900_10 (by decide)
lemma check77828_12 : checkRange 12 77828 = true := merge check77828_11 check79876_11 (by decide)
lemma check73732_13 : checkRange 13 73732 = true := merge check73732_12 check77828_12 (by decide)
lemma check65540_14 : checkRange 14 65540 = true := merge check65540_13 check73732_13 (by decide)
lemma check81924_10 : checkRange 10 81924 = true := by decide +kernel
lemma check82948_10 : checkRange 10 82948 = true := by decide +kernel
lemma check81924_11 : checkRange 11 81924 = true := merge check81924_10 check82948_10 (by decide)
lemma check83972_10 : checkRange 10 83972 = true := by decide +kernel
lemma check84996_10 : checkRange 10 84996 = true := by decide +kernel
lemma check83972_11 : checkRange 11 83972 = true := merge check83972_10 check84996_10 (by decide)
lemma check81924_12 : checkRange 12 81924 = true := merge check81924_11 check83972_11 (by decide)
lemma check86020_10 : checkRange 10 86020 = true := by decide +kernel
lemma check87044_10 : checkRange 10 87044 = true := by decide +kernel
lemma check86020_11 : checkRange 11 86020 = true := merge check86020_10 check87044_10 (by decide)
lemma check88068_10 : checkRange 10 88068 = true := by decide +kernel
lemma check89092_10 : checkRange 10 89092 = true := by decide +kernel
lemma check88068_11 : checkRange 11 88068 = true := merge check88068_10 check89092_10 (by decide)
lemma check86020_12 : checkRange 12 86020 = true := merge check86020_11 check88068_11 (by decide)
lemma check81924_13 : checkRange 13 81924 = true := merge check81924_12 check86020_12 (by decide)
lemma check90116_10 : checkRange 10 90116 = true := by decide +kernel
lemma check91140_10 : checkRange 10 91140 = true := by decide +kernel
lemma check90116_11 : checkRange 11 90116 = true := merge check90116_10 check91140_10 (by decide)
lemma check92164_10 : checkRange 10 92164 = true := by decide +kernel
lemma check93188_10 : checkRange 10 93188 = true := by decide +kernel
lemma check92164_11 : checkRange 11 92164 = true := merge check92164_10 check93188_10 (by decide)
lemma check90116_12 : checkRange 12 90116 = true := merge check90116_11 check92164_11 (by decide)
lemma check94212_10 : checkRange 10 94212 = true := by decide +kernel
lemma check95236_10 : checkRange 10 95236 = true := by decide +kernel
lemma check94212_11 : checkRange 11 94212 = true := merge check94212_10 check95236_10 (by decide)
lemma check96260_10 : checkRange 10 96260 = true := by decide +kernel
lemma check97284_10 : checkRange 10 97284 = true := by decide +kernel
lemma check96260_11 : checkRange 11 96260 = true := merge check96260_10 check97284_10 (by decide)
lemma check94212_12 : checkRange 12 94212 = true := merge check94212_11 check96260_11 (by decide)
lemma check90116_13 : checkRange 13 90116 = true := merge check90116_12 check94212_12 (by decide)
lemma check81924_14 : checkRange 14 81924 = true := merge check81924_13 check90116_13 (by decide)
lemma check65540_15 : checkRange 15 65540 = true := merge check65540_14 check81924_14 (by decide)
lemma check98308_10 : checkRange 10 98308 = true := by decide +kernel
lemma check99332_10 : checkRange 10 99332 = true := by decide +kernel
lemma check98308_11 : checkRange 11 98308 = true := merge check98308_10 check99332_10 (by decide)
lemma check100356_10 : checkRange 10 100356 = true := by decide +kernel
lemma check101380_10 : checkRange 10 101380 = true := by decide +kernel
lemma check100356_11 : checkRange 11 100356 = true := merge check100356_10 check101380_10 (by decide)
lemma check98308_12 : checkRange 12 98308 = true := merge check98308_11 check100356_11 (by decide)
lemma check102404_10 : checkRange 10 102404 = true := by decide +kernel
lemma check103428_10 : checkRange 10 103428 = true := by decide +kernel
lemma check102404_11 : checkRange 11 102404 = true := merge check102404_10 check103428_10 (by decide)
lemma check104452_10 : checkRange 10 104452 = true := by decide +kernel
lemma check105476_10 : checkRange 10 105476 = true := by decide +kernel
lemma check104452_11 : checkRange 11 104452 = true := merge check104452_10 check105476_10 (by decide)
lemma check102404_12 : checkRange 12 102404 = true := merge check102404_11 check104452_11 (by decide)
lemma check98308_13 : checkRange 13 98308 = true := merge check98308_12 check102404_12 (by decide)
lemma check106500_10 : checkRange 10 106500 = true := by decide +kernel
lemma check107524_10 : checkRange 10 107524 = true := by decide +kernel
lemma check106500_11 : checkRange 11 106500 = true := merge check106500_10 check107524_10 (by decide)
lemma check108548_10 : checkRange 10 108548 = true := by decide +kernel
lemma check109572_10 : checkRange 10 109572 = true := by decide +kernel
lemma check108548_11 : checkRange 11 108548 = true := merge check108548_10 check109572_10 (by decide)
lemma check106500_12 : checkRange 12 106500 = true := merge check106500_11 check108548_11 (by decide)
lemma check110596_10 : checkRange 10 110596 = true := by decide +kernel
lemma check111620_10 : checkRange 10 111620 = true := by decide +kernel
lemma check110596_11 : checkRange 11 110596 = true := merge check110596_10 check111620_10 (by decide)
lemma check112644_10 : checkRange 10 112644 = true := by decide +kernel
lemma check113668_10 : checkRange 10 113668 = true := by decide +kernel
lemma check112644_11 : checkRange 11 112644 = true := merge check112644_10 check113668_10 (by decide)
lemma check110596_12 : checkRange 12 110596 = true := merge check110596_11 check112644_11 (by decide)
lemma check106500_13 : checkRange 13 106500 = true := merge check106500_12 check110596_12 (by decide)
lemma check98308_14 : checkRange 14 98308 = true := merge check98308_13 check106500_13 (by decide)
lemma check114692_10 : checkRange 10 114692 = true := by decide +kernel
lemma check115716_10 : checkRange 10 115716 = true := by decide +kernel
lemma check114692_11 : checkRange 11 114692 = true := merge check114692_10 check115716_10 (by decide)
lemma check116740_10 : checkRange 10 116740 = true := by decide +kernel
lemma check117764_10 : checkRange 10 117764 = true := by decide +kernel
lemma check116740_11 : checkRange 11 116740 = true := merge check116740_10 check117764_10 (by decide)
lemma check114692_12 : checkRange 12 114692 = true := merge check114692_11 check116740_11 (by decide)
lemma check118788_10 : checkRange 10 118788 = true := by decide +kernel
lemma check119812_10 : checkRange 10 119812 = true := by decide +kernel
lemma check118788_11 : checkRange 11 118788 = true := merge check118788_10 check119812_10 (by decide)
lemma check120836_10 : checkRange 10 120836 = true := by decide +kernel
lemma check121860_10 : checkRange 10 121860 = true := by decide +kernel
lemma check120836_11 : checkRange 11 120836 = true := merge check120836_10 check121860_10 (by decide)
lemma check118788_12 : checkRange 12 118788 = true := merge check118788_11 check120836_11 (by decide)
lemma check114692_13 : checkRange 13 114692 = true := merge check114692_12 check118788_12 (by decide)
lemma check122884_10 : checkRange 10 122884 = true := by decide +kernel
lemma check123908_10 : checkRange 10 123908 = true := by decide +kernel
lemma check122884_11 : checkRange 11 122884 = true := merge check122884_10 check123908_10 (by decide)
lemma check124932_10 : checkRange 10 124932 = true := by decide +kernel
lemma check125956_10 : checkRange 10 125956 = true := by decide +kernel
lemma check124932_11 : checkRange 11 124932 = true := merge check124932_10 check125956_10 (by decide)
lemma check122884_12 : checkRange 12 122884 = true := merge check122884_11 check124932_11 (by decide)
lemma check126980_10 : checkRange 10 126980 = true := by decide +kernel
lemma check128004_10 : checkRange 10 128004 = true := by decide +kernel
lemma check126980_11 : checkRange 11 126980 = true := merge check126980_10 check128004_10 (by decide)
lemma check129028_10 : checkRange 10 129028 = true := by decide +kernel
lemma check130052_10 : checkRange 10 130052 = true := by decide +kernel
lemma check129028_11 : checkRange 11 129028 = true := merge check129028_10 check130052_10 (by decide)
lemma check126980_12 : checkRange 12 126980 = true := merge check126980_11 check129028_11 (by decide)
lemma check122884_13 : checkRange 13 122884 = true := merge check122884_12 check126980_12 (by decide)
lemma check114692_14 : checkRange 14 114692 = true := merge check114692_13 check122884_13 (by decide)
lemma check98308_15 : checkRange 15 98308 = true := merge check98308_14 check114692_14 (by decide)
lemma check65540_16 : checkRange 16 65540 = true := merge check65540_15 check98308_15 (by decide)
lemma check4_17 : checkRange 17 4 = true := merge check4_16 check65540_16 (by decide)

lemma small {a b n : ℕ} (g : Good a b n) (ha : 3 ≤ a) (hb : b ≤ 79) :
    (reject 3 4 n && reject 5 8 n && reject 9 14 n && reject 15 24 n &&
    reject 25 40 n && reject 41 64 n && reject 65 79 n) = true := by
  have hn := g.low
  have hu := g.high
  have h := checked (n := n) (by omega) (by omega) check4_17
  have hd : n ∣ (79 : ℕ).factorial ^ 18 :=
    g.base.trans (pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial hb) _)
  have he : 2*n+1 ∣ (157 : ℕ).factorial ^ 18 :=
    g.odd.trans (pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial (by omega)) _)
  unfold allSmall at h
  simp only [Nat.mod_eq_zero_of_dvd hd, Nat.mod_eq_zero_of_dvd he, bne_self_eq_false,
    Bool.false_or] at h
  exact h

lemma exclude3 {n : ℕ} (h : Good 3 4 n) : False := by
  have H := small h (by decide) (by decide)
  simp [rejectFalse h (by decide)] at H

lemma exclude5 {n : ℕ} (h : Good 5 8 n) : False := by
  have H := small h (by decide) (by decide)
  simp [rejectFalse h (by decide)] at H

lemma exclude9 {n : ℕ} (h : Good 9 14 n) : False := by
  have H := small h (by decide) (by decide)
  simp [rejectFalse h (by decide)] at H

lemma exclude15 {n : ℕ} (h : Good 15 24 n) : False := by
  have H := small h (by decide) (by decide)
  simp [rejectFalse h (by decide)] at H

lemma exclude25 {n : ℕ} (h : Good 25 40 n) : False := by
  have H := small h (by decide) (by decide)
  simp [rejectFalse h (by decide)] at H

lemma exclude41 {n : ℕ} (h : Good 41 64 n) : False := by
  have H := small h (by decide) (by decide)
  simp [rejectFalse h (by decide)] at H

lemma exclude65 {n : ℕ} (h : Good 65 79 n) : False := by
  have H := small h (by decide) (by decide)
  simp [rejectFalse h (by decide)] at H

-- A code of 0 or 1 checks l or 2*l+1. Larger codes select x = l+c-1.
-- A factor bound for n+i applies when 2*i ≥ b, so stop before i drops below that.
def jump (b c : ℕ) : ℕ :=
  if b < 318 then max 1 (c-1 - (b-1)/2) else max 1 (c-1)

def test (a b l c : ℕ) : Bool :=
  if c = 0 then b.factorial ^ 18 % l != 0
  else if c = 1 then (2*b-1).factorial ^ 18 % (2*l+1) != 0
  else
    let x := l + (c-1)
    (c-1 ≤ a) && (if b < 318 ∧ b ≤ 2*(c-1) ∧ 2*a+b-2 < x then
      (2*a+b-2).factorial ^ 18 % x != 0
    else Nat.gcd x (min 317 (x-1)).factorial == 1)

def scan (a b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, l, _ => l
  | d+1, l, z =>
    let c := z % 128
    if test a b l c then scan a b d (l + jump b c) (z / 128) else 0

lemma advance {a b n l c : ℕ} (g : Good a b n) (ha : a ≤ 80)
    (hl : 1 ≤ l) (hle : l ≤ n) (ht : test a b l c = true) :
    l + jump b c ≤ n := by
  by_contra! h
  have hj : jump b c ≤ max 1 (c-1) := by
    unfold jump
    split <;> omega
  unfold test at ht
  split at ht
  · subst c
    have : l = n := by omega
    subst l
    simp [Nat.mod_eq_zero_of_dvd g.base] at ht
  split at ht
  · subst c
    have : l = n := by omega
    subst l
    simp [Nat.mod_eq_zero_of_dvd g.odd] at ht
  dsimp only at ht
  obtain ⟨hc, ht⟩ := Bool.and_eq_true_iff.mp ht
  have hc' := of_decide_eq_true hc
  obtain ⟨hd,hp⟩ := g.run (l+(c-1)-n) (by omega) (by omega)
  rw [show n+(l+(c-1)-n) = l+(c-1) by omega] at hd hp
  split at ht
  · rename_i cond
    rw [jump, if_pos cond.1] at h
    specialize hd (by omega)
    simp [Nat.mod_eq_zero_of_dvd hd] at ht
  · have := g.high
    exact hp (primeTest (by omega) (by omega) (eq_of_beq ht))

def Clear (a b l r : ℕ) : Prop := ∀ n, Good a b n → l ≤ n → r ≤ n

lemma block (a b d l z r : ℕ) (ha : a ≤ 80) (hl : 1 ≤ l)
    (ht : scan a b d l z = r) : Clear a b l r := by
  subst r
  intro n g hn
  induction d generalizing l z with
  | zero => exact hn
  | succ d ih =>
    rw [scan]
    split
    · exact ih _ (z / 128) (by omega) (advance g ha hl hn ‹_›)
    · exact Nat.zero_le _

lemma join {a b l m r : ℕ} (f : Clear a b l m) (g : Clear a b m r) :
    Clear a b l r := fun n h hn => g n h (f n h hn)
lemma r80_0 : Clear 80 100000 81 9551 :=
  block 80 100000 128 81 229502908355071981064559119942936610687864961409496757008219315454146959519594795315221420526156763552450071896526728797052016206260031739302802232921011632229820436591490215551142330353551762675712084888697233377502709174064590250443631977830322972089496165744093980365 9551 (by decide) (by decide) (by decide +kernel)

lemma r80_1 : Clear 80 100000 9551 18869 :=
  block 80 100000 128 9551 278322675802623786784762693469289645639604524204465357449130818175987800190679854059345230610685845912688819421597064823777133623081951975771850379315169708745387160110427748805841675199822974685990164683790460427809815332073192923285068488848638779189841494609593786833 18869 (by decide) (by decide) (by decide +kernel)

lemma r80_2 : Clear 80 100000 18869 28279 :=
  block 80 100000 128 18869 328618099502510463293581393642894194438908946892106334403480317357719400207892059788079536630983280004962026488733402999954899335221441885840346646410209548291640144462537169761438248184154073581769639836396663070655660769012067649641894606375362410599064726928832520655 28279 (by decide) (by decide) (by decide +kernel)

lemma r80_3 : Clear 80 100000 28279 37657 :=
  block 80 100000 128 28279 328624133577034911659222192935203152600429461720648293171245488779754812704402830434442714335950820005036289986729772703502733835907422365910174021428363463873939732997153862540716945387930921371853574255169536478778694007572005783106169055211122845572973756374479661001 37657 (by decide) (by decide) (by decide +kernel)

lemma r80_4 : Clear 80 100000 37657 46643 :=
  block 80 100000 128 37657 320369547211184511780516409052528298927412457618311402925590539882658857326053356613138414786007035176014731327210563416939975400282847822142589241442437213689338179006831821515529886162986247329863244689533901757017631790680187645379950532446653815075169710935874199997 46643 (by decide) (by decide) (by decide +kernel)

lemma r80_5 : Clear 80 100000 46643 55997 :=
  block 80 100000 128 46643 320370035287207346816016786000255356389171544648939770033743842413708945500542010885822592774570315752550064469864730066734404276111934810598056793812811871064885501454503059537669819922553153646422298212890566496548985293279689991264566928014406364157413329439206365393 55997 (by decide) (by decide) (by decide +kernel)

lemma r80_6 : Clear 80 100000 55997 65111 :=
  block 80 100000 128 55997 328172725618609189259339629696986604497782044505013372108170527669394577294397709865857611341130889289500890785254407263699883389474943591575201230213954009749348308605924615673303032291748095359639343313471221008244902451174794470475527839167198078791422671255334283193 65111 (by decide) (by decide) (by decide +kernel)

lemma r80_7 : Clear 80 100000 65111 74441 :=
  block 80 100000 128 65111 328559668115371460493759776426069148998426247426679968456557098812115220897685261518257416195758378373696162329329374520195301652746679214807660932895061037982360680721077482404194348993601192717157826037370617379175340256164326610428964281271582496568832787991126730185 74441 (by decide) (by decide) (by decide +kernel)

lemma r80_8 : Clear 80 100000 74441 83497 :=
  block 80 100000 128 74441 336811727289379009519705357144803840485815470029231057588915868919809854288759478888589193803627411913335126769258699505415776617132329022847719970835612348676111381913208355721608721281076680094249283238276202654993511889793613780630141034807297252752924934726638003921 83497 (by decide) (by decide) (by decide +kernel)

lemma r80_9 : Clear 80 100000 83497 92809 :=
  block 80 100000 128 83497 303924327817499379148396936333410376874921286237866388814361322561509066565458923389210719162835996950696735222254189274571449440605720138952249422736372685411343801991792695803344104092338884959631243443893998661959923577374036115197915693774129961781147785142159534019 92809 (by decide) (by decide) (by decide +kernel)

lemma r80_10 : Clear 80 100000 92809 100019 :=
  block 80 100000 101 92809 313700329048968471429948303264185685921736083752718556872529187563211823155298633390925581492461702620361214281399012685682213872874359441137441536679739845740446391222321924134802361572725728006618987105256170939 100019 (by decide) (by decide) (by decide +kernel)

lemma exclude80 {n : ℕ} (h : Good 80 100000 n) : False := by
  have hh := (join (join (join r80_0 r80_1) (join r80_2 (join r80_3 r80_4))) (join (join r80_5 (join r80_6 r80_7)) (join r80_8 (join r80_9 r80_10)))) n h h.low
  have := h.high
  omega


lemma smooth {x b : ℕ} (hx : 0 < x) (hu : x ≤ 2^18)
    (h : ∀ p : ℕ, p.Prime → p ∣ x → p ≤ b) : x ∣ b.factorial ^ 18 := by
  apply (Nat.factorization_le_iff_dvd hx.ne' (pow_ne_zero _ (Nat.factorial_ne_zero _))).mp
  intro p
  by_cases hp : p.Prime
  · by_cases hd : p ∣ x
    · have h1 := (hp.dvd_iff_one_le_factorization (Nat.factorial_ne_zero b)).mp
        (Nat.dvd_factorial hp.pos (h p hp hd))
      have h2 : x.factorization p ≤ 18 :=
        Nat.factorization_le_of_le_pow (hu.trans (Nat.pow_le_pow_left hp.two_le _))
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime x hp]
    exact Nat.zero_le _

end OMA.AuxStep

open Finset OMA.AuxStep

theorem OMA.solution : OMA.R_Erdos931_erdos_931_variants_exists_prime_R3_H1_R1.H2 := by
  intro k t n m ht htk hk hn gap bound sm _ far hits same
  change 2*n < m+t at far
  have back (x : ℕ) (lo : m < x) (hi : x ≤ m+t) (p : ℕ) (hp : p.Prime)
      (hd : p ∣ x) : ∃ i ∈ Icc 1 k, p ∣ n+i := by
    have mem : p ∈ (∏ j ∈ Icc 1 t, (m+j)).primeFactors := by
      refine Nat.mem_primeFactors.mpr ⟨hp, ?_, ?_⟩
      · apply dvd_trans hd
        have h := dvd_prod_of_mem (fun j => m+j)
          (show x-m ∈ Icc 1 t from mem_Icc.mpr ⟨by omega, by omega⟩)
        rwa [show m+(x-m) = x by omega] at h
      · exact prod_ne_zero_iff.mpr fun j _ => by omega
    rw [← same] at mem
    exact (Prime.dvd_finsetProd_iff hp.prime _).mp (Nat.dvd_of_mem_primeFactors mem)
  have make (a b : ℕ) (ha : a ≤ k) (hb : k ≤ b) : Good a b n := by
    refine ⟨by omega, hn, smooth (by omega) (by omega) ?_,
      smooth (by omega) (by omega) ?_, ?_⟩
    · intro p hp hd
      obtain ⟨i,hi,di⟩ := back (2*n) bound (by omega) p hp (dvd_mul_of_dvd_right hd _)
      have := mem_Icc.mp hi
      have h := Nat.le_of_dvd (by omega : 0 < i) ((Nat.dvd_add_iff_right hd).mpr di)
      omega
    · intro p hp hd
      obtain ⟨i,hi,di⟩ := back (2*n+1) (by omega) far p hp hd
      have := mem_Icc.mp hi
      have h := Nat.le_of_dvd (by omega : 0 < 2*(n+i)-(2*n+1))
        (Nat.dvd_sub (dvd_mul_of_dvd_right di 2) hd)
      omega
    · intro i hi hia
      have mem : i ∈ Icc 1 k := mem_Icc.mpr ⟨hi, by omega⟩
      constructor
      · intro hbi
        apply smooth (by omega) (by omega)
        intro p hp hd
        obtain ⟨j,hj,dj,_⟩ := hits i mem p hp hd
        have := mem_Icc.mp hj
        have dm := (Nat.dvd_sub_iff_left (by omega : n+i ≤ m+j) hd).mp dj
        have h := Nat.le_of_dvd (by omega : 0 < 2*(n+i)-(m+j))
          (Nat.dvd_sub (dvd_mul_of_dvd_right hd 2) dm)
        omega
      · intro hp
        have := sm i mem (n+i) hp (dvd_refl _)
        omega
  by_cases h4 : k ≤ 4
  · exact exclude3 (make 3 4 (by omega) h4)
  by_cases h8 : k ≤ 8
  · exact exclude5 (make 5 8 (by omega) h8)
  by_cases h14 : k ≤ 14
  · exact exclude9 (make 9 14 (by omega) h14)
  by_cases h24 : k ≤ 24
  · exact exclude15 (make 15 24 (by omega) h24)
  by_cases h40 : k ≤ 40
  · exact exclude25 (make 25 40 (by omega) h40)
  by_cases h64 : k ≤ 64
  · exact exclude41 (make 41 64 (by omega) h64)
  by_cases h79 : k ≤ 79
  · exact exclude65 (make 65 79 (by omega) h79)
  exact exclude80 (make 80 100000 (by omega) (by omega))
