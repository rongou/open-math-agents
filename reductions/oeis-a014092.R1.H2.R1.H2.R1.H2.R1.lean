import OMAReductions.R_oeis_a014092_R1_H2_R1_H2_R1
import Mathlib

/-
Every n with 1500 < n <= 1540 that is not a sum of two primes is odd.
Even values are witnessed by a Goldbach pair.
The leftover is every n > 1540.
-/

namespace OMA.R_oeis_a014092_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a014092

private theorem at_1501 (hs : IsNotSumOfTwoPrimes 1501) : Odd 1501 :=
  by decide

private theorem at_1502 (hs : IsNotSumOfTwoPrimes 1502) : Odd 1502 :=
  absurd (by norm_num) (hs 3 1499 (by norm_num) (by norm_num))

private theorem at_1503 (hs : IsNotSumOfTwoPrimes 1503) : Odd 1503 :=
  by decide

private theorem at_1504 (hs : IsNotSumOfTwoPrimes 1504) : Odd 1504 :=
  absurd (by norm_num) (hs 5 1499 (by norm_num) (by norm_num))

private theorem at_1505 (hs : IsNotSumOfTwoPrimes 1505) : Odd 1505 :=
  by decide

private theorem at_1506 (hs : IsNotSumOfTwoPrimes 1506) : Odd 1506 :=
  absurd (by norm_num) (hs 7 1499 (by norm_num) (by norm_num))

private theorem at_1507 (hs : IsNotSumOfTwoPrimes 1507) : Odd 1507 :=
  by decide

private theorem at_1508 (hs : IsNotSumOfTwoPrimes 1508) : Odd 1508 :=
  absurd (by norm_num) (hs 19 1489 (by norm_num) (by norm_num))

private theorem at_1509 (hs : IsNotSumOfTwoPrimes 1509) : Odd 1509 :=
  by decide

private theorem at_1510 (hs : IsNotSumOfTwoPrimes 1510) : Odd 1510 :=
  absurd (by norm_num) (hs 11 1499 (by norm_num) (by norm_num))

private theorem at_1511 (hs : IsNotSumOfTwoPrimes 1511) : Odd 1511 :=
  by decide

private theorem at_1512 (hs : IsNotSumOfTwoPrimes 1512) : Odd 1512 :=
  absurd (by norm_num) (hs 13 1499 (by norm_num) (by norm_num))

private theorem at_1513 (hs : IsNotSumOfTwoPrimes 1513) : Odd 1513 :=
  by decide

private theorem at_1514 (hs : IsNotSumOfTwoPrimes 1514) : Odd 1514 :=
  absurd (by norm_num) (hs 3 1511 (by norm_num) (by norm_num))

private theorem at_1515 (hs : IsNotSumOfTwoPrimes 1515) : Odd 1515 :=
  by decide

private theorem at_1516 (hs : IsNotSumOfTwoPrimes 1516) : Odd 1516 :=
  absurd (by norm_num) (hs 5 1511 (by norm_num) (by norm_num))

private theorem at_1517 (hs : IsNotSumOfTwoPrimes 1517) : Odd 1517 :=
  by decide

private theorem at_1518 (hs : IsNotSumOfTwoPrimes 1518) : Odd 1518 :=
  absurd (by norm_num) (hs 7 1511 (by norm_num) (by norm_num))

private theorem at_1519 (hs : IsNotSumOfTwoPrimes 1519) : Odd 1519 :=
  by decide

private theorem at_1520 (hs : IsNotSumOfTwoPrimes 1520) : Odd 1520 :=
  absurd (by norm_num) (hs 31 1489 (by norm_num) (by norm_num))

private theorem at_1521 (hs : IsNotSumOfTwoPrimes 1521) : Odd 1521 :=
  by decide

private theorem at_1522 (hs : IsNotSumOfTwoPrimes 1522) : Odd 1522 :=
  absurd (by norm_num) (hs 11 1511 (by norm_num) (by norm_num))

private theorem at_1523 (hs : IsNotSumOfTwoPrimes 1523) : Odd 1523 :=
  by decide

private theorem at_1524 (hs : IsNotSumOfTwoPrimes 1524) : Odd 1524 :=
  absurd (by norm_num) (hs 13 1511 (by norm_num) (by norm_num))

private theorem at_1525 (hs : IsNotSumOfTwoPrimes 1525) : Odd 1525 :=
  by decide

private theorem at_1526 (hs : IsNotSumOfTwoPrimes 1526) : Odd 1526 :=
  absurd (by norm_num) (hs 3 1523 (by norm_num) (by norm_num))

private theorem at_1527 (hs : IsNotSumOfTwoPrimes 1527) : Odd 1527 :=
  by decide

private theorem at_1528 (hs : IsNotSumOfTwoPrimes 1528) : Odd 1528 :=
  absurd (by norm_num) (hs 5 1523 (by norm_num) (by norm_num))

private theorem at_1529 (hs : IsNotSumOfTwoPrimes 1529) : Odd 1529 :=
  by decide

private theorem at_1530 (hs : IsNotSumOfTwoPrimes 1530) : Odd 1530 :=
  absurd (by norm_num) (hs 7 1523 (by norm_num) (by norm_num))

private theorem at_1531 (hs : IsNotSumOfTwoPrimes 1531) : Odd 1531 :=
  by decide

private theorem at_1532 (hs : IsNotSumOfTwoPrimes 1532) : Odd 1532 :=
  absurd (by norm_num) (hs 43 1489 (by norm_num) (by norm_num))

private theorem at_1533 (hs : IsNotSumOfTwoPrimes 1533) : Odd 1533 :=
  by decide

private theorem at_1534 (hs : IsNotSumOfTwoPrimes 1534) : Odd 1534 :=
  absurd (by norm_num) (hs 3 1531 (by norm_num) (by norm_num))

private theorem at_1535 (hs : IsNotSumOfTwoPrimes 1535) : Odd 1535 :=
  by decide

private theorem at_1536 (hs : IsNotSumOfTwoPrimes 1536) : Odd 1536 :=
  absurd (by norm_num) (hs 5 1531 (by norm_num) (by norm_num))

private theorem at_1537 (hs : IsNotSumOfTwoPrimes 1537) : Odd 1537 :=
  by decide

private theorem at_1538 (hs : IsNotSumOfTwoPrimes 1538) : Odd 1538 :=
  absurd (by norm_num) (hs 7 1531 (by norm_num) (by norm_num))

private theorem at_1539 (hs : IsNotSumOfTwoPrimes 1539) : Odd 1539 :=
  by decide

private theorem at_1540 (hs : IsNotSumOfTwoPrimes 1540) : Odd 1540 :=
  absurd (by norm_num) (hs 17 1523 (by norm_num) (by norm_num))

private theorem block_1501_1520 (n : ℕ) (hlo : 1501 ≤ n) (hhi : n ≤ 1520)
    (hs : IsNotSumOfTwoPrimes n) : Odd n := by
  interval_cases n
  · exact at_1501 hs
  · exact at_1502 hs
  · exact at_1503 hs
  · exact at_1504 hs
  · exact at_1505 hs
  · exact at_1506 hs
  · exact at_1507 hs
  · exact at_1508 hs
  · exact at_1509 hs
  · exact at_1510 hs
  · exact at_1511 hs
  · exact at_1512 hs
  · exact at_1513 hs
  · exact at_1514 hs
  · exact at_1515 hs
  · exact at_1516 hs
  · exact at_1517 hs
  · exact at_1518 hs
  · exact at_1519 hs
  · exact at_1520 hs

private theorem block_1521_1540 (n : ℕ) (hlo : 1521 ≤ n) (hhi : n ≤ 1540)
    (hs : IsNotSumOfTwoPrimes n) : Odd n := by
  interval_cases n
  · exact at_1521 hs
  · exact at_1522 hs
  · exact at_1523 hs
  · exact at_1524 hs
  · exact at_1525 hs
  · exact at_1526 hs
  · exact at_1527 hs
  · exact at_1528 hs
  · exact at_1529 hs
  · exact at_1530 hs
  · exact at_1531 hs
  · exact at_1532 hs
  · exact at_1533 hs
  · exact at_1534 hs
  · exact at_1535 hs
  · exact at_1536 hs
  · exact at_1537 hs
  · exact at_1538 hs
  · exact at_1539 hs
  · exact at_1540 hs

private theorem band (n : ℕ) (hgt : 1500 < n) (hle : n ≤ 1540)
    (hs : IsNotSumOfTwoPrimes n) : Odd n := by
  have h0 : 1501 ≤ n := Nat.succ_le_of_lt hgt
  rcases Nat.lt_or_ge n 1521 with h1521 | h1521
  · exact block_1501_1520 n h0 (Nat.lt_succ_iff.mp h1521) hs
  exact block_1521_1540 n h1521 hle hs

def H1 : Prop :=
  ∀ n : ℕ, 1500 < n → n ≤ 1540 → IsNotSumOfTwoPrimes n → Odd n

def H2 : Prop :=
  ∀ n : ℕ, 1540 < n → IsNotSumOfTwoPrimes n → Odd n

theorem H1_holds : H1 := by
  intro n hgt hle hs
  exact band n hgt hle hs

theorem main : H1 → H2 → OMA.R_oeis_a014092_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hgt hs
  by_cases hle : n ≤ 1540
  · exact h1 n hgt hle hs
  · exact h2 n (Nat.lt_of_not_ge hle) hs

end OMA.R_oeis_a014092_R1_H2_R1_H2_R1_H2_R1
