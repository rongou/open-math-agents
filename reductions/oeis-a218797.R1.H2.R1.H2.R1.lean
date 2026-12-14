import OMAReductions.R_oeis_a218797_R1_H2_R1
import Mathlib

/-
  Every n with 1978 < n ≤ 2128 has primes p ≤ q ≤ r with p + q + r + 1 = 2n and p^2 + q^2 + r^2 prime.
  The leftover is every n > 2128.
-/

namespace OMA.R_oeis_a218797_R1_H2_R1_H2_R1

private theorem exists_1979 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1979 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 23, 3931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1980 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1980 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 109, 3847, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1981 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1981 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 47, 3911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1982 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1982 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 17, 3943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1983 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1983 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 43, 3919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1984 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1984 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 41, 3923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1985 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1985 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 43, 3923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1986 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1986 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 409, 3559, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1987 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1987 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 3, 3967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1988 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1988 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 41, 3931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1989 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1989 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 7, 3967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1990 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1990 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 29, 3947, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1991 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1991 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 11, 3967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1992 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1992 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 37, 3943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1993 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1993 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 101, 3881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1994 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1994 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 151, 3833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1995 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1995 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 67, 3919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1996 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1996 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 59, 3929, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1997 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1997 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 79, 3911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1998 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1998 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 73, 3919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1999 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 1999 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 227, 3767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2000 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2000 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 107, 3889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2001 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2001 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 109, 3889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2002 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2002 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 53, 3947, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2003 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2003 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 59, 3943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2004 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2004 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 3, 4001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2005 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2005 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 3, 4003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2006 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2006 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 79, 3929, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2007 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2007 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 3, 4007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2008 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2008 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 89, 3923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2009 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2009 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 11, 4003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2010 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2010 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 73, 3943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2011 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2011 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 29, 3989, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2012 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2012 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 53, 3967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2013 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2013 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 3, 4019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2014 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2014 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 23, 4001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2015 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2015 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 179, 3847, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2016 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2016 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 61, 3967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2017 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2017 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 17, 4013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2018 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2018 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 5, 4027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2019 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2019 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 103, 3931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2020 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2020 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 17, 4019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2021 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2021 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 241, 3797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2022 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2022 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 19, 4021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2023 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2023 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 419, 3623, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2024 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2024 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 31, 4013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2025 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2025 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 127, 3919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2026 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2026 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 41, 4007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2027 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2027 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 29, 4021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2028 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2028 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 3, 4049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2029 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2029 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 47, 4007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2030 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2030 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 137, 3919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2031 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2031 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 181, 3877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2032 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2032 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 11, 4049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2033 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2033 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 11, 4051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2034 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2034 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 37, 4027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2035 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2035 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 59, 4007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2036 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2036 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 47, 4021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2037 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2037 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 151, 3919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2038 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2038 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 83, 3989, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2039 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2039 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 61, 4013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2040 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2040 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 3, 4073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2041 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2041 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 59, 4019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2042 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2042 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 23, 4057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2043 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2043 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 313, 3769, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2044 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2044 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 167, 3917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2045 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2045 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 37, 4049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2046 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2046 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 31, 4057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2047 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2047 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 11, 4079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2048 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2048 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 71, 4021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2049 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2049 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 3, 4091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2050 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2050 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 263, 3833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2051 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2051 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 397, 3701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2052 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2052 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 7, 4093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2053 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2053 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 3, 4099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2054 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2054 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 11, 4093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2055 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2055 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 163, 3943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2056 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2056 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 17, 4091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2057 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2057 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 11, 4099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2058 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2058 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 13, 4099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2059 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2059 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 3, 4111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2060 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2060 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 37, 4079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2061 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2061 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 211, 3907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2062 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2062 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 197, 3923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2063 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2063 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 11, 4111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2064 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2064 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 73, 4051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2065 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2065 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 263, 3863, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2066 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2066 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 71, 4057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2067 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2067 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 19, 4111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2068 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2068 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 41, 4091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2069 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2069 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 127, 4007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2070 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2070 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 79, 4057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2071 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2071 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 5, 4133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2072 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2072 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 7, 4133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2073 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2073 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 3, 4139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2074 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2074 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 233, 3911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2075 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2075 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 17, 4129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2076 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2076 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 37, 4111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2077 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2077 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 149, 4001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2078 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2078 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 73, 4079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2079 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2079 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 61, 4093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2080 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2080 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 83, 4073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2081 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2081 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 5, 4153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2082 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2082 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 3, 4157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2083 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2083 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 149, 4013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2084 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2084 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 73, 4091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2085 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2085 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 313, 3853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2086 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2086 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 587, 3581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2087 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2087 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 13, 4157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2088 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2088 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 13, 4159, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2089 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2089 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 173, 4001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2090 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2090 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 127, 4049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2091 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2091 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 487, 3691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2092 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2092 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 173, 4007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2093 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2093 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 103, 4079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2094 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2094 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 73, 4111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2095 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2095 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 29, 4157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2096 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2096 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 11, 4177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2097 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2097 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 31, 4159, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2098 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2098 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 59, 4133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2099 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2099 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 101, 4093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2100 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2100 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 103, 4093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2101 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2101 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 191, 4007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2102 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2102 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 23, 4177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2103 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2103 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 151, 4051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2104 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2104 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 191, 4013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2105 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2105 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 79, 4127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2106 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2106 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 109, 4099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2107 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2107 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 263, 3947, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2108 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2108 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 11, 4201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2109 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2109 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 271, 3943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2110 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2110 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 137, 4079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2111 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2111 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 337, 3881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2112 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2112 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 331, 3889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2113 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2113 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 311, 3911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2114 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2114 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 97, 4127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2115 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2115 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 223, 4003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2116 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2116 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 101, 4127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2117 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2117 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 101, 4129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2118 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2118 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 79, 4153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2119 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2119 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 773, 3461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2120 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2120 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 7, 4229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2121 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2121 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 19, 4219, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2122 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2122 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 107, 4133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2123 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2123 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 11, 4231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2124 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2124 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 151, 4093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2125 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2125 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 3, 4243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2126 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2126 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 7, 4241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2127 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2127 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 31, 4219, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2128 : ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * 2128 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) :=
  ⟨3, 11, 4241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1979_1998 (n : ℕ) (hlo : 1979 ≤ n) (hhi : n ≤ 1998) :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  interval_cases n
  · exact exists_1979
  · exact exists_1980
  · exact exists_1981
  · exact exists_1982
  · exact exists_1983
  · exact exists_1984
  · exact exists_1985
  · exact exists_1986
  · exact exists_1987
  · exact exists_1988
  · exact exists_1989
  · exact exists_1990
  · exact exists_1991
  · exact exists_1992
  · exact exists_1993
  · exact exists_1994
  · exact exists_1995
  · exact exists_1996
  · exact exists_1997
  · exact exists_1998
private theorem exists_block_1999_2018 (n : ℕ) (hlo : 1999 ≤ n) (hhi : n ≤ 2018) :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  interval_cases n
  · exact exists_1999
  · exact exists_2000
  · exact exists_2001
  · exact exists_2002
  · exact exists_2003
  · exact exists_2004
  · exact exists_2005
  · exact exists_2006
  · exact exists_2007
  · exact exists_2008
  · exact exists_2009
  · exact exists_2010
  · exact exists_2011
  · exact exists_2012
  · exact exists_2013
  · exact exists_2014
  · exact exists_2015
  · exact exists_2016
  · exact exists_2017
  · exact exists_2018
private theorem exists_block_2019_2038 (n : ℕ) (hlo : 2019 ≤ n) (hhi : n ≤ 2038) :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  interval_cases n
  · exact exists_2019
  · exact exists_2020
  · exact exists_2021
  · exact exists_2022
  · exact exists_2023
  · exact exists_2024
  · exact exists_2025
  · exact exists_2026
  · exact exists_2027
  · exact exists_2028
  · exact exists_2029
  · exact exists_2030
  · exact exists_2031
  · exact exists_2032
  · exact exists_2033
  · exact exists_2034
  · exact exists_2035
  · exact exists_2036
  · exact exists_2037
  · exact exists_2038
private theorem exists_block_2039_2058 (n : ℕ) (hlo : 2039 ≤ n) (hhi : n ≤ 2058) :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  interval_cases n
  · exact exists_2039
  · exact exists_2040
  · exact exists_2041
  · exact exists_2042
  · exact exists_2043
  · exact exists_2044
  · exact exists_2045
  · exact exists_2046
  · exact exists_2047
  · exact exists_2048
  · exact exists_2049
  · exact exists_2050
  · exact exists_2051
  · exact exists_2052
  · exact exists_2053
  · exact exists_2054
  · exact exists_2055
  · exact exists_2056
  · exact exists_2057
  · exact exists_2058
private theorem exists_block_2059_2078 (n : ℕ) (hlo : 2059 ≤ n) (hhi : n ≤ 2078) :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  interval_cases n
  · exact exists_2059
  · exact exists_2060
  · exact exists_2061
  · exact exists_2062
  · exact exists_2063
  · exact exists_2064
  · exact exists_2065
  · exact exists_2066
  · exact exists_2067
  · exact exists_2068
  · exact exists_2069
  · exact exists_2070
  · exact exists_2071
  · exact exists_2072
  · exact exists_2073
  · exact exists_2074
  · exact exists_2075
  · exact exists_2076
  · exact exists_2077
  · exact exists_2078
private theorem exists_block_2079_2098 (n : ℕ) (hlo : 2079 ≤ n) (hhi : n ≤ 2098) :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  interval_cases n
  · exact exists_2079
  · exact exists_2080
  · exact exists_2081
  · exact exists_2082
  · exact exists_2083
  · exact exists_2084
  · exact exists_2085
  · exact exists_2086
  · exact exists_2087
  · exact exists_2088
  · exact exists_2089
  · exact exists_2090
  · exact exists_2091
  · exact exists_2092
  · exact exists_2093
  · exact exists_2094
  · exact exists_2095
  · exact exists_2096
  · exact exists_2097
  · exact exists_2098
private theorem exists_block_2099_2118 (n : ℕ) (hlo : 2099 ≤ n) (hhi : n ≤ 2118) :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  interval_cases n
  · exact exists_2099
  · exact exists_2100
  · exact exists_2101
  · exact exists_2102
  · exact exists_2103
  · exact exists_2104
  · exact exists_2105
  · exact exists_2106
  · exact exists_2107
  · exact exists_2108
  · exact exists_2109
  · exact exists_2110
  · exact exists_2111
  · exact exists_2112
  · exact exists_2113
  · exact exists_2114
  · exact exists_2115
  · exact exists_2116
  · exact exists_2117
  · exact exists_2118
private theorem exists_block_2119_2128 (n : ℕ) (hlo : 2119 ≤ n) (hhi : n ≤ 2128) :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  interval_cases n
  · exact exists_2119
  · exact exists_2120
  · exact exists_2121
  · exact exists_2122
  · exact exists_2123
  · exact exists_2124
  · exact exists_2125
  · exact exists_2126
  · exact exists_2127
  · exact exists_2128

private theorem exists_of_range (n : ℕ) (hn : 1978 < n) (hN : n ≤ 2128) :
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2) := by
  rcases Nat.lt_or_ge n 1999 with h1999 | h1999
  · exact exists_block_1979_1998 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1999)
  rcases Nat.lt_or_ge n 2019 with h2019 | h2019
  · exact exists_block_1999_2018 n h1999 (Nat.lt_succ_iff.mp h2019)
  rcases Nat.lt_or_ge n 2039 with h2039 | h2039
  · exact exists_block_2019_2038 n h2019 (Nat.lt_succ_iff.mp h2039)
  rcases Nat.lt_or_ge n 2059 with h2059 | h2059
  · exact exists_block_2039_2058 n h2039 (Nat.lt_succ_iff.mp h2059)
  rcases Nat.lt_or_ge n 2079 with h2079 | h2079
  · exact exists_block_2059_2078 n h2059 (Nat.lt_succ_iff.mp h2079)
  rcases Nat.lt_or_ge n 2099 with h2099 | h2099
  · exact exists_block_2079_2098 n h2079 (Nat.lt_succ_iff.mp h2099)
  rcases Nat.lt_or_ge n 2119 with h2119 | h2119
  · exact exists_block_2099_2118 n h2099 (Nat.lt_succ_iff.mp h2119)
  exact exists_block_2119_2128 n h2119 hN

def H1 : Prop :=
  ∀ n : ℕ, 1978 < n → n ≤ 2128 → ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 2128 < n → 1715 ≤ n → ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a218797_R1_H2_R1.H2 := by
  intro h1 h2 n h17 hl
  rcases Nat.lt_or_ge 2128 n with h | h
  · exact h2 n h h17
  · exact h1 n hl h

end OMA.R_oeis_a218797_R1_H2_R1_H2_R1
