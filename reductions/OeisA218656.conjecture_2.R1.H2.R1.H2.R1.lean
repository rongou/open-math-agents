import OMAReductions.R_OeisA218656_conjecture_2_R1_H2_R1
import Mathlib

/-
  Every n with 2000 < n ≤ 2150 has 1 ≤ x ≤ n with x^2 + (2n + 1 - x)^2 prime.
  The leftover is every n > 2150.
-/

namespace OMA.R_OeisA218656_conjecture_2_R1_H2_R1_H2_R1

private theorem exists_2001 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2001 ∧ Nat.Prime (x ^ 2 + (2 * 2001 + 1 - x) ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2002 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2002 ∧ Nat.Prime (x ^ 2 + (2 * 2002 + 1 - x) ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2003 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2003 ∧ Nat.Prime (x ^ 2 + (2 * 2003 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2004 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2004 ∧ Nat.Prime (x ^ 2 + (2 * 2004 + 1 - x) ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2005 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2005 ∧ Nat.Prime (x ^ 2 + (2 * 2005 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2006 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2006 ∧ Nat.Prime (x ^ 2 + (2 * 2006 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2007 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2007 ∧ Nat.Prime (x ^ 2 + (2 * 2007 + 1 - x) ^ 2) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2008 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2008 ∧ Nat.Prime (x ^ 2 + (2 * 2008 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2009 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2009 ∧ Nat.Prime (x ^ 2 + (2 * 2009 + 1 - x) ^ 2) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2010 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2010 ∧ Nat.Prime (x ^ 2 + (2 * 2010 + 1 - x) ^ 2) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2011 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2011 ∧ Nat.Prime (x ^ 2 + (2 * 2011 + 1 - x) ^ 2) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2012 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2012 ∧ Nat.Prime (x ^ 2 + (2 * 2012 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2013 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2013 ∧ Nat.Prime (x ^ 2 + (2 * 2013 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2014 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2014 ∧ Nat.Prime (x ^ 2 + (2 * 2014 + 1 - x) ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2015 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2015 ∧ Nat.Prime (x ^ 2 + (2 * 2015 + 1 - x) ^ 2) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2016 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2016 ∧ Nat.Prime (x ^ 2 + (2 * 2016 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2017 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2017 ∧ Nat.Prime (x ^ 2 + (2 * 2017 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2018 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2018 ∧ Nat.Prime (x ^ 2 + (2 * 2018 + 1 - x) ^ 2) :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2019 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2019 ∧ Nat.Prime (x ^ 2 + (2 * 2019 + 1 - x) ^ 2) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2020 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2020 ∧ Nat.Prime (x ^ 2 + (2 * 2020 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2021 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2021 ∧ Nat.Prime (x ^ 2 + (2 * 2021 + 1 - x) ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2022 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2022 ∧ Nat.Prime (x ^ 2 + (2 * 2022 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2023 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2023 ∧ Nat.Prime (x ^ 2 + (2 * 2023 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2024 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2024 ∧ Nat.Prime (x ^ 2 + (2 * 2024 + 1 - x) ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2025 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2025 ∧ Nat.Prime (x ^ 2 + (2 * 2025 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2026 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2026 ∧ Nat.Prime (x ^ 2 + (2 * 2026 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2027 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2027 ∧ Nat.Prime (x ^ 2 + (2 * 2027 + 1 - x) ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2028 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2028 ∧ Nat.Prime (x ^ 2 + (2 * 2028 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2029 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2029 ∧ Nat.Prime (x ^ 2 + (2 * 2029 + 1 - x) ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2030 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2030 ∧ Nat.Prime (x ^ 2 + (2 * 2030 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2031 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2031 ∧ Nat.Prime (x ^ 2 + (2 * 2031 + 1 - x) ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2032 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2032 ∧ Nat.Prime (x ^ 2 + (2 * 2032 + 1 - x) ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2033 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2033 ∧ Nat.Prime (x ^ 2 + (2 * 2033 + 1 - x) ^ 2) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2034 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2034 ∧ Nat.Prime (x ^ 2 + (2 * 2034 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2035 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2035 ∧ Nat.Prime (x ^ 2 + (2 * 2035 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2036 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2036 ∧ Nat.Prime (x ^ 2 + (2 * 2036 + 1 - x) ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2037 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2037 ∧ Nat.Prime (x ^ 2 + (2 * 2037 + 1 - x) ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2038 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2038 ∧ Nat.Prime (x ^ 2 + (2 * 2038 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2039 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2039 ∧ Nat.Prime (x ^ 2 + (2 * 2039 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2040 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2040 ∧ Nat.Prime (x ^ 2 + (2 * 2040 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2041 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2041 ∧ Nat.Prime (x ^ 2 + (2 * 2041 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2042 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2042 ∧ Nat.Prime (x ^ 2 + (2 * 2042 + 1 - x) ^ 2) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2043 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2043 ∧ Nat.Prime (x ^ 2 + (2 * 2043 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2044 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2044 ∧ Nat.Prime (x ^ 2 + (2 * 2044 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2045 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2045 ∧ Nat.Prime (x ^ 2 + (2 * 2045 + 1 - x) ^ 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2046 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2046 ∧ Nat.Prime (x ^ 2 + (2 * 2046 + 1 - x) ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2047 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2047 ∧ Nat.Prime (x ^ 2 + (2 * 2047 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2048 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2048 ∧ Nat.Prime (x ^ 2 + (2 * 2048 + 1 - x) ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2049 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2049 ∧ Nat.Prime (x ^ 2 + (2 * 2049 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2050 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2050 ∧ Nat.Prime (x ^ 2 + (2 * 2050 + 1 - x) ^ 2) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2051 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2051 ∧ Nat.Prime (x ^ 2 + (2 * 2051 + 1 - x) ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2052 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2052 ∧ Nat.Prime (x ^ 2 + (2 * 2052 + 1 - x) ^ 2) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2053 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2053 ∧ Nat.Prime (x ^ 2 + (2 * 2053 + 1 - x) ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2054 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2054 ∧ Nat.Prime (x ^ 2 + (2 * 2054 + 1 - x) ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2055 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2055 ∧ Nat.Prime (x ^ 2 + (2 * 2055 + 1 - x) ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2056 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2056 ∧ Nat.Prime (x ^ 2 + (2 * 2056 + 1 - x) ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2057 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2057 ∧ Nat.Prime (x ^ 2 + (2 * 2057 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2058 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2058 ∧ Nat.Prime (x ^ 2 + (2 * 2058 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2059 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2059 ∧ Nat.Prime (x ^ 2 + (2 * 2059 + 1 - x) ^ 2) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2060 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2060 ∧ Nat.Prime (x ^ 2 + (2 * 2060 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2061 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2061 ∧ Nat.Prime (x ^ 2 + (2 * 2061 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2062 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2062 ∧ Nat.Prime (x ^ 2 + (2 * 2062 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2063 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2063 ∧ Nat.Prime (x ^ 2 + (2 * 2063 + 1 - x) ^ 2) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2064 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2064 ∧ Nat.Prime (x ^ 2 + (2 * 2064 + 1 - x) ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2065 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2065 ∧ Nat.Prime (x ^ 2 + (2 * 2065 + 1 - x) ^ 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2066 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2066 ∧ Nat.Prime (x ^ 2 + (2 * 2066 + 1 - x) ^ 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2067 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2067 ∧ Nat.Prime (x ^ 2 + (2 * 2067 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2068 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2068 ∧ Nat.Prime (x ^ 2 + (2 * 2068 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2069 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2069 ∧ Nat.Prime (x ^ 2 + (2 * 2069 + 1 - x) ^ 2) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2070 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2070 ∧ Nat.Prime (x ^ 2 + (2 * 2070 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2071 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2071 ∧ Nat.Prime (x ^ 2 + (2 * 2071 + 1 - x) ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2072 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2072 ∧ Nat.Prime (x ^ 2 + (2 * 2072 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2073 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2073 ∧ Nat.Prime (x ^ 2 + (2 * 2073 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2074 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2074 ∧ Nat.Prime (x ^ 2 + (2 * 2074 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2075 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2075 ∧ Nat.Prime (x ^ 2 + (2 * 2075 + 1 - x) ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2076 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2076 ∧ Nat.Prime (x ^ 2 + (2 * 2076 + 1 - x) ^ 2) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2077 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2077 ∧ Nat.Prime (x ^ 2 + (2 * 2077 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2078 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2078 ∧ Nat.Prime (x ^ 2 + (2 * 2078 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2079 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2079 ∧ Nat.Prime (x ^ 2 + (2 * 2079 + 1 - x) ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2080 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2080 ∧ Nat.Prime (x ^ 2 + (2 * 2080 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2081 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2081 ∧ Nat.Prime (x ^ 2 + (2 * 2081 + 1 - x) ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2082 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2082 ∧ Nat.Prime (x ^ 2 + (2 * 2082 + 1 - x) ^ 2) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2083 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2083 ∧ Nat.Prime (x ^ 2 + (2 * 2083 + 1 - x) ^ 2) :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2084 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2084 ∧ Nat.Prime (x ^ 2 + (2 * 2084 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2085 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2085 ∧ Nat.Prime (x ^ 2 + (2 * 2085 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2086 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2086 ∧ Nat.Prime (x ^ 2 + (2 * 2086 + 1 - x) ^ 2) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2087 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2087 ∧ Nat.Prime (x ^ 2 + (2 * 2087 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2088 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2088 ∧ Nat.Prime (x ^ 2 + (2 * 2088 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2089 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2089 ∧ Nat.Prime (x ^ 2 + (2 * 2089 + 1 - x) ^ 2) :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2090 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2090 ∧ Nat.Prime (x ^ 2 + (2 * 2090 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2091 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2091 ∧ Nat.Prime (x ^ 2 + (2 * 2091 + 1 - x) ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2092 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2092 ∧ Nat.Prime (x ^ 2 + (2 * 2092 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2093 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2093 ∧ Nat.Prime (x ^ 2 + (2 * 2093 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2094 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2094 ∧ Nat.Prime (x ^ 2 + (2 * 2094 + 1 - x) ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2095 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2095 ∧ Nat.Prime (x ^ 2 + (2 * 2095 + 1 - x) ^ 2) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2096 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2096 ∧ Nat.Prime (x ^ 2 + (2 * 2096 + 1 - x) ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2097 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2097 ∧ Nat.Prime (x ^ 2 + (2 * 2097 + 1 - x) ^ 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2098 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2098 ∧ Nat.Prime (x ^ 2 + (2 * 2098 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2099 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2099 ∧ Nat.Prime (x ^ 2 + (2 * 2099 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2100 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2100 ∧ Nat.Prime (x ^ 2 + (2 * 2100 + 1 - x) ^ 2) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2101 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2101 ∧ Nat.Prime (x ^ 2 + (2 * 2101 + 1 - x) ^ 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2102 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2102 ∧ Nat.Prime (x ^ 2 + (2 * 2102 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2103 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2103 ∧ Nat.Prime (x ^ 2 + (2 * 2103 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2104 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2104 ∧ Nat.Prime (x ^ 2 + (2 * 2104 + 1 - x) ^ 2) :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2105 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2105 ∧ Nat.Prime (x ^ 2 + (2 * 2105 + 1 - x) ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2106 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2106 ∧ Nat.Prime (x ^ 2 + (2 * 2106 + 1 - x) ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2107 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2107 ∧ Nat.Prime (x ^ 2 + (2 * 2107 + 1 - x) ^ 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2108 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2108 ∧ Nat.Prime (x ^ 2 + (2 * 2108 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2109 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2109 ∧ Nat.Prime (x ^ 2 + (2 * 2109 + 1 - x) ^ 2) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2110 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2110 ∧ Nat.Prime (x ^ 2 + (2 * 2110 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2111 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2111 ∧ Nat.Prime (x ^ 2 + (2 * 2111 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2112 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2112 ∧ Nat.Prime (x ^ 2 + (2 * 2112 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2113 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2113 ∧ Nat.Prime (x ^ 2 + (2 * 2113 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2114 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2114 ∧ Nat.Prime (x ^ 2 + (2 * 2114 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2115 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2115 ∧ Nat.Prime (x ^ 2 + (2 * 2115 + 1 - x) ^ 2) :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2116 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2116 ∧ Nat.Prime (x ^ 2 + (2 * 2116 + 1 - x) ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2117 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2117 ∧ Nat.Prime (x ^ 2 + (2 * 2117 + 1 - x) ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2118 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2118 ∧ Nat.Prime (x ^ 2 + (2 * 2118 + 1 - x) ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2119 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2119 ∧ Nat.Prime (x ^ 2 + (2 * 2119 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2120 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2120 ∧ Nat.Prime (x ^ 2 + (2 * 2120 + 1 - x) ^ 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2121 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2121 ∧ Nat.Prime (x ^ 2 + (2 * 2121 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2122 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2122 ∧ Nat.Prime (x ^ 2 + (2 * 2122 + 1 - x) ^ 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2123 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2123 ∧ Nat.Prime (x ^ 2 + (2 * 2123 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2124 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2124 ∧ Nat.Prime (x ^ 2 + (2 * 2124 + 1 - x) ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2125 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2125 ∧ Nat.Prime (x ^ 2 + (2 * 2125 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2126 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2126 ∧ Nat.Prime (x ^ 2 + (2 * 2126 + 1 - x) ^ 2) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2127 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2127 ∧ Nat.Prime (x ^ 2 + (2 * 2127 + 1 - x) ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2128 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2128 ∧ Nat.Prime (x ^ 2 + (2 * 2128 + 1 - x) ^ 2) :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2129 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2129 ∧ Nat.Prime (x ^ 2 + (2 * 2129 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2130 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2130 ∧ Nat.Prime (x ^ 2 + (2 * 2130 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2131 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2131 ∧ Nat.Prime (x ^ 2 + (2 * 2131 + 1 - x) ^ 2) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2132 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2132 ∧ Nat.Prime (x ^ 2 + (2 * 2132 + 1 - x) ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2133 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2133 ∧ Nat.Prime (x ^ 2 + (2 * 2133 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2134 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2134 ∧ Nat.Prime (x ^ 2 + (2 * 2134 + 1 - x) ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2135 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2135 ∧ Nat.Prime (x ^ 2 + (2 * 2135 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2136 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2136 ∧ Nat.Prime (x ^ 2 + (2 * 2136 + 1 - x) ^ 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2137 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2137 ∧ Nat.Prime (x ^ 2 + (2 * 2137 + 1 - x) ^ 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2138 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2138 ∧ Nat.Prime (x ^ 2 + (2 * 2138 + 1 - x) ^ 2) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2139 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2139 ∧ Nat.Prime (x ^ 2 + (2 * 2139 + 1 - x) ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2140 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2140 ∧ Nat.Prime (x ^ 2 + (2 * 2140 + 1 - x) ^ 2) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2141 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2141 ∧ Nat.Prime (x ^ 2 + (2 * 2141 + 1 - x) ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2142 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2142 ∧ Nat.Prime (x ^ 2 + (2 * 2142 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2143 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2143 ∧ Nat.Prime (x ^ 2 + (2 * 2143 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2144 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2144 ∧ Nat.Prime (x ^ 2 + (2 * 2144 + 1 - x) ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2145 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2145 ∧ Nat.Prime (x ^ 2 + (2 * 2145 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2146 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2146 ∧ Nat.Prime (x ^ 2 + (2 * 2146 + 1 - x) ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2147 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2147 ∧ Nat.Prime (x ^ 2 + (2 * 2147 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2148 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2148 ∧ Nat.Prime (x ^ 2 + (2 * 2148 + 1 - x) ^ 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2149 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2149 ∧ Nat.Prime (x ^ 2 + (2 * 2149 + 1 - x) ^ 2) :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2150 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2150 ∧ Nat.Prime (x ^ 2 + (2 * 2150 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_2001_2020 (n : ℕ) (hlo : 2001 ≤ n) (hhi : n ≤ 2020) :
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 2 + (2 * n + 1 - x) ^ 2) := by
  interval_cases n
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
  · exact exists_2019
  · exact exists_2020
private theorem exists_block_2021_2040 (n : ℕ) (hlo : 2021 ≤ n) (hhi : n ≤ 2040) :
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 2 + (2 * n + 1 - x) ^ 2) := by
  interval_cases n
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
  · exact exists_2039
  · exact exists_2040
private theorem exists_block_2041_2060 (n : ℕ) (hlo : 2041 ≤ n) (hhi : n ≤ 2060) :
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 2 + (2 * n + 1 - x) ^ 2) := by
  interval_cases n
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
  · exact exists_2059
  · exact exists_2060
private theorem exists_block_2061_2080 (n : ℕ) (hlo : 2061 ≤ n) (hhi : n ≤ 2080) :
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 2 + (2 * n + 1 - x) ^ 2) := by
  interval_cases n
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
  · exact exists_2079
  · exact exists_2080
private theorem exists_block_2081_2100 (n : ℕ) (hlo : 2081 ≤ n) (hhi : n ≤ 2100) :
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 2 + (2 * n + 1 - x) ^ 2) := by
  interval_cases n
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
  · exact exists_2099
  · exact exists_2100
private theorem exists_block_2101_2120 (n : ℕ) (hlo : 2101 ≤ n) (hhi : n ≤ 2120) :
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 2 + (2 * n + 1 - x) ^ 2) := by
  interval_cases n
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
  · exact exists_2119
  · exact exists_2120
private theorem exists_block_2121_2140 (n : ℕ) (hlo : 2121 ≤ n) (hhi : n ≤ 2140) :
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 2 + (2 * n + 1 - x) ^ 2) := by
  interval_cases n
  · exact exists_2121
  · exact exists_2122
  · exact exists_2123
  · exact exists_2124
  · exact exists_2125
  · exact exists_2126
  · exact exists_2127
  · exact exists_2128
  · exact exists_2129
  · exact exists_2130
  · exact exists_2131
  · exact exists_2132
  · exact exists_2133
  · exact exists_2134
  · exact exists_2135
  · exact exists_2136
  · exact exists_2137
  · exact exists_2138
  · exact exists_2139
  · exact exists_2140
private theorem exists_block_2141_2150 (n : ℕ) (hlo : 2141 ≤ n) (hhi : n ≤ 2150) :
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 2 + (2 * n + 1 - x) ^ 2) := by
  interval_cases n
  · exact exists_2141
  · exact exists_2142
  · exact exists_2143
  · exact exists_2144
  · exact exists_2145
  · exact exists_2146
  · exact exists_2147
  · exact exists_2148
  · exact exists_2149
  · exact exists_2150

private theorem exists_of_range (n : ℕ) (hn : 2000 < n) (hN : n ≤ 2150) :
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 2 + (2 * n + 1 - x) ^ 2) := by
  rcases Nat.lt_or_ge n 2021 with h2021 | h2021
  · exact exists_block_2001_2020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h2021)
  rcases Nat.lt_or_ge n 2041 with h2041 | h2041
  · exact exists_block_2021_2040 n h2021 (Nat.lt_succ_iff.mp h2041)
  rcases Nat.lt_or_ge n 2061 with h2061 | h2061
  · exact exists_block_2041_2060 n h2041 (Nat.lt_succ_iff.mp h2061)
  rcases Nat.lt_or_ge n 2081 with h2081 | h2081
  · exact exists_block_2061_2080 n h2061 (Nat.lt_succ_iff.mp h2081)
  rcases Nat.lt_or_ge n 2101 with h2101 | h2101
  · exact exists_block_2081_2100 n h2081 (Nat.lt_succ_iff.mp h2101)
  rcases Nat.lt_or_ge n 2121 with h2121 | h2121
  · exact exists_block_2101_2120 n h2101 (Nat.lt_succ_iff.mp h2121)
  rcases Nat.lt_or_ge n 2141 with h2141 | h2141
  · exact exists_block_2121_2140 n h2121 (Nat.lt_succ_iff.mp h2141)
  exact exists_block_2141_2150 n h2141 hN

def H1 : Prop :=
  ∀ n : ℕ, 2000 < n → n ≤ 2150 → ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 2 + (2 * n + 1 - x) ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 2150 < n → 1000 < n → ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 2 + (2 * n + 1 - x) ^ 2)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_OeisA218656_conjecture_2_R1_H2_R1.H2 := by
  intro h1 h2 n h1k hl
  rcases Nat.lt_or_ge 2150 n with h | h
  · exact h2 n h h1k
  · exact h1 n hl h

end OMA.R_OeisA218656_conjecture_2_R1_H2_R1_H2_R1
