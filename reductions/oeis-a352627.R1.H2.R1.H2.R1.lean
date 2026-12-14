import OMAReductions.R_oeis_a352627_R1_H2_R1
import Mathlib

/-
  Every n ≡ 2 mod 4 with 2000 < n ≤ 2150 is a^2 + 2b^2 + c^4 + 4d^4 + c^2 d^2.
  The leftover is every such n > 2150.
-/

namespace OMA.R_oeis_a352627_R1_H2_R1_H2_R1

private theorem exists_2001 (hm : 2001 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2001 :=
  absurd hm (by norm_num)
private theorem exists_2002 (hm : 2002 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2002 :=
  ⟨44, 1, 0, 2, by norm_num⟩
private theorem exists_2003 (hm : 2003 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2003 :=
  absurd hm (by norm_num)
private theorem exists_2004 (hm : 2004 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2004 :=
  absurd hm (by norm_num)
private theorem exists_2005 (hm : 2005 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2005 :=
  absurd hm (by norm_num)
private theorem exists_2006 (hm : 2006 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2006 :=
  ⟨42, 11, 0, 0, by norm_num⟩
private theorem exists_2007 (hm : 2007 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2007 :=
  absurd hm (by norm_num)
private theorem exists_2008 (hm : 2008 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2008 :=
  absurd hm (by norm_num)
private theorem exists_2009 (hm : 2009 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2009 :=
  absurd hm (by norm_num)
private theorem exists_2010 (hm : 2010 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2010 :=
  ⟨42, 11, 0, 1, by norm_num⟩
private theorem exists_2011 (hm : 2011 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2011 :=
  absurd hm (by norm_num)
private theorem exists_2012 (hm : 2012 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2012 :=
  absurd hm (by norm_num)
private theorem exists_2013 (hm : 2013 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2013 :=
  absurd hm (by norm_num)
private theorem exists_2014 (hm : 2014 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2014 :=
  ⟨44, 6, 1, 1, by norm_num⟩
private theorem exists_2015 (hm : 2015 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2015 :=
  absurd hm (by norm_num)
private theorem exists_2016 (hm : 2016 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2016 :=
  absurd hm (by norm_num)
private theorem exists_2017 (hm : 2017 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2017 :=
  absurd hm (by norm_num)
private theorem exists_2018 (hm : 2018 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2018 :=
  ⟨36, 19, 0, 0, by norm_num⟩
private theorem exists_2019 (hm : 2019 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2019 :=
  absurd hm (by norm_num)
private theorem exists_2020 (hm : 2020 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2020 :=
  absurd hm (by norm_num)
private theorem exists_2021 (hm : 2021 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2021 :=
  absurd hm (by norm_num)
private theorem exists_2022 (hm : 2022 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2022 :=
  ⟨38, 17, 0, 0, by norm_num⟩
private theorem exists_2023 (hm : 2023 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2023 :=
  absurd hm (by norm_num)
private theorem exists_2024 (hm : 2024 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2024 :=
  absurd hm (by norm_num)
private theorem exists_2025 (hm : 2025 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2025 :=
  absurd hm (by norm_num)
private theorem exists_2026 (hm : 2026 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2026 :=
  ⟨38, 17, 0, 1, by norm_num⟩
private theorem exists_2027 (hm : 2027 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2027 :=
  absurd hm (by norm_num)
private theorem exists_2028 (hm : 2028 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2028 :=
  absurd hm (by norm_num)
private theorem exists_2029 (hm : 2029 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2029 :=
  absurd hm (by norm_num)
private theorem exists_2030 (hm : 2030 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2030 :=
  ⟨42, 11, 2, 1, by norm_num⟩
private theorem exists_2031 (hm : 2031 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2031 :=
  absurd hm (by norm_num)
private theorem exists_2032 (hm : 2032 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2032 :=
  absurd hm (by norm_num)
private theorem exists_2033 (hm : 2033 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2033 :=
  absurd hm (by norm_num)
private theorem exists_2034 (hm : 2034 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2034 :=
  ⟨44, 7, 0, 0, by norm_num⟩
private theorem exists_2035 (hm : 2035 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2035 :=
  absurd hm (by norm_num)
private theorem exists_2036 (hm : 2036 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2036 :=
  absurd hm (by norm_num)
private theorem exists_2037 (hm : 2037 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2037 :=
  absurd hm (by norm_num)
private theorem exists_2038 (hm : 2038 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2038 :=
  ⟨34, 21, 0, 0, by norm_num⟩
private theorem exists_2039 (hm : 2039 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2039 :=
  absurd hm (by norm_num)
private theorem exists_2040 (hm : 2040 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2040 :=
  absurd hm (by norm_num)
private theorem exists_2041 (hm : 2041 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2041 :=
  absurd hm (by norm_num)
private theorem exists_2042 (hm : 2042 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2042 :=
  ⟨34, 21, 0, 1, by norm_num⟩
private theorem exists_2043 (hm : 2043 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2043 :=
  absurd hm (by norm_num)
private theorem exists_2044 (hm : 2044 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2044 :=
  absurd hm (by norm_num)
private theorem exists_2045 (hm : 2045 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2045 :=
  absurd hm (by norm_num)
private theorem exists_2046 (hm : 2046 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2046 :=
  ⟨43, 8, 1, 2, by norm_num⟩
private theorem exists_2047 (hm : 2047 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2047 :=
  absurd hm (by norm_num)
private theorem exists_2048 (hm : 2048 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2048 :=
  absurd hm (by norm_num)
private theorem exists_2049 (hm : 2049 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2049 :=
  absurd hm (by norm_num)
private theorem exists_2050 (hm : 2050 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2050 :=
  ⟨40, 15, 0, 0, by norm_num⟩
private theorem exists_2051 (hm : 2051 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2051 :=
  absurd hm (by norm_num)
private theorem exists_2052 (hm : 2052 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2052 :=
  absurd hm (by norm_num)
private theorem exists_2053 (hm : 2053 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2053 :=
  absurd hm (by norm_num)
private theorem exists_2054 (hm : 2054 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2054 :=
  ⟨40, 15, 0, 1, by norm_num⟩
private theorem exists_2055 (hm : 2055 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2055 :=
  absurd hm (by norm_num)
private theorem exists_2056 (hm : 2056 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2056 :=
  absurd hm (by norm_num)
private theorem exists_2057 (hm : 2057 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2057 :=
  absurd hm (by norm_num)
private theorem exists_2058 (hm : 2058 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2058 :=
  ⟨34, 17, 0, 3, by norm_num⟩
private theorem exists_2059 (hm : 2059 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2059 :=
  absurd hm (by norm_num)
private theorem exists_2060 (hm : 2060 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2060 :=
  absurd hm (by norm_num)
private theorem exists_2061 (hm : 2061 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2061 :=
  absurd hm (by norm_num)
private theorem exists_2062 (hm : 2062 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2062 :=
  ⟨16, 30, 1, 1, by norm_num⟩
private theorem exists_2063 (hm : 2063 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2063 :=
  absurd hm (by norm_num)
private theorem exists_2064 (hm : 2064 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2064 :=
  absurd hm (by norm_num)
private theorem exists_2065 (hm : 2065 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2065 :=
  absurd hm (by norm_num)
private theorem exists_2066 (hm : 2066 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2066 :=
  ⟨12, 31, 0, 0, by norm_num⟩
private theorem exists_2067 (hm : 2067 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2067 :=
  absurd hm (by norm_num)
private theorem exists_2068 (hm : 2068 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2068 :=
  absurd hm (by norm_num)
private theorem exists_2069 (hm : 2069 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2069 :=
  absurd hm (by norm_num)
private theorem exists_2070 (hm : 2070 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2070 :=
  ⟨12, 31, 0, 1, by norm_num⟩
private theorem exists_2071 (hm : 2071 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2071 :=
  absurd hm (by norm_num)
private theorem exists_2072 (hm : 2072 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2072 :=
  absurd hm (by norm_num)
private theorem exists_2073 (hm : 2073 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2073 :=
  absurd hm (by norm_num)
private theorem exists_2074 (hm : 2074 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2074 :=
  ⟨41, 14, 1, 0, by norm_num⟩
private theorem exists_2075 (hm : 2075 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2075 :=
  absurd hm (by norm_num)
private theorem exists_2076 (hm : 2076 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2076 :=
  absurd hm (by norm_num)
private theorem exists_2077 (hm : 2077 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2077 :=
  absurd hm (by norm_num)
private theorem exists_2078 (hm : 2078 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2078 :=
  ⟨21, 28, 1, 2, by norm_num⟩
private theorem exists_2079 (hm : 2079 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2079 :=
  absurd hm (by norm_num)
private theorem exists_2080 (hm : 2080 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2080 :=
  absurd hm (by norm_num)
private theorem exists_2081 (hm : 2081 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2081 :=
  absurd hm (by norm_num)
private theorem exists_2082 (hm : 2082 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2082 :=
  ⟨32, 23, 0, 0, by norm_num⟩
private theorem exists_2083 (hm : 2083 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2083 :=
  absurd hm (by norm_num)
private theorem exists_2084 (hm : 2084 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2084 :=
  absurd hm (by norm_num)
private theorem exists_2085 (hm : 2085 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2085 :=
  absurd hm (by norm_num)
private theorem exists_2086 (hm : 2086 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2086 :=
  ⟨32, 23, 0, 1, by norm_num⟩
private theorem exists_2087 (hm : 2087 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2087 :=
  absurd hm (by norm_num)
private theorem exists_2088 (hm : 2088 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2088 :=
  absurd hm (by norm_num)
private theorem exists_2089 (hm : 2089 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2089 :=
  absurd hm (by norm_num)
private theorem exists_2090 (hm : 2090 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2090 :=
  ⟨42, 1, 0, 3, by norm_num⟩
private theorem exists_2091 (hm : 2091 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2091 :=
  absurd hm (by norm_num)
private theorem exists_2092 (hm : 2092 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2092 :=
  absurd hm (by norm_num)
private theorem exists_2093 (hm : 2093 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2093 :=
  absurd hm (by norm_num)
private theorem exists_2094 (hm : 2094 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2094 :=
  ⟨45, 0, 1, 2, by norm_num⟩
private theorem exists_2095 (hm : 2095 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2095 :=
  absurd hm (by norm_num)
private theorem exists_2096 (hm : 2096 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2096 :=
  absurd hm (by norm_num)
private theorem exists_2097 (hm : 2097 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2097 :=
  absurd hm (by norm_num)
private theorem exists_2098 (hm : 2098 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2098 :=
  ⟨44, 9, 0, 0, by norm_num⟩
private theorem exists_2099 (hm : 2099 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2099 :=
  absurd hm (by norm_num)
private theorem exists_2100 (hm : 2100 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2100 :=
  absurd hm (by norm_num)
private theorem exists_2101 (hm : 2101 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2101 :=
  absurd hm (by norm_num)
private theorem exists_2102 (hm : 2102 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2102 :=
  ⟨42, 13, 0, 0, by norm_num⟩
private theorem exists_2103 (hm : 2103 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2103 :=
  absurd hm (by norm_num)
private theorem exists_2104 (hm : 2104 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2104 :=
  absurd hm (by norm_num)
private theorem exists_2105 (hm : 2105 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2105 :=
  absurd hm (by norm_num)
private theorem exists_2106 (hm : 2106 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2106 :=
  ⟨42, 13, 0, 1, by norm_num⟩
private theorem exists_2107 (hm : 2107 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2107 :=
  absurd hm (by norm_num)
private theorem exists_2108 (hm : 2108 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2108 :=
  absurd hm (by norm_num)
private theorem exists_2109 (hm : 2109 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2109 :=
  absurd hm (by norm_num)
private theorem exists_2110 (hm : 2110 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2110 :=
  ⟨34, 17, 2, 3, by norm_num⟩
private theorem exists_2111 (hm : 2111 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2111 :=
  absurd hm (by norm_num)
private theorem exists_2112 (hm : 2112 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2112 :=
  absurd hm (by norm_num)
private theorem exists_2113 (hm : 2113 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2113 :=
  absurd hm (by norm_num)
private theorem exists_2114 (hm : 2114 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2114 :=
  ⟨40, 15, 0, 2, by norm_num⟩
private theorem exists_2115 (hm : 2115 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2115 :=
  absurd hm (by norm_num)
private theorem exists_2116 (hm : 2116 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2116 :=
  absurd hm (by norm_num)
private theorem exists_2117 (hm : 2117 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2117 :=
  absurd hm (by norm_num)
private theorem exists_2118 (hm : 2118 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2118 :=
  ⟨46, 1, 0, 0, by norm_num⟩
private theorem exists_2119 (hm : 2119 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2119 :=
  absurd hm (by norm_num)
private theorem exists_2120 (hm : 2120 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2120 :=
  absurd hm (by norm_num)
private theorem exists_2121 (hm : 2121 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2121 :=
  absurd hm (by norm_num)
private theorem exists_2122 (hm : 2122 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2122 :=
  ⟨46, 1, 0, 1, by norm_num⟩
private theorem exists_2123 (hm : 2123 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2123 :=
  absurd hm (by norm_num)
private theorem exists_2124 (hm : 2124 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2124 :=
  absurd hm (by norm_num)
private theorem exists_2125 (hm : 2125 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2125 :=
  absurd hm (by norm_num)
private theorem exists_2126 (hm : 2126 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2126 :=
  ⟨45, 4, 1, 2, by norm_num⟩
private theorem exists_2127 (hm : 2127 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2127 :=
  absurd hm (by norm_num)
private theorem exists_2128 (hm : 2128 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2128 :=
  absurd hm (by norm_num)
private theorem exists_2129 (hm : 2129 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2129 :=
  absurd hm (by norm_num)
private theorem exists_2130 (hm : 2130 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2130 :=
  ⟨12, 31, 0, 2, by norm_num⟩
private theorem exists_2131 (hm : 2131 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2131 :=
  absurd hm (by norm_num)
private theorem exists_2132 (hm : 2132 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2132 :=
  absurd hm (by norm_num)
private theorem exists_2133 (hm : 2133 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2133 :=
  absurd hm (by norm_num)
private theorem exists_2134 (hm : 2134 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2134 :=
  ⟨46, 3, 0, 0, by norm_num⟩
private theorem exists_2135 (hm : 2135 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2135 :=
  absurd hm (by norm_num)
private theorem exists_2136 (hm : 2136 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2136 :=
  absurd hm (by norm_num)
private theorem exists_2137 (hm : 2137 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2137 :=
  absurd hm (by norm_num)
private theorem exists_2138 (hm : 2138 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2138 :=
  ⟨46, 3, 0, 1, by norm_num⟩
private theorem exists_2139 (hm : 2139 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2139 :=
  absurd hm (by norm_num)
private theorem exists_2140 (hm : 2140 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2140 :=
  absurd hm (by norm_num)
private theorem exists_2141 (hm : 2141 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2141 :=
  absurd hm (by norm_num)
private theorem exists_2142 (hm : 2142 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2142 :=
  ⟨44, 10, 1, 1, by norm_num⟩
private theorem exists_2143 (hm : 2143 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2143 :=
  absurd hm (by norm_num)
private theorem exists_2144 (hm : 2144 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2144 :=
  absurd hm (by norm_num)
private theorem exists_2145 (hm : 2145 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2145 :=
  absurd hm (by norm_num)
private theorem exists_2146 (hm : 2146 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2146 :=
  ⟨32, 23, 0, 2, by norm_num⟩
private theorem exists_2147 (hm : 2147 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2147 :=
  absurd hm (by norm_num)
private theorem exists_2148 (hm : 2148 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2148 :=
  absurd hm (by norm_num)
private theorem exists_2149 (hm : 2149 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2149 :=
  absurd hm (by norm_num)
private theorem exists_2150 (hm : 2150 % 4 = 2) : ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = 2150 :=
  ⟨30, 25, 0, 0, by norm_num⟩
private theorem exists_block_2001_2020 (n : ℕ) (hlo : 2001 ≤ n) (hhi : n ≤ 2020) (hm : n % 4 = 2) :
    ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = n := by
  interval_cases n
  · exact exists_2001 hm
  · exact exists_2002 hm
  · exact exists_2003 hm
  · exact exists_2004 hm
  · exact exists_2005 hm
  · exact exists_2006 hm
  · exact exists_2007 hm
  · exact exists_2008 hm
  · exact exists_2009 hm
  · exact exists_2010 hm
  · exact exists_2011 hm
  · exact exists_2012 hm
  · exact exists_2013 hm
  · exact exists_2014 hm
  · exact exists_2015 hm
  · exact exists_2016 hm
  · exact exists_2017 hm
  · exact exists_2018 hm
  · exact exists_2019 hm
  · exact exists_2020 hm
private theorem exists_block_2021_2040 (n : ℕ) (hlo : 2021 ≤ n) (hhi : n ≤ 2040) (hm : n % 4 = 2) :
    ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = n := by
  interval_cases n
  · exact exists_2021 hm
  · exact exists_2022 hm
  · exact exists_2023 hm
  · exact exists_2024 hm
  · exact exists_2025 hm
  · exact exists_2026 hm
  · exact exists_2027 hm
  · exact exists_2028 hm
  · exact exists_2029 hm
  · exact exists_2030 hm
  · exact exists_2031 hm
  · exact exists_2032 hm
  · exact exists_2033 hm
  · exact exists_2034 hm
  · exact exists_2035 hm
  · exact exists_2036 hm
  · exact exists_2037 hm
  · exact exists_2038 hm
  · exact exists_2039 hm
  · exact exists_2040 hm
private theorem exists_block_2041_2060 (n : ℕ) (hlo : 2041 ≤ n) (hhi : n ≤ 2060) (hm : n % 4 = 2) :
    ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = n := by
  interval_cases n
  · exact exists_2041 hm
  · exact exists_2042 hm
  · exact exists_2043 hm
  · exact exists_2044 hm
  · exact exists_2045 hm
  · exact exists_2046 hm
  · exact exists_2047 hm
  · exact exists_2048 hm
  · exact exists_2049 hm
  · exact exists_2050 hm
  · exact exists_2051 hm
  · exact exists_2052 hm
  · exact exists_2053 hm
  · exact exists_2054 hm
  · exact exists_2055 hm
  · exact exists_2056 hm
  · exact exists_2057 hm
  · exact exists_2058 hm
  · exact exists_2059 hm
  · exact exists_2060 hm
private theorem exists_block_2061_2080 (n : ℕ) (hlo : 2061 ≤ n) (hhi : n ≤ 2080) (hm : n % 4 = 2) :
    ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = n := by
  interval_cases n
  · exact exists_2061 hm
  · exact exists_2062 hm
  · exact exists_2063 hm
  · exact exists_2064 hm
  · exact exists_2065 hm
  · exact exists_2066 hm
  · exact exists_2067 hm
  · exact exists_2068 hm
  · exact exists_2069 hm
  · exact exists_2070 hm
  · exact exists_2071 hm
  · exact exists_2072 hm
  · exact exists_2073 hm
  · exact exists_2074 hm
  · exact exists_2075 hm
  · exact exists_2076 hm
  · exact exists_2077 hm
  · exact exists_2078 hm
  · exact exists_2079 hm
  · exact exists_2080 hm
private theorem exists_block_2081_2100 (n : ℕ) (hlo : 2081 ≤ n) (hhi : n ≤ 2100) (hm : n % 4 = 2) :
    ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = n := by
  interval_cases n
  · exact exists_2081 hm
  · exact exists_2082 hm
  · exact exists_2083 hm
  · exact exists_2084 hm
  · exact exists_2085 hm
  · exact exists_2086 hm
  · exact exists_2087 hm
  · exact exists_2088 hm
  · exact exists_2089 hm
  · exact exists_2090 hm
  · exact exists_2091 hm
  · exact exists_2092 hm
  · exact exists_2093 hm
  · exact exists_2094 hm
  · exact exists_2095 hm
  · exact exists_2096 hm
  · exact exists_2097 hm
  · exact exists_2098 hm
  · exact exists_2099 hm
  · exact exists_2100 hm
private theorem exists_block_2101_2120 (n : ℕ) (hlo : 2101 ≤ n) (hhi : n ≤ 2120) (hm : n % 4 = 2) :
    ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = n := by
  interval_cases n
  · exact exists_2101 hm
  · exact exists_2102 hm
  · exact exists_2103 hm
  · exact exists_2104 hm
  · exact exists_2105 hm
  · exact exists_2106 hm
  · exact exists_2107 hm
  · exact exists_2108 hm
  · exact exists_2109 hm
  · exact exists_2110 hm
  · exact exists_2111 hm
  · exact exists_2112 hm
  · exact exists_2113 hm
  · exact exists_2114 hm
  · exact exists_2115 hm
  · exact exists_2116 hm
  · exact exists_2117 hm
  · exact exists_2118 hm
  · exact exists_2119 hm
  · exact exists_2120 hm
private theorem exists_block_2121_2140 (n : ℕ) (hlo : 2121 ≤ n) (hhi : n ≤ 2140) (hm : n % 4 = 2) :
    ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = n := by
  interval_cases n
  · exact exists_2121 hm
  · exact exists_2122 hm
  · exact exists_2123 hm
  · exact exists_2124 hm
  · exact exists_2125 hm
  · exact exists_2126 hm
  · exact exists_2127 hm
  · exact exists_2128 hm
  · exact exists_2129 hm
  · exact exists_2130 hm
  · exact exists_2131 hm
  · exact exists_2132 hm
  · exact exists_2133 hm
  · exact exists_2134 hm
  · exact exists_2135 hm
  · exact exists_2136 hm
  · exact exists_2137 hm
  · exact exists_2138 hm
  · exact exists_2139 hm
  · exact exists_2140 hm
private theorem exists_block_2141_2150 (n : ℕ) (hlo : 2141 ≤ n) (hhi : n ≤ 2150) (hm : n % 4 = 2) :
    ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = n := by
  interval_cases n
  · exact exists_2141 hm
  · exact exists_2142 hm
  · exact exists_2143 hm
  · exact exists_2144 hm
  · exact exists_2145 hm
  · exact exists_2146 hm
  · exact exists_2147 hm
  · exact exists_2148 hm
  · exact exists_2149 hm
  · exact exists_2150 hm

private theorem exists_of_range (n : ℕ) (hn : 2000 < n) (hN : n ≤ 2150) (hm : n % 4 = 2) :
    ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = n := by
  rcases Nat.lt_or_ge n 2021 with h2021 | h2021
  · exact exists_block_2001_2020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h2021) hm
  rcases Nat.lt_or_ge n 2041 with h2041 | h2041
  · exact exists_block_2021_2040 n h2021 (Nat.lt_succ_iff.mp h2041) hm
  rcases Nat.lt_or_ge n 2061 with h2061 | h2061
  · exact exists_block_2041_2060 n h2041 (Nat.lt_succ_iff.mp h2061) hm
  rcases Nat.lt_or_ge n 2081 with h2081 | h2081
  · exact exists_block_2061_2080 n h2061 (Nat.lt_succ_iff.mp h2081) hm
  rcases Nat.lt_or_ge n 2101 with h2101 | h2101
  · exact exists_block_2081_2100 n h2081 (Nat.lt_succ_iff.mp h2101) hm
  rcases Nat.lt_or_ge n 2121 with h2121 | h2121
  · exact exists_block_2101_2120 n h2101 (Nat.lt_succ_iff.mp h2121) hm
  rcases Nat.lt_or_ge n 2141 with h2141 | h2141
  · exact exists_block_2121_2140 n h2121 (Nat.lt_succ_iff.mp h2141) hm
  exact exists_block_2141_2150 n h2141 hN hm

def H1 : Prop :=
  ∀ n : ℕ, 2000 < n → n ≤ 2150 → n % 4 = 2 → ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = n

def H2 : Prop :=
  ∀ n : ℕ, 2150 < n → n % 4 = 2 → ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = n

theorem H1_holds : H1 := by
  intro n hn hN hm
  exact exists_of_range n hn hN hm

theorem main : H1 → H2 → OMA.R_oeis_a352627_R1_H2_R1.H2 := by
  intro h1 h2 n hm hl
  rcases Nat.lt_or_ge 2150 n with h | h
  · exact h2 n h hm
  · exact h1 n hl h hm

end OMA.R_oeis_a352627_R1_H2_R1_H2_R1
