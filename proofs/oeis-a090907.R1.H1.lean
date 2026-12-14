-- oeis-a090907.R1.H1: finite range 25 <= n <= 1000, by a chain of primes 29, 31, 37, ..., 991, 1187:
-- for a <= n < p (consecutive chain entries a, p) the prime p satisfies n < p and 5p < 6a <= 6n.
import OMAReductions.R_oeis_a090907_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a090907_R1.H1 := by
  intro n h25 h1000
  by_cases c29 : n < 29
  · exact ⟨29, by norm_num, by omega, by omega⟩
  by_cases c31 : n < 31
  · exact ⟨31, by norm_num, by omega, by omega⟩
  by_cases c37 : n < 37
  · exact ⟨37, by norm_num, by omega, by omega⟩
  by_cases c43 : n < 43
  · exact ⟨43, by norm_num, by omega, by omega⟩
  by_cases c47 : n < 47
  · exact ⟨47, by norm_num, by omega, by omega⟩
  by_cases c53 : n < 53
  · exact ⟨53, by norm_num, by omega, by omega⟩
  by_cases c61 : n < 61
  · exact ⟨61, by norm_num, by omega, by omega⟩
  by_cases c73 : n < 73
  · exact ⟨73, by norm_num, by omega, by omega⟩
  by_cases c83 : n < 83
  · exact ⟨83, by norm_num, by omega, by omega⟩
  by_cases c97 : n < 97
  · exact ⟨97, by norm_num, by omega, by omega⟩
  by_cases c113 : n < 113
  · exact ⟨113, by norm_num, by omega, by omega⟩
  by_cases c131 : n < 131
  · exact ⟨131, by norm_num, by omega, by omega⟩
  by_cases c157 : n < 157
  · exact ⟨157, by norm_num, by omega, by omega⟩
  by_cases c181 : n < 181
  · exact ⟨181, by norm_num, by omega, by omega⟩
  by_cases c211 : n < 211
  · exact ⟨211, by norm_num, by omega, by omega⟩
  by_cases c251 : n < 251
  · exact ⟨251, by norm_num, by omega, by omega⟩
  by_cases c293 : n < 293
  · exact ⟨293, by norm_num, by omega, by omega⟩
  by_cases c349 : n < 349
  · exact ⟨349, by norm_num, by omega, by omega⟩
  by_cases c409 : n < 409
  · exact ⟨409, by norm_num, by omega, by omega⟩
  by_cases c487 : n < 487
  · exact ⟨487, by norm_num, by omega, by omega⟩
  by_cases c577 : n < 577
  · exact ⟨577, by norm_num, by omega, by omega⟩
  by_cases c691 : n < 691
  · exact ⟨691, by norm_num, by omega, by omega⟩
  by_cases c829 : n < 829
  · exact ⟨829, by norm_num, by omega, by omega⟩
  by_cases c991 : n < 991
  · exact ⟨991, by norm_num, by omega, by omega⟩
  by_cases c1187 : n < 1187
  · exact ⟨1187, by norm_num, by omega, by omega⟩
  omega
