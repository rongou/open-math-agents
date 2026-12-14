import OMAReductions.R_oeis_a061712_R1
import Mathlib

/-!
Two hundred explicit primes with prescribed binary Hamming weights.
Primality uses Lucas certificates and `reduce_mod_char`; every factor is
proved recursively, without `native_decide`, `sorry`, or new axioms.
-/

namespace OMA.A061712

private theorem prime_dvd_factors (q : ℕ) (hq : q.Prime) (fs : List (ℕ × ℕ))
    (hfs : ∀ f ∈ fs, f.1.Prime) (hd : q ∣ (fs.map fun f => f.1 ^ f.2).prod) :
    ∃ f ∈ fs, q = f.1 := by
  induction fs with
  | nil =>
    have hq1 : q ∣ 1 := by simpa using hd
    exact (hq.ne_one (Nat.dvd_one.mp hq1)).elim
  | cons f fs ih =>
    rw [List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with hf | hh
    · exact ⟨f, List.mem_cons_self, (Nat.prime_dvd_prime_iff_eq hq
        (hfs f List.mem_cons_self)).mp (hq.dvd_of_dvd_pow hf)⟩
    · obtain ⟨g, hg, he⟩ := ih (fun _ h => hfs _ (List.mem_cons_of_mem _ h)) hh
      exact ⟨g, List.mem_cons_of_mem _ hg, he⟩

private theorem lucas (n base : ℕ) (factors : List (ℕ × ℕ))
    (hprod : (factors.map fun f => f.1 ^ f.2).prod = n - 1)
    (hpow : (base : ZMod n) ^ (n - 1) = 1)
    (hcheck : ∀ f ∈ factors, f.1.Prime ∧ (base : ZMod n) ^ ((n - 1) / f.1) ≠ 1) :
    n.Prime := by
  apply lucas_primality n (base : ZMod n) hpow
  intro q hq hqd
  rw [← hprod] at hqd
  obtain ⟨f, hf, rfl⟩ := prime_dvd_factors q hq factors (fun f h => (hcheck f h).1) hqd
  exact (hcheck f hf).2

theorem p_2 : Nat.Prime 2 := by norm_num1
theorem p_3 : Nat.Prime 3 := by norm_num1
theorem p_5 : Nat.Prime 5 := by norm_num1
theorem p_7 : Nat.Prime 7 := by norm_num1
theorem p_11 : Nat.Prime 11 := by norm_num1
theorem p_13 : Nat.Prime 13 := by norm_num1
theorem p_17 : Nat.Prime 17 := by norm_num1
theorem p_19 : Nat.Prime 19 := by norm_num1
theorem p_23 : Nat.Prime 23 := by norm_num1
theorem p_29 : Nat.Prime 29 := by norm_num1
theorem p_31 : Nat.Prime 31 := by norm_num1
theorem p_37 : Nat.Prime 37 := by norm_num1
theorem p_41 : Nat.Prime 41 := by norm_num1
theorem p_43 : Nat.Prime 43 := by norm_num1
theorem p_47 : Nat.Prime 47 := by norm_num1
theorem p_53 : Nat.Prime 53 := by norm_num1
theorem p_59 : Nat.Prime 59 := by norm_num1
theorem p_61 : Nat.Prime 61 := by norm_num1
theorem p_67 : Nat.Prime 67 := by norm_num1
theorem p_71 : Nat.Prime 71 := by norm_num1
theorem p_73 : Nat.Prime 73 := by norm_num1
theorem p_79 : Nat.Prime 79 := by norm_num1
theorem p_83 : Nat.Prime 83 := by norm_num1
theorem p_89 : Nat.Prime 89 := by norm_num1
theorem p_97 : Nat.Prime 97 := by norm_num1
theorem p_101 : Nat.Prime 101 := by norm_num1
theorem p_103 : Nat.Prime 103 := by norm_num1
theorem p_107 : Nat.Prime 107 := by norm_num1
theorem p_109 : Nat.Prime 109 := by norm_num1
theorem p_113 : Nat.Prime 113 := by norm_num1
theorem p_127 : Nat.Prime 127 := by norm_num1
theorem p_131 : Nat.Prime 131 := by norm_num1
theorem p_137 : Nat.Prime 137 := by norm_num1
theorem p_139 : Nat.Prime 139 := by norm_num1
theorem p_149 : Nat.Prime 149 := by norm_num1
theorem p_151 : Nat.Prime 151 := by norm_num1
theorem p_157 : Nat.Prime 157 := by norm_num1
theorem p_163 : Nat.Prime 163 := by norm_num1
theorem p_167 : Nat.Prime 167 := by norm_num1
theorem p_173 : Nat.Prime 173 := by norm_num1
theorem p_179 : Nat.Prime 179 := by norm_num1
theorem p_181 : Nat.Prime 181 := by norm_num1
theorem p_191 : Nat.Prime 191 := by norm_num1
theorem p_193 : Nat.Prime 193 := by norm_num1
theorem p_197 : Nat.Prime 197 := by norm_num1
theorem p_199 : Nat.Prime 199 := by norm_num1
theorem p_211 : Nat.Prime 211 := by norm_num1
theorem p_223 : Nat.Prime 223 := by norm_num1
theorem p_227 : Nat.Prime 227 := by norm_num1
theorem p_229 : Nat.Prime 229 := by norm_num1
theorem p_233 : Nat.Prime 233 := by norm_num1
theorem p_239 : Nat.Prime 239 := by norm_num1
theorem p_241 : Nat.Prime 241 := by norm_num1
theorem p_251 : Nat.Prime 251 := by norm_num1
theorem p_257 : Nat.Prime 257 := by norm_num1
theorem p_263 : Nat.Prime 263 := by norm_num1
theorem p_269 : Nat.Prime 269 := by norm_num1
theorem p_271 : Nat.Prime 271 := by norm_num1
theorem p_277 : Nat.Prime 277 := by norm_num1
theorem p_281 : Nat.Prime 281 := by norm_num1
theorem p_283 : Nat.Prime 283 := by norm_num1
theorem p_293 : Nat.Prime 293 := by norm_num1
theorem p_307 : Nat.Prime 307 := by norm_num1
theorem p_311 : Nat.Prime 311 := by norm_num1
theorem p_313 : Nat.Prime 313 := by norm_num1
theorem p_317 : Nat.Prime 317 := by norm_num1
theorem p_331 : Nat.Prime 331 := by norm_num1
theorem p_337 : Nat.Prime 337 := by norm_num1
theorem p_347 : Nat.Prime 347 := by norm_num1
theorem p_349 : Nat.Prime 349 := by norm_num1
theorem p_353 : Nat.Prime 353 := by norm_num1
theorem p_359 : Nat.Prime 359 := by norm_num1
theorem p_367 : Nat.Prime 367 := by norm_num1
theorem p_373 : Nat.Prime 373 := by norm_num1
theorem p_379 : Nat.Prime 379 := by norm_num1
theorem p_383 : Nat.Prime 383 := by norm_num1
theorem p_389 : Nat.Prime 389 := by norm_num1
theorem p_397 : Nat.Prime 397 := by norm_num1
theorem p_401 : Nat.Prime 401 := by norm_num1
theorem p_409 : Nat.Prime 409 := by norm_num1
theorem p_419 : Nat.Prime 419 := by norm_num1
theorem p_421 : Nat.Prime 421 := by norm_num1
theorem p_431 : Nat.Prime 431 := by norm_num1
theorem p_433 : Nat.Prime 433 := by norm_num1
theorem p_439 : Nat.Prime 439 := by norm_num1
theorem p_443 : Nat.Prime 443 := by norm_num1
theorem p_457 : Nat.Prime 457 := by norm_num1
theorem p_461 : Nat.Prime 461 := by norm_num1
theorem p_463 : Nat.Prime 463 := by norm_num1
theorem p_487 : Nat.Prime 487 := by norm_num1
theorem p_491 : Nat.Prime 491 := by norm_num1
theorem p_499 : Nat.Prime 499 := by norm_num1
theorem p_503 : Nat.Prime 503 := by norm_num1
theorem p_509 : Nat.Prime 509 := by norm_num1
theorem p_521 : Nat.Prime 521 := by norm_num1
theorem p_523 : Nat.Prime 523 := by norm_num1
theorem p_541 : Nat.Prime 541 := by norm_num1
theorem p_547 : Nat.Prime 547 := by norm_num1
theorem p_557 : Nat.Prime 557 := by norm_num1
theorem p_563 : Nat.Prime 563 := by norm_num1
theorem p_569 : Nat.Prime 569 := by norm_num1
theorem p_571 : Nat.Prime 571 := by norm_num1
theorem p_577 : Nat.Prime 577 := by norm_num1
theorem p_587 : Nat.Prime 587 := by norm_num1
theorem p_593 : Nat.Prime 593 := by norm_num1
theorem p_601 : Nat.Prime 601 := by norm_num1
theorem p_607 : Nat.Prime 607 := by norm_num1
theorem p_613 : Nat.Prime 613 := by norm_num1
theorem p_617 : Nat.Prime 617 := by norm_num1
theorem p_619 : Nat.Prime 619 := by norm_num1
theorem p_631 : Nat.Prime 631 := by norm_num1
theorem p_641 : Nat.Prime 641 := by norm_num1
theorem p_647 : Nat.Prime 647 := by norm_num1
theorem p_653 : Nat.Prime 653 := by norm_num1
theorem p_659 : Nat.Prime 659 := by norm_num1
theorem p_661 : Nat.Prime 661 := by norm_num1
theorem p_673 : Nat.Prime 673 := by norm_num1
theorem p_683 : Nat.Prime 683 := by norm_num1
theorem p_691 : Nat.Prime 691 := by norm_num1
theorem p_701 : Nat.Prime 701 := by norm_num1
theorem p_709 : Nat.Prime 709 := by norm_num1
theorem p_719 : Nat.Prime 719 := by norm_num1
theorem p_727 : Nat.Prime 727 := by norm_num1
theorem p_733 : Nat.Prime 733 := by norm_num1
theorem p_739 : Nat.Prime 739 := by norm_num1
theorem p_743 : Nat.Prime 743 := by norm_num1
theorem p_751 : Nat.Prime 751 := by norm_num1
theorem p_757 : Nat.Prime 757 := by norm_num1
theorem p_761 : Nat.Prime 761 := by norm_num1
theorem p_769 : Nat.Prime 769 := by norm_num1
theorem p_773 : Nat.Prime 773 := by norm_num1
theorem p_787 : Nat.Prime 787 := by norm_num1
theorem p_797 : Nat.Prime 797 := by norm_num1
theorem p_809 : Nat.Prime 809 := by norm_num1
theorem p_811 : Nat.Prime 811 := by norm_num1
theorem p_821 : Nat.Prime 821 := by norm_num1
theorem p_823 : Nat.Prime 823 := by norm_num1
theorem p_827 : Nat.Prime 827 := by norm_num1
theorem p_829 : Nat.Prime 829 := by norm_num1
theorem p_853 : Nat.Prime 853 := by norm_num1
theorem p_857 : Nat.Prime 857 := by norm_num1
theorem p_859 : Nat.Prime 859 := by norm_num1
theorem p_863 : Nat.Prime 863 := by norm_num1
theorem p_877 : Nat.Prime 877 := by norm_num1
theorem p_881 : Nat.Prime 881 := by norm_num1
theorem p_887 : Nat.Prime 887 := by norm_num1
theorem p_907 : Nat.Prime 907 := by norm_num1
theorem p_919 : Nat.Prime 919 := by norm_num1
theorem p_929 : Nat.Prime 929 := by norm_num1
theorem p_937 : Nat.Prime 937 := by norm_num1
theorem p_941 : Nat.Prime 941 := by norm_num1
theorem p_947 : Nat.Prime 947 := by norm_num1
theorem p_953 : Nat.Prime 953 := by norm_num1
theorem p_971 : Nat.Prime 971 := by norm_num1
theorem p_977 : Nat.Prime 977 := by norm_num1
theorem p_991 : Nat.Prime 991 := by norm_num1
theorem p_997 : Nat.Prime 997 := by norm_num1
theorem p_1013 : Nat.Prime 1013 := by norm_num1
theorem p_1019 : Nat.Prime 1019 := by norm_num1
theorem p_1033 : Nat.Prime 1033 := by norm_num1
theorem p_1039 : Nat.Prime 1039 := by norm_num1
theorem p_1049 : Nat.Prime 1049 := by norm_num1
theorem p_1051 : Nat.Prime 1051 := by norm_num1
theorem p_1061 : Nat.Prime 1061 := by norm_num1
theorem p_1063 : Nat.Prime 1063 := by norm_num1
theorem p_1093 : Nat.Prime 1093 := by norm_num1
theorem p_1097 : Nat.Prime 1097 := by norm_num1
theorem p_1103 : Nat.Prime 1103 := by norm_num1
theorem p_1109 : Nat.Prime 1109 := by norm_num1
theorem p_1117 : Nat.Prime 1117 := by norm_num1
theorem p_1123 : Nat.Prime 1123 := by norm_num1
theorem p_1151 : Nat.Prime 1151 := by norm_num1
theorem p_1153 : Nat.Prime 1153 := by norm_num1
theorem p_1163 : Nat.Prime 1163 := by norm_num1
theorem p_1171 : Nat.Prime 1171 := by norm_num1
theorem p_1181 : Nat.Prime 1181 := by norm_num1
theorem p_1187 : Nat.Prime 1187 := by norm_num1
theorem p_1193 : Nat.Prime 1193 := by norm_num1
theorem p_1213 : Nat.Prime 1213 := by norm_num1
theorem p_1217 : Nat.Prime 1217 := by norm_num1
theorem p_1229 : Nat.Prime 1229 := by norm_num1
theorem p_1237 : Nat.Prime 1237 := by norm_num1
theorem p_1249 : Nat.Prime 1249 := by norm_num1
theorem p_1259 : Nat.Prime 1259 := by norm_num1
theorem p_1279 : Nat.Prime 1279 := by norm_num1
theorem p_1283 : Nat.Prime 1283 := by norm_num1
theorem p_1291 : Nat.Prime 1291 := by norm_num1
theorem p_1301 : Nat.Prime 1301 := by norm_num1
theorem p_1307 : Nat.Prime 1307 := by norm_num1
theorem p_1321 : Nat.Prime 1321 := by norm_num1
theorem p_1327 : Nat.Prime 1327 := by norm_num1
theorem p_1367 : Nat.Prime 1367 := by norm_num1
theorem p_1381 : Nat.Prime 1381 := by norm_num1
theorem p_1427 : Nat.Prime 1427 := by norm_num1
theorem p_1429 : Nat.Prime 1429 := by norm_num1
theorem p_1433 : Nat.Prime 1433 := by norm_num1
theorem p_1447 : Nat.Prime 1447 := by norm_num1
theorem p_1451 : Nat.Prime 1451 := by norm_num1
theorem p_1453 : Nat.Prime 1453 := by norm_num1
theorem p_1489 : Nat.Prime 1489 := by norm_num1
theorem p_1511 : Nat.Prime 1511 := by norm_num1
theorem p_1531 : Nat.Prime 1531 := by norm_num1
theorem p_1549 : Nat.Prime 1549 := by norm_num1
theorem p_1553 : Nat.Prime 1553 := by norm_num1
theorem p_1567 : Nat.Prime 1567 := by norm_num1
theorem p_1583 : Nat.Prime 1583 := by norm_num1
theorem p_1597 : Nat.Prime 1597 := by norm_num1
theorem p_1601 : Nat.Prime 1601 := by norm_num1
theorem p_1609 : Nat.Prime 1609 := by norm_num1
theorem p_1613 : Nat.Prime 1613 := by norm_num1
theorem p_1619 : Nat.Prime 1619 := by norm_num1
theorem p_1657 : Nat.Prime 1657 := by norm_num1
theorem p_1663 : Nat.Prime 1663 := by norm_num1
theorem p_1693 : Nat.Prime 1693 := by norm_num1
theorem p_1697 : Nat.Prime 1697 := by norm_num1
theorem p_1699 : Nat.Prime 1699 := by norm_num1
theorem p_1709 : Nat.Prime 1709 := by norm_num1
theorem p_1721 : Nat.Prime 1721 := by norm_num1
theorem p_1723 : Nat.Prime 1723 := by norm_num1
theorem p_1741 : Nat.Prime 1741 := by norm_num1
theorem p_1753 : Nat.Prime 1753 := by norm_num1
theorem p_1759 : Nat.Prime 1759 := by norm_num1
theorem p_1777 : Nat.Prime 1777 := by norm_num1
theorem p_1783 : Nat.Prime 1783 := by norm_num1
theorem p_1789 : Nat.Prime 1789 := by norm_num1
theorem p_1801 : Nat.Prime 1801 := by norm_num1
theorem p_1811 : Nat.Prime 1811 := by norm_num1
theorem p_1831 : Nat.Prime 1831 := by norm_num1
theorem p_1847 : Nat.Prime 1847 := by norm_num1
theorem p_1861 : Nat.Prime 1861 := by norm_num1
theorem p_1867 : Nat.Prime 1867 := by norm_num1
theorem p_1877 : Nat.Prime 1877 := by norm_num1
theorem p_1879 : Nat.Prime 1879 := by norm_num1
theorem p_1901 : Nat.Prime 1901 := by norm_num1
theorem p_1907 : Nat.Prime 1907 := by norm_num1
theorem p_1931 : Nat.Prime 1931 := by norm_num1
theorem p_1933 : Nat.Prime 1933 := by norm_num1
theorem p_1973 : Nat.Prime 1973 := by norm_num1
theorem p_1987 : Nat.Prime 1987 := by norm_num1
theorem p_1997 : Nat.Prime 1997 := by norm_num1
theorem p_1999 : Nat.Prime 1999 := by norm_num1
theorem p_2003 : Nat.Prime 2003 := by norm_num1
theorem p_2011 : Nat.Prime 2011 := by norm_num1
theorem p_2027 : Nat.Prime 2027 := by norm_num1
theorem p_2029 : Nat.Prime 2029 := by norm_num1
theorem p_2063 : Nat.Prime 2063 := by norm_num1
theorem p_2089 : Nat.Prime 2089 := by norm_num1
theorem p_2099 : Nat.Prime 2099 := by norm_num1
theorem p_2113 : Nat.Prime 2113 := by norm_num1
theorem p_2129 : Nat.Prime 2129 := by norm_num1
theorem p_2137 : Nat.Prime 2137 := by norm_num1
theorem p_2161 : Nat.Prime 2161 := by norm_num1
theorem p_2203 : Nat.Prime 2203 := by norm_num1
theorem p_2221 : Nat.Prime 2221 := by norm_num1
theorem p_2239 : Nat.Prime 2239 := by norm_num1
theorem p_2243 : Nat.Prime 2243 := by norm_num1
theorem p_2251 : Nat.Prime 2251 := by norm_num1
theorem p_2269 : Nat.Prime 2269 := by norm_num1
theorem p_2273 : Nat.Prime 2273 := by norm_num1
theorem p_2287 : Nat.Prime 2287 := by norm_num1
theorem p_2309 : Nat.Prime 2309 := by norm_num1
theorem p_2333 : Nat.Prime 2333 := by norm_num1
theorem p_2347 : Nat.Prime 2347 := by norm_num1
theorem p_2371 : Nat.Prime 2371 := by norm_num1
theorem p_2377 : Nat.Prime 2377 := by norm_num1
theorem p_2417 : Nat.Prime 2417 := by norm_num1
theorem p_2423 : Nat.Prime 2423 := by norm_num1
theorem p_2473 : Nat.Prime 2473 := by norm_num1
theorem p_2503 : Nat.Prime 2503 := by norm_num1
theorem p_2543 : Nat.Prime 2543 := by norm_num1
theorem p_2549 : Nat.Prime 2549 := by norm_num1
theorem p_2551 : Nat.Prime 2551 := by norm_num1
theorem p_2579 : Nat.Prime 2579 := by norm_num1
theorem p_2593 : Nat.Prime 2593 := by norm_num1
theorem p_2617 : Nat.Prime 2617 := by norm_num1
theorem p_2621 : Nat.Prime 2621 := by norm_num1
theorem p_2647 : Nat.Prime 2647 := by norm_num1
theorem p_2659 : Nat.Prime 2659 := by norm_num1
theorem p_2663 : Nat.Prime 2663 := by norm_num1
theorem p_2671 : Nat.Prime 2671 := by norm_num1
theorem p_2683 : Nat.Prime 2683 := by norm_num1
theorem p_2689 : Nat.Prime 2689 := by norm_num1
theorem p_2693 : Nat.Prime 2693 := by norm_num1
theorem p_2713 : Nat.Prime 2713 := by norm_num1
theorem p_2731 : Nat.Prime 2731 := by norm_num1
theorem p_2749 : Nat.Prime 2749 := by norm_num1
theorem p_2767 : Nat.Prime 2767 := by norm_num1
theorem p_2791 : Nat.Prime 2791 := by norm_num1
theorem p_2801 : Nat.Prime 2801 := by norm_num1
theorem p_2833 : Nat.Prime 2833 := by norm_num1
theorem p_2837 : Nat.Prime 2837 := by norm_num1
theorem p_2843 : Nat.Prime 2843 := by norm_num1
theorem p_2851 : Nat.Prime 2851 := by norm_num1
theorem p_2857 : Nat.Prime 2857 := by norm_num1
theorem p_2861 : Nat.Prime 2861 := by norm_num1
theorem p_2879 : Nat.Prime 2879 := by norm_num1
theorem p_2897 : Nat.Prime 2897 := by norm_num1
theorem p_2909 : Nat.Prime 2909 := by norm_num1
theorem p_2927 : Nat.Prime 2927 := by norm_num1
theorem p_2953 : Nat.Prime 2953 := by norm_num1
theorem p_2957 : Nat.Prime 2957 := by norm_num1
theorem p_2963 : Nat.Prime 2963 := by norm_num1
theorem p_2969 : Nat.Prime 2969 := by norm_num1
theorem p_2971 : Nat.Prime 2971 := by norm_num1
theorem p_3001 : Nat.Prime 3001 := by norm_num1
theorem p_3023 : Nat.Prime 3023 := by norm_num1
theorem p_3041 : Nat.Prime 3041 := by norm_num1
theorem p_3049 : Nat.Prime 3049 := by norm_num1
theorem p_3089 : Nat.Prime 3089 := by norm_num1
theorem p_3121 : Nat.Prime 3121 := by norm_num1
theorem p_3167 : Nat.Prime 3167 := by norm_num1
theorem p_3191 : Nat.Prime 3191 := by norm_num1
theorem p_3209 : Nat.Prime 3209 := by norm_num1
theorem p_3299 : Nat.Prime 3299 := by norm_num1
theorem p_3331 : Nat.Prime 3331 := by norm_num1
theorem p_3347 : Nat.Prime 3347 := by norm_num1
theorem p_3391 : Nat.Prime 3391 := by norm_num1
theorem p_3413 : Nat.Prime 3413 := by norm_num1
theorem p_3461 : Nat.Prime 3461 := by norm_num1
theorem p_3491 : Nat.Prime 3491 := by norm_num1
theorem p_3529 : Nat.Prime 3529 := by norm_num1
theorem p_3533 : Nat.Prime 3533 := by norm_num1
theorem p_3539 : Nat.Prime 3539 := by norm_num1
theorem p_3559 : Nat.Prime 3559 := by norm_num1
theorem p_3583 : Nat.Prime 3583 := by norm_num1
theorem p_3617 : Nat.Prime 3617 := by norm_num1
theorem p_3623 : Nat.Prime 3623 := by norm_num1
theorem p_3691 : Nat.Prime 3691 := by norm_num1
theorem p_3697 : Nat.Prime 3697 := by norm_num1
theorem p_3719 : Nat.Prime 3719 := by norm_num1
theorem p_3733 : Nat.Prime 3733 := by norm_num1
theorem p_3767 : Nat.Prime 3767 := by norm_num1
theorem p_3779 : Nat.Prime 3779 := by norm_num1
theorem p_3803 : Nat.Prime 3803 := by norm_num1
theorem p_3823 : Nat.Prime 3823 := by norm_num1
theorem p_3877 : Nat.Prime 3877 := by norm_num1
theorem p_3881 : Nat.Prime 3881 := by norm_num1
theorem p_3889 : Nat.Prime 3889 := by norm_num1
theorem p_3923 : Nat.Prime 3923 := by norm_num1
theorem p_3931 : Nat.Prime 3931 := by norm_num1
theorem p_3989 : Nat.Prime 3989 := by norm_num1
theorem p_4013 : Nat.Prime 4013 := by norm_num1
theorem p_4019 : Nat.Prime 4019 := by norm_num1
theorem p_4049 : Nat.Prime 4049 := by norm_num1
theorem p_4091 : Nat.Prime 4091 := by norm_num1
theorem p_4093 : Nat.Prime 4093 := by norm_num1
theorem p_4127 : Nat.Prime 4127 := by norm_num1
theorem p_4139 : Nat.Prime 4139 := by norm_num1
theorem p_4219 : Nat.Prime 4219 := by norm_num1
theorem p_4241 : Nat.Prime 4241 := by norm_num1
theorem p_4243 : Nat.Prime 4243 := by norm_num1
theorem p_4283 : Nat.Prime 4283 := by norm_num1
theorem p_4409 : Nat.Prime 4409 := by norm_num1
theorem p_4421 : Nat.Prime 4421 := by norm_num1
theorem p_4441 : Nat.Prime 4441 := by norm_num1
theorem p_4447 : Nat.Prime 4447 := by norm_num1
theorem p_4463 : Nat.Prime 4463 := by norm_num1
theorem p_4507 : Nat.Prime 4507 := by norm_num1
theorem p_4513 : Nat.Prime 4513 := by norm_num1
theorem p_4517 : Nat.Prime 4517 := by norm_num1
theorem p_4561 : Nat.Prime 4561 := by norm_num1
theorem p_4621 : Nat.Prime 4621 := by norm_num1
theorem p_4639 : Nat.Prime 4639 := by norm_num1
theorem p_4657 : Nat.Prime 4657 := by norm_num1
theorem p_4813 : Nat.Prime 4813 := by norm_num1
theorem p_4831 : Nat.Prime 4831 := by norm_num1
theorem p_4871 : Nat.Prime 4871 := by norm_num1
theorem p_4951 : Nat.Prime 4951 := by norm_num1
theorem p_4969 : Nat.Prime 4969 := by norm_num1
theorem p_5011 : Nat.Prime 5011 := by norm_num1
theorem p_5039 : Nat.Prime 5039 := by norm_num1
theorem p_5087 : Nat.Prime 5087 := by norm_num1
theorem p_5099 : Nat.Prime 5099 := by norm_num1
theorem p_5153 : Nat.Prime 5153 := by norm_num1
theorem p_5167 : Nat.Prime 5167 := by norm_num1
theorem p_5261 : Nat.Prime 5261 := by norm_num1
theorem p_5303 : Nat.Prime 5303 := by norm_num1
theorem p_5309 : Nat.Prime 5309 := by norm_num1
theorem p_5323 : Nat.Prime 5323 := by norm_num1
theorem p_5333 : Nat.Prime 5333 := by norm_num1
theorem p_5347 : Nat.Prime 5347 := by norm_num1
theorem p_5387 : Nat.Prime 5387 := by norm_num1
theorem p_5419 : Nat.Prime 5419 := by norm_num1
theorem p_5431 : Nat.Prime 5431 := by norm_num1
theorem p_5443 : Nat.Prime 5443 := by norm_num1
theorem p_5477 : Nat.Prime 5477 := by norm_num1
theorem p_5483 : Nat.Prime 5483 := by norm_num1
theorem p_5521 : Nat.Prime 5521 := by norm_num1
theorem p_5563 : Nat.Prime 5563 := by norm_num1
theorem p_5573 : Nat.Prime 5573 := by norm_num1
theorem p_5659 : Nat.Prime 5659 := by norm_num1
theorem p_5669 : Nat.Prime 5669 := by norm_num1
theorem p_5689 : Nat.Prime 5689 := by norm_num1
theorem p_5737 : Nat.Prime 5737 := by norm_num1
theorem p_5741 : Nat.Prime 5741 := by norm_num1
theorem p_5779 : Nat.Prime 5779 := by norm_num1
theorem p_5807 : Nat.Prime 5807 := by norm_num1
theorem p_5839 : Nat.Prime 5839 := by norm_num1
theorem p_5849 : Nat.Prime 5849 := by norm_num1
theorem p_5851 : Nat.Prime 5851 := by norm_num1
theorem p_5879 : Nat.Prime 5879 := by norm_num1
theorem p_5881 : Nat.Prime 5881 := by norm_num1
theorem p_5953 : Nat.Prime 5953 := by norm_num1
theorem p_6007 : Nat.Prime 6007 := by norm_num1
theorem p_6011 : Nat.Prime 6011 := by norm_num1
theorem p_6047 : Nat.Prime 6047 := by norm_num1
theorem p_6079 : Nat.Prime 6079 := by norm_num1
theorem p_6091 : Nat.Prime 6091 := by norm_num1
theorem p_6101 : Nat.Prime 6101 := by norm_num1
theorem p_6121 : Nat.Prime 6121 := by norm_num1
theorem p_6143 : Nat.Prime 6143 := by norm_num1
theorem p_6163 : Nat.Prime 6163 := by norm_num1
theorem p_6203 : Nat.Prime 6203 := by norm_num1
theorem p_6269 : Nat.Prime 6269 := by norm_num1
theorem p_6277 : Nat.Prime 6277 := by norm_num1
theorem p_6323 : Nat.Prime 6323 := by norm_num1
theorem p_6337 : Nat.Prime 6337 := by norm_num1
theorem p_6353 : Nat.Prime 6353 := by norm_num1
theorem p_6379 : Nat.Prime 6379 := by norm_num1
theorem p_6529 : Nat.Prime 6529 := by norm_num1
theorem p_6553 : Nat.Prime 6553 := by norm_num1
theorem p_6653 : Nat.Prime 6653 := by norm_num1
theorem p_6661 : Nat.Prime 6661 := by norm_num1
theorem p_6709 : Nat.Prime 6709 := by norm_num1
theorem p_6793 : Nat.Prime 6793 := by norm_num1
theorem p_6899 : Nat.Prime 6899 := by norm_num1
theorem p_6947 : Nat.Prime 6947 := by norm_num1
theorem p_6971 : Nat.Prime 6971 := by norm_num1
theorem p_6991 : Nat.Prime 6991 := by norm_num1
theorem p_7069 : Nat.Prime 7069 := by norm_num1
theorem p_7297 : Nat.Prime 7297 := by norm_num1
theorem p_7331 : Nat.Prime 7331 := by norm_num1
theorem p_7411 : Nat.Prime 7411 := by norm_num1
theorem p_7417 : Nat.Prime 7417 := by norm_num1
theorem p_7433 : Nat.Prime 7433 := by norm_num1
theorem p_7477 : Nat.Prime 7477 := by norm_num1
theorem p_7549 : Nat.Prime 7549 := by norm_num1
theorem p_7559 : Nat.Prime 7559 := by norm_num1
theorem p_7583 : Nat.Prime 7583 := by norm_num1
theorem p_7643 : Nat.Prime 7643 := by norm_num1
theorem p_7723 : Nat.Prime 7723 := by norm_num1
theorem p_7867 : Nat.Prime 7867 := by norm_num1
theorem p_7927 : Nat.Prime 7927 := by norm_num1
theorem p_7933 : Nat.Prime 7933 := by norm_num1
theorem p_7949 : Nat.Prime 7949 := by norm_num1
theorem p_8069 : Nat.Prime 8069 := by norm_num1
theorem p_8081 : Nat.Prime 8081 := by norm_num1
theorem p_8089 : Nat.Prime 8089 := by norm_num1
theorem p_8093 : Nat.Prime 8093 := by norm_num1
theorem p_8147 : Nat.Prime 8147 := by norm_num1
theorem p_8161 : Nat.Prime 8161 := by norm_num1
theorem p_8293 : Nat.Prime 8293 := by norm_num1
theorem p_8297 : Nat.Prime 8297 := by norm_num1
theorem p_8311 : Nat.Prime 8311 := by norm_num1
theorem p_8443 : Nat.Prime 8443 := by norm_num1
theorem p_8513 : Nat.Prime 8513 := by norm_num1
theorem p_8539 : Nat.Prime 8539 := by norm_num1
theorem p_8543 : Nat.Prime 8543 := by norm_num1
theorem p_8663 : Nat.Prime 8663 := by norm_num1
theorem p_8747 : Nat.Prime 8747 := by norm_num1
theorem p_8753 : Nat.Prime 8753 := by norm_num1
theorem p_8783 : Nat.Prime 8783 := by norm_num1
theorem p_8807 : Nat.Prime 8807 := by norm_num1
theorem p_8849 : Nat.Prime 8849 := by norm_num1
theorem p_8893 : Nat.Prime 8893 := by norm_num1
theorem p_9011 : Nat.Prime 9011 := by norm_num1
theorem p_9281 : Nat.Prime 9281 := by norm_num1
theorem p_9323 : Nat.Prime 9323 := by norm_num1
theorem p_9349 : Nat.Prime 9349 := by norm_num1
theorem p_9377 : Nat.Prime 9377 := by norm_num1
theorem p_9391 : Nat.Prime 9391 := by norm_num1
theorem p_9397 : Nat.Prime 9397 := by norm_num1
theorem p_9511 : Nat.Prime 9511 := by norm_num1
theorem p_9551 : Nat.Prime 9551 := by norm_num1
theorem p_9587 : Nat.Prime 9587 := by norm_num1
theorem p_9619 : Nat.Prime 9619 := by norm_num1
theorem p_9623 : Nat.Prime 9623 := by norm_num1
theorem p_9749 : Nat.Prime 9749 := by norm_num1
theorem p_9781 : Nat.Prime 9781 := by norm_num1
theorem p_9887 : Nat.Prime 9887 := by norm_num1
theorem p_10151 : Nat.Prime 10151 := by norm_num1
theorem p_10463 : Nat.Prime 10463 := by norm_num1
theorem p_10531 : Nat.Prime 10531 := by norm_num1
theorem p_10613 : Nat.Prime 10613 := by norm_num1
theorem p_10691 : Nat.Prime 10691 := by norm_num1
theorem p_10799 : Nat.Prime 10799 := by norm_num1
theorem p_11173 : Nat.Prime 11173 := by norm_num1
theorem p_11273 : Nat.Prime 11273 := by norm_num1
theorem p_11279 : Nat.Prime 11279 := by norm_num1
theorem p_11299 : Nat.Prime 11299 := by norm_num1
theorem p_11839 : Nat.Prime 11839 := by norm_num1
theorem p_11867 : Nat.Prime 11867 := by norm_num1
theorem p_12143 : Nat.Prime 12143 := by norm_num1
theorem p_12251 : Nat.Prime 12251 := by norm_num1
theorem p_12343 : Nat.Prime 12343 := by norm_num1
theorem p_12823 : Nat.Prime 12823 := by norm_num1
theorem p_13249 : Nat.Prime 13249 := by norm_num1
theorem p_13883 : Nat.Prime 13883 := by norm_num1
theorem p_14159 : Nat.Prime 14159 := by norm_num1
theorem p_14369 : Nat.Prime 14369 := by norm_num1
theorem p_14401 : Nat.Prime 14401 := by norm_num1
theorem p_14683 : Nat.Prime 14683 := by norm_num1
theorem p_14783 : Nat.Prime 14783 := by norm_num1
theorem p_15217 : Nat.Prime 15217 := by norm_num1
theorem p_15497 : Nat.Prime 15497 := by norm_num1
theorem p_15683 : Nat.Prime 15683 := by norm_num1
theorem p_15791 : Nat.Prime 15791 := by norm_num1
theorem p_15913 : Nat.Prime 15913 := by norm_num1
theorem p_17041 : Nat.Prime 17041 := by norm_num1
theorem p_17317 : Nat.Prime 17317 := by norm_num1
theorem p_17827 : Nat.Prime 17827 := by norm_num1
theorem p_18617 : Nat.Prime 18617 := by norm_num1
theorem p_19381 : Nat.Prime 19381 := by norm_num1
theorem p_19447 : Nat.Prime 19447 := by norm_num1
theorem p_19697 : Nat.Prime 19697 := by norm_num1
theorem p_19843 : Nat.Prime 19843 := by norm_num1
theorem p_19889 : Nat.Prime 19889 := by norm_num1
theorem p_20023 : Nat.Prime 20023 := by norm_num1
theorem p_20063 : Nat.Prime 20063 := by norm_num1
theorem p_20201 : Nat.Prime 20201 := by norm_num1
theorem p_20857 : Nat.Prime 20857 := by norm_num1
theorem p_21163 : Nat.Prime 21163 := by norm_num1
theorem p_21617 : Nat.Prime 21617 := by norm_num1
theorem p_21893 : Nat.Prime 21893 := by norm_num1
theorem p_22147 : Nat.Prime 22147 := by norm_num1
theorem p_22441 : Nat.Prime 22441 := by norm_num1
theorem p_23039 : Nat.Prime 23039 := by norm_num1
theorem p_23209 : Nat.Prime 23209 := by norm_num1
theorem p_25037 : Nat.Prime 25037 := by norm_num1
theorem p_25643 : Nat.Prime 25643 := by norm_num1
theorem p_26113 : Nat.Prime 26113 := by norm_num1
theorem p_26479 : Nat.Prime 26479 := by norm_num1
theorem p_26981 : Nat.Prime 26981 := by norm_num1
theorem p_26993 : Nat.Prime 26993 := by norm_num1
theorem p_27127 : Nat.Prime 27127 := by norm_num1
theorem p_28579 : Nat.Prime 28579 := by norm_num1
theorem p_28867 : Nat.Prime 28867 := by norm_num1
theorem p_29123 : Nat.Prime 29123 := by norm_num1
theorem p_29411 : Nat.Prime 29411 := by norm_num1
theorem p_30671 : Nat.Prime 30671 := by norm_num1
theorem p_31583 : Nat.Prime 31583 := by norm_num1
theorem p_31859 : Nat.Prime 31859 := by norm_num1
theorem p_32803 : Nat.Prime 32803 := by norm_num1
theorem p_32987 : Nat.Prime 32987 := by norm_num1
theorem p_33199 : Nat.Prime 33199 := by norm_num1
theorem p_33409 : Nat.Prime 33409 := by norm_num1
theorem p_33461 : Nat.Prime 33461 := by norm_num1
theorem p_33577 : Nat.Prime 33577 := by norm_num1
theorem p_33961 : Nat.Prime 33961 := by norm_num1
theorem p_35251 : Nat.Prime 35251 := by norm_num1
theorem p_35911 : Nat.Prime 35911 := by norm_num1
theorem p_37321 : Nat.Prime 37321 := by norm_num1
theorem p_37517 : Nat.Prime 37517 := by norm_num1
theorem p_37633 : Nat.Prime 37633 := by norm_num1
theorem p_39341 : Nat.Prime 39341 := by norm_num1
theorem p_39667 : Nat.Prime 39667 := by norm_num1
theorem p_39883 : Nat.Prime 39883 := by norm_num1
theorem p_40433 : Nat.Prime 40433 := by norm_num1
theorem p_40883 : Nat.Prime 40883 := by norm_num1
theorem p_41849 : Nat.Prime 41849 := by norm_num1
theorem p_43441 : Nat.Prime 43441 := by norm_num1
theorem p_44623 : Nat.Prime 44623 := by norm_num1
theorem p_45053 : Nat.Prime 45053 := by norm_num1
theorem p_45127 : Nat.Prime 45127 := by norm_num1
theorem p_45191 : Nat.Prime 45191 := by norm_num1
theorem p_47381 : Nat.Prime 47381 := by norm_num1
theorem p_50599 : Nat.Prime 50599 := by norm_num1
theorem p_51199 : Nat.Prime 51199 := by norm_num1
theorem p_53047 : Nat.Prime 53047 := by norm_num1
theorem p_53149 : Nat.Prime 53149 := by norm_num1
theorem p_53381 : Nat.Prime 53381 := by norm_num1
theorem p_53987 : Nat.Prime 53987 := by norm_num1
theorem p_55243 : Nat.Prime 55243 := by norm_num1
theorem p_55399 : Nat.Prime 55399 := by norm_num1
theorem p_55897 : Nat.Prime 55897 := by norm_num1
theorem p_56509 : Nat.Prime 56509 := by norm_num1
theorem p_57259 : Nat.Prime 57259 := by norm_num1
theorem p_57287 : Nat.Prime 57287 := by norm_num1
theorem p_60457 : Nat.Prime 60457 := by norm_num1
theorem p_61343 : Nat.Prime 61343 := by norm_num1
theorem p_62581 : Nat.Prime 62581 := by norm_num1
theorem p_63587 : Nat.Prime 63587 := by norm_num1
theorem p_63689 : Nat.Prime 63689 := by norm_num1
theorem p_66337 : Nat.Prime 66337 := by norm_num1
theorem p_66413 : Nat.Prime 66413 := by norm_num1
theorem p_67307 : Nat.Prime 67307 := by norm_num1
theorem p_68059 : Nat.Prime 68059 := by norm_num1
theorem p_69661 : Nat.Prime 69661 := by norm_num1
theorem p_70849 : Nat.Prime 70849 := by norm_num1
theorem p_72169 : Nat.Prime 72169 := by norm_num1
theorem p_73063 : Nat.Prime 73063 := by norm_num1
theorem p_73877 : Nat.Prime 73877 := by norm_num1
theorem p_74161 : Nat.Prime 74161 := by norm_num1
theorem p_74363 : Nat.Prime 74363 := by norm_num1
theorem p_74869 : Nat.Prime 74869 := by norm_num1
theorem p_74929 : Nat.Prime 74929 := by norm_num1
theorem p_76487 : Nat.Prime 76487 := by norm_num1
theorem p_76697 : Nat.Prime 76697 := by norm_num1
theorem p_79273 : Nat.Prime 79273 := by norm_num1
theorem p_82261 : Nat.Prime 82261 := by norm_num1
theorem p_83117 : Nat.Prime 83117 := by norm_num1
theorem p_83969 : Nat.Prime 83969 := by norm_num1
theorem p_86257 : Nat.Prime 86257 := by norm_num1
theorem p_86287 : Nat.Prime 86287 := by norm_num1
theorem p_87317 : Nat.Prime 87317 := by norm_num1
theorem p_89387 : Nat.Prime 89387 := by norm_num1
theorem p_89591 : Nat.Prime 89591 := by norm_num1
theorem p_92623 : Nat.Prime 92623 := by norm_num1
theorem p_92767 : Nat.Prime 92767 := by norm_num1
theorem p_94841 : Nat.Prime 94841 := by norm_num1
theorem p_95617 : Nat.Prime 95617 := by norm_num1
theorem p_99137 : Nat.Prime 99137 := by norm_num1
theorem p_100151 : Nat.Prime 100151 := by norm_num1
theorem p_103333 : Nat.Prime 103333 := by norm_num1
theorem p_104473 : Nat.Prime 104473 := by norm_num1
theorem p_104831 : Nat.Prime 104831 := by norm_num1
theorem p_106277 : Nat.Prime 106277 := by norm_num1
theorem p_112327 : Nat.Prime 112327 := by norm_num1
theorem p_113567 : Nat.Prime 113567 := by norm_num1
theorem p_114203 : Nat.Prime 114203 := by norm_num1
theorem p_116041 : Nat.Prime 116041 := by norm_num1
theorem p_117041 : Nat.Prime 117041 := by norm_num1
theorem p_117163 : Nat.Prime 117163 := by norm_num1
theorem p_117701 : Nat.Prime 117701 := by norm_num1
theorem p_119983 : Nat.Prime 119983 := by norm_num1
theorem p_120233 : Nat.Prime 120233 := by norm_num1
theorem p_121883 : Nat.Prime 121883 := by norm_num1
theorem p_122839 : Nat.Prime 122839 := by norm_num1
theorem p_127781 : Nat.Prime 127781 := by norm_num1
theorem p_128959 : Nat.Prime 128959 := by norm_num1
theorem p_129509 : Nat.Prime 129509 := by norm_num1
theorem p_140549 : Nat.Prime 140549 := by norm_num1
theorem p_143573 : Nat.Prime 143573 := by norm_num1
theorem p_146381 : Nat.Prime 146381 := by norm_num1
theorem p_154823 : Nat.Prime 154823 := by norm_num1
theorem p_155201 : Nat.Prime 155201 := by norm_num1
theorem p_158927 : Nat.Prime 158927 := by norm_num1
theorem p_161743 : Nat.Prime 161743 := by norm_num1
theorem p_163633 : Nat.Prime 163633 := by norm_num1
theorem p_168277 : Nat.Prime 168277 := by norm_num1
theorem p_169079 : Nat.Prime 169079 := by norm_num1
theorem p_177127 : Nat.Prime 177127 := by norm_num1
theorem p_184463 : Nat.Prime 184463 := by norm_num1
theorem p_187409 : Nat.Prime 187409 := by norm_num1
theorem p_188029 : Nat.Prime 188029 := by norm_num1
theorem p_190313 : Nat.Prime 190313 := by norm_num1
theorem p_192833 : Nat.Prime 192833 := by norm_num1
theorem p_205627 : Nat.Prime 205627 := by norm_num1
theorem p_208759 : Nat.Prime 208759 := by norm_num1
theorem p_210811 : Nat.Prime 210811 := by norm_num1
theorem p_214063 : Nat.Prime 214063 := by norm_num1
theorem p_216703 : Nat.Prime 216703 := by norm_num1
theorem p_220589 : Nat.Prime 220589 := by norm_num1
theorem p_232187 : Nat.Prime 232187 := by norm_num1
theorem p_245741 : Nat.Prime 245741 := by norm_num1
theorem p_247421 : Nat.Prime 247421 := by norm_num1
theorem p_256799 : Nat.Prime 256799 := by norm_num1
theorem p_262511 : Nat.Prime 262511 := by norm_num1
theorem p_262957 : Nat.Prime 262957 := by norm_num1
theorem p_270421 : Nat.Prime 270421 := by norm_num1
theorem p_275963 : Nat.Prime 275963 := by norm_num1
theorem p_279847 : Nat.Prime 279847 := by norm_num1
theorem p_280711 : Nat.Prime 280711 := by norm_num1
theorem p_290039 : Nat.Prime 290039 := by norm_num1
theorem p_305603 : Nat.Prime 305603 := by norm_num1
theorem p_307243 : Nat.Prime 307243 := by norm_num1
theorem p_312229 : Nat.Prime 312229 := by norm_num1
theorem p_314543 : Nat.Prime 314543 := by norm_num1
theorem p_322757 : Nat.Prime 322757 := by norm_num1
theorem p_329167 : Nat.Prime 329167 := by norm_num1
theorem p_334421 : Nat.Prime 334421 := by norm_num1
theorem p_339323 : Nat.Prime 339323 := by norm_num1
theorem p_347317 : Nat.Prime 347317 := by norm_num1
theorem p_354553 : Nat.Prime 354553 := by norm_num1
theorem p_358373 : Nat.Prime 358373 := by norm_num1
theorem p_511991 : Nat.Prime 511991 := by
 apply lucas 511991 7 [(2, 1), (5, 1), (51199, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_51199
theorem p_982973 : Nat.Prime 982973 := by
 apply lucas 982973 2 [(2, 2), (397, 1), (619, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_397
   · exact p_619
theorem p_450431 : Nat.Prime 450431 := by
 apply lucas 450431 11 [(2, 1), (5, 1), (31, 1), (1453, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_31
   · exact p_1453
theorem p_900863 : Nat.Prime 900863 := by
 apply lucas 900863 5 [(2, 1), (450431, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_450431
theorem p_1801727 : Nat.Prime 1801727 := by
 apply lucas 1801727 5 [(2, 1), (900863, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_900863
theorem p_3669499 : Nat.Prime 3669499 := by
 apply lucas 3669499 2 [(2, 1), (3, 2), (7, 1), (29123, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_29123
theorem p_1966031 : Nat.Prime 1966031 := by
 apply lucas 1966031 11 [(2, 1), (5, 1), (11, 1), (61, 1), (293, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_11
   · exact p_61
   · exact p_293
theorem p_3932063 : Nat.Prime 3932063 := by
 apply lucas 3932063 5 [(2, 1), (1966031, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_1966031
theorem p_7864127 : Nat.Prime 7864127 := by
 apply lucas 7864127 5 [(2, 1), (3932063, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3932063
theorem p_12574703 : Nat.Prime 12574703 := by
 apply lucas 12574703 5 [(2, 1), (7, 1), (101, 1), (8893, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_101
   · exact p_8893
theorem p_30408701 : Nat.Prime 30408701 := by
 apply lucas 30408701 2 [(2, 2), (5, 2), (7, 1), (43441, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_7
   · exact p_43441
theorem p_67042687 : Nat.Prime 67042687 := by
 apply lucas 67042687 3 [(2, 1), (3, 1), (1877, 1), (5953, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_1877
   · exact p_5953
theorem p_63963131 : Nat.Prime 63963131 := by
 apply lucas 63963131 2 [(2, 1), (5, 1), (7, 2), (11, 1), (11867, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_7
   · exact p_11
   · exact p_11867
theorem p_127926263 : Nat.Prime 127926263 := by
 apply lucas 127926263 5 [(2, 1), (63963131, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_63963131
theorem p_267124733 : Nat.Prime 267124733 := by
 apply lucas 267124733 2 [(2, 2), (7, 1), (103, 1), (92623, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_103
   · exact p_92623
theorem p_89478373 : Nat.Prime 89478373 := by
 apply lucas 89478373 6 [(2, 2), (3, 1), (19, 1), (23, 1), (113, 1), (151, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_19
   · exact p_23
   · exact p_113
   · exact p_151
theorem p_536870239 : Nat.Prime 536870239 := by
 apply lucas 536870239 3 [(2, 1), (3, 1), (89478373, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_89478373
theorem p_1002438623 : Nat.Prime 1002438623 := by
 apply lucas 1002438623 5 [(2, 1), (6553, 1), (76487, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_6553
   · exact p_76487
theorem p_2145382391 : Nat.Prime 2145382391 := by
 apply lucas 2145382391 17 [(2, 1), (5, 1), (4019, 1), (53381, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_4019
   · exact p_53381
theorem p_3758092271 : Nat.Prime 3758092271 := by
 apply lucas 3758092271 13 [(2, 1), (5, 1), (19, 1), (47, 1), (61, 1), (6899, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_19
   · exact p_47
   · exact p_61
   · exact p_6899
theorem p_8584690687 : Nat.Prime 8584690687 := by
 apply lucas 8584690687 5 [(2, 1), (3, 1), (11, 1), (13, 1), (31, 1), (322757, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_11
   · exact p_13
   · exact p_31
   · exact p_322757
theorem p_12882788351 : Nat.Prime 12882788351 := by
 apply lucas 12882788351 11 [(2, 1), (5, 2), (41, 1), (251, 1), (25037, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_41
   · exact p_251
   · exact p_25037
theorem p_34291580863 : Nat.Prime 34291580863 := by
 apply lucas 34291580863 5 [(2, 1), (3, 1), (7, 1), (11, 1), (149, 1), (151, 1), (3299, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_11
   · exact p_149
   · exact p_151
   · exact p_3299
theorem p_10963489 : Nat.Prime 10963489 := by
 apply lucas 10963489 7 [(2, 5), (3, 1), (114203, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_114203
theorem p_68719149053 : Nat.Prime 68719149053 := by
 apply lucas 68719149053 2 [(2, 2), (1567, 1), (10963489, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_1567
   · exact p_10963489
theorem p_9924823 : Nat.Prime 9924823 := by
 apply lucas 9924823 5 [(2, 1), (3, 3), (23, 1), (61, 1), (131, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_23
   · exact p_61
   · exact p_131
theorem p_39699293 : Nat.Prime 39699293 := by
 apply lucas 39699293 2 [(2, 2), (9924823, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_9924823
theorem p_137438952367 : Nat.Prime 137438952367 := by
 apply lucas 137438952367 5 [(2, 1), (3, 1), (577, 1), (39699293, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_577
   · exact p_39699293
theorem p_1003141 : Nat.Prime 1003141 := by
 apply lucas 1003141 7 [(2, 2), (3, 2), (5, 1), (5573, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_5573
theorem p_45779342677 : Nat.Prime 45779342677 := by
 apply lucas 45779342677 6 [(2, 2), (3, 1), (3803, 1), (1003141, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_3803
   · exact p_1003141
theorem p_274676056063 : Nat.Prime 274676056063 := by
 apply lucas 274676056063 3 [(2, 1), (3, 1), (45779342677, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_45779342677
theorem p_549218811391 : Nat.Prime 549218811391 := by
 apply lucas 549218811391 3 [(2, 1), (3, 1), (5, 1), (127, 1), (1609, 1), (89591, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_127
   · exact p_1609
   · exact p_89591
theorem p_494843 : Nat.Prime 494843 := by
 apply lucas 494843 2 [(2, 1), (247421, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_247421
theorem p_6927803 : Nat.Prime 6927803 := by
 apply lucas 6927803 7 [(2, 1), (7, 1), (494843, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_494843
theorem p_762058331 : Nat.Prime 762058331 := by
 apply lucas 762058331 2 [(2, 1), (5, 1), (11, 1), (6927803, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_11
   · exact p_6927803
theorem p_36578799889 : Nat.Prime 36578799889 := by
 apply lucas 36578799889 13 [(2, 4), (3, 1), (762058331, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_762058331
theorem p_1097363996671 : Nat.Prime 1097363996671 := by
 apply lucas 1097363996671 6 [(2, 1), (3, 1), (5, 1), (36578799889, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_36578799889
theorem p_117962759 : Nat.Prime 117962759 := by
 apply lucas 117962759 13 [(2, 1), (193, 1), (305603, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_193
   · exact p_305603
theorem p_235925519 : Nat.Prime 235925519 := by
 apply lucas 235925519 7 [(2, 1), (117962759, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_117962759
theorem p_2061517185023 : Nat.Prime 2061517185023 := by
 apply lucas 2061517185023 5 [(2, 1), (17, 1), (257, 1), (235925519, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_17
   · exact p_257
   · exact p_235925519
theorem p_249070453 : Nat.Prime 249070453 := by
 apply lucas 249070453 2 [(2, 2), (3, 1), (73, 1), (157, 1), (1811, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_73
   · exact p_157
   · exact p_1811
theorem p_4260599169019 : Nat.Prime 4260599169019 := by
 apply lucas 4260599169019 2 [(2, 1), (3, 1), (2851, 1), (249070453, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_2851
   · exact p_249070453
theorem p_151380107 : Nat.Prime 151380107 := by
 apply lucas 151380107 2 [(2, 1), (19, 1), (191, 1), (20857, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_19
   · exact p_191
   · exact p_20857
theorem p_8796092497343 : Nat.Prime 8796092497343 := by
 apply lucas 8796092497343 5 [(2, 1), (17, 1), (1709, 1), (151380107, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_17
   · exact p_1709
   · exact p_151380107
theorem p_16492674351071 : Nat.Prime 16492674351071 := by
 apply lucas 16492674351071 29 [(2, 1), (5, 1), (1511, 1), (5099, 1), (214063, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_1511
   · exact p_5099
   · exact p_214063
theorem p_33285995551 : Nat.Prime 33285995551 := by
 apply lucas 33285995551 3 [(2, 1), (3, 3), (5, 2), (29, 1), (41, 1), (89, 1), (233, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_29
   · exact p_41
   · exact p_89
   · exact p_233
theorem p_1597727786449 : Nat.Prime 1597727786449 := by
 apply lucas 1597727786449 26 [(2, 4), (3, 1), (33285995551, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_33285995551
theorem p_35150011301879 : Nat.Prime 35150011301879 := by
 apply lucas 35150011301879 11 [(2, 1), (11, 1), (1597727786449, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_11
   · exact p_1597727786449
theorem p_39730709 : Nat.Prime 39730709 := by
 apply lucas 39730709 2 [(2, 2), (53, 1), (187409, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_53
   · exact p_187409
theorem p_70368727399679 : Nat.Prime 70368727399679 := by
 apply lucas 70368727399679 7 [(2, 1), (19, 1), (127, 1), (367, 1), (39730709, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_19
   · exact p_127
   · exact p_367
   · exact p_39730709
theorem p_33413323 : Nat.Prime 33413323 := by
 apply lucas 33413323 2 [(2, 1), (3, 1), (43, 1), (129509, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_43
   · exact p_129509
theorem p_1537012859 : Nat.Prime 1537012859 := by
 apply lucas 1537012859 2 [(2, 1), (23, 1), (33413323, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_23
   · exact p_33413323
theorem p_2010412819573 : Nat.Prime 2010412819573 := by
 apply lucas 2010412819573 5 [(2, 2), (3, 1), (109, 1), (1537012859, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_109
   · exact p_1537012859
theorem p_140728897370111 : Nat.Prime 140728897370111 := by
 apply lucas 140728897370111 13 [(2, 1), (5, 1), (7, 1), (2010412819573, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_7
   · exact p_2010412819573
theorem p_757903963 : Nat.Prime 757903963 := by
 apply lucas 757903963 3 [(2, 1), (3, 1), (17, 1), (797, 1), (9323, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_17
   · exact p_797
   · exact p_9323
theorem p_280238021935103 : Nat.Prime 280238021935103 := by
 apply lucas 280238021935103 5 [(2, 1), (7, 5), (11, 1), (757903963, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_11
   · exact p_757903963
theorem p_2518575569 : Nat.Prime 2518575569 := by
 apply lucas 2518575569 3 [(2, 4), (17, 1), (2713, 1), (3413, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_17
   · exact p_2713
   · exact p_3413
theorem p_5037151139 : Nat.Prime 5037151139 := by
 apply lucas 5037151139 2 [(2, 1), (2518575569, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_2518575569
theorem p_11726487851593 : Nat.Prime 11726487851593 := by
 apply lucas 11726487851593 35 [(2, 3), (3, 1), (97, 1), (5037151139, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_97
   · exact p_5037151139
theorem p_492512489766907 : Nat.Prime 492512489766907 := by
 apply lucas 492512489766907 2 [(2, 1), (3, 1), (7, 1), (11726487851593, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_11726487851593
theorem p_167178637 : Nat.Prime 167178637 := by
 apply lucas 167178637 2 [(2, 2), (3, 2), (139, 1), (33409, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_139
   · exact p_33409
theorem p_1125899638390271 : Nat.Prime 1125899638390271 := by
 apply lucas 1125899638390271 17 [(2, 1), (5, 1), (53, 1), (97, 1), (131, 1), (167178637, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_53
   · exact p_97
   · exact p_131
   · exact p_167178637
theorem p_1426723 : Nat.Prime 1426723 := by
 apply lucas 1426723 3 [(2, 1), (3, 1), (11, 1), (21617, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_11
   · exact p_21617
theorem p_34084860461023 : Nat.Prime 34084860461023 := by
 apply lucas 34084860461023 3 [(2, 1), (3, 1), (7, 1), (151, 1), (3767, 1), (1426723, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_151
   · exact p_3767
   · exact p_1426723
theorem p_2249600790427519 : Nat.Prime 2249600790427519 := by
 apply lucas 2249600790427519 3 [(2, 1), (3, 1), (11, 1), (34084860461023, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_11
   · exact p_34084860461023
theorem p_406955389 : Nat.Prime 406955389 := by
 apply lucas 406955389 2 [(2, 2), (3, 1), (7, 2), (257, 1), (2693, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_257
   · exact p_2693
theorem p_4494801923735551 : Nat.Prime 4494801923735551 := by
 apply lucas 4494801923735551 3 [(2, 1), (3, 1), (5, 2), (7, 1), (67, 1), (157, 1), (406955389, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_7
   · exact p_67
   · exact p_157
   · exact p_406955389
theorem p_3261877 : Nat.Prime 3261877 := by
 apply lucas 3261877 2 [(2, 2), (3, 1), (229, 1), (1187, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_229
   · exact p_1187
theorem p_32618771 : Nat.Prime 32618771 := by
 apply lucas 32618771 2 [(2, 1), (5, 1), (3261877, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_3261877
theorem p_6262804033 : Nat.Prime 6262804033 := by
 apply lucas 6262804033 5 [(2, 6), (3, 1), (32618771, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_32618771
theorem p_1501194126710101 : Nat.Prime 1501194126710101 := by
 apply lucas 1501194126710101 2 [(2, 2), (3, 1), (5, 2), (17, 1), (47, 1), (6262804033, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_17
   · exact p_47
   · exact p_6262804033
theorem p_9007164760260607 : Nat.Prime 9007164760260607 := by
 apply lucas 9007164760260607 3 [(2, 1), (3, 1), (1501194126710101, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_1501194126710101
theorem p_1379969527 : Nat.Prime 1379969527 := by
 apply lucas 1379969527 5 [(2, 1), (3, 1), (13, 1), (17, 1), (31, 1), (59, 1), (569, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_13
   · exact p_17
   · exact p_31
   · exact p_59
   · exact p_569
theorem p_18014389919546239 : Nat.Prime 18014389919546239 := by
 apply lucas 18014389919546239 3 [(2, 1), (3, 2), (761, 1), (953, 1), (1379969527, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_761
   · exact p_953
   · exact p_1379969527
theorem p_11107096303 : Nat.Prime 11107096303 := by
 apply lucas 11107096303 5 [(2, 1), (3, 1), (17, 1), (2417, 1), (45053, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_17
   · exact p_2417
   · exact p_45053
theorem p_300558025959181 : Nat.Prime 300558025959181 := by
 apply lucas 300558025959181 6 [(2, 2), (3, 1), (5, 1), (11, 1), (41, 1), (11107096303, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_11
   · exact p_41
   · exact p_11107096303
theorem p_35465847063183359 : Nat.Prime 35465847063183359 := by
 apply lucas 35465847063183359 7 [(2, 1), (59, 1), (300558025959181, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_59
   · exact p_300558025959181
theorem p_4783052201 : Nat.Prime 4783052201 := by
 apply lucas 4783052201 3 [(2, 3), (5, 2), (103, 1), (232187, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_103
   · exact p_232187
theorem p_38780987245709 : Nat.Prime 38780987245709 := by
 apply lucas 38780987245709 2 [(2, 2), (2027, 1), (4783052201, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_2027
   · exact p_4783052201
theorem p_465371846948509 : Nat.Prime 465371846948509 := by
 apply lucas 465371846948509 6 [(2, 2), (3, 1), (38780987245709, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_38780987245709
theorem p_69805777042276351 : Nat.Prime 69805777042276351 := by
 apply lucas 69805777042276351 6 [(2, 1), (3, 1), (5, 2), (465371846948509, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_465371846948509
theorem p_12805279 : Nat.Prime 12805279 := by
 apply lucas 12805279 3 [(2, 1), (3, 1), (19, 1), (112327, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_19
   · exact p_112327
theorem p_384158371 : Nat.Prime 384158371 := by
 apply lucas 384158371 2 [(2, 1), (3, 1), (5, 1), (12805279, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_12805279
theorem p_323123289015521 : Nat.Prime 323123289015521 := by
 apply lucas 323123289015521 3 [(2, 5), (5, 1), (7, 1), (751, 1), (384158371, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_7
   · exact p_751
   · exact p_384158371
theorem p_144112986900922367 : Nat.Prime 144112986900922367 := by
 apply lucas 144112986900922367 5 [(2, 1), (223, 1), (323123289015521, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_223
   · exact p_323123289015521
theorem p_840967 : Nat.Prime 840967 := by
 apply lucas 840967 5 [(2, 1), (3, 1), (7, 1), (20023, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_20023
theorem p_13455473 : Nat.Prime 13455473 := by
 apply lucas 13455473 3 [(2, 4), (840967, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_840967
theorem p_407859633392347 : Nat.Prime 407859633392347 := by
 apply lucas 407859633392347 2 [(2, 1), (3, 2), (19, 1), (263, 1), (337, 1), (13455473, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_19
   · exact p_263
   · exact p_337
   · exact p_13455473
theorem p_287948901174996983 : Nat.Prime 287948901174996983 := by
 apply lucas 287948901174996983 5 [(2, 1), (353, 1), (407859633392347, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_353
   · exact p_407859633392347
theorem p_27717331 : Nat.Prime 27717331 := by
 apply lucas 27717331 2 [(2, 1), (3, 1), (5, 1), (29, 1), (31859, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_29
   · exact p_31859
theorem p_10316168859553 : Nat.Prime 10316168859553 := by
 apply lucas 10316168859553 5 [(2, 5), (3, 1), (3877, 1), (27717331, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_3877
   · exact p_27717331
theorem p_504398760218984383 : Nat.Prime 504398760218984383 := by
 apply lucas 504398760218984383 3 [(2, 1), (3, 1), (29, 1), (281, 1), (10316168859553, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_29
   · exact p_281
   · exact p_10316168859553
theorem p_37843440647 : Nat.Prime 37843440647 := by
 apply lucas 37843440647 5 [(2, 1), (11, 1), (19, 1), (53, 1), (281, 1), (6079, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_11
   · exact p_19
   · exact p_53
   · exact p_281
   · exact p_6079
theorem p_1080828721901862911 : Nat.Prime 1080828721901862911 := by
 apply lucas 1080828721901862911 19 [(2, 1), (5, 1), (751, 1), (3803, 1), (37843440647, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_751
   · exact p_3803
   · exact p_37843440647
theorem p_89943611 : Nat.Prime 89943611 := by
 apply lucas 89943611 2 [(2, 1), (5, 1), (241, 1), (37321, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_241
   · exact p_37321
theorem p_11609201758993 : Nat.Prime 11609201758993 := by
 apply lucas 11609201758993 5 [(2, 4), (3, 1), (2689, 1), (89943611, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_2689
   · exact p_89943611
theorem p_2305842871774707647 : Nat.Prime 2305842871774707647 := by
 apply lucas 2305842871774707647 5 [(2, 1), (47, 1), (2113, 1), (11609201758993, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_47
   · exact p_2113
   · exact p_11609201758993
theorem p_765172084511 : Nat.Prime 765172084511 := by
 apply lucas 765172084511 17 [(2, 1), (5, 1), (887, 1), (5669, 1), (15217, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_887
   · exact p_5669
   · exact p_15217
theorem p_4611650834055233407 : Nat.Prime 4611650834055233407 := by
 apply lucas 4611650834055233407 5 [(2, 1), (3, 1), (503, 1), (1997, 1), (765172084511, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_503
   · exact p_1997
   · exact p_765172084511
theorem p_15949471 : Nat.Prime 15949471 := by
 apply lucas 15949471 13 [(2, 1), (3, 1), (5, 1), (59, 1), (9011, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_59
   · exact p_9011
theorem p_104596630819 : Nat.Prime 104596630819 := by
 apply lucas 104596630819 2 [(2, 1), (3, 1), (1093, 1), (15949471, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_1093
   · exact p_15949471
theorem p_8070450523657994237 : Nat.Prime 8070450523657994237 := by
 apply lucas 8070450523657994237 2 [(2, 2), (3617, 1), (5333, 1), (104596630819, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3617
   · exact p_5333
   · exact p_104596630819
theorem p_3394378639 : Nat.Prime 3394378639 := by
 apply lucas 3394378639 3 [(2, 1), (3, 2), (7, 1), (499, 1), (53987, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_499
   · exact p_53987
theorem p_5923808501967299 : Nat.Prime 5923808501967299 := by
 apply lucas 5923808501967299 2 [(2, 1), (131, 1), (6661, 1), (3394378639, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_131
   · exact p_6661
   · exact p_3394378639
theorem p_18446739675126169087 : Nat.Prime 18446739675126169087 := by
 apply lucas 18446739675126169087 3 [(2, 1), (3, 2), (173, 1), (5923808501967299, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_173
   · exact p_5923808501967299
theorem p_626713 : Nat.Prime 626713 := by
 apply lucas 626713 7 [(2, 3), (3, 1), (26113, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_26113
theorem p_22491037444901 : Nat.Prime 22491037444901 := by
 apply lucas 22491037444901 2 [(2, 2), (5, 2), (41, 1), (8753, 1), (626713, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_41
   · exact p_8753
   · exact p_626713
theorem p_1085102592566693647 : Nat.Prime 1085102592566693647 := by
 apply lucas 1085102592566693647 3 [(2, 1), (3, 1), (11, 1), (17, 1), (43, 1), (22491037444901, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_11
   · exact p_17
   · exact p_43
   · exact p_22491037444901
theorem p_36893488147267583999 : Nat.Prime 36893488147267583999 := by
 apply lucas 36893488147267583999 13 [(2, 1), (17, 1), (1085102592566693647, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_17
   · exact p_1085102592566693647
theorem p_1293544703501 : Nat.Prime 1293544703501 := by
 apply lucas 1293544703501 2 [(2, 2), (5, 3), (7, 2), (31, 1), (59, 1), (28867, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_7
   · exact p_31
   · exact p_59
   · exact p_28867
theorem p_856326593717663 : Nat.Prime 856326593717663 := by
 apply lucas 856326593717663 5 [(2, 1), (331, 1), (1293544703501, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_331
   · exact p_1293544703501
theorem p_64563599859936919549 : Nat.Prime 64563599859936919549 := by
 apply lucas 64563599859936919549 2 [(2, 2), (3, 1), (61, 1), (103, 1), (856326593717663, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_61
   · exact p_103
   · exact p_856326593717663
theorem p_1067639 : Nat.Prime 1067639 := by
 apply lucas 1067639 11 [(2, 1), (11, 1), (13, 1), (3733, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_11
   · exact p_13
   · exact p_3733
theorem p_147427585601786871679 : Nat.Prime 147427585601786871679 := by
 apply lucas 147427585601786871679 3 [(2, 1), (3, 2), (11, 1), (137, 1), (283, 1), (2113, 1), (8513, 1), (1067639, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_11
   · exact p_137
   · exact p_283
   · exact p_2113
   · exact p_8513
   · exact p_1067639
theorem p_2664203 : Nat.Prime 2664203 := by
 apply lucas 2664203 2 [(2, 1), (31, 1), (97, 1), (443, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_31
   · exact p_97
   · exact p_443
theorem p_6426057637 : Nat.Prime 6426057637 := by
 apply lucas 6426057637 2 [(2, 2), (3, 2), (67, 1), (2664203, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_67
   · exact p_2664203
theorem p_39160395239879 : Nat.Prime 39160395239879 := by
 apply lucas 39160395239879 7 [(2, 1), (11, 1), (277, 1), (6426057637, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_11
   · exact p_277
   · exact p_6426057637
theorem p_469298176554709937 : Nat.Prime 469298176554709937 := by
 apply lucas 469298176554709937 5 [(2, 4), (7, 1), (107, 1), (39160395239879, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_107
   · exact p_39160395239879
theorem p_3754385412437679497 : Nat.Prime 3754385412437679497 := by
 apply lucas 3754385412437679497 3 [(2, 3), (469298176554709937, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_469298176554709937
theorem p_292842062170139000767 : Nat.Prime 292842062170139000767 := by
 apply lucas 292842062170139000767 3 [(2, 1), (3, 1), (13, 1), (3754385412437679497, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_13
   · exact p_3754385412437679497
theorem p_11239351 : Nat.Prime 11239351 := by
 apply lucas 11239351 3 [(2, 1), (3, 1), (5, 2), (74929, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_74929
theorem p_182754077282110613 : Nat.Prime 182754077282110613 := by
 apply lucas 182754077282110613 2 [(2, 2), (73, 1), (103, 1), (131, 1), (4127, 1), (11239351, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_73
   · exact p_103
   · exact p_131
   · exact p_4127
   · exact p_11239351
theorem p_590295669621217279991 : Nat.Prime 590295669621217279991 := by
 apply lucas 590295669621217279991 13 [(2, 1), (5, 1), (17, 1), (19, 1), (182754077282110613, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_17
   · exact p_19
   · exact p_182754077282110613
theorem p_73282642485971 : Nat.Prime 73282642485971 := by
 apply lucas 73282642485971 2 [(2, 1), (5, 1), (29, 1), (487, 1), (593, 1), (719, 1), (1217, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_29
   · exact p_487
   · exact p_593
   · exact p_719
   · exact p_1217
theorem p_1180447504429823819767 : Nat.Prime 1180447504429823819767 := by
 apply lucas 1180447504429823819767 3 [(2, 1), (3, 4), (17, 1), (5849, 1), (73282642485971, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_17
   · exact p_5849
   · exact p_73282642485971
theorem p_703907 : Nat.Prime 703907 := by
 apply lucas 703907 2 [(2, 1), (7, 1), (137, 1), (367, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_137
   · exact p_367
theorem p_9854699 : Nat.Prime 9854699 := by
 apply lucas 9854699 2 [(2, 1), (7, 1), (703907, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_703907
theorem p_1261401473 : Nat.Prime 1261401473 := by
 apply lucas 1261401473 3 [(2, 7), (9854699, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_9854699
theorem p_164986267062509 : Nat.Prime 164986267062509 := by
 apply lucas 164986267062509 2 [(2, 2), (19, 1), (1721, 1), (1261401473, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_19
   · exact p_1721
   · exact p_1261401473
theorem p_329972534125019 : Nat.Prime 329972534125019 := by
 apply lucas 329972534125019 2 [(2, 1), (164986267062509, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_164986267062509
theorem p_6599450682500381 : Nat.Prime 6599450682500381 := by
 apply lucas 6599450682500381 2 [(2, 2), (5, 1), (329972534125019, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_329972534125019
theorem p_2361164664086351314943 : Nat.Prime 2361164664086351314943 := by
 apply lucas 2361164664086351314943 5 [(2, 1), (17, 2), (619, 1), (6599450682500381, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_17
   · exact p_619
   · exact p_6599450682500381
theorem p_1436365643 : Nat.Prime 1436365643 := by
 apply lucas 1436365643 2 [(2, 1), (71, 1), (101, 1), (100151, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_71
   · exact p_101
   · exact p_100151
theorem p_1266874497127 : Nat.Prime 1266874497127 := by
 apply lucas 1266874497127 3 [(2, 1), (3, 2), (7, 2), (1436365643, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_1436365643
theorem p_630903499569247 : Nat.Prime 630903499569247 := by
 apply lucas 630903499569247 3 [(2, 1), (3, 1), (83, 1), (1266874497127, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_83
   · exact p_1266874497127
theorem p_101858108198455789657 : Nat.Prime 101858108198455789657 := by
 apply lucas 101858108198455789657 10 [(2, 3), (3, 1), (7, 1), (31, 2), (630903499569247, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_31
   · exact p_630903499569247
theorem p_4685472977128966324223 : Nat.Prime 4685472977128966324223 := by
 apply lucas 4685472977128966324223 5 [(2, 1), (23, 1), (101858108198455789657, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_23
   · exact p_101858108198455789657
theorem p_254636579 : Nat.Prime 254636579 := by
 apply lucas 254636579 2 [(2, 1), (7, 1), (3779, 1), (4813, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_3779
   · exact p_4813
theorem p_1882782865127 : Nat.Prime 1882782865127 := by
 apply lucas 1882782865127 5 [(2, 1), (3697, 1), (254636579, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3697
   · exact p_254636579
theorem p_1140943822872580477 : Nat.Prime 1140943822872580477 := by
 apply lucas 1140943822872580477 2 [(2, 2), (3, 3), (31, 1), (181, 1), (1882782865127, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_31
   · exact p_181
   · exact p_1882782865127
theorem p_9444732965739221188607 : Nat.Prime 9444732965739221188607 := by
 apply lucas 9444732965739221188607 5 [(2, 1), (4139, 1), (1140943822872580477, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_4139
   · exact p_1140943822872580477
theorem p_87559291 : Nat.Prime 87559291 := by
 apply lucas 87559291 2 [(2, 1), (3, 2), (5, 1), (7, 1), (13, 1), (10691, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_7
   · exact p_13
   · exact p_10691
theorem p_27152755358405953 : Nat.Prime 27152755358405953 := by
 apply lucas 27152755358405953 10 [(2, 6), (3, 1), (11, 1), (359, 1), (409, 1), (87559291, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_11
   · exact p_359
   · exact p_409
   · exact p_87559291
theorem p_18889465931203702947323 : Nat.Prime 18889465931203702947323 := by
 apply lucas 18889465931203702947323 2 [(2, 1), (7, 1), (17, 1), (37, 1), (79, 1), (27152755358405953, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_17
   · exact p_37
   · exact p_79
   · exact p_27152755358405953
theorem p_39206047 : Nat.Prime 39206047 := by
 apply lucas 39206047 3 [(2, 1), (3, 1), (11, 1), (17, 1), (83, 1), (421, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_11
   · exact p_17
   · exact p_83
   · exact p_421
theorem p_633251523242549 : Nat.Prime 633251523242549 := by
 apply lucas 633251523242549 2 [(2, 2), (7, 1), (307, 1), (1879, 1), (39206047, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_307
   · exact p_1879
   · exact p_39206047
theorem p_37778634625381218385919 : Nat.Prime 37778634625381218385919 := by
 apply lucas 37778634625381218385919 7 [(2, 1), (23, 1), (251, 1), (5167, 1), (633251523242549, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_23
   · exact p_251
   · exact p_5167
   · exact p_633251523242549
theorem p_22083713 : Nat.Prime 22083713 := by
 apply lucas 22083713 5 [(2, 7), (7, 3), (503, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_503
theorem p_39353176567 : Nat.Prime 39353176567 := by
 apply lucas 39353176567 3 [(2, 1), (3, 4), (11, 1), (22083713, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_11
   · exact p_22083713
theorem p_364770653988714319 : Nat.Prime 364770653988714319 := by
 apply lucas 364770653988714319 3 [(2, 1), (3, 4), (29, 1), (1973, 1), (39353176567, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_29
   · exact p_1973
   · exact p_39353176567
theorem p_75557863725914306609023 : Nat.Prime 75557863725914306609023 := by
 apply lucas 75557863725914306609023 5 [(2, 1), (3, 1), (19, 1), (23, 1), (79, 1), (364770653988714319, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_19
   · exact p_23
   · exact p_79
   · exact p_364770653988714319
theorem p_323580071 : Nat.Prime 323580071 := by
 apply lucas 323580071 11 [(2, 1), (5, 1), (11, 1), (19, 1), (154823, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_11
   · exact p_19
   · exact p_154823
theorem p_2588640569 : Nat.Prime 2588640569 := by
 apply lucas 2588640569 3 [(2, 3), (323580071, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_323580071
theorem p_11783828393361971 : Nat.Prime 11783828393361971 := by
 apply lucas 11783828393361971 2 [(2, 1), (5, 1), (11, 1), (29, 1), (1427, 1), (2588640569, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_11
   · exact p_29
   · exact p_1427
   · exact p_2588640569
theorem p_148606826142616071962623 : Nat.Prime 148606826142616071962623 := by
 apply lucas 148606826142616071962623 6 [(2, 1), (3, 1), (11, 1), (109, 1), (1753, 1), (11783828393361971, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_11
   · exact p_109
   · exact p_1753
   · exact p_11783828393361971
theorem p_387281 : Nat.Prime 387281 := by
 apply lucas 387281 3 [(2, 4), (5, 1), (47, 1), (103, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_47
   · exact p_103
theorem p_25424879916577 : Nat.Prime 25424879916577 := by
 apply lucas 25424879916577 10 [(2, 5), (3, 1), (7, 1), (211, 1), (463, 1), (387281, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_211
   · exact p_463
   · exact p_387281
theorem p_14741447075151010909 : Nat.Prime 14741447075151010909 := by
 apply lucas 14741447075151010909 2 [(2, 2), (3, 1), (19, 1), (2543, 1), (25424879916577, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_19
   · exact p_2543
   · exact p_25424879916577
theorem p_302229147934746025656319 : Nat.Prime 302229147934746025656319 := by
 apply lucas 302229147934746025656319 3 [(2, 1), (3, 2), (17, 1), (67, 1), (14741447075151010909, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_17
   · exact p_67
   · exact p_14741447075151010909
theorem p_40846257367 : Nat.Prime 40846257367 := by
 apply lucas 40846257367 3 [(2, 1), (3, 1), (43, 1), (2129, 1), (74363, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_43
   · exact p_2129
   · exact p_74363
theorem p_39946414317204991 : Nat.Prime 39946414317204991 := by
 apply lucas 39946414317204991 3 [(2, 1), (3, 1), (5, 1), (7, 1), (4657, 1), (40846257367, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_7
   · exact p_4657
   · exact p_40846257367
theorem p_21810742217193925087 : Nat.Prime 21810742217193925087 := by
 apply lucas 21810742217193925087 10 [(2, 1), (3, 1), (7, 1), (13, 1), (39946414317204991, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_13
   · exact p_39946414317204991
theorem p_604462909807312439861119 : Nat.Prime 604462909807312439861119 := by
 apply lucas 604462909807312439861119 3 [(2, 1), (3, 1), (31, 1), (149, 1), (21810742217193925087, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_31
   · exact p_149
   · exact p_21810742217193925087
theorem p_486179 : Nat.Prime 486179 := by
 apply lucas 486179 2 [(2, 1), (7, 2), (11, 2), (41, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_11
   · exact p_41
theorem p_56685554327 : Nat.Prime 56685554327 := by
 apply lucas 56685554327 5 [(2, 1), (97, 1), (601, 1), (486179, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_97
   · exact p_601
   · exact p_486179
theorem p_340113325963 : Nat.Prime 340113325963 := by
 apply lucas 340113325963 2 [(2, 1), (3, 1), (56685554327, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_56685554327
theorem p_1851230711176741667 : Nat.Prime 1851230711176741667 := by
 apply lucas 1851230711176741667 2 [(2, 1), (769, 1), (3539, 1), (340113325963, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_769
   · exact p_3539
   · exact p_340113325963
theorem p_1208916596242592317767679 : Nat.Prime 1208916596242592317767679 := by
 apply lucas 1208916596242592317767679 6 [(2, 1), (3, 1), (127, 1), (857, 1), (1851230711176741667, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_127
   · exact p_857
   · exact p_1851230711176741667
theorem p_3981152079329041 : Nat.Prime 3981152079329041 := by
 apply lucas 3981152079329041 13 [(2, 4), (3, 2), (5, 1), (7, 2), (11, 3), (17, 1), (23, 1), (29, 1), (7477, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_7
   · exact p_11
   · exact p_17
   · exact p_23
   · exact p_29
   · exact p_7477
theorem p_19189280419232516149313 : Nat.Prime 19189280419232516149313 := by
 apply lucas 19189280419232516149313 3 [(2, 6), (7, 2), (29, 1), (53, 1), (3981152079329041, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_29
   · exact p_53
   · exact p_3981152079329041
theorem p_2417849332823297034813439 : Nat.Prime 2417849332823297034813439 := by
 apply lucas 2417849332823297034813439 7 [(2, 1), (3, 2), (7, 1), (19189280419232516149313, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_19189280419232516149313
theorem p_4725199 : Nat.Prime 4725199 := by
 apply lucas 4725199 3 [(2, 1), (3, 2), (262511, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_262511
theorem p_623726269 : Nat.Prime 623726269 := by
 apply lucas 623726269 2 [(2, 2), (3, 1), (11, 1), (4725199, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_11
   · exact p_4725199
theorem p_1185079911101 : Nat.Prime 1185079911101 := by
 apply lucas 1185079911101 3 [(2, 2), (5, 2), (19, 1), (623726269, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_19
   · exact p_623726269
theorem p_1429206372787807 : Nat.Prime 1429206372787807 := by
 apply lucas 1429206372787807 5 [(2, 1), (3, 2), (67, 1), (1185079911101, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_67
   · exact p_1185079911101
theorem p_227541088198801176857 : Nat.Prime 227541088198801176857 := by
 apply lucas 227541088198801176857 5 [(2, 3), (7, 1), (2843, 1), (1429206372787807, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_2843
   · exact p_1429206372787807
theorem p_31400670171434562406267 : Nat.Prime 31400670171434562406267 := by
 apply lucas 31400670171434562406267 2 [(2, 1), (3, 1), (23, 1), (227541088198801176857, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_23
   · exact p_227541088198801176857
theorem p_4835703206400922610565119 : Nat.Prime 4835703206400922610565119 := by
 apply lucas 4835703206400922610565119 11 [(2, 1), (7, 1), (11, 1), (31400670171434562406267, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_11
   · exact p_31400670171434562406267
theorem p_6861709 : Nat.Prime 6861709 := by
 apply lucas 6861709 2 [(2, 2), (3, 2), (7, 1), (73, 1), (373, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_73
   · exact p_373
theorem p_96955948171 : Nat.Prime 96955948171 := by
 apply lucas 96955948171 3 [(2, 1), (3, 2), (5, 1), (157, 1), (6861709, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_157
   · exact p_6861709
theorem p_114020195049097 : Nat.Prime 114020195049097 := by
 apply lucas 114020195049097 5 [(2, 3), (3, 1), (7, 2), (96955948171, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_96955948171
theorem p_9670225965014841009635311 : Nat.Prime 9670225965014841009635311 := by
 apply lucas 9670225965014841009635311 3 [(2, 1), (3, 1), (5, 1), (19, 1), (179, 1), (293, 1), (2837, 1), (114020195049097, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_19
   · exact p_179
   · exact p_293
   · exact p_2837
   · exact p_114020195049097
theorem p_9145319 : Nat.Prime 9145319 := by
 apply lucas 9145319 7 [(2, 1), (7, 1), (13, 1), (109, 1), (461, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_13
   · exact p_109
   · exact p_461
theorem p_18290639 : Nat.Prime 18290639 := by
 apply lucas 18290639 11 [(2, 1), (9145319, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_9145319
theorem p_3658127801 : Nat.Prime 3658127801 := by
 apply lucas 3658127801 3 [(2, 3), (5, 2), (18290639, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_18290639
theorem p_688862046206311 : Nat.Prime 688862046206311 := by
 apply lucas 688862046206311 3 [(2, 1), (3, 1), (5, 1), (6277, 1), (3658127801, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_6277
   · exact p_3658127801
theorem p_3401600784166763719 : Nat.Prime 3401600784166763719 := by
 apply lucas 3401600784166763719 6 [(2, 1), (3, 1), (823, 1), (688862046206311, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_823
   · exact p_688862046206311
theorem p_1934279466707020187644723 : Nat.Prime 1934279466707020187644723 := by
 apply lucas 1934279466707020187644723 2 [(2, 1), (3, 2), (7, 1), (4513, 1), (3401600784166763719, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_4513
   · exact p_3401600784166763719
theorem p_19342794667070201876447231 : Nat.Prime 19342794667070201876447231 := by
 apply lucas 19342794667070201876447231 11 [(2, 1), (5, 1), (1934279466707020187644723, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_1934279466707020187644723
theorem p_662012833 : Nat.Prime 662012833 := by
 apply lucas 662012833 14 [(2, 5), (3, 1), (13, 1), (571, 1), (929, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_13
   · exact p_571
   · exact p_929
theorem p_6133374944604949589 : Nat.Prime 6133374944604949589 := by
 apply lucas 6133374944604949589 2 [(2, 2), (457, 1), (1789, 1), (2833, 1), (662012833, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_457
   · exact p_1789
   · exact p_2833
   · exact p_662012833
theorem p_38534510500216303869886463 : Nat.Prime 38534510500216303869886463 := by
 apply lucas 38534510500216303869886463 5 [(2, 1), (17, 1), (41, 1), (4507, 1), (6133374944604949589, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_17
   · exact p_41
   · exact p_4507
   · exact p_6133374944604949589
theorem p_566621017 : Nat.Prime 566621017 := by
 apply lucas 566621017 5 [(2, 3), (3, 1), (13, 1), (17, 1), (317, 1), (337, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_13
   · exact p_17
   · exact p_317
   · exact p_337
theorem p_71025731431447609 : Nat.Prime 71025731431447609 := by
 apply lucas 71025731431447609 7 [(2, 3), (3, 2), (683, 1), (2549, 1), (566621017, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_683
   · exact p_2549
   · exact p_566621017
theorem p_65485724379794695499 : Nat.Prime 65485724379794695499 := by
 apply lucas 65485724379794695499 2 [(2, 1), (461, 1), (71025731431447609, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_461
   · exact p_71025731431447609
theorem p_77371252383278673142677503 : Nat.Prime 77371252383278673142677503 := by
 apply lucas 77371252383278673142677503 5 [(2, 1), (101, 1), (5849, 1), (65485724379794695499, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_101
   · exact p_5849
   · exact p_65485724379794695499
theorem p_12803892403 : Nat.Prime 12803892403 := by
 apply lucas 12803892403 2 [(2, 1), (3, 1), (7, 1), (23, 1), (37, 1), (337, 1), (1063, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_23
   · exact p_37
   · exact p_337
   · exact p_1063
theorem p_657300620400409 : Nat.Prime 657300620400409 := by
 apply lucas 657300620400409 7 [(2, 3), (3, 2), (23, 1), (31, 1), (12803892403, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_23
   · exact p_31
   · exact p_12803892403
theorem p_154704725978809572905713151 : Nat.Prime 154704725978809572905713151 := by
 apply lucas 154704725978809572905713151 13 [(2, 1), (5, 2), (7, 1), (271, 1), (389, 1), (6379, 1), (657300620400409, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_7
   · exact p_271
   · exact p_389
   · exact p_6379
   · exact p_657300620400409
theorem p_6960937 : Nat.Prime 6960937 := by
 apply lucas 6960937 5 [(2, 3), (3, 1), (290039, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_290039
theorem p_5332077743 : Nat.Prime 5332077743 := by
 apply lucas 5332077743 5 [(2, 1), (383, 1), (6960937, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_383
   · exact p_6960937
theorem p_793370852853416484917 : Nat.Prime 793370852853416484917 := by
 apply lucas 793370852853416484917 2 [(2, 2), (29, 1), (41, 1), (47, 1), (331, 1), (2011, 1), (5332077743, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_29
   · exact p_41
   · exact p_47
   · exact p_331
   · exact p_2011
   · exact p_5332077743
theorem p_9025386822060465932415793 : Nat.Prime 9025386822060465932415793 := by
 apply lucas 9025386822060465932415793 5 [(2, 4), (3, 2), (79, 1), (793370852853416484917, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_79
   · exact p_793370852853416484917
theorem p_270761604661813977972473791 : Nat.Prime 270761604661813977972473791 := by
 apply lucas 270761604661813977972473791 3 [(2, 1), (3, 1), (5, 1), (9025386822060465932415793, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_9025386822060465932415793
theorem p_1411471 : Nat.Prime 1411471 := by
 apply lucas 1411471 3 [(2, 1), (3, 2), (5, 1), (15683, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_15683
theorem p_581526053 : Nat.Prime 581526053 := by
 apply lucas 581526053 2 [(2, 2), (103, 1), (1411471, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_103
   · exact p_1411471
theorem p_10730318729957 : Nat.Prime 10730318729957 := by
 apply lucas 10730318729957 2 [(2, 2), (7, 1), (659, 1), (581526053, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_659
   · exact p_581526053
theorem p_616552167715230502814220287 : Nat.Prime 616552167715230502814220287 := by
 apply lucas 616552167715230502814220287 10 [(2, 1), (29, 1), (31, 1), (2251, 1), (3559, 1), (3989, 1), (10730318729957, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_29
   · exact p_31
   · exact p_2251
   · exact p_3559
   · exact p_3989
   · exact p_10730318729957
theorem p_65815723 : Nat.Prime 65815723 := by
 apply lucas 65815723 2 [(2, 1), (3, 2), (7, 2), (71, 1), (1051, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_71
   · exact p_1051
theorem p_8292781099 : Nat.Prime 8292781099 := by
 apply lucas 8292781099 3 [(2, 1), (3, 2), (7, 1), (65815723, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_65815723
theorem p_2798329222982945213 : Nat.Prime 2798329222982945213 := by
 apply lucas 2798329222982945213 2 [(2, 2), (11, 1), (1097, 1), (6991, 1), (8292781099, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_11
   · exact p_1097
   · exact p_6991
   · exact p_8292781099
theorem p_1160417671100340379257405439 : Nat.Prime 1160417671100340379257405439 := by
 apply lucas 1160417671100340379257405439 11 [(2, 1), (3, 2), (17, 1), (59, 1), (103, 1), (223, 1), (2798329222982945213, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_17
   · exact p_59
   · exact p_103
   · exact p_223
   · exact p_2798329222982945213
theorem p_42077681 : Nat.Prime 42077681 := by
 apply lucas 42077681 3 [(2, 4), (5, 1), (83, 1), (6337, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_83
   · exact p_6337
theorem p_84155363 : Nat.Prime 84155363 := by
 apply lucas 84155363 2 [(2, 1), (42077681, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_42077681
theorem p_2765008606729 : Nat.Prime 2765008606729 := by
 apply lucas 2765008606729 7 [(2, 3), (3, 1), (37, 2), (84155363, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_37
   · exact p_84155363
theorem p_167221401882001650754621 : Nat.Prime 167221401882001650754621 := by
 apply lucas 167221401882001650754621 11 [(2, 2), (3, 1), (5, 1), (7, 1), (19, 1), (23, 1), (109, 1), (3023, 1), (2765008606729, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_7
   · exact p_19
   · exact p_23
   · exact p_109
   · exact p_3023
   · exact p_2765008606729
theorem p_2475880076264916441072918527 : Nat.Prime 2475880076264916441072918527 := by
 apply lucas 2475880076264916441072918527 5 [(2, 1), (11, 1), (673, 1), (167221401882001650754621, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_11
   · exact p_673
   · exact p_167221401882001650754621
theorem p_46406267 : Nat.Prime 46406267 := by
 apply lucas 46406267 2 [(2, 1), (269, 1), (86257, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_269
   · exact p_86257
theorem p_1670625613 : Nat.Prime 1670625613 := by
 apply lucas 1670625613 6 [(2, 2), (3, 2), (46406267, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_46406267
theorem p_26730009809 : Nat.Prime 26730009809 := by
 apply lucas 26730009809 3 [(2, 4), (1670625613, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_1670625613
theorem p_74274250576111357 : Nat.Prime 74274250576111357 := by
 apply lucas 74274250576111357 2 [(2, 2), (3, 1), (17, 1), (53, 1), (257, 1), (26730009809, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_17
   · exact p_53
   · exact p_257
   · exact p_26730009809
theorem p_17578932529351731529333 : Nat.Prime 17578932529351731529333 := by
 apply lucas 17578932529351731529333 2 [(2, 2), (3, 1), (11, 2), (163, 1), (74274250576111357, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_11
   · exact p_163
   · exact p_74274250576111357
theorem p_4951457925542502219867226111 : Nat.Prime 4951457925542502219867226111 := by
 apply lucas 4951457925542502219867226111 3 [(2, 1), (3, 1), (5, 1), (41, 1), (229, 1), (17578932529351731529333, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_41
   · exact p_229
   · exact p_17578932529351731529333
theorem p_2473992737 : Nat.Prime 2473992737 := by
 apply lucas 2473992737 3 [(2, 5), (19, 1), (761, 1), (5347, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_19
   · exact p_761
   · exact p_5347
theorem p_563154966723311 : Nat.Prime 563154966723311 := by
 apply lucas 563154966723311 19 [(2, 1), (5, 1), (13, 1), (17, 1), (103, 1), (2473992737, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_13
   · exact p_17
   · exact p_103
   · exact p_2473992737
theorem p_1001122594807261166920271 : Nat.Prime 1001122594807261166920271 := by
 apply lucas 1001122594807261166920271 7 [(2, 1), (5, 1), (113, 1), (1013, 1), (1553, 1), (563154966723311, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_113
   · exact p_1013
   · exact p_1553
   · exact p_563154966723311
theorem p_9901102462643812940841480191 : Nat.Prime 9901102462643812940841480191 := by
 apply lucas 9901102462643812940841480191 13 [(2, 1), (5, 1), (23, 1), (43, 1), (1001122594807261166920271, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_23
   · exact p_43
   · exact p_1001122594807261166920271
theorem p_962737 : Nat.Prime 962737 := by
 apply lucas 962737 5 [(2, 4), (3, 1), (31, 1), (647, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_31
   · exact p_647
theorem p_72702047293 : Nat.Prime 72702047293 := by
 apply lucas 72702047293 2 [(2, 2), (3, 1), (7, 1), (29, 1), (31, 1), (962737, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_29
   · exact p_31
   · exact p_962737
theorem p_28959115690031519 : Nat.Prime 28959115690031519 := by
 apply lucas 28959115690031519 11 [(2, 1), (277, 1), (719, 1), (72702047293, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_277
   · exact p_719
   · exact p_72702047293
theorem p_19802204916064253707393433599 : Nat.Prime 19802204916064253707393433599 := by
 apply lucas 19802204916064253707393433599 3 [(2, 1), (3, 1), (17, 2), (59, 1), (1151, 1), (5807, 1), (28959115690031519, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_17
   · exact p_59
   · exact p_1151
   · exact p_5807
   · exact p_28959115690031519
theorem p_6173602543 : Nat.Prime 6173602543 := by
 apply lucas 6173602543 5 [(2, 1), (3, 3), (1279, 1), (89387, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_1279
   · exact p_89387
theorem p_82825051716889 : Nat.Prime 82825051716889 := by
 apply lucas 82825051716889 7 [(2, 3), (3, 1), (13, 1), (43, 1), (6173602543, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_13
   · exact p_43
   · exact p_6173602543
theorem p_25675766032235591 : Nat.Prime 25675766032235591 := by
 apply lucas 25675766032235591 31 [(2, 1), (5, 1), (31, 1), (82825051716889, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_31
   · exact p_82825051716889
theorem p_80570553809155284559 : Nat.Prime 80570553809155284559 := by
 apply lucas 80570553809155284559 3 [(2, 1), (3, 1), (523, 1), (25675766032235591, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_523
   · exact p_25675766032235591
theorem p_39611663405492939538422529023 : Nat.Prime 39611663405492939538422529023 := by
 apply lucas 39611663405492939538422529023 5 [(2, 1), (47, 2), (257, 1), (433, 1), (80570553809155284559, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_47
   · exact p_257
   · exact p_433
   · exact p_80570553809155284559
theorem p_1299041 : Nat.Prime 1299041 := by
 apply lucas 1299041 3 [(2, 5), (5, 1), (23, 1), (353, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_23
   · exact p_353
theorem p_400104629 : Nat.Prime 400104629 := by
 apply lucas 400104629 2 [(2, 2), (7, 1), (11, 1), (1299041, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_11
   · exact p_1299041
theorem p_1013865129887 : Nat.Prime 1013865129887 := by
 apply lucas 1013865129887 5 [(2, 1), (7, 1), (181, 1), (400104629, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_181
   · exact p_400104629
theorem p_425148029128173568171 : Nat.Prime 425148029128173568171 := by
 apply lucas 425148029128173568171 3 [(2, 1), (3, 1), (5, 1), (29, 1), (97, 1), (4969, 1), (1013865129887, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_29
   · exact p_97
   · exact p_4969
   · exact p_1013865129887
theorem p_79228162514264337318661848959 : Nat.Prime 79228162514264337318661848959 := by
 apply lucas 79228162514264337318661848959 11 [(2, 1), (13, 1), (167, 2), (257, 1), (425148029128173568171, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_13
   · exact p_167
   · exact p_257
   · exact p_425148029128173568171
theorem p_987793 : Nat.Prime 987793 := by
 apply lucas 987793 5 [(2, 4), (3, 1), (13, 1), (1583, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_13
   · exact p_1583
theorem p_171875983 : Nat.Prime 171875983 := by
 apply lucas 171875983 3 [(2, 1), (3, 1), (29, 1), (987793, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_29
   · exact p_987793
theorem p_174367735469680439 : Nat.Prime 174367735469680439 := by
 apply lucas 174367735469680439 7 [(2, 1), (7, 1), (23, 1), (337, 1), (9349, 1), (171875983, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_23
   · exact p_337
   · exact p_9349
   · exact p_171875983
theorem p_1128647826883618484920079 : Nat.Prime 1128647826883618484920079 := by
 apply lucas 1128647826883618484920079 11 [(2, 1), (7, 2), (257, 2), (174367735469680439, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_257
   · exact p_174367735469680439
theorem p_157218384989234287712397164543 : Nat.Prime 157218384989234287712397164543 := by
 apply lucas 157218384989234287712397164543 5 [(2, 1), (17, 2), (241, 1), (1128647826883618484920079, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_17
   · exact p_241
   · exact p_1128647826883618484920079
theorem p_374208349 : Nat.Prime 374208349 := by
 apply lucas 374208349 2 [(2, 2), (3, 1), (1609, 1), (19381, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_1609
   · exact p_19381
theorem p_26194584431 : Nat.Prime 26194584431 := by
 apply lucas 26194584431 7 [(2, 1), (5, 1), (7, 1), (374208349, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_7
   · exact p_374208349
theorem p_10951169913068171 : Nat.Prime 10951169913068171 := by
 apply lucas 10951169913068171 6 [(2, 1), (5, 1), (97, 1), (431, 1), (26194584431, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_97
   · exact p_431
   · exact p_26194584431
theorem p_397921709961245061457 : Nat.Prime 397921709961245061457 := by
 apply lucas 397921709961245061457 5 [(2, 4), (3, 1), (757, 1), (10951169913068171, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_757
   · exact p_10951169913068171
theorem p_35812953896512055531131 : Nat.Prime 35812953896512055531131 := by
 apply lucas 35812953896512055531131 2 [(2, 1), (3, 2), (5, 1), (397921709961245061457, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_397921709961245061457
theorem p_307009054184622351884507676671 : Nat.Prime 307009054184622351884507676671 := by
 apply lucas 307009054184622351884507676671 11 [(2, 1), (5, 1), (773, 1), (1109, 1), (35812953896512055531131, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_773
   · exact p_1109
   · exact p_35812953896512055531131
theorem p_11734649 : Nat.Prime 11734649 := by
 apply lucas 11734649 3 [(2, 3), (67, 1), (21893, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_67
   · exact p_21893
theorem p_1079587709 : Nat.Prime 1079587709 := by
 apply lucas 1079587709 2 [(2, 2), (23, 1), (11734649, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_23
   · exact p_11734649
theorem p_225906652011780845569 : Nat.Prime 225906652011780845569 := by
 apply lucas 225906652011780845569 11 [(2, 12), (3, 2), (97, 1), (139, 1), (421, 1), (1079587709, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_97
   · exact p_139
   · exact p_421
   · exact p_1079587709
theorem p_6325386256329863675933 : Nat.Prime 6325386256329863675933 := by
 apply lucas 6325386256329863675933 2 [(2, 2), (7, 1), (225906652011780845569, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_225906652011780845569
theorem p_633825297752931450483076235263 : Nat.Prime 633825297752931450483076235263 := by
 apply lucas 633825297752931450483076235263 3 [(2, 1), (3, 1), (2909, 1), (5741, 1), (6325386256329863675933, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_2909
   · exact p_5741
   · exact p_6325386256329863675933
theorem p_550241 : Nat.Prime 550241 := by
 apply lucas 550241 3 [(2, 5), (5, 1), (19, 1), (181, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_19
   · exact p_181
theorem p_141962179 : Nat.Prime 141962179 := by
 apply lucas 141962179 3 [(2, 1), (3, 1), (43, 1), (550241, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_43
   · exact p_550241
theorem p_51877239071971 : Nat.Prime 51877239071971 := by
 apply lucas 51877239071971 29 [(2, 1), (3, 1), (5, 1), (13, 1), (937, 1), (141962179, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_13
   · exact p_937
   · exact p_141962179
theorem p_2075089562878841 : Nat.Prime 2075089562878841 := by
 apply lucas 2075089562878841 3 [(2, 3), (5, 1), (51877239071971, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_51877239071971
theorem p_85240529063937030599 : Nat.Prime 85240529063937030599 := by
 apply lucas 85240529063937030599 14 [(2, 1), (19, 1), (23, 1), (47, 1), (2075089562878841, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_19
   · exact p_23
   · exact p_47
   · exact p_2075089562878841
theorem p_1257747078733354738580065353727 : Nat.Prime 1257747078733354738580065353727 := by
 apply lucas 1257747078733354738580065353727 3 [(2, 1), (3, 1), (131, 1), (1999, 1), (9391, 1), (85240529063937030599, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_131
   · exact p_1999
   · exact p_9391
   · exact p_85240529063937030599
theorem p_1979891 : Nat.Prime 1979891 := by
 apply lucas 1979891 6 [(2, 1), (5, 1), (11, 1), (41, 1), (439, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_11
   · exact p_41
   · exact p_439
theorem p_617725993 : Nat.Prime 617725993 := by
 apply lucas 617725993 5 [(2, 3), (3, 1), (13, 1), (1979891, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_13
   · exact p_1979891
theorem p_35988716352181 : Nat.Prime 35988716352181 := by
 apply lucas 35988716352181 6 [(2, 2), (3, 1), (5, 1), (971, 1), (617725993, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_971
   · exact p_617725993
theorem p_141895505477884717693583 : Nat.Prime 141895505477884717693583 := by
 apply lucas 141895505477884717693583 5 [(2, 1), (7, 1), (23, 1), (2273, 1), (5387, 1), (35988716352181, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_23
   · exact p_2273
   · exact p_5387
   · exact p_35988716352181
theorem p_2535301200456458802993406409707 : Nat.Prime 2535301200456458802993406409707 := by
 apply lucas 2535301200456458802993406409707 2 [(2, 1), (3, 1), (13, 1), (397, 1), (577, 1), (141895505477884717693583, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_13
   · exact p_397
   · exact p_577
   · exact p_141895505477884717693583
theorem p_1292325279431 : Nat.Prime 1292325279431 := by
 apply lucas 1292325279431 7 [(2, 1), (5, 1), (19, 1), (29, 1), (2473, 1), (94841, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_19
   · exact p_29
   · exact p_2473
   · exact p_94841
theorem p_9273726205196857 : Nat.Prime 9273726205196857 := by
 apply lucas 9273726205196857 5 [(2, 3), (3, 1), (13, 1), (23, 1), (1292325279431, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_13
   · exact p_23
   · exact p_1292325279431
theorem p_2244623485323150117421549 : Nat.Prime 2244623485323150117421549 := by
 apply lucas 2244623485323150117421549 2 [(2, 2), (3, 1), (47, 1), (181, 1), (2371, 1), (9273726205196857, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_47
   · exact p_181
   · exact p_2371
   · exact p_9273726205196857
theorem p_5070599964098025468955044347903 : Nat.Prime 5070599964098025468955044347903 := by
 apply lucas 5070599964098025468955044347903 5 [(2, 1), (7, 3), (37, 1), (89, 1), (2244623485323150117421549, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_37
   · exact p_89
   · exact p_2244623485323150117421549
theorem p_560977 : Nat.Prime 560977 := by
 apply lucas 560977 10 [(2, 4), (3, 1), (13, 1), (29, 1), (31, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_13
   · exact p_29
   · exact p_31
theorem p_2243909 : Nat.Prime 2243909 := by
 apply lucas 2243909 2 [(2, 2), (560977, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_560977
theorem p_527767396801 : Nat.Prime 527767396801 := by
 apply lucas 527767396801 11 [(2, 6), (3, 1), (5, 2), (7, 2), (2243909, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_7
   · exact p_2243909
theorem p_337771133952641 : Nat.Prime 337771133952641 := by
 apply lucas 337771133952641 3 [(2, 7), (5, 1), (527767396801, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_527767396801
theorem p_50225892076489811419 : Nat.Prime 50225892076489811419 := by
 apply lucas 50225892076489811419 3 [(2, 1), (3, 2), (11, 1), (751, 1), (337771133952641, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_11
   · exact p_751
   · exact p_337771133952641
theorem p_10141204801825834086073710411767 : Nat.Prime 10141204801825834086073710411767 := by
 apply lucas 10141204801825834086073710411767 5 [(2, 1), (11, 1), (47, 1), (139, 1), (739, 1), (1901, 1), (50225892076489811419, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_11
   · exact p_47
   · exact p_139
   · exact p_739
   · exact p_1901
   · exact p_50225892076489811419
theorem p_757243 : Nat.Prime 757243 := by
 apply lucas 757243 2 [(2, 1), (3, 3), (37, 1), (379, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_37
   · exact p_379
theorem p_7413363917630831821 : Nat.Prime 7413363917630831821 := by
 apply lucas 7413363917630831821 6 [(2, 2), (3, 1), (5, 1), (11, 1), (17, 2), (53, 1), (827, 1), (1171, 1), (757243, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_11
   · exact p_17
   · exact p_53
   · exact p_827
   · exact p_1171
   · exact p_757243
theorem p_20279933723573099663397432066047 : Nat.Prime 20279933723573099663397432066047 := by
 apply lucas 20279933723573099663397432066047 5 [(2, 1), (61, 1), (1291, 1), (3191, 1), (5443, 1), (7413363917630831821, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_61
   · exact p_1291
   · exact p_3191
   · exact p_5443
   · exact p_7413363917630831821
theorem p_1545703 : Nat.Prime 1545703 := by
 apply lucas 1545703 3 [(2, 1), (3, 1), (73, 1), (3529, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_73
   · exact p_3529
theorem p_5295578479 : Nat.Prime 5295578479 := by
 apply lucas 5295578479 6 [(2, 1), (3, 1), (571, 1), (1545703, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_571
   · exact p_1545703
theorem p_21182313917 : Nat.Prime 21182313917 := by
 apply lucas 21182313917 2 [(2, 2), (5295578479, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5295578479
theorem p_587046647895739 : Nat.Prime 587046647895739 := by
 apply lucas 587046647895739 2 [(2, 1), (3, 1), (31, 1), (149, 1), (21182313917, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_31
   · exact p_149
   · exact p_21182313917
theorem p_45548766251676245539433 : Nat.Prime 45548766251676245539433 := by
 apply lucas 45548766251676245539433 3 [(2, 3), (11, 1), (109, 1), (8089, 1), (587046647895739, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_11
   · exact p_109
   · exact p_8089
   · exact p_587046647895739
theorem p_62710630399982821333780565741 : Nat.Prime 62710630399982821333780565741 := by
 apply lucas 62710630399982821333780565741 2 [(2, 2), (5, 1), (23, 1), (41, 1), (73, 1), (45548766251676245539433, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_23
   · exact p_41
   · exact p_73
   · exact p_45548766251676245539433
theorem p_35494216806390276874919800209407 : Nat.Prime 35494216806390276874919800209407 := by
 apply lucas 35494216806390276874919800209407 5 [(2, 1), (283, 1), (62710630399982821333780565741, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_283
   · exact p_62710630399982821333780565741
theorem p_362743 : Nat.Prime 362743 := by
 apply lucas 362743 6 [(2, 1), (3, 1), (60457, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_60457
theorem p_1002441005987 : Nat.Prime 1002441005987 := by
 apply lucas 1002441005987 5 [(2, 1), (7, 2), (163, 1), (173, 1), (362743, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_163
   · exact p_173
   · exact p_362743
theorem p_224546785341089 : Nat.Prime 224546785341089 := by
 apply lucas 224546785341089 3 [(2, 5), (7, 1), (1002441005987, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_1002441005987
theorem p_449093570682179 : Nat.Prime 449093570682179 := by
 apply lucas 449093570682179 2 [(2, 1), (224546785341089, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_224546785341089
theorem p_1741172599207603921679 : Nat.Prime 1741172599207603921679 := by
 apply lucas 1741172599207603921679 11 [(2, 1), (11, 2), (37, 1), (433, 1), (449093570682179, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_11
   · exact p_37
   · exact p_433
   · exact p_449093570682179
theorem p_81129638339048817967606938992639 : Nat.Prime 81129638339048817967606938992639 := by
 apply lucas 81129638339048817967606938992639 17 [(2, 1), (7, 1), (29, 1), (47, 1), (103, 1), (151, 1), (157, 1), (1741172599207603921679, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_29
   · exact p_47
   · exact p_103
   · exact p_151
   · exact p_157
   · exact p_1741172599207603921679
theorem p_899417557 : Nat.Prime 899417557 := by
 apply lucas 899417557 2 [(2, 2), (3, 2), (127, 2), (1549, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_127
   · exact p_1549
theorem p_124425755821040977 : Nat.Prime 124425755821040977 := by
 apply lucas 124425755821040977 5 [(2, 4), (3, 2), (19, 1), (59, 1), (857, 1), (899417557, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_19
   · exact p_59
   · exact p_857
   · exact p_899417557
theorem p_497703023284163909 : Nat.Prime 497703023284163909 := by
 apply lucas 497703023284163909 2 [(2, 2), (124425755821040977, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_124425755821040977
theorem p_58324686135166344993070869889 : Nat.Prime 58324686135166344993070869889 := by
 apply lucas 58324686135166344993070869889 7 [(2, 7), (3, 1), (331, 1), (821, 1), (1123, 1), (497703023284163909, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_331
   · exact p_821
   · exact p_1123
   · exact p_497703023284163909
theorem p_162259276828032771770723160031199 : Nat.Prime 162259276828032771770723160031199 := by
 apply lucas 162259276828032771770723160031199 7 [(2, 1), (13, 1), (107, 1), (58324686135166344993070869889, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_13
   · exact p_107
   · exact p_58324686135166344993070869889
theorem p_147328744436233 : Nat.Prime 147328744436233 := by
 apply lucas 147328744436233 5 [(2, 3), (3, 1), (23, 1), (37, 1), (673, 1), (809, 1), (13249, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_23
   · exact p_37
   · exact p_673
   · exact p_809
   · exact p_13249
theorem p_473950677701584111681 : Nat.Prime 473950677701584111681 := by
 apply lucas 473950677701584111681 46 [(2, 6), (3, 2), (5, 1), (1117, 1), (147328744436233, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_1117
   · exact p_147328744436233
theorem p_11488564427486398867147441 : Nat.Prime 11488564427486398867147441 := by
 apply lucas 11488564427486398867147441 7 [(2, 4), (3, 1), (5, 1), (101, 1), (473950677701584111681, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_101
   · exact p_473950677701584111681
theorem p_324516077778348155459651973939199 : Nat.Prime 324516077778348155459651973939199 := by
 apply lucas 324516077778348155459651973939199 6 [(2, 1), (3, 2), (11, 1), (331, 1), (431, 1), (11488564427486398867147441, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_11
   · exact p_331
   · exact p_431
   · exact p_11488564427486398867147441
theorem p_13140298999 : Nat.Prime 13140298999 := by
 apply lucas 13140298999 3 [(2, 1), (3, 2), (8783, 1), (83117, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_8783
   · exact p_83117
theorem p_1909154041564711 : Nat.Prime 1909154041564711 := by
 apply lucas 1909154041564711 6 [(2, 1), (3, 1), (5, 1), (29, 1), (167, 1), (13140298999, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_29
   · exact p_167
   · exact p_13140298999
theorem p_6702249450160492530647 : Nat.Prime 6702249450160492530647 := by
 apply lucas 6702249450160492530647 5 [(2, 1), (331, 1), (5303, 1), (1909154041564711, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_331
   · exact p_5303
   · exact p_1909154041564711
theorem p_44582827162511583474461392241 : Nat.Prime 44582827162511583474461392241 := by
 apply lucas 44582827162511583474461392241 3 [(2, 4), (5, 1), (11, 1), (7559, 1), (6702249450160492530647, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_11
   · exact p_7559
   · exact p_6702249450160492530647
theorem p_649036797831843632221208948244479 : Nat.Prime 649036797831843632221208948244479 := by
 apply lucas 649036797831843632221208948244479 19 [(2, 1), (29, 1), (251, 1), (44582827162511583474461392241, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_29
   · exact p_251
   · exact p_44582827162511583474461392241
theorem p_470209 : Nat.Prime 470209 := by
 apply lucas 470209 17 [(2, 6), (3, 1), (31, 1), (79, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_31
   · exact p_79
theorem p_1856385133 : Nat.Prime 1856385133 := by
 apply lucas 1856385133 2 [(2, 2), (3, 1), (7, 1), (47, 1), (470209, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_47
   · exact p_470209
theorem p_152223580907 : Nat.Prime 152223580907 := by
 apply lucas 152223580907 2 [(2, 1), (41, 1), (1856385133, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_41
   · exact p_1856385133
theorem p_548004891265201 : Nat.Prime 548004891265201 := by
 apply lucas 548004891265201 7 [(2, 4), (3, 2), (5, 2), (152223580907, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_152223580907
theorem p_196475288875063450663851065641 : Nat.Prime 196475288875063450663851065641 := by
 apply lucas 196475288875063450663851065641 17 [(2, 3), (3, 1), (5, 1), (7, 2), (137, 1), (577, 1), (727, 1), (1061, 1), (548004891265201, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_7
   · exact p_137
   · exact p_577
   · exact p_727
   · exact p_1061
   · exact p_548004891265201
theorem p_1297915758308669155085400139624447 : Nat.Prime 1297915758308669155085400139624447 := by
 apply lucas 1297915758308669155085400139624447 5 [(2, 1), (3, 2), (367, 1), (196475288875063450663851065641, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_367
   · exact p_196475288875063450663851065641
theorem p_40564313 : Nat.Prime 40564313 := by
 apply lucas 40564313 3 [(2, 3), (17, 1), (461, 1), (647, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_17
   · exact p_461
   · exact p_647
theorem p_258846627593579581 : Nat.Prime 258846627593579581 := by
 apply lucas 258846627593579581 6 [(2, 2), (3, 3), (5, 1), (2287, 1), (5167, 1), (40564313, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_2287
   · exact p_5167
   · exact p_40564313
theorem p_11906944869304660727 : Nat.Prime 11906944869304660727 := by
 apply lucas 11906944869304660727 5 [(2, 1), (23, 1), (258846627593579581, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_23
   · exact p_258846627593579581
theorem p_247116733817548928728159 : Nat.Prime 247116733817548928728159 := by
 apply lucas 247116733817548928728159 3 [(2, 1), (3, 2), (1153, 1), (11906944869304660727, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_1153
   · exact p_11906944869304660727
theorem p_792750482086696963359934073 : Nat.Prime 792750482086696963359934073 := by
 apply lucas 792750482086696963359934073 3 [(2, 3), (401, 1), (247116733817548928728159, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_401
   · exact p_247116733817548928728159
theorem p_2596148429267404590822840418172927 : Nat.Prime 2596148429267404590822840418172927 := by
 apply lucas 2596148429267404590822840418172927 5 [(2, 1), (457, 1), (3583, 1), (792750482086696963359934073, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_457
   · exact p_3583
   · exact p_792750482086696963359934073
theorem p_3878969027 : Nat.Prime 3878969027 := by
 apply lucas 3878969027 2 [(2, 1), (43, 2), (73, 1), (14369, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_43
   · exact p_73
   · exact p_14369
theorem p_147400823027 : Nat.Prime 147400823027 := by
 apply lucas 147400823027 2 [(2, 1), (19, 1), (3878969027, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_19
   · exact p_3878969027
theorem p_54163022024563259 : Nat.Prime 54163022024563259 := by
 apply lucas 54163022024563259 2 [(2, 1), (269, 1), (683, 1), (147400823027, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_269
   · exact p_683
   · exact p_147400823027
theorem p_12462261411587711136793 : Nat.Prime 12462261411587711136793 := by
 apply lucas 12462261411587711136793 5 [(2, 3), (3, 1), (9587, 1), (54163022024563259, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_9587
   · exact p_54163022024563259
theorem p_5192296858534827051999375279521791 : Nat.Prime 5192296858534827051999375279521791 := by
 apply lucas 5192296858534827051999375279521791 26 [(2, 1), (3, 1), (5, 1), (7, 1), (139, 1), (1613, 1), (8849, 1), (12462261411587711136793, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_7
   · exact p_139
   · exact p_1613
   · exact p_8849
   · exact p_12462261411587711136793
theorem p_2428753 : Nat.Prime 2428753 := by
 apply lucas 2428753 7 [(2, 4), (3, 1), (50599, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_50599
theorem p_29145037 : Nat.Prime 29145037 := by
 apply lucas 29145037 2 [(2, 2), (3, 1), (2428753, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_2428753
theorem p_321690211169869 : Nat.Prime 321690211169869 := by
 apply lucas 321690211169869 6 [(2, 2), (3, 2), (79, 1), (3881, 1), (29145037, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_79
   · exact p_3881
   · exact p_29145037
theorem p_1687906607867035623787 : Nat.Prime 1687906607867035623787 := by
 apply lucas 1687906607867035623787 2 [(2, 1), (3, 1), (431, 1), (2029, 1), (321690211169869, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_431
   · exact p_2029
   · exact p_321690211169869
theorem p_111401836119224351169943 : Nat.Prime 111401836119224351169943 := by
 apply lucas 111401836119224351169943 10 [(2, 1), (3, 1), (11, 1), (1687906607867035623787, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_11
   · exact p_1687906607867035623787
theorem p_5296266092780164103321430107 : Nat.Prime 5296266092780164103321430107 := by
 apply lucas 5296266092780164103321430107 2 [(2, 1), (11, 1), (2161, 1), (111401836119224351169943, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_11
   · exact p_2161
   · exact p_111401836119224351169943
theorem p_7788445287802241442795742329569279 : Nat.Prime 7788445287802241442795742329569279 := by
 apply lucas 7788445287802241442795742329569279 11 [(2, 1), (257, 1), (2861, 1), (5296266092780164103321430107, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_257
   · exact p_2861
   · exact p_5296266092780164103321430107
theorem p_567334459 : Nat.Prime 567334459 := by
 apply lucas 567334459 2 [(2, 1), (3, 2), (1693, 1), (18617, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_1693
   · exact p_18617
theorem p_105439109205151 : Nat.Prime 105439109205151 := by
 apply lucas 105439109205151 7 [(2, 1), (3, 2), (5, 2), (7, 1), (59, 1), (567334459, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_7
   · exact p_59
   · exact p_567334459
theorem p_57319806000077267348461 : Nat.Prime 57319806000077267348461 := by
 apply lucas 57319806000077267348461 22 [(2, 2), (3, 1), (5, 1), (11, 1), (307, 1), (2683, 1), (105439109205151, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_11
   · exact p_307
   · exact p_2683
   · exact p_105439109205151
theorem p_20728622614931707413682893034094591 : Nat.Prime 20728622614931707413682893034094591 := by
 apply lucas 20728622614931707413682893034094591 11 [(2, 1), (5, 1), (773, 1), (6121, 1), (7643, 1), (57319806000077267348461, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_773
   · exact p_6121
   · exact p_7643
   · exact p_57319806000077267348461
theorem p_5634731 : Nat.Prime 5634731 := by
 apply lucas 5634731 2 [(2, 1), (5, 1), (37, 1), (97, 1), (157, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_37
   · exact p_97
   · exact p_157
theorem p_176416260232169 : Nat.Prime 176416260232169 := by
 apply lucas 176416260232169 3 [(2, 3), (11, 1), (71, 1), (5011, 1), (5634731, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_11
   · exact p_71
   · exact p_5011
   · exact p_5634731
theorem p_240184034488209271079 : Nat.Prime 240184034488209271079 := by
 apply lucas 240184034488209271079 11 [(2, 1), (17, 1), (23, 1), (1741, 1), (176416260232169, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_17
   · exact p_23
   · exact p_1741
   · exact p_176416260232169
theorem p_1011695168404851254425728303559 : Nat.Prime 1011695168404851254425728303559 := by
 apply lucas 1011695168404851254425728303559 6 [(2, 1), (3, 1), (7, 1), (17, 1), (31, 1), (47, 1), (4049, 1), (240184034488209271079, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_17
   · exact p_31
   · exact p_47
   · exact p_4049
   · exact p_240184034488209271079
theorem p_41457244610893994703857494423240703 : Nat.Prime 41457244610893994703857494423240703 := by
 apply lucas 41457244610893994703857494423240703 5 [(2, 1), (7, 1), (2927, 1), (1011695168404851254425728303559, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_2927
   · exact p_1011695168404851254425728303559
theorem p_202318688267 : Nat.Prime 202318688267 := by
 apply lucas 202318688267 5 [(2, 1), (19, 1), (79, 1), (311, 1), (216703, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_19
   · exact p_79
   · exact p_311
   · exact p_216703
theorem p_2832461635739 : Nat.Prime 2832461635739 := by
 apply lucas 2832461635739 2 [(2, 1), (7, 1), (202318688267, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_202318688267
theorem p_34505047646572499 : Nat.Prime 34505047646572499 := by
 apply lucas 34505047646572499 2 [(2, 1), (6091, 1), (2832461635739, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_6091
   · exact p_2832461635739
theorem p_1795558970282042263077427 : Nat.Prime 1795558970282042263077427 := by
 apply lucas 1795558970282042263077427 2 [(2, 1), (3, 1), (1123, 1), (7723, 1), (34505047646572499, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_1123
   · exact p_7723
   · exact p_34505047646572499
theorem p_83076749736556651760677445122916287 : Nat.Prime 83076749736556651760677445122916287 := by
 apply lucas 83076749736556651760677445122916287 3 [(2, 1), (3, 2), (181, 1), (3347, 1), (4243, 1), (1795558970282042263077427, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_181
   · exact p_3347
   · exact p_4243
   · exact p_1795558970282042263077427
theorem p_7455987811 : Nat.Prime 7455987811 := by
 apply lucas 7455987811 3 [(2, 1), (3, 2), (5, 1), (5851, 1), (14159, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_5851
   · exact p_14159
theorem p_29123088389767 : Nat.Prime 29123088389767 := by
 apply lucas 29123088389767 3 [(2, 1), (3, 2), (7, 1), (31, 1), (7455987811, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_31
   · exact p_7455987811
theorem p_27004558447941789353 : Nat.Prime 27004558447941789353 := by
 apply lucas 27004558447941789353 3 [(2, 3), (11, 1), (41, 1), (257, 1), (29123088389767, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_11
   · exact p_41
   · exact p_257
   · exact p_29123088389767
theorem p_31919388085467195015247 : Nat.Prime 31919388085467195015247 := by
 apply lucas 31919388085467195015247 5 [(2, 1), (3, 1), (197, 1), (27004558447941789353, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_197
   · exact p_27004558447941789353
theorem p_127677552341868780060989 : Nat.Prime 127677552341868780060989 := by
 apply lucas 127677552341868780060989 2 [(2, 2), (31919388085467195015247, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_31919388085467195015247
theorem p_35277307712058343930851260701 : Nat.Prime 35277307712058343930851260701 := by
 apply lucas 35277307712058343930851260701 2 [(2, 2), (3, 2), (5, 2), (307, 1), (127677552341868780060989, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_307
   · exact p_127677552341868780060989
theorem p_166148428870713571195332512326877183 : Nat.Prime 166148428870713571195332512326877183 := by
 apply lucas 166148428870713571195332512326877183 5 [(2, 1), (7, 2), (11, 1), (17, 1), (257, 1), (35277307712058343930851260701, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_11
   · exact p_17
   · exact p_257
   · exact p_35277307712058343930851260701
theorem p_3752789 : Nat.Prime 3752789 := by
 apply lucas 3752789 2 [(2, 2), (13, 1), (72169, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_13
   · exact p_72169
theorem p_5808649375559 : Nat.Prime 5808649375559 := by
 apply lucas 5808649375559 7 [(2, 1), (199, 1), (3889, 1), (3752789, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_199
   · exact p_3889
   · exact p_3752789
theorem p_28102245678954443 : Nat.Prime 28102245678954443 := by
 apply lucas 28102245678954443 2 [(2, 1), (41, 1), (59, 1), (5808649375559, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_41
   · exact p_59
   · exact p_5808649375559
theorem p_41703732587568393413 : Nat.Prime 41703732587568393413 := by
 apply lucas 41703732587568393413 2 [(2, 2), (7, 1), (53, 1), (28102245678954443, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_53
   · exact p_28102245678954443
theorem p_9022671606701586928162041929 : Nat.Prime 9022671606701586928162041929 := by
 apply lucas 9022671606701586928162041929 3 [(2, 3), (17, 1), (431, 1), (3691, 1), (41703732587568393413, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_17
   · exact p_431
   · exact p_3691
   · exact p_41703732587568393413
theorem p_332306998307916134316506056218378239 : Nat.Prime 332306998307916134316506056218378239 := by
 apply lucas 332306998307916134316506056218378239 7 [(2, 1), (11, 2), (13, 1), (23, 1), (509, 1), (9022671606701586928162041929, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_11
   · exact p_13
   · exact p_23
   · exact p_509
   · exact p_9022671606701586928162041929
theorem p_51191841818281 : Nat.Prime 51191841818281 := by
 apply lucas 51191841818281 7 [(2, 3), (3, 1), (5, 1), (17, 1), (19, 1), (9397, 1), (140549, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_17
   · exact p_19
   · exact p_9397
   · exact p_140549
theorem p_737674440601429211 : Nat.Prime 737674440601429211 := by
 apply lucas 737674440601429211 2 [(2, 1), (5, 1), (11, 1), (131, 1), (51191841818281, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_11
   · exact p_131
   · exact p_51191841818281
theorem p_13278139930825725799 : Nat.Prime 13278139930825725799 := by
 apply lucas 13278139930825725799 3 [(2, 1), (3, 2), (737674440601429211, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_737674440601429211
theorem p_557681877094680483559 : Nat.Prime 557681877094680483559 := by
 apply lucas 557681877094680483559 6 [(2, 1), (3, 1), (7, 1), (13278139930825725799, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_13278139930825725799
theorem p_664613917116870373080840592972316671 : Nat.Prime 664613917116870373080840592972316671 := by
 apply lucas 664613917116870373080840592972316671 21 [(2, 1), (3, 1), (5, 1), (19, 1), (227, 1), (1039, 1), (1453, 1), (6101, 1), (557681877094680483559, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_19
   · exact p_227
   · exact p_1039
   · exact p_1453
   · exact p_6101
   · exact p_557681877094680483559
theorem p_659451227 : Nat.Prime 659451227 := by
 apply lucas 659451227 2 [(2, 1), (7, 1), (2099, 1), (22441, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_2099
   · exact p_22441
theorem p_12118157519304149 : Nat.Prime 12118157519304149 := by
 apply lucas 12118157519304149 2 [(2, 2), (13, 1), (37, 1), (9551, 1), (659451227, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_13
   · exact p_37
   · exact p_9551
   · exact p_659451227
theorem p_1266880659698132953057 : Nat.Prime 1266880659698132953057 := by
 apply lucas 1266880659698132953057 5 [(2, 5), (3, 3), (11, 2), (12118157519304149, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_11
   · exact p_12118157519304149
theorem p_10708785123226515283704641933 : Nat.Prime 10708785123226515283704641933 := by
 apply lucas 10708785123226515283704641933 2 [(2, 2), (17, 1), (197, 1), (631, 1), (1266880659698132953057, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_17
   · exact p_197
   · exact p_631
   · exact p_1266880659698132953057
theorem p_648245598649393876183776794772223 : Nat.Prime 648245598649393876183776794772223 := by
 apply lucas 648245598649393876183776794772223 3 [(2, 1), (3, 3), (19, 1), (59, 1), (10708785123226515283704641933, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_19
   · exact p_59
   · exact p_10708785123226515283704641933
theorem p_1328903477231257446176742429283057151 : Nat.Prime 1328903477231257446176742429283057151 := by
 apply lucas 1328903477231257446176742429283057151 7 [(2, 1), (5, 2), (41, 1), (648245598649393876183776794772223, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_41
   · exact p_648245598649393876183776794772223
theorem p_6867923 : Nat.Prime 6867923 := by
 apply lucas 6867923 2 [(2, 1), (47, 1), (73063, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_47
   · exact p_73063
theorem p_41207539 : Nat.Prime 41207539 := by
 apply lucas 41207539 2 [(2, 1), (3, 1), (6867923, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_6867923
theorem p_651418995981673 : Nat.Prime 651418995981673 := by
 apply lucas 651418995981673 5 [(2, 3), (3, 2), (29, 1), (67, 1), (113, 1), (41207539, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_29
   · exact p_67
   · exact p_113
   · exact p_41207539
theorem p_127899335738477034655297643713 : Nat.Prime 127899335738477034655297643713 := by
 apply lucas 127899335738477034655297643713 7 [(2, 6), (3, 1), (17, 1), (1699, 1), (4463, 1), (7933, 1), (651418995981673, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_17
   · exact p_1699
   · exact p_4463
   · exact p_7933
   · exact p_651418995981673
theorem p_2658455991569529512046867453516447743 : Nat.Prime 2658455991569529512046867453516447743 := by
 apply lucas 2658455991569529512046867453516447743 5 [(2, 1), (7, 1), (11, 1), (71, 1), (1901, 1), (127899335738477034655297643713, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_11
   · exact p_71
   · exact p_1901
   · exact p_127899335738477034655297643713
theorem p_34123483601 : Nat.Prime 34123483601 := by
 apply lucas 34123483601 3 [(2, 4), (5, 2), (977, 1), (87317, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_977
   · exact p_87317
theorem p_68246967203 : Nat.Prime 68246967203 := by
 apply lucas 68246967203 2 [(2, 1), (34123483601, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_34123483601
theorem p_1241685321291383 : Nat.Prime 1241685321291383 := by
 apply lucas 1241685321291383 5 [(2, 1), (11, 1), (827, 1), (68246967203, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_11
   · exact p_827
   · exact p_68246967203
theorem p_44700671566489789 : Nat.Prime 44700671566489789 := by
 apply lucas 44700671566489789 2 [(2, 2), (3, 2), (1241685321291383, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_1241685321291383
theorem p_985895125326656743412033 : Nat.Prime 985895125326656743412033 := by
 apply lucas 985895125326656743412033 3 [(2, 6), (7, 2), (13, 1), (541, 1), (44700671566489789, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_13
   · exact p_541
   · exact p_44700671566489789
theorem p_12789031565737391275540892077 : Nat.Prime 12789031565737391275540892077 := by
 apply lucas 12789031565737391275540892077 2 [(2, 2), (3, 1), (23, 1), (47, 1), (985895125326656743412033, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_23
   · exact p_47
   · exact p_985895125326656743412033
theorem p_41948023535618643383774126012561 : Nat.Prime 41948023535618643383774126012561 := by
 apply lucas 41948023535618643383774126012561 3 [(2, 4), (5, 1), (41, 1), (12789031565737391275540892077, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_41
   · exact p_12789031565737391275540892077
theorem p_5316911983139663048893370472092106751 : Nat.Prime 5316911983139663048893370472092106751 := by
 apply lucas 5316911983139663048893370472092106751 3 [(2, 1), (3, 1), (5, 3), (13, 2), (41948023535618643383774126012561, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_13
   · exact p_41948023535618643383774126012561
theorem p_12258967513057 : Nat.Prime 12258967513057 := by
 apply lucas 12258967513057 7 [(2, 5), (3, 1), (11, 1), (457, 1), (607, 1), (41849, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_11
   · exact p_457
   · exact p_607
   · exact p_41849
theorem p_90211241099213799373 : Nat.Prime 90211241099213799373 := by
 apply lucas 90211241099213799373 2 [(2, 2), (3, 3), (61, 1), (1117, 1), (12258967513057, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_61
   · exact p_1117
   · exact p_12258967513057
theorem p_3067182197373269178683 : Nat.Prime 3067182197373269178683 := by
 apply lucas 3067182197373269178683 2 [(2, 1), (17, 1), (90211241099213799373, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_17
   · exact p_90211241099213799373
theorem p_57718786682965706592908856941 : Nat.Prime 57718786682965706592908856941 := by
 apply lucas 57718786682965706592908856941 2 [(2, 2), (5, 1), (41, 1), (53, 1), (433, 1), (3067182197373269178683, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_41
   · exact p_53
   · exact p_433
   · exact p_3067182197373269178683
theorem p_10633661706997662066588606387533119487 : Nat.Prime 10633661706997662066588606387533119487 := by
 apply lucas 10633661706997662066588606387533119487 5 [(2, 1), (11, 1), (19, 1), (613, 1), (719, 1), (57718786682965706592908856941, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_11
   · exact p_19
   · exact p_613
   · exact p_719
   · exact p_57718786682965706592908856941
theorem p_77035561 : Nat.Prime 77035561 := by
 apply lucas 77035561 17 [(2, 3), (3, 1), (5, 1), (7, 1), (293, 1), (313, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_7
   · exact p_293
   · exact p_313
theorem p_310024993110841 : Nat.Prime 310024993110841 := by
 apply lucas 310024993110841 17 [(2, 3), (3, 2), (5, 1), (7, 1), (1597, 1), (77035561, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_7
   · exact p_1597
   · exact p_77035561
theorem p_43629197230502432249 : Nat.Prime 43629197230502432249 := by
 apply lucas 43629197230502432249 3 [(2, 3), (7, 2), (359, 1), (310024993110841, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_359
   · exact p_310024993110841
theorem p_75170576334716321623956559 : Nat.Prime 75170576334716321623956559 := by
 apply lucas 75170576334716321623956559 3 [(2, 1), (3, 2), (13, 1), (37, 1), (199, 1), (43629197230502432249, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_13
   · exact p_37
   · exact p_199
   · exact p_43629197230502432249
theorem p_18942985236348513049237052869 : Nat.Prime 18942985236348513049237052869 := by
 apply lucas 18942985236348513049237052869 2 [(2, 2), (3, 2), (7, 1), (75170576334716321623956559, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_75170576334716321623956559
theorem p_21266993824848936200089740665631014911 : Nat.Prime 21266993824848936200089740665631014911 := by
 apply lucas 21266993824848936200089740665631014911 6 [(2, 1), (3, 2), (5, 1), (2689, 1), (4639, 1), (18942985236348513049237052869, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_2689
   · exact p_4639
   · exact p_18942985236348513049237052869
theorem p_984091 : Nat.Prime 984091 := by
 apply lucas 984091 3 [(2, 1), (3, 1), (5, 1), (32803, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_32803
theorem p_4257177667 : Nat.Prime 4257177667 := by
 apply lucas 4257177667 2 [(2, 1), (3, 1), (7, 1), (103, 1), (984091, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_103
   · exact p_984091
theorem p_36140901114940469 : Nat.Prime 36140901114940469 := by
 apply lucas 36140901114940469 2 [(2, 2), (7, 1), (11, 1), (43, 1), (641, 1), (4257177667, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_11
   · exact p_43
   · exact p_641
   · exact p_4257177667
theorem p_18052884272483317685042551 : Nat.Prime 18052884272483317685042551 := by
 apply lucas 18052884272483317685042551 21 [(2, 1), (3, 2), (5, 2), (13, 1), (103, 1), (829, 1), (36140901114940469, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_13
   · exact p_103
   · exact p_829
   · exact p_36140901114940469
theorem p_54738330931439392385994369312611 : Nat.Prime 54738330931439392385994369312611 := by
 apply lucas 54738330931439392385994369312611 2 [(2, 1), (5, 1), (31, 1), (9781, 1), (18052884272483317685042551, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_31
   · exact p_9781
   · exact p_18052884272483317685042551
theorem p_42535295863569882883815100584273379327 : Nat.Prime 42535295863569882883815100584273379327 := by
 apply lucas 42535295863569882883815100584273379327 3 [(2, 1), (3, 1), (67, 1), (1933, 1), (54738330931439392385994369312611, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_67
   · exact p_1933
   · exact p_54738330931439392385994369312611
theorem p_9009744476667689 : Nat.Prime 9009744476667689 := by
 apply lucas 9009744476667689 11 [(2, 3), (13, 1), (19, 1), (8161, 1), (9887, 1), (56509, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_13
   · exact p_19
   · exact p_8161
   · exact p_9887
   · exact p_56509
theorem p_18019488953335379 : Nat.Prime 18019488953335379 := by
 apply lucas 18019488953335379 2 [(2, 1), (9009744476667689, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_9009744476667689
theorem p_381580871783703495857053561 : Nat.Prime 381580871783703495857053561 := by
 apply lucas 381580871783703495857053561 7 [(2, 3), (3, 2), (5, 1), (41, 1), (173, 1), (8293, 1), (18019488953335379, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_41
   · exact p_173
   · exact p_8293
   · exact p_18019488953335379
theorem p_85070591730234615856620279821087012863 : Nat.Prime 85070591730234615856620279821087012863 := by
 apply lucas 85070591730234615856620279821087012863 6 [(2, 1), (3, 1), (7, 1), (43, 1), (149, 1), (331, 1), (2503, 1), (381580871783703495857053561, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_43
   · exact p_149
   · exact p_331
   · exact p_2503
   · exact p_381580871783703495857053561
theorem p_219665063 : Nat.Prime 219665063 := by
 apply lucas 219665063 5 [(2, 1), (521, 1), (210811, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_521
   · exact p_210811
theorem p_439330127 : Nat.Prime 439330127 := by
 apply lucas 439330127 5 [(2, 1), (219665063, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_219665063
theorem p_14013752391047 : Nat.Prime 14013752391047 := by
 apply lucas 14013752391047 5 [(2, 1), (41, 1), (389, 1), (439330127, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_41
   · exact p_389
   · exact p_439330127
theorem p_326063852960978134135477 : Nat.Prime 326063852960978134135477 := by
 apply lucas 326063852960978134135477 6 [(2, 2), (3, 2), (7, 2), (17, 1), (601, 1), (1291, 1), (14013752391047, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_17
   · exact p_601
   · exact p_1291
   · exact p_14013752391047
theorem p_170141183381241069217422965022761418751 : Nat.Prime 170141183381241069217422965022761418751 := by
 apply lucas 170141183381241069217422965022761418751 3 [(2, 1), (3, 1), (5, 5), (7, 2), (311, 1), (337, 1), (5419, 1), (326063852960978134135477, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_7
   · exact p_311
   · exact p_337
   · exact p_5419
   · exact p_326063852960978134135477
theorem p_16310042303 : Nat.Prime 16310042303 := by
 apply lucas 16310042303 5 [(2, 1), (23, 2), (97, 1), (158927, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_23
   · exact p_97
   · exact p_158927
theorem p_1891964907149 : Nat.Prime 1891964907149 := by
 apply lucas 1891964907149 2 [(2, 2), (29, 1), (16310042303, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_29
   · exact p_16310042303
theorem p_79123651350413713836899 : Nat.Prime 79123651350413713836899 := by
 apply lucas 79123651350413713836899 2 [(2, 1), (7, 2), (127, 1), (1061, 1), (3167, 1), (1891964907149, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_127
   · exact p_1061
   · exact p_3167
   · exact p_1891964907149
theorem p_340277174624060585822632242860053757951 : Nat.Prime 340277174624060585822632242860053757951 := by
 apply lucas 340277174624060585822632242860053757951 29 [(2, 1), (5, 2), (53, 1), (241, 1), (811, 1), (2333, 1), (3559, 1), (79123651350413713836899, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_53
   · exact p_241
   · exact p_811
   · exact p_2333
   · exact p_3559
   · exact p_79123651350413713836899
theorem p_19373094901 : Nat.Prime 19373094901 := by
 apply lucas 19373094901 2 [(2, 2), (3, 2), (5, 2), (103, 2), (2029, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_103
   · exact p_2029
theorem p_46030473484777 : Nat.Prime 46030473484777 := by
 apply lucas 46030473484777 5 [(2, 3), (3, 3), (11, 1), (19373094901, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_11
   · exact p_19373094901
theorem p_162988659135618092423 : Nat.Prime 162988659135618092423 := by
 apply lucas 162988659135618092423 5 [(2, 1), (47, 1), (139, 1), (271, 1), (46030473484777, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_47
   · exact p_139
   · exact p_271
   · exact p_46030473484777
theorem p_22875542661530739046270657860037 : Nat.Prime 22875542661530739046270657860037 := by
 apply lucas 22875542661530739046270657860037 5 [(2, 2), (3, 3), (17, 1), (43, 1), (443, 1), (4013, 1), (162988659135618092423, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_17
   · exact p_43
   · exact p_443
   · exact p_4013
   · exact p_162988659135618092423
theorem p_680564733841876926926749144494758658047 : Nat.Prime 680564733841876926926749144494758658047 := by
 apply lucas 680564733841876926926749144494758658047 5 [(2, 1), (2713, 1), (5483, 1), (22875542661530739046270657860037, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_2713
   · exact p_5483
   · exact p_22875542661530739046270657860037
theorem p_7113727 : Nat.Prime 7113727 := by
 apply lucas 7113727 5 [(2, 1), (3, 2), (227, 1), (1741, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_227
   · exact p_1741
theorem p_1949161199 : Nat.Prime 1949161199 := by
 apply lucas 1949161199 13 [(2, 1), (137, 1), (7113727, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_137
   · exact p_7113727
theorem p_237797666279 : Nat.Prime 237797666279 := by
 apply lucas 237797666279 17 [(2, 1), (61, 1), (1949161199, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_61
   · exact p_1949161199
theorem p_44171154739879900297549 : Nat.Prime 44171154739879900297549 := by
 apply lucas 44171154739879900297549 2 [(2, 2), (3, 1), (89, 1), (283, 1), (353, 1), (1741, 1), (237797666279, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_89
   · exact p_283
   · exact p_353
   · exact p_1741
   · exact p_237797666279
theorem p_4013922852026246415275084034863 : Nat.Prime 4013922852026246415275084034863 := by
 apply lucas 4013922852026246415275084034863 5 [(2, 1), (17, 1), (313, 1), (8539, 1), (44171154739879900297549, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_17
   · exact p_313
   · exact p_8539
   · exact p_44171154739879900297549
theorem p_1361129467663946813224932310144314769151 : Nat.Prime 1361129467663946813224932310144314769151 := by
 apply lucas 1361129467663946813224932310144314769151 7 [(2, 1), (5, 2), (7, 2), (61, 1), (2269, 1), (4013922852026246415275084034863, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_7
   · exact p_61
   · exact p_2269
   · exact p_4013922852026246415275084034863
theorem p_1340627 : Nat.Prime 1340627 := by
 apply lucas 1340627 2 [(2, 1), (7, 1), (31, 1), (3089, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_31
   · exact p_3089
theorem p_363844647528983 : Nat.Prime 363844647528983 := by
 apply lucas 363844647528983 5 [(2, 1), (107, 1), (233, 1), (5443, 1), (1340627, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_107
   · exact p_233
   · exact p_5443
   · exact p_1340627
theorem p_9421702426983405016072733 : Nat.Prime 9421702426983405016072733 := by
 apply lucas 9421702426983405016072733 2 [(2, 2), (13, 1), (53, 1), (59, 1), (163, 1), (977, 1), (363844647528983, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_13
   · exact p_53
   · exact p_59
   · exact p_163
   · exact p_977
   · exact p_363844647528983
theorem p_360946557327964421894466321466036829 : Nat.Prime 360946557327964421894466321466036829 := by
 apply lucas 360946557327964421894466321466036829 2 [(2, 2), (7, 1), (37, 1), (5323, 1), (6947, 1), (9421702426983405016072733, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_37
   · exact p_5323
   · exact p_6947
   · exact p_9421702426983405016072733
theorem p_2722258935367507669928064996496849764319 : Nat.Prime 2722258935367507669928064996496849764319 := by
 apply lucas 2722258935367507669928064996496849764319 3 [(2, 1), (3, 2), (419, 1), (360946557327964421894466321466036829, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_419
   · exact p_360946557327964421894466321466036829
theorem p_10816307722873 : Nat.Prime 10816307722873 := by
 apply lucas 10816307722873 5 [(2, 3), (3, 3), (89, 1), (101, 1), (1759, 1), (3167, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_89
   · exact p_101
   · exact p_1759
   · exact p_3167
theorem p_32524139772523858843 : Nat.Prime 32524139772523858843 := by
 apply lucas 32524139772523858843 2 [(2, 1), (3, 2), (89, 1), (1877, 1), (10816307722873, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_89
   · exact p_1877
   · exact p_10816307722873
theorem p_2003487009987469704728801 : Nat.Prime 2003487009987469704728801 := by
 apply lucas 2003487009987469704728801 3 [(2, 5), (5, 2), (7, 1), (11, 1), (32524139772523858843, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_7
   · exact p_11
   · exact p_32524139772523858843
theorem p_498687951655981084204045856911 : Nat.Prime 498687951655981084204045856911 := by
 apply lucas 498687951655981084204045856911 3 [(2, 1), (3, 1), (5, 1), (8297, 1), (2003487009987469704728801, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_8297
   · exact p_2003487009987469704728801
theorem p_5444517870735015415413993718908291366623 : Nat.Prime 5444517870735015415413993718908291366623 := by
 apply lucas 5444517870735015415413993718908291366623 5 [(2, 1), (47, 1), (211, 1), (331, 1), (1663, 1), (498687951655981084204045856911, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_47
   · exact p_211
   · exact p_331
   · exact p_1663
   · exact p_498687951655981084204045856911
theorem p_313460033 : Nat.Prime 313460033 := by
 apply lucas 313460033 3 [(2, 6), (191, 1), (25643, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_191
   · exact p_25643
theorem p_2160363412835671 : Nat.Prime 2160363412835671 := by
 apply lucas 2160363412835671 6 [(2, 1), (3, 1), (5, 1), (7, 1), (37, 1), (887, 1), (313460033, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_7
   · exact p_37
   · exact p_887
   · exact p_313460033
theorem p_2321704398117083397677375999 : Nat.Prime 2321704398117083397677375999 := by
 apply lucas 2321704398117083397677375999 7 [(2, 1), (7, 2), (541, 1), (3923, 1), (5167, 1), (2160363412835671, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_541
   · exact p_3923
   · exact p_5167
   · exact p_2160363412835671
theorem p_2849041271887262736988731052597378489 : Nat.Prime 2849041271887262736988731052597378489 := by
 apply lucas 2849041271887262736988731052597378489 13 [(2, 3), (3, 2), (11, 1), (31, 1), (151, 1), (331, 1), (2321704398117083397677375999, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_11
   · exact p_31
   · exact p_151
   · exact p_331
   · exact p_2321704398117083397677375999
theorem p_10889035741153118180770930083027180584959 : Nat.Prime 10889035741153118180770930083027180584959 := by
 apply lucas 10889035741153118180770930083027180584959 23 [(2, 1), (3, 1), (7, 2), (13, 1), (2849041271887262736988731052597378489, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_13
   · exact p_2849041271887262736988731052597378489
theorem p_7892849 : Nat.Prime 7892849 := by
 apply lucas 7892849 3 [(2, 4), (31, 1), (15913, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_31
   · exact p_15913
theorem p_94714189 : Nat.Prime 94714189 := by
 apply lucas 94714189 2 [(2, 2), (3, 1), (7892849, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7892849
theorem p_1136570269 : Nat.Prime 1136570269 := by
 apply lucas 1136570269 2 [(2, 2), (3, 1), (94714189, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_94714189
theorem p_1342681961314869467 : Nat.Prime 1342681961314869467 := by
 apply lucas 1342681961314869467 2 [(2, 1), (191, 1), (733, 1), (4219, 1), (1136570269, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_191
   · exact p_733
   · exact p_4219
   · exact p_1136570269
theorem p_15680852326433877047204119 : Nat.Prime 15680852326433877047204119 := by
 apply lucas 15680852326433877047204119 3 [(2, 1), (3, 1), (31, 1), (37, 1), (1697, 1), (1342681961314869467, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_31
   · exact p_37
   · exact p_1697
   · exact p_1342681961314869467
theorem p_49739663579448257993731465469 : Nat.Prime 49739663579448257993731465469 := by
 apply lucas 49739663579448257993731465469 3 [(2, 2), (13, 1), (61, 1), (15680852326433877047204119, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_13
   · exact p_61
   · exact p_15680852326433877047204119
theorem p_21778071482939752176646153530564440748029 : Nat.Prime 21778071482939752176646153530564440748029 := by
 apply lucas 21778071482939752176646153530564440748029 2 [(2, 2), (31, 1), (131, 1), (2801, 1), (9623, 1), (49739663579448257993731465469, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_31
   · exact p_131
   · exact p_2801
   · exact p_9623
   · exact p_49739663579448257993731465469
theorem p_310318121 : Nat.Prime 310318121 := by
 apply lucas 310318121 3 [(2, 3), (5, 1), (7, 1), (499, 1), (2221, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_7
   · exact p_499
   · exact p_2221
theorem p_21555317320903 : Nat.Prime 21555317320903 := by
 apply lucas 21555317320903 3 [(2, 1), (3, 2), (17, 1), (227, 1), (310318121, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_17
   · exact p_227
   · exact p_310318121
theorem p_13886094623759466230676731 : Nat.Prime 13886094623759466230676731 := by
 apply lucas 13886094623759466230676731 2 [(2, 1), (5, 1), (11, 1), (19, 1), (29, 1), (37, 1), (83, 1), (3461, 1), (21555317320903, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_11
   · exact p_19
   · exact p_29
   · exact p_37
   · exact p_83
   · exact p_3461
   · exact p_21555317320903
theorem p_4913761215752772239319729385123 : Nat.Prime 4913761215752772239319729385123 := by
 apply lucas 4913761215752772239319729385123 2 [(2, 1), (3, 3), (6553, 1), (13886094623759466230676731, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_6553
   · exact p_13886094623759466230676731
theorem p_28393835049464723196396782510335067137 : Nat.Prime 28393835049464723196396782510335067137 := by
 apply lucas 28393835049464723196396782510335067137 5 [(2, 10), (3, 3), (11, 1), (19, 1), (4913761215752772239319729385123, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_11
   · exact p_19
   · exact p_4913761215752772239319729385123
theorem p_43556142965878885383272664370853992988159 : Nat.Prime 43556142965878885383272664370853992988159 := by
 apply lucas 43556142965878885383272664370853992988159 23 [(2, 1), (13, 1), (59, 1), (28393835049464723196396782510335067137, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_13
   · exact p_59
   · exact p_28393835049464723196396782510335067137
theorem p_768742004581 : Nat.Prime 768742004581 := by
 apply lucas 768742004581 7 [(2, 2), (3, 1), (5, 1), (11, 1), (31, 1), (379, 1), (99137, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_11
   · exact p_31
   · exact p_379
   · exact p_99137
theorem p_359522185734423757 : Nat.Prime 359522185734423757 := by
 apply lucas 359522185734423757 6 [(2, 2), (3, 2), (11, 1), (1181, 1), (768742004581, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_11
   · exact p_1181
   · exact p_768742004581
theorem p_320057435406356061194111 : Nat.Prime 320057435406356061194111 := by
 apply lucas 320057435406356061194111 7 [(2, 1), (5, 1), (11, 1), (8093, 1), (359522185734423757, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_11
   · exact p_8093
   · exact p_359522185734423757
theorem p_23315544054482226345868598129 : Nat.Prime 23315544054482226345868598129 := by
 apply lucas 23315544054482226345868598129 3 [(2, 4), (29, 1), (157, 1), (320057435406356061194111, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_29
   · exact p_157
   · exact p_320057435406356061194111
theorem p_322480557910722701254411028431861545673 : Nat.Prime 322480557910722701254411028431861545673 := by
 apply lucas 322480557910722701254411028431861545673 5 [(2, 3), (3, 2), (229, 1), (397, 1), (2113, 1), (23315544054482226345868598129, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_229
   · exact p_397
   · exact p_2113
   · exact p_23315544054482226345868598129
theorem p_87069750635895129338690977676602617331711 : Nat.Prime 87069750635895129338690977676602617331711 := by
 apply lucas 87069750635895129338690977676602617331711 11 [(2, 1), (3, 3), (5, 1), (322480557910722701254411028431861545673, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_322480557910722701254411028431861545673
theorem p_56964473 : Nat.Prime 56964473 := by
 apply lucas 56964473 3 [(2, 3), (67, 1), (106277, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_67
   · exact p_106277
theorem p_25292226013 : Nat.Prime 25292226013 := by
 apply lucas 25292226013 2 [(2, 2), (3, 1), (37, 1), (56964473, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_37
   · exact p_56964473
theorem p_6373640955277 : Nat.Prime 6373640955277 := by
 apply lucas 6373640955277 2 [(2, 2), (3, 2), (7, 1), (25292226013, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_25292226013
theorem p_2103301515241411 : Nat.Prime 2103301515241411 := by
 apply lucas 2103301515241411 2 [(2, 1), (3, 1), (5, 1), (11, 1), (6373640955277, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_11
   · exact p_6373640955277
theorem p_456041561584927740800293 : Nat.Prime 456041561584927740800293 := by
 apply lucas 456041561584927740800293 2 [(2, 2), (3, 4), (97, 1), (6899, 1), (2103301515241411, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_97
   · exact p_6899
   · exact p_2103301515241411
theorem p_15505413093887543187209963 : Nat.Prime 15505413093887543187209963 := by
 apply lucas 15505413093887543187209963 2 [(2, 1), (17, 1), (456041561584927740800293, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_17
   · exact p_456041561584927740800293
theorem p_24425113873121693472817690627104359 : Nat.Prime 24425113873121693472817690627104359 := by
 apply lucas 24425113873121693472817690627104359 11 [(2, 1), (19, 1), (67, 1), (103, 1), (6007, 1), (15505413093887543187209963, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_19
   · exact p_67
   · exact p_103
   · exact p_6007
   · exact p_15505413093887543187209963
theorem p_48850227746243386945635381254208719 : Nat.Prime 48850227746243386945635381254208719 := by
 apply lucas 48850227746243386945635381254208719 11 [(2, 1), (24425113873121693472817690627104359, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_24425113873121693472817690627104359
theorem p_174224239556521547054834695972372887896063 : Nat.Prime 174224239556521547054834695972372887896063 := by
 apply lucas 174224239556521547054834695972372887896063 5 [(2, 1), (13, 1), (17, 1), (8069, 1), (48850227746243386945635381254208719, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_13
   · exact p_17
   · exact p_8069
   · exact p_48850227746243386945635381254208719
theorem p_81454779281 : Nat.Prime 81454779281 := by
 apply lucas 81454779281 3 [(2, 4), (5, 1), (7, 1), (4283, 1), (33961, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_7
   · exact p_4283
   · exact p_33961
theorem p_11403669099341 : Nat.Prime 11403669099341 := by
 apply lucas 11403669099341 2 [(2, 2), (5, 1), (7, 1), (81454779281, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_7
   · exact p_81454779281
theorem p_42991832504515571 : Nat.Prime 42991832504515571 := by
 apply lucas 42991832504515571 6 [(2, 1), (5, 1), (13, 1), (29, 1), (11403669099341, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_13
   · exact p_29
   · exact p_11403669099341
theorem p_16766814676761072691 : Nat.Prime 16766814676761072691 := by
 apply lucas 16766814676761072691 3 [(2, 1), (3, 1), (5, 1), (13, 1), (42991832504515571, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_13
   · exact p_42991832504515571
theorem p_8349873709027014200119 : Nat.Prime 8349873709027014200119 := by
 apply lucas 8349873709027014200119 6 [(2, 1), (3, 1), (83, 1), (16766814676761072691, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_83
   · exact p_16766814676761072691
theorem p_3012818131438545317715337819 : Nat.Prime 3012818131438545317715337819 := by
 apply lucas 3012818131438545317715337819 2 [(2, 1), (3, 1), (7, 1), (11, 2), (71, 1), (8349873709027014200119, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_11
   · exact p_71
   · exact p_8349873709027014200119
theorem p_88878134877437086872602465660501 : Nat.Prime 88878134877437086872602465660501 := by
 apply lucas 88878134877437086872602465660501 2 [(2, 2), (5, 3), (59, 1), (3012818131438545317715337819, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_59
   · exact p_3012818131438545317715337819
theorem p_730222756153023105745301857866676217 : Nat.Prime 730222756153023105745301857866676217 := by
 apply lucas 730222756153023105745301857866676217 5 [(2, 3), (13, 1), (79, 1), (88878134877437086872602465660501, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_13
   · exact p_79
   · exact p_88878134877437086872602465660501
theorem p_345726884791673401507536145814409321643519 : Nat.Prime 345726884791673401507536145814409321643519 := by
 apply lucas 345726884791673401507536145814409321643519 3 [(2, 1), (3, 2), (29, 1), (907, 1), (730222756153023105745301857866676217, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_29
   · exact p_907
   · exact p_730222756153023105745301857866676217
theorem p_6921511 : Nat.Prime 6921511 := by
 apply lucas 6921511 6 [(2, 1), (3, 1), (5, 1), (19, 1), (12143, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_19
   · exact p_12143
theorem p_83058133 : Nat.Prime 83058133 := by
 apply lucas 83058133 2 [(2, 2), (3, 1), (6921511, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_6921511
theorem p_937892437837 : Nat.Prime 937892437837 := by
 apply lucas 937892437837 2 [(2, 2), (3, 1), (941, 1), (83058133, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_941
   · exact p_83058133
theorem p_1926371042201176433 : Nat.Prime 1926371042201176433 := by
 apply lucas 1926371042201176433 3 [(2, 4), (31, 1), (41, 1), (101, 1), (937892437837, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_31
   · exact p_41
   · exact p_101
   · exact p_937892437837
theorem p_18151331316434779401117017 : Nat.Prime 18151331316434779401117017 := by
 apply lucas 18151331316434779401117017 3 [(2, 3), (53, 1), (71, 1), (313, 1), (1926371042201176433, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_53
   · exact p_71
   · exact p_313
   · exact p_1926371042201176433
theorem p_44470761725265209532736691651 : Nat.Prime 44470761725265209532736691651 := by
 apply lucas 44470761725265209532736691651 2 [(2, 1), (5, 2), (7, 2), (18151331316434779401117017, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_7
   · exact p_18151331316434779401117017
theorem p_2037714047886690224248765303139259909629 : Nat.Prime 2037714047886690224248765303139259909629 := by
 apply lucas 2037714047886690224248765303139259909629 3 [(2, 2), (23, 1), (313, 1), (617, 1), (2579, 1), (44470761725265209532736691651, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_23
   · exact p_313
   · exact p_617
   · exact p_2579
   · exact p_44470761725265209532736691651
theorem p_696898204377248056693077733673626889093119 : Nat.Prime 696898204377248056693077733673626889093119 := by
 apply lucas 696898204377248056693077733673626889093119 3 [(2, 1), (3, 2), (19, 1), (2037714047886690224248765303139259909629, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_19
   · exact p_2037714047886690224248765303139259909629
theorem p_21316741 : Nat.Prime 21316741 := by
 apply lucas 21316741 2 [(2, 2), (3, 1), (5, 1), (29, 1), (12251, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_29
   · exact p_12251
theorem p_61678455278149 : Nat.Prime 61678455278149 := by
 apply lucas 61678455278149 2 [(2, 2), (3, 3), (73, 1), (367, 1), (21316741, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_73
   · exact p_367
   · exact p_21316741
theorem p_1833700475419369771 : Nat.Prime 1833700475419369771 := by
 apply lucas 1833700475419369771 3 [(2, 1), (3, 1), (5, 1), (991, 1), (61678455278149, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_991
   · exact p_61678455278149
theorem p_40341410459226134963 : Nat.Prime 40341410459226134963 := by
 apply lucas 40341410459226134963 2 [(2, 1), (11, 1), (1833700475419369771, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_11
   · exact p_1833700475419369771
theorem p_29502076882936664759791531 : Nat.Prime 29502076882936664759791531 := by
 apply lucas 29502076882936664759791531 2 [(2, 1), (3, 1), (5, 1), (19, 1), (1283, 1), (40341410459226134963, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_19
   · exact p_1283
   · exact p_40341410459226134963
theorem p_5346656968183079313917305194400351 : Nat.Prime 5346656968183079313917305194400351 := by
 apply lucas 5346656968183079313917305194400351 3 [(2, 1), (3, 2), (5, 2), (521, 1), (773, 1), (29502076882936664759791531, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_521
   · exact p_773
   · exact p_29502076882936664759791531
theorem p_1392435445440480192492128893609695976095743 : Nat.Prime 1392435445440480192492128893609695976095743 := by
 apply lucas 1392435445440480192492128893609695976095743 7 [(2, 1), (47, 1), (487, 1), (5689, 1), (5346656968183079313917305194400351, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_47
   · exact p_487
   · exact p_5689
   · exact p_5346656968183079313917305194400351
theorem p_10212511 : Nat.Prime 10212511 := by
 apply lucas 10212511 6 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (4421, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_7
   · exact p_11
   · exact p_4421
theorem p_212291326486159 : Nat.Prime 212291326486159 := by
 apply lucas 212291326486159 3 [(2, 1), (3, 1), (1301, 1), (2663, 1), (10212511, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_1301
   · exact p_2663
   · exact p_10212511
theorem p_921514190011118987201 : Nat.Prime 921514190011118987201 := by
 apply lucas 921514190011118987201 3 [(2, 6), (5, 2), (2713, 1), (212291326486159, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_2713
   · exact p_212291326486159
theorem p_54173976202373663019572389 : Nat.Prime 54173976202373663019572389 := by
 apply lucas 54173976202373663019572389 2 [(2, 2), (3, 2), (23, 1), (71, 1), (921514190011118987201, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_23
   · exact p_71
   · exact p_921514190011118987201
theorem p_18863894508221474593604677456264430753 : Nat.Prime 18863894508221474593604677456264430753 := by
 apply lucas 18863894508221474593604677456264430753 3 [(2, 5), (7, 2), (29, 1), (59, 1), (107, 1), (1213, 1), (54173976202373663019572389, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_29
   · exact p_59
   · exact p_107
   · exact p_1213
   · exact p_54173976202373663019572389
theorem p_2787593147057920186595337606422019990093823 : Nat.Prime 2787593147057920186595337606422019990093823 := by
 apply lucas 2787593147057920186595337606422019990093823 3 [(2, 1), (3, 1), (11, 1), (2239, 1), (18863894508221474593604677456264430753, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_11
   · exact p_2239
   · exact p_18863894508221474593604677456264430753
theorem p_386950051 : Nat.Prime 386950051 := by
 apply lucas 386950051 3 [(2, 1), (3, 2), (5, 2), (157, 1), (5477, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_157
   · exact p_5477
theorem p_43338405713 : Nat.Prime 43338405713 := by
 apply lucas 43338405713 3 [(2, 4), (7, 1), (386950051, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_386950051
theorem p_9870841962004307 : Nat.Prime 9870841962004307 := by
 apply lucas 9870841962004307 2 [(2, 1), (47, 1), (2423, 1), (43338405713, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_47
   · exact p_2423
   · exact p_43338405713
theorem p_1366677294691268329993 : Nat.Prime 1366677294691268329993 := by
 apply lucas 1366677294691268329993 5 [(2, 3), (3, 3), (641, 1), (9870841962004307, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_641
   · exact p_9870841962004307
theorem p_4068146914076650597577737841248308457 : Nat.Prime 4068146914076650597577737841248308457 := by
 apply lucas 4068146914076650597577737841248308457 5 [(2, 3), (3, 1), (601, 1), (5659, 1), (5879, 1), (6203, 1), (1366677294691268329993, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_601
   · exact p_5659
   · exact p_5879
   · exact p_6203
   · exact p_1366677294691268329993
theorem p_5575175665808689504848020513587379331661823 : Nat.Prime 5575175665808689504848020513587379331661823 := by
 apply lucas 5575175665808689504848020513587379331661823 5 [(2, 1), (7, 1), (11, 2), (809, 1), (4068146914076650597577737841248308457, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_11
   · exact p_809
   · exact p_4068146914076650597577737841248308457
theorem p_1987481 : Nat.Prime 1987481 := by
 apply lucas 1987481 3 [(2, 3), (5, 1), (11, 1), (4517, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_11
   · exact p_4517
theorem p_489110566329832921 : Nat.Prime 489110566329832921 := by
 apply lucas 489110566329832921 14 [(2, 3), (3, 1), (5, 1), (11, 2), (19, 1), (337, 1), (2647, 1), (1987481, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_11
   · exact p_19
   · exact p_337
   · exact p_2647
   · exact p_1987481
theorem p_2196834790082146294068317047 : Nat.Prime 2196834790082146294068317047 := by
 apply lucas 2196834790082146294068317047 5 [(2, 1), (3, 1), (31, 2), (37, 2), (569, 1), (489110566329832921, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_31
   · exact p_37
   · exact p_569
   · exact p_489110566329832921
theorem p_74854948637259052824083835059479 : Nat.Prime 74854948637259052824083835059479 := by
 apply lucas 74854948637259052824083835059479 13 [(2, 1), (3, 3), (631, 1), (2196834790082146294068317047, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_631
   · exact p_2196834790082146294068317047
theorem p_28590480842752772656799982790176212602901 : Nat.Prime 28590480842752772656799982790176212602901 := by
 apply lucas 28590480842752772656799982790176212602901 2 [(2, 2), (5, 2), (521, 1), (7331, 1), (74854948637259052824083835059479, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_521
   · exact p_7331
   · exact p_74854948637259052824083835059479
theorem p_11150287528673581336151993288168722915131391 : Nat.Prime 11150287528673581336151993288168722915131391 := by
 apply lucas 11150287528673581336151993288168722915131391 6 [(2, 1), (3, 1), (5, 1), (13, 1), (28590480842752772656799982790176212602901, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_13
   · exact p_28590480842752772656799982790176212602901
theorem p_10498711 : Nat.Prime 10498711 := by
 apply lucas 10498711 6 [(2, 1), (3, 1), (5, 1), (61, 1), (5737, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_61
   · exact p_5737
theorem p_26960689849 : Nat.Prime 26960689849 := by
 apply lucas 26960689849 13 [(2, 3), (3, 1), (107, 1), (10498711, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_107
   · exact p_10498711
theorem p_593135176679 : Nat.Prime 593135176679 := by
 apply lucas 593135176679 11 [(2, 1), (11, 1), (26960689849, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_11
   · exact p_26960689849
theorem p_17911607574765657653 : Nat.Prime 17911607574765657653 := by
 apply lucas 17911607574765657653 2 [(2, 2), (17, 2), (151, 1), (173, 1), (593135176679, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_17
   · exact p_151
   · exact p_173
   · exact p_593135176679
theorem p_358232151495313153061 : Nat.Prime 358232151495313153061 := by
 apply lucas 358232151495313153061 2 [(2, 2), (5, 1), (17911607574765657653, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_17911607574765657653
theorem p_131731694555918471048272061249 : Nat.Prime 131731694555918471048272061249 := by
 apply lucas 131731694555918471048272061249 3 [(2, 6), (977, 1), (5881, 1), (358232151495313153061, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_977
   · exact p_5881
   · exact p_358232151495313153061
theorem p_22300745198530623141535717691684009541631999 : Nat.Prime 22300745198530623141535717691684009541631999 := by
 apply lucas 22300745198530623141535717691684009541631999 3 [(2, 1), (3, 1), (13, 1), (307, 1), (379, 1), (2857, 1), (6529, 1), (131731694555918471048272061249, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_13
   · exact p_307
   · exact p_379
   · exact p_2857
   · exact p_6529
   · exact p_131731694555918471048272061249
theorem p_727847 : Nat.Prime 727847 := by
 apply lucas 727847 5 [(2, 1), (7, 3), (1061, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_1061
theorem p_12443272313 : Nat.Prime 12443272313 := by
 apply lucas 12443272313 3 [(2, 3), (2137, 1), (727847, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_2137
   · exact p_727847
theorem p_74659633879 : Nat.Prime 74659633879 := by
 apply lucas 74659633879 15 [(2, 1), (3, 1), (12443272313, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_12443272313
theorem p_184852817806235980853 : Nat.Prime 184852817806235980853 := by
 apply lucas 184852817806235980853 2 [(2, 2), (11, 1), (17, 1), (353, 1), (9377, 1), (74659633879, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_11
   · exact p_17
   · exact p_353
   · exact p_9377
   · exact p_74659633879
theorem p_7763818347861911195827 : Nat.Prime 7763818347861911195827 := by
 apply lucas 7763818347861911195827 2 [(2, 1), (3, 1), (7, 1), (184852817806235980853, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_184852817806235980853
theorem p_383715131999517635896992522062747 : Nat.Prime 383715131999517635896992522062747 := by
 apply lucas 383715131999517635896992522062747 2 [(2, 1), (13, 1), (127, 1), (1601, 1), (9349, 1), (7763818347861911195827, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_13
   · exact p_127
   · exact p_1601
   · exact p_9349
   · exact p_7763818347861911195827
theorem p_44601490064754227529801839753260559287451647 : Nat.Prime 44601490064754227529801839753260559287451647 := by
 apply lucas 44601490064754227529801839753260559287451647 5 [(2, 1), (3, 1), (1151, 1), (2731, 1), (6163, 1), (383715131999517635896992522062747, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_1151
   · exact p_2731
   · exact p_6163
   · exact p_383715131999517635896992522062747
theorem p_38267077 : Nat.Prime 38267077 := by
 apply lucas 38267077 2 [(2, 2), (3, 1), (43, 1), (74161, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_43
   · exact p_74161
theorem p_229602463 : Nat.Prime 229602463 := by
 apply lucas 229602463 5 [(2, 1), (3, 1), (38267077, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_38267077
theorem p_153833650211 : Nat.Prime 153833650211 := by
 apply lucas 153833650211 2 [(2, 1), (5, 1), (67, 1), (229602463, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_67
   · exact p_229602463
theorem p_15194808577977307643895453697 : Nat.Prime 15194808577977307643895453697 := by
 apply lucas 15194808577977307643895453697 5 [(2, 11), (3, 1), (23, 1), (127, 1), (401, 1), (2063, 1), (6653, 1), (153833650211, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_23
   · exact p_127
   · exact p_401
   · exact p_2063
   · exact p_6653
   · exact p_153833650211
theorem p_1294871197398070202797482773150947 : Nat.Prime 1294871197398070202797482773150947 := by
 apply lucas 1294871197398070202797482773150947 2 [(2, 1), (3, 1), (7, 1), (2029, 1), (15194808577977307643895453697, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_2029
   · exact p_15194808577977307643895453697
theorem p_86414026473300106051318433779838703129067519 : Nat.Prime 86414026473300106051318433779838703129067519 := by
 apply lucas 86414026473300106051318433779838703129067519 3 [(2, 1), (3, 1), (103, 1), (107, 1), (331, 1), (3049, 1), (1294871197398070202797482773150947, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_103
   · exact p_107
   · exact p_331
   · exact p_3049
   · exact p_1294871197398070202797482773150947
theorem p_40536427 : Nat.Prime 40536427 := by
 apply lucas 40536427 7 [(2, 1), (3, 1), (7, 3), (19697, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_19697
theorem p_3161841307 : Nat.Prime 3161841307 := by
 apply lucas 3161841307 2 [(2, 1), (3, 1), (13, 1), (40536427, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_13
   · exact p_40536427
theorem p_279405592616977 : Nat.Prime 279405592616977 := by
 apply lucas 279405592616977 5 [(2, 4), (3, 1), (7, 1), (263, 1), (3161841307, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_263
   · exact p_3161841307
theorem p_1010342916749063978989 : Nat.Prime 1010342916749063978989 := by
 apply lucas 1010342916749063978989 2 [(2, 2), (3, 1), (541, 1), (557, 1), (279405592616977, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_541
   · exact p_557
   · exact p_279405592616977
theorem p_48496460003955070991473 : Nat.Prime 48496460003955070991473 := by
 apply lucas 48496460003955070991473 5 [(2, 4), (3, 1), (1010342916749063978989, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_1010342916749063978989
theorem p_21387222566035209444404893117051 : Nat.Prime 21387222566035209444404893117051 := by
 apply lucas 21387222566035209444404893117051 10 [(2, 1), (3, 3), (5, 2), (43, 1), (71, 1), (107, 1), (48496460003955070991473, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_43
   · exact p_71
   · exact p_107
   · exact p_48496460003955070991473
theorem p_508288731504392787655726689819834067 : Nat.Prime 508288731504392787655726689819834067 := by
 apply lucas 508288731504392787655726689819834067 2 [(2, 1), (3, 1), (17, 1), (233, 1), (21387222566035209444404893117051, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_17
   · exact p_233
   · exact p_21387222566035209444404893117051
theorem p_105724056152913699832391151482525485937 : Nat.Prime 105724056152913699832391151482525485937 := by
 apply lucas 105724056152913699832391151482525485937 3 [(2, 4), (13, 1), (508288731504392787655726689819834067, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_13
   · exact p_508288731504392787655726689819834067
theorem p_1221958641015376542662776928835029566459847 : Nat.Prime 1221958641015376542662776928835029566459847 := by
 apply lucas 1221958641015376542662776928835029566459847 5 [(2, 1), (5779, 1), (105724056152913699832391151482525485937, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5779
   · exact p_105724056152913699832391151482525485937
theorem p_178405961588244975228765431609914316703137663 : Nat.Prime 178405961588244975228765431609914316703137663 := by
 apply lucas 178405961588244975228765431609914316703137663 5 [(2, 1), (73, 1), (1221958641015376542662776928835029566459847, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_73
   · exact p_1221958641015376542662776928835029566459847
theorem p_1885568965747 : Nat.Prime 1885568965747 := by
 apply lucas 1885568965747 2 [(2, 1), (3, 1), (1567, 1), (7433, 1), (26981, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_1567
   · exact p_7433
   · exact p_26981
theorem p_158365166295159037 : Nat.Prime 158365166295159037 := by
 apply lucas 158365166295159037 5 [(2, 2), (3, 2), (2333, 1), (1885568965747, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_2333
   · exact p_1885568965747
theorem p_61241836082198451202891345374841 : Nat.Prime 61241836082198451202891345374841 := by
 apply lucas 61241836082198451202891345374841 7 [(2, 3), (3, 1), (5, 1), (23, 1), (199, 1), (353, 1), (761, 1), (2621, 1), (158365166295159037, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_23
   · exact p_199
   · exact p_353
   · exact p_761
   · exact p_2621
   · exact p_158365166295159037
theorem p_717141900522543863585857654339388111 : Nat.Prime 717141900522543863585857654339388111 := by
 apply lucas 717141900522543863585857654339388111 11 [(2, 1), (5, 1), (1171, 1), (61241836082198451202891345374841, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_1171
   · exact p_61241836082198451202891345374841
theorem p_356811923093413220528009527939400774159695871 : Nat.Prime 356811923093413220528009527939400774159695871 := by
 apply lucas 356811923093413220528009527939400774159695871 19 [(2, 1), (5, 1), (47, 1), (131, 1), (8081, 1), (717141900522543863585857654339388111, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_47
   · exact p_131
   · exact p_8081
   · exact p_717141900522543863585857654339388111
theorem p_2667439 : Nat.Prime 2667439 := by
 apply lucas 2667439 6 [(2, 1), (3, 3), (47, 1), (1051, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_47
   · exact p_1051
theorem p_1692922170619 : Nat.Prime 1692922170619 := by
 apply lucas 1692922170619 2 [(2, 1), (3, 3), (7, 1), (23, 1), (73, 1), (2667439, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_23
   · exact p_73
   · exact p_2667439
theorem p_174753536582496116669 : Nat.Prime 174753536582496116669 := by
 apply lucas 174753536582496116669 2 [(2, 2), (17, 1), (43, 2), (821, 1), (1692922170619, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_17
   · exact p_43
   · exact p_821
   · exact p_1692922170619
theorem p_22881873189107846479891587418613011 : Nat.Prime 22881873189107846479891587418613011 := by
 apply lucas 22881873189107846479891587418613011 2 [(2, 1), (3, 1), (5, 1), (23, 1), (193, 1), (557, 1), (787, 1), (2243, 1), (174753536582496116669, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_23
   · exact p_193
   · exact p_557
   · exact p_787
   · exact p_2243
   · exact p_174753536582496116669
theorem p_691301323082966376088005571191843298620735487 : Nat.Prime 691301323082966376088005571191843298620735487 := by
 apply lucas 691301323082966376088005571191843298620735487 5 [(2, 1), (3, 1), (13, 1), (19, 1), (3001, 1), (6793, 1), (22881873189107846479891587418613011, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_13
   · exact p_19
   · exact p_3001
   · exact p_6793
   · exact p_22881873189107846479891587418613011
theorem p_14482417 : Nat.Prime 14482417 := by
 apply lucas 14482417 5 [(2, 4), (3, 1), (13, 1), (23209, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_13
   · exact p_23209
theorem p_4682310240271 : Nat.Prime 4682310240271 := by
 apply lucas 4682310240271 6 [(2, 1), (3, 1), (5, 1), (13, 1), (829, 1), (14482417, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_13
   · exact p_829
   · exact p_14482417
theorem p_3558555782605961 : Nat.Prime 3558555782605961 := by
 apply lucas 3558555782605961 13 [(2, 3), (5, 1), (19, 1), (4682310240271, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_19
   · exact p_4682310240271
theorem p_3167114646519305291 : Nat.Prime 3167114646519305291 := by
 apply lucas 3167114646519305291 2 [(2, 1), (5, 1), (89, 1), (3558555782605961, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_89
   · exact p_3558555782605961
theorem p_23326850853677327877571613 : Nat.Prime 23326850853677327877571613 := by
 apply lucas 23326850853677327877571613 2 [(2, 2), (13, 1), (139, 1), (1019, 1), (3167114646519305291, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_13
   · exact p_139
   · exact p_1019
   · exact p_3167114646519305291
theorem p_4193701246474110005829824585141 : Nat.Prime 4193701246474110005829824585141 := by
 apply lucas 4193701246474110005829824585141 3 [(2, 2), (5, 1), (89, 1), (101, 1), (23326850853677327877571613, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_89
   · exact p_101
   · exact p_23326850853677327877571613
theorem p_172974684884652562378118728765048739147 : Nat.Prime 172974684884652562378118728765048739147 := by
 apply lucas 172974684884652562378118728765048739147 2 [(2, 1), (31, 1), (509, 1), (1307, 1), (4193701246474110005829824585141, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_31
   · exact p_509
   · exact p_1307
   · exact p_4193701246474110005829824585141
theorem p_1427247682072135914778958986073797566157291519 : Nat.Prime 1427247682072135914778958986073797566157291519 := by
 apply lucas 1427247682072135914778958986073797566157291519 3 [(2, 1), (3, 1), (7, 1), (71, 1), (2767, 1), (172974684884652562378118728765048739147, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_71
   · exact p_2767
   · exact p_172974684884652562378118728765048739147
theorem p_17185849 : Nat.Prime 17185849 := by
 apply lucas 17185849 11 [(2, 3), (3, 1), (157, 1), (4561, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_157
   · exact p_4561
theorem p_6152533943 : Nat.Prime 6152533943 := by
 apply lucas 6152533943 5 [(2, 1), (179, 1), (17185849, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_179
   · exact p_17185849
theorem p_98317147867239193 : Nat.Prime 98317147867239193 := by
 apply lucas 98317147867239193 5 [(2, 3), (3, 1), (811, 1), (821, 1), (6152533943, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_811
   · exact p_821
   · exact p_6152533943
theorem p_1044718013237283664819 : Nat.Prime 1044718013237283664819 := by
 apply lucas 1044718013237283664819 7 [(2, 1), (3, 1), (7, 1), (11, 1), (23, 1), (98317147867239193, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_11
   · exact p_23
   · exact p_98317147867239193
theorem p_373371770750872808969662411 : Nat.Prime 373371770750872808969662411 := by
 apply lucas 373371770750872808969662411 3 [(2, 1), (3, 2), (5, 1), (11, 1), (19, 2), (1044718013237283664819, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_11
   · exact p_19
   · exact p_1044718013237283664819
theorem p_2665874443161231856043389614541 : Nat.Prime 2665874443161231856043389614541 := by
 apply lucas 2665874443161231856043389614541 2 [(2, 2), (3, 1), (5, 1), (7, 1), (17, 1), (373371770750872808969662411, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_7
   · exact p_17
   · exact p_373371770750872808969662411
theorem p_166598306607442498080808447466965697687257 : Nat.Prime 166598306607442498080808447466965697687257 := by
 apply lucas 166598306607442498080808447466965697687257 5 [(2, 3), (3, 1), (653, 1), (1699, 1), (2347, 1), (2665874443161231856043389614541, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_653
   · exact p_1699
   · exact p_2347
   · exact p_2665874443161231856043389614541
theorem p_2854495385411919762116571938898990264173461439 : Nat.Prime 2854495385411919762116571938898990264173461439 := by
 apply lucas 2854495385411919762116571938898990264173461439 11 [(2, 1), (13, 1), (659, 1), (166598306607442498080808447466965697687257, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_13
   · exact p_659
   · exact p_166598306607442498080808447466965697687257
theorem p_432771763 : Nat.Prime 432771763 := by
 apply lucas 432771763 2 [(2, 1), (3, 1), (379, 1), (190313, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_379
   · exact p_190313
theorem p_2221850231243 : Nat.Prime 2221850231243 := by
 apply lucas 2221850231243 2 [(2, 1), (17, 1), (151, 1), (432771763, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_17
   · exact p_151
   · exact p_432771763
theorem p_74121710249248340023 : Nat.Prime 74121710249248340023 := by
 apply lucas 74121710249248340023 11 [(2, 1), (3, 2), (223, 1), (8311, 1), (2221850231243, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_223
   · exact p_8311
   · exact p_2221850231243
theorem p_122300821911259761037951 : Nat.Prime 122300821911259761037951 := by
 apply lucas 122300821911259761037951 6 [(2, 1), (3, 1), (5, 2), (11, 1), (74121710249248340023, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_11
   · exact p_74121710249248340023
theorem p_2334967291929771357736560493 : Nat.Prime 2334967291929771357736560493 := by
 apply lucas 2334967291929771357736560493 2 [(2, 2), (3, 1), (37, 1), (43, 1), (122300821911259761037951, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_37
   · exact p_43
   · exact p_122300821911259761037951
theorem p_24698207411703896951987681874186621286841 : Nat.Prime 24698207411703896951987681874186621286841 := by
 apply lucas 24698207411703896951987681874186621286841 3 [(2, 3), (5, 1), (7, 1), (1861, 1), (2689, 1), (7549, 1), (2334967291929771357736560493, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_7
   · exact p_1861
   · exact p_2689
   · exact p_7549
   · exact p_2334967291929771357736560493
theorem p_5708990643215355780451952665218237510453297151 : Nat.Prime 5708990643215355780451952665218237510453297151 := by
 apply lucas 5708990643215355780451952665218237510453297151 6 [(2, 1), (3, 1), (5, 2), (23, 1), (67, 1), (24698207411703896951987681874186621286841, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_23
   · exact p_67
   · exact p_24698207411703896951987681874186621286841
theorem p_533737 : Nat.Prime 533737 := by
 apply lucas 533737 5 [(2, 3), (3, 3), (7, 1), (353, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_353
theorem p_14942702804587 : Nat.Prime 14942702804587 := by
 apply lucas 14942702804587 2 [(2, 1), (3, 1), (587, 1), (7949, 1), (533737, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_587
   · exact p_7949
   · exact p_533737
theorem p_6783987073282499 : Nat.Prime 6783987073282499 := by
 apply lucas 6783987073282499 2 [(2, 1), (227, 1), (14942702804587, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_227
   · exact p_14942702804587
theorem p_5223670046427524231 : Nat.Prime 5223670046427524231 := by
 apply lucas 5223670046427524231 7 [(2, 1), (5, 1), (7, 1), (11, 1), (6783987073282499, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_7
   · exact p_11
   · exact p_6783987073282499
theorem p_2293416772141273083949670004353 : Nat.Prime 2293416772141273083949670004353 := by
 apply lucas 2293416772141273083949670004353 3 [(2, 7), (11, 1), (73, 1), (103, 1), (113, 1), (367, 1), (5223670046427524231, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_11
   · exact p_73
   · exact p_103
   · exact p_113
   · exact p_367
   · exact p_5223670046427524231
theorem p_6947112588998825927338478692365907363 : Nat.Prime 6947112588998825927338478692365907363 := by
 apply lucas 6947112588998825927338478692365907363 2 [(2, 1), (3, 1), (401, 1), (1259, 1), (2293416772141273083949670004353, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_401
   · exact p_1259
   · exact p_2293416772141273083949670004353
theorem p_11417981541636645417641901099311381196685967359 : Nat.Prime 11417981541636645417641901099311381196685967359 := by
 apply lucas 11417981541636645417641901099311381196685967359 3 [(2, 1), (3, 1), (83, 1), (347, 1), (9511, 1), (6947112588998825927338478692365907363, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_83
   · exact p_347
   · exact p_9511
   · exact p_6947112588998825927338478692365907363
theorem p_71408344951 : Nat.Prime 71408344951 := by
 apply lucas 71408344951 6 [(2, 1), (3, 2), (5, 2), (23, 1), (41, 1), (168277, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_23
   · exact p_41
   · exact p_168277
theorem p_5427034216277 : Nat.Prime 5427034216277 := by
 apply lucas 5427034216277 2 [(2, 2), (19, 1), (71408344951, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_19
   · exact p_71408344951
theorem p_145639336073545747955531 : Nat.Prime 145639336073545747955531 := by
 apply lucas 145639336073545747955531 2 [(2, 1), (5, 1), (79, 1), (5347, 1), (6353, 1), (5427034216277, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_79
   · exact p_5347
   · exact p_6353
   · exact p_5427034216277
theorem p_52200068020921923660619679772659 : Nat.Prime 52200068020921923660619679772659 := by
 apply lucas 52200068020921923660619679772659 2 [(2, 1), (7, 1), (67, 1), (139, 1), (2749, 1), (145639336073545747955531, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_67
   · exact p_139
   · exact p_2749
   · exact p_145639336073545747955531
theorem p_244090336869504044820935296079661207587 : Nat.Prime 244090336869504044820935296079661207587 := by
 apply lucas 244090336869504044820935296079661207587 2 [(2, 1), (17, 1), (83, 1), (1657, 1), (52200068020921923660619679772659, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_17
   · exact p_83
   · exact p_1657
   · exact p_52200068020921923660619679772659
theorem p_22791361592898296850649504073492578054598295551 : Nat.Prime 22791361592898296850649504073492578054598295551 := by
 apply lucas 22791361592898296850649504073492578054598295551 7 [(2, 1), (5, 2), (7, 1), (19, 2), (739, 1), (244090336869504044820935296079661207587, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_7
   · exact p_19
   · exact p_739
   · exact p_244090336869504044820935296079661207587
theorem p_829453 : Nat.Prime 829453 := by
 apply lucas 829453 2 [(2, 2), (3, 1), (13, 2), (409, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_13
   · exact p_409
theorem p_1365571605457 : Nat.Prime 1365571605457 := by
 apply lucas 1365571605457 5 [(2, 4), (3, 3), (37, 1), (103, 1), (829453, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_37
   · exact p_103
   · exact p_829453
theorem p_8193429632743 : Nat.Prime 8193429632743 := by
 apply lucas 8193429632743 3 [(2, 1), (3, 1), (1365571605457, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_1365571605457
theorem p_1444763834000838677 : Nat.Prime 1444763834000838677 := by
 apply lucas 1444763834000838677 2 [(2, 2), (13, 1), (3391, 1), (8193429632743, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_13
   · exact p_3391
   · exact p_8193429632743
theorem p_32952173525891128545017 : Nat.Prime 32952173525891128545017 := by
 apply lucas 32952173525891128545017 3 [(2, 3), (2851, 1), (1444763834000838677, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_2851
   · exact p_1444763834000838677
theorem p_3851852585457947390367892887673 : Nat.Prime 3851852585457947390367892887673 := by
 apply lucas 3851852585457947390367892887673 5 [(2, 3), (3, 2), (7, 1), (59, 1), (3931, 1), (32952173525891128545017, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_59
   · exact p_3931
   · exact p_32952173525891128545017
theorem p_1975900228172705104626579486161169503 : Nat.Prime 1975900228172705104626579486161169503 := by
 apply lucas 1975900228172705104626579486161169503 5 [(2, 1), (7, 1), (11, 1), (3331, 1), (3851852585457947390367892887673, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_11
   · exact p_3331
   · exact p_3851852585457947390367892887673
theorem p_45671926163890721822475280498406465173456945151 : Nat.Prime 45671926163890721822475280498406465173456945151 := by
 apply lucas 45671926163890721822475280498406465173456945151 14 [(2, 1), (5, 2), (41, 1), (73, 1), (257, 1), (601, 1), (1975900228172705104626579486161169503, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_41
   · exact p_73
   · exact p_257
   · exact p_601
   · exact p_1975900228172705104626579486161169503
theorem p_91343852327781443644950560996812930346913890303 : Nat.Prime 91343852327781443644950560996812930346913890303 := by
 apply lucas 91343852327781443644950560996812930346913890303 5 [(2, 1), (45671926163890721822475280498406465173456945151, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_45671926163890721822475280498406465173456945151
theorem p_1166718149 : Nat.Prime 1166718149 := by
 apply lucas 1166718149 2 [(2, 2), (23, 1), (379, 1), (33461, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_23
   · exact p_379
   · exact p_33461
theorem p_13530815383941861107 : Nat.Prime 13530815383941861107 := by
 apply lucas 13530815383941861107 2 [(2, 1), (17, 1), (47, 1), (1367, 1), (5309, 1), (1166718149, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_17
   · exact p_47
   · exact p_1367
   · exact p_5309
   · exact p_1166718149
theorem p_471010153294748216042577860711 : Nat.Prime 471010153294748216042577860711 := by
 apply lucas 471010153294748216042577860711 13 [(2, 1), (5, 1), (19, 1), (61, 1), (829, 1), (3623, 1), (13530815383941861107, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_19
   · exact p_61
   · exact p_829
   · exact p_3623
   · exact p_13530815383941861107
theorem p_953428816844184941093266503454933872649 : Nat.Prime 953428816844184941093266503454933872649 := by
 apply lucas 953428816844184941093266503454933872649 19 [(2, 3), (3, 1), (13, 1), (53, 1), (163, 1), (751, 1), (471010153294748216042577860711, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_13
   · exact p_53
   · exact p_163
   · exact p_751
   · exact p_471010153294748216042577860711
theorem p_893831888360888628795408600856972866137456309 : Nat.Prime 893831888360888628795408600856972866137456309 := by
 apply lucas 893831888360888628795408600856972866137456309 2 [(2, 2), (223, 1), (1051, 1), (953428816844184941093266503454933872649, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_223
   · exact p_1051
   · exact p_953428816844184941093266503454933872649
theorem p_176978713895455948501490902969680627495216349183 : Nat.Prime 176978713895455948501490902969680627495216349183 := by
 apply lucas 176978713895455948501490902969680627495216349183 5 [(2, 1), (3, 2), (11, 1), (893831888360888628795408600856972866137456309, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_11
   · exact p_893831888360888628795408600856972866137456309
theorem p_876823823 : Nat.Prime 876823823 := by
 apply lucas 876823823 7 [(2, 1), (7, 1), (47, 1), (251, 1), (5309, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_47
   · exact p_251
   · exact p_5309
theorem p_202792011945623999 : Nat.Prime 202792011945623999 := by
 apply lucas 202792011945623999 13 [(2, 1), (23, 1), (1867, 1), (2693, 1), (876823823, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_23
   · exact p_1867
   · exact p_2693
   · exact p_876823823
theorem p_6471093101184861808091 : Nat.Prime 6471093101184861808091 := by
 apply lucas 6471093101184861808091 6 [(2, 1), (5, 1), (3191, 1), (202792011945623999, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_3191
   · exact p_202792011945623999
theorem p_12942186202369723616183 : Nat.Prime 12942186202369723616183 := by
 apply lucas 12942186202369723616183 5 [(2, 1), (6471093101184861808091, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_6471093101184861808091
theorem p_1930496278225854059120252426543 : Nat.Prime 1930496278225854059120252426543 := by
 apply lucas 1930496278225854059120252426543 5 [(2, 1), (211, 1), (283, 1), (1249, 1), (12942186202369723616183, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_211
   · exact p_283
   · exact p_1249
   · exact p_12942186202369723616183
theorem p_365375322050298614330205329823483948665436897151 : Nat.Prime 365375322050298614330205329823483948665436897151 := by
 apply lucas 365375322050298614330205329823483948665436897151 6 [(2, 1), (3, 3), (5, 2), (11, 1), (67, 1), (331, 1), (439, 1), (991, 1), (1321, 1), (1930496278225854059120252426543, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_11
   · exact p_67
   · exact p_331
   · exact p_439
   · exact p_991
   · exact p_1321
   · exact p_1930496278225854059120252426543
theorem p_40294927 : Nat.Prime 40294927 := by
 apply lucas 40294927 3 [(2, 1), (3, 2), (7, 1), (193, 1), (1657, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_193
   · exact p_1657
theorem p_953478179453311411 : Nat.Prime 953478179453311411 := by
 apply lucas 953478179453311411 10 [(2, 1), (3, 1), (5, 1), (17, 1), (5431, 1), (8543, 1), (40294927, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_17
   · exact p_5431
   · exact p_8543
   · exact p_40294927
theorem p_5449365514848419654559367699 : Nat.Prime 5449365514848419654559367699 := by
 apply lucas 5449365514848419654559367699 2 [(2, 1), (3, 2), (263, 1), (397, 1), (3041, 1), (953478179453311411, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_263
   · exact p_397
   · exact p_3041
   · exact p_953478179453311411
theorem p_2322639468469723122005602819403179 : Nat.Prime 2322639468469723122005602819403179 := by
 apply lucas 2322639468469723122005602819403179 2 [(2, 1), (3, 5), (877, 1), (5449365514848419654559367699, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_877
   · exact p_5449365514848419654559367699
theorem p_725041827894627619567705752166060487083242289151 : Nat.Prime 725041827894627619567705752166060487083242289151 := by
 apply lucas 725041827894627619567705752166060487083242289151 29 [(2, 1), (5, 2), (17, 1), (31, 1), (47, 1), (181, 1), (197, 1), (7069, 1), (2322639468469723122005602819403179, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_17
   · exact p_31
   · exact p_47
   · exact p_181
   · exact p_197
   · exact p_7069
   · exact p_2322639468469723122005602819403179
theorem p_2807111 : Nat.Prime 2807111 := by
 apply lucas 2807111 13 [(2, 1), (5, 1), (280711, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_280711
theorem p_5614223 : Nat.Prime 5614223 := by
 apply lucas 5614223 5 [(2, 1), (2807111, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_2807111
theorem p_78599123 : Nat.Prime 78599123 := by
 apply lucas 78599123 2 [(2, 1), (7, 1), (5614223, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_5614223
theorem p_126877546842039479888491 : Nat.Prime 126877546842039479888491 := by
 apply lucas 126877546842039479888491 11 [(2, 1), (3, 1), (5, 1), (11, 1), (23, 1), (107, 1), (389, 1), (1249, 1), (4091, 1), (78599123, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_11
   · exact p_23
   · exact p_107
   · exact p_389
   · exact p_1249
   · exact p_4091
   · exact p_78599123
theorem p_2973464885791265691059587859647 : Nat.Prime 2973464885791265691059587859647 := by
 apply lucas 2973464885791265691059587859647 10 [(2, 1), (3, 1), (7, 1), (743, 1), (751, 1), (126877546842039479888491, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_743
   · exact p_751
   · exact p_126877546842039479888491
theorem p_13321122688344870295946953611218561 : Nat.Prime 13321122688344870295946953611218561 := by
 apply lucas 13321122688344870295946953611218561 3 [(2, 7), (5, 1), (7, 1), (2973464885791265691059587859647, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_7
   · exact p_2973464885791265691059587859647
theorem p_91596039605059328154931253030738825437 : Nat.Prime 91596039605059328154931253030738825437 := by
 apply lucas 91596039605059328154931253030738825437 2 [(2, 2), (3, 2), (191, 1), (13321122688344870295946953611218561, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_191
   · exact p_13321122688344870295946953611218561
theorem p_1461501626441867176733034729637197988044606537727 : Nat.Prime 1461501626441867176733034729637197988044606537727 := by
 apply lucas 1461501626441867176733034729637197988044606537727 3 [(2, 1), (3, 1), (7, 1), (601, 1), (647, 1), (977, 1), (91596039605059328154931253030738825437, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_601
   · exact p_647
   · exact p_977
   · exact p_91596039605059328154931253030738825437
theorem p_1585013 : Nat.Prime 1585013 := by
 apply lucas 1585013 2 [(2, 2), (11, 1), (13, 1), (17, 1), (163, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_11
   · exact p_13
   · exact p_17
   · exact p_163
theorem p_3977354520827629 : Nat.Prime 3977354520827629 := by
 apply lucas 3977354520827629 10 [(2, 2), (3, 1), (19, 1), (53, 1), (281, 1), (739, 1), (1585013, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_19
   · exact p_53
   · exact p_281
   · exact p_739
   · exact p_1585013
theorem p_39715555379362623169181 : Nat.Prime 39715555379362623169181 := by
 apply lucas 39715555379362623169181 2 [(2, 2), (5, 1), (239, 1), (2089, 1), (3977354520827629, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_239
   · exact p_2089
   · exact p_3977354520827629
theorem p_794311107587252463383621 : Nat.Prime 794311107587252463383621 := by
 apply lucas 794311107587252463383621 2 [(2, 2), (5, 1), (39715555379362623169181, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_39715555379362623169181
theorem p_13791140071642988125040253674061019 : Nat.Prime 13791140071642988125040253674061019 := by
 apply lucas 13791140071642988125040253674061019 2 [(2, 1), (3, 2), (79, 1), (2879, 1), (4241, 1), (794311107587252463383621, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_79
   · exact p_2879
   · exact p_4241
   · exact p_794311107587252463383621
theorem p_1555199283599036484884539326316512990593 : Nat.Prime 1555199283599036484884539326316512990593 := by
 apply lucas 1555199283599036484884539326316512990593 3 [(2, 7), (881, 1), (13791140071642988125040253674061019, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_881
   · exact p_13791140071642988125040253674061019
theorem p_2737150739134304213396789214317062863443681 : Nat.Prime 2737150739134304213396789214317062863443681 := by
 apply lucas 2737150739134304213396789214317062863443681 3 [(2, 5), (5, 1), (11, 1), (1555199283599036484884539326316512990593, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_11
   · exact p_1555199283599036484884539326316512990593
theorem p_2923003274321523469486431201969191431871506939901 : Nat.Prime 2923003274321523469486431201969191431871506939901 := by
 apply lucas 2923003274321523469486431201969191431871506939901 2 [(2, 2), (5, 2), (59, 1), (181, 1), (2737150739134304213396789214317062863443681, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_59
   · exact p_181
   · exact p_2737150739134304213396789214317062863443681
theorem p_9706799 : Nat.Prime 9706799 := by
 apply lucas 9706799 7 [(2, 1), (59, 1), (82261, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_59
   · exact p_82261
theorem p_19413599 : Nat.Prime 19413599 := by
 apply lucas 19413599 7 [(2, 1), (9706799, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_9706799
theorem p_43447634563 : Nat.Prime 43447634563 := by
 apply lucas 43447634563 2 [(2, 1), (3, 1), (373, 1), (19413599, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_373
   · exact p_19413599
theorem p_1245555223537239733 : Nat.Prime 1245555223537239733 := by
 apply lucas 1245555223537239733 2 [(2, 2), (3, 1), (13, 1), (127, 1), (1447, 1), (43447634563, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_13
   · exact p_127
   · exact p_1447
   · exact p_43447634563
theorem p_29345281066537368109481 : Nat.Prime 29345281066537368109481 := by
 apply lucas 29345281066537368109481 6 [(2, 3), (5, 1), (19, 1), (31, 1), (1245555223537239733, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_19
   · exact p_31
   · exact p_1245555223537239733
theorem p_265717411718146552999815127661 : Nat.Prime 265717411718146552999815127661 := by
 apply lucas 265717411718146552999815127661 2 [(2, 2), (5, 1), (89, 1), (5087, 1), (29345281066537368109481, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_89
   · exact p_5087
   · exact p_29345281066537368109481
theorem p_249061746928658390687439499805289538609 : Nat.Prime 249061746928658390687439499805289538609 := by
 apply lucas 249061746928658390687439499805289538609 19 [(2, 4), (3, 1), (43, 1), (103, 1), (4409, 1), (265717411718146552999815127661, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_43
   · exact p_103
   · exact p_4409
   · exact p_265717411718146552999815127661
theorem p_5846006549312977848848459984955542202515487457279 : Nat.Prime 5846006549312977848848459984955542202515487457279 := by
 apply lucas 5846006549312977848848459984955542202515487457279 6 [(2, 1), (3, 2), (43, 1), (71, 1), (73, 1), (5851, 1), (249061746928658390687439499805289538609, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_43
   · exact p_71
   · exact p_73
   · exact p_5851
   · exact p_249061746928658390687439499805289538609
theorem p_383611 : Nat.Prime 383611 := by
 apply lucas 383611 3 [(2, 1), (3, 1), (5, 1), (19, 1), (673, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_19
   · exact p_673
theorem p_1095762572063 : Nat.Prime 1095762572063 := by
 apply lucas 1095762572063 5 [(2, 1), (17, 1), (29, 1), (2897, 1), (383611, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_17
   · exact p_29
   · exact p_2897
   · exact p_383611
theorem p_199178954249035637 : Nat.Prime 199178954249035637 := by
 apply lucas 199178954249035637 2 [(2, 2), (29, 1), (1567, 1), (1095762572063, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_29
   · exact p_1567
   · exact p_1095762572063
theorem p_811232775897629261367109 : Nat.Prime 811232775897629261367109 := by
 apply lucas 811232775897629261367109 11 [(2, 2), (3, 1), (191, 1), (1777, 1), (199178954249035637, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_191
   · exact p_1777
   · exact p_199178954249035637
theorem p_1750640330387083946030221223 : Nat.Prime 1750640330387083946030221223 := by
 apply lucas 1750640330387083946030221223 5 [(2, 1), (13, 1), (83, 1), (811232775897629261367109, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_13
   · exact p_83
   · exact p_811232775897629261367109
theorem p_115542261805547540437994600719 : Nat.Prime 115542261805547540437994600719 := by
 apply lucas 115542261805547540437994600719 7 [(2, 1), (3, 1), (11, 1), (1750640330387083946030221223, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_11
   · exact p_1750640330387083946030221223
theorem p_2639142396751958666189373076103634793742341 : Nat.Prime 2639142396751958666189373076103634793742341 := by
 apply lucas 2639142396751958666189373076103634793742341 2 [(2, 2), (3, 3), (5, 1), (17, 2), (19, 1), (29, 1), (491, 1), (541, 1), (115542261805547540437994600719, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_17
   · exact p_19
   · exact p_29
   · exact p_491
   · exact p_541
   · exact p_115542261805547540437994600719
theorem p_1948668849774537224271579776948793029925119808853 : Nat.Prime 1948668849774537224271579776948793029925119808853 := by
 apply lucas 1948668849774537224271579776948793029925119808853 5 [(2, 2), (3, 1), (37, 1), (1663, 1), (2639142396751958666189373076103634793742341, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_37
   · exact p_1663
   · exact p_2639142396751958666189373076103634793742341
theorem p_11692013098647223345629478661692758179550718853119 : Nat.Prime 11692013098647223345629478661692758179550718853119 := by
 apply lucas 11692013098647223345629478661692758179550718853119 6 [(2, 1), (3, 1), (1948668849774537224271579776948793029925119808853, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_1948668849774537224271579776948793029925119808853
theorem p_2809451 : Nat.Prime 2809451 := by
 apply lucas 2809451 6 [(2, 1), (5, 2), (7, 1), (23, 1), (349, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_7
   · exact p_23
   · exact p_349
theorem p_33713413 : Nat.Prime 33713413 := by
 apply lucas 33713413 2 [(2, 2), (3, 1), (2809451, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_2809451
theorem p_1550816999 : Nat.Prime 1550816999 := by
 apply lucas 1550816999 14 [(2, 1), (23, 1), (33713413, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_23
   · exact p_33713413
theorem p_105452454298003 : Nat.Prime 105452454298003 := by
 apply lucas 105452454298003 7 [(2, 1), (3, 1), (7, 1), (1619, 1), (1550816999, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_1619
   · exact p_1550816999
theorem p_19243233670119430652166404485724401 : Nat.Prime 19243233670119430652166404485724401 := by
 apply lucas 19243233670119430652166404485724401 11 [(2, 4), (3, 2), (5, 2), (1429, 1), (1693, 1), (1723, 1), (2971, 1), (4093, 1), (105452454298003, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_1429
   · exact p_1693
   · exact p_1723
   · exact p_2971
   · exact p_4093
   · exact p_105452454298003
theorem p_358343610271762673479651046719453679092999 : Nat.Prime 358343610271762673479651046719453679092999 := by
 apply lucas 358343610271762673479651046719453679092999 3 [(2, 1), (3, 1), (13, 1), (193, 1), (1237, 1), (19243233670119430652166404485724401, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_13
   · exact p_193
   · exact p_1237
   · exact p_19243233670119430652166404485724401
theorem p_115386642507507580860447637043664084667945679 : Nat.Prime 115386642507507580860447637043664084667945679 := by
 apply lucas 115386642507507580860447637043664084667945679 7 [(2, 1), (7, 1), (23, 1), (358343610271762673479651046719453679092999, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_23
   · exact p_358343610271762673479651046719453679092999
theorem p_23384026197286471322016597227994876070636535414783 : Nat.Prime 23384026197286471322016597227994876070636535414783 := by
 apply lucas 23384026197286471322016597227994876070636535414783 5 [(2, 1), (107, 1), (947, 1), (115386642507507580860447637043664084667945679, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_107
   · exact p_947
   · exact p_115386642507507580860447637043664084667945679
theorem p_347586183199 : Nat.Prime 347586183199 := by
 apply lucas 347586183199 12 [(2, 1), (3, 2), (19, 1), (6011, 1), (169079, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_19
   · exact p_6011
   · exact p_169079
theorem p_790410980594527 : Nat.Prime 790410980594527 := by
 apply lucas 790410980594527 5 [(2, 1), (3, 1), (379, 1), (347586183199, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_379
   · exact p_347586183199
theorem p_271402439632791728580453127573 : Nat.Prime 271402439632791728580453127573 := by
 apply lucas 271402439632791728580453127573 5 [(2, 2), (3, 3), (37, 1), (61, 1), (619, 1), (1033, 1), (2203, 1), (790410980594527, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_37
   · exact p_61
   · exact p_619
   · exact p_1033
   · exact p_2203
   · exact p_790410980594527
theorem p_34579384833613994138435532984075931 : Nat.Prime 34579384833613994138435532984075931 := by
 apply lucas 34579384833613994138435532984075931 2 [(2, 1), (3, 1), (5, 1), (31, 1), (137, 1), (271402439632791728580453127573, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_31
   · exact p_137
   · exact p_271402439632791728580453127573
theorem p_142882616355850645302114217224922371405606301 : Nat.Prime 142882616355850645302114217224922371405606301 := by
 apply lucas 142882616355850645302114217224922371405606301 6 [(2, 2), (3, 1), (5, 2), (67, 1), (241, 1), (853, 1), (34579384833613994138435532984075931, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_67
   · exact p_241
   · exact p_853
   · exact p_34579384833613994138435532984075931
theorem p_46768052220364321518997421353627140763740243230719 : Nat.Prime 46768052220364321518997421353627140763740243230719 := by
 apply lucas 46768052220364321518997421353627140763740243230719 6 [(2, 1), (3, 1), (17, 1), (3209, 1), (142882616355850645302114217224922371405606301, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_17
   · exact p_3209
   · exact p_142882616355850645302114217224922371405606301
theorem p_3753261661 : Nat.Prime 3753261661 := by
 apply lucas 3753261661 6 [(2, 2), (3, 1), (5, 1), (83, 1), (709, 1), (1063, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_83
   · exact p_709
   · exact p_1063
theorem p_517950109219 : Nat.Prime 517950109219 := by
 apply lucas 517950109219 3 [(2, 1), (3, 1), (23, 1), (3753261661, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_23
   · exact p_3753261661
theorem p_2071800436877 : Nat.Prime 2071800436877 := by
 apply lucas 2071800436877 2 [(2, 2), (517950109219, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_517950109219
theorem p_4124046583 : Nat.Prime 4124046583 := by
 apply lucas 4124046583 3 [(2, 1), (3, 3), (41, 1), (647, 1), (2879, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_41
   · exact p_647
   · exact p_2879
theorem p_4425935626583380787 : Nat.Prime 4425935626583380787 := by
 apply lucas 4425935626583380787 2 [(2, 1), (41, 1), (673, 1), (19447, 1), (4124046583, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_41
   · exact p_673
   · exact p_19447
   · exact p_4124046583
theorem p_191580849958043966831799103216169569963637 : Nat.Prime 191580849958043966831799103216169569963637 := by
 apply lucas 191580849958043966831799103216169569963637 2 [(2, 2), (7, 1), (19889, 1), (37517, 1), (2071800436877, 1), (4425935626583380787, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_19889
   · exact p_37517
   · exact p_2071800436877
   · exact p_4425935626583380787
theorem p_6896910598489582805944767715782104518690933 : Nat.Prime 6896910598489582805944767715782104518690933 := by
 apply lucas 6896910598489582805944767715782104518690933 2 [(2, 2), (3, 2), (191580849958043966831799103216169569963637, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_191580849958043966831799103216169569963637
theorem p_93535391165331433785095299848625933606752050216959 : Nat.Prime 93535391165331433785095299848625933606752050216959 := by
 apply lucas 93535391165331433785095299848625933606752050216959 3 [(2, 1), (3, 1), (7, 2), (163, 1), (283, 1), (6896910598489582805944767715782104518690933, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_163
   · exact p_283
   · exact p_6896910598489582805944767715782104518690933
theorem p_1562498309 : Nat.Prime 1562498309 := by
 apply lucas 1562498309 2 [(2, 2), (7, 1), (29, 1), (37, 1), (131, 1), (397, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_29
   · exact p_37
   · exact p_131
   · exact p_397
theorem p_722594453740502767 : Nat.Prime 722594453740502767 := by
 apply lucas 722594453740502767 3 [(2, 1), (3, 1), (29, 1), (79, 1), (293, 1), (853, 1), (1753, 1), (119983, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_29
   · exact p_79
   · exact p_293
   · exact p_853
   · exact p_1753
   · exact p_119983
theorem p_8213411 : Nat.Prime 8213411 := by
 apply lucas 8213411 2 [(2, 1), (5, 1), (53, 1), (15497, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_53
   · exact p_15497
theorem p_827927 : Nat.Prime 827927 := by
 apply lucas 827927 5 [(2, 1), (11, 1), (37633, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_11
   · exact p_37633
theorem p_108744899743 : Nat.Prime 108744899743 := by
 apply lucas 108744899743 3 [(2, 1), (3, 2), (7297, 1), (827927, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7297
   · exact p_827927
theorem p_1290794398892875933064661465470366183 : Nat.Prime 1290794398892875933064661465470366183 := by
 apply lucas 1290794398892875933064661465470366183 5 [(2, 1), (8213411, 1), (108744899743, 1), (722594453740502767, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_8213411
   · exact p_108744899743
   · exact p_722594453740502767
theorem p_187072209534799430564190916294352634074555584872439 : Nat.Prime 187072209534799430564190916294352634074555584872439 := by
 apply lucas 187072209534799430564190916294352634074555584872439 3 [(2, 1), (3, 2), (5153, 1), (1562498309, 1), (1290794398892875933064661465470366183, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5153
   · exact p_1562498309
   · exact p_1290794398892875933064661465470366183
theorem p_7020593 : Nat.Prime 7020593 := by
 apply lucas 7020593 3 [(2, 4), (17, 1), (53, 1), (487, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_17
   · exact p_53
   · exact p_487
theorem p_1616537369 : Nat.Prime 1616537369 := by
 apply lucas 1616537369 3 [(2, 3), (2969, 1), (68059, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_2969
   · exact p_68059
theorem p_106879746825851836469764784353 : Nat.Prime 106879746825851836469764784353 := by
 apply lucas 106879746825851836469764784353 10 [(2, 5), (3, 1), (7, 1), (79, 1), (3931, 1), (45127, 1), (7020593, 1), (1616537369, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_79
   · exact p_3931
   · exact p_45127
   · exact p_7020593
   · exact p_1616537369
theorem p_26053648364750598768888682422593399 : Nat.Prime 26053648364750598768888682422593399 := by
 apply lucas 26053648364750598768888682422593399 11 [(2, 1), (121883, 1), (106879746825851836469764784353, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_121883
   · exact p_106879746825851836469764784353
theorem p_291112211651629618384893977479252080077633 : Nat.Prime 291112211651629618384893977479252080077633 := by
 apply lucas 291112211651629618384893977479252080077633 3 [(2, 6), (7, 3), (509, 1), (26053648364750598768888682422593399, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_509
   · exact p_26053648364750598768888682422593399
theorem p_954847 : Nat.Prime 954847 := by
 apply lucas 954847 5 [(2, 1), (3, 2), (53047, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_53047
theorem p_374144419156711147060143317175220879079324759605247 : Nat.Prime 374144419156711147060143317175220879079324759605247 := by
 apply lucas 374144419156711147060143317175220879079324759605247 5 [(2, 1), (673, 1), (954847, 1), (291112211651629618384893977479252080077633, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_673
   · exact p_954847
   · exact p_291112211651629618384893977479252080077633
theorem p_6644101 : Nat.Prime 6644101 := by
 apply lucas 6644101 14 [(2, 2), (3, 1), (5, 2), (22147, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_22147
theorem p_5621620393 : Nat.Prime 5621620393 := by
 apply lucas 5621620393 15 [(2, 3), (3, 2), (71, 1), (997, 1), (1103, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_71
   · exact p_997
   · exact p_1103
theorem p_22486481573 : Nat.Prime 22486481573 := by
 apply lucas 22486481573 2 [(2, 2), (5621620393, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5621620393
theorem p_212497250864851 : Nat.Prime 212497250864851 := by
 apply lucas 212497250864851 2 [(2, 1), (3, 3), (5, 2), (7, 1), (22486481573, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_7
   · exact p_22486481573
theorem p_333620683857816071 : Nat.Prime 333620683857816071 := by
 apply lucas 333620683857816071 17 [(2, 1), (5, 1), (157, 1), (212497250864851, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_157
   · exact p_212497250864851
theorem p_1795453710584723688269208511 : Nat.Prime 1795453710584723688269208511 := by
 apply lucas 1795453710584723688269208511 3 [(2, 1), (3, 4), (5, 1), (6644101, 1), (333620683857816071, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_6644101
   · exact p_333620683857816071
theorem p_11869399 : Nat.Prime 11869399 := by
 apply lucas 11869399 6 [(2, 1), (3, 2), (223, 1), (2957, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_223
   · exact p_2957
theorem p_47477597 : Nat.Prime 47477597 := by
 apply lucas 47477597 2 [(2, 2), (11869399, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_11869399
theorem p_33993959453 : Nat.Prime 33993959453 := by
 apply lucas 33993959453 2 [(2, 2), (179, 1), (47477597, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_179
   · exact p_47477597
theorem p_7960515760654245932237408189140899400957991689717 : Nat.Prime 7960515760654245932237408189140899400957991689717 := by
 apply lucas 7960515760654245932237408189140899400957991689717 5 [(2, 2), (3, 1), (92767, 1), (117163, 1), (33993959453, 1), (1795453710584723688269208511, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_92767
   · exact p_117163
   · exact p_33993959453
   · exact p_1795453710584723688269208511
theorem p_748288481501499117630316369779244543690051218833399 : Nat.Prime 748288481501499117630316369779244543690051218833399 := by
 apply lucas 748288481501499117630316369779244543690051218833399 11 [(2, 1), (47, 1), (7960515760654245932237408189140899400957991689717, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_47
   · exact p_7960515760654245932237408189140899400957991689717
theorem p_3087666979 : Nat.Prime 3087666979 := by
 apply lucas 3087666979 3 [(2, 1), (3, 1), (11, 1), (173, 1), (270421, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_11
   · exact p_173
   · exact p_270421
theorem p_390926489 : Nat.Prime 390926489 := by
 apply lucas 390926489 3 [(2, 3), (853, 1), (57287, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_853
   · exact p_57287
theorem p_94918515235157 : Nat.Prime 94918515235157 := by
 apply lucas 94918515235157 2 [(2, 2), (101, 1), (601, 1), (390926489, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_101
   · exact p_601
   · exact p_390926489
theorem p_554134291942846567 : Nat.Prime 554134291942846567 := by
 apply lucas 554134291942846567 5 [(2, 1), (3, 1), (7, 1), (139, 1), (94918515235157, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_139
   · exact p_94918515235157
theorem p_278294669501649226692008093098637 : Nat.Prime 278294669501649226692008093098637 := by
 apply lucas 278294669501649226692008093098637 2 [(2, 2), (7, 1), (37, 1), (157, 1), (3087666979, 1), (554134291942846567, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_37
   · exact p_157
   · exact p_3087666979
   · exact p_554134291942846567
theorem p_2169770617183980436850690000539835612697523 : Nat.Prime 2169770617183980436850690000539835612697523 := by
 apply lucas 2169770617183980436850690000539835612697523 2 [(2, 1), (3, 2), (17, 1), (1987, 1), (12823, 1), (278294669501649226692008093098637, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_17
   · exact p_1987
   · exact p_12823
   · exact p_278294669501649226692008093098637
theorem p_1057883 : Nat.Prime 1057883 := by
 apply lucas 1057883 2 [(2, 1), (7, 1), (19, 1), (41, 1), (97, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_19
   · exact p_41
   · exact p_97
theorem p_2115767 : Nat.Prime 2115767 := by
 apply lucas 2115767 5 [(2, 1), (1057883, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_1057883
theorem p_1496577676626844588240573268701326238175085247315967 : Nat.Prime 1496577676626844588240573268701326238175085247315967 := by
 apply lucas 1496577676626844588240573268701326238175085247315967 5 [(2, 1), (163, 1), (2115767, 1), (2169770617183980436850690000539835612697523, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_163
   · exact p_2115767
   · exact p_2169770617183980436850690000539835612697523
theorem p_18097765991 : Nat.Prime 18097765991 := by
 apply lucas 18097765991 7 [(2, 1), (5, 1), (17, 1), (2003, 1), (53149, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_17
   · exact p_2003
   · exact p_53149
theorem p_25802857 : Nat.Prime 25802857 := by
 apply lucas 25802857 5 [(2, 3), (3, 2), (358373, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_358373
theorem p_7817416877 : Nat.Prime 7817416877 := by
 apply lucas 7817416877 2 [(2, 2), (79, 1), (4447, 1), (5563, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_79
   · exact p_4447
   · exact p_5563
theorem p_82520652553613 : Nat.Prime 82520652553613 := by
 apply lucas 82520652553613 3 [(2, 2), (7, 1), (13, 1), (29, 1), (7817416877, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_13
   · exact p_29
   · exact p_7817416877
theorem p_1479089 : Nat.Prime 1479089 := by
 apply lucas 1479089 3 [(2, 4), (13, 2), (547, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_13
   · exact p_547
theorem p_1635217 : Nat.Prime 1635217 := by
 apply lucas 1635217 7 [(2, 4), (3, 1), (11, 1), (19, 1), (163, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_11
   · exact p_19
   · exact p_163
theorem p_928803257 : Nat.Prime 928803257 := by
 apply lucas 928803257 3 [(2, 3), (71, 1), (1635217, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_71
   · exact p_1635217
theorem p_1164651888424492470777372167716665149228479348787 : Nat.Prime 1164651888424492470777372167716665149228479348787 := by
 apply lucas 1164651888424492470777372167716665149228479348787 2 [(2, 1), (11, 1), (1479089, 1), (25802857, 1), (928803257, 1), (18097765991, 1), (82520652553613, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_11
   · exact p_1479089
   · exact p_25802857
   · exact p_928803257
   · exact p_18097765991
   · exact p_82520652553613
theorem p_2993155353250945649897846471031829433517191926382591 : Nat.Prime 2993155353250945649897846471031829433517191926382591 := by
 apply lucas 2993155353250945649897846471031829433517191926382591 13 [(2, 1), (5, 1), (257, 1), (1164651888424492470777372167716665149228479348787, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_257
   · exact p_1164651888424492470777372167716665149228479348787
theorem p_2003619879809 : Nat.Prime 2003619879809 := by
 apply lucas 2003619879809 3 [(2, 7), (337, 1), (409, 1), (113567, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_337
   · exact p_409
   · exact p_113567
theorem p_229113933256159151 : Nat.Prime 229113933256159151 := by
 apply lucas 229113933256159151 13 [(2, 1), (5, 2), (2287, 1), (2003619879809, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_2287
   · exact p_2003619879809
theorem p_6873417997684774531 : Nat.Prime 6873417997684774531 := by
 apply lucas 6873417997684774531 2 [(2, 1), (3, 1), (5, 1), (229113933256159151, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_229113933256159151
theorem p_29363251 : Nat.Prime 29363251 := by
 apply lucas 29363251 2 [(2, 1), (3, 1), (5, 3), (7, 2), (17, 1), (47, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_7
   · exact p_17
   · exact p_47
theorem p_147282757 : Nat.Prime 147282757 := by
 apply lucas 147282757 5 [(2, 2), (3, 1), (19, 1), (73, 1), (8849, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_19
   · exact p_73
   · exact p_8849
theorem p_4372429 : Nat.Prime 4372429 := by
 apply lucas 4372429 2 [(2, 2), (3, 1), (199, 1), (1831, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_199
   · exact p_1831
theorem p_96193439 : Nat.Prime 96193439 := by
 apply lucas 96193439 11 [(2, 1), (11, 1), (4372429, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_11
   · exact p_4372429
theorem p_192386879 : Nat.Prime 192386879 := by
 apply lucas 192386879 11 [(2, 1), (96193439, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_96193439
theorem p_56670539899490807 : Nat.Prime 56670539899490807 := by
 apply lucas 56670539899490807 5 [(2, 1), (147282757, 1), (192386879, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_147282757
   · exact p_192386879
theorem p_5986310706507378352962293074730332773096567921967103 : Nat.Prime 5986310706507378352962293074730332773096567921967103 := by
 apply lucas 5986310706507378352962293074730332773096567921967103 5 [(2, 1), (17, 1), (29, 1), (557, 1), (953, 1), (29363251, 1), (56670539899490807, 1), (6873417997684774531, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_17
   · exact p_29
   · exact p_557
   · exact p_953
   · exact p_29363251
   · exact p_56670539899490807
   · exact p_6873417997684774531
theorem p_28700153 : Nat.Prime 28700153 := by
 apply lucas 28700153 3 [(2, 3), (13, 1), (275963, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_13
   · exact p_275963
theorem p_772331971 : Nat.Prime 772331971 := by
 apply lucas 772331971 2 [(2, 1), (3, 1), (5, 1), (73, 2), (4831, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_73
   · exact p_4831
theorem p_4850244777881 : Nat.Prime 4850244777881 := by
 apply lucas 4850244777881 3 [(2, 3), (5, 1), (157, 1), (772331971, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_157
   · exact p_772331971
theorem p_47958245910709493484053 : Nat.Prime 47958245910709493484053 := by
 apply lucas 47958245910709493484053 2 [(2, 2), (137, 1), (241, 1), (74869, 1), (4850244777881, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_137
   · exact p_241
   · exact p_74869
   · exact p_4850244777881
theorem p_7792652672927184224657056173182361100237 : Nat.Prime 7792652672927184224657056173182361100237 := by
 apply lucas 7792652672927184224657056173182361100237 2 [(2, 2), (3, 1), (23, 1), (31, 1), (149, 1), (4441, 1), (28700153, 1), (47958245910709493484053, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_23
   · exact p_31
   · exact p_149
   · exact p_4441
   · exact p_28700153
   · exact p_47958245910709493484053
theorem p_16884106766851142244037703898749026325050500791 : Nat.Prime 16884106766851142244037703898749026325050500791 := by
 apply lucas 16884106766851142244037703898749026325050500791 11 [(2, 1), (5, 1), (11, 1), (19697, 1), (7792652672927184224657056173182361100237, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_11
   · exact p_19697
   · exact p_7792652672927184224657056173182361100237
theorem p_11972621413014746072100600060826327061251260413902847 : Nat.Prime 11972621413014746072100600060826327061251260413902847 := by
 apply lucas 11972621413014746072100600060826327061251260413902847 5 [(2, 1), (354553, 1), (16884106766851142244037703898749026325050500791, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_354553
   · exact p_16884106766851142244037703898749026325050500791
theorem p_102206003 : Nat.Prime 102206003 := by
 apply lucas 102206003 2 [(2, 1), (199, 1), (256799, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_199
   · exact p_256799
theorem p_1046247131 : Nat.Prime 1046247131 := by
 apply lucas 1046247131 2 [(2, 1), (5, 1), (9281, 1), (11273, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_9281
   · exact p_11273
theorem p_2523548079973 : Nat.Prime 2523548079973 := by
 apply lucas 2523548079973 5 [(2, 2), (3, 2), (67, 1), (1046247131, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_67
   · exact p_1046247131
theorem p_415205863 : Nat.Prime 415205863 := by
 apply lucas 415205863 3 [(2, 1), (3, 1), (2551, 1), (27127, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_2551
   · exact p_27127
theorem p_5943256722983 : Nat.Prime 5943256722983 := by
 apply lucas 5943256722983 5 [(2, 1), (17, 1), (421, 1), (415205863, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_17
   · exact p_421
   · exact p_415205863
theorem p_11886513445967 : Nat.Prime 11886513445967 := by
 apply lucas 11886513445967 5 [(2, 1), (5943256722983, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5943256722983
theorem p_49210339753649119113910086461163229 : Nat.Prime 49210339753649119113910086461163229 := by
 apply lucas 49210339753649119113910086461163229 6 [(2, 2), (3, 1), (17, 1), (23, 1), (31, 1), (11279, 1), (2523548079973, 1), (11886513445967, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_17
   · exact p_23
   · exact p_31
   · exact p_11279
   · exact p_2523548079973
   · exact p_11886513445967
theorem p_90411948173684840776767241855112432799146437513 : Nat.Prime 90411948173684840776767241855112432799146437513 := by
 apply lucas 90411948173684840776767241855112432799146437513 5 [(2, 3), (3, 1), (7, 1), (107, 1), (102206003, 1), (49210339753649119113910086461163229, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_107
   · exact p_102206003
   · exact p_49210339753649119113910086461163229
theorem p_23945242826007735340363696936359107377122737389567999 : Nat.Prime 23945242826007735340363696936359107377122737389567999 := by
 apply lucas 23945242826007735340363696936359107377122737389567999 3 [(2, 1), (3, 1), (37, 1), (1193, 1), (90411948173684840776767241855112432799146437513, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_37
   · exact p_1193
   · exact p_90411948173684840776767241855112432799146437513
theorem p_1379201 : Nat.Prime 1379201 := by
 apply lucas 1379201 3 [(2, 7), (5, 2), (431, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_431
theorem p_732008172349 : Nat.Prime 732008172349 := by
 apply lucas 732008172349 2 [(2, 2), (3, 2), (23, 1), (641, 1), (1379201, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_23
   · exact p_641
   · exact p_1379201
theorem p_35136392272753 : Nat.Prime 35136392272753 := by
 apply lucas 35136392272753 5 [(2, 4), (3, 1), (732008172349, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_732008172349
theorem p_804913 : Nat.Prime 804913 := by
 apply lucas 804913 13 [(2, 4), (3, 1), (41, 1), (409, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_41
   · exact p_409
theorem p_2891051 : Nat.Prime 2891051 := by
 apply lucas 2891051 2 [(2, 1), (5, 2), (67, 1), (863, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_67
   · exact p_863
theorem p_376981214437207 : Nat.Prime 376981214437207 := by
 apply lucas 376981214437207 3 [(2, 1), (3, 4), (804913, 1), (2891051, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_804913
   · exact p_2891051
theorem p_538606636287493959096470914903498471 : Nat.Prime 538606636287493959096470914903498471 := by
 apply lucas 538606636287493959096470914903498471 3 [(2, 1), (3, 1), (5, 1), (13, 1), (41, 1), (2543, 1), (35136392272753, 1), (376981214437207, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_13
   · exact p_41
   · exact p_2543
   · exact p_35136392272753
   · exact p_376981214437207
theorem p_952009 : Nat.Prime 952009 := by
 apply lucas 952009 19 [(2, 3), (3, 1), (39667, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_39667
theorem p_1150417 : Nat.Prime 1150417 := by
 apply lucas 1150417 5 [(2, 4), (3, 3), (2663, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_2663
theorem p_47890479943068255999858820365303283037182447918776319 : Nat.Prime 47890479943068255999858820365303283037182447918776319 := by
 apply lucas 47890479943068255999858820365303283037182447918776319 3 [(2, 1), (3, 1), (7, 1), (1933, 1), (952009, 1), (1150417, 1), (538606636287493959096470914903498471, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_1933
   · exact p_952009
   · exact p_1150417
   · exact p_538606636287493959096470914903498471
theorem p_859109 : Nat.Prime 859109 := by
 apply lucas 859109 2 [(2, 2), (397, 1), (541, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_397
   · exact p_541
theorem p_2968709 : Nat.Prime 2968709 := by
 apply lucas 2968709 2 [(2, 2), (47, 1), (15791, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_47
   · exact p_15791
theorem p_5937419 : Nat.Prime 5937419 := by
 apply lucas 5937419 2 [(2, 1), (2968709, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_2968709
theorem p_1119389 : Nat.Prime 1119389 := by
 apply lucas 1119389 2 [(2, 2), (279847, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_279847
theorem p_55969451 : Nat.Prime 55969451 := by
 apply lucas 55969451 2 [(2, 1), (5, 2), (1119389, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_1119389
theorem p_24893748890142711028577 : Nat.Prime 24893748890142711028577 := by
 apply lucas 24893748890142711028577 3 [(2, 5), (7, 1), (334421, 1), (5937419, 1), (55969451, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_334421
   · exact p_5937419
   · exact p_55969451
theorem p_2754001 : Nat.Prime 2754001 := by
 apply lucas 2754001 11 [(2, 4), (3, 4), (5, 3), (17, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_17
theorem p_5374451 : Nat.Prime 5374451 := by
 apply lucas 5374451 6 [(2, 1), (5, 2), (47, 1), (2287, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_47
   · exact p_2287
theorem p_494449493 : Nat.Prime 494449493 := by
 apply lucas 494449493 2 [(2, 2), (23, 1), (5374451, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_23
   · exact p_5374451
theorem p_95780971304117968576804958962278458132519337193897471 : Nat.Prime 95780971304117968576804958962278458132519337193897471 := by
 apply lucas 95780971304117968576804958962278458132519337193897471 12 [(2, 1), (3, 2), (5, 1), (89, 1), (109, 1), (3767, 1), (859109, 1), (2754001, 1), (494449493, 1), (24893748890142711028577, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_89
   · exact p_109
   · exact p_3767
   · exact p_859109
   · exact p_2754001
   · exact p_494449493
   · exact p_24893748890142711028577
theorem p_104331001 : Nat.Prime 104331001 := by
 apply lucas 104331001 23 [(2, 3), (3, 1), (5, 3), (83, 1), (419, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_83
   · exact p_419
theorem p_238461231167623 : Nat.Prime 238461231167623 := by
 apply lucas 238461231167623 3 [(2, 1), (3, 2), (43, 1), (2953, 1), (104331001, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_43
   · exact p_2953
   · exact p_104331001
theorem p_559973 : Nat.Prime 559973 := by
 apply lucas 559973 2 [(2, 2), (7, 2), (2857, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_2857
theorem p_1119947 : Nat.Prime 1119947 := by
 apply lucas 1119947 2 [(2, 1), (559973, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_559973
theorem p_40318093 : Nat.Prime 40318093 := by
 apply lucas 40318093 2 [(2, 2), (3, 2), (1119947, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_1119947
theorem p_19513957013 : Nat.Prime 19513957013 := by
 apply lucas 19513957013 2 [(2, 2), (11, 2), (40318093, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_11
   · exact p_40318093
theorem p_1561116561041 : Nat.Prime 1561116561041 := by
 apply lucas 1561116561041 3 [(2, 4), (5, 1), (19513957013, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_19513957013
theorem p_46046694084465337 : Nat.Prime 46046694084465337 := by
 apply lucas 46046694084465337 5 [(2, 3), (3, 1), (1229, 1), (1561116561041, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_1229
   · exact p_1561116561041
theorem p_704244479 : Nat.Prime 704244479 := by
 apply lucas 704244479 7 [(2, 1), (7, 1), (1427, 1), (35251, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_1427
   · exact p_35251
theorem p_1408488959 : Nat.Prime 1408488959 := by
 apply lucas 1408488959 11 [(2, 1), (704244479, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_704244479
theorem p_76122193415185701468063674596446887830278299 : Nat.Prime 76122193415185701468063674596446887830278299 := by
 apply lucas 76122193415185701468063674596446887830278299 2 [(2, 1), (23, 1), (107, 1), (1408488959, 1), (238461231167623, 1), (46046694084465337, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_23
   · exact p_107
   · exact p_1408488959
   · exact p_238461231167623
   · exact p_46046694084465337
theorem p_454079 : Nat.Prime 454079 := by
 apply lucas 454079 13 [(2, 1), (89, 1), (2551, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_89
   · exact p_2551
theorem p_191561942608236107294793378316417395352888735992643583 : Nat.Prime 191561942608236107294793378316417395352888735992643583 := by
 apply lucas 191561942608236107294793378316417395352888735992643583 5 [(2, 1), (17, 1), (163, 1), (454079, 1), (76122193415185701468063674596446887830278299, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_17
   · exact p_163
   · exact p_454079
   · exact p_76122193415185701468063674596446887830278299
theorem p_2828141 : Nat.Prime 2828141 := by
 apply lucas 2828141 2 [(2, 2), (5, 1), (7, 1), (20201, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_7
   · exact p_20201
theorem p_88294373 : Nat.Prime 88294373 := by
 apply lucas 88294373 2 [(2, 2), (3491, 1), (6323, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3491
   · exact p_6323
theorem p_8490103835920163 : Nat.Prime 8490103835920163 := by
 apply lucas 8490103835920163 2 [(2, 1), (17, 1), (2828141, 1), (88294373, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_17
   · exact p_2828141
   · exact p_88294373
theorem p_6804165460852921417490586533 : Nat.Prime 6804165460852921417490586533 := by
 apply lucas 6804165460852921417490586533 2 [(2, 2), (107, 1), (10151, 1), (184463, 1), (8490103835920163, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_107
   · exact p_10151
   · exact p_184463
   · exact p_8490103835920163
theorem p_62794057 : Nat.Prime 62794057 := by
 apply lucas 62794057 5 [(2, 3), (3, 1), (13, 1), (17, 1), (11839, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_13
   · exact p_17
   · exact p_11839
theorem p_81381097873 : Nat.Prime 81381097873 := by
 apply lucas 81381097873 5 [(2, 4), (3, 4), (62794057, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_62794057
theorem p_4231817089397 : Nat.Prime 4231817089397 := by
 apply lucas 4231817089397 2 [(2, 2), (13, 1), (81381097873, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_13
   · exact p_81381097873
theorem p_159288317697414449445239795719966584707604733 : Nat.Prime 159288317697414449445239795719966584707604733 := by
 apply lucas 159288317697414449445239795719966584707604733 5 [(2, 2), (3, 1), (461, 1), (4231817089397, 1), (6804165460852921417490586533, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_461
   · exact p_4231817089397
   · exact p_6804165460852921417490586533
theorem p_21284660289804011921643707610029814852144435133559239 : Nat.Prime 21284660289804011921643707610029814852144435133559239 := by
 apply lucas 21284660289804011921643707610029814852144435133559239 3 [(2, 1), (3, 3), (683, 1), (3623, 1), (159288317697414449445239795719966584707604733, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_683
   · exact p_3623
   · exact p_159288317697414449445239795719966584707604733
theorem p_383123885216472214589586736980536667338599832404066303 : Nat.Prime 383123885216472214589586736980536667338599832404066303 := by
 apply lucas 383123885216472214589586736980536667338599832404066303 3 [(2, 1), (3, 2), (21284660289804011921643707610029814852144435133559239, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_21284660289804011921643707610029814852144435133559239
theorem p_883889 : Nat.Prime 883889 := by
 apply lucas 883889 3 [(2, 4), (55243, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_55243
theorem p_2004660253 : Nat.Prime 2004660253 := by
 apply lucas 2004660253 6 [(2, 2), (3, 4), (7, 1), (883889, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_883889
theorem p_321201792901929139 : Nat.Prime 321201792901929139 := by
 apply lucas 321201792901929139 2 [(2, 1), (3, 1), (43, 1), (71, 1), (8747, 1), (2004660253, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_43
   · exact p_71
   · exact p_8747
   · exact p_2004660253
theorem p_25775801476794009546473 : Nat.Prime 25775801476794009546473 := by
 apply lucas 25775801476794009546473 3 [(2, 3), (7, 1), (1433, 1), (321201792901929139, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_1433
   · exact p_321201792901929139
theorem p_3150787 : Nat.Prime 3150787 := by
 apply lucas 3150787 5 [(2, 1), (3, 1), (47, 1), (11173, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_47
   · exact p_11173
theorem p_239459813 : Nat.Prime 239459813 := by
 apply lucas 239459813 2 [(2, 2), (19, 1), (3150787, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_19
   · exact p_3150787
theorem p_172823520843630086234521902907373 : Nat.Prime 172823520843630086234521902907373 := by
 apply lucas 172823520843630086234521902907373 2 [(2, 2), (7, 1), (239459813, 1), (25775801476794009546473, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_239459813
   · exact p_25775801476794009546473
theorem p_1102096631 : Nat.Prime 1102096631 := by
 apply lucas 1102096631 11 [(2, 1), (5, 1), (349, 1), (457, 1), (691, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_349
   · exact p_457
   · exact p_691
theorem p_3172233023961174853351485349283474958088694113906723 : Nat.Prime 3172233023961174853351485349283474958088694113906723 := by
 apply lucas 3172233023961174853351485349283474958088694113906723 2 [(2, 1), (3, 1), (26479, 1), (104831, 1), (1102096631, 1), (172823520843630086234521902907373, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_26479
   · exact p_104831
   · exact p_1102096631
   · exact p_172823520843630086234521902907373
theorem p_742302527606914915684247571732333140192754422654173183 : Nat.Prime 742302527606914915684247571732333140192754422654173183 := by
 apply lucas 742302527606914915684247571732333140192754422654173183 5 [(2, 1), (3, 2), (13, 1), (3172233023961174853351485349283474958088694113906723, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_13
   · exact p_3172233023961174853351485349283474958088694113906723
theorem p_593767 : Nat.Prime 593767 := by
 apply lucas 593767 3 [(2, 1), (3, 2), (32987, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_32987
theorem p_4808325167 : Nat.Prime 4808325167 := by
 apply lucas 4808325167 5 [(2, 1), (4049, 1), (593767, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_4049
   · exact p_593767
theorem p_2634859 : Nat.Prime 2634859 := by
 apply lucas 2634859 2 [(2, 1), (3, 2), (146381, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_146381
theorem p_40550480011 : Nat.Prime 40550480011 := by
 apply lucas 40550480011 3 [(2, 1), (3, 4), (5, 1), (19, 1), (2634859, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_19
   · exact p_2634859
theorem p_110702810430031 : Nat.Prime 110702810430031 := by
 apply lucas 110702810430031 3 [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (40550480011, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_7
   · exact p_13
   · exact p_40550480011
theorem p_107468295714886354243 : Nat.Prime 107468295714886354243 := by
 apply lucas 107468295714886354243 2 [(2, 1), (3, 1), (137, 1), (1181, 1), (110702810430031, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_137
   · exact p_1181
   · exact p_110702810430031
theorem p_7565498950536946877565740039214292913 : Nat.Prime 7565498950536946877565740039214292913 := by
 apply lucas 7565498950536946877565740039214292913 3 [(2, 4), (7, 1), (37, 1), (3533, 1), (4808325167, 1), (107468295714886354243, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_37
   · exact p_3533
   · exact p_4808325167
   · exact p_107468295714886354243
theorem p_18548653 : Nat.Prime 18548653 := by
 apply lucas 18548653 5 [(2, 2), (3, 1), (43, 1), (103, 1), (349, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_43
   · exact p_103
   · exact p_349
theorem p_445167673 : Nat.Prime 445167673 := by
 apply lucas 445167673 5 [(2, 3), (3, 1), (18548653, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_18548653
theorem p_1532495175490478845067883634352174068575397307809267711 : Nat.Prime 1532495175490478845067883634352174068575397307809267711 := by
 apply lucas 1532495175490478845067883634352174068575397307809267711 3 [(2, 1), (3, 1), (5, 1), (7, 1), (53, 1), (40883, 1), (445167673, 1), (7565498950536946877565740039214292913, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_7
   · exact p_53
   · exact p_40883
   · exact p_445167673
   · exact p_7565498950536946877565740039214292913
theorem p_25230553 : Nat.Prime 25230553 := by
 apply lucas 25230553 5 [(2, 3), (3, 1), (73, 1), (14401, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_73
   · exact p_14401
theorem p_403688849 : Nat.Prime 403688849 := by
 apply lucas 403688849 3 [(2, 4), (25230553, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_25230553
theorem p_2352881 : Nat.Prime 2352881 := by
 apply lucas 2352881 6 [(2, 4), (5, 1), (29411, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_29411
theorem p_1883256733 : Nat.Prime 1883256733 := by
 apply lucas 1883256733 5 [(2, 2), (3, 2), (7, 1), (89, 1), (83969, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_89
   · exact p_83969
theorem p_141794527526328737 : Nat.Prime 141794527526328737 := by
 apply lucas 141794527526328737 3 [(2, 5), (2352881, 1), (1883256733, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_2352881
   · exact p_1883256733
theorem p_228963478446409860140614853 : Nat.Prime 228963478446409860140614853 := by
 apply lucas 228963478446409860140614853 2 [(2, 2), (403688849, 1), (141794527526328737, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_403688849
   · exact p_141794527526328737
theorem p_151115895774630507692805802981 : Nat.Prime 151115895774630507692805802981 := by
 apply lucas 151115895774630507692805802981 2 [(2, 2), (3, 1), (5, 1), (11, 1), (228963478446409860140614853, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_11
   · exact p_228963478446409860140614853
theorem p_724209528473 : Nat.Prime 724209528473 := by
 apply lucas 724209528473 3 [(2, 3), (61, 1), (12343, 1), (120233, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_61
   · exact p_12343
   · exact p_120233
theorem p_16949627 : Nat.Prime 16949627 := by
 apply lucas 16949627 2 [(2, 1), (37, 1), (199, 1), (1151, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_37
   · exact p_199
   · exact p_1151
theorem p_3064991081731777716716694014686537110102494697828122623 : Nat.Prime 3064991081731777716716694014686537110102494697828122623 := by
 apply lucas 3064991081731777716716694014686537110102494697828122623 3 [(2, 1), (3, 1), (7, 1), (39341, 1), (16949627, 1), (724209528473, 1), (151115895774630507692805802981, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_39341
   · exact p_16949627
   · exact p_724209528473
   · exact p_151115895774630507692805802981
theorem p_395141 : Nat.Prime 395141 := by
 apply lucas 395141 3 [(2, 2), (5, 1), (23, 1), (859, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_23
   · exact p_859
theorem p_2370847 : Nat.Prime 2370847 := by
 apply lucas 2370847 3 [(2, 1), (3, 1), (395141, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_395141
theorem p_20863429 : Nat.Prime 20863429 := by
 apply lucas 20863429 2 [(2, 2), (3, 1), (43, 1), (40433, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_43
   · exact p_40433
theorem p_88936792048633 : Nat.Prime 88936792048633 := by
 apply lucas 88936792048633 15 [(2, 3), (3, 1), (11, 1), (67, 1), (241, 1), (20863429, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_11
   · exact p_67
   · exact p_241
   · exact p_20863429
theorem p_146270796150361300199557 : Nat.Prime 146270796150361300199557 := by
 apply lucas 146270796150361300199557 5 [(2, 2), (3, 1), (1171, 1), (117041, 1), (88936792048633, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_1171
   · exact p_117041
   · exact p_88936792048633
theorem p_660853 : Nat.Prime 660853 := by
 apply lucas 660853 6 [(2, 2), (3, 3), (29, 1), (211, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_29
   · exact p_211
theorem p_622900024263683747123475057312612214502767 : Nat.Prime 622900024263683747123475057312612214502767 := by
 apply lucas 622900024263683747123475057312612214502767 3 [(2, 1), (3, 2), (31, 1), (4871, 1), (660853, 1), (2370847, 1), (146270796150361300199557, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_31
   · exact p_4871
   · exact p_660853
   · exact p_2370847
   · exact p_146270796150361300199557
theorem p_3247800726510847057501798948827960086417427139 : Nat.Prime 3247800726510847057501798948827960086417427139 := by
 apply lucas 3247800726510847057501798948827960086417427139 2 [(2, 1), (3, 1), (11, 1), (79, 1), (622900024263683747123475057312612214502767, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_11
   · exact p_79
   · exact p_622900024263683747123475057312612214502767
theorem p_4626043 : Nat.Prime 4626043 := by
 apply lucas 4626043 2 [(2, 1), (3, 1), (89, 1), (8663, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_89
   · exact p_8663
theorem p_55512517 : Nat.Prime 55512517 := by
 apply lucas 55512517 2 [(2, 2), (3, 1), (4626043, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_4626043
theorem p_6129982163463555430774932117031404988667342367099961343 : Nat.Prime 6129982163463555430774932117031404988667342367099961343 := by
 apply lucas 6129982163463555430774932117031404988667342367099961343 5 [(2, 1), (17, 1), (55512517, 1), (3247800726510847057501798948827960086417427139, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_17
   · exact p_55512517
   · exact p_3247800726510847057501798948827960086417427139
theorem p_1051829 : Nat.Prime 1051829 := by
 apply lucas 1051829 2 [(2, 2), (262957, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_262957
theorem p_3741650265121 : Nat.Prime 3741650265121 := by
 apply lucas 3741650265121 7 [(2, 5), (3, 1), (5, 1), (7411, 1), (1051829, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_7411
   · exact p_1051829
theorem p_63917411 : Nat.Prime 63917411 := by
 apply lucas 63917411 2 [(2, 1), (5, 1), (1291, 1), (4951, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_1291
   · exact p_4951
theorem p_669491539 : Nat.Prime 669491539 := by
 apply lucas 669491539 2 [(2, 1), (3, 1), (1783, 1), (62581, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_1783
   · exact p_62581
theorem p_634778988356641537187 : Nat.Prime 634778988356641537187 := by
 apply lucas 634778988356641537187 2 [(2, 1), (7417, 1), (63917411, 1), (669491539, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7417
   · exact p_63917411
   · exact p_669491539
theorem p_34278065371258643008099 : Nat.Prime 34278065371258643008099 := by
 apply lucas 34278065371258643008099 2 [(2, 1), (3, 3), (634778988356641537187, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_634778988356641537187
theorem p_484676669 : Nat.Prime 484676669 := by
 apply lucas 484676669 2 [(2, 2), (7, 1), (229, 1), (269, 1), (281, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_229
   · exact p_269
   · exact p_281
theorem p_32958013493 : Nat.Prime 32958013493 := by
 apply lucas 32958013493 2 [(2, 2), (17, 1), (484676669, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_17
   · exact p_484676669
theorem p_792731 : Nat.Prime 792731 := by
 apply lucas 792731 2 [(2, 1), (5, 1), (79273, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_79273
theorem p_11493716556491378844537461857180968485629679215168192511 : Nat.Prime 11493716556491378844537461857180968485629679215168192511 := by
 apply lucas 11493716556491378844537461857180968485629679215168192511 7 [(2, 1), (5, 1), (7, 3), (792731, 1), (32958013493, 1), (3741650265121, 1), (34278065371258643008099, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_7
   · exact p_792731
   · exact p_32958013493
   · exact p_3741650265121
   · exact p_34278065371258643008099
theorem p_105305413 : Nat.Prime 105305413 := by
 apply lucas 105305413 2 [(2, 2), (3, 1), (17, 1), (389, 1), (1327, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_17
   · exact p_389
   · exact p_1327
theorem p_680213 : Nat.Prime 680213 := by
 apply lucas 680213 2 [(2, 2), (13, 1), (103, 1), (127, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_13
   · exact p_103
   · exact p_127
theorem p_1529441894527 : Nat.Prime 1529441894527 := by
 apply lucas 1529441894527 3 [(2, 1), (3, 1), (7, 1), (13, 1), (109, 1), (157, 1), (191, 1), (857, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_13
   · exact p_109
   · exact p_157
   · exact p_191
   · exact p_857
theorem p_163430677 : Nat.Prime 163430677 := by
 apply lucas 163430677 2 [(2, 2), (3, 3), (109, 1), (13883, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_109
   · exact p_13883
theorem p_4902920311 : Nat.Prime 4902920311 := by
 apply lucas 4902920311 11 [(2, 1), (3, 1), (5, 1), (163430677, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_163430677
theorem p_4855679 : Nat.Prime 4855679 := by
 apply lucas 4855679 11 [(2, 1), (19, 1), (127781, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_19
   · exact p_127781
theorem p_35828851237024599243317144389993 : Nat.Prime 35828851237024599243317144389993 := by
 apply lucas 35828851237024599243317144389993 5 [(2, 3), (3, 1), (41, 1), (4855679, 1), (4902920311, 1), (1529441894527, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_41
   · exact p_4855679
   · exact p_4902920311
   · exact p_1529441894527
theorem p_30270593043229516433875835897738512701328587815632451 : Nat.Prime 30270593043229516433875835897738512701328587815632451 := by
 apply lucas 30270593043229516433875835897738512701328587815632451 2 [(2, 1), (5, 2), (419, 1), (563, 1), (680213, 1), (105305413, 1), (35828851237024599243317144389993, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_419
   · exact p_563
   · exact p_680213
   · exact p_105305413
   · exact p_35828851237024599243317144389993
theorem p_24519180365015908311439427077168195288076156130662285311 : Nat.Prime 24519180365015908311439427077168195288076156130662285311 := by
 apply lucas 24519180365015908311439427077168195288076156130662285311 15 [(2, 1), (3, 4), (5, 1), (30270593043229516433875835897738512701328587815632451, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_30270593043229516433875835897738512701328587815632451
theorem p_10675039 : Nat.Prime 10675039 := by
 apply lucas 10675039 3 [(2, 1), (3, 1), (11, 1), (161743, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_11
   · exact p_161743
theorem p_36124331977 : Nat.Prime 36124331977 := by
 apply lucas 36124331977 5 [(2, 3), (3, 2), (47, 1), (10675039, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_47
   · exact p_10675039
theorem p_23198507 : Nat.Prime 23198507 := by
 apply lucas 23198507 2 [(2, 1), (17, 1), (19, 1), (35911, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_17
   · exact p_19
   · exact p_35911
theorem p_87665161 : Nat.Prime 87665161 := by
 apply lucas 87665161 7 [(2, 3), (3, 1), (5, 1), (11, 1), (66413, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_11
   · exact p_66413
theorem p_752117 : Nat.Prime 752117 := by
 apply lucas 752117 2 [(2, 2), (188029, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_188029
theorem p_17819586331 : Nat.Prime 17819586331 := by
 apply lucas 17819586331 2 [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (1151, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_7
   · exact p_13
   · exact p_53
   · exact p_107
   · exact p_1151
theorem p_37580368330285686509 : Nat.Prime 37580368330285686509 := by
 apply lucas 37580368330285686509 2 [(2, 2), (701, 1), (752117, 1), (17819586331, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_701
   · exact p_752117
   · exact p_17819586331
theorem p_526125156623999611127 : Nat.Prime 526125156623999611127 := by
 apply lucas 526125156623999611127 5 [(2, 1), (7, 1), (37580368330285686509, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_37580368330285686509
theorem p_365737384517285199117125849876603293 : Nat.Prime 365737384517285199117125849876603293 := by
 apply lucas 365737384517285199117125849876603293 5 [(2, 2), (3, 1), (11, 1), (13, 1), (4621, 1), (87665161, 1), (526125156623999611127, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_11
   · exact p_13
   · exact p_4621
   · exact p_87665161
   · exact p_526125156623999611127
theorem p_5851798152276563185874013598025652689 : Nat.Prime 5851798152276563185874013598025652689 := by
 apply lucas 5851798152276563185874013598025652689 3 [(2, 4), (365737384517285199117125849876603293, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_365737384517285199117125849876603293
theorem p_49039857307708443467467104868809891514614158674165235711 : Nat.Prime 49039857307708443467467104868809891514614158674165235711 := by
 apply lucas 49039857307708443467467104868809891514614158674165235711 7 [(2, 1), (5, 1), (23198507, 1), (36124331977, 1), (5851798152276563185874013598025652689, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_23198507
   · exact p_36124331977
   · exact p_5851798152276563185874013598025652689
theorem p_421497848977 : Nat.Prime 421497848977 := by
 apply lucas 421497848977 11 [(2, 4), (3, 1), (149, 1), (457, 1), (128959, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_149
   · exact p_457
   · exact p_128959
theorem p_2238023 : Nat.Prime 2238023 := by
 apply lucas 2238023 5 [(2, 1), (439, 1), (2549, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_439
   · exact p_2549
theorem p_4476047 : Nat.Prime 4476047 := by
 apply lucas 4476047 5 [(2, 1), (2238023, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_2238023
theorem p_16230146423 : Nat.Prime 16230146423 := by
 apply lucas 16230146423 5 [(2, 1), (7, 2), (37, 1), (4476047, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_37
   · exact p_4476047
theorem p_479633287092497 : Nat.Prime 479633287092497 := by
 apply lucas 479633287092497 3 [(2, 4), (1847, 1), (16230146423, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_1847
   · exact p_16230146423
theorem p_161258454352595329550250623368541 : Nat.Prime 161258454352595329550250623368541 := by
 apply lucas 161258454352595329550250623368541 2 [(2, 2), (5, 1), (39883, 1), (421497848977, 1), (479633287092497, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_39883
   · exact p_421497848977
   · exact p_479633287092497
theorem p_719126971 : Nat.Prime 719126971 := by
 apply lucas 719126971 3 [(2, 1), (3, 1), (5, 1), (23, 1), (463, 1), (2251, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_23
   · exact p_463
   · exact p_2251
theorem p_97375544889169 : Nat.Prime 97375544889169 := by
 apply lucas 97375544889169 11 [(2, 4), (3, 1), (7, 1), (13, 1), (31, 1), (719126971, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_13
   · exact p_31
   · exact p_719126971
theorem p_156151733 : Nat.Prime 156151733 := by
 apply lucas 156151733 2 [(2, 2), (11, 1), (17, 1), (208759, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_11
   · exact p_17
   · exact p_208759
theorem p_73559785961562665200536043302846502798676813784874483711 : Nat.Prime 73559785961562665200536043302846502798676813784874483711 := by
 apply lucas 73559785961562665200536043302846502798676813784874483711 15 [(2, 1), (3, 1), (5, 1), (156151733, 1), (97375544889169, 1), (161258454352595329550250623368541, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_156151733
   · exact p_97375544889169
   · exact p_161258454352595329550250623368541
theorem p_466723 : Nat.Prime 466723 := by
 apply lucas 466723 3 [(2, 1), (3, 4), (43, 1), (67, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_43
   · exact p_67
theorem p_1237689655457 : Nat.Prime 1237689655457 := by
 apply lucas 1237689655457 3 [(2, 5), (79, 1), (1049, 1), (466723, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_79
   · exact p_1049
   · exact p_466723
theorem p_719153111 : Nat.Prime 719153111 := by
 apply lucas 719153111 17 [(2, 1), (5, 1), (13, 1), (47, 1), (117701, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_13
   · exact p_47
   · exact p_117701
theorem p_347527864278307 : Nat.Prime 347527864278307 := by
 apply lucas 347527864278307 3 [(2, 1), (3, 4), (19, 1), (157, 1), (719153111, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_19
   · exact p_157
   · exact p_719153111
theorem p_148470929 : Nat.Prime 148470929 := by
 apply lucas 148470929 3 [(2, 4), (17, 1), (67, 1), (8147, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_17
   · exact p_67
   · exact p_8147
theorem p_2868511 : Nat.Prime 2868511 := by
 apply lucas 2868511 3 [(2, 1), (3, 1), (5, 1), (95617, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_95617
theorem p_5962466902234067 : Nat.Prime 5962466902234067 := by
 apply lucas 5962466902234067 6 [(2, 1), (7, 1), (2868511, 1), (148470929, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_2868511
   · exact p_148470929
theorem p_55069344309033842813 : Nat.Prime 55069344309033842813 := by
 apply lucas 55069344309033842813 2 [(2, 2), (2309, 1), (5962466902234067, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_2309
   · exact p_5962466902234067
theorem p_196159429230744565423288778315099363249653382320700260351 : Nat.Prime 196159429230744565423288778315099363249653382320700260351 := by
 apply lucas 196159429230744565423288778315099363249653382320700260351 7 [(2, 1), (3, 1), (5, 2), (7, 1), (809, 1), (9749, 1), (1237689655457, 1), (347527864278307, 1), (55069344309033842813, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_7
   · exact p_809
   · exact p_9749
   · exact p_1237689655457
   · exact p_347527864278307
   · exact p_55069344309033842813
theorem p_12078893521 : Nat.Prime 12078893521 := by
 apply lucas 12078893521 19 [(2, 4), (3, 2), (5, 1), (1987, 1), (8443, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_1987
   · exact p_8443
theorem p_483155740841 : Nat.Prime 483155740841 := by
 apply lucas 483155740841 3 [(2, 3), (5, 1), (12078893521, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_12078893521
theorem p_14661435623674646049823 : Nat.Prime 14661435623674646049823 := by
 apply lucas 14661435623674646049823 3 [(2, 1), (3, 2), (47, 1), (5839, 1), (6143, 1), (483155740841, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_47
   · exact p_5839
   · exact p_6143
   · exact p_483155740841
theorem p_898013 : Nat.Prime 898013 := by
 apply lucas 898013 3 [(2, 2), (23, 1), (43, 1), (227, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_23
   · exact p_43
   · exact p_227
theorem p_24833218385654721823730930028802571171 : Nat.Prime 24833218385654721823730930028802571171 := by
 apply lucas 24833218385654721823730930028802571171 2 [(2, 1), (5, 1), (163, 1), (521, 1), (2221, 1), (898013, 1), (14661435623674646049823, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_163
   · exact p_521
   · exact p_2221
   · exact p_898013
   · exact p_14661435623674646049823
theorem p_28955532637673405646470264413583797985387 : Nat.Prime 28955532637673405646470264413583797985387 := by
 apply lucas 28955532637673405646470264413583797985387 2 [(2, 1), (11, 1), (53, 1), (24833218385654721823730930028802571171, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_11
   · exact p_53
   · exact p_24833218385654721823730930028802571171
theorem p_588779 : Nat.Prime 588779 := by
 apply lucas 588779 2 [(2, 1), (17, 1), (17317, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_17
   · exact p_17317
theorem p_425828523961 : Nat.Prime 425828523961 := by
 apply lucas 425828523961 46 [(2, 3), (3, 2), (5, 1), (7, 2), (41, 1), (588779, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_7
   · exact p_41
   · exact p_588779
theorem p_392318858461664760146587022622586459041613134233813884927 : Nat.Prime 392318858461664760146587022622586459041613134233813884927 := by
 apply lucas 392318858461664760146587022622586459041613134233813884927 3 [(2, 1), (3, 1), (5303, 1), (425828523961, 1), (28955532637673405646470264413583797985387, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5303
   · exact p_425828523961
   · exact p_28955532637673405646470264413583797985387
theorem p_133739245203807829 : Nat.Prime 133739245203807829 := by
 apply lucas 133739245203807829 2 [(2, 2), (3, 1), (13, 1), (29, 1), (1489, 1), (63587, 1), (312229, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_13
   · exact p_29
   · exact p_1489
   · exact p_63587
   · exact p_312229
theorem p_99498850477279417547320999 : Nat.Prime 99498850477279417547320999 := by
 apply lucas 99498850477279417547320999 3 [(2, 1), (3, 1), (2617, 1), (47381, 1), (133739245203807829, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_2617
   · exact p_47381
   · exact p_133739245203807829
theorem p_28271189048477 : Nat.Prime 28271189048477 := by
 apply lucas 28271189048477 2 [(2, 2), (11, 1), (53, 1), (104473, 1), (116041, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_11
   · exact p_53
   · exact p_104473
   · exact p_116041
theorem p_508881402872587 : Nat.Prime 508881402872587 := by
 apply lucas 508881402872587 2 [(2, 1), (3, 2), (28271189048477, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_28271189048477
theorem p_664789 : Nat.Prime 664789 := by
 apply lucas 664789 6 [(2, 2), (3, 1), (55399, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_55399
theorem p_298851961 : Nat.Prime 298851961 := by
 apply lucas 298851961 13 [(2, 3), (3, 1), (5, 1), (11, 1), (29, 1), (37, 1), (211, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_11
   · exact p_29
   · exact p_37
   · exact p_211
theorem p_784637716917626104708649838356918117506430365614087339007 : Nat.Prime 784637716917626104708649838356918117506430365614087339007 := by
 apply lucas 784637716917626104708649838356918117506430365614087339007 3 [(2, 1), (3, 1), (13, 1), (664789, 1), (298851961, 1), (508881402872587, 1), (99498850477279417547320999, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_13
   · exact p_664789
   · exact p_298851961
   · exact p_508881402872587
   · exact p_99498850477279417547320999
theorem p_23427713 : Nat.Prime 23427713 := by
 apply lucas 23427713 3 [(2, 7), (7, 1), (11, 1), (2377, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_11
   · exact p_2377
theorem p_3142507 : Nat.Prime 3142507 := by
 apply lucas 3142507 2 [(2, 1), (3, 1), (137, 1), (3823, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_137
   · exact p_3823
theorem p_46397198925731 : Nat.Prime 46397198925731 := by
 apply lucas 46397198925731 2 [(2, 1), (5, 1), (23, 2), (2791, 1), (3142507, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_23
   · exact p_2791
   · exact p_3142507
theorem p_1272678723161 : Nat.Prime 1272678723161 := by
 apply lucas 1272678723161 3 [(2, 3), (5, 1), (13, 1), (31, 1), (251, 1), (314543, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_13
   · exact p_31
   · exact p_251
   · exact p_314543
theorem p_2545357446323 : Nat.Prime 2545357446323 := by
 apply lucas 2545357446323 2 [(2, 1), (1272678723161, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_1272678723161
theorem p_264717174417593 : Nat.Prime 264717174417593 := by
 apply lucas 264717174417593 3 [(2, 3), (13, 1), (2545357446323, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_13
   · exact p_2545357446323
theorem p_63137183491 : Nat.Prime 63137183491 := by
 apply lucas 63137183491 3 [(2, 1), (3, 2), (5, 1), (17, 1), (1229, 1), (33577, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_17
   · exact p_1229
   · exact p_33577
theorem p_33426993628845240599114327 : Nat.Prime 33426993628845240599114327 := by
 apply lucas 33426993628845240599114327 5 [(2, 1), (63137183491, 1), (264717174417593, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_63137183491
   · exact p_264717174417593
theorem p_1569274685557831877536611697140413973487062932590501560319 : Nat.Prime 1569274685557831877536611697140413973487062932590501560319 := by
 apply lucas 1569274685557831877536611697140413973487062932590501560319 3 [(2, 1), (3, 1), (69661, 1), (103333, 1), (23427713, 1), (46397198925731, 1), (33426993628845240599114327, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_69661
   · exact p_103333
   · exact p_23427713
   · exact p_46397198925731
   · exact p_33426993628845240599114327
theorem p_3740333985991 : Nat.Prime 3740333985991 := by
 apply lucas 3740333985991 14 [(2, 1), (3, 5), (5, 1), (7, 1), (47, 1), (61, 1), (76697, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_7
   · exact p_47
   · exact p_61
   · exact p_76697
theorem p_22165219200982667 : Nat.Prime 22165219200982667 := by
 apply lucas 22165219200982667 2 [(2, 1), (2963, 1), (3740333985991, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_2963
   · exact p_3740333985991
theorem p_8567617 : Nat.Prime 8567617 := by
 apply lucas 8567617 10 [(2, 6), (3, 1), (44623, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_44623
theorem p_3118612589 : Nat.Prime 3118612589 := by
 apply lucas 3118612589 2 [(2, 2), (7, 1), (13, 1), (8567617, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_13
   · exact p_8567617
theorem p_755767 : Nat.Prime 755767 := by
 apply lucas 755767 3 [(2, 1), (3, 2), (11, 2), (347, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_11
   · exact p_347
theorem p_19758519079272320806535638149311371411 : Nat.Prime 19758519079272320806535638149311371411 := by
 apply lucas 19758519079272320806535638149311371411 7 [(2, 1), (3, 1), (5, 1), (7, 1), (1801, 1), (755767, 1), (3118612589, 1), (22165219200982667, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_7
   · exact p_1801
   · exact p_755767
   · exact p_3118612589
   · exact p_22165219200982667
theorem p_2072029 : Nat.Prime 2072029 := by
 apply lucas 2072029 2 [(2, 2), (3, 1), (7, 1), (17, 1), (1451, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_17
   · exact p_1451
theorem p_4214506987 : Nat.Prime 4214506987 := by
 apply lucas 4214506987 2 [(2, 1), (3, 2), (113, 1), (2072029, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_113
   · exact p_2072029
theorem p_499634500274196017489099533468659144301269291943 : Nat.Prime 499634500274196017489099533468659144301269291943 := by
 apply lucas 499634500274196017489099533468659144301269291943 3 [(2, 1), (3, 1), (4214506987, 1), (19758519079272320806535638149311371411, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_4214506987
   · exact p_19758519079272320806535638149311371411
theorem p_125633873 : Nat.Prime 125633873 := by
 apply lucas 125633873 3 [(2, 4), (7, 1), (13, 1), (86287, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_13
   · exact p_86287
theorem p_3138550867693340381916565483608038620771716998138339261951 : Nat.Prime 3138550867693340381916565483608038620771716998138339261951 := by
 apply lucas 3138550867693340381916565483608038620771716998138339261951 7 [(2, 1), (5, 2), (125633873, 1), (499634500274196017489099533468659144301269291943, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_125633873
   · exact p_499634500274196017489099533468659144301269291943
theorem p_1222561 : Nat.Prime 1222561 := by
 apply lucas 1222561 11 [(2, 5), (3, 3), (5, 1), (283, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_283
theorem p_38246623 : Nat.Prime 38246623 := by
 apply lucas 38246623 3 [(2, 1), (3, 1), (31, 1), (205627, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_31
   · exact p_205627
theorem p_4283621777 : Nat.Prime 4283621777 := by
 apply lucas 4283621777 3 [(2, 4), (7, 1), (38246623, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_38246623
theorem p_41895911386487177 : Nat.Prime 41895911386487177 := by
 apply lucas 41895911386487177 3 [(2, 3), (1222561, 1), (4283621777, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_1222561
   · exact p_4283621777
theorem p_441179 : Nat.Prime 441179 := by
 apply lucas 441179 2 [(2, 1), (220589, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_220589
theorem p_76218503 : Nat.Prime 76218503 := by
 apply lucas 76218503 5 [(2, 1), (6079, 1), (6269, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_6079
   · exact p_6269
theorem p_44968916771 : Nat.Prime 44968916771 := by
 apply lucas 44968916771 6 [(2, 1), (5, 1), (59, 1), (76218503, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_59
   · exact p_76218503
theorem p_5275393564239553 : Nat.Prime 5275393564239553 := by
 apply lucas 5275393564239553 17 [(2, 6), (3, 1), (13, 1), (47, 1), (44968916771, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_13
   · exact p_47
   · exact p_44968916771
theorem p_84406297027832849 : Nat.Prime 84406297027832849 := by
 apply lucas 84406297027832849 3 [(2, 4), (5275393564239553, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5275393564239553
theorem p_13816580376594948931550390639 : Nat.Prime 13816580376594948931550390639 := by
 apply lucas 13816580376594948931550390639 7 [(2, 1), (31, 1), (149, 1), (317, 1), (55897, 1), (84406297027832849, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_31
   · exact p_149
   · exact p_317
   · exact p_55897
   · exact p_84406297027832849
theorem p_3072431 : Nat.Prime 3072431 := by
 apply lucas 3072431 26 [(2, 1), (5, 1), (307243, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_307243
theorem p_169801959452167982162849193045493637 : Nat.Prime 169801959452167982162849193045493637 := by
 apply lucas 169801959452167982162849193045493637 2 [(2, 2), (3072431, 1), (13816580376594948931550390639, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3072431
   · exact p_13816580376594948931550390639
theorem p_6277101735386680763835789423207661580399076950762946822143 : Nat.Prime 6277101735386680763835789423207661580399076950762946822143 := by
 apply lucas 6277101735386680763835789423207661580399076950762946822143 5 [(2, 1), (441179, 1), (41895911386487177, 1), (169801959452167982162849193045493637, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_441179
   · exact p_41895911386487177
   · exact p_169801959452167982162849193045493637
theorem p_5009857 : Nat.Prime 5009857 := by
 apply lucas 5009857 5 [(2, 6), (3, 1), (97, 1), (269, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_97
   · exact p_269
theorem p_615617 : Nat.Prime 615617 := by
 apply lucas 615617 3 [(2, 6), (9619, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_9619
theorem p_9992535083581 : Nat.Prime 9992535083581 := by
 apply lucas 9992535083581 10 [(2, 2), (3, 1), (5, 1), (7, 2), (5521, 1), (615617, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_7
   · exact p_5521
   · exact p_615617
theorem p_469631 : Nat.Prime 469631 := by
 apply lucas 469631 13 [(2, 1), (5, 1), (7, 1), (6709, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_7
   · exact p_6709
theorem p_5249130496079 : Nat.Prime 5249130496079 := by
 apply lucas 5249130496079 13 [(2, 1), (7, 1), (397, 1), (2011, 1), (469631, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_397
   · exact p_2011
   · exact p_469631
theorem p_104904241280728692515557799 : Nat.Prime 104904241280728692515557799 := by
 apply lucas 104904241280728692515557799 11 [(2, 1), (5249130496079, 1), (9992535083581, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5249130496079
   · exact p_9992535083581
theorem p_113191166365463100671296047229062715753 : Nat.Prime 113191166365463100671296047229062715753 := by
 apply lucas 113191166365463100671296047229062715753 17 [(2, 3), (3, 1), (7, 2), (79, 1), (257, 1), (45191, 1), (104904241280728692515557799, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_79
   · exact p_257
   · exact p_45191
   · exact p_104904241280728692515557799
theorem p_2709276373 : Nat.Prime 2709276373 := by
 apply lucas 2709276373 2 [(2, 2), (3, 2), (11, 1), (31, 1), (83, 1), (2659, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_11
   · exact p_31
   · exact p_83
   · exact p_2659
theorem p_10984928036926691336701997666647136901195891571329817640951 : Nat.Prime 10984928036926691336701997666647136901195891571329817640951 := by
 apply lucas 10984928036926691336701997666647136901195891571329817640951 7 [(2, 1), (5, 2), (11, 1), (13, 1), (5009857, 1), (2709276373, 1), (113191166365463100671296047229062715753, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_11
   · exact p_13
   · exact p_5009857
   · exact p_2709276373
   · exact p_113191166365463100671296047229062715753
theorem p_8770607 : Nat.Prime 8770607 := by
 apply lucas 8770607 5 [(2, 1), (13, 1), (17, 1), (19843, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_13
   · exact p_17
   · exact p_19843
theorem p_649024919 : Nat.Prime 649024919 := by
 apply lucas 649024919 7 [(2, 1), (37, 1), (8770607, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_37
   · exact p_8770607
theorem p_79367390748842957 : Nat.Prime 79367390748842957 := by
 apply lucas 79367390748842957 2 [(2, 2), (97, 1), (271, 1), (1163, 1), (649024919, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_97
   · exact p_271
   · exact p_1163
   · exact p_649024919
theorem p_27629999 : Nat.Prime 27629999 := by
 apply lucas 27629999 11 [(2, 1), (11, 1), (17, 1), (73877, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_11
   · exact p_17
   · exact p_73877
theorem p_48719977236701 : Nat.Prime 48719977236701 := by
 apply lucas 48719977236701 2 [(2, 2), (5, 2), (7, 1), (11, 1), (229, 1), (27629999, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_7
   · exact p_11
   · exact p_229
   · exact p_27629999
theorem p_97439954473403 : Nat.Prime 97439954473403 := by
 apply lucas 97439954473403 2 [(2, 1), (48719977236701, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_48719977236701
theorem p_229315371117649789609593900010440493 : Nat.Prime 229315371117649789609593900010440493 := by
 apply lucas 229315371117649789609593900010440493 2 [(2, 2), (3, 1), (7, 1), (353, 1), (97439954473403, 1), (79367390748842957, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_353
   · exact p_97439954473403
   · exact p_79367390748842957
theorem p_43664667945836925123613675480546467789200366890421 : Nat.Prime 43664667945836925123613675480546467789200366890421 := by
 apply lucas 43664667945836925123613675480546467789200366890421 2 [(2, 2), (5, 1), (19, 1), (41, 1), (107, 1), (347, 1), (329167, 1), (229315371117649789609593900010440493, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_19
   · exact p_41
   · exact p_107
   · exact p_347
   · exact p_329167
   · exact p_229315371117649789609593900010440493
theorem p_25108406941546723055002875325909727163167115307467208130527 : Nat.Prime 25108406941546723055002875325909727163167115307467208130527 := by
 apply lucas 25108406941546723055002875325909727163167115307467208130527 3 [(2, 1), (3, 1), (7, 1), (71, 1), (192833, 1), (43664667945836925123613675480546467789200366890421, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_71
   · exact p_192833
   · exact p_43664667945836925123613675480546467789200366890421
theorem p_16784826292417 : Nat.Prime 16784826292417 := by
 apply lucas 16784826292417 5 [(2, 6), (3, 1), (7, 1), (13, 1), (23, 1), (151, 1), (163, 1), (1697, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_13
   · exact p_23
   · exact p_151
   · exact p_163
   · exact p_1697
theorem p_2832041 : Nat.Prime 2832041 := by
 apply lucas 2832041 3 [(2, 3), (5, 1), (101, 1), (701, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_101
   · exact p_701
theorem p_5664083 : Nat.Prime 5664083 := by
 apply lucas 5664083 2 [(2, 1), (2832041, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_2832041
theorem p_5001666857612379864524711 : Nat.Prime 5001666857612379864524711 := by
 apply lucas 5001666857612379864524711 13 [(2, 1), (5, 1), (5261, 1), (5664083, 1), (16784826292417, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_5261
   · exact p_5664083
   · exact p_16784826292417
theorem p_40763584889540895895876394651 : Nat.Prime 40763584889540895895876394651 := by
 apply lucas 40763584889540895895876394651 2 [(2, 1), (5, 2), (163, 1), (5001666857612379864524711, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_163
   · exact p_5001666857612379864524711
theorem p_3341251 : Nat.Prime 3341251 := by
 apply lucas 3341251 2 [(2, 1), (3, 5), (5, 4), (11, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_11
theorem p_12939866287 : Nat.Prime 12939866287 := by
 apply lucas 12939866287 6 [(2, 1), (3, 1), (19, 1), (23, 1), (1327, 1), (3719, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_19
   · exact p_23
   · exact p_1327
   · exact p_3719
theorem p_109160711997133 : Nat.Prime 109160711997133 := by
 apply lucas 109160711997133 2 [(2, 2), (3, 1), (19, 1), (37, 1), (12939866287, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_19
   · exact p_37
   · exact p_12939866287
theorem p_4069333 : Nat.Prime 4069333 := by
 apply lucas 4069333 6 [(2, 2), (3, 3), (41, 1), (919, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_41
   · exact p_919
theorem p_50216813883093446110686315385661331328671197545528528207871 : Nat.Prime 50216813883093446110686315385661331328671197545528528207871 := by
 apply lucas 50216813883093446110686315385661331328671197545528528207871 11 [(2, 1), (5, 1), (83, 1), (3341251, 1), (4069333, 1), (109160711997133, 1), (40763584889540895895876394651, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_83
   · exact p_3341251
   · exact p_4069333
   · exact p_109160711997133
   · exact p_40763584889540895895876394651
theorem p_2504669 : Nat.Prime 2504669 := by
 apply lucas 2504669 2 [(2, 2), (59, 1), (10613, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_59
   · exact p_10613
theorem p_238765086433 : Nat.Prime 238765086433 := by
 apply lucas 238765086433 5 [(2, 5), (3, 2), (331, 1), (2504669, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_331
   · exact p_2504669
theorem p_364643 : Nat.Prime 364643 := by
 apply lucas 364643 2 [(2, 1), (23, 1), (7927, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_23
   · exact p_7927
theorem p_83689379 : Nat.Prime 83689379 := by
 apply lucas 83689379 2 [(2, 1), (167, 1), (331, 1), (757, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_167
   · exact p_331
   · exact p_757
theorem p_29626040167 : Nat.Prime 29626040167 := by
 apply lucas 29626040167 3 [(2, 1), (3, 1), (59, 1), (83689379, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_59
   · exact p_83689379
theorem p_5055770381039998309 : Nat.Prime 5055770381039998309 := by
 apply lucas 5055770381039998309 2 [(2, 2), (3, 2), (13, 1), (364643, 1), (29626040167, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_13
   · exact p_364643
   · exact p_29626040167
theorem p_91003866858719969563 : Nat.Prime 91003866858719969563 := by
 apply lucas 91003866858719969563 2 [(2, 1), (3, 2), (5055770381039998309, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5055770381039998309
theorem p_373127 : Nat.Prime 373127 := by
 apply lucas 373127 5 [(2, 1), (13, 1), (113, 1), (127, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_13
   · exact p_113
   · exact p_127
theorem p_2238763 : Nat.Prime 2238763 := by
 apply lucas 2238763 13 [(2, 1), (3, 1), (373127, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_373127
theorem p_604466011 : Nat.Prime 604466011 := by
 apply lucas 604466011 2 [(2, 1), (3, 3), (5, 1), (2238763, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_2238763
theorem p_37284596892137802959483315392076243 : Nat.Prime 37284596892137802959483315392076243 := by
 apply lucas 37284596892137802959483315392076243 2 [(2, 1), (13, 1), (131, 1), (199, 1), (604466011, 1), (91003866858719969563, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_13
   · exact p_131
   · exact p_199
   · exact p_604466011
   · exact p_91003866858719969563
theorem p_62005999723082204660556889729530827616179 : Nat.Prime 62005999723082204660556889729530827616179 := by
 apply lucas 62005999723082204660556889729530827616179 2 [(2, 1), (7, 1), (11, 1), (10799, 1), (37284596892137802959483315392076243, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_11
   · exact p_10799
   · exact p_37284596892137802959483315392076243
theorem p_99648989675119137969182010033258580139627873564549430902783 : Nat.Prime 99648989675119137969182010033258580139627873564549430902783 := by
 apply lucas 99648989675119137969182010033258580139627873564549430902783 5 [(2, 1), (19, 1), (177127, 1), (238765086433, 1), (62005999723082204660556889729530827616179, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_19
   · exact p_177127
   · exact p_238765086433
   · exact p_62005999723082204660556889729530827616179
theorem p_71306489 : Nat.Prime 71306489 := by
 apply lucas 71306489 3 [(2, 3), (11, 1), (103, 1), (7867, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_11
   · exact p_103
   · exact p_7867
theorem p_142612979 : Nat.Prime 142612979 := by
 apply lucas 142612979 2 [(2, 1), (71306489, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_71306489
theorem p_333476417 : Nat.Prime 333476417 := by
 apply lucas 333476417 3 [(2, 6), (7, 1), (13, 1), (57259, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_13
   · exact p_57259
theorem p_5281253349367 : Nat.Prime 5281253349367 := by
 apply lucas 5281253349367 5 [(2, 1), (3, 1), (23, 1), (107, 1), (17827, 1), (20063, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_23
   · exact p_107
   · exact p_17827
   · exact p_20063
theorem p_84500053589873 : Nat.Prime 84500053589873 := by
 apply lucas 84500053589873 3 [(2, 4), (5281253349367, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5281253349367
theorem p_8788005573346793 : Nat.Prime 8788005573346793 := by
 apply lucas 8788005573346793 3 [(2, 3), (13, 1), (84500053589873, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_13
   · exact p_84500053589873
theorem p_8228063 : Nat.Prime 8228063 := by
 apply lucas 8228063 5 [(2, 1), (821, 1), (5011, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_821
   · exact p_5011
theorem p_5546013145380314032160618840707691 : Nat.Prime 5546013145380314032160618840707691 := by
 apply lucas 5546013145380314032160618840707691 2 [(2, 1), (5, 1), (23, 1), (8228063, 1), (333476417, 1), (8788005573346793, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_23
   · exact p_8228063
   · exact p_333476417
   · exact p_8788005573346793
theorem p_36444631796435342956191062687844947281162770143 : Nat.Prime 36444631796435342956191062687844947281162770143 := by
 apply lucas 36444631796435342956191062687844947281162770143 5 [(2, 1), (23039, 1), (142612979, 1), (5546013145380314032160618840707691, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_23039
   · exact p_142612979
   · exact p_5546013145380314032160618840707691
theorem p_866783 : Nat.Prime 866783 := by
 apply lucas 866783 5 [(2, 1), (7, 1), (101, 1), (613, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_101
   · exact p_613
theorem p_200867255531643033613105703750343217452223401623346613321727 : Nat.Prime 200867255531643033613105703750343217452223401623346613321727 := by
 apply lucas 200867255531643033613105703750343217452223401623346613321727 5 [(2, 1), (19, 2), (8807, 1), (866783, 1), (36444631796435342956191062687844947281162770143, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_19
   · exact p_8807
   · exact p_866783
   · exact p_36444631796435342956191062687844947281162770143
theorem p_1618627 : Nat.Prime 1618627 := by
 apply lucas 1618627 2 [(2, 1), (3, 1), (101, 1), (2671, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_101
   · exact p_2671
theorem p_1479281 : Nat.Prime 1479281 := by
 apply lucas 1479281 6 [(2, 4), (5, 1), (11, 1), (41, 2)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_11
   · exact p_41
theorem p_2958563 : Nat.Prime 2958563 := by
 apply lucas 2958563 2 [(2, 1), (1479281, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_1479281
theorem p_1137167 : Nat.Prime 1137167 := by
 apply lucas 1137167 5 [(2, 1), (23, 1), (59, 1), (419, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_23
   · exact p_59
   · exact p_419
theorem p_3773120107 : Nat.Prime 3773120107 := by
 apply lucas 3773120107 3 [(2, 1), (3, 1), (7, 1), (79, 1), (1137167, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_79
   · exact p_1137167
theorem p_52399389854582414464210301 : Nat.Prime 52399389854582414464210301 := by
 apply lucas 52399389854582414464210301 2 [(2, 2), (5, 2), (29, 1), (1618627, 1), (2958563, 1), (3773120107, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_29
   · exact p_1618627
   · exact p_2958563
   · exact p_3773120107
theorem p_304002186558380100722483193852437 : Nat.Prime 304002186558380100722483193852437 := by
 apply lucas 304002186558380100722483193852437 2 [(2, 2), (691, 1), (2099, 1), (52399389854582414464210301, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_691
   · exact p_2099
   · exact p_52399389854582414464210301
theorem p_11431601 : Nat.Prime 11431601 := by
 apply lucas 11431601 3 [(2, 4), (5, 2), (28579, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_28579
theorem p_3155121877 : Nat.Prime 3155121877 := by
 apply lucas 3155121877 5 [(2, 2), (3, 1), (23, 1), (11431601, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_23
   · exact p_11431601
theorem p_845003 : Nat.Prime 845003 := by
 apply lucas 845003 2 [(2, 1), (17, 1), (29, 1), (857, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_17
   · exact p_29
   · exact p_857
theorem p_21970079 : Nat.Prime 21970079 := by
 apply lucas 21970079 17 [(2, 1), (13, 1), (845003, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_13
   · exact p_845003
theorem p_401734511064746855261644170105350044116313563858263208886271 : Nat.Prime 401734511064746855261644170105350044116313563858263208886271 := by
 apply lucas 401734511064746855261644170105350044116313563858263208886271 7 [(2, 1), (5, 1), (37, 1), (809, 1), (63689, 1), (21970079, 1), (3155121877, 1), (304002186558380100722483193852437, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_37
   · exact p_809
   · exact p_63689
   · exact p_21970079
   · exact p_3155121877
   · exact p_304002186558380100722483193852437
theorem p_548041651 : Nat.Prime 548041651 := by
 apply lucas 548041651 2 [(2, 1), (3, 1), (5, 2), (13, 3), (1663, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_13
   · exact p_1663
theorem p_41799308333 : Nat.Prime 41799308333 := by
 apply lucas 41799308333 2 [(2, 2), (37, 1), (10463, 1), (26993, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_37
   · exact p_10463
   · exact p_26993
theorem p_45815523898950755567 : Nat.Prime 45815523898950755567 := by
 apply lucas 45815523898950755567 5 [(2, 1), (548041651, 1), (41799308333, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_548041651
   · exact p_41799308333
theorem p_7073483 : Nat.Prime 7073483 := by
 apply lucas 7073483 2 [(2, 1), (13, 1), (197, 1), (1381, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_13
   · exact p_197
   · exact p_1381
theorem p_17853949 : Nat.Prime 17853949 := by
 apply lucas 17853949 10 [(2, 2), (3, 2), (7, 1), (70849, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_70849
theorem p_4752744593799802481558729921690018984203 : Nat.Prime 4752744593799802481558729921690018984203 := by
 apply lucas 4752744593799802481558729921690018984203 2 [(2, 1), (3, 1), (13, 1), (10531, 1), (7073483, 1), (17853949, 1), (45815523898950755567, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_13
   · exact p_10531
   · exact p_7073483
   · exact p_17853949
   · exact p_45815523898950755567
theorem p_261813111673 : Nat.Prime 261813111673 := by
 apply lucas 261813111673 10 [(2, 3), (3, 1), (7, 2), (641, 1), (347317, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_641
   · exact p_347317
theorem p_803469022129495137770981046170502073098587221294803805274111 : Nat.Prime 803469022129495137770981046170502073098587221294803805274111 := by
 apply lucas 803469022129495137770981046170502073098587221294803805274111 7 [(2, 1), (5, 1), (17, 1), (1217, 1), (3121, 1), (261813111673, 1), (4752744593799802481558729921690018984203, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_17
   · exact p_1217
   · exact p_3121
   · exact p_261813111673
   · exact p_4752744593799802481558729921690018984203
theorem p_720132641 : Nat.Prime 720132641 := by
 apply lucas 720132641 6 [(2, 5), (5, 1), (29, 1), (155201, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_29
   · exact p_155201
theorem p_2314373 : Nat.Prime 2314373 := by
 apply lucas 2314373 2 [(2, 2), (83, 1), (6971, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_83
   · exact p_6971
theorem p_4628747 : Nat.Prime 4628747 := by
 apply lucas 4628747 2 [(2, 1), (2314373, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_2314373
theorem p_1351935847 : Nat.Prime 1351935847 := by
 apply lucas 1351935847 5 [(2, 1), (3, 5), (17, 1), (163633, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_17
   · exact p_163633
theorem p_740993333869007 : Nat.Prime 740993333869007 := by
 apply lucas 740993333869007 5 [(2, 1), (179, 1), (1531, 1), (1351935847, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_179
   · exact p_1531
   · exact p_1351935847
theorem p_477149 : Nat.Prime 477149 := by
 apply lucas 477149 2 [(2, 2), (7, 1), (17041, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_17041
theorem p_195631091 : Nat.Prime 195631091 := by
 apply lucas 195631091 2 [(2, 1), (5, 1), (41, 1), (477149, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_41
   · exact p_477149
theorem p_56041327446174887831539580320668237190836420751 : Nat.Prime 56041327446174887831539580320668237190836420751 := by
 apply lucas 56041327446174887831539580320668237190836420751 3 [(2, 1), (3, 1), (5, 3), (59, 1), (2621, 1), (4628747, 1), (195631091, 1), (720132641, 1), (740993333869007, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_59
   · exact p_2621
   · exact p_4628747
   · exact p_195631091
   · exact p_720132641
   · exact p_740993333869007
theorem p_1606938044258807587837295729476387141918113458405335839539191 : Nat.Prime 1606938044258807587837295729476387141918113458405335839539191 := by
 apply lucas 1606938044258807587837295729476387141918113458405335839539191 6 [(2, 1), (3, 1), (5, 1), (13, 1), (43, 1), (5039, 1), (339323, 1), (56041327446174887831539580320668237190836420751, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_13
   · exact p_43
   · exact p_5039
   · exact p_339323
   · exact p_56041327446174887831539580320668237190836420751
theorem p_14271877 : Nat.Prime 14271877 := by
 apply lucas 14271877 5 [(2, 2), (3, 5), (14683, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_14683
theorem p_2611001 : Nat.Prime 2611001 := by
 apply lucas 2611001 11 [(2, 3), (5, 3), (7, 1), (373, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_7
   · exact p_373
theorem p_20888009 : Nat.Prime 20888009 := by
 apply lucas 20888009 3 [(2, 3), (2611001, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_2611001
theorem p_41776019 : Nat.Prime 41776019 := by
 apply lucas 41776019 2 [(2, 1), (20888009, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_20888009
theorem p_83552039 : Nat.Prime 83552039 := by
 apply lucas 83552039 7 [(2, 1), (41776019, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_41776019
theorem p_167104079 : Nat.Prime 167104079 := by
 apply lucas 167104079 7 [(2, 1), (83552039, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_83552039
theorem p_451823 : Nat.Prime 451823 := by
 apply lucas 451823 5 [(2, 1), (7, 1), (59, 1), (547, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_59
   · exact p_547
theorem p_57629363198521343897 : Nat.Prime 57629363198521343897 := by
 apply lucas 57629363198521343897 3 [(2, 3), (73, 1), (1307, 1), (451823, 1), (167104079, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_73
   · exact p_1307
   · exact p_451823
   · exact p_167104079
theorem p_461034905588170751177 : Nat.Prime 461034905588170751177 := by
 apply lucas 461034905588170751177 3 [(2, 3), (57629363198521343897, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_57629363198521343897
theorem p_260945756562904645166183 : Nat.Prime 260945756562904645166183 := by
 apply lucas 260945756562904645166183 5 [(2, 1), (283, 1), (461034905588170751177, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_283
   · exact p_461034905588170751177
theorem p_115859915913929662453785253 : Nat.Prime 115859915913929662453785253 := by
 apply lucas 115859915913929662453785253 5 [(2, 2), (3, 1), (37, 1), (260945756562904645166183, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_37
   · exact p_260945756562904645166183
theorem p_126393719885954480773106604835617851 : Nat.Prime 126393719885954480773106604835617851 := by
 apply lucas 126393719885954480773106604835617851 2 [(2, 1), (5, 2), (1931, 1), (11299, 1), (115859915913929662453785253, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_1931
   · exact p_11299
   · exact p_115859915913929662453785253
theorem p_635141579315936974981491034138790334051194763049 : Nat.Prime 635141579315936974981491034138790334051194763049 := by
 apply lucas 635141579315936974981491034138790334051194763049 37 [(2, 3), (3, 1), (11, 1), (53, 1), (457, 1), (719, 1), (1093, 1), (126393719885954480773106604835617851, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_11
   · exact p_53
   · exact p_457
   · exact p_719
   · exact p_1093
   · exact p_126393719885954480773106604835617851
theorem p_3213876088517980551083201084328099657151119589741637142577151 : Nat.Prime 3213876088517980551083201084328099657151119589741637142577151 := by
 apply lucas 3213876088517980551083201084328099657151119589741637142577151 7 [(2, 1), (5, 2), (7, 1), (1013, 1), (14271877, 1), (635141579315936974981491034138790334051194763049, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_7
   · exact p_1013
   · exact p_14271877
   · exact p_635141579315936974981491034138790334051194763049
theorem p_1451831 : Nat.Prime 1451831 := by
 apply lucas 1451831 17 [(2, 1), (5, 1), (47, 1), (3089, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_47
   · exact p_3089
theorem p_1149850153 : Nat.Prime 1149850153 := by
 apply lucas 1149850153 10 [(2, 3), (3, 2), (11, 1), (1451831, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_11
   · exact p_1451831
theorem p_103486513771 : Nat.Prime 103486513771 := by
 apply lucas 103486513771 2 [(2, 1), (3, 2), (5, 1), (1149850153, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_1149850153
theorem p_1936371965502945767 : Nat.Prime 1936371965502945767 := by
 apply lucas 1936371965502945767 5 [(2, 1), (139, 1), (67307, 1), (103486513771, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_139
   · exact p_67307
   · exact p_103486513771
theorem p_4776487 : Nat.Prime 4776487 := by
 apply lucas 4776487 5 [(2, 1), (3, 1), (11, 1), (13, 1), (19, 1), (293, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_11
   · exact p_13
   · exact p_19
   · exact p_293
theorem p_1917801114595823 : Nat.Prime 1917801114595823 := by
 apply lucas 1917801114595823 5 [(2, 1), (6047, 1), (33199, 1), (4776487, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_6047
   · exact p_33199
   · exact p_4776487
theorem p_398729 : Nat.Prime 398729 := by
 apply lucas 398729 6 [(2, 3), (11, 1), (23, 1), (197, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_11
   · exact p_23
   · exact p_197
theorem p_390624862580947 : Nat.Prime 390624862580947 := by
 apply lucas 390624862580947 5 [(2, 1), (3, 4), (7, 1), (19, 1), (41, 1), (1109, 1), (398729, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_19
   · exact p_41
   · exact p_1109
   · exact p_398729
theorem p_19662107 : Nat.Prime 19662107 := by
 apply lucas 19662107 2 [(2, 1), (107, 1), (139, 1), (661, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_107
   · exact p_139
   · exact p_661
theorem p_443105243353 : Nat.Prime 443105243353 := by
 apply lucas 443105243353 5 [(2, 3), (3, 2), (313, 1), (19662107, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_313
   · exact p_19662107
theorem p_6427752177035961057560913454432669111601961436115540037861311 : Nat.Prime 6427752177035961057560913454432669111601961436115540037861311 := by
 apply lucas 6427752177035961057560913454432669111601961436115540037861311 7 [(2, 1), (5, 1), (443105243353, 1), (390624862580947, 1), (1917801114595823, 1), (1936371965502945767, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_443105243353
   · exact p_390624862580947
   · exact p_1917801114595823
   · exact p_1936371965502945767
theorem p_2010023 : Nat.Prime 2010023 := by
 apply lucas 2010023 5 [(2, 1), (7, 1), (143573, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_7
   · exact p_143573
theorem p_1100656434433 : Nat.Prime 1100656434433 := by
 apply lucas 1100656434433 7 [(2, 8), (3, 1), (23, 1), (31, 1), (2010023, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_23
   · exact p_31
   · exact p_2010023
theorem p_572323 : Nat.Prime 572323 := by
 apply lucas 572323 2 [(2, 1), (3, 1), (17, 1), (31, 1), (181, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_17
   · exact p_31
   · exact p_181
theorem p_31847227 : Nat.Prime 31847227 := by
 apply lucas 31847227 2 [(2, 1), (3, 1), (23, 1), (89, 1), (2593, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_23
   · exact p_89
   · exact p_2593
theorem p_9649538501 : Nat.Prime 9649538501 := by
 apply lucas 9649538501 10 [(2, 2), (5, 3), (7, 1), (59, 1), (83, 1), (563, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_5
   · exact p_7
   · exact p_59
   · exact p_83
   · exact p_563
theorem p_27003989 : Nat.Prime 27003989 := by
 apply lucas 27003989 2 [(2, 2), (11, 1), (29, 1), (21163, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_11
   · exact p_29
   · exact p_21163
theorem p_60041408034480594114403 : Nat.Prime 60041408034480594114403 := by
 apply lucas 60041408034480594114403 2 [(2, 1), (3, 3), (17, 1), (251, 1), (27003989, 1), (9649538501, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_17
   · exact p_251
   · exact p_27003989
   · exact p_9649538501
theorem p_1990111 : Nat.Prime 1990111 := by
 apply lucas 1990111 6 [(2, 1), (3, 1), (5, 1), (66337, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_5
   · exact p_66337
theorem p_2145545679598611812181077255769749 : Nat.Prime 2145545679598611812181077255769749 := by
 apply lucas 2145545679598611812181077255769749 2 [(2, 2), (67, 2), (1990111, 1), (60041408034480594114403, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_67
   · exact p_1990111
   · exact p_60041408034480594114403
theorem p_12654637098539548419892951477186655494862348576039493443778559 : Nat.Prime 12654637098539548419892951477186655494862348576039493443778559 := by
 apply lucas 12654637098539548419892951477186655494862348576039493443778559 3 [(2, 1), (3, 1), (7, 2), (572323, 1), (31847227, 1), (1100656434433, 1), (2145545679598611812181077255769749, 1)] (by decide +kernel)
 · reduce_mod_char
 · intro f hf
   simp at hf
   rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
   · exact p_2
   · exact p_3
   · exact p_7
   · exact p_572323
   · exact p_31847227
   · exact p_1100656434433
   · exact p_2145545679598611812181077255769749
end OMA.A061712

open OMA.A061712 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a061712_R1.H1 := by
  intro n hn h200
  interval_cases n
  · exact ⟨2, p_2, by decide +kernel, by decide +kernel⟩
  · exact ⟨17, p_17, by decide +kernel, by decide +kernel⟩
  · exact ⟨41, p_41, by decide +kernel, by decide +kernel⟩
  · exact ⟨83, p_83, by decide +kernel, by decide +kernel⟩
  · exact ⟨227, p_227, by decide +kernel, by decide +kernel⟩
  · exact ⟨311, p_311, by decide +kernel, by decide +kernel⟩
  · exact ⟨823, p_823, by decide +kernel, by decide +kernel⟩
  · exact ⟨1907, p_1907, by decide +kernel, by decide +kernel⟩
  · exact ⟨3931, p_3931, by decide +kernel, by decide +kernel⟩
  · exact ⟨7583, p_7583, by decide +kernel, by decide +kernel⟩
  · exact ⟨14783, p_14783, by decide +kernel, by decide +kernel⟩
  · exact ⟨31583, p_31583, by decide +kernel, by decide +kernel⟩
  · exact ⟨61343, p_61343, by decide +kernel, by decide +kernel⟩
  · exact ⟨122839, p_122839, by decide +kernel, by decide +kernel⟩
  · exact ⟨245741, p_245741, by decide +kernel, by decide +kernel⟩
  · exact ⟨511991, p_511991, by decide +kernel, by decide +kernel⟩
  · exact ⟨982973, p_982973, by decide +kernel, by decide +kernel⟩
  · exact ⟨1801727, p_1801727, by decide +kernel, by decide +kernel⟩
  · exact ⟨3669499, p_3669499, by decide +kernel, by decide +kernel⟩
  · exact ⟨7864127, p_7864127, by decide +kernel, by decide +kernel⟩
  · exact ⟨12574703, p_12574703, by decide +kernel, by decide +kernel⟩
  · exact ⟨30408701, p_30408701, by decide +kernel, by decide +kernel⟩
  · exact ⟨67042687, p_67042687, by decide +kernel, by decide +kernel⟩
  · exact ⟨127926263, p_127926263, by decide +kernel, by decide +kernel⟩
  · exact ⟨267124733, p_267124733, by decide +kernel, by decide +kernel⟩
  · exact ⟨536870239, p_536870239, by decide +kernel, by decide +kernel⟩
  · exact ⟨1002438623, p_1002438623, by decide +kernel, by decide +kernel⟩
  · exact ⟨2145382391, p_2145382391, by decide +kernel, by decide +kernel⟩
  · exact ⟨3758092271, p_3758092271, by decide +kernel, by decide +kernel⟩
  · exact ⟨8584690687, p_8584690687, by decide +kernel, by decide +kernel⟩
  · exact ⟨12882788351, p_12882788351, by decide +kernel, by decide +kernel⟩
  · exact ⟨34291580863, p_34291580863, by decide +kernel, by decide +kernel⟩
  · exact ⟨68719149053, p_68719149053, by decide +kernel, by decide +kernel⟩
  · exact ⟨137438952367, p_137438952367, by decide +kernel, by decide +kernel⟩
  · exact ⟨274676056063, p_274676056063, by decide +kernel, by decide +kernel⟩
  · exact ⟨549218811391, p_549218811391, by decide +kernel, by decide +kernel⟩
  · exact ⟨1097363996671, p_1097363996671, by decide +kernel, by decide +kernel⟩
  · exact ⟨2061517185023, p_2061517185023, by decide +kernel, by decide +kernel⟩
  · exact ⟨4260599169019, p_4260599169019, by decide +kernel, by decide +kernel⟩
  · exact ⟨8796092497343, p_8796092497343, by decide +kernel, by decide +kernel⟩
  · exact ⟨16492674351071, p_16492674351071, by decide +kernel, by decide +kernel⟩
  · exact ⟨35150011301879, p_35150011301879, by decide +kernel, by decide +kernel⟩
  · exact ⟨70368727399679, p_70368727399679, by decide +kernel, by decide +kernel⟩
  · exact ⟨140728897370111, p_140728897370111, by decide +kernel, by decide +kernel⟩
  · exact ⟨280238021935103, p_280238021935103, by decide +kernel, by decide +kernel⟩
  · exact ⟨492512489766907, p_492512489766907, by decide +kernel, by decide +kernel⟩
  · exact ⟨1125899638390271, p_1125899638390271, by decide +kernel, by decide +kernel⟩
  · exact ⟨2249600790427519, p_2249600790427519, by decide +kernel, by decide +kernel⟩
  · exact ⟨4494801923735551, p_4494801923735551, by decide +kernel, by decide +kernel⟩
  · exact ⟨9007164760260607, p_9007164760260607, by decide +kernel, by decide +kernel⟩
  · exact ⟨18014389919546239, p_18014389919546239, by decide +kernel, by decide +kernel⟩
  · exact ⟨35465847063183359, p_35465847063183359, by decide +kernel, by decide +kernel⟩
  · exact ⟨69805777042276351, p_69805777042276351, by decide +kernel, by decide +kernel⟩
  · exact ⟨144112986900922367, p_144112986900922367, by decide +kernel, by decide +kernel⟩
  · exact ⟨287948901174996983, p_287948901174996983, by decide +kernel, by decide +kernel⟩
  · exact ⟨504398760218984383, p_504398760218984383, by decide +kernel, by decide +kernel⟩
  · exact ⟨1080828721901862911, p_1080828721901862911, by decide +kernel, by decide +kernel⟩
  · exact ⟨2305842871774707647, p_2305842871774707647, by decide +kernel, by decide +kernel⟩
  · exact ⟨4611650834055233407, p_4611650834055233407, by decide +kernel, by decide +kernel⟩
  · exact ⟨8070450523657994237, p_8070450523657994237, by decide +kernel, by decide +kernel⟩
  · exact ⟨18446739675126169087, p_18446739675126169087, by decide +kernel, by decide +kernel⟩
  · exact ⟨36893488147267583999, p_36893488147267583999, by decide +kernel, by decide +kernel⟩
  · exact ⟨64563599859936919549, p_64563599859936919549, by decide +kernel, by decide +kernel⟩
  · exact ⟨147427585601786871679, p_147427585601786871679, by decide +kernel, by decide +kernel⟩
  · exact ⟨292842062170139000767, p_292842062170139000767, by decide +kernel, by decide +kernel⟩
  · exact ⟨590295669621217279991, p_590295669621217279991, by decide +kernel, by decide +kernel⟩
  · exact ⟨1180447504429823819767, p_1180447504429823819767, by decide +kernel, by decide +kernel⟩
  · exact ⟨2361164664086351314943, p_2361164664086351314943, by decide +kernel, by decide +kernel⟩
  · exact ⟨4685472977128966324223, p_4685472977128966324223, by decide +kernel, by decide +kernel⟩
  · exact ⟨9444732965739221188607, p_9444732965739221188607, by decide +kernel, by decide +kernel⟩
  · exact ⟨18889465931203702947323, p_18889465931203702947323, by decide +kernel, by decide +kernel⟩
  · exact ⟨37778634625381218385919, p_37778634625381218385919, by decide +kernel, by decide +kernel⟩
  · exact ⟨75557863725914306609023, p_75557863725914306609023, by decide +kernel, by decide +kernel⟩
  · exact ⟨148606826142616071962623, p_148606826142616071962623, by decide +kernel, by decide +kernel⟩
  · exact ⟨302229147934746025656319, p_302229147934746025656319, by decide +kernel, by decide +kernel⟩
  · exact ⟨604462909807312439861119, p_604462909807312439861119, by decide +kernel, by decide +kernel⟩
  · exact ⟨1208916596242592317767679, p_1208916596242592317767679, by decide +kernel, by decide +kernel⟩
  · exact ⟨2417849332823297034813439, p_2417849332823297034813439, by decide +kernel, by decide +kernel⟩
  · exact ⟨4835703206400922610565119, p_4835703206400922610565119, by decide +kernel, by decide +kernel⟩
  · exact ⟨9670225965014841009635311, p_9670225965014841009635311, by decide +kernel, by decide +kernel⟩
  · exact ⟨19342794667070201876447231, p_19342794667070201876447231, by decide +kernel, by decide +kernel⟩
  · exact ⟨38534510500216303869886463, p_38534510500216303869886463, by decide +kernel, by decide +kernel⟩
  · exact ⟨77371252383278673142677503, p_77371252383278673142677503, by decide +kernel, by decide +kernel⟩
  · exact ⟨154704725978809572905713151, p_154704725978809572905713151, by decide +kernel, by decide +kernel⟩
  · exact ⟨270761604661813977972473791, p_270761604661813977972473791, by decide +kernel, by decide +kernel⟩
  · exact ⟨616552167715230502814220287, p_616552167715230502814220287, by decide +kernel, by decide +kernel⟩
  · exact ⟨1160417671100340379257405439, p_1160417671100340379257405439, by decide +kernel, by decide +kernel⟩
  · exact ⟨2475880076264916441072918527, p_2475880076264916441072918527, by decide +kernel, by decide +kernel⟩
  · exact ⟨4951457925542502219867226111, p_4951457925542502219867226111, by decide +kernel, by decide +kernel⟩
  · exact ⟨9901102462643812940841480191, p_9901102462643812940841480191, by decide +kernel, by decide +kernel⟩
  · exact ⟨19802204916064253707393433599, p_19802204916064253707393433599, by decide +kernel, by decide +kernel⟩
  · exact ⟨39611663405492939538422529023, p_39611663405492939538422529023, by decide +kernel, by decide +kernel⟩
  · exact ⟨79228162514264337318661848959, p_79228162514264337318661848959, by decide +kernel, by decide +kernel⟩
  · exact ⟨157218384989234287712397164543, p_157218384989234287712397164543, by decide +kernel, by decide +kernel⟩
  · exact ⟨307009054184622351884507676671, p_307009054184622351884507676671, by decide +kernel, by decide +kernel⟩
  · exact ⟨633825297752931450483076235263, p_633825297752931450483076235263, by decide +kernel, by decide +kernel⟩
  · exact ⟨1257747078733354738580065353727, p_1257747078733354738580065353727, by decide +kernel, by decide +kernel⟩
  · exact ⟨2535301200456458802993406409707, p_2535301200456458802993406409707, by decide +kernel, by decide +kernel⟩
  · exact ⟨5070599964098025468955044347903, p_5070599964098025468955044347903, by decide +kernel, by decide +kernel⟩
  · exact ⟨10141204801825834086073710411767, p_10141204801825834086073710411767, by decide +kernel, by decide +kernel⟩
  · exact ⟨20279933723573099663397432066047, p_20279933723573099663397432066047, by decide +kernel, by decide +kernel⟩
  · exact ⟨35494216806390276874919800209407, p_35494216806390276874919800209407, by decide +kernel, by decide +kernel⟩
  · exact ⟨81129638339048817967606938992639, p_81129638339048817967606938992639, by decide +kernel, by decide +kernel⟩
  · exact ⟨162259276828032771770723160031199, p_162259276828032771770723160031199, by decide +kernel, by decide +kernel⟩
  · exact ⟨324516077778348155459651973939199, p_324516077778348155459651973939199, by decide +kernel, by decide +kernel⟩
  · exact ⟨649036797831843632221208948244479, p_649036797831843632221208948244479, by decide +kernel, by decide +kernel⟩
  · exact ⟨1297915758308669155085400139624447, p_1297915758308669155085400139624447, by decide +kernel, by decide +kernel⟩
  · exact ⟨2596148429267404590822840418172927, p_2596148429267404590822840418172927, by decide +kernel, by decide +kernel⟩
  · exact ⟨5192296858534827051999375279521791, p_5192296858534827051999375279521791, by decide +kernel, by decide +kernel⟩
  · exact ⟨7788445287802241442795742329569279, p_7788445287802241442795742329569279, by decide +kernel, by decide +kernel⟩
  · exact ⟨20728622614931707413682893034094591, p_20728622614931707413682893034094591, by decide +kernel, by decide +kernel⟩
  · exact ⟨41457244610893994703857494423240703, p_41457244610893994703857494423240703, by decide +kernel, by decide +kernel⟩
  · exact ⟨83076749736556651760677445122916287, p_83076749736556651760677445122916287, by decide +kernel, by decide +kernel⟩
  · exact ⟨166148428870713571195332512326877183, p_166148428870713571195332512326877183, by decide +kernel, by decide +kernel⟩
  · exact ⟨332306998307916134316506056218378239, p_332306998307916134316506056218378239, by decide +kernel, by decide +kernel⟩
  · exact ⟨664613917116870373080840592972316671, p_664613917116870373080840592972316671, by decide +kernel, by decide +kernel⟩
  · exact ⟨1328903477231257446176742429283057151, p_1328903477231257446176742429283057151, by decide +kernel, by decide +kernel⟩
  · exact ⟨2658455991569529512046867453516447743, p_2658455991569529512046867453516447743, by decide +kernel, by decide +kernel⟩
  · exact ⟨5316911983139663048893370472092106751, p_5316911983139663048893370472092106751, by decide +kernel, by decide +kernel⟩
  · exact ⟨10633661706997662066588606387533119487, p_10633661706997662066588606387533119487, by decide +kernel, by decide +kernel⟩
  · exact ⟨21266993824848936200089740665631014911, p_21266993824848936200089740665631014911, by decide +kernel, by decide +kernel⟩
  · exact ⟨42535295863569882883815100584273379327, p_42535295863569882883815100584273379327, by decide +kernel, by decide +kernel⟩
  · exact ⟨85070591730234615856620279821087012863, p_85070591730234615856620279821087012863, by decide +kernel, by decide +kernel⟩
  · exact ⟨170141183381241069217422965022761418751, p_170141183381241069217422965022761418751, by decide +kernel, by decide +kernel⟩
  · exact ⟨340277174624060585822632242860053757951, p_340277174624060585822632242860053757951, by decide +kernel, by decide +kernel⟩
  · exact ⟨680564733841876926926749144494758658047, p_680564733841876926926749144494758658047, by decide +kernel, by decide +kernel⟩
  · exact ⟨1361129467663946813224932310144314769151, p_1361129467663946813224932310144314769151, by decide +kernel, by decide +kernel⟩
  · exact ⟨2722258935367507669928064996496849764319, p_2722258935367507669928064996496849764319, by decide +kernel, by decide +kernel⟩
  · exact ⟨5444517870735015415413993718908291366623, p_5444517870735015415413993718908291366623, by decide +kernel, by decide +kernel⟩
  · exact ⟨10889035741153118180770930083027180584959, p_10889035741153118180770930083027180584959, by decide +kernel, by decide +kernel⟩
  · exact ⟨21778071482939752176646153530564440748029, p_21778071482939752176646153530564440748029, by decide +kernel, by decide +kernel⟩
  · exact ⟨43556142965878885383272664370853992988159, p_43556142965878885383272664370853992988159, by decide +kernel, by decide +kernel⟩
  · exact ⟨87069750635895129338690977676602617331711, p_87069750635895129338690977676602617331711, by decide +kernel, by decide +kernel⟩
  · exact ⟨174224239556521547054834695972372887896063, p_174224239556521547054834695972372887896063, by decide +kernel, by decide +kernel⟩
  · exact ⟨345726884791673401507536145814409321643519, p_345726884791673401507536145814409321643519, by decide +kernel, by decide +kernel⟩
  · exact ⟨696898204377248056693077733673626889093119, p_696898204377248056693077733673626889093119, by decide +kernel, by decide +kernel⟩
  · exact ⟨1392435445440480192492128893609695976095743, p_1392435445440480192492128893609695976095743, by decide +kernel, by decide +kernel⟩
  · exact ⟨2787593147057920186595337606422019990093823, p_2787593147057920186595337606422019990093823, by decide +kernel, by decide +kernel⟩
  · exact ⟨5575175665808689504848020513587379331661823, p_5575175665808689504848020513587379331661823, by decide +kernel, by decide +kernel⟩
  · exact ⟨11150287528673581336151993288168722915131391, p_11150287528673581336151993288168722915131391, by decide +kernel, by decide +kernel⟩
  · exact ⟨22300745198530623141535717691684009541631999, p_22300745198530623141535717691684009541631999, by decide +kernel, by decide +kernel⟩
  · exact ⟨44601490064754227529801839753260559287451647, p_44601490064754227529801839753260559287451647, by decide +kernel, by decide +kernel⟩
  · exact ⟨86414026473300106051318433779838703129067519, p_86414026473300106051318433779838703129067519, by decide +kernel, by decide +kernel⟩
  · exact ⟨178405961588244975228765431609914316703137663, p_178405961588244975228765431609914316703137663, by decide +kernel, by decide +kernel⟩
  · exact ⟨356811923093413220528009527939400774159695871, p_356811923093413220528009527939400774159695871, by decide +kernel, by decide +kernel⟩
  · exact ⟨691301323082966376088005571191843298620735487, p_691301323082966376088005571191843298620735487, by decide +kernel, by decide +kernel⟩
  · exact ⟨1427247682072135914778958986073797566157291519, p_1427247682072135914778958986073797566157291519, by decide +kernel, by decide +kernel⟩
  · exact ⟨2854495385411919762116571938898990264173461439, p_2854495385411919762116571938898990264173461439, by decide +kernel, by decide +kernel⟩
  · exact ⟨5708990643215355780451952665218237510453297151, p_5708990643215355780451952665218237510453297151, by decide +kernel, by decide +kernel⟩
  · exact ⟨11417981541636645417641901099311381196685967359, p_11417981541636645417641901099311381196685967359, by decide +kernel, by decide +kernel⟩
  · exact ⟨22791361592898296850649504073492578054598295551, p_22791361592898296850649504073492578054598295551, by decide +kernel, by decide +kernel⟩
  · exact ⟨45671926163890721822475280498406465173456945151, p_45671926163890721822475280498406465173456945151, by decide +kernel, by decide +kernel⟩
  · exact ⟨91343852327781443644950560996812930346913890303, p_91343852327781443644950560996812930346913890303, by decide +kernel, by decide +kernel⟩
  · exact ⟨176978713895455948501490902969680627495216349183, p_176978713895455948501490902969680627495216349183, by decide +kernel, by decide +kernel⟩
  · exact ⟨365375322050298614330205329823483948665436897151, p_365375322050298614330205329823483948665436897151, by decide +kernel, by decide +kernel⟩
  · exact ⟨725041827894627619567705752166060487083242289151, p_725041827894627619567705752166060487083242289151, by decide +kernel, by decide +kernel⟩
  · exact ⟨1461501626441867176733034729637197988044606537727, p_1461501626441867176733034729637197988044606537727, by decide +kernel, by decide +kernel⟩
  · exact ⟨2923003274321523469486431201969191431871506939901, p_2923003274321523469486431201969191431871506939901, by decide +kernel, by decide +kernel⟩
  · exact ⟨5846006549312977848848459984955542202515487457279, p_5846006549312977848848459984955542202515487457279, by decide +kernel, by decide +kernel⟩
  · exact ⟨11692013098647223345629478661692758179550718853119, p_11692013098647223345629478661692758179550718853119, by decide +kernel, by decide +kernel⟩
  · exact ⟨23384026197286471322016597227994876070636535414783, p_23384026197286471322016597227994876070636535414783, by decide +kernel, by decide +kernel⟩
  · exact ⟨46768052220364321518997421353627140763740243230719, p_46768052220364321518997421353627140763740243230719, by decide +kernel, by decide +kernel⟩
  · exact ⟨93535391165331433785095299848625933606752050216959, p_93535391165331433785095299848625933606752050216959, by decide +kernel, by decide +kernel⟩
  · exact ⟨187072209534799430564190916294352634074555584872439, p_187072209534799430564190916294352634074555584872439, by decide +kernel, by decide +kernel⟩
  · exact ⟨374144419156711147060143317175220879079324759605247, p_374144419156711147060143317175220879079324759605247, by decide +kernel, by decide +kernel⟩
  · exact ⟨748288481501499117630316369779244543690051218833399, p_748288481501499117630316369779244543690051218833399, by decide +kernel, by decide +kernel⟩
  · exact ⟨1496577676626844588240573268701326238175085247315967, p_1496577676626844588240573268701326238175085247315967, by decide +kernel, by decide +kernel⟩
  · exact ⟨2993155353250945649897846471031829433517191926382591, p_2993155353250945649897846471031829433517191926382591, by decide +kernel, by decide +kernel⟩
  · exact ⟨5986310706507378352962293074730332773096567921967103, p_5986310706507378352962293074730332773096567921967103, by decide +kernel, by decide +kernel⟩
  · exact ⟨11972621413014746072100600060826327061251260413902847, p_11972621413014746072100600060826327061251260413902847, by decide +kernel, by decide +kernel⟩
  · exact ⟨23945242826007735340363696936359107377122737389567999, p_23945242826007735340363696936359107377122737389567999, by decide +kernel, by decide +kernel⟩
  · exact ⟨47890479943068255999858820365303283037182447918776319, p_47890479943068255999858820365303283037182447918776319, by decide +kernel, by decide +kernel⟩
  · exact ⟨95780971304117968576804958962278458132519337193897471, p_95780971304117968576804958962278458132519337193897471, by decide +kernel, by decide +kernel⟩
  · exact ⟨191561942608236107294793378316417395352888735992643583, p_191561942608236107294793378316417395352888735992643583, by decide +kernel, by decide +kernel⟩
  · exact ⟨383123885216472214589586736980536667338599832404066303, p_383123885216472214589586736980536667338599832404066303, by decide +kernel, by decide +kernel⟩
  · exact ⟨742302527606914915684247571732333140192754422654173183, p_742302527606914915684247571732333140192754422654173183, by decide +kernel, by decide +kernel⟩
  · exact ⟨1532495175490478845067883634352174068575397307809267711, p_1532495175490478845067883634352174068575397307809267711, by decide +kernel, by decide +kernel⟩
  · exact ⟨3064991081731777716716694014686537110102494697828122623, p_3064991081731777716716694014686537110102494697828122623, by decide +kernel, by decide +kernel⟩
  · exact ⟨6129982163463555430774932117031404988667342367099961343, p_6129982163463555430774932117031404988667342367099961343, by decide +kernel, by decide +kernel⟩
  · exact ⟨11493716556491378844537461857180968485629679215168192511, p_11493716556491378844537461857180968485629679215168192511, by decide +kernel, by decide +kernel⟩
  · exact ⟨24519180365015908311439427077168195288076156130662285311, p_24519180365015908311439427077168195288076156130662285311, by decide +kernel, by decide +kernel⟩
  · exact ⟨49039857307708443467467104868809891514614158674165235711, p_49039857307708443467467104868809891514614158674165235711, by decide +kernel, by decide +kernel⟩
  · exact ⟨73559785961562665200536043302846502798676813784874483711, p_73559785961562665200536043302846502798676813784874483711, by decide +kernel, by decide +kernel⟩
  · exact ⟨196159429230744565423288778315099363249653382320700260351, p_196159429230744565423288778315099363249653382320700260351, by decide +kernel, by decide +kernel⟩
  · exact ⟨392318858461664760146587022622586459041613134233813884927, p_392318858461664760146587022622586459041613134233813884927, by decide +kernel, by decide +kernel⟩
  · exact ⟨784637716917626104708649838356918117506430365614087339007, p_784637716917626104708649838356918117506430365614087339007, by decide +kernel, by decide +kernel⟩
  · exact ⟨1569274685557831877536611697140413973487062932590501560319, p_1569274685557831877536611697140413973487062932590501560319, by decide +kernel, by decide +kernel⟩
  · exact ⟨3138550867693340381916565483608038620771716998138339261951, p_3138550867693340381916565483608038620771716998138339261951, by decide +kernel, by decide +kernel⟩
  · exact ⟨6277101735386680763835789423207661580399076950762946822143, p_6277101735386680763835789423207661580399076950762946822143, by decide +kernel, by decide +kernel⟩
  · exact ⟨10984928036926691336701997666647136901195891571329817640951, p_10984928036926691336701997666647136901195891571329817640951, by decide +kernel, by decide +kernel⟩
  · exact ⟨25108406941546723055002875325909727163167115307467208130527, p_25108406941546723055002875325909727163167115307467208130527, by decide +kernel, by decide +kernel⟩
  · exact ⟨50216813883093446110686315385661331328671197545528528207871, p_50216813883093446110686315385661331328671197545528528207871, by decide +kernel, by decide +kernel⟩
  · exact ⟨99648989675119137969182010033258580139627873564549430902783, p_99648989675119137969182010033258580139627873564549430902783, by decide +kernel, by decide +kernel⟩
  · exact ⟨200867255531643033613105703750343217452223401623346613321727, p_200867255531643033613105703750343217452223401623346613321727, by decide +kernel, by decide +kernel⟩
  · exact ⟨401734511064746855261644170105350044116313563858263208886271, p_401734511064746855261644170105350044116313563858263208886271, by decide +kernel, by decide +kernel⟩
  · exact ⟨803469022129495137770981046170502073098587221294803805274111, p_803469022129495137770981046170502073098587221294803805274111, by decide +kernel, by decide +kernel⟩
  · exact ⟨1606938044258807587837295729476387141918113458405335839539191, p_1606938044258807587837295729476387141918113458405335839539191, by decide +kernel, by decide +kernel⟩
  · exact ⟨3213876088517980551083201084328099657151119589741637142577151, p_3213876088517980551083201084328099657151119589741637142577151, by decide +kernel, by decide +kernel⟩
  · exact ⟨6427752177035961057560913454432669111601961436115540037861311, p_6427752177035961057560913454432669111601961436115540037861311, by decide +kernel, by decide +kernel⟩
  · exact ⟨12654637098539548419892951477186655494862348576039493443778559, p_12654637098539548419892951477186655494862348576039493443778559, by decide +kernel, by decide +kernel⟩
