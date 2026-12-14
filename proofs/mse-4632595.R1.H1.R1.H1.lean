import OMAReductions.R_mse_4632595_R1_H1_R1
import Mathlib

/-!
The witness pairs come from the merged reduction. Each corresponding prime
is verified by Lucas's criterion. The certificates include the prime
factors of all relevant predecessors, ordered from smallest to largest.
-/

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


private theorem lucasFromFactors (n base : ℕ) (factors : List (ℕ × ℕ))
    (hprod : (factors.map fun f => f.1 ^ f.2).prod = n - 1)
    (hpow : (base : ZMod n) ^ (n - 1) = 1)
    (hcheck : ∀ f ∈ factors, f.1.Prime ∧ (base : ZMod n) ^ ((n - 1) / f.1) ≠ 1) :
    n.Prime := by
  apply lucas_primality n (base : ZMod n) hpow
  intro q hq hqd
  rw [← hprod] at hqd
  obtain ⟨f, hf, rfl⟩ := prime_dvd_factors q hq factors (fun f h => (hcheck f h).1) hqd
  exact (hcheck f hf).2

set_option maxRecDepth 4096 in
private theorem prime_2 : Nat.Prime 2 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_3 : Nat.Prime 3 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_5 : Nat.Prime 5 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_7 : Nat.Prime 7 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_11 : Nat.Prime 11 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_13 : Nat.Prime 13 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_17 : Nat.Prime 17 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_19 : Nat.Prime 19 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_23 : Nat.Prime 23 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_29 : Nat.Prime 29 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_31 : Nat.Prime 31 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_37 : Nat.Prime 37 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_41 : Nat.Prime 41 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_43 : Nat.Prime 43 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_47 : Nat.Prime 47 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_53 : Nat.Prime 53 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_59 : Nat.Prime 59 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_61 : Nat.Prime 61 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_67 : Nat.Prime 67 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_71 : Nat.Prime 71 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_79 : Nat.Prime 79 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_83 : Nat.Prime 83 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_89 : Nat.Prime 89 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_97 : Nat.Prime 97 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_103 : Nat.Prime 103 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_107 : Nat.Prime 107 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_109 : Nat.Prime 109 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_113 : Nat.Prime 113 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_127 : Nat.Prime 127 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_137 : Nat.Prime 137 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_139 : Nat.Prime 139 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_151 : Nat.Prime 151 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_157 : Nat.Prime 157 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_163 : Nat.Prime 163 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_173 : Nat.Prime 173 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_179 : Nat.Prime 179 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_181 : Nat.Prime 181 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_191 : Nat.Prime 191 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_193 : Nat.Prime 193 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_197 : Nat.Prime 197 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_199 : Nat.Prime 199 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_223 : Nat.Prime 223 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_233 : Nat.Prime 233 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_239 : Nat.Prime 239 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_251 : Nat.Prime 251 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_263 : Nat.Prime 263 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_269 : Nat.Prime 269 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_271 : Nat.Prime 271 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_283 : Nat.Prime 283 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_293 : Nat.Prime 293 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_307 : Nat.Prime 307 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_311 : Nat.Prime 311 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_313 : Nat.Prime 313 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_347 : Nat.Prime 347 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_349 : Nat.Prime 349 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_353 : Nat.Prime 353 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_383 : Nat.Prime 383 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_433 : Nat.Prime 433 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_449 : Nat.Prime 449 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_463 : Nat.Prime 463 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_491 : Nat.Prime 491 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_503 : Nat.Prime 503 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_509 : Nat.Prime 509 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_523 : Nat.Prime 523 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_541 : Nat.Prime 541 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_547 : Nat.Prime 547 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_563 : Nat.Prime 563 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_569 : Nat.Prime 569 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_577 : Nat.Prime 577 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_593 : Nat.Prime 593 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_607 : Nat.Prime 607 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_661 : Nat.Prime 661 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_683 : Nat.Prime 683 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_701 : Nat.Prime 701 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_719 : Nat.Prime 719 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_727 : Nat.Prime 727 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_743 : Nat.Prime 743 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_751 : Nat.Prime 751 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_769 : Nat.Prime 769 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_839 : Nat.Prime 839 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_853 : Nat.Prime 853 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_857 : Nat.Prime 857 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_919 : Nat.Prime 919 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_937 : Nat.Prime 937 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_971 : Nat.Prime 971 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_1021 : Nat.Prime 1021 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_1031 : Nat.Prime 1031 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_1051 : Nat.Prime 1051 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_1087 : Nat.Prime 1087 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_1093 : Nat.Prime 1093 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_1103 : Nat.Prime 1103 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_1163 : Nat.Prime 1163 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_1181 : Nat.Prime 1181 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_1237 : Nat.Prime 1237 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_1279 : Nat.Prime 1279 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_1301 : Nat.Prime 1301 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_1307 : Nat.Prime 1307 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_1373 : Nat.Prime 1373 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_1427 : Nat.Prime 1427 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_1487 : Nat.Prime 1487 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_1553 : Nat.Prime 1553 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_1571 : Nat.Prime 1571 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_1607 : Nat.Prime 1607 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_1609 : Nat.Prime 1609 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_1627 : Nat.Prime 1627 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_1699 : Nat.Prime 1699 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_1733 : Nat.Prime 1733 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_1759 : Nat.Prime 1759 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_1801 : Nat.Prime 1801 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_1847 : Nat.Prime 1847 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_1931 : Nat.Prime 1931 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_1933 : Nat.Prime 1933 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_2063 : Nat.Prime 2063 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_2081 : Nat.Prime 2081 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_2089 : Nat.Prime 2089 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_2131 : Nat.Prime 2131 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_2161 : Nat.Prime 2161 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_2393 : Nat.Prime 2393 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_2593 : Nat.Prime 2593 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_2693 : Nat.Prime 2693 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_2879 : Nat.Prime 2879 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_2927 : Nat.Prime 2927 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_3037 : Nat.Prime 3037 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_3221 : Nat.Prime 3221 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_3301 : Nat.Prime 3301 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_3359 : Nat.Prime 3359 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_3449 : Nat.Prime 3449 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_3469 : Nat.Prime 3469 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_3511 : Nat.Prime 3511 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_3547 : Nat.Prime 3547 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_3571 : Nat.Prime 3571 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_3659 : Nat.Prime 3659 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_3671 : Nat.Prime 3671 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_4217 : Nat.Prime 4217 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_4363 : Nat.Prime 4363 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_4463 : Nat.Prime 4463 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_4547 : Nat.Prime 4547 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_5081 : Nat.Prime 5081 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_5503 : Nat.Prime 5503 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_5557 : Nat.Prime 5557 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_5641 : Nat.Prime 5641 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_5749 : Nat.Prime 5749 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_5851 : Nat.Prime 5851 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_5923 : Nat.Prime 5923 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_5953 : Nat.Prime 5953 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_6217 : Nat.Prime 6217 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_6247 : Nat.Prime 6247 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_6323 : Nat.Prime 6323 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_6397 : Nat.Prime 6397 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_6991 : Nat.Prime 6991 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_7297 : Nat.Prime 7297 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_7933 : Nat.Prime 7933 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_8161 : Nat.Prime 8161 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_9689 : Nat.Prime 9689 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_9719 : Nat.Prime 9719 := by norm_num1
set_option maxRecDepth 4096 in
private theorem prime_9929 : Nat.Prime 9929 := by norm_num1

private theorem prime_10061 : Nat.Prime 10061 := by
  apply lucasFromFactors 10061 3 [(2, 2), (5, 1), (503, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_503

private theorem prime_10223 : Nat.Prime 10223 := by
  apply lucasFromFactors 10223 5 [(2, 1), (19, 1), (269, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_19
    · exact prime_269

private theorem prime_10369 : Nat.Prime 10369 := by
  apply lucasFromFactors 10369 13 [(2, 7), (3, 4)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3

private theorem prime_11083 : Nat.Prime 11083 := by
  apply lucasFromFactors 11083 2 [(2, 1), (3, 1), (1847, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_1847

private theorem prime_11411 : Nat.Prime 11411 := by
  apply lucasFromFactors 11411 7 [(2, 1), (5, 1), (7, 1), (163, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_163

private theorem prime_12037 : Nat.Prime 12037 := by
  apply lucasFromFactors 12037 5 [(2, 2), (3, 1), (17, 1), (59, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_59

private theorem prime_12569 : Nat.Prime 12569 := by
  apply lucasFromFactors 12569 3 [(2, 3), (1571, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_1571

private theorem prime_12647 : Nat.Prime 12647 := by
  apply lucasFromFactors 12647 5 [(2, 1), (6323, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_6323

private theorem prime_12791 : Nat.Prime 12791 := by
  apply lucasFromFactors 12791 7 [(2, 1), (5, 1), (1279, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_1279

private theorem prime_13049 : Nat.Prime 13049 := by
  apply lucasFromFactors 13049 3 [(2, 3), (7, 1), (233, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_7
    · exact prime_233

private theorem prime_13441 : Nat.Prime 13441 := by
  apply lucasFromFactors 13441 11 [(2, 7), (3, 1), (5, 1), (7, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7

private theorem prime_14431 : Nat.Prime 14431 := by
  apply lucasFromFactors 14431 3 [(2, 1), (3, 1), (5, 1), (13, 1), (37, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_37

private theorem prime_14797 : Nat.Prime 14797 := by
  apply lucasFromFactors 14797 2 [(2, 2), (3, 3), (137, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_137

private theorem prime_15139 : Nat.Prime 15139 := by
  apply lucasFromFactors 15139 2 [(2, 1), (3, 2), (29, 2)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_29

private theorem prime_15269 : Nat.Prime 15269 := by
  apply lucasFromFactors 15269 2 [(2, 2), (11, 1), (347, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_11
    · exact prime_347

private theorem prime_15749 : Nat.Prime 15749 := by
  apply lucasFromFactors 15749 2 [(2, 2), (31, 1), (127, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_31
    · exact prime_127

private theorem prime_16091 : Nat.Prime 16091 := by
  apply lucasFromFactors 16091 6 [(2, 1), (5, 1), (1609, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_1609

private theorem prime_16097 : Nat.Prime 16097 := by
  apply lucasFromFactors 16097 3 [(2, 5), (503, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_503

private theorem prime_16481 : Nat.Prime 16481 := by
  apply lucasFromFactors 16481 6 [(2, 5), (5, 1), (103, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_103

private theorem prime_19009 : Nat.Prime 19009 := by
  apply lucasFromFactors 19009 23 [(2, 6), (3, 3), (11, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_11

private theorem prime_21283 : Nat.Prime 21283 := by
  apply lucasFromFactors 21283 11 [(2, 1), (3, 1), (3547, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_3547

private theorem prime_21379 : Nat.Prime 21379 := by
  apply lucasFromFactors 21379 2 [(2, 1), (3, 1), (7, 1), (509, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_509

private theorem prime_23017 : Nat.Prime 23017 := by
  apply lucasFromFactors 23017 5 [(2, 3), (3, 1), (7, 1), (137, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_137

private theorem prime_23081 : Nat.Prime 23081 := by
  apply lucasFromFactors 23081 3 [(2, 3), (5, 1), (577, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_577

private theorem prime_25303 : Nat.Prime 25303 := by
  apply lucasFromFactors 25303 3 [(2, 1), (3, 1), (4217, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_4217

private theorem prime_25583 : Nat.Prime 25583 := by
  apply lucasFromFactors 25583 5 [(2, 1), (12791, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_12791

private theorem prime_25589 : Nat.Prime 25589 := by
  apply lucasFromFactors 25589 2 [(2, 2), (6397, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_6397

private theorem prime_27283 : Nat.Prime 27283 := by
  apply lucasFromFactors 27283 5 [(2, 1), (3, 1), (4547, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_4547

private theorem prime_28387 : Nat.Prime 28387 := by
  apply lucasFromFactors 28387 2 [(2, 1), (3, 2), (19, 1), (83, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_83

private theorem prime_28687 : Nat.Prime 28687 := by
  apply lucasFromFactors 28687 6 [(2, 1), (3, 1), (7, 1), (683, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_683

private theorem prime_29131 : Nat.Prime 29131 := by
  apply lucasFromFactors 29131 2 [(2, 1), (3, 1), (5, 1), (971, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_971

private theorem prime_29147 : Nat.Prime 29147 := by
  apply lucasFromFactors 29147 2 [(2, 1), (13, 1), (19, 1), (59, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_13
    · exact prime_19
    · exact prime_59

private theorem prime_30539 : Nat.Prime 30539 := by
  apply lucasFromFactors 30539 2 [(2, 1), (15269, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_15269

private theorem prime_34127 : Nat.Prime 34127 := by
  apply lucasFromFactors 34127 5 [(2, 1), (113, 1), (151, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_113
    · exact prime_151

private theorem prime_35107 : Nat.Prime 35107 := by
  apply lucasFromFactors 35107 2 [(2, 1), (3, 1), (5851, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5851

private theorem prime_38653 : Nat.Prime 38653 := by
  apply lucasFromFactors 38653 2 [(2, 2), (3, 1), (3221, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_3221

private theorem prime_41413 : Nat.Prime 41413 := by
  apply lucasFromFactors 41413 6 [(2, 2), (3, 1), (7, 1), (17, 1), (29, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_17
    · exact prime_29

private theorem prime_41947 : Nat.Prime 41947 := by
  apply lucasFromFactors 41947 5 [(2, 1), (3, 1), (6991, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_6991

private theorem prime_42641 : Nat.Prime 42641 := by
  apply lucasFromFactors 42641 3 [(2, 4), (5, 1), (13, 1), (41, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_13
    · exact prime_41

private theorem prime_43783 : Nat.Prime 43783 := by
  apply lucasFromFactors 43783 3 [(2, 1), (3, 1), (7297, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_7297

private theorem prime_44053 : Nat.Prime 44053 := by
  apply lucasFromFactors 44053 2 [(2, 2), (3, 1), (3671, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_3671

private theorem prime_46141 : Nat.Prime 46141 := by
  apply lucasFromFactors 46141 10 [(2, 2), (3, 1), (5, 1), (769, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_769

private theorem prime_48677 : Nat.Prime 48677 := by
  apply lucasFromFactors 48677 2 [(2, 2), (43, 1), (283, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_43
    · exact prime_283

private theorem prime_48757 : Nat.Prime 48757 := by
  apply lucasFromFactors 48757 2 [(2, 2), (3, 1), (17, 1), (239, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_239

private theorem prime_49429 : Nat.Prime 49429 := by
  apply lucasFromFactors 49429 2 [(2, 2), (3, 2), (1373, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_1373

private theorem prime_54881 : Nat.Prime 54881 := by
  apply lucasFromFactors 54881 3 [(2, 5), (5, 1), (7, 3)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_7

private theorem prime_55333 : Nat.Prime 55333 := by
  apply lucasFromFactors 55333 6 [(2, 2), (3, 2), (29, 1), (53, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_53

private theorem prime_56431 : Nat.Prime 56431 := by
  apply lucasFromFactors 56431 3 [(2, 1), (3, 3), (5, 1), (11, 1), (19, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_19

private theorem prime_60041 : Nat.Prime 60041 := by
  apply lucasFromFactors 60041 3 [(2, 3), (5, 1), (19, 1), (79, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_19
    · exact prime_79

private theorem prime_60589 : Nat.Prime 60589 := by
  apply lucasFromFactors 60589 2 [(2, 2), (3, 4), (11, 1), (17, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_17

private theorem prime_62129 : Nat.Prime 62129 := by
  apply lucasFromFactors 62129 3 [(2, 4), (11, 1), (353, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_11
    · exact prime_353

private theorem prime_62213 : Nat.Prime 62213 := by
  apply lucasFromFactors 62213 2 [(2, 2), (103, 1), (151, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_103
    · exact prime_151

private theorem prime_69763 : Nat.Prime 69763 := by
  apply lucasFromFactors 69763 2 [(2, 1), (3, 1), (7, 1), (11, 1), (151, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_151

private theorem prime_71437 : Nat.Prime 71437 := by
  apply lucasFromFactors 71437 2 [(2, 2), (3, 1), (5953, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5953

private theorem prime_76519 : Nat.Prime 76519 := by
  apply lucasFromFactors 76519 3 [(2, 1), (3, 3), (13, 1), (109, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_109

private theorem prime_79433 : Nat.Prime 79433 := by
  apply lucasFromFactors 79433 3 [(2, 3), (9929, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_9929

private theorem prime_83737 : Nat.Prime 83737 := by
  apply lucasFromFactors 83737 5 [(2, 3), (3, 2), (1163, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_1163

private theorem prime_86587 : Nat.Prime 86587 := by
  apply lucasFromFactors 86587 3 [(2, 1), (3, 1), (14431, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_14431

private theorem prime_90917 : Nat.Prime 90917 := by
  apply lucasFromFactors 90917 2 [(2, 2), (7, 1), (17, 1), (191, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_7
    · exact prime_17
    · exact prime_191

private theorem prime_94693 : Nat.Prime 94693 := by
  apply lucasFromFactors 94693 5 [(2, 2), (3, 1), (13, 1), (607, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_607

private theorem prime_99563 : Nat.Prime 99563 := by
  apply lucasFromFactors 99563 2 [(2, 1), (67, 1), (743, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_67
    · exact prime_743

private theorem prime_99761 : Nat.Prime 99761 := by
  apply lucasFromFactors 99761 3 [(2, 4), (5, 1), (29, 1), (43, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_29
    · exact prime_43

private theorem prime_109441 : Nat.Prime 109441 := by
  apply lucasFromFactors 109441 14 [(2, 7), (3, 2), (5, 1), (19, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_19

private theorem prime_126397 : Nat.Prime 126397 := by
  apply lucasFromFactors 126397 5 [(2, 2), (3, 2), (3511, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_3511

private theorem prime_127921 : Nat.Prime 127921 := by
  apply lucasFromFactors 127921 7 [(2, 4), (3, 1), (5, 1), (13, 1), (41, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_41

private theorem prime_149297 : Nat.Prime 149297 := by
  apply lucasFromFactors 149297 3 [(2, 4), (7, 1), (31, 1), (43, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_7
    · exact prime_31
    · exact prime_43

private theorem prime_178151 : Nat.Prime 178151 := by
  apply lucasFromFactors 178151 7 [(2, 1), (5, 2), (7, 1), (509, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_509

private theorem prime_256651 : Nat.Prime 256651 := by
  apply lucasFromFactors 256651 2 [(2, 1), (3, 1), (5, 2), (29, 1), (59, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_29
    · exact prime_59

private theorem prime_285763 : Nat.Prime 285763 := by
  apply lucasFromFactors 285763 2 [(2, 1), (3, 1), (97, 1), (491, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_97
    · exact prime_491

private theorem prime_285983 : Nat.Prime 285983 := by
  apply lucasFromFactors 285983 5 [(2, 1), (23, 1), (6217, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_23
    · exact prime_6217

private theorem prime_331999 : Nat.Prime 331999 := by
  apply lucasFromFactors 331999 6 [(2, 1), (3, 1), (55333, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_55333

private theorem prime_336703 : Nat.Prime 336703 := by
  apply lucasFromFactors 336703 6 [(2, 1), (3, 1), (17, 1), (3301, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_3301

private theorem prime_358201 : Nat.Prime 358201 := by
  apply lucasFromFactors 358201 11 [(2, 3), (3, 2), (5, 2), (199, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_199

private theorem prime_447841 : Nat.Prime 447841 := by
  apply lucasFromFactors 447841 31 [(2, 5), (3, 2), (5, 1), (311, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_311

private theorem prime_474541 : Nat.Prime 474541 := by
  apply lucasFromFactors 474541 13 [(2, 2), (3, 1), (5, 1), (11, 1), (719, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_719

private theorem prime_482731 : Nat.Prime 482731 := by
  apply lucasFromFactors 482731 3 [(2, 1), (3, 1), (5, 1), (16091, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_16091

private theorem prime_527603 : Nat.Prime 527603 := by
  apply lucasFromFactors 527603 2 [(2, 1), (251, 1), (1051, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_251
    · exact prime_1051

private theorem prime_618287 : Nat.Prime 618287 := by
  apply lucasFromFactors 618287 10 [(2, 1), (23, 1), (13441, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_23
    · exact prime_13441

private theorem prime_641371 : Nat.Prime 641371 := by
  apply lucasFromFactors 641371 3 [(2, 1), (3, 1), (5, 1), (21379, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_21379

private theorem prime_658573 : Nat.Prime 658573 := by
  apply lucasFromFactors 658573 2 [(2, 2), (3, 1), (54881, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_54881

private theorem prime_776117 : Nat.Prime 776117 := by
  apply lucasFromFactors 776117 2 [(2, 2), (11, 1), (31, 1), (569, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_11
    · exact prime_31
    · exact prime_569

private theorem prime_785249 : Nat.Prime 785249 := by
  apply lucasFromFactors 785249 3 [(2, 5), (53, 1), (463, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_53
    · exact prime_463

private theorem prime_848017 : Nat.Prime 848017 := by
  apply lucasFromFactors 848017 5 [(2, 4), (3, 3), (13, 1), (151, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_151

private theorem prime_946931 : Nat.Prime 946931 := by
  apply lucasFromFactors 946931 2 [(2, 1), (5, 1), (94693, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_94693

private theorem prime_965857 : Nat.Prime 965857 := by
  apply lucasFromFactors 965857 5 [(2, 5), (3, 1), (10061, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_10061

private theorem prime_977539 : Nat.Prime 977539 := by
  apply lucasFromFactors 977539 2 [(2, 1), (3, 1), (191, 1), (853, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_191
    · exact prime_853

private theorem prime_1022449 : Nat.Prime 1022449 := by
  apply lucasFromFactors 1022449 19 [(2, 4), (3, 1), (7, 1), (17, 1), (179, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_17
    · exact prime_179

private theorem prime_1070933 : Nat.Prime 1070933 := by
  apply lucasFromFactors 1070933 2 [(2, 2), (17, 1), (15749, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_17
    · exact prime_15749

private theorem prime_1102429 : Nat.Prime 1102429 := by
  apply lucasFromFactors 1102429 2 [(2, 2), (3, 2), (113, 1), (271, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_113
    · exact prime_271

private theorem prime_1246283 : Nat.Prime 1246283 := by
  apply lucasFromFactors 1246283 2 [(2, 1), (383, 1), (1627, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_383
    · exact prime_1627

private theorem prime_1279211 : Nat.Prime 1279211 := by
  apply lucasFromFactors 1279211 14 [(2, 1), (5, 1), (127921, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_127921

private theorem prime_2003509 : Nat.Prime 2003509 := by
  apply lucasFromFactors 2003509 2 [(2, 2), (3, 3), (13, 1), (1427, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_1427

private theorem prime_2089693 : Nat.Prime 2089693 := by
  apply lucasFromFactors 2089693 6 [(2, 2), (3, 3), (11, 1), (1759, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_1759

private theorem prime_2516963 : Nat.Prime 2516963 := by
  apply lucasFromFactors 2516963 2 [(2, 1), (7, 1), (37, 1), (43, 1), (113, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_7
    · exact prime_37
    · exact prime_43
    · exact prime_113

private theorem prime_2704937 : Nat.Prime 2704937 := by
  apply lucasFromFactors 2704937 5 [(2, 3), (13, 1), (31, 1), (839, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_13
    · exact prime_31
    · exact prime_839

private theorem prime_2736491 : Nat.Prime 2736491 := by
  apply lucasFromFactors 2736491 2 [(2, 1), (5, 1), (17, 1), (16097, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_17
    · exact prime_16097

private theorem prime_2831557 : Nat.Prime 2831557 := by
  apply lucasFromFactors 2831557 2 [(2, 2), (3, 1), (7, 1), (13, 1), (2593, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_2593

private theorem prime_3117481 : Nat.Prime 3117481 := by
  apply lucasFromFactors 3117481 7 [(2, 3), (3, 1), (5, 1), (83, 1), (313, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_83
    · exact prime_313

private theorem prime_3147679 : Nat.Prime 3147679 := by
  apply lucasFromFactors 3147679 6 [(2, 1), (3, 2), (31, 1), (5641, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_31
    · exact prime_5641

private theorem prime_3165619 : Nat.Prime 3165619 := by
  apply lucasFromFactors 3165619 2 [(2, 1), (3, 1), (527603, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_527603

private theorem prime_3395867 : Nat.Prime 3395867 := by
  apply lucasFromFactors 3395867 2 [(2, 1), (41, 1), (41413, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_41
    · exact prime_41413

private theorem prime_3909593 : Nat.Prime 3909593 := by
  apply lucasFromFactors 3909593 5 [(2, 3), (17, 2), (19, 1), (89, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_17
    · exact prime_19
    · exact prime_89

private theorem prime_5033927 : Nat.Prime 5033927 := by
  apply lucasFromFactors 5033927 5 [(2, 1), (2516963, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_2516963

private theorem prime_5472983 : Nat.Prime 5472983 := by
  apply lucasFromFactors 5472983 5 [(2, 1), (2736491, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_2736491

private theorem prime_6127283 : Nat.Prime 6127283 := by
  apply lucasFromFactors 6127283 2 [(2, 1), (7, 1), (269, 1), (1627, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_7
    · exact prime_269
    · exact prime_1627

private theorem prime_6359473 : Nat.Prime 6359473 := by
  apply lucasFromFactors 6359473 15 [(2, 4), (3, 4), (7, 1), (701, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_701

private theorem prime_6378133 : Nat.Prime 6378133 := by
  apply lucasFromFactors 6378133 5 [(2, 2), (3, 1), (67, 1), (7933, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_67
    · exact prime_7933

private theorem prime_6425599 : Nat.Prime 6425599 := by
  apply lucasFromFactors 6425599 6 [(2, 1), (3, 1), (1070933, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_1070933

private theorem prime_7518821 : Nat.Prime 7518821 := by
  apply lucasFromFactors 7518821 2 [(2, 2), (5, 1), (109, 1), (3449, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_109
    · exact prime_3449

private theorem prime_7768961 : Nat.Prime 7768961 := by
  apply lucasFromFactors 7768961 3 [(2, 7), (5, 1), (61, 1), (199, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_61
    · exact prime_199

private theorem prime_8014037 : Nat.Prime 8014037 := by
  apply lucasFromFactors 8014037 2 [(2, 2), (2003509, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_2003509

private theorem prime_15037643 : Nat.Prime 15037643 := by
  apply lucasFromFactors 15037643 2 [(2, 1), (7518821, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_7518821

private theorem prime_16229623 : Nat.Prime 16229623 := by
  apply lucasFromFactors 16229623 3 [(2, 1), (3, 1), (2704937, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_2704937

private theorem prime_16380961 : Nat.Prime 16380961 := by
  apply lucasFromFactors 16380961 29 [(2, 5), (3, 1), (5, 1), (34127, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_34127

private theorem prime_17032201 : Nat.Prime 17032201 := by
  apply lucasFromFactors 17032201 17 [(2, 3), (3, 1), (5, 2), (28387, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_28387

private theorem prime_24845893 : Nat.Prime 24845893 := by
  apply lucasFromFactors 24845893 2 [(2, 2), (3, 1), (47, 1), (44053, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_47
    · exact prime_44053

private theorem prime_28372247 : Nat.Prime 28372247 := by
  apply lucasFromFactors 28372247 5 [(2, 1), (7, 1), (41, 1), (49429, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_7
    · exact prime_41
    · exact prime_49429

private theorem prime_33768421 : Nat.Prime 33768421 := by
  apply lucasFromFactors 33768421 10 [(2, 2), (3, 1), (5, 1), (7, 1), (37, 1), (41, 1), (53, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_37
    · exact prime_41
    · exact prime_53

private theorem prime_43771391 : Nat.Prime 43771391 := by
  apply lucasFromFactors 43771391 17 [(2, 1), (5, 1), (13, 1), (336703, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_13
    · exact prime_336703

private theorem prime_56509913 : Nat.Prime 56509913 := by
  apply lucasFromFactors 56509913 3 [(2, 3), (43, 1), (61, 1), (2693, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_43
    · exact prime_61
    · exact prime_2693

private theorem prime_61545553 : Nat.Prime 61545553 := by
  apply lucasFromFactors 61545553 7 [(2, 4), (3, 1), (233, 1), (5503, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_233
    · exact prime_5503

private theorem prime_67828703 : Nat.Prime 67828703 := by
  apply lucasFromFactors 67828703 5 [(2, 1), (23, 1), (113, 1), (13049, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_23
    · exact prime_113
    · exact prime_13049

private theorem prime_67917341 : Nat.Prime 67917341 := by
  apply lucasFromFactors 67917341 2 [(2, 2), (5, 1), (3395867, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_3395867

private theorem prime_73676821 : Nat.Prime 73676821 := by
  apply lucasFromFactors 73676821 2 [(2, 2), (3, 1), (5, 1), (7, 1), (23, 1), (29, 1), (263, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_23
    · exact prime_29
    · exact prime_263

private theorem prime_81690881 : Nat.Prime 81690881 := by
  apply lucasFromFactors 81690881 3 [(2, 8), (5, 1), (19, 1), (3359, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_19
    · exact prime_3359

private theorem prime_86818937 : Nat.Prime 86818937 := by
  apply lucasFromFactors 86818937 3 [(2, 3), (109, 1), (99563, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_109
    · exact prime_99563

private theorem prime_97660201 : Nat.Prime 97660201 := by
  apply lucasFromFactors 97660201 13 [(2, 3), (3, 1), (5, 2), (11, 1), (14797, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_14797

private theorem prime_99634949 : Nat.Prime 99634949 := by
  apply lucasFromFactors 99634949 2 [(2, 2), (7, 1), (1487, 1), (2393, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_7
    · exact prime_1487
    · exact prime_2393

private theorem prime_100292737 : Nat.Prime 100292737 := by
  apply lucasFromFactors 100292737 5 [(2, 7), (3, 1), (47, 1), (5557, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_47
    · exact prime_5557

private theorem prime_102193207 : Nat.Prime 102193207 := by
  apply lucasFromFactors 102193207 3 [(2, 1), (3, 1), (17032201, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_17032201

private theorem prime_135657407 : Nat.Prime 135657407 := by
  apply lucasFromFactors 135657407 5 [(2, 1), (67828703, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_67828703

private theorem prime_246442289 : Nat.Prime 246442289 := by
  apply lucasFromFactors 246442289 3 [(2, 4), (43, 1), (358201, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_43
    · exact prime_358201

private theorem prime_246918283 : Nat.Prime 246918283 := by
  apply lucasFromFactors 246918283 2 [(2, 1), (3, 1), (13, 1), (3165619, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_3165619

private theorem prime_370319969 : Nat.Prime 370319969 := by
  apply lucasFromFactors 370319969 3 [(2, 5), (191, 1), (60589, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_191
    · exact prime_60589

private theorem prime_405221053 : Nat.Prime 405221053 := by
  apply lucasFromFactors 405221053 5 [(2, 2), (3, 1), (33768421, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_33768421

private theorem prime_481344821 : Nat.Prime 481344821 := by
  apply lucasFromFactors 481344821 2 [(2, 2), (5, 1), (11, 1), (173, 1), (12647, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_173
    · exact prime_12647

private theorem prime_593106803 : Nat.Prime 593106803 := by
  apply lucasFromFactors 593106803 2 [(2, 1), (269, 1), (1102429, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_269
    · exact prime_1102429

private theorem prime_689365769 : Nat.Prime 689365769 := by
  apply lucasFromFactors 689365769 3 [(2, 3), (7, 1), (13, 1), (946931, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_7
    · exact prime_13
    · exact prime_946931

private theorem prime_1288658317 : Nat.Prime 1288658317 := by
  apply lucasFromFactors 1288658317 13 [(2, 2), (3, 1), (11, 1), (173, 1), (56431, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_173
    · exact prime_56431

private theorem prime_1757883619 : Nat.Prime 1757883619 := by
  apply lucasFromFactors 1757883619 2 [(2, 1), (3, 2), (97660201, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_97660201

private theorem prime_1871917067 : Nat.Prime 1871917067 := by
  apply lucasFromFactors 1871917067 2 [(2, 1), (751, 1), (1246283, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_751
    · exact prime_1246283

private theorem prime_1874268757 : Nat.Prime 1874268757 := by
  apply lucasFromFactors 1874268757 2 [(2, 2), (3, 2), (19, 1), (181, 1), (15139, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_181
    · exact prime_15139

private theorem prime_2290166303 : Nat.Prime 2290166303 := by
  apply lucasFromFactors 2290166303 5 [(2, 1), (59, 1), (1021, 1), (19009, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_59
    · exact prime_1021
    · exact prime_19009

private theorem prime_2971214929 : Nat.Prime 2971214929 := by
  apply lucasFromFactors 2971214929 26 [(2, 4), (3, 2), (11, 1), (193, 1), (9719, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_193
    · exact prime_9719

private theorem prime_3030562181 : Nat.Prime 3030562181 := by
  apply lucasFromFactors 3030562181 2 [(2, 2), (5, 1), (5923, 1), (25583, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_5923
    · exact prime_25583

private theorem prime_3795452593 : Nat.Prime 3795452593 := by
  apply lucasFromFactors 3795452593 5 [(2, 4), (3, 1), (8161, 1), (9689, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_8161
    · exact prime_9689

private theorem prime_4670588077 : Nat.Prime 4670588077 := by
  apply lucasFromFactors 4670588077 2 [(2, 2), (3, 1), (7, 2), (11, 1), (347, 1), (2081, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_347
    · exact prime_2081

private theorem prime_10675893329 : Nat.Prime 10675893329 := by
  apply lucasFromFactors 10675893329 3 [(2, 4), (107, 1), (293, 1), (21283, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_107
    · exact prime_293
    · exact prime_21283

private theorem prime_11575876777 : Nat.Prime 11575876777 := by
  apply lucasFromFactors 11575876777 5 [(2, 3), (3, 1), (17, 1), (28372247, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_28372247

private theorem prime_16132245263 : Nat.Prime 16132245263 := by
  apply lucasFromFactors 16132245263 5 [(2, 1), (7, 1), (71, 1), (16229623, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_7
    · exact prime_71
    · exact prime_16229623

private theorem prime_20365011019 : Nat.Prime 20365011019 := by
  apply lucasFromFactors 20365011019 2 [(2, 1), (3, 2), (11, 1), (1031, 1), (99761, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_1031
    · exact prime_99761

private theorem prime_24244497449 : Nat.Prime 24244497449 := by
  apply lucasFromFactors 24244497449 3 [(2, 3), (3030562181, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3030562181

private theorem prime_25299863999 : Nat.Prime 25299863999 := by
  apply lucasFromFactors 25299863999 11 [(2, 1), (17, 2), (43771391, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_17
    · exact prime_43771391

private theorem prime_39718368367 : Nat.Prime 39718368367 := by
  apply lucasFromFactors 39718368367 3 [(2, 1), (3, 1), (127, 1), (157, 1), (331999, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_127
    · exact prime_157
    · exact prime_331999

private theorem prime_84505701223 : Nat.Prime 84505701223 := by
  apply lucasFromFactors 84505701223 3 [(2, 1), (3, 4), (31, 1), (1021, 1), (16481, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_31
    · exact prime_1021
    · exact prime_16481

private theorem prime_184381839419 : Nat.Prime 184381839419 := by
  apply lucasFromFactors 184381839419 6 [(2, 1), (7, 2), (17, 1), (179, 1), (618287, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_7
    · exact prime_17
    · exact prime_179
    · exact prime_618287

private theorem prime_220691159719 : Nat.Prime 220691159719 := by
  apply lucasFromFactors 220691159719 6 [(2, 1), (3, 1), (191, 1), (197, 1), (977539, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_191
    · exact prime_197
    · exact prime_977539

private theorem prime_225851433683 : Nat.Prime 225851433683 := by
  apply lucasFromFactors 225851433683 2 [(2, 1), (7, 1), (16132245263, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_7
    · exact prime_16132245263

private theorem prime_288454397069 : Nat.Prime 288454397069 := by
  apply lucasFromFactors 288454397069 2 [(2, 2), (19, 1), (3795452593, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_19
    · exact prime_3795452593

private theorem prime_453296396341 : Nat.Prime 453296396341 := by
  apply lucasFromFactors 453296396341 2 [(2, 2), (3, 3), (5, 1), (137, 1), (6127283, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_137
    · exact prime_6127283

private theorem prime_545489872919 : Nat.Prime 545489872919 := by
  apply lucasFromFactors 545489872919 29 [(2, 1), (69763, 1), (3909593, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_69763
    · exact prime_3909593

private theorem prime_591286718933 : Nat.Prime 591286718933 := by
  apply lucasFromFactors 591286718933 2 [(2, 2), (7, 1), (13, 1), (19, 1), (1021, 1), (83737, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_7
    · exact prime_13
    · exact prime_19
    · exact prime_1021
    · exact prime_83737

private theorem prime_928560083497 : Nat.Prime 928560083497 := by
  apply lucasFromFactors 928560083497 10 [(2, 3), (3, 1), (29, 1), (1699, 1), (785249, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_1699
    · exact prime_785249

private theorem prime_1123715107643 : Nat.Prime 1123715107643 := by
  apply lucasFromFactors 1123715107643 2 [(2, 1), (103, 1), (1733, 1), (3147679, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_103
    · exact prime_1733
    · exact prime_3147679

private theorem prime_1548008755831 : Nat.Prime 1548008755831 := by
  apply lucasFromFactors 1548008755831 3 [(2, 1), (3, 2), (5, 1), (29, 1), (593106803, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_29
    · exact prime_593106803

private theorem prime_1605092828363 : Nat.Prime 1605092828363 := by
  apply lucasFromFactors 1605092828363 2 [(2, 1), (97, 1), (1301, 1), (6359473, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_97
    · exact prime_1301
    · exact prime_6359473

private theorem prime_2037926920583 : Nat.Prime 2037926920583 := by
  apply lucasFromFactors 2037926920583 5 [(2, 1), (7, 2), (127, 1), (1801, 1), (90917, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_7
    · exact prime_127
    · exact prime_1801
    · exact prime_90917

private theorem prime_2215651919801 : Nat.Prime 2215651919801 := by
  apply lucasFromFactors 2215651919801 3 [(2, 3), (5, 2), (11, 1), (28687, 1), (35107, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_28687
    · exact prime_35107

private theorem prime_3026260675241 : Nat.Prime 3026260675241 := by
  apply lucasFromFactors 3026260675241 6 [(2, 3), (5, 1), (11, 1), (79433, 1), (86587, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_79433
    · exact prime_86587

private theorem prime_8661830746187 : Nat.Prime 8661830746187 := by
  apply lucasFromFactors 8661830746187 5 [(2, 1), (17, 1), (29, 1), (307, 1), (937, 1), (30539, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_17
    · exact prime_29
    · exact prime_307
    · exact prime_937
    · exact prime_30539

private theorem prime_9588758960813 : Nat.Prime 9588758960813 := by
  apply lucasFromFactors 9588758960813 2 [(2, 2), (1279, 1), (1874268757, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_1279
    · exact prime_1874268757

private theorem prime_10909797458381 : Nat.Prime 10909797458381 := by
  apply lucasFromFactors 10909797458381 2 [(2, 2), (5, 1), (545489872919, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_545489872919

private theorem prime_14821088386157 : Nat.Prime 14821088386157 := by
  apply lucasFromFactors 14821088386157 2 [(2, 2), (13, 1), (4463, 1), (6247, 1), (10223, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_13
    · exact prime_4463
    · exact prime_6247
    · exact prime_10223

private theorem prime_34506414711421 : Nat.Prime 34506414711421 := by
  apply lucasFromFactors 34506414711421 2 [(2, 2), (3, 1), (5, 1), (1553, 1), (370319969, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_1553
    · exact prime_370319969

private theorem prime_96185658475057 : Nat.Prime 96185658475057 := by
  apply lucasFromFactors 96185658475057 5 [(2, 4), (3, 1), (23081, 1), (86818937, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_23081
    · exact prime_86818937

private theorem prime_128103522271303 : Nat.Prime 128103522271303 := by
  apply lucasFromFactors 128103522271303 6 [(2, 1), (3, 1), (19, 1), (1123715107643, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_1123715107643

private theorem prime_163933300106669 : Nat.Prime 163933300106669 := by
  apply lucasFromFactors 163933300106669 2 [(2, 2), (6378133, 1), (6425599, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_6378133
    · exact prime_6425599

private theorem prime_190392490709101 : Nat.Prime 190392490709101 := by
  apply lucasFromFactors 190392490709101 2 [(2, 2), (3, 2), (5, 2), (38653, 1), (5472983, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_38653
    · exact prime_5472983

private theorem prime_272394017730827 : Nat.Prime 272394017730827 := by
  apply lucasFromFactors 272394017730827 2 [(2, 1), (17, 1), (6217, 1), (1288658317, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_17
    · exact prime_6217
    · exact prime_1288658317

private theorem prime_276016778823659 : Nat.Prime 276016778823659 := by
  apply lucasFromFactors 276016778823659 2 [(2, 1), (17, 1), (103, 1), (1237, 1), (5749, 1), (11083, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_17
    · exact prime_103
    · exact prime_1237
    · exact prime_5749
    · exact prime_11083

private theorem prime_332424509891927 : Nat.Prime 332424509891927 := by
  apply lucasFromFactors 332424509891927 5 [(2, 1), (179, 1), (928560083497, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_179
    · exact prime_928560083497

private theorem prime_498454011877667 : Nat.Prime 498454011877667 := by
  apply lucasFromFactors 498454011877667 2 [(2, 1), (13, 1), (17, 1), (97, 1), (12037, 1), (965857, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_13
    · exact prime_17
    · exact prime_97
    · exact prime_12037
    · exact prime_965857

private theorem prime_1304969544917711 : Nat.Prime 1304969544917711 := by
  apply lucasFromFactors 1304969544917711 7 [(2, 1), (5, 1), (7, 1), (23, 1), (433, 1), (1871917067, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_23
    · exact prime_433
    · exact prime_1871917067

private theorem prime_1942082205527201 : Nat.Prime 1942082205527201 := by
  apply lucasFromFactors 1942082205527201 6 [(2, 5), (5, 2), (11, 1), (220691159719, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_220691159719

private theorem prime_4829157410605573 : Nat.Prime 4829157410605573 := by
  apply lucasFromFactors 4829157410605573 2 [(2, 2), (3, 1), (11, 1), (447841, 1), (81690881, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_447841
    · exact prime_81690881

private theorem prime_5126259610648817 : Nat.Prime 5126259610648817 := by
  apply lucasFromFactors 5126259610648817 3 [(2, 4), (31, 1), (1607, 1), (2063, 1), (3117481, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_31
    · exact prime_1607
    · exact prime_2063
    · exact prime_3117481

private theorem prime_5527939700882173 : Nat.Prime 5527939700882173 := by
  apply lucasFromFactors 5527939700882173 2 [(2, 2), (3, 1), (7, 1), (41, 1), (1605092828363, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_41
    · exact prime_1605092828363

private theorem prime_9162606801400909 : Nat.Prime 9162606801400909 := by
  apply lucasFromFactors 9162606801400909 2 [(2, 2), (3, 1), (37, 1), (1933, 1), (10675893329, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_37
    · exact prime_1933
    · exact prime_10675893329

private theorem prime_14472334009745869 : Nat.Prime 14472334009745869 := by
  apply lucasFromFactors 14472334009745869 2 [(2, 2), (3, 1), (37, 1), (113, 1), (288454397069, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_37
    · exact prime_113
    · exact prime_288454397069

private theorem prime_16817661348394267 : Nat.Prime 16817661348394267 := by
  apply lucasFromFactors 16817661348394267 2 [(2, 1), (3, 2), (41947, 1), (46141, 1), (482731, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_41947
    · exact prime_46141
    · exact prime_482731

private theorem prime_17106345986090393 : Nat.Prime 17106345986090393 := by
  apply lucasFromFactors 17106345986090393 3 [(2, 3), (223, 1), (9588758960813, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_223
    · exact prime_9588758960813

private theorem prime_34270333122820481 : Nat.Prime 34270333122820481 := by
  apply lucasFromFactors 34270333122820481 3 [(2, 7), (5, 1), (7, 1), (89, 1), (857, 1), (100292737, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_89
    · exact prime_857
    · exact prime_100292737

private theorem prime_37889062373142919 : Nat.Prime 37889062373142919 := by
  apply lucasFromFactors 37889062373142919 7 [(2, 1), (3, 2), (7, 1), (29, 1), (25589, 1), (405221053, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_29
    · exact prime_25589
    · exact prime_405221053

private theorem prime_76732664512977203 : Nat.Prime 76732664512977203 := by
  apply lucasFromFactors 76732664512977203 2 [(2, 1), (139, 1), (276016778823659, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_139
    · exact prime_276016778823659

private theorem prime_102458813859230909 : Nat.Prime 102458813859230909 := by
  apply lucasFromFactors 102458813859230909 2 [(2, 2), (12569, 1), (2037926920583, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_12569
    · exact prime_2037926920583

private theorem prime_420196140727489639 : Nat.Prime 420196140727489639 := by
  apply lucasFromFactors 420196140727489639 3 [(2, 1), (3, 2), (19, 1), (1931, 1), (126397, 1), (5033927, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_1931
    · exact prime_126397
    · exact prime_5033927

private theorem prime_679891411787178541 : Nat.Prime 679891411787178541 := by
  apply lucasFromFactors 679891411787178541 2 [(2, 2), (3, 1), (5, 1), (19, 1), (61, 1), (523, 1), (29147, 1), (641371, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_19
    · exact prime_61
    · exact prime_523
    · exact prime_29147
    · exact prime_641371

private theorem prime_1229505766310770909 : Nat.Prime 1229505766310770909 := by
  apply lucasFromFactors 1229505766310770909 6 [(2, 2), (3, 1), (102458813859230909, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_102458813859230909

private theorem prime_2099649919088958211 : Nat.Prime 2099649919088958211 := by
  apply lucasFromFactors 2099649919088958211 3 [(2, 1), (3, 2), (5, 1), (13, 1), (593, 1), (3026260675241, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_593
    · exact prime_3026260675241

private theorem prime_2371814465322758171 : Nat.Prime 2371814465322758171 := by
  apply lucasFromFactors 2371814465322758171 2 [(2, 1), (5, 1), (11, 1), (13, 1), (3659, 1), (453296396341, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_13
    · exact prime_3659
    · exact prime_453296396341

private theorem prime_3279412108413821959 : Nat.Prime 3279412108413821959 := by
  apply lucasFromFactors 3279412108413821959 13 [(2, 1), (3, 1), (10369, 1), (776117, 1), (67917341, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_10369
    · exact prime_776117
    · exact prime_67917341

private theorem prime_4660046610375483941 : Nat.Prime 4660046610375483941 := by
  apply lucasFromFactors 4660046610375483941 2 [(2, 2), (5, 1), (79, 1), (199, 1), (14821088386157, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_79
    · exact prime_199
    · exact prime_14821088386157

private theorem prime_12200160415121876683 : Nat.Prime 12200160415121876683 := by
  apply lucasFromFactors 12200160415121876683 2 [(2, 1), (3, 2), (349, 1), (1942082205527201, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_349
    · exact prime_1942082205527201

private theorem prime_51680708854858248047 : Nat.Prime 51680708854858248047 := by
  apply lucasFromFactors 51680708854858248047 5 [(2, 1), (7, 1), (23, 1), (60041, 1), (1279211, 1), (2089693, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_7
    · exact prime_23
    · exact prime_60041
    · exact prime_1279211
    · exact prime_2089693

private theorem prime_51680708854858322983 : Nat.Prime 51680708854858322983 := by
  apply lucasFromFactors 51680708854858322983 3 [(2, 1), (3, 3), (2879, 1), (332424509891927, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_2879
    · exact prime_332424509891927

private theorem prime_202749850119607544911 : Nat.Prime 202749850119607544911 := by
  apply lucasFromFactors 202749850119607544911 31 [(2, 1), (3, 1), (5, 1), (13, 1), (109, 1), (1103, 1), (76519, 1), (56509913, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_109
    · exact prime_1103
    · exact prime_76519
    · exact prime_56509913

private theorem prime_272900875019289071879 : Nat.Prime 272900875019289071879 := by
  apply lucasFromFactors 272900875019289071879 7 [(2, 1), (19, 1), (41, 1), (2131, 1), (2927, 1), (42641, 1), (658573, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_19
    · exact prime_41
    · exact prime_2131
    · exact prime_2927
    · exact prime_42641
    · exact prime_658573

private theorem prime_354224848179261915041 : Nat.Prime 354224848179261915041 := by
  apply lucasFromFactors 354224848179261915041 3 [(2, 5), (5, 1), (23017, 1), (96185658475057, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_23017
    · exact prime_96185658475057

private theorem prime_354224848179261915073 : Nat.Prime 354224848179261915073 := by
  apply lucasFromFactors 354224848179261915073 17 [(2, 6), (3, 2), (7, 2), (23, 1), (47, 1), (103, 1), (1103, 1), (102193207, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_23
    · exact prime_47
    · exact prime_103
    · exact prime_1103
    · exact prime_102193207

private theorem prime_2825280921555506194309 : Nat.Prime 2825280921555506194309 := by
  apply lucasFromFactors 2825280921555506194309 14 [(2, 2), (3, 3), (11, 1), (31, 1), (137, 1), (3037, 1), (184381839419, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_31
    · exact prime_137
    · exact prime_3037
    · exact prime_184381839419

private theorem prime_3928413764606868987421 : Nat.Prime 3928413764606868987421 := by
  apply lucasFromFactors 3928413764606868987421 7 [(2, 2), (3, 1), (5, 1), (59, 1), (61, 1), (73676821, 1), (246918283, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_59
    · exact prime_61
    · exact prime_73676821
    · exact prime_246918283

private theorem prime_4029763296036016650533 : Nat.Prime 4029763296036016650533 := by
  apply lucasFromFactors 4029763296036016650533 2 [(2, 2), (1307, 1), (43783, 1), (71437, 1), (246442289, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_1307
    · exact prime_43783
    · exact prime_71437
    · exact prime_246442289

private theorem prime_6356306993006846248181 : Nat.Prime 6356306993006846248181 := by
  apply lucasFromFactors 6356306993006846248181 2 [(2, 2), (5, 1), (89, 1), (661, 1), (919, 1), (3469, 1), (3571, 1), (474541, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_89
    · exact prime_661
    · exact prime_919
    · exact prime_3469
    · exact prime_3571
    · exact prime_474541

private theorem prime_16641027750620563662083 : Nat.Prime 16641027750620563662083 := by
  apply lucasFromFactors 16641027750620563662083 2 [(2, 1), (43, 1), (139, 1), (1933, 1), (62213, 1), (11575876777, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_43
    · exact prime_139
    · exact prime_1933
    · exact prime_62213
    · exact prime_11575876777

private theorem prime_45052768098295213011233 : Nat.Prime 45052768098295213011233 := by
  apply lucasFromFactors 45052768098295213011233 3 [(2, 5), (449, 1), (178151, 1), (285983, 1), (61545553, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_449
    · exact prime_178151
    · exact prime_285983
    · exact prime_61545553

private theorem prime_66510369635064610290227 : Nat.Prime 66510369635064610290227 := by
  apply lucasFromFactors 66510369635064610290227 2 [(2, 1), (1181, 1), (11411, 1), (62129, 1), (39718368367, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_1181
    · exact prime_11411
    · exact prime_62129
    · exact prime_39718368367

private theorem prime_781774079430987230203403 : Nat.Prime 781774079430987230203403 := by
  apply lucasFromFactors 781774079430987230203403 2 [(2, 1), (97, 1), (4029763296036016650533, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_97
    · exact prime_4029763296036016650533

private theorem prime_2046711111473984560445773 : Nat.Prime 2046711111473984560445773 := by
  apply lucasFromFactors 2046711111473984560445773 2 [(2, 2), (3, 3), (71, 1), (29131, 1), (9162606801400909, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_71
    · exact prime_29131
    · exact prime_9162606801400909

private theorem prime_107490240804472373105690833 : Nat.Prime 107490240804472373105690833 := by
  apply lucasFromFactors 107490240804472373105690833 5 [(2, 4), (3, 2), (547, 1), (285763, 1), (1022449, 1), (4670588077, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_547
    · exact prime_285763
    · exact prime_1022449
    · exact prime_4670588077

private theorem prime_184205782192048440239497901 : Nat.Prime 184205782192048440239497901 := by
  apply lucasFromFactors 184205782192048440239497901 2 [(2, 2), (5, 2), (7, 2), (13, 1), (2089, 1), (16380961, 1), (84505701223, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_2089
    · exact prime_16380961
    · exact prime_84505701223

private theorem prime_407305795904080553832067189 : Nat.Prime 407305795904080553832067189 := by
  apply lucasFromFactors 407305795904080553832067189 6 [(2, 2), (3, 3), (11, 1), (19, 1), (89, 1), (202749850119607544911, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_19
    · exact prime_89
    · exact prime_202749850119607544911

private theorem prime_3681552789627185202792508561 : Nat.Prime 3681552789627185202792508561 := by
  apply lucasFromFactors 3681552789627185202792508561 14 [(2, 4), (3, 1), (5, 1), (29, 1), (113, 1), (135657407, 1), (34506414711421, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_29
    · exact prime_113
    · exact prime_135657407
    · exact prime_34506414711421

private theorem prime_19134702400093278081449423909 : Nat.Prime 19134702400093278081449423909 := by
  apply lucasFromFactors 19134702400093278081449423909 2 [(2, 2), (83, 1), (263, 1), (25299863999, 1), (8661830746187, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_83
    · exact prime_263
    · exact prime_25299863999
    · exact prime_8661830746187

private theorem prime_97176473764039887924256102297 : Nat.Prime 97176473764039887924256102297 := by
  apply lucasFromFactors 97176473764039887924256102297 5 [(2, 3), (3, 2), (23, 1), (563, 1), (853, 1), (25303, 1), (4829157410605573, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_563
    · exact prime_853
    · exact prime_25303
    · exact prime_4829157410605573

private theorem prime_282456177403407424676589814277 : Nat.Prime 282456177403407424676589814277 := by
  apply lucasFromFactors 282456177403407424676589814277 2 [(2, 2), (13, 1), (2290166303, 1), (2371814465322758171, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_13
    · exact prime_2290166303
    · exact prime_2371814465322758171

private theorem prime_555565404224292694404015790211 : Nat.Prime 555565404224292694404015790211 := by
  apply lucasFromFactors 555565404224292694404015790211 2 [(2, 1), (5, 1), (11, 1), (17, 1), (29, 1), (47, 1), (103, 1), (7768961, 1), (272394017730827, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_17
    · exact prime_29
    · exact prime_47
    · exact prime_103
    · exact prime_7768961
    · exact prime_272394017730827

private theorem prime_1454489111232772683678306631007 : Nat.Prime 1454489111232772683678306631007 := by
  apply lucasFromFactors 1454489111232772683678306631007 5 [(2, 1), (349, 1), (1093, 1), (24845893, 1), (76732664512977203, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_349
    · exact prime_1093
    · exact prime_24845893
    · exact prime_76732664512977203

private theorem prime_3807901929474025356630900609473 : Nat.Prime 3807901929474025356630900609473 := by
  apply lucasFromFactors 3807901929474025356630900609473 3 [(2, 6), (17, 1), (19, 1), (184205782192048440239497901, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_17
    · exact prime_19
    · exact prime_184205782192048440239497901

private theorem prime_3807901929474025356630904133441 : Nat.Prime 3807901929474025356630904133441 := by
  apply lucasFromFactors 3807901929474025356630904133441 3 [(2, 6), (5, 1), (19, 1), (61, 1), (79, 1), (139, 1), (27283, 1), (34270333122820481, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_19
    · exact prime_61
    · exact prime_79
    · exact prime_139
    · exact prime_27283
    · exact prime_34270333122820481

private theorem prime_42230279526998466217810220532877 : Nat.Prime 42230279526998466217810220532877 := by
  apply lucasFromFactors 42230279526998466217810220532877 2 [(2, 2), (3, 1), (1087, 1), (48677, 1), (66510369635064610290227, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_1087
    · exact prime_48677
    · exact prime_66510369635064610290227

private theorem prime_178888609426784956165837525317751 : Nat.Prime 178888609426784956165837525317751 := by
  apply lucasFromFactors 178888609426784956165837525317751 3 [(2, 1), (3, 2), (5, 3), (7, 1), (2215651919801, 1), (5126259610648817, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_2215651919801
    · exact prime_5126259610648817

private theorem prime_757791618667731139247631372093301 : Nat.Prime 757791618667731139247631372093301 := by
  apply lucasFromFactors 757791618667731139247631372093301 2 [(2, 2), (3, 3), (5, 2), (11, 1), (19, 1), (41, 1), (727, 1), (45052768098295213011233, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_19
    · exact prime_41
    · exact prime_727
    · exact prime_45052768098295213011233

private theorem prime_1226132595394188293000174638850009 : Nat.Prime 1226132595394188293000174638850009 := by
  apply lucasFromFactors 1226132595394188293000174638850009 6 [(2, 3), (7, 2), (2161, 1), (689365769, 1), (2099649919088958211, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_7
    · exact prime_2161
    · exact prime_689365769
    · exact prime_2099649919088958211

private theorem prime_1605028404728053862623990388145911 : Nat.Prime 1605028404728053862623990388145911 := by
  apply lucasFromFactors 1605028404728053862623990388145911 23 [(2, 1), (5, 1), (47, 1), (48757, 1), (256651, 1), (272900875019289071879, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_47
    · exact prime_48757
    · exact prime_256651
    · exact prime_272900875019289071879

private theorem prime_3210056809456107725247980776291823 : Nat.Prime 3210056809456107725247980776291823 := by
  apply lucasFromFactors 3210056809456107725247980776291823 5 [(2, 1), (1605028404728053862623990388145911, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_1605028404728053862623990388145911

private theorem prime_57602132235424755885399683152315823 : Nat.Prime 57602132235424755885399683152315823 := by
  apply lucasFromFactors 57602132235424755885399683152315823 7 [(2, 1), (7, 1), (23, 1), (178888609426784956165837525317751, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_7
    · exact prime_23
    · exact prime_178888609426784956165837525317751

private theorem prime_57602132235424755886206198685290191 : Nat.Prime 57602132235424755886206198685290191 := by
  apply lucasFromFactors 57602132235424755886206198685290191 13 [(2, 1), (5, 1), (7, 1), (23, 1), (10909797458381, 1), (3279412108413821959, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_23
    · exact prime_10909797458381
    · exact prime_3279412108413821959

private theorem prime_57602132235424755886206198685365127 : Nat.Prime 57602132235424755886206198685365127 := by
  apply lucasFromFactors 57602132235424755886206198685365127 3 [(2, 1), (3, 4), (3659, 1), (97176473764039887924256102297, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_3659
    · exact prime_97176473764039887924256102297

private theorem prime_244006547798191185585064349218729099 : Nat.Prime 244006547798191185585064349218729099 := by
  apply lucasFromFactors 244006547798191185585064349218729099 3 [(2, 1), (3, 2), (11, 1), (4363, 1), (282456177403407424676589814277, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_4363
    · exact prime_282456177403407424676589814277

private theorem prime_11463113765491467692460461432058966001 : Nat.Prime 11463113765491467692460461432058966001 := by
  apply lucasFromFactors 11463113765491467692460461432058966001 14 [(2, 4), (3, 1), (5, 3), (11, 1), (17, 2), (19, 1), (31, 1), (43, 1), (61, 2), (89, 1), (181, 1), (199, 1), (307, 1), (541, 1), (109441, 2)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_17
    · exact prime_19
    · exact prime_31
    · exact prime_43
    · exact prime_61
    · exact prime_89
    · exact prime_181
    · exact prime_199
    · exact prime_307
    · exact prime_541
    · exact prime_109441

private theorem prime_30010821454963453907530667147829487297 : Nat.Prime 30010821454963453907530667147829487297 := by
  apply lucasFromFactors 30010821454963453907530667147829487297 5 [(2, 6), (3, 1), (17, 1), (19, 1), (43, 1), (2831557, 1), (24244497449, 1), (163933300106669, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_19
    · exact prime_43
    · exact prime_2831557
    · exact prime_24244497449
    · exact prime_163933300106669

private theorem prime_78569350599398894027251472817056509213 : Nat.Prime 78569350599398894027251472817056509213 := by
  apply lucasFromFactors 78569350599398894027251472817056509213 5 [(2, 2), (3, 1), (11, 1), (31, 1), (848017, 1), (8014037, 1), (2825280921555506194309, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_31
    · exact prime_848017
    · exact prime_8014037
    · exact prime_2825280921555506194309

private theorem prime_1305993980646270637551413795443826613049 : Nat.Prime 1305993980646270637551413795443826613049 := by
  apply lucasFromFactors 1305993980646270637551413795443826613049 11 [(2, 3), (3, 1), (5081, 1), (99634949, 1), (107490240804472373105690833, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5081
    · exact prime_99634949
    · exact prime_107490240804472373105690833

private theorem prime_3691087032412706639440686994833793595857 : Nat.Prime 3691087032412706639440686994833793595857 := by
  apply lucasFromFactors 3691087032412706639440686994833793595857 5 [(2, 4), (3, 2), (463, 1), (15037643, 1), (3681552789627185202792508561, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_463
    · exact prime_15037643
    · exact prime_3681552789627185202792508561

private theorem prime_25299086886458645685589327876952957041339 : Nat.Prime 25299086886458645685589327876952957041339 := by
  apply lucasFromFactors 25299086886458645685589327876952957041339 3 [(2, 1), (3, 2), (7, 1), (193, 1), (481344821, 1), (1757883619, 1), (1229505766310770909, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_193
    · exact prime_481344821
    · exact prime_1757883619
    · exact prime_1229505766310770909

private theorem prime_123227981463641240980692484864414252528173981497 : Nat.Prime 123227981463641240980692484864414252528173981497 := by
  apply lucasFromFactors 123227981463641240980692484864414252528173981497 3 [(2, 3), (79, 1), (149297, 1), (1305993980646270637551413795443826613049, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_79
    · exact prime_149297
    · exact prime_1305993980646270637551413795443826613049

private theorem prime_2211236406303914545699412969693193284533098665581 : Nat.Prime 2211236406303914545699412969693193284533098665581 := by
  apply lucasFromFactors 2211236406303914545699412969693193284533098665581 10 [(2, 2), (3, 1), (5, 1), (128103522271303, 1), (16817661348394267, 1), (17106345986090393, 1)] (by decide +kernel)
  · reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by reduce_mod_char; decide +kernel⟩
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_128103522271303
    · exact prime_16817661348394267
    · exact prime_17106345986090393

private def witnesses : List (ℕ × ℕ) := [
  (31, 56), (35, 12), (37, 21), (41, 10), (43, 36), (47, 9),
  (49, 11), (53, 21), (55, 17), (59, 18), (61, 9), (65, 16),
  (67, 24), (71, 25), (73, 32), (77, 9), (79, 39), (83, 10),
  (85, 11), (89, 90), (91, 9), (95, 73), (97, 3), (101, 7),
  (103, 3), (107, 9), (109, 20), (113, 82), (115, 33), (119, 108),
  (121, 39), (125, 21), (127, 17), (131, 6), (133, 15), (137, 96),
  (139, 20), (143, 25), (145, 8), (149, 13), (151, 32), (155, 36),
  (157, 11), (161, 10), (163, 18)
]

set_option maxRecDepth 4096 in
private theorem witnesses_valid :
    ∀ p ∈ witnesses, 1 ≤ p.2 ∧ p.2 ≤ 38049 ∧
      (Nat.fib (p.1 + p.2) - Nat.fib p.2).Prime := by
  intro p hp
  simp only [witnesses, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, prime_679891411787178541⟩
  · exact ⟨by decide, by decide, prime_2971214929⟩
  · exact ⟨by decide, by decide, prime_591286718933⟩
  · exact ⟨by decide, by decide, prime_20365011019⟩
  · exact ⟨by decide, by decide, prime_14472334009745869⟩
  · exact ⟨by decide, by decide, prime_225851433683⟩
  · exact ⟨by decide, by decide, prime_1548008755831⟩
  · exact ⟨by decide, by decide, prime_1304969544917711⟩
  · exact ⟨by decide, by decide, prime_498454011877667⟩
  · exact ⟨by decide, by decide, prime_5527939700882173⟩
  · exact ⟨by decide, by decide, prime_190392490709101⟩
  · exact ⟨by decide, by decide, prime_37889062373142919⟩
  · exact ⟨by decide, by decide, prime_4660046610375483941⟩
  · exact ⟨by decide, by decide, prime_51680708854858248047⟩
  · exact ⟨by decide, by decide, prime_3928413764606868987421⟩
  · exact ⟨by decide, by decide, prime_420196140727489639⟩
  · exact ⟨by decide, by decide, prime_2046711111473984560445773⟩
  · exact ⟨by decide, by decide, prime_12200160415121876683⟩
  · exact ⟨by decide, by decide, prime_51680708854858322983⟩
  · exact ⟨by decide, by decide, prime_11463113765491467692460461432058966001⟩
  · exact ⟨by decide, by decide, prime_354224848179261915041⟩
  · exact ⟨by decide, by decide, prime_57602132235424755885399683152315823⟩
  · exact ⟨by decide, by decide, prime_354224848179261915073⟩
  · exact ⟨by decide, by decide, prime_16641027750620563662083⟩
  · exact ⟨by decide, by decide, prime_6356306993006846248181⟩
  · exact ⟨by decide, by decide, prime_781774079430987230203403⟩
  · exact ⟨by decide, by decide, prime_407305795904080553832067189⟩
  · exact ⟨by decide, by decide, prime_25299086886458645685589327876952957041339⟩
  · exact ⟨by decide, by decide, prime_3807901929474025356630900609473⟩
  · exact ⟨by decide, by decide, prime_123227981463641240980692484864414252528173981497⟩
  · exact ⟨by decide, by decide, prime_1226132595394188293000174638850009⟩
  · exact ⟨by decide, by decide, prime_1454489111232772683678306631007⟩
  · exact ⟨by decide, by decide, prime_555565404224292694404015790211⟩
  · exact ⟨by decide, by decide, prime_19134702400093278081449423909⟩
  · exact ⟨by decide, by decide, prime_3807901929474025356630904133441⟩
  · exact ⟨by decide, by decide, prime_2211236406303914545699412969693193284533098665581⟩
  · exact ⟨by decide, by decide, prime_757791618667731139247631372093301⟩
  · exact ⟨by decide, by decide, prime_57602132235424755886206198685290191⟩
  · exact ⟨by decide, by decide, prime_42230279526998466217810220532877⟩
  · exact ⟨by decide, by decide, prime_3210056809456107725247980776291823⟩
  · exact ⟨by decide, by decide, prime_78569350599398894027251472817056509213⟩
  · exact ⟨by decide, by decide, prime_3691087032412706639440686994833793595857⟩
  · exact ⟨by decide, by decide, prime_57602132235424755886206198685365127⟩
  · exact ⟨by decide, by decide, prime_244006547798191185585064349218729099⟩
  · exact ⟨by decide, by decide, prime_30010821454963453907530667147829487297⟩

set_option maxRecDepth 4096 in
private theorem witness_coverage :
    ∀ m : Fin 167, 30 ≤ m.val → ¬ 2 ∣ m.val → ¬ 3 ∣ m.val →
      m.val ∈ witnesses.map Prod.fst := by
  decide +kernel

theorem OMA.solution : OMA.R_mse_4632595_R1_H1_R1.H1 := by
  intro m hm₁ hm₂ hm₃ hm₄
  obtain ⟨⟨s, n⟩, hmem, hs⟩ :=
    List.mem_map.mp (witness_coverage ⟨m, hm₂⟩ hm₁ hm₃ hm₄)
  change s = m at hs
  subst s
  exact ⟨n, witnesses_valid _ hmem⟩
