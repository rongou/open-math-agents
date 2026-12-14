import OMAReductions.R_oeis_a366048_R1

-- Credit: @longvvy

namespace OMA.P_oeis_a366048_R1_H1

private lemma coprime_pow_list {p : ℕ} (hp : p.Prime) (L : List (ℕ × ℕ))
    (hpr : ∀ x ∈ L, x.1.Prime) (hnot : p ∉ L.map Prod.fst) :
    Nat.Coprime p (L.map (fun x => x.1 ^ x.2)).prod := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons, List.mem_cons, not_or] at hnot ⊢
    have hhd : hd.1.Prime := hpr hd (by simp)
    have hcop : Nat.Coprime p hd.1 := (Nat.coprime_primes hp hhd).mpr hnot.1
    exact Nat.Coprime.mul_right (hcop.pow_right hd.2) (ih (fun x hx => hpr x (by simp [hx])) hnot.2)

private lemma card_divisors_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : Nat.Coprime a b) :
    (Nat.divisors (a * b)).card = (Nat.divisors a).card * (Nat.divisors b).card := by
  rw [Nat.card_divisors (mul_ne_zero ha hb), Nat.card_divisors ha, Nat.card_divisors hb]
  rw [Nat.factorization_mul ha hb, Nat.primeFactors_mul ha hb]
  rw [Finset.prod_union h.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hnot : p ∉ b.primeFactors := Finset.disjoint_left.mp h.disjoint_primeFactors hp
    simp [Nat.factorization_eq_zero_of_not_dvd (fun hd => hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hb⟩))]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hnot : p ∉ a.primeFactors := Finset.disjoint_right.mp h.disjoint_primeFactors hp
    simp [Nat.factorization_eq_zero_of_not_dvd (fun hd => hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, ha⟩))]

private lemma card_divisors_of_list (L : List (ℕ × ℕ))
    (hpr : ∀ x ∈ L, x.1.Prime) (hnd : (L.map Prod.fst).Nodup) :
    (Nat.divisors (L.map (fun x => x.1 ^ x.2)).prod).card = (L.map (fun x => x.2 + 1)).prod := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons, List.nodup_cons] at hnd ⊢
    have hhd : hd.1.Prime := hpr hd (by simp)
    have htl_pr : ∀ x ∈ tl, x.1.Prime := fun x hx => hpr x (by simp [hx])
    have hcop : Nat.Coprime (hd.1 ^ hd.2) (tl.map (fun x => x.1 ^ x.2)).prod :=
      (coprime_pow_list hhd tl htl_pr hnd.1).pow_left hd.2
    have hne1 : hd.1 ^ hd.2 ≠ 0 := pow_ne_zero _ hhd.ne_zero
    have hne2 : (tl.map (fun x => x.1 ^ x.2)).prod ≠ 0 := by
      apply List.prod_ne_zero
      intro hx
      rw [List.mem_map] at hx
      obtain ⟨y, hy, hy0⟩ := hx
      exact pow_ne_zero _ (htl_pr y hy).ne_zero hy0
    rw [card_divisors_mul_coprime hne1 hne2 hcop, ih htl_pr hnd.2]
    congr 1
    rw [Nat.divisors_prime_pow hhd, Finset.card_map, Finset.card_range]

private lemma card_divisors_cert (m d : ℕ) (L : List (ℕ × ℕ))
    (hm : m = (L.map (fun x => x.1 ^ x.2)).prod)
    (hd : (L.map (fun x => x.2 + 1)).prod = d)
    (hpr : ∀ x ∈ L, x.1.Prime) (hnd : (L.map Prod.fst).Nodup) :
    (Nat.divisors m).card = d := by
  rw [hm, card_divisors_of_list L hpr hnd, hd]

private lemma pr_2 : Nat.Prime 2 := by norm_num
private lemma pr_3 : Nat.Prime 3 := by norm_num
private lemma pr_5 : Nat.Prime 5 := by norm_num
private lemma pr_7 : Nat.Prime 7 := by norm_num
private lemma pr_11 : Nat.Prime 11 := by norm_num
private lemma pr_13 : Nat.Prime 13 := by norm_num
private lemma pr_17 : Nat.Prime 17 := by norm_num
private lemma pr_19 : Nat.Prime 19 := by norm_num
private lemma pr_23 : Nat.Prime 23 := by norm_num
private lemma pr_29 : Nat.Prime 29 := by norm_num
private lemma pr_31 : Nat.Prime 31 := by norm_num
private lemma pr_37 : Nat.Prime 37 := by norm_num
private lemma pr_41 : Nat.Prime 41 := by norm_num
private lemma pr_43 : Nat.Prime 43 := by norm_num
private lemma pr_47 : Nat.Prime 47 := by norm_num
private lemma pr_53 : Nat.Prime 53 := by norm_num
private lemma pr_59 : Nat.Prime 59 := by norm_num
private lemma pr_61 : Nat.Prime 61 := by norm_num
private lemma pr_67 : Nat.Prime 67 := by norm_num
private lemma pr_71 : Nat.Prime 71 := by norm_num
private lemma pr_73 : Nat.Prime 73 := by norm_num
private lemma pr_79 : Nat.Prime 79 := by norm_num
private lemma pr_83 : Nat.Prime 83 := by norm_num
private lemma pr_89 : Nat.Prime 89 := by norm_num
private lemma pr_97 : Nat.Prime 97 := by norm_num
private lemma pr_101 : Nat.Prime 101 := by norm_num
private lemma pr_103 : Nat.Prime 103 := by norm_num
private lemma pr_107 : Nat.Prime 107 := by norm_num
private lemma pr_109 : Nat.Prime 109 := by norm_num
private lemma pr_113 : Nat.Prime 113 := by norm_num
private lemma pr_127 : Nat.Prime 127 := by norm_num
private lemma pr_131 : Nat.Prime 131 := by norm_num
private lemma pr_137 : Nat.Prime 137 := by norm_num
private lemma pr_139 : Nat.Prime 139 := by norm_num
private lemma pr_149 : Nat.Prime 149 := by norm_num
private lemma pr_151 : Nat.Prime 151 := by norm_num
private lemma pr_157 : Nat.Prime 157 := by norm_num
private lemma pr_163 : Nat.Prime 163 := by norm_num
private lemma pr_167 : Nat.Prime 167 := by norm_num
private lemma pr_173 : Nat.Prime 173 := by norm_num
private lemma pr_179 : Nat.Prime 179 := by norm_num
private lemma pr_181 : Nat.Prime 181 := by norm_num
private lemma pr_191 : Nat.Prime 191 := by norm_num
private lemma pr_193 : Nat.Prime 193 := by norm_num
private lemma pr_197 : Nat.Prime 197 := by norm_num
private lemma pr_199 : Nat.Prime 199 := by norm_num
private lemma pr_211 : Nat.Prime 211 := by norm_num
private lemma pr_223 : Nat.Prime 223 := by norm_num
private lemma pr_227 : Nat.Prime 227 := by norm_num
private lemma pr_233 : Nat.Prime 233 := by norm_num
private lemma pr_251 : Nat.Prime 251 := by norm_num
private lemma pr_257 : Nat.Prime 257 := by norm_num
private lemma pr_263 : Nat.Prime 263 := by norm_num
private lemma pr_269 : Nat.Prime 269 := by norm_num
private lemma pr_271 : Nat.Prime 271 := by norm_num
private lemma pr_277 : Nat.Prime 277 := by norm_num
private lemma pr_281 : Nat.Prime 281 := by norm_num
private lemma pr_283 : Nat.Prime 283 := by norm_num
private lemma pr_293 : Nat.Prime 293 := by norm_num
private lemma pr_311 : Nat.Prime 311 := by norm_num
private lemma pr_313 : Nat.Prime 313 := by norm_num
private lemma pr_317 : Nat.Prime 317 := by norm_num
private lemma pr_337 : Nat.Prime 337 := by norm_num
private lemma pr_347 : Nat.Prime 347 := by norm_num
private lemma pr_349 : Nat.Prime 349 := by norm_num
private lemma pr_353 : Nat.Prime 353 := by norm_num
private lemma pr_359 : Nat.Prime 359 := by norm_num
private lemma pr_367 : Nat.Prime 367 := by norm_num
private lemma pr_373 : Nat.Prime 373 := by norm_num
private lemma pr_379 : Nat.Prime 379 := by norm_num
private lemma pr_383 : Nat.Prime 383 := by norm_num
private lemma pr_389 : Nat.Prime 389 := by norm_num
private lemma pr_397 : Nat.Prime 397 := by norm_num
private lemma pr_401 : Nat.Prime 401 := by norm_num
private lemma pr_409 : Nat.Prime 409 := by norm_num
private lemma pr_419 : Nat.Prime 419 := by norm_num
private lemma pr_421 : Nat.Prime 421 := by norm_num
private lemma pr_431 : Nat.Prime 431 := by norm_num
private lemma pr_433 : Nat.Prime 433 := by norm_num
private lemma pr_439 : Nat.Prime 439 := by norm_num
private lemma pr_443 : Nat.Prime 443 := by norm_num
private lemma pr_449 : Nat.Prime 449 := by norm_num
private lemma pr_457 : Nat.Prime 457 := by norm_num
private lemma pr_467 : Nat.Prime 467 := by norm_num
private lemma pr_487 : Nat.Prime 487 := by norm_num
private lemma pr_491 : Nat.Prime 491 := by norm_num
private lemma pr_499 : Nat.Prime 499 := by norm_num
private lemma pr_503 : Nat.Prime 503 := by norm_num
private lemma pr_509 : Nat.Prime 509 := by norm_num
private lemma pr_521 : Nat.Prime 521 := by norm_num
private lemma pr_523 : Nat.Prime 523 := by norm_num
private lemma pr_541 : Nat.Prime 541 := by norm_num
private lemma pr_547 : Nat.Prime 547 := by norm_num
private lemma pr_557 : Nat.Prime 557 := by norm_num
private lemma pr_599 : Nat.Prime 599 := by norm_num
private lemma pr_601 : Nat.Prime 601 := by norm_num
private lemma pr_607 : Nat.Prime 607 := by norm_num
private lemma pr_631 : Nat.Prime 631 := by norm_num
private lemma pr_641 : Nat.Prime 641 := by norm_num
private lemma pr_643 : Nat.Prime 643 := by norm_num
private lemma pr_647 : Nat.Prime 647 := by norm_num
private lemma pr_653 : Nat.Prime 653 := by norm_num
private lemma pr_701 : Nat.Prime 701 := by norm_num
private lemma pr_709 : Nat.Prime 709 := by norm_num
private lemma pr_733 : Nat.Prime 733 := by norm_num
private lemma pr_743 : Nat.Prime 743 := by norm_num
private lemma pr_751 : Nat.Prime 751 := by norm_num
private lemma pr_757 : Nat.Prime 757 := by norm_num
private lemma pr_761 : Nat.Prime 761 := by norm_num
private lemma pr_797 : Nat.Prime 797 := by norm_num
private lemma pr_811 : Nat.Prime 811 := by norm_num
private lemma pr_821 : Nat.Prime 821 := by norm_num
private lemma pr_839 : Nat.Prime 839 := by norm_num
private lemma pr_853 : Nat.Prime 853 := by norm_num
private lemma pr_857 : Nat.Prime 857 := by norm_num
private lemma pr_859 : Nat.Prime 859 := by norm_num
private lemma pr_863 : Nat.Prime 863 := by norm_num
private lemma pr_877 : Nat.Prime 877 := by norm_num
private lemma pr_911 : Nat.Prime 911 := by norm_num
private lemma pr_937 : Nat.Prime 937 := by norm_num
private lemma pr_941 : Nat.Prime 941 := by norm_num
private lemma pr_971 : Nat.Prime 971 := by norm_num
private lemma pr_977 : Nat.Prime 977 := by norm_num
private lemma pr_1009 : Nat.Prime 1009 := by norm_num
private lemma pr_1013 : Nat.Prime 1013 := by norm_num
private lemma pr_1019 : Nat.Prime 1019 := by norm_num
private lemma pr_1049 : Nat.Prime 1049 := by norm_num
private lemma pr_1051 : Nat.Prime 1051 := by norm_num
private lemma pr_1063 : Nat.Prime 1063 := by norm_num
private lemma pr_1093 : Nat.Prime 1093 := by norm_num
private lemma pr_1097 : Nat.Prime 1097 := by norm_num
private lemma pr_1117 : Nat.Prime 1117 := by norm_num
private lemma pr_1201 : Nat.Prime 1201 := by norm_num
private lemma pr_1249 : Nat.Prime 1249 := by norm_num
private lemma pr_1277 : Nat.Prime 1277 := by norm_num
private lemma pr_1279 : Nat.Prime 1279 := by norm_num
private lemma pr_1283 : Nat.Prime 1283 := by norm_num
private lemma pr_1289 : Nat.Prime 1289 := by norm_num
private lemma pr_1291 : Nat.Prime 1291 := by norm_num
private lemma pr_1297 : Nat.Prime 1297 := by norm_num
private lemma pr_1399 : Nat.Prime 1399 := by norm_num
private lemma pr_1459 : Nat.Prime 1459 := by norm_num
private lemma pr_1481 : Nat.Prime 1481 := by norm_num
private lemma pr_1483 : Nat.Prime 1483 := by norm_num
private lemma pr_1487 : Nat.Prime 1487 := by norm_num
private lemma pr_1489 : Nat.Prime 1489 := by norm_num
private lemma pr_1493 : Nat.Prime 1493 := by norm_num
private lemma pr_1511 : Nat.Prime 1511 := by norm_num
private lemma pr_1523 : Nat.Prime 1523 := by norm_num
private lemma pr_1597 : Nat.Prime 1597 := by norm_num
private lemma pr_1627 : Nat.Prime 1627 := by norm_num
private lemma pr_1637 : Nat.Prime 1637 := by norm_num
private lemma pr_1867 : Nat.Prime 1867 := by norm_num
private lemma pr_1871 : Nat.Prime 1871 := by norm_num
private lemma pr_1873 : Nat.Prime 1873 := by norm_num
private lemma pr_1877 : Nat.Prime 1877 := by norm_num
private lemma pr_1879 : Nat.Prime 1879 := by norm_num
private lemma pr_1949 : Nat.Prime 1949 := by norm_num
private lemma pr_1951 : Nat.Prime 1951 := by norm_num
private lemma pr_2087 : Nat.Prime 2087 := by norm_num
private lemma pr_2089 : Nat.Prime 2089 := by norm_num
private lemma pr_2099 : Nat.Prime 2099 := by norm_num
private lemma pr_2129 : Nat.Prime 2129 := by norm_num
private lemma pr_2131 : Nat.Prime 2131 := by norm_num
private lemma pr_2221 : Nat.Prime 2221 := by norm_num
private lemma pr_2237 : Nat.Prime 2237 := by norm_num
private lemma pr_2239 : Nat.Prime 2239 := by norm_num
private lemma pr_2243 : Nat.Prime 2243 := by norm_num
private lemma pr_2579 : Nat.Prime 2579 := by norm_num
private lemma pr_2591 : Nat.Prime 2591 := by norm_num
private lemma pr_2593 : Nat.Prime 2593 := by norm_num
private lemma pr_2801 : Nat.Prime 2801 := by norm_num
private lemma pr_2803 : Nat.Prime 2803 := by norm_num
private lemma pr_3011 : Nat.Prime 3011 := by norm_num
private lemma pr_3019 : Nat.Prime 3019 := by norm_num
private lemma pr_3023 : Nat.Prime 3023 := by norm_num
private lemma pr_3037 : Nat.Prime 3037 := by norm_num
private lemma pr_3041 : Nat.Prime 3041 := by norm_num
private lemma pr_3049 : Nat.Prime 3049 := by norm_num
private lemma pr_3187 : Nat.Prime 3187 := by norm_num
private lemma pr_3191 : Nat.Prime 3191 := by norm_num
private lemma pr_3727 : Nat.Prime 3727 := by norm_num
private lemma pr_3733 : Nat.Prime 3733 := by norm_num
private lemma pr_3739 : Nat.Prime 3739 := by norm_num
private lemma pr_3761 : Nat.Prime 3761 := by norm_num
private lemma pr_3767 : Nat.Prime 3767 := by norm_num
private lemma pr_3769 : Nat.Prime 3769 := by norm_num
private lemma pr_4177 : Nat.Prime 4177 := by norm_num
private lemma pr_4201 : Nat.Prime 4201 := by norm_num
private lemma pr_4211 : Nat.Prime 4211 := by norm_num
private lemma pr_4217 : Nat.Prime 4217 := by norm_num
private lemma pr_4219 : Nat.Prime 4219 := by norm_num
private lemma pr_4373 : Nat.Prime 4373 := by norm_num
private lemma pr_4391 : Nat.Prime 4391 := by norm_num
private lemma pr_4397 : Nat.Prime 4397 := by norm_num
private lemma pr_4441 : Nat.Prime 4441 := by norm_num
private lemma pr_4447 : Nat.Prime 4447 := by norm_num
private lemma pr_4451 : Nat.Prime 4451 := by norm_num
private lemma pr_4457 : Nat.Prime 4457 := by norm_num
private lemma pr_4463 : Nat.Prime 4463 := by norm_num
private lemma pr_4481 : Nat.Prime 4481 := by norm_num
private lemma pr_4483 : Nat.Prime 4483 := by norm_num
private lemma pr_6373 : Nat.Prime 6373 := by norm_num
private lemma pr_6379 : Nat.Prime 6379 := by norm_num
private lemma pr_6389 : Nat.Prime 6389 := by norm_num
private lemma pr_6397 : Nat.Prime 6397 := by norm_num
private lemma pr_8419 : Nat.Prime 8419 := by norm_num
private lemma pr_8423 : Nat.Prime 8423 := by norm_num

private lemma d_1 : (Nat.divisors 1).card = 1 := by decide
private lemma d_2 : (Nat.divisors 2).card = 2 := card_divisors_cert 2 2 [(2, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_2) (by decide)
private lemma d_3 : (Nat.divisors 3).card = 2 := card_divisors_cert 3 2 [(3, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_3) (by decide)
private lemma d_6 : (Nat.divisors 6).card = 4 := card_divisors_cert 6 4 [(2, 1), (3, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3)) (by decide)
private lemma d_7 : (Nat.divisors 7).card = 2 := card_divisors_cert 7 2 [(7, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_7) (by decide)
private lemma d_8 : (Nat.divisors 8).card = 4 := card_divisors_cert 8 4 [(2, 3)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_2) (by decide)
private lemma d_9 : (Nat.divisors 9).card = 3 := card_divisors_cert 9 3 [(3, 2)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_3) (by decide)
private lemma d_10 : (Nat.divisors 10).card = 4 := card_divisors_cert 10 4 [(2, 1), (5, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5)) (by decide)
private lemma d_11 : (Nat.divisors 11).card = 2 := card_divisors_cert 11 2 [(11, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_11) (by decide)
private lemma d_12 : (Nat.divisors 12).card = 6 := card_divisors_cert 12 6 [(2, 2), (3, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3)) (by decide)
private lemma d_13 : (Nat.divisors 13).card = 2 := card_divisors_cert 13 2 [(13, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_13) (by decide)
private lemma d_14 : (Nat.divisors 14).card = 4 := card_divisors_cert 14 4 [(2, 1), (7, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_7)) (by decide)
private lemma d_17 : (Nat.divisors 17).card = 2 := card_divisors_cert 17 2 [(17, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_17) (by decide)
private lemma d_18 : (Nat.divisors 18).card = 6 := card_divisors_cert 18 6 [(2, 1), (3, 2)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3)) (by decide)
private lemma d_19 : (Nat.divisors 19).card = 2 := card_divisors_cert 19 2 [(19, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_19) (by decide)
private lemma d_20 : (Nat.divisors 20).card = 6 := card_divisors_cert 20 6 [(2, 2), (5, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5)) (by decide)
private lemma d_21 : (Nat.divisors 21).card = 4 := card_divisors_cert 21 4 [(3, 1), (7, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_7)) (by decide)
private lemma d_22 : (Nat.divisors 22).card = 4 := card_divisors_cert 22 4 [(2, 1), (11, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_11)) (by decide)
private lemma d_23 : (Nat.divisors 23).card = 2 := card_divisors_cert 23 2 [(23, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_23) (by decide)
private lemma d_24 : (Nat.divisors 24).card = 8 := card_divisors_cert 24 8 [(2, 3), (3, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3)) (by decide)
private lemma d_25 : (Nat.divisors 25).card = 3 := card_divisors_cert 25 3 [(5, 2)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_5) (by decide)
private lemma d_26 : (Nat.divisors 26).card = 4 := card_divisors_cert 26 4 [(2, 1), (13, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_13)) (by decide)
private lemma d_27 : (Nat.divisors 27).card = 4 := card_divisors_cert 27 4 [(3, 3)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_3) (by decide)
private lemma d_28 : (Nat.divisors 28).card = 6 := card_divisors_cert 28 6 [(2, 2), (7, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_7)) (by decide)
private lemma d_29 : (Nat.divisors 29).card = 2 := card_divisors_cert 29 2 [(29, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_29) (by decide)
private lemma d_30 : (Nat.divisors 30).card = 8 := card_divisors_cert 30 8 [(2, 1), (3, 1), (5, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_5)) (by decide)
private lemma d_31 : (Nat.divisors 31).card = 2 := card_divisors_cert 31 2 [(31, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_31) (by decide)
private lemma d_32 : (Nat.divisors 32).card = 6 := card_divisors_cert 32 6 [(2, 5)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_2) (by decide)
private lemma d_33 : (Nat.divisors 33).card = 4 := card_divisors_cert 33 4 [(3, 1), (11, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_11)) (by decide)
private lemma d_34 : (Nat.divisors 34).card = 4 := card_divisors_cert 34 4 [(2, 1), (17, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_17)) (by decide)
private lemma d_35 : (Nat.divisors 35).card = 4 := card_divisors_cert 35 4 [(5, 1), (7, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_7)) (by decide)
private lemma d_49 : (Nat.divisors 49).card = 3 := card_divisors_cert 49 3 [(7, 2)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_7) (by decide)
private lemma d_50 : (Nat.divisors 50).card = 6 := card_divisors_cert 50 6 [(2, 1), (5, 2)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5)) (by decide)
private lemma d_51 : (Nat.divisors 51).card = 4 := card_divisors_cert 51 4 [(3, 1), (17, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_17)) (by decide)
private lemma d_52 : (Nat.divisors 52).card = 6 := card_divisors_cert 52 6 [(2, 2), (13, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_13)) (by decide)
private lemma d_53 : (Nat.divisors 53).card = 2 := card_divisors_cert 53 2 [(53, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_53) (by decide)
private lemma d_54 : (Nat.divisors 54).card = 8 := card_divisors_cert 54 8 [(2, 1), (3, 3)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3)) (by decide)
private lemma d_55 : (Nat.divisors 55).card = 4 := card_divisors_cert 55 4 [(5, 1), (11, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_11)) (by decide)
private lemma d_56 : (Nat.divisors 56).card = 8 := card_divisors_cert 56 8 [(2, 3), (7, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_7)) (by decide)
private lemma d_57 : (Nat.divisors 57).card = 4 := card_divisors_cert 57 4 [(3, 1), (19, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_19)) (by decide)
private lemma d_58 : (Nat.divisors 58).card = 4 := card_divisors_cert 58 4 [(2, 1), (29, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_29)) (by decide)
private lemma d_59 : (Nat.divisors 59).card = 2 := card_divisors_cert 59 2 [(59, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_59) (by decide)
private lemma d_60 : (Nat.divisors 60).card = 12 := card_divisors_cert 60 12 [(2, 2), (3, 1), (5, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_5)) (by decide)
private lemma d_61 : (Nat.divisors 61).card = 2 := card_divisors_cert 61 2 [(61, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_61) (by decide)
private lemma d_65 : (Nat.divisors 65).card = 4 := card_divisors_cert 65 4 [(5, 1), (13, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_13)) (by decide)
private lemma d_66 : (Nat.divisors 66).card = 8 := card_divisors_cert 66 8 [(2, 1), (3, 1), (11, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_11)) (by decide)
private lemma d_67 : (Nat.divisors 67).card = 2 := card_divisors_cert 67 2 [(67, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_67) (by decide)
private lemma d_68 : (Nat.divisors 68).card = 6 := card_divisors_cert 68 6 [(2, 2), (17, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_17)) (by decide)
private lemma d_69 : (Nat.divisors 69).card = 4 := card_divisors_cert 69 4 [(3, 1), (23, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_23)) (by decide)
private lemma d_70 : (Nat.divisors 70).card = 8 := card_divisors_cert 70 8 [(2, 1), (5, 1), (7, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_7)) (by decide)
private lemma d_71 : (Nat.divisors 71).card = 2 := card_divisors_cert 71 2 [(71, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_71) (by decide)
private lemma d_72 : (Nat.divisors 72).card = 12 := card_divisors_cert 72 12 [(2, 3), (3, 2)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3)) (by decide)
private lemma d_122 : (Nat.divisors 122).card = 4 := card_divisors_cert 122 4 [(2, 1), (61, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_61)) (by decide)
private lemma d_123 : (Nat.divisors 123).card = 4 := card_divisors_cert 123 4 [(3, 1), (41, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_41)) (by decide)
private lemma d_124 : (Nat.divisors 124).card = 6 := card_divisors_cert 124 6 [(2, 2), (31, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_31)) (by decide)
private lemma d_125 : (Nat.divisors 125).card = 4 := card_divisors_cert 125 4 [(5, 3)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_5) (by decide)
private lemma d_126 : (Nat.divisors 126).card = 12 := card_divisors_cert 126 12 [(2, 1), (3, 2), (7, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_7)) (by decide)
private lemma d_127 : (Nat.divisors 127).card = 2 := card_divisors_cert 127 2 [(127, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_127) (by decide)
private lemma d_128 : (Nat.divisors 128).card = 8 := card_divisors_cert 128 8 [(2, 7)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_2) (by decide)
private lemma d_129 : (Nat.divisors 129).card = 4 := card_divisors_cert 129 4 [(3, 1), (43, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_43)) (by decide)
private lemma d_130 : (Nat.divisors 130).card = 8 := card_divisors_cert 130 8 [(2, 1), (5, 1), (13, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_13)) (by decide)
private lemma d_131 : (Nat.divisors 131).card = 2 := card_divisors_cert 131 2 [(131, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_131) (by decide)
private lemma d_132 : (Nat.divisors 132).card = 12 := card_divisors_cert 132 12 [(2, 2), (3, 1), (11, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_11)) (by decide)
private lemma d_133 : (Nat.divisors 133).card = 4 := card_divisors_cert 133 4 [(7, 1), (19, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_7 | exact pr_19)) (by decide)
private lemma d_134 : (Nat.divisors 134).card = 4 := card_divisors_cert 134 4 [(2, 1), (67, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_67)) (by decide)
private lemma d_135 : (Nat.divisors 135).card = 8 := card_divisors_cert 135 8 [(3, 3), (5, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_5)) (by decide)
private lemma d_136 : (Nat.divisors 136).card = 8 := card_divisors_cert 136 8 [(2, 3), (17, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_17)) (by decide)
private lemma d_137 : (Nat.divisors 137).card = 2 := card_divisors_cert 137 2 [(137, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_137) (by decide)
private lemma d_138 : (Nat.divisors 138).card = 8 := card_divisors_cert 138 8 [(2, 1), (3, 1), (23, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_23)) (by decide)
private lemma d_139 : (Nat.divisors 139).card = 2 := card_divisors_cert 139 2 [(139, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_139) (by decide)
private lemma d_140 : (Nat.divisors 140).card = 12 := card_divisors_cert 140 12 [(2, 2), (5, 1), (7, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_7)) (by decide)
private lemma d_141 : (Nat.divisors 141).card = 4 := card_divisors_cert 141 4 [(3, 1), (47, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_47)) (by decide)
private lemma d_142 : (Nat.divisors 142).card = 4 := card_divisors_cert 142 4 [(2, 1), (71, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_71)) (by decide)
private lemma d_143 : (Nat.divisors 143).card = 4 := card_divisors_cert 143 4 [(11, 1), (13, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_11 | exact pr_13)) (by decide)
private lemma d_144 : (Nat.divisors 144).card = 15 := card_divisors_cert 144 15 [(2, 4), (3, 2)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3)) (by decide)
private lemma d_145 : (Nat.divisors 145).card = 4 := card_divisors_cert 145 4 [(5, 1), (29, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_29)) (by decide)
private lemma d_146 : (Nat.divisors 146).card = 4 := card_divisors_cert 146 4 [(2, 1), (73, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_73)) (by decide)
private lemma d_147 : (Nat.divisors 147).card = 6 := card_divisors_cert 147 6 [(3, 1), (7, 2)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_7)) (by decide)
private lemma d_148 : (Nat.divisors 148).card = 6 := card_divisors_cert 148 6 [(2, 2), (37, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_37)) (by decide)
private lemma d_149 : (Nat.divisors 149).card = 2 := card_divisors_cert 149 2 [(149, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_149) (by decide)
private lemma d_150 : (Nat.divisors 150).card = 12 := card_divisors_cert 150 12 [(2, 1), (3, 1), (5, 2)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_5)) (by decide)
private lemma d_151 : (Nat.divisors 151).card = 2 := card_divisors_cert 151 2 [(151, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_151) (by decide)
private lemma d_152 : (Nat.divisors 152).card = 8 := card_divisors_cert 152 8 [(2, 3), (19, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_19)) (by decide)
private lemma d_153 : (Nat.divisors 153).card = 6 := card_divisors_cert 153 6 [(3, 2), (17, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_17)) (by decide)
private lemma d_154 : (Nat.divisors 154).card = 8 := card_divisors_cert 154 8 [(2, 1), (7, 1), (11, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_7 | exact pr_11)) (by decide)
private lemma d_155 : (Nat.divisors 155).card = 4 := card_divisors_cert 155 4 [(5, 1), (31, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_31)) (by decide)
private lemma d_156 : (Nat.divisors 156).card = 12 := card_divisors_cert 156 12 [(2, 2), (3, 1), (13, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_13)) (by decide)
private lemma d_157 : (Nat.divisors 157).card = 2 := card_divisors_cert 157 2 [(157, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_157) (by decide)
private lemma d_158 : (Nat.divisors 158).card = 4 := card_divisors_cert 158 4 [(2, 1), (79, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_79)) (by decide)
private lemma d_159 : (Nat.divisors 159).card = 4 := card_divisors_cert 159 4 [(3, 1), (53, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_53)) (by decide)
private lemma d_160 : (Nat.divisors 160).card = 12 := card_divisors_cert 160 12 [(2, 5), (5, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5)) (by decide)
private lemma d_161 : (Nat.divisors 161).card = 4 := card_divisors_cert 161 4 [(7, 1), (23, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_7 | exact pr_23)) (by decide)
private lemma d_162 : (Nat.divisors 162).card = 10 := card_divisors_cert 162 10 [(2, 1), (3, 4)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3)) (by decide)
private lemma d_163 : (Nat.divisors 163).card = 2 := card_divisors_cert 163 2 [(163, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_163) (by decide)
private lemma d_164 : (Nat.divisors 164).card = 6 := card_divisors_cert 164 6 [(2, 2), (41, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_41)) (by decide)
private lemma d_165 : (Nat.divisors 165).card = 8 := card_divisors_cert 165 8 [(3, 1), (5, 1), (11, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_5 | exact pr_11)) (by decide)
private lemma d_166 : (Nat.divisors 166).card = 4 := card_divisors_cert 166 4 [(2, 1), (83, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_83)) (by decide)
private lemma d_167 : (Nat.divisors 167).card = 2 := card_divisors_cert 167 2 [(167, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_167) (by decide)
private lemma d_209 : (Nat.divisors 209).card = 4 := card_divisors_cert 209 4 [(11, 1), (19, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_11 | exact pr_19)) (by decide)
private lemma d_210 : (Nat.divisors 210).card = 16 := card_divisors_cert 210 16 [(2, 1), (3, 1), (5, 1), (7, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_7)) (by decide)
private lemma d_211 : (Nat.divisors 211).card = 2 := card_divisors_cert 211 2 [(211, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_211) (by decide)
private lemma d_212 : (Nat.divisors 212).card = 6 := card_divisors_cert 212 6 [(2, 2), (53, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_53)) (by decide)
private lemma d_213 : (Nat.divisors 213).card = 4 := card_divisors_cert 213 4 [(3, 1), (71, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_71)) (by decide)
private lemma d_214 : (Nat.divisors 214).card = 4 := card_divisors_cert 214 4 [(2, 1), (107, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_107)) (by decide)
private lemma d_215 : (Nat.divisors 215).card = 4 := card_divisors_cert 215 4 [(5, 1), (43, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_43)) (by decide)
private lemma d_216 : (Nat.divisors 216).card = 16 := card_divisors_cert 216 16 [(2, 3), (3, 3)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3)) (by decide)
private lemma d_217 : (Nat.divisors 217).card = 4 := card_divisors_cert 217 4 [(7, 1), (31, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_7 | exact pr_31)) (by decide)
private lemma d_218 : (Nat.divisors 218).card = 4 := card_divisors_cert 218 4 [(2, 1), (109, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_109)) (by decide)
private lemma d_219 : (Nat.divisors 219).card = 4 := card_divisors_cert 219 4 [(3, 1), (73, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_73)) (by decide)
private lemma d_220 : (Nat.divisors 220).card = 12 := card_divisors_cert 220 12 [(2, 2), (5, 1), (11, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_11)) (by decide)
private lemma d_221 : (Nat.divisors 221).card = 4 := card_divisors_cert 221 4 [(13, 1), (17, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_13 | exact pr_17)) (by decide)
private lemma d_222 : (Nat.divisors 222).card = 8 := card_divisors_cert 222 8 [(2, 1), (3, 1), (37, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_37)) (by decide)
private lemma d_337 : (Nat.divisors 337).card = 2 := card_divisors_cert 337 2 [(337, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_337) (by decide)
private lemma d_338 : (Nat.divisors 338).card = 6 := card_divisors_cert 338 6 [(2, 1), (13, 2)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_13)) (by decide)
private lemma d_339 : (Nat.divisors 339).card = 4 := card_divisors_cert 339 4 [(3, 1), (113, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_113)) (by decide)
private lemma d_340 : (Nat.divisors 340).card = 12 := card_divisors_cert 340 12 [(2, 2), (5, 1), (17, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_17)) (by decide)
private lemma d_341 : (Nat.divisors 341).card = 4 := card_divisors_cert 341 4 [(11, 1), (31, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_11 | exact pr_31)) (by decide)
private lemma d_342 : (Nat.divisors 342).card = 12 := card_divisors_cert 342 12 [(2, 1), (3, 2), (19, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_19)) (by decide)
private lemma d_343 : (Nat.divisors 343).card = 4 := card_divisors_cert 343 4 [(7, 3)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_7) (by decide)
private lemma d_344 : (Nat.divisors 344).card = 8 := card_divisors_cert 344 8 [(2, 3), (43, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_43)) (by decide)
private lemma d_345 : (Nat.divisors 345).card = 8 := card_divisors_cert 345 8 [(3, 1), (5, 1), (23, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_5 | exact pr_23)) (by decide)
private lemma d_346 : (Nat.divisors 346).card = 4 := card_divisors_cert 346 4 [(2, 1), (173, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_173)) (by decide)
private lemma d_347 : (Nat.divisors 347).card = 2 := card_divisors_cert 347 2 [(347, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_347) (by decide)
private lemma d_348 : (Nat.divisors 348).card = 12 := card_divisors_cert 348 12 [(2, 2), (3, 1), (29, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_29)) (by decide)
private lemma d_349 : (Nat.divisors 349).card = 2 := card_divisors_cert 349 2 [(349, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_349) (by decide)
private lemma d_350 : (Nat.divisors 350).card = 12 := card_divisors_cert 350 12 [(2, 1), (5, 2), (7, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_7)) (by decide)
private lemma d_351 : (Nat.divisors 351).card = 8 := card_divisors_cert 351 8 [(3, 3), (13, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_13)) (by decide)
private lemma d_352 : (Nat.divisors 352).card = 12 := card_divisors_cert 352 12 [(2, 5), (11, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_11)) (by decide)
private lemma d_353 : (Nat.divisors 353).card = 2 := card_divisors_cert 353 2 [(353, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_353) (by decide)
private lemma d_354 : (Nat.divisors 354).card = 8 := card_divisors_cert 354 8 [(2, 1), (3, 1), (59, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_59)) (by decide)
private lemma d_355 : (Nat.divisors 355).card = 4 := card_divisors_cert 355 4 [(5, 1), (71, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_71)) (by decide)
private lemma d_356 : (Nat.divisors 356).card = 6 := card_divisors_cert 356 6 [(2, 2), (89, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_89)) (by decide)
private lemma d_357 : (Nat.divisors 357).card = 8 := card_divisors_cert 357 8 [(3, 1), (7, 1), (17, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_7 | exact pr_17)) (by decide)
private lemma d_358 : (Nat.divisors 358).card = 4 := card_divisors_cert 358 4 [(2, 1), (179, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_179)) (by decide)
private lemma d_359 : (Nat.divisors 359).card = 2 := card_divisors_cert 359 2 [(359, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_359) (by decide)
private lemma d_360 : (Nat.divisors 360).card = 24 := card_divisors_cert 360 24 [(2, 3), (3, 2), (5, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_5)) (by decide)
private lemma d_361 : (Nat.divisors 361).card = 3 := card_divisors_cert 361 3 [(19, 2)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_19) (by decide)
private lemma d_362 : (Nat.divisors 362).card = 4 := card_divisors_cert 362 4 [(2, 1), (181, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_181)) (by decide)
private lemma d_363 : (Nat.divisors 363).card = 6 := card_divisors_cert 363 6 [(3, 1), (11, 2)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_11)) (by decide)
private lemma d_364 : (Nat.divisors 364).card = 12 := card_divisors_cert 364 12 [(2, 2), (7, 1), (13, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_7 | exact pr_13)) (by decide)
private lemma d_365 : (Nat.divisors 365).card = 4 := card_divisors_cert 365 4 [(5, 1), (73, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_73)) (by decide)
private lemma d_410 : (Nat.divisors 410).card = 8 := card_divisors_cert 410 8 [(2, 1), (5, 1), (41, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_41)) (by decide)
private lemma d_411 : (Nat.divisors 411).card = 4 := card_divisors_cert 411 4 [(3, 1), (137, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_137)) (by decide)
private lemma d_412 : (Nat.divisors 412).card = 6 := card_divisors_cert 412 6 [(2, 2), (103, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_103)) (by decide)
private lemma d_413 : (Nat.divisors 413).card = 4 := card_divisors_cert 413 4 [(7, 1), (59, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_7 | exact pr_59)) (by decide)
private lemma d_414 : (Nat.divisors 414).card = 12 := card_divisors_cert 414 12 [(2, 1), (3, 2), (23, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_23)) (by decide)
private lemma d_415 : (Nat.divisors 415).card = 4 := card_divisors_cert 415 4 [(5, 1), (83, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_83)) (by decide)
private lemma d_416 : (Nat.divisors 416).card = 12 := card_divisors_cert 416 12 [(2, 5), (13, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_13)) (by decide)
private lemma d_417 : (Nat.divisors 417).card = 4 := card_divisors_cert 417 4 [(3, 1), (139, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_139)) (by decide)
private lemma d_418 : (Nat.divisors 418).card = 8 := card_divisors_cert 418 8 [(2, 1), (11, 1), (19, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_11 | exact pr_19)) (by decide)
private lemma d_419 : (Nat.divisors 419).card = 2 := card_divisors_cert 419 2 [(419, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_419) (by decide)
private lemma d_420 : (Nat.divisors 420).card = 24 := card_divisors_cert 420 24 [(2, 2), (3, 1), (5, 1), (7, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_7)) (by decide)
private lemma d_421 : (Nat.divisors 421).card = 2 := card_divisors_cert 421 2 [(421, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_421) (by decide)
private lemma d_422 : (Nat.divisors 422).card = 4 := card_divisors_cert 422 4 [(2, 1), (211, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_211)) (by decide)
private lemma d_423 : (Nat.divisors 423).card = 6 := card_divisors_cert 423 6 [(3, 2), (47, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_47)) (by decide)
private lemma d_424 : (Nat.divisors 424).card = 8 := card_divisors_cert 424 8 [(2, 3), (53, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_53)) (by decide)
private lemma d_425 : (Nat.divisors 425).card = 6 := card_divisors_cert 425 6 [(5, 2), (17, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_17)) (by decide)
private lemma d_426 : (Nat.divisors 426).card = 8 := card_divisors_cert 426 8 [(2, 1), (3, 1), (71, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_71)) (by decide)
private lemma d_427 : (Nat.divisors 427).card = 4 := card_divisors_cert 427 4 [(7, 1), (61, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_7 | exact pr_61)) (by decide)
private lemma d_428 : (Nat.divisors 428).card = 6 := card_divisors_cert 428 6 [(2, 2), (107, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_107)) (by decide)
private lemma d_429 : (Nat.divisors 429).card = 8 := card_divisors_cert 429 8 [(3, 1), (11, 1), (13, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_11 | exact pr_13)) (by decide)
private lemma d_430 : (Nat.divisors 430).card = 8 := card_divisors_cert 430 8 [(2, 1), (5, 1), (43, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_43)) (by decide)
private lemma d_487 : (Nat.divisors 487).card = 2 := card_divisors_cert 487 2 [(487, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_487) (by decide)
private lemma d_488 : (Nat.divisors 488).card = 8 := card_divisors_cert 488 8 [(2, 3), (61, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_61)) (by decide)
private lemma d_489 : (Nat.divisors 489).card = 4 := card_divisors_cert 489 4 [(3, 1), (163, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_163)) (by decide)
private lemma d_490 : (Nat.divisors 490).card = 12 := card_divisors_cert 490 12 [(2, 1), (5, 1), (7, 2)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_7)) (by decide)
private lemma d_491 : (Nat.divisors 491).card = 2 := card_divisors_cert 491 2 [(491, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_491) (by decide)
private lemma d_492 : (Nat.divisors 492).card = 12 := card_divisors_cert 492 12 [(2, 2), (3, 1), (41, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_41)) (by decide)
private lemma d_493 : (Nat.divisors 493).card = 4 := card_divisors_cert 493 4 [(17, 1), (29, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_17 | exact pr_29)) (by decide)
private lemma d_494 : (Nat.divisors 494).card = 8 := card_divisors_cert 494 8 [(2, 1), (13, 1), (19, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_13 | exact pr_19)) (by decide)
private lemma d_495 : (Nat.divisors 495).card = 12 := card_divisors_cert 495 12 [(3, 2), (5, 1), (11, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_5 | exact pr_11)) (by decide)
private lemma d_496 : (Nat.divisors 496).card = 10 := card_divisors_cert 496 10 [(2, 4), (31, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_31)) (by decide)
private lemma d_497 : (Nat.divisors 497).card = 4 := card_divisors_cert 497 4 [(7, 1), (71, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_7 | exact pr_71)) (by decide)
private lemma d_498 : (Nat.divisors 498).card = 8 := card_divisors_cert 498 8 [(2, 1), (3, 1), (83, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_83)) (by decide)
private lemma d_499 : (Nat.divisors 499).card = 2 := card_divisors_cert 499 2 [(499, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_499) (by decide)
private lemma d_500 : (Nat.divisors 500).card = 12 := card_divisors_cert 500 12 [(2, 2), (5, 3)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5)) (by decide)
private lemma d_501 : (Nat.divisors 501).card = 4 := card_divisors_cert 501 4 [(3, 1), (167, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_167)) (by decide)
private lemma d_502 : (Nat.divisors 502).card = 4 := card_divisors_cert 502 4 [(2, 1), (251, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_251)) (by decide)
private lemma d_503 : (Nat.divisors 503).card = 2 := card_divisors_cert 503 2 [(503, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_503) (by decide)
private lemma d_504 : (Nat.divisors 504).card = 24 := card_divisors_cert 504 24 [(2, 3), (3, 2), (7, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_7)) (by decide)
private lemma d_505 : (Nat.divisors 505).card = 4 := card_divisors_cert 505 4 [(5, 1), (101, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_101)) (by decide)
private lemma d_506 : (Nat.divisors 506).card = 8 := card_divisors_cert 506 8 [(2, 1), (11, 1), (23, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_11 | exact pr_23)) (by decide)
private lemma d_507 : (Nat.divisors 507).card = 6 := card_divisors_cert 507 6 [(3, 1), (13, 2)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_13)) (by decide)
private lemma d_508 : (Nat.divisors 508).card = 6 := card_divisors_cert 508 6 [(2, 2), (127, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_127)) (by decide)
private lemma d_509 : (Nat.divisors 509).card = 2 := card_divisors_cert 509 2 [(509, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_509) (by decide)
private lemma d_510 : (Nat.divisors 510).card = 16 := card_divisors_cert 510 16 [(2, 1), (3, 1), (5, 1), (17, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_17)) (by decide)
private lemma d_511 : (Nat.divisors 511).card = 4 := card_divisors_cert 511 4 [(7, 1), (73, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_7 | exact pr_73)) (by decide)
private lemma d_512 : (Nat.divisors 512).card = 10 := card_divisors_cert 512 10 [(2, 9)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_2) (by decide)
private lemma d_513 : (Nat.divisors 513).card = 8 := card_divisors_cert 513 8 [(3, 3), (19, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_19)) (by decide)
private lemma d_514 : (Nat.divisors 514).card = 4 := card_divisors_cert 514 4 [(2, 1), (257, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_257)) (by decide)
private lemma d_515 : (Nat.divisors 515).card = 4 := card_divisors_cert 515 4 [(5, 1), (103, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_103)) (by decide)
private lemma d_516 : (Nat.divisors 516).card = 12 := card_divisors_cert 516 12 [(2, 2), (3, 1), (43, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_43)) (by decide)
private lemma d_517 : (Nat.divisors 517).card = 4 := card_divisors_cert 517 4 [(11, 1), (47, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_11 | exact pr_47)) (by decide)
private lemma d_518 : (Nat.divisors 518).card = 8 := card_divisors_cert 518 8 [(2, 1), (7, 1), (37, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_7 | exact pr_37)) (by decide)
private lemma d_519 : (Nat.divisors 519).card = 4 := card_divisors_cert 519 4 [(3, 1), (173, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_173)) (by decide)
private lemma d_520 : (Nat.divisors 520).card = 16 := card_divisors_cert 520 16 [(2, 3), (5, 1), (13, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_13)) (by decide)
private lemma d_521 : (Nat.divisors 521).card = 2 := card_divisors_cert 521 2 [(521, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_521) (by decide)
private lemma d_522 : (Nat.divisors 522).card = 12 := card_divisors_cert 522 12 [(2, 1), (3, 2), (29, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_29)) (by decide)
private lemma d_523 : (Nat.divisors 523).card = 2 := card_divisors_cert 523 2 [(523, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_523) (by decide)
private lemma d_524 : (Nat.divisors 524).card = 6 := card_divisors_cert 524 6 [(2, 2), (131, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_131)) (by decide)
private lemma d_525 : (Nat.divisors 525).card = 12 := card_divisors_cert 525 12 [(3, 1), (5, 2), (7, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_5 | exact pr_7)) (by decide)
private lemma d_526 : (Nat.divisors 526).card = 4 := card_divisors_cert 526 4 [(2, 1), (263, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_263)) (by decide)
private lemma d_527 : (Nat.divisors 527).card = 4 := card_divisors_cert 527 4 [(17, 1), (31, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_17 | exact pr_31)) (by decide)
private lemma d_528 : (Nat.divisors 528).card = 20 := card_divisors_cert 528 20 [(2, 4), (3, 1), (11, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_11)) (by decide)
private lemma d_529 : (Nat.divisors 529).card = 3 := card_divisors_cert 529 3 [(23, 2)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_23) (by decide)
private lemma d_530 : (Nat.divisors 530).card = 8 := card_divisors_cert 530 8 [(2, 1), (5, 1), (53, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_53)) (by decide)
private lemma d_531 : (Nat.divisors 531).card = 6 := card_divisors_cert 531 6 [(3, 2), (59, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_59)) (by decide)
private lemma d_532 : (Nat.divisors 532).card = 12 := card_divisors_cert 532 12 [(2, 2), (7, 1), (19, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_7 | exact pr_19)) (by decide)
private lemma d_533 : (Nat.divisors 533).card = 4 := card_divisors_cert 533 4 [(13, 1), (41, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_13 | exact pr_41)) (by decide)
private lemma d_534 : (Nat.divisors 534).card = 8 := card_divisors_cert 534 8 [(2, 1), (3, 1), (89, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_89)) (by decide)
private lemma d_535 : (Nat.divisors 535).card = 4 := card_divisors_cert 535 4 [(5, 1), (107, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_107)) (by decide)
private lemma d_536 : (Nat.divisors 536).card = 8 := card_divisors_cert 536 8 [(2, 3), (67, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_67)) (by decide)
private lemma d_537 : (Nat.divisors 537).card = 4 := card_divisors_cert 537 4 [(3, 1), (179, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_179)) (by decide)
private lemma d_538 : (Nat.divisors 538).card = 4 := card_divisors_cert 538 4 [(2, 1), (269, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_269)) (by decide)
private lemma d_624 : (Nat.divisors 624).card = 20 := card_divisors_cert 624 20 [(2, 4), (3, 1), (13, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_13)) (by decide)
private lemma d_625 : (Nat.divisors 625).card = 5 := card_divisors_cert 625 5 [(5, 4)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_5) (by decide)
private lemma d_626 : (Nat.divisors 626).card = 4 := card_divisors_cert 626 4 [(2, 1), (313, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_313)) (by decide)
private lemma d_627 : (Nat.divisors 627).card = 8 := card_divisors_cert 627 8 [(3, 1), (11, 1), (19, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_11 | exact pr_19)) (by decide)
private lemma d_628 : (Nat.divisors 628).card = 6 := card_divisors_cert 628 6 [(2, 2), (157, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_157)) (by decide)
private lemma d_629 : (Nat.divisors 629).card = 4 := card_divisors_cert 629 4 [(17, 1), (37, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_17 | exact pr_37)) (by decide)
private lemma d_630 : (Nat.divisors 630).card = 24 := card_divisors_cert 630 24 [(2, 1), (3, 2), (5, 1), (7, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_7)) (by decide)
private lemma d_631 : (Nat.divisors 631).card = 2 := card_divisors_cert 631 2 [(631, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_631) (by decide)
private lemma d_632 : (Nat.divisors 632).card = 8 := card_divisors_cert 632 8 [(2, 3), (79, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_79)) (by decide)
private lemma d_633 : (Nat.divisors 633).card = 4 := card_divisors_cert 633 4 [(3, 1), (211, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_211)) (by decide)
private lemma d_634 : (Nat.divisors 634).card = 4 := card_divisors_cert 634 4 [(2, 1), (317, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_317)) (by decide)
private lemma d_635 : (Nat.divisors 635).card = 4 := card_divisors_cert 635 4 [(5, 1), (127, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_127)) (by decide)
private lemma d_636 : (Nat.divisors 636).card = 12 := card_divisors_cert 636 12 [(2, 2), (3, 1), (53, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_53)) (by decide)
private lemma d_637 : (Nat.divisors 637).card = 6 := card_divisors_cert 637 6 [(7, 2), (13, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_7 | exact pr_13)) (by decide)
private lemma d_638 : (Nat.divisors 638).card = 8 := card_divisors_cert 638 8 [(2, 1), (11, 1), (29, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_11 | exact pr_29)) (by decide)
private lemma d_639 : (Nat.divisors 639).card = 6 := card_divisors_cert 639 6 [(3, 2), (71, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_71)) (by decide)
private lemma d_849 : (Nat.divisors 849).card = 4 := card_divisors_cert 849 4 [(3, 1), (283, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_283)) (by decide)
private lemma d_850 : (Nat.divisors 850).card = 12 := card_divisors_cert 850 12 [(2, 1), (5, 2), (17, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_17)) (by decide)
private lemma d_851 : (Nat.divisors 851).card = 4 := card_divisors_cert 851 4 [(23, 1), (37, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_23 | exact pr_37)) (by decide)
private lemma d_852 : (Nat.divisors 852).card = 12 := card_divisors_cert 852 12 [(2, 2), (3, 1), (71, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_71)) (by decide)
private lemma d_853 : (Nat.divisors 853).card = 2 := card_divisors_cert 853 2 [(853, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_853) (by decide)
private lemma d_854 : (Nat.divisors 854).card = 8 := card_divisors_cert 854 8 [(2, 1), (7, 1), (61, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_7 | exact pr_61)) (by decide)
private lemma d_855 : (Nat.divisors 855).card = 12 := card_divisors_cert 855 12 [(3, 2), (5, 1), (19, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_5 | exact pr_19)) (by decide)
private lemma d_856 : (Nat.divisors 856).card = 8 := card_divisors_cert 856 8 [(2, 3), (107, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_107)) (by decide)
private lemma d_857 : (Nat.divisors 857).card = 2 := card_divisors_cert 857 2 [(857, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_857) (by decide)
private lemma d_858 : (Nat.divisors 858).card = 16 := card_divisors_cert 858 16 [(2, 1), (3, 1), (11, 1), (13, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_11 | exact pr_13)) (by decide)
private lemma d_859 : (Nat.divisors 859).card = 2 := card_divisors_cert 859 2 [(859, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_859) (by decide)
private lemma d_860 : (Nat.divisors 860).card = 12 := card_divisors_cert 860 12 [(2, 2), (5, 1), (43, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_43)) (by decide)
private lemma d_861 : (Nat.divisors 861).card = 8 := card_divisors_cert 861 8 [(3, 1), (7, 1), (41, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_7 | exact pr_41)) (by decide)
private lemma d_862 : (Nat.divisors 862).card = 4 := card_divisors_cert 862 4 [(2, 1), (431, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_431)) (by decide)
private lemma d_863 : (Nat.divisors 863).card = 2 := card_divisors_cert 863 2 [(863, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_863) (by decide)
private lemma d_864 : (Nat.divisors 864).card = 24 := card_divisors_cert 864 24 [(2, 5), (3, 3)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3)) (by decide)
private lemma d_865 : (Nat.divisors 865).card = 4 := card_divisors_cert 865 4 [(5, 1), (173, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_173)) (by decide)
private lemma d_866 : (Nat.divisors 866).card = 4 := card_divisors_cert 866 4 [(2, 1), (433, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_433)) (by decide)
private lemma d_867 : (Nat.divisors 867).card = 6 := card_divisors_cert 867 6 [(3, 1), (17, 2)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_17)) (by decide)
private lemma d_868 : (Nat.divisors 868).card = 12 := card_divisors_cert 868 12 [(2, 2), (7, 1), (31, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_7 | exact pr_31)) (by decide)
private lemma d_869 : (Nat.divisors 869).card = 4 := card_divisors_cert 869 4 [(11, 1), (79, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_11 | exact pr_79)) (by decide)
private lemma d_870 : (Nat.divisors 870).card = 16 := card_divisors_cert 870 16 [(2, 1), (3, 1), (5, 1), (29, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_29)) (by decide)
private lemma d_871 : (Nat.divisors 871).card = 4 := card_divisors_cert 871 4 [(13, 1), (67, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_13 | exact pr_67)) (by decide)
private lemma d_872 : (Nat.divisors 872).card = 8 := card_divisors_cert 872 8 [(2, 3), (109, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_109)) (by decide)
private lemma d_873 : (Nat.divisors 873).card = 6 := card_divisors_cert 873 6 [(3, 2), (97, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_97)) (by decide)
private lemma d_874 : (Nat.divisors 874).card = 8 := card_divisors_cert 874 8 [(2, 1), (19, 1), (23, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_19 | exact pr_23)) (by decide)
private lemma d_875 : (Nat.divisors 875).card = 8 := card_divisors_cert 875 8 [(5, 3), (7, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_7)) (by decide)
private lemma d_876 : (Nat.divisors 876).card = 12 := card_divisors_cert 876 12 [(2, 2), (3, 1), (73, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_73)) (by decide)
private lemma d_877 : (Nat.divisors 877).card = 2 := card_divisors_cert 877 2 [(877, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_877) (by decide)
private lemma d_1622 : (Nat.divisors 1622).card = 4 := card_divisors_cert 1622 4 [(2, 1), (811, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_811)) (by decide)
private lemma d_1623 : (Nat.divisors 1623).card = 4 := card_divisors_cert 1623 4 [(3, 1), (541, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_541)) (by decide)
private lemma d_1624 : (Nat.divisors 1624).card = 16 := card_divisors_cert 1624 16 [(2, 3), (7, 1), (29, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_7 | exact pr_29)) (by decide)
private lemma d_1625 : (Nat.divisors 1625).card = 8 := card_divisors_cert 1625 8 [(5, 3), (13, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_13)) (by decide)
private lemma d_1626 : (Nat.divisors 1626).card = 8 := card_divisors_cert 1626 8 [(2, 1), (3, 1), (271, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_271)) (by decide)
private lemma d_1627 : (Nat.divisors 1627).card = 2 := card_divisors_cert 1627 2 [(1627, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_1627) (by decide)
private lemma d_1628 : (Nat.divisors 1628).card = 12 := card_divisors_cert 1628 12 [(2, 2), (11, 1), (37, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_11 | exact pr_37)) (by decide)
private lemma d_1629 : (Nat.divisors 1629).card = 6 := card_divisors_cert 1629 6 [(3, 2), (181, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_181)) (by decide)
private lemma d_1630 : (Nat.divisors 1630).card = 8 := card_divisors_cert 1630 8 [(2, 1), (5, 1), (163, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_163)) (by decide)
private lemma d_1631 : (Nat.divisors 1631).card = 4 := card_divisors_cert 1631 4 [(7, 1), (233, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_7 | exact pr_233)) (by decide)
private lemma d_1632 : (Nat.divisors 1632).card = 24 := card_divisors_cert 1632 24 [(2, 5), (3, 1), (17, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_17)) (by decide)
private lemma d_1633 : (Nat.divisors 1633).card = 4 := card_divisors_cert 1633 4 [(23, 1), (71, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_23 | exact pr_71)) (by decide)
private lemma d_1634 : (Nat.divisors 1634).card = 8 := card_divisors_cert 1634 8 [(2, 1), (19, 1), (43, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_19 | exact pr_43)) (by decide)
private lemma d_1635 : (Nat.divisors 1635).card = 8 := card_divisors_cert 1635 8 [(3, 1), (5, 1), (109, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_5 | exact pr_109)) (by decide)
private lemma d_1636 : (Nat.divisors 1636).card = 6 := card_divisors_cert 1636 6 [(2, 2), (409, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_409)) (by decide)
private lemma d_1637 : (Nat.divisors 1637).card = 2 := card_divisors_cert 1637 2 [(1637, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_1637) (by decide)
private lemma d_1638 : (Nat.divisors 1638).card = 24 := card_divisors_cert 1638 24 [(2, 1), (3, 2), (7, 1), (13, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_13)) (by decide)
private lemma d_1639 : (Nat.divisors 1639).card = 4 := card_divisors_cert 1639 4 [(11, 1), (149, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_11 | exact pr_149)) (by decide)
private lemma d_1640 : (Nat.divisors 1640).card = 16 := card_divisors_cert 1640 16 [(2, 3), (5, 1), (41, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_41)) (by decide)
private lemma d_1641 : (Nat.divisors 1641).card = 4 := card_divisors_cert 1641 4 [(3, 1), (547, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_547)) (by decide)
private lemma d_1642 : (Nat.divisors 1642).card = 4 := card_divisors_cert 1642 4 [(2, 1), (821, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_821)) (by decide)
private lemma d_1939 : (Nat.divisors 1939).card = 4 := card_divisors_cert 1939 4 [(7, 1), (277, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_7 | exact pr_277)) (by decide)
private lemma d_1940 : (Nat.divisors 1940).card = 12 := card_divisors_cert 1940 12 [(2, 2), (5, 1), (97, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_97)) (by decide)
private lemma d_1941 : (Nat.divisors 1941).card = 4 := card_divisors_cert 1941 4 [(3, 1), (647, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_647)) (by decide)
private lemma d_1942 : (Nat.divisors 1942).card = 4 := card_divisors_cert 1942 4 [(2, 1), (971, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_971)) (by decide)
private lemma d_1943 : (Nat.divisors 1943).card = 4 := card_divisors_cert 1943 4 [(29, 1), (67, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_29 | exact pr_67)) (by decide)
private lemma d_1944 : (Nat.divisors 1944).card = 24 := card_divisors_cert 1944 24 [(2, 3), (3, 5)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3)) (by decide)
private lemma d_1945 : (Nat.divisors 1945).card = 4 := card_divisors_cert 1945 4 [(5, 1), (389, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_389)) (by decide)
private lemma d_1946 : (Nat.divisors 1946).card = 8 := card_divisors_cert 1946 8 [(2, 1), (7, 1), (139, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_7 | exact pr_139)) (by decide)
private lemma d_1947 : (Nat.divisors 1947).card = 8 := card_divisors_cert 1947 8 [(3, 1), (11, 1), (59, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_11 | exact pr_59)) (by decide)
private lemma d_1948 : (Nat.divisors 1948).card = 6 := card_divisors_cert 1948 6 [(2, 2), (487, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_487)) (by decide)
private lemma d_1949 : (Nat.divisors 1949).card = 2 := card_divisors_cert 1949 2 [(1949, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_1949) (by decide)
private lemma d_1950 : (Nat.divisors 1950).card = 24 := card_divisors_cert 1950 24 [(2, 1), (3, 1), (5, 2), (13, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_13)) (by decide)
private lemma d_1951 : (Nat.divisors 1951).card = 2 := card_divisors_cert 1951 2 [(1951, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_1951) (by decide)
private lemma d_1952 : (Nat.divisors 1952).card = 12 := card_divisors_cert 1952 12 [(2, 5), (61, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_61)) (by decide)
private lemma d_1953 : (Nat.divisors 1953).card = 12 := card_divisors_cert 1953 12 [(3, 2), (7, 1), (31, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_7 | exact pr_31)) (by decide)
private lemma d_1954 : (Nat.divisors 1954).card = 4 := card_divisors_cert 1954 4 [(2, 1), (977, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_977)) (by decide)
private lemma d_1955 : (Nat.divisors 1955).card = 8 := card_divisors_cert 1955 8 [(5, 1), (17, 1), (23, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_17 | exact pr_23)) (by decide)
private lemma d_1956 : (Nat.divisors 1956).card = 12 := card_divisors_cert 1956 12 [(2, 2), (3, 1), (163, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_163)) (by decide)
private lemma d_1957 : (Nat.divisors 1957).card = 4 := card_divisors_cert 1957 4 [(19, 1), (103, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_19 | exact pr_103)) (by decide)
private lemma d_1958 : (Nat.divisors 1958).card = 8 := card_divisors_cert 1958 8 [(2, 1), (11, 1), (89, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_11 | exact pr_89)) (by decide)
private lemma d_1959 : (Nat.divisors 1959).card = 4 := card_divisors_cert 1959 4 [(3, 1), (653, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_653)) (by decide)
private lemma d_1960 : (Nat.divisors 1960).card = 24 := card_divisors_cert 1960 24 [(2, 3), (5, 1), (7, 2)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_7)) (by decide)
private lemma d_1961 : (Nat.divisors 1961).card = 4 := card_divisors_cert 1961 4 [(37, 1), (53, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_37 | exact pr_53)) (by decide)
private lemma d_1962 : (Nat.divisors 1962).card = 12 := card_divisors_cert 1962 12 [(2, 1), (3, 2), (109, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_109)) (by decide)
private lemma d_1963 : (Nat.divisors 1963).card = 4 := card_divisors_cert 1963 4 [(13, 1), (151, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_13 | exact pr_151)) (by decide)
private lemma d_1964 : (Nat.divisors 1964).card = 6 := card_divisors_cert 1964 6 [(2, 2), (491, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_491)) (by decide)
private lemma d_1965 : (Nat.divisors 1965).card = 8 := card_divisors_cert 1965 8 [(3, 1), (5, 1), (131, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_5 | exact pr_131)) (by decide)
private lemma d_2565 : (Nat.divisors 2565).card = 16 := card_divisors_cert 2565 16 [(3, 3), (5, 1), (19, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_5 | exact pr_19)) (by decide)
private lemma d_2566 : (Nat.divisors 2566).card = 4 := card_divisors_cert 2566 4 [(2, 1), (1283, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_1283)) (by decide)
private lemma d_2567 : (Nat.divisors 2567).card = 4 := card_divisors_cert 2567 4 [(17, 1), (151, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_17 | exact pr_151)) (by decide)
private lemma d_2568 : (Nat.divisors 2568).card = 16 := card_divisors_cert 2568 16 [(2, 3), (3, 1), (107, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_107)) (by decide)
private lemma d_2569 : (Nat.divisors 2569).card = 4 := card_divisors_cert 2569 4 [(7, 1), (367, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_7 | exact pr_367)) (by decide)
private lemma d_2570 : (Nat.divisors 2570).card = 8 := card_divisors_cert 2570 8 [(2, 1), (5, 1), (257, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_257)) (by decide)
private lemma d_2571 : (Nat.divisors 2571).card = 4 := card_divisors_cert 2571 4 [(3, 1), (857, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_857)) (by decide)
private lemma d_2572 : (Nat.divisors 2572).card = 6 := card_divisors_cert 2572 6 [(2, 2), (643, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_643)) (by decide)
private lemma d_2573 : (Nat.divisors 2573).card = 4 := card_divisors_cert 2573 4 [(31, 1), (83, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_31 | exact pr_83)) (by decide)
private lemma d_2574 : (Nat.divisors 2574).card = 24 := card_divisors_cert 2574 24 [(2, 1), (3, 2), (11, 1), (13, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_11 | exact pr_13)) (by decide)
private lemma d_2575 : (Nat.divisors 2575).card = 6 := card_divisors_cert 2575 6 [(5, 2), (103, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_103)) (by decide)
private lemma d_2576 : (Nat.divisors 2576).card = 20 := card_divisors_cert 2576 20 [(2, 4), (7, 1), (23, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_7 | exact pr_23)) (by decide)
private lemma d_2577 : (Nat.divisors 2577).card = 4 := card_divisors_cert 2577 4 [(3, 1), (859, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_859)) (by decide)
private lemma d_2578 : (Nat.divisors 2578).card = 4 := card_divisors_cert 2578 4 [(2, 1), (1289, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_1289)) (by decide)
private lemma d_2579 : (Nat.divisors 2579).card = 2 := card_divisors_cert 2579 2 [(2579, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_2579) (by decide)
private lemma d_2580 : (Nat.divisors 2580).card = 24 := card_divisors_cert 2580 24 [(2, 2), (3, 1), (5, 1), (43, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_43)) (by decide)
private lemma d_2581 : (Nat.divisors 2581).card = 4 := card_divisors_cert 2581 4 [(29, 1), (89, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_29 | exact pr_89)) (by decide)
private lemma d_2582 : (Nat.divisors 2582).card = 4 := card_divisors_cert 2582 4 [(2, 1), (1291, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_1291)) (by decide)
private lemma d_2583 : (Nat.divisors 2583).card = 12 := card_divisors_cert 2583 12 [(3, 2), (7, 1), (41, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_7 | exact pr_41)) (by decide)
private lemma d_2584 : (Nat.divisors 2584).card = 16 := card_divisors_cert 2584 16 [(2, 3), (17, 1), (19, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_17 | exact pr_19)) (by decide)
private lemma d_2585 : (Nat.divisors 2585).card = 8 := card_divisors_cert 2585 8 [(5, 1), (11, 1), (47, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_11 | exact pr_47)) (by decide)
private lemma d_2586 : (Nat.divisors 2586).card = 8 := card_divisors_cert 2586 8 [(2, 1), (3, 1), (431, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_431)) (by decide)
private lemma d_2587 : (Nat.divisors 2587).card = 4 := card_divisors_cert 2587 4 [(13, 1), (199, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_13 | exact pr_199)) (by decide)
private lemma d_2588 : (Nat.divisors 2588).card = 6 := card_divisors_cert 2588 6 [(2, 2), (647, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_647)) (by decide)
private lemma d_2589 : (Nat.divisors 2589).card = 4 := card_divisors_cert 2589 4 [(3, 1), (863, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_863)) (by decide)
private lemma d_2590 : (Nat.divisors 2590).card = 16 := card_divisors_cert 2590 16 [(2, 1), (5, 1), (7, 1), (37, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_7 | exact pr_37)) (by decide)
private lemma d_2591 : (Nat.divisors 2591).card = 2 := card_divisors_cert 2591 2 [(2591, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_2591) (by decide)
private lemma d_2592 : (Nat.divisors 2592).card = 30 := card_divisors_cert 2592 30 [(2, 5), (3, 4)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3)) (by decide)
private lemma d_2593 : (Nat.divisors 2593).card = 2 := card_divisors_cert 2593 2 [(2593, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_2593) (by decide)
private lemma d_2594 : (Nat.divisors 2594).card = 4 := card_divisors_cert 2594 4 [(2, 1), (1297, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_1297)) (by decide)
private lemma d_2595 : (Nat.divisors 2595).card = 8 := card_divisors_cert 2595 8 [(3, 1), (5, 1), (173, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_5 | exact pr_173)) (by decide)
private lemma d_3011 : (Nat.divisors 3011).card = 2 := card_divisors_cert 3011 2 [(3011, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_3011) (by decide)
private lemma d_3012 : (Nat.divisors 3012).card = 12 := card_divisors_cert 3012 12 [(2, 2), (3, 1), (251, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_251)) (by decide)
private lemma d_3013 : (Nat.divisors 3013).card = 4 := card_divisors_cert 3013 4 [(23, 1), (131, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_23 | exact pr_131)) (by decide)
private lemma d_3014 : (Nat.divisors 3014).card = 8 := card_divisors_cert 3014 8 [(2, 1), (11, 1), (137, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_11 | exact pr_137)) (by decide)
private lemma d_3015 : (Nat.divisors 3015).card = 12 := card_divisors_cert 3015 12 [(3, 2), (5, 1), (67, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_5 | exact pr_67)) (by decide)
private lemma d_3016 : (Nat.divisors 3016).card = 16 := card_divisors_cert 3016 16 [(2, 3), (13, 1), (29, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_13 | exact pr_29)) (by decide)
private lemma d_3017 : (Nat.divisors 3017).card = 4 := card_divisors_cert 3017 4 [(7, 1), (431, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_7 | exact pr_431)) (by decide)
private lemma d_3018 : (Nat.divisors 3018).card = 8 := card_divisors_cert 3018 8 [(2, 1), (3, 1), (503, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_503)) (by decide)
private lemma d_3019 : (Nat.divisors 3019).card = 2 := card_divisors_cert 3019 2 [(3019, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_3019) (by decide)
private lemma d_3020 : (Nat.divisors 3020).card = 12 := card_divisors_cert 3020 12 [(2, 2), (5, 1), (151, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_151)) (by decide)
private lemma d_3021 : (Nat.divisors 3021).card = 8 := card_divisors_cert 3021 8 [(3, 1), (19, 1), (53, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_19 | exact pr_53)) (by decide)
private lemma d_3022 : (Nat.divisors 3022).card = 4 := card_divisors_cert 3022 4 [(2, 1), (1511, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_1511)) (by decide)
private lemma d_3023 : (Nat.divisors 3023).card = 2 := card_divisors_cert 3023 2 [(3023, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_3023) (by decide)
private lemma d_3024 : (Nat.divisors 3024).card = 40 := card_divisors_cert 3024 40 [(2, 4), (3, 3), (7, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_7)) (by decide)
private lemma d_3025 : (Nat.divisors 3025).card = 9 := card_divisors_cert 3025 9 [(5, 2), (11, 2)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_11)) (by decide)
private lemma d_3026 : (Nat.divisors 3026).card = 8 := card_divisors_cert 3026 8 [(2, 1), (17, 1), (89, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_17 | exact pr_89)) (by decide)
private lemma d_3027 : (Nat.divisors 3027).card = 4 := card_divisors_cert 3027 4 [(3, 1), (1009, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_1009)) (by decide)
private lemma d_3028 : (Nat.divisors 3028).card = 6 := card_divisors_cert 3028 6 [(2, 2), (757, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_757)) (by decide)
private lemma d_3029 : (Nat.divisors 3029).card = 4 := card_divisors_cert 3029 4 [(13, 1), (233, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_13 | exact pr_233)) (by decide)
private lemma d_3030 : (Nat.divisors 3030).card = 16 := card_divisors_cert 3030 16 [(2, 1), (3, 1), (5, 1), (101, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_101)) (by decide)
private lemma d_3031 : (Nat.divisors 3031).card = 4 := card_divisors_cert 3031 4 [(7, 1), (433, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_7 | exact pr_433)) (by decide)
private lemma d_3032 : (Nat.divisors 3032).card = 8 := card_divisors_cert 3032 8 [(2, 3), (379, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_379)) (by decide)
private lemma d_3033 : (Nat.divisors 3033).card = 6 := card_divisors_cert 3033 6 [(3, 2), (337, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_337)) (by decide)
private lemma d_3034 : (Nat.divisors 3034).card = 8 := card_divisors_cert 3034 8 [(2, 1), (37, 1), (41, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_37 | exact pr_41)) (by decide)
private lemma d_3035 : (Nat.divisors 3035).card = 4 := card_divisors_cert 3035 4 [(5, 1), (607, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_607)) (by decide)
private lemma d_3036 : (Nat.divisors 3036).card = 24 := card_divisors_cert 3036 24 [(2, 2), (3, 1), (11, 1), (23, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_11 | exact pr_23)) (by decide)
private lemma d_3037 : (Nat.divisors 3037).card = 2 := card_divisors_cert 3037 2 [(3037, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_3037) (by decide)
private lemma d_3038 : (Nat.divisors 3038).card = 12 := card_divisors_cert 3038 12 [(2, 1), (7, 2), (31, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_7 | exact pr_31)) (by decide)
private lemma d_3039 : (Nat.divisors 3039).card = 4 := card_divisors_cert 3039 4 [(3, 1), (1013, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_1013)) (by decide)
private lemma d_3040 : (Nat.divisors 3040).card = 24 := card_divisors_cert 3040 24 [(2, 5), (5, 1), (19, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_19)) (by decide)
private lemma d_3041 : (Nat.divisors 3041).card = 2 := card_divisors_cert 3041 2 [(3041, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_3041) (by decide)
private lemma d_3042 : (Nat.divisors 3042).card = 18 := card_divisors_cert 3042 18 [(2, 1), (3, 2), (13, 2)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_13)) (by decide)
private lemma d_3043 : (Nat.divisors 3043).card = 4 := card_divisors_cert 3043 4 [(17, 1), (179, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_17 | exact pr_179)) (by decide)
private lemma d_3044 : (Nat.divisors 3044).card = 6 := card_divisors_cert 3044 6 [(2, 2), (761, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_761)) (by decide)
private lemma d_3045 : (Nat.divisors 3045).card = 16 := card_divisors_cert 3045 16 [(3, 1), (5, 1), (7, 1), (29, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_5 | exact pr_7 | exact pr_29)) (by decide)
private lemma d_3046 : (Nat.divisors 3046).card = 4 := card_divisors_cert 3046 4 [(2, 1), (1523, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_1523)) (by decide)
private lemma d_3047 : (Nat.divisors 3047).card = 4 := card_divisors_cert 3047 4 [(11, 1), (277, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_11 | exact pr_277)) (by decide)
private lemma d_3048 : (Nat.divisors 3048).card = 16 := card_divisors_cert 3048 16 [(2, 3), (3, 1), (127, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_127)) (by decide)
private lemma d_3049 : (Nat.divisors 3049).card = 2 := card_divisors_cert 3049 2 [(3049, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_3049) (by decide)
private lemma d_3050 : (Nat.divisors 3050).card = 12 := card_divisors_cert 3050 12 [(2, 1), (5, 2), (61, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_61)) (by decide)
private lemma d_3051 : (Nat.divisors 3051).card = 8 := card_divisors_cert 3051 8 [(3, 3), (113, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_113)) (by decide)
private lemma d_3052 : (Nat.divisors 3052).card = 12 := card_divisors_cert 3052 12 [(2, 2), (7, 1), (109, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_7 | exact pr_109)) (by decide)
private lemma d_3053 : (Nat.divisors 3053).card = 4 := card_divisors_cert 3053 4 [(43, 1), (71, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_43 | exact pr_71)) (by decide)
private lemma d_3054 : (Nat.divisors 3054).card = 8 := card_divisors_cert 3054 8 [(2, 1), (3, 1), (509, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_509)) (by decide)
private lemma d_3055 : (Nat.divisors 3055).card = 8 := card_divisors_cert 3055 8 [(5, 1), (13, 1), (47, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_13 | exact pr_47)) (by decide)
private lemma d_3056 : (Nat.divisors 3056).card = 10 := card_divisors_cert 3056 10 [(2, 4), (191, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_191)) (by decide)
private lemma d_3057 : (Nat.divisors 3057).card = 4 := card_divisors_cert 3057 4 [(3, 1), (1019, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_1019)) (by decide)
private lemma d_3724 : (Nat.divisors 3724).card = 18 := card_divisors_cert 3724 18 [(2, 2), (7, 2), (19, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_7 | exact pr_19)) (by decide)
private lemma d_3725 : (Nat.divisors 3725).card = 6 := card_divisors_cert 3725 6 [(5, 2), (149, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_149)) (by decide)
private lemma d_3726 : (Nat.divisors 3726).card = 20 := card_divisors_cert 3726 20 [(2, 1), (3, 4), (23, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_23)) (by decide)
private lemma d_3727 : (Nat.divisors 3727).card = 2 := card_divisors_cert 3727 2 [(3727, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_3727) (by decide)
private lemma d_3728 : (Nat.divisors 3728).card = 10 := card_divisors_cert 3728 10 [(2, 4), (233, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_233)) (by decide)
private lemma d_3729 : (Nat.divisors 3729).card = 8 := card_divisors_cert 3729 8 [(3, 1), (11, 1), (113, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_11 | exact pr_113)) (by decide)
private lemma d_3730 : (Nat.divisors 3730).card = 8 := card_divisors_cert 3730 8 [(2, 1), (5, 1), (373, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_373)) (by decide)
private lemma d_3731 : (Nat.divisors 3731).card = 8 := card_divisors_cert 3731 8 [(7, 1), (13, 1), (41, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_7 | exact pr_13 | exact pr_41)) (by decide)
private lemma d_3732 : (Nat.divisors 3732).card = 12 := card_divisors_cert 3732 12 [(2, 2), (3, 1), (311, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_311)) (by decide)
private lemma d_3733 : (Nat.divisors 3733).card = 2 := card_divisors_cert 3733 2 [(3733, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_3733) (by decide)
private lemma d_3734 : (Nat.divisors 3734).card = 4 := card_divisors_cert 3734 4 [(2, 1), (1867, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_1867)) (by decide)
private lemma d_3735 : (Nat.divisors 3735).card = 12 := card_divisors_cert 3735 12 [(3, 2), (5, 1), (83, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_5 | exact pr_83)) (by decide)
private lemma d_3736 : (Nat.divisors 3736).card = 8 := card_divisors_cert 3736 8 [(2, 3), (467, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_467)) (by decide)
private lemma d_3737 : (Nat.divisors 3737).card = 4 := card_divisors_cert 3737 4 [(37, 1), (101, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_37 | exact pr_101)) (by decide)
private lemma d_3738 : (Nat.divisors 3738).card = 16 := card_divisors_cert 3738 16 [(2, 1), (3, 1), (7, 1), (89, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_89)) (by decide)
private lemma d_3739 : (Nat.divisors 3739).card = 2 := card_divisors_cert 3739 2 [(3739, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_3739) (by decide)
private lemma d_3740 : (Nat.divisors 3740).card = 24 := card_divisors_cert 3740 24 [(2, 2), (5, 1), (11, 1), (17, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_11 | exact pr_17)) (by decide)
private lemma d_3741 : (Nat.divisors 3741).card = 8 := card_divisors_cert 3741 8 [(3, 1), (29, 1), (43, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_29 | exact pr_43)) (by decide)
private lemma d_3742 : (Nat.divisors 3742).card = 4 := card_divisors_cert 3742 4 [(2, 1), (1871, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_1871)) (by decide)
private lemma d_3743 : (Nat.divisors 3743).card = 4 := card_divisors_cert 3743 4 [(19, 1), (197, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_19 | exact pr_197)) (by decide)
private lemma d_3744 : (Nat.divisors 3744).card = 36 := card_divisors_cert 3744 36 [(2, 5), (3, 2), (13, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_13)) (by decide)
private lemma d_3745 : (Nat.divisors 3745).card = 8 := card_divisors_cert 3745 8 [(5, 1), (7, 1), (107, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_7 | exact pr_107)) (by decide)
private lemma d_3746 : (Nat.divisors 3746).card = 4 := card_divisors_cert 3746 4 [(2, 1), (1873, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_1873)) (by decide)
private lemma d_3747 : (Nat.divisors 3747).card = 4 := card_divisors_cert 3747 4 [(3, 1), (1249, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_1249)) (by decide)
private lemma d_3748 : (Nat.divisors 3748).card = 6 := card_divisors_cert 3748 6 [(2, 2), (937, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_937)) (by decide)
private lemma d_3749 : (Nat.divisors 3749).card = 4 := card_divisors_cert 3749 4 [(23, 1), (163, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_23 | exact pr_163)) (by decide)
private lemma d_3750 : (Nat.divisors 3750).card = 20 := card_divisors_cert 3750 20 [(2, 1), (3, 1), (5, 4)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_5)) (by decide)
private lemma d_3751 : (Nat.divisors 3751).card = 6 := card_divisors_cert 3751 6 [(11, 2), (31, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_11 | exact pr_31)) (by decide)
private lemma d_3752 : (Nat.divisors 3752).card = 16 := card_divisors_cert 3752 16 [(2, 3), (7, 1), (67, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_7 | exact pr_67)) (by decide)
private lemma d_3753 : (Nat.divisors 3753).card = 8 := card_divisors_cert 3753 8 [(3, 3), (139, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_139)) (by decide)
private lemma d_3754 : (Nat.divisors 3754).card = 4 := card_divisors_cert 3754 4 [(2, 1), (1877, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_1877)) (by decide)
private lemma d_3755 : (Nat.divisors 3755).card = 4 := card_divisors_cert 3755 4 [(5, 1), (751, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_751)) (by decide)
private lemma d_3756 : (Nat.divisors 3756).card = 12 := card_divisors_cert 3756 12 [(2, 2), (3, 1), (313, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_313)) (by decide)
private lemma d_3757 : (Nat.divisors 3757).card = 6 := card_divisors_cert 3757 6 [(13, 1), (17, 2)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_13 | exact pr_17)) (by decide)
private lemma d_3758 : (Nat.divisors 3758).card = 4 := card_divisors_cert 3758 4 [(2, 1), (1879, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_1879)) (by decide)
private lemma d_3759 : (Nat.divisors 3759).card = 8 := card_divisors_cert 3759 8 [(3, 1), (7, 1), (179, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_7 | exact pr_179)) (by decide)
private lemma d_3760 : (Nat.divisors 3760).card = 20 := card_divisors_cert 3760 20 [(2, 4), (5, 1), (47, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_47)) (by decide)
private lemma d_3761 : (Nat.divisors 3761).card = 2 := card_divisors_cert 3761 2 [(3761, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_3761) (by decide)
private lemma d_3762 : (Nat.divisors 3762).card = 24 := card_divisors_cert 3762 24 [(2, 1), (3, 2), (11, 1), (19, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_11 | exact pr_19)) (by decide)
private lemma d_3763 : (Nat.divisors 3763).card = 4 := card_divisors_cert 3763 4 [(53, 1), (71, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_53 | exact pr_71)) (by decide)
private lemma d_3764 : (Nat.divisors 3764).card = 6 := card_divisors_cert 3764 6 [(2, 2), (941, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_941)) (by decide)
private lemma d_3765 : (Nat.divisors 3765).card = 8 := card_divisors_cert 3765 8 [(3, 1), (5, 1), (251, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_5 | exact pr_251)) (by decide)
private lemma d_3766 : (Nat.divisors 3766).card = 8 := card_divisors_cert 3766 8 [(2, 1), (7, 1), (269, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_7 | exact pr_269)) (by decide)
private lemma d_3767 : (Nat.divisors 3767).card = 2 := card_divisors_cert 3767 2 [(3767, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_3767) (by decide)
private lemma d_3768 : (Nat.divisors 3768).card = 16 := card_divisors_cert 3768 16 [(2, 3), (3, 1), (157, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_157)) (by decide)
private lemma d_3769 : (Nat.divisors 3769).card = 2 := card_divisors_cert 3769 2 [(3769, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_3769) (by decide)
private lemma d_3770 : (Nat.divisors 3770).card = 16 := card_divisors_cert 3770 16 [(2, 1), (5, 1), (13, 1), (29, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_13 | exact pr_29)) (by decide)
private lemma d_3771 : (Nat.divisors 3771).card = 6 := card_divisors_cert 3771 6 [(3, 2), (419, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_419)) (by decide)
private lemma d_3772 : (Nat.divisors 3772).card = 12 := card_divisors_cert 3772 12 [(2, 2), (23, 1), (41, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_23 | exact pr_41)) (by decide)
private lemma d_4171 : (Nat.divisors 4171).card = 4 := card_divisors_cert 4171 4 [(43, 1), (97, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_43 | exact pr_97)) (by decide)
private lemma d_4172 : (Nat.divisors 4172).card = 12 := card_divisors_cert 4172 12 [(2, 2), (7, 1), (149, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_7 | exact pr_149)) (by decide)
private lemma d_4173 : (Nat.divisors 4173).card = 8 := card_divisors_cert 4173 8 [(3, 1), (13, 1), (107, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_13 | exact pr_107)) (by decide)
private lemma d_4174 : (Nat.divisors 4174).card = 4 := card_divisors_cert 4174 4 [(2, 1), (2087, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_2087)) (by decide)
private lemma d_4175 : (Nat.divisors 4175).card = 6 := card_divisors_cert 4175 6 [(5, 2), (167, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_167)) (by decide)
private lemma d_4176 : (Nat.divisors 4176).card = 30 := card_divisors_cert 4176 30 [(2, 4), (3, 2), (29, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_29)) (by decide)
private lemma d_4177 : (Nat.divisors 4177).card = 2 := card_divisors_cert 4177 2 [(4177, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_4177) (by decide)
private lemma d_4178 : (Nat.divisors 4178).card = 4 := card_divisors_cert 4178 4 [(2, 1), (2089, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_2089)) (by decide)
private lemma d_4179 : (Nat.divisors 4179).card = 8 := card_divisors_cert 4179 8 [(3, 1), (7, 1), (199, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_7 | exact pr_199)) (by decide)
private lemma d_4180 : (Nat.divisors 4180).card = 24 := card_divisors_cert 4180 24 [(2, 2), (5, 1), (11, 1), (19, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_11 | exact pr_19)) (by decide)
private lemma d_4181 : (Nat.divisors 4181).card = 4 := card_divisors_cert 4181 4 [(37, 1), (113, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_37 | exact pr_113)) (by decide)
private lemma d_4182 : (Nat.divisors 4182).card = 16 := card_divisors_cert 4182 16 [(2, 1), (3, 1), (17, 1), (41, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_17 | exact pr_41)) (by decide)
private lemma d_4183 : (Nat.divisors 4183).card = 4 := card_divisors_cert 4183 4 [(47, 1), (89, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_47 | exact pr_89)) (by decide)
private lemma d_4184 : (Nat.divisors 4184).card = 8 := card_divisors_cert 4184 8 [(2, 3), (523, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_523)) (by decide)
private lemma d_4185 : (Nat.divisors 4185).card = 16 := card_divisors_cert 4185 16 [(3, 3), (5, 1), (31, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_5 | exact pr_31)) (by decide)
private lemma d_4186 : (Nat.divisors 4186).card = 16 := card_divisors_cert 4186 16 [(2, 1), (7, 1), (13, 1), (23, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_7 | exact pr_13 | exact pr_23)) (by decide)
private lemma d_4187 : (Nat.divisors 4187).card = 4 := card_divisors_cert 4187 4 [(53, 1), (79, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_53 | exact pr_79)) (by decide)
private lemma d_4188 : (Nat.divisors 4188).card = 12 := card_divisors_cert 4188 12 [(2, 2), (3, 1), (349, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_349)) (by decide)
private lemma d_4189 : (Nat.divisors 4189).card = 4 := card_divisors_cert 4189 4 [(59, 1), (71, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_59 | exact pr_71)) (by decide)
private lemma d_4190 : (Nat.divisors 4190).card = 8 := card_divisors_cert 4190 8 [(2, 1), (5, 1), (419, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_419)) (by decide)
private lemma d_4191 : (Nat.divisors 4191).card = 8 := card_divisors_cert 4191 8 [(3, 1), (11, 1), (127, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_11 | exact pr_127)) (by decide)
private lemma d_4192 : (Nat.divisors 4192).card = 12 := card_divisors_cert 4192 12 [(2, 5), (131, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_131)) (by decide)
private lemma d_4193 : (Nat.divisors 4193).card = 4 := card_divisors_cert 4193 4 [(7, 1), (599, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_7 | exact pr_599)) (by decide)
private lemma d_4194 : (Nat.divisors 4194).card = 12 := card_divisors_cert 4194 12 [(2, 1), (3, 2), (233, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_233)) (by decide)
private lemma d_4195 : (Nat.divisors 4195).card = 4 := card_divisors_cert 4195 4 [(5, 1), (839, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_839)) (by decide)
private lemma d_4196 : (Nat.divisors 4196).card = 6 := card_divisors_cert 4196 6 [(2, 2), (1049, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_1049)) (by decide)
private lemma d_4197 : (Nat.divisors 4197).card = 4 := card_divisors_cert 4197 4 [(3, 1), (1399, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_1399)) (by decide)
private lemma d_4198 : (Nat.divisors 4198).card = 4 := card_divisors_cert 4198 4 [(2, 1), (2099, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_2099)) (by decide)
private lemma d_4199 : (Nat.divisors 4199).card = 8 := card_divisors_cert 4199 8 [(13, 1), (17, 1), (19, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_13 | exact pr_17 | exact pr_19)) (by decide)
private lemma d_4200 : (Nat.divisors 4200).card = 48 := card_divisors_cert 4200 48 [(2, 3), (3, 1), (5, 2), (7, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_7)) (by decide)
private lemma d_4201 : (Nat.divisors 4201).card = 2 := card_divisors_cert 4201 2 [(4201, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_4201) (by decide)
private lemma d_4202 : (Nat.divisors 4202).card = 8 := card_divisors_cert 4202 8 [(2, 1), (11, 1), (191, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_11 | exact pr_191)) (by decide)
private lemma d_4203 : (Nat.divisors 4203).card = 6 := card_divisors_cert 4203 6 [(3, 2), (467, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_467)) (by decide)
private lemma d_4204 : (Nat.divisors 4204).card = 6 := card_divisors_cert 4204 6 [(2, 2), (1051, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_1051)) (by decide)
private lemma d_4205 : (Nat.divisors 4205).card = 6 := card_divisors_cert 4205 6 [(5, 1), (29, 2)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_29)) (by decide)
private lemma d_4206 : (Nat.divisors 4206).card = 8 := card_divisors_cert 4206 8 [(2, 1), (3, 1), (701, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_701)) (by decide)
private lemma d_4207 : (Nat.divisors 4207).card = 4 := card_divisors_cert 4207 4 [(7, 1), (601, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_7 | exact pr_601)) (by decide)
private lemma d_4208 : (Nat.divisors 4208).card = 10 := card_divisors_cert 4208 10 [(2, 4), (263, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_263)) (by decide)
private lemma d_4209 : (Nat.divisors 4209).card = 8 := card_divisors_cert 4209 8 [(3, 1), (23, 1), (61, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_23 | exact pr_61)) (by decide)
private lemma d_4210 : (Nat.divisors 4210).card = 8 := card_divisors_cert 4210 8 [(2, 1), (5, 1), (421, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_421)) (by decide)
private lemma d_4211 : (Nat.divisors 4211).card = 2 := card_divisors_cert 4211 2 [(4211, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_4211) (by decide)
private lemma d_4212 : (Nat.divisors 4212).card = 30 := card_divisors_cert 4212 30 [(2, 2), (3, 4), (13, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_13)) (by decide)
private lemma d_4213 : (Nat.divisors 4213).card = 4 := card_divisors_cert 4213 4 [(11, 1), (383, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_11 | exact pr_383)) (by decide)
private lemma d_4214 : (Nat.divisors 4214).card = 12 := card_divisors_cert 4214 12 [(2, 1), (7, 2), (43, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_7 | exact pr_43)) (by decide)
private lemma d_4215 : (Nat.divisors 4215).card = 8 := card_divisors_cert 4215 8 [(3, 1), (5, 1), (281, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_5 | exact pr_281)) (by decide)
private lemma d_4216 : (Nat.divisors 4216).card = 16 := card_divisors_cert 4216 16 [(2, 3), (17, 1), (31, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_17 | exact pr_31)) (by decide)
private lemma d_4217 : (Nat.divisors 4217).card = 2 := card_divisors_cert 4217 2 [(4217, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_4217) (by decide)
private lemma d_4218 : (Nat.divisors 4218).card = 16 := card_divisors_cert 4218 16 [(2, 1), (3, 1), (19, 1), (37, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_19 | exact pr_37)) (by decide)
private lemma d_4219 : (Nat.divisors 4219).card = 2 := card_divisors_cert 4219 2 [(4219, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_4219) (by decide)
private lemma d_4220 : (Nat.divisors 4220).card = 12 := card_divisors_cert 4220 12 [(2, 2), (5, 1), (211, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_211)) (by decide)
private lemma d_4365 : (Nat.divisors 4365).card = 12 := card_divisors_cert 4365 12 [(3, 2), (5, 1), (97, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_5 | exact pr_97)) (by decide)
private lemma d_4366 : (Nat.divisors 4366).card = 8 := card_divisors_cert 4366 8 [(2, 1), (37, 1), (59, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_37 | exact pr_59)) (by decide)
private lemma d_4367 : (Nat.divisors 4367).card = 4 := card_divisors_cert 4367 4 [(11, 1), (397, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_11 | exact pr_397)) (by decide)
private lemma d_4368 : (Nat.divisors 4368).card = 40 := card_divisors_cert 4368 40 [(2, 4), (3, 1), (7, 1), (13, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_13)) (by decide)
private lemma d_4369 : (Nat.divisors 4369).card = 4 := card_divisors_cert 4369 4 [(17, 1), (257, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_17 | exact pr_257)) (by decide)
private lemma d_4370 : (Nat.divisors 4370).card = 16 := card_divisors_cert 4370 16 [(2, 1), (5, 1), (19, 1), (23, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_19 | exact pr_23)) (by decide)
private lemma d_4371 : (Nat.divisors 4371).card = 8 := card_divisors_cert 4371 8 [(3, 1), (31, 1), (47, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_31 | exact pr_47)) (by decide)
private lemma d_4372 : (Nat.divisors 4372).card = 6 := card_divisors_cert 4372 6 [(2, 2), (1093, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_1093)) (by decide)
private lemma d_4373 : (Nat.divisors 4373).card = 2 := card_divisors_cert 4373 2 [(4373, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_4373) (by decide)
private lemma d_4374 : (Nat.divisors 4374).card = 16 := card_divisors_cert 4374 16 [(2, 1), (3, 7)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3)) (by decide)
private lemma d_4375 : (Nat.divisors 4375).card = 10 := card_divisors_cert 4375 10 [(5, 4), (7, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_7)) (by decide)
private lemma d_4376 : (Nat.divisors 4376).card = 8 := card_divisors_cert 4376 8 [(2, 3), (547, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_547)) (by decide)
private lemma d_4377 : (Nat.divisors 4377).card = 4 := card_divisors_cert 4377 4 [(3, 1), (1459, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_1459)) (by decide)
private lemma d_4378 : (Nat.divisors 4378).card = 8 := card_divisors_cert 4378 8 [(2, 1), (11, 1), (199, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_11 | exact pr_199)) (by decide)
private lemma d_4379 : (Nat.divisors 4379).card = 4 := card_divisors_cert 4379 4 [(29, 1), (151, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_29 | exact pr_151)) (by decide)
private lemma d_4380 : (Nat.divisors 4380).card = 24 := card_divisors_cert 4380 24 [(2, 2), (3, 1), (5, 1), (73, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_73)) (by decide)
private lemma d_4381 : (Nat.divisors 4381).card = 4 := card_divisors_cert 4381 4 [(13, 1), (337, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_13 | exact pr_337)) (by decide)
private lemma d_4382 : (Nat.divisors 4382).card = 8 := card_divisors_cert 4382 8 [(2, 1), (7, 1), (313, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_7 | exact pr_313)) (by decide)
private lemma d_4383 : (Nat.divisors 4383).card = 6 := card_divisors_cert 4383 6 [(3, 2), (487, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_487)) (by decide)
private lemma d_4384 : (Nat.divisors 4384).card = 12 := card_divisors_cert 4384 12 [(2, 5), (137, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_137)) (by decide)
private lemma d_4385 : (Nat.divisors 4385).card = 4 := card_divisors_cert 4385 4 [(5, 1), (877, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_877)) (by decide)
private lemma d_4386 : (Nat.divisors 4386).card = 16 := card_divisors_cert 4386 16 [(2, 1), (3, 1), (17, 1), (43, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_17 | exact pr_43)) (by decide)
private lemma d_4387 : (Nat.divisors 4387).card = 4 := card_divisors_cert 4387 4 [(41, 1), (107, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_41 | exact pr_107)) (by decide)
private lemma d_4388 : (Nat.divisors 4388).card = 6 := card_divisors_cert 4388 6 [(2, 2), (1097, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_1097)) (by decide)
private lemma d_4389 : (Nat.divisors 4389).card = 16 := card_divisors_cert 4389 16 [(3, 1), (7, 1), (11, 1), (19, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_7 | exact pr_11 | exact pr_19)) (by decide)
private lemma d_4390 : (Nat.divisors 4390).card = 8 := card_divisors_cert 4390 8 [(2, 1), (5, 1), (439, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_439)) (by decide)
private lemma d_4391 : (Nat.divisors 4391).card = 2 := card_divisors_cert 4391 2 [(4391, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_4391) (by decide)
private lemma d_4392 : (Nat.divisors 4392).card = 24 := card_divisors_cert 4392 24 [(2, 3), (3, 2), (61, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_61)) (by decide)
private lemma d_4393 : (Nat.divisors 4393).card = 4 := card_divisors_cert 4393 4 [(23, 1), (191, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_23 | exact pr_191)) (by decide)
private lemma d_4394 : (Nat.divisors 4394).card = 8 := card_divisors_cert 4394 8 [(2, 1), (13, 3)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_13)) (by decide)
private lemma d_4395 : (Nat.divisors 4395).card = 8 := card_divisors_cert 4395 8 [(3, 1), (5, 1), (293, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_5 | exact pr_293)) (by decide)
private lemma d_4396 : (Nat.divisors 4396).card = 12 := card_divisors_cert 4396 12 [(2, 2), (7, 1), (157, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_7 | exact pr_157)) (by decide)
private lemma d_4397 : (Nat.divisors 4397).card = 2 := card_divisors_cert 4397 2 [(4397, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_4397) (by decide)
private lemma d_4398 : (Nat.divisors 4398).card = 8 := card_divisors_cert 4398 8 [(2, 1), (3, 1), (733, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_733)) (by decide)
private lemma d_4399 : (Nat.divisors 4399).card = 4 := card_divisors_cert 4399 4 [(53, 1), (83, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_53 | exact pr_83)) (by decide)
private lemma d_4437 : (Nat.divisors 4437).card = 12 := card_divisors_cert 4437 12 [(3, 2), (17, 1), (29, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_17 | exact pr_29)) (by decide)
private lemma d_4438 : (Nat.divisors 4438).card = 8 := card_divisors_cert 4438 8 [(2, 1), (7, 1), (317, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_7 | exact pr_317)) (by decide)
private lemma d_4439 : (Nat.divisors 4439).card = 4 := card_divisors_cert 4439 4 [(23, 1), (193, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_23 | exact pr_193)) (by decide)
private lemma d_4440 : (Nat.divisors 4440).card = 32 := card_divisors_cert 4440 32 [(2, 3), (3, 1), (5, 1), (37, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_37)) (by decide)
private lemma d_4441 : (Nat.divisors 4441).card = 2 := card_divisors_cert 4441 2 [(4441, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_4441) (by decide)
private lemma d_4442 : (Nat.divisors 4442).card = 4 := card_divisors_cert 4442 4 [(2, 1), (2221, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_2221)) (by decide)
private lemma d_4443 : (Nat.divisors 4443).card = 4 := card_divisors_cert 4443 4 [(3, 1), (1481, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_1481)) (by decide)
private lemma d_4444 : (Nat.divisors 4444).card = 12 := card_divisors_cert 4444 12 [(2, 2), (11, 1), (101, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_11 | exact pr_101)) (by decide)
private lemma d_4445 : (Nat.divisors 4445).card = 8 := card_divisors_cert 4445 8 [(5, 1), (7, 1), (127, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_7 | exact pr_127)) (by decide)
private lemma d_4446 : (Nat.divisors 4446).card = 24 := card_divisors_cert 4446 24 [(2, 1), (3, 2), (13, 1), (19, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_13 | exact pr_19)) (by decide)
private lemma d_4447 : (Nat.divisors 4447).card = 2 := card_divisors_cert 4447 2 [(4447, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_4447) (by decide)
private lemma d_4448 : (Nat.divisors 4448).card = 12 := card_divisors_cert 4448 12 [(2, 5), (139, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_139)) (by decide)
private lemma d_4449 : (Nat.divisors 4449).card = 4 := card_divisors_cert 4449 4 [(3, 1), (1483, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_1483)) (by decide)
private lemma d_4450 : (Nat.divisors 4450).card = 12 := card_divisors_cert 4450 12 [(2, 1), (5, 2), (89, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_89)) (by decide)
private lemma d_4451 : (Nat.divisors 4451).card = 2 := card_divisors_cert 4451 2 [(4451, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_4451) (by decide)
private lemma d_4452 : (Nat.divisors 4452).card = 24 := card_divisors_cert 4452 24 [(2, 2), (3, 1), (7, 1), (53, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_53)) (by decide)
private lemma d_4453 : (Nat.divisors 4453).card = 4 := card_divisors_cert 4453 4 [(61, 1), (73, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_61 | exact pr_73)) (by decide)
private lemma d_4454 : (Nat.divisors 4454).card = 8 := card_divisors_cert 4454 8 [(2, 1), (17, 1), (131, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_17 | exact pr_131)) (by decide)
private lemma d_4455 : (Nat.divisors 4455).card = 20 := card_divisors_cert 4455 20 [(3, 4), (5, 1), (11, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_5 | exact pr_11)) (by decide)
private lemma d_4456 : (Nat.divisors 4456).card = 8 := card_divisors_cert 4456 8 [(2, 3), (557, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_557)) (by decide)
private lemma d_4457 : (Nat.divisors 4457).card = 2 := card_divisors_cert 4457 2 [(4457, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_4457) (by decide)
private lemma d_4458 : (Nat.divisors 4458).card = 8 := card_divisors_cert 4458 8 [(2, 1), (3, 1), (743, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_743)) (by decide)
private lemma d_4459 : (Nat.divisors 4459).card = 8 := card_divisors_cert 4459 8 [(7, 3), (13, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_7 | exact pr_13)) (by decide)
private lemma d_4460 : (Nat.divisors 4460).card = 12 := card_divisors_cert 4460 12 [(2, 2), (5, 1), (223, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_223)) (by decide)
private lemma d_4461 : (Nat.divisors 4461).card = 4 := card_divisors_cert 4461 4 [(3, 1), (1487, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_1487)) (by decide)
private lemma d_4462 : (Nat.divisors 4462).card = 8 := card_divisors_cert 4462 8 [(2, 1), (23, 1), (97, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_23 | exact pr_97)) (by decide)
private lemma d_4463 : (Nat.divisors 4463).card = 2 := card_divisors_cert 4463 2 [(4463, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_4463) (by decide)
private lemma d_4464 : (Nat.divisors 4464).card = 30 := card_divisors_cert 4464 30 [(2, 4), (3, 2), (31, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_31)) (by decide)
private lemma d_4465 : (Nat.divisors 4465).card = 8 := card_divisors_cert 4465 8 [(5, 1), (19, 1), (47, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_19 | exact pr_47)) (by decide)
private lemma d_4466 : (Nat.divisors 4466).card = 16 := card_divisors_cert 4466 16 [(2, 1), (7, 1), (11, 1), (29, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_7 | exact pr_11 | exact pr_29)) (by decide)
private lemma d_4467 : (Nat.divisors 4467).card = 4 := card_divisors_cert 4467 4 [(3, 1), (1489, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_1489)) (by decide)
private lemma d_4468 : (Nat.divisors 4468).card = 6 := card_divisors_cert 4468 6 [(2, 2), (1117, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_1117)) (by decide)
private lemma d_4469 : (Nat.divisors 4469).card = 4 := card_divisors_cert 4469 4 [(41, 1), (109, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_41 | exact pr_109)) (by decide)
private lemma d_4470 : (Nat.divisors 4470).card = 16 := card_divisors_cert 4470 16 [(2, 1), (3, 1), (5, 1), (149, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_149)) (by decide)
private lemma d_4471 : (Nat.divisors 4471).card = 4 := card_divisors_cert 4471 4 [(17, 1), (263, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_17 | exact pr_263)) (by decide)
private lemma d_4472 : (Nat.divisors 4472).card = 16 := card_divisors_cert 4472 16 [(2, 3), (13, 1), (43, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_13 | exact pr_43)) (by decide)
private lemma d_4473 : (Nat.divisors 4473).card = 12 := card_divisors_cert 4473 12 [(3, 2), (7, 1), (71, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_7 | exact pr_71)) (by decide)
private lemma d_4474 : (Nat.divisors 4474).card = 4 := card_divisors_cert 4474 4 [(2, 1), (2237, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_2237)) (by decide)
private lemma d_4475 : (Nat.divisors 4475).card = 6 := card_divisors_cert 4475 6 [(5, 2), (179, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_179)) (by decide)
private lemma d_4476 : (Nat.divisors 4476).card = 12 := card_divisors_cert 4476 12 [(2, 2), (3, 1), (373, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_373)) (by decide)
private lemma d_4477 : (Nat.divisors 4477).card = 6 := card_divisors_cert 4477 6 [(11, 2), (37, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_11 | exact pr_37)) (by decide)
private lemma d_4478 : (Nat.divisors 4478).card = 4 := card_divisors_cert 4478 4 [(2, 1), (2239, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_2239)) (by decide)
private lemma d_4479 : (Nat.divisors 4479).card = 4 := card_divisors_cert 4479 4 [(3, 1), (1493, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_1493)) (by decide)
private lemma d_4480 : (Nat.divisors 4480).card = 32 := card_divisors_cert 4480 32 [(2, 7), (5, 1), (7, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_7)) (by decide)
private lemma d_4481 : (Nat.divisors 4481).card = 2 := card_divisors_cert 4481 2 [(4481, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_4481) (by decide)
private lemma d_4482 : (Nat.divisors 4482).card = 16 := card_divisors_cert 4482 16 [(2, 1), (3, 3), (83, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_83)) (by decide)
private lemma d_4483 : (Nat.divisors 4483).card = 2 := card_divisors_cert 4483 2 [(4483, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_4483) (by decide)
private lemma d_4484 : (Nat.divisors 4484).card = 12 := card_divisors_cert 4484 12 [(2, 2), (19, 1), (59, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_19 | exact pr_59)) (by decide)
private lemma d_4485 : (Nat.divisors 4485).card = 16 := card_divisors_cert 4485 16 [(3, 1), (5, 1), (13, 1), (23, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_5 | exact pr_13 | exact pr_23)) (by decide)
private lemma d_4486 : (Nat.divisors 4486).card = 4 := card_divisors_cert 4486 4 [(2, 1), (2243, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_2243)) (by decide)
private lemma d_4487 : (Nat.divisors 4487).card = 4 := card_divisors_cert 4487 4 [(7, 1), (641, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_7 | exact pr_641)) (by decide)
private lemma d_4488 : (Nat.divisors 4488).card = 32 := card_divisors_cert 4488 32 [(2, 3), (3, 1), (11, 1), (17, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_11 | exact pr_17)) (by decide)
private lemma d_4489 : (Nat.divisors 4489).card = 3 := card_divisors_cert 4489 3 [(67, 2)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_67) (by decide)
private lemma d_4490 : (Nat.divisors 4490).card = 8 := card_divisors_cert 4490 8 [(2, 1), (5, 1), (449, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_449)) (by decide)
private lemma d_6368 : (Nat.divisors 6368).card = 12 := card_divisors_cert 6368 12 [(2, 5), (199, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_199)) (by decide)
private lemma d_6369 : (Nat.divisors 6369).card = 8 := card_divisors_cert 6369 8 [(3, 1), (11, 1), (193, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_11 | exact pr_193)) (by decide)
private lemma d_6370 : (Nat.divisors 6370).card = 24 := card_divisors_cert 6370 24 [(2, 1), (5, 1), (7, 2), (13, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_7 | exact pr_13)) (by decide)
private lemma d_6371 : (Nat.divisors 6371).card = 4 := card_divisors_cert 6371 4 [(23, 1), (277, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_23 | exact pr_277)) (by decide)
private lemma d_6372 : (Nat.divisors 6372).card = 24 := card_divisors_cert 6372 24 [(2, 2), (3, 3), (59, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_59)) (by decide)
private lemma d_6373 : (Nat.divisors 6373).card = 2 := card_divisors_cert 6373 2 [(6373, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_6373) (by decide)
private lemma d_6374 : (Nat.divisors 6374).card = 4 := card_divisors_cert 6374 4 [(2, 1), (3187, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3187)) (by decide)
private lemma d_6375 : (Nat.divisors 6375).card = 16 := card_divisors_cert 6375 16 [(3, 1), (5, 3), (17, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_5 | exact pr_17)) (by decide)
private lemma d_6376 : (Nat.divisors 6376).card = 8 := card_divisors_cert 6376 8 [(2, 3), (797, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_797)) (by decide)
private lemma d_6377 : (Nat.divisors 6377).card = 4 := card_divisors_cert 6377 4 [(7, 1), (911, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_7 | exact pr_911)) (by decide)
private lemma d_6378 : (Nat.divisors 6378).card = 8 := card_divisors_cert 6378 8 [(2, 1), (3, 1), (1063, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_1063)) (by decide)
private lemma d_6379 : (Nat.divisors 6379).card = 2 := card_divisors_cert 6379 2 [(6379, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_6379) (by decide)
private lemma d_6380 : (Nat.divisors 6380).card = 24 := card_divisors_cert 6380 24 [(2, 2), (5, 1), (11, 1), (29, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_11 | exact pr_29)) (by decide)
private lemma d_6381 : (Nat.divisors 6381).card = 6 := card_divisors_cert 6381 6 [(3, 2), (709, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_709)) (by decide)
private lemma d_6382 : (Nat.divisors 6382).card = 4 := card_divisors_cert 6382 4 [(2, 1), (3191, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3191)) (by decide)
private lemma d_6383 : (Nat.divisors 6383).card = 4 := card_divisors_cert 6383 4 [(13, 1), (491, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_13 | exact pr_491)) (by decide)
private lemma d_6384 : (Nat.divisors 6384).card = 40 := card_divisors_cert 6384 40 [(2, 4), (3, 1), (7, 1), (19, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_19)) (by decide)
private lemma d_6385 : (Nat.divisors 6385).card = 4 := card_divisors_cert 6385 4 [(5, 1), (1277, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_1277)) (by decide)
private lemma d_6386 : (Nat.divisors 6386).card = 8 := card_divisors_cert 6386 8 [(2, 1), (31, 1), (103, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_31 | exact pr_103)) (by decide)
private lemma d_6387 : (Nat.divisors 6387).card = 4 := card_divisors_cert 6387 4 [(3, 1), (2129, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_2129)) (by decide)
private lemma d_6388 : (Nat.divisors 6388).card = 6 := card_divisors_cert 6388 6 [(2, 2), (1597, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_1597)) (by decide)
private lemma d_6389 : (Nat.divisors 6389).card = 2 := card_divisors_cert 6389 2 [(6389, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_6389) (by decide)
private lemma d_6390 : (Nat.divisors 6390).card = 24 := card_divisors_cert 6390 24 [(2, 1), (3, 2), (5, 1), (71, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_71)) (by decide)
private lemma d_6391 : (Nat.divisors 6391).card = 8 := card_divisors_cert 6391 8 [(7, 1), (11, 1), (83, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_7 | exact pr_11 | exact pr_83)) (by decide)
private lemma d_6392 : (Nat.divisors 6392).card = 16 := card_divisors_cert 6392 16 [(2, 3), (17, 1), (47, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_17 | exact pr_47)) (by decide)
private lemma d_6393 : (Nat.divisors 6393).card = 4 := card_divisors_cert 6393 4 [(3, 1), (2131, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_2131)) (by decide)
private lemma d_6394 : (Nat.divisors 6394).card = 8 := card_divisors_cert 6394 8 [(2, 1), (23, 1), (139, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_23 | exact pr_139)) (by decide)
private lemma d_6395 : (Nat.divisors 6395).card = 4 := card_divisors_cert 6395 4 [(5, 1), (1279, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_1279)) (by decide)
private lemma d_6396 : (Nat.divisors 6396).card = 24 := card_divisors_cert 6396 24 [(2, 2), (3, 1), (13, 1), (41, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_13 | exact pr_41)) (by decide)
private lemma d_6397 : (Nat.divisors 6397).card = 2 := card_divisors_cert 6397 2 [(6397, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_6397) (by decide)
private lemma d_6398 : (Nat.divisors 6398).card = 8 := card_divisors_cert 6398 8 [(2, 1), (7, 1), (457, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_7 | exact pr_457)) (by decide)
private lemma d_6399 : (Nat.divisors 6399).card = 10 := card_divisors_cert 6399 10 [(3, 4), (79, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_79)) (by decide)
private lemma d_8392 : (Nat.divisors 8392).card = 8 := card_divisors_cert 8392 8 [(2, 3), (1049, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_1049)) (by decide)
private lemma d_8393 : (Nat.divisors 8393).card = 8 := card_divisors_cert 8393 8 [(7, 1), (11, 1), (109, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_7 | exact pr_11 | exact pr_109)) (by decide)
private lemma d_8394 : (Nat.divisors 8394).card = 8 := card_divisors_cert 8394 8 [(2, 1), (3, 1), (1399, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_1399)) (by decide)
private lemma d_8395 : (Nat.divisors 8395).card = 8 := card_divisors_cert 8395 8 [(5, 1), (23, 1), (73, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_23 | exact pr_73)) (by decide)
private lemma d_8396 : (Nat.divisors 8396).card = 6 := card_divisors_cert 8396 6 [(2, 2), (2099, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_2099)) (by decide)
private lemma d_8397 : (Nat.divisors 8397).card = 8 := card_divisors_cert 8397 8 [(3, 3), (311, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_311)) (by decide)
private lemma d_8398 : (Nat.divisors 8398).card = 16 := card_divisors_cert 8398 16 [(2, 1), (13, 1), (17, 1), (19, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_13 | exact pr_17 | exact pr_19)) (by decide)
private lemma d_8399 : (Nat.divisors 8399).card = 4 := card_divisors_cert 8399 4 [(37, 1), (227, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_37 | exact pr_227)) (by decide)
private lemma d_8400 : (Nat.divisors 8400).card = 60 := card_divisors_cert 8400 60 [(2, 4), (3, 1), (5, 2), (7, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_7)) (by decide)
private lemma d_8401 : (Nat.divisors 8401).card = 4 := card_divisors_cert 8401 4 [(31, 1), (271, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_31 | exact pr_271)) (by decide)
private lemma d_8402 : (Nat.divisors 8402).card = 4 := card_divisors_cert 8402 4 [(2, 1), (4201, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_4201)) (by decide)
private lemma d_8403 : (Nat.divisors 8403).card = 4 := card_divisors_cert 8403 4 [(3, 1), (2801, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_2801)) (by decide)
private lemma d_8404 : (Nat.divisors 8404).card = 12 := card_divisors_cert 8404 12 [(2, 2), (11, 1), (191, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_11 | exact pr_191)) (by decide)
private lemma d_8405 : (Nat.divisors 8405).card = 6 := card_divisors_cert 8405 6 [(5, 1), (41, 2)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_41)) (by decide)
private lemma d_8406 : (Nat.divisors 8406).card = 12 := card_divisors_cert 8406 12 [(2, 1), (3, 2), (467, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_467)) (by decide)
private lemma d_8407 : (Nat.divisors 8407).card = 4 := card_divisors_cert 8407 4 [(7, 1), (1201, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_7 | exact pr_1201)) (by decide)
private lemma d_8408 : (Nat.divisors 8408).card = 8 := card_divisors_cert 8408 8 [(2, 3), (1051, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_1051)) (by decide)
private lemma d_8409 : (Nat.divisors 8409).card = 4 := card_divisors_cert 8409 4 [(3, 1), (2803, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_2803)) (by decide)
private lemma d_8410 : (Nat.divisors 8410).card = 12 := card_divisors_cert 8410 12 [(2, 1), (5, 1), (29, 2)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_29)) (by decide)
private lemma d_8411 : (Nat.divisors 8411).card = 4 := card_divisors_cert 8411 4 [(13, 1), (647, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_13 | exact pr_647)) (by decide)
private lemma d_8412 : (Nat.divisors 8412).card = 12 := card_divisors_cert 8412 12 [(2, 2), (3, 1), (701, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_701)) (by decide)
private lemma d_8413 : (Nat.divisors 8413).card = 4 := card_divisors_cert 8413 4 [(47, 1), (179, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_47 | exact pr_179)) (by decide)
private lemma d_8414 : (Nat.divisors 8414).card = 8 := card_divisors_cert 8414 8 [(2, 1), (7, 1), (601, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_7 | exact pr_601)) (by decide)
private lemma d_8415 : (Nat.divisors 8415).card = 24 := card_divisors_cert 8415 24 [(3, 2), (5, 1), (11, 1), (17, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_5 | exact pr_11 | exact pr_17)) (by decide)
private lemma d_8416 : (Nat.divisors 8416).card = 12 := card_divisors_cert 8416 12 [(2, 5), (263, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_263)) (by decide)
private lemma d_8417 : (Nat.divisors 8417).card = 4 := card_divisors_cert 8417 4 [(19, 1), (443, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_19 | exact pr_443)) (by decide)
private lemma d_8418 : (Nat.divisors 8418).card = 16 := card_divisors_cert 8418 16 [(2, 1), (3, 1), (23, 1), (61, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_23 | exact pr_61)) (by decide)
private lemma d_8419 : (Nat.divisors 8419).card = 2 := card_divisors_cert 8419 2 [(8419, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_8419) (by decide)
private lemma d_8420 : (Nat.divisors 8420).card = 12 := card_divisors_cert 8420 12 [(2, 2), (5, 1), (421, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_5 | exact pr_421)) (by decide)
private lemma d_8421 : (Nat.divisors 8421).card = 8 := card_divisors_cert 8421 8 [(3, 1), (7, 1), (401, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_7 | exact pr_401)) (by decide)
private lemma d_8422 : (Nat.divisors 8422).card = 4 := card_divisors_cert 8422 4 [(2, 1), (4211, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_4211)) (by decide)
private lemma d_8423 : (Nat.divisors 8423).card = 2 := card_divisors_cert 8423 2 [(8423, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩; exact pr_8423) (by decide)
private lemma d_8424 : (Nat.divisors 8424).card = 40 := card_divisors_cert 8424 40 [(2, 3), (3, 4), (13, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_3 | exact pr_13)) (by decide)
private lemma d_8425 : (Nat.divisors 8425).card = 6 := card_divisors_cert 8425 6 [(5, 2), (337, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_5 | exact pr_337)) (by decide)
private lemma d_8426 : (Nat.divisors 8426).card = 8 := card_divisors_cert 8426 8 [(2, 1), (11, 1), (383, 1)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_2 | exact pr_11 | exact pr_383)) (by decide)
private lemma d_8427 : (Nat.divisors 8427).card = 6 := card_divisors_cert 8427 6 [(3, 1), (53, 2)] (by norm_num) (by norm_num) (by rintro ⟨a, b⟩ h; simp at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (first | exact pr_3 | exact pr_53)) (by decide)

private lemma case_1 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 1, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨1, by decide, 1, ?_⟩
  simp
private lemma case_2 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 2, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨2, by decide, 1, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_2, d_3]
private lemma case_3 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 3, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨1, by decide, 2, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_1, d_2, d_3]
private lemma case_4 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 4, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨25, by decide, 1, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_25, d_26, d_27, d_28]
private lemma case_5 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 5, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨54, by decide, 1, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_54, d_55, d_56, d_57, d_58]
private lemma case_6 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 6, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨7, by decide, 2, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_7, d_8, d_9, d_10, d_11, d_12]
private lemma case_7 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 7, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨53, by decide, 2, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_53, d_54, d_55, d_56, d_57, d_58, d_59]
private lemma case_8 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 8, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨65, by decide, 2, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_65, d_66, d_67, d_68, d_69, d_70, d_71, d_72]
private lemma case_9 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 9, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨6, by decide, 3, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_6, d_7, d_8, d_9, d_10, d_11, d_12, d_13, d_14]
private lemma case_10 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 10, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨22, by decide, 3, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_22, d_23, d_24, d_25, d_26, d_27, d_28, d_29, d_30, d_31]
private lemma case_11 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 11, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨51, by decide, 3, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_51, d_52, d_53, d_54, d_55, d_56, d_57, d_58, d_59, d_60, d_61]
private lemma case_12 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 12, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨49, by decide, 3, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_49, d_50, d_51, d_52, d_53, d_54, d_55, d_56, d_57, d_58, d_59, d_60]
private lemma case_13 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 13, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨343, by decide, 3, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_343, d_344, d_345, d_346, d_347, d_348, d_349, d_350, d_351, d_352, d_353, d_354, d_355]
private lemma case_14 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 14, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨209, by decide, 3, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_209, d_210, d_211, d_212, d_213, d_214, d_215, d_216, d_217, d_218, d_219, d_220, d_221, d_222]
private lemma case_15 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 15, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨416, by decide, 3, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_416, d_417, d_418, d_419, d_420, d_421, d_422, d_423, d_424, d_425, d_426, d_427, d_428, d_429, d_430]
private lemma case_16 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 16, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨624, by decide, 3, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_624, d_625, d_626, d_627, d_628, d_629, d_630, d_631, d_632, d_633, d_634, d_635, d_636, d_637, d_638, d_639]
private lemma case_17 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 17, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨17, by decide, 5, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_17, d_18, d_19, d_20, d_21, d_22, d_23, d_24, d_25, d_26, d_27, d_28, d_29, d_30, d_31, d_32, d_33]
private lemma case_18 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 18, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨18, by decide, 5, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_18, d_19, d_20, d_21, d_22, d_23, d_24, d_25, d_26, d_27, d_28, d_29, d_30, d_31, d_32, d_33, d_34, d_35]
private lemma case_19 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 19, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨338, by decide, 4, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_338, d_339, d_340, d_341, d_342, d_343, d_344, d_345, d_346, d_347, d_348, d_349, d_350, d_351, d_352, d_353, d_354, d_355, d_356]
private lemma case_20 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 20, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨410, by decide, 4, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_410, d_411, d_412, d_413, d_414, d_415, d_416, d_417, d_418, d_419, d_420, d_421, d_422, d_423, d_424, d_425, d_426, d_427, d_428, d_429]
private lemma case_21 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 21, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨1622, by decide, 4, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_1622, d_1623, d_1624, d_1625, d_1626, d_1627, d_1628, d_1629, d_1630, d_1631, d_1632, d_1633, d_1634, d_1635, d_1636, d_1637, d_1638, d_1639, d_1640, d_1641, d_1642]
private lemma case_22 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 22, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨341, by decide, 5, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_341, d_342, d_343, d_344, d_345, d_346, d_347, d_348, d_349, d_350, d_351, d_352, d_353, d_354, d_355, d_356, d_357, d_358, d_359, d_360, d_361, d_362]
private lemma case_23 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 23, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨140, by decide, 5, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_140, d_141, d_142, d_143, d_144, d_145, d_146, d_147, d_148, d_149, d_150, d_151, d_152, d_153, d_154, d_155, d_156, d_157, d_158, d_159, d_160, d_161, d_162]
private lemma case_24 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 24, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨849, by decide, 5, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_849, d_850, d_851, d_852, d_853, d_854, d_855, d_856, d_857, d_858, d_859, d_860, d_861, d_862, d_863, d_864, d_865, d_866, d_867, d_868, d_869, d_870, d_871, d_872]
private lemma case_25 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 25, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨139, by decide, 6, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_139, d_140, d_141, d_142, d_143, d_144, d_145, d_146, d_147, d_148, d_149, d_150, d_151, d_152, d_153, d_154, d_155, d_156, d_157, d_158, d_159, d_160, d_161, d_162, d_163]
private lemma case_26 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 26, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨337, by decide, 6, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_337, d_338, d_339, d_340, d_341, d_342, d_343, d_344, d_345, d_346, d_347, d_348, d_349, d_350, d_351, d_352, d_353, d_354, d_355, d_356, d_357, d_358, d_359, d_360, d_361, d_362]
private lemma case_27 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 27, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨1939, by decide, 5, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_1939, d_1940, d_1941, d_1942, d_1943, d_1944, d_1945, d_1946, d_1947, d_1948, d_1949, d_1950, d_1951, d_1952, d_1953, d_1954, d_1955, d_1956, d_1957, d_1958, d_1959, d_1960, d_1961, d_1962, d_1963, d_1964, d_1965]
private lemma case_28 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 28, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨338, by decide, 6, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_338, d_339, d_340, d_341, d_342, d_343, d_344, d_345, d_346, d_347, d_348, d_349, d_350, d_351, d_352, d_353, d_354, d_355, d_356, d_357, d_358, d_359, d_360, d_361, d_362, d_363, d_364, d_365]
private lemma case_29 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 29, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨849, by decide, 6, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_849, d_850, d_851, d_852, d_853, d_854, d_855, d_856, d_857, d_858, d_859, d_860, d_861, d_862, d_863, d_864, d_865, d_866, d_867, d_868, d_869, d_870, d_871, d_872, d_873, d_874, d_875, d_876, d_877]
private lemma case_30 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 30, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨4365, by decide, 5, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_4365, d_4366, d_4367, d_4368, d_4369, d_4370, d_4371, d_4372, d_4373, d_4374, d_4375, d_4376, d_4377, d_4378, d_4379, d_4380, d_4381, d_4382, d_4383, d_4384, d_4385, d_4386, d_4387, d_4388, d_4389, d_4390, d_4391, d_4392, d_4393, d_4394]
private lemma case_31 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 31, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨2565, by decide, 6, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_2565, d_2566, d_2567, d_2568, d_2569, d_2570, d_2571, d_2572, d_2573, d_2574, d_2575, d_2576, d_2577, d_2578, d_2579, d_2580, d_2581, d_2582, d_2583, d_2584, d_2585, d_2586, d_2587, d_2588, d_2589, d_2590, d_2591, d_2592, d_2593, d_2594, d_2595]
private lemma case_32 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 32, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨6368, by decide, 6, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_6368, d_6369, d_6370, d_6371, d_6372, d_6373, d_6374, d_6375, d_6376, d_6377, d_6378, d_6379, d_6380, d_6381, d_6382, d_6383, d_6384, d_6385, d_6386, d_6387, d_6388, d_6389, d_6390, d_6391, d_6392, d_6393, d_6394, d_6395, d_6396, d_6397, d_6398, d_6399]
private lemma case_33 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 33, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨496, by decide, 7, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_496, d_497, d_498, d_499, d_500, d_501, d_502, d_503, d_504, d_505, d_506, d_507, d_508, d_509, d_510, d_511, d_512, d_513, d_514, d_515, d_516, d_517, d_518, d_519, d_520, d_521, d_522, d_523, d_524, d_525, d_526, d_527, d_528]
private lemma case_34 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 34, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨4366, by decide, 6, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_4366, d_4367, d_4368, d_4369, d_4370, d_4371, d_4372, d_4373, d_4374, d_4375, d_4376, d_4377, d_4378, d_4379, d_4380, d_4381, d_4382, d_4383, d_4384, d_4385, d_4386, d_4387, d_4388, d_4389, d_4390, d_4391, d_4392, d_4393, d_4394, d_4395, d_4396, d_4397, d_4398, d_4399]
private lemma case_35 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 35, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨132, by decide, 8, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_132, d_133, d_134, d_135, d_136, d_137, d_138, d_139, d_140, d_141, d_142, d_143, d_144, d_145, d_146, d_147, d_148, d_149, d_150, d_151, d_152, d_153, d_154, d_155, d_156, d_157, d_158, d_159, d_160, d_161, d_162, d_163, d_164, d_165, d_166]
private lemma case_36 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 36, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨8392, by decide, 6, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_8392, d_8393, d_8394, d_8395, d_8396, d_8397, d_8398, d_8399, d_8400, d_8401, d_8402, d_8403, d_8404, d_8405, d_8406, d_8407, d_8408, d_8409, d_8410, d_8411, d_8412, d_8413, d_8414, d_8415, d_8416, d_8417, d_8418, d_8419, d_8420, d_8421, d_8422, d_8423, d_8424, d_8425, d_8426, d_8427]
private lemma case_37 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 37, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨131, by decide, 9, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_131, d_132, d_133, d_134, d_135, d_136, d_137, d_138, d_139, d_140, d_141, d_142, d_143, d_144, d_145, d_146, d_147, d_148, d_149, d_150, d_151, d_152, d_153, d_154, d_155, d_156, d_157, d_158, d_159, d_160, d_161, d_162, d_163, d_164, d_165, d_166, d_167]
private lemma case_38 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 38, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨4453, by decide, 7, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_4453, d_4454, d_4455, d_4456, d_4457, d_4458, d_4459, d_4460, d_4461, d_4462, d_4463, d_4464, d_4465, d_4466, d_4467, d_4468, d_4469, d_4470, d_4471, d_4472, d_4473, d_4474, d_4475, d_4476, d_4477, d_4478, d_4479, d_4480, d_4481, d_4482, d_4483, d_4484, d_4485, d_4486, d_4487, d_4488, d_4489, d_4490]
private lemma case_39 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 39, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨128, by decide, 9, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_128, d_129, d_130, d_131, d_132, d_133, d_134, d_135, d_136, d_137, d_138, d_139, d_140, d_141, d_142, d_143, d_144, d_145, d_146, d_147, d_148, d_149, d_150, d_151, d_152, d_153, d_154, d_155, d_156, d_157, d_158, d_159, d_160, d_161, d_162, d_163, d_164, d_165, d_166]
private lemma case_40 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 40, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨4173, by decide, 7, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_4173, d_4174, d_4175, d_4176, d_4177, d_4178, d_4179, d_4180, d_4181, d_4182, d_4183, d_4184, d_4185, d_4186, d_4187, d_4188, d_4189, d_4190, d_4191, d_4192, d_4193, d_4194, d_4195, d_4196, d_4197, d_4198, d_4199, d_4200, d_4201, d_4202, d_4203, d_4204, d_4205, d_4206, d_4207, d_4208, d_4209, d_4210, d_4211, d_4212]
private lemma case_41 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 41, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨127, by decide, 10, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_127, d_128, d_129, d_130, d_131, d_132, d_133, d_134, d_135, d_136, d_137, d_138, d_139, d_140, d_141, d_142, d_143, d_144, d_145, d_146, d_147, d_148, d_149, d_150, d_151, d_152, d_153, d_154, d_155, d_156, d_157, d_158, d_159, d_160, d_161, d_162, d_163, d_164, d_165, d_166, d_167]
private lemma case_42 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 42, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨487, by decide, 9, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_487, d_488, d_489, d_490, d_491, d_492, d_493, d_494, d_495, d_496, d_497, d_498, d_499, d_500, d_501, d_502, d_503, d_504, d_505, d_506, d_507, d_508, d_509, d_510, d_511, d_512, d_513, d_514, d_515, d_516, d_517, d_518, d_519, d_520, d_521, d_522, d_523, d_524, d_525, d_526, d_527, d_528]
private lemma case_43 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 43, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨123, by decide, 10, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_123, d_124, d_125, d_126, d_127, d_128, d_129, d_130, d_131, d_132, d_133, d_134, d_135, d_136, d_137, d_138, d_139, d_140, d_141, d_142, d_143, d_144, d_145, d_146, d_147, d_148, d_149, d_150, d_151, d_152, d_153, d_154, d_155, d_156, d_157, d_158, d_159, d_160, d_161, d_162, d_163, d_164, d_165]
private lemma case_44 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 44, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨4437, by decide, 8, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_4437, d_4438, d_4439, d_4440, d_4441, d_4442, d_4443, d_4444, d_4445, d_4446, d_4447, d_4448, d_4449, d_4450, d_4451, d_4452, d_4453, d_4454, d_4455, d_4456, d_4457, d_4458, d_4459, d_4460, d_4461, d_4462, d_4463, d_4464, d_4465, d_4466, d_4467, d_4468, d_4469, d_4470, d_4471, d_4472, d_4473, d_4474, d_4475, d_4476, d_4477, d_4478, d_4479, d_4480]
private lemma case_45 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 45, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨492, by decide, 9, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_492, d_493, d_494, d_495, d_496, d_497, d_498, d_499, d_500, d_501, d_502, d_503, d_504, d_505, d_506, d_507, d_508, d_509, d_510, d_511, d_512, d_513, d_514, d_515, d_516, d_517, d_518, d_519, d_520, d_521, d_522, d_523, d_524, d_525, d_526, d_527, d_528, d_529, d_530, d_531, d_532, d_533, d_534, d_535, d_536]
private lemma case_46 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 46, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨122, by decide, 11, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_122, d_123, d_124, d_125, d_126, d_127, d_128, d_129, d_130, d_131, d_132, d_133, d_134, d_135, d_136, d_137, d_138, d_139, d_140, d_141, d_142, d_143, d_144, d_145, d_146, d_147, d_148, d_149, d_150, d_151, d_152, d_153, d_154, d_155, d_156, d_157, d_158, d_159, d_160, d_161, d_162, d_163, d_164, d_165, d_166, d_167]
private lemma case_47 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 47, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨3011, by decide, 9, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_3011, d_3012, d_3013, d_3014, d_3015, d_3016, d_3017, d_3018, d_3019, d_3020, d_3021, d_3022, d_3023, d_3024, d_3025, d_3026, d_3027, d_3028, d_3029, d_3030, d_3031, d_3032, d_3033, d_3034, d_3035, d_3036, d_3037, d_3038, d_3039, d_3040, d_3041, d_3042, d_3043, d_3044, d_3045, d_3046, d_3047, d_3048, d_3049, d_3050, d_3051, d_3052, d_3053, d_3054, d_3055, d_3056, d_3057]
private lemma case_48 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 48, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨491, by decide, 10, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_491, d_492, d_493, d_494, d_495, d_496, d_497, d_498, d_499, d_500, d_501, d_502, d_503, d_504, d_505, d_506, d_507, d_508, d_509, d_510, d_511, d_512, d_513, d_514, d_515, d_516, d_517, d_518, d_519, d_520, d_521, d_522, d_523, d_524, d_525, d_526, d_527, d_528, d_529, d_530, d_531, d_532, d_533, d_534, d_535, d_536, d_537, d_538]
private lemma case_49 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 49, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨3724, by decide, 9, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_3724, d_3725, d_3726, d_3727, d_3728, d_3729, d_3730, d_3731, d_3732, d_3733, d_3734, d_3735, d_3736, d_3737, d_3738, d_3739, d_3740, d_3741, d_3742, d_3743, d_3744, d_3745, d_3746, d_3747, d_3748, d_3749, d_3750, d_3751, d_3752, d_3753, d_3754, d_3755, d_3756, d_3757, d_3758, d_3759, d_3760, d_3761, d_3762, d_3763, d_3764, d_3765, d_3766, d_3767, d_3768, d_3769, d_3770, d_3771, d_3772]
private lemma case_50 : ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℕ, ∑ i ∈ Finset.range 50, (1 : ℚ) / (Nat.divisors (k + i)).card = C := by
  refine ⟨4171, by decide, 9, ?_⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [d_4171, d_4172, d_4173, d_4174, d_4175, d_4176, d_4177, d_4178, d_4179, d_4180, d_4181, d_4182, d_4183, d_4184, d_4185, d_4186, d_4187, d_4188, d_4189, d_4190, d_4191, d_4192, d_4193, d_4194, d_4195, d_4196, d_4197, d_4198, d_4199, d_4200, d_4201, d_4202, d_4203, d_4204, d_4205, d_4206, d_4207, d_4208, d_4209, d_4210, d_4211, d_4212, d_4213, d_4214, d_4215, d_4216, d_4217, d_4218, d_4219, d_4220]

theorem proof : OMA.R_oeis_a366048_R1.H1 := by
  intro n hn1 hn50
  interval_cases n
  · exact case_1
  · exact case_2
  · exact case_3
  · exact case_4
  · exact case_5
  · exact case_6
  · exact case_7
  · exact case_8
  · exact case_9
  · exact case_10
  · exact case_11
  · exact case_12
  · exact case_13
  · exact case_14
  · exact case_15
  · exact case_16
  · exact case_17
  · exact case_18
  · exact case_19
  · exact case_20
  · exact case_21
  · exact case_22
  · exact case_23
  · exact case_24
  · exact case_25
  · exact case_26
  · exact case_27
  · exact case_28
  · exact case_29
  · exact case_30
  · exact case_31
  · exact case_32
  · exact case_33
  · exact case_34
  · exact case_35
  · exact case_36
  · exact case_37
  · exact case_38
  · exact case_39
  · exact case_40
  · exact case_41
  · exact case_42
  · exact case_43
  · exact case_44
  · exact case_45
  · exact case_46
  · exact case_47
  · exact case_48
  · exact case_49
  · exact case_50

end OMA.P_oeis_a366048_R1_H1

theorem OMA.solution : OMA.R_oeis_a366048_R1.H1 :=
  OMA.P_oeis_a366048_R1_H1.proof
