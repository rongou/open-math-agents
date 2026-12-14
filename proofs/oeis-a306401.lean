import OMAStatements.S_oeis_a306401
set_option maxRecDepth 20000 in
section
set_option maxHeartbeats 3000000 in
section


/-!
Any prime factor of an admissible number has an odd half-order dividing
that number. A bounded search over the possible half-orders certifies
the admissible prime extensions of the first 26 terms under the
divisibility hypothesis. An explicit witness at index 27 lies below
every extension allowed by that hypothesis.
-/

section

namespace A306401

def modularPower (base modulus : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % modulus
  | fuel + 1, exponent =>
    if exponent = 0 then 1 % modulus
    else
      let r := modularPower base modulus fuel (exponent / 2)
      (r * r * (if exponent % 2 = 0 then 1 else base)) % modulus

theorem modularPower_correct (base modulus fuel exponent : ℕ)
    (hsize : exponent < 2 ^ fuel) :
    modularPower base modulus fuel exponent = base ^ exponent % modulus := by
  induction fuel generalizing exponent with
  | zero =>
    have h : exponent = 0 := by simp at hsize; omega
    simp [h, modularPower]
  | succ fuel ih =>
    by_cases h : exponent = 0
    · simp [h, modularPower]
    rw [modularPower, if_neg h]
    dsimp
    have hhalf : exponent / 2 < 2 ^ fuel := by
      rw [pow_succ] at hsize
      omega
    rw [ih _ hhalf]
    rcases Nat.mod_two_eq_zero_or_one exponent with hpar | hpar
    · rw [if_pos hpar, mul_one, ← Nat.mul_mod]
      rw [← pow_add]
      congr 2
      omega
    · rw [if_neg (by omega : exponent % 2 ≠ 0)]
      have he : exponent = exponent / 2 + exponent / 2 + 1 := by omega
      conv_rhs => rw [he, pow_succ, pow_add]
      let z := base ^ (exponent / 2)
      calc
        (z % modulus * (z % modulus) * base) % modulus =
            ((z % modulus * (z % modulus)) % modulus * (base % modulus)) % modulus :=
          Nat.mul_mod _ _ _
        _ = ((z * z) % modulus * (base % modulus)) % modulus := by
          rw [← Nat.mul_mod z z modulus]
        _ = _ := (Nat.mul_mod (z * z) base modulus).symm

theorem residue_of_dvd {p d : ℕ} (hp : 1 < p) (hd : p ∣ 2 ^ d + 1) :
    2 ^ d % p = p - 1 := by
  have hr := Nat.mod_lt (2 ^ d) (by omega : 0 < p)
  have h := Nat.dvd_iff_mod_eq_zero.mp hd
  rw [Nat.add_mod, Nat.mod_eq_of_lt hp] at h
  by_cases he : 2 ^ d % p + 1 < p
  · rw [Nat.mod_eq_of_lt he] at h
    omega
  omega

theorem dvd_of_residue {p d : ℕ} (hp : 1 < p) (hd : 2 ^ d % p = p - 1) :
    p ∣ 2 ^ d + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_eq_of_lt hp, hd]
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p), Nat.mod_self]

end A306401

end

section

namespace A306401

def admissiblePrimes : List (ℕ) :=
  [3, 19, 163, 571, 1459, 8803, 9137, 17497,
   41113, 52489, 78787, 87211, 135433, 139483, 144667, 164617,
   174763, 196579, 274081, 370009, 370387, 478243, 760267, 941489,
   944803, 1041619, 1220347, 1236787, 1319323, 1465129, 1663579, 1994659,
   2099641]

def smoothOrders : List (ℕ) :=
  [1, 3, 9, 19, 27, 57, 81, 163,
   171, 243, 361, 489, 513, 571, 729, 1083,
   1459, 1467, 1539, 1713, 2187, 3097, 3249, 4377,
   4401, 4617, 5139, 6561, 6859, 8803, 9137, 9291,
   9747, 10849, 13131, 13203, 13851, 15417, 17497, 19683,
   20577, 26409, 26569, 27411, 27721, 27873, 29241, 32547,
   39393, 39609, 41113, 41553, 46251, 52489, 52491, 58843,
   59049, 61731, 78787, 79227, 79707, 82233, 83163, 83619,
   87211, 87723, 93073, 97641, 118179, 118827, 123339, 124659,
   130321, 135433, 138753, 139483, 144667, 157467, 157473, 164617,
   167257, 173603, 174763, 176529, 177147, 185193, 196579, 206131,
   236361, 237681, 237817, 239121, 246699, 249489, 250857, 261633,
   263169, 274081, 279219, 292923, 326041, 332443, 354537, 356481,
   370009, 370017, 370387, 373977, 390963, 406299, 416259, 418449,
   434001, 472401, 472419, 478243, 493851, 501771, 504811, 520809,
   524289, 526699, 529587, 531441, 555579, 589737, 618393, 709083,
   713043, 713451, 717363, 740097, 748467, 752571, 760267, 781147,
   784899, 789507, 822243, 833089, 837657, 878769, 941489, 944803,
   978123, 997291, 997329, 1041619]

def orderPairs : List (ℕ × ℕ) :=
  [(1, 3), (3, 3), (9, 3), (9, 19), (19, 3), (19, 174763), (27, 3), (27, 19),
   (27, 87211), (57, 3), (57, 571), (57, 174763), (81, 163), (81, 135433), (171, 174763), (243, 1459),
   (243, 139483), (513, 87211), (513, 144667), (513, 1465129), (571, 9137), (729, 1459), (1467, 196579), (1539, 135433),
   (1539, 144667), (1539, 1465129), (1713, 274081), (2187, 17497), (3097, 1319323), (4401, 8803), (5139, 41113), (6561, 52489),
   (6859, 164617), (9291, 1319323), (19683, 1220347), (20577, 164617), (20577, 370387), (29241, 760267), (39393, 78787), (46251, 370009),
   (52491, 2099641), (58843, 941489), (61731, 370387), (118827, 1663579), (185193, 370387), (206131, 1236787), (239121, 478243), (472401, 944803),
   (520809, 1041619), (618393, 1236787), (997329, 1994659)]

end A306401

end

section

namespace A306401


def rowCheck (d start count : ℕ) : Bool :=
  (List.range' start count).all fun t =>
    let p := 1 + 2 * d * t
    decide (modularPower 2 p 21 d ≠ p - 1 ∨ (d, p) ∈ orderPairs)

theorem row_of_check {d start count t : ℕ} (hc : rowCheck d start count = true)
    (hstart : start ≤ t) (hend : t < start + count)
    (hp : modularPower 2 (1 + 2 * d * t) 21 d = 1 + 2 * d * t - 1) :
    (d, 1 + 2 * d * t) ∈ orderPairs := by
  have h := List.all_eq_true.mp hc t (List.mem_range'_1.mpr ⟨hstart, hend⟩)
  exact (of_decide_eq_true h).resolve_left (fun hne => hne hp)

private theorem check_81_1 : rowCheck 81 1 256 = true := by
  decide +kernel

private theorem check_81_257 : rowCheck 81 257 256 = true := by
  decide +kernel

private theorem check_81_513 : rowCheck 81 513 256 = true := by
  decide +kernel

private theorem check_81_769 : rowCheck 81 769 256 = true := by
  decide +kernel

private theorem check_81_1025 : rowCheck 81 1025 256 = true := by
  decide +kernel

private theorem check_81_1281 : rowCheck 81 1281 256 = true := by
  decide +kernel

private theorem check_81_1537 : rowCheck 81 1537 256 = true := by
  decide +kernel

private theorem check_81_1793 : rowCheck 81 1793 256 = true := by
  decide +kernel

private theorem check_81_2049 : rowCheck 81 2049 256 = true := by
  decide +kernel

private theorem check_81_2305 : rowCheck 81 2305 256 = true := by
  decide +kernel

private theorem check_81_2561 : rowCheck 81 2561 256 = true := by
  decide +kernel

private theorem check_81_2817 : rowCheck 81 2817 256 = true := by
  decide +kernel

private theorem check_81_3073 : rowCheck 81 3073 256 = true := by
  decide +kernel

private theorem check_81_3329 : rowCheck 81 3329 256 = true := by
  decide +kernel

private theorem check_81_3585 : rowCheck 81 3585 256 = true := by
  decide +kernel

private theorem check_81_3841 : rowCheck 81 3841 256 = true := by
  decide +kernel

private theorem check_81_4097 : rowCheck 81 4097 256 = true := by
  decide +kernel

private theorem check_81_4353 : rowCheck 81 4353 256 = true := by
  decide +kernel

private theorem check_81_4609 : rowCheck 81 4609 256 = true := by
  decide +kernel

private theorem check_81_4865 : rowCheck 81 4865 256 = true := by
  decide +kernel

private theorem check_81_5121 : rowCheck 81 5121 256 = true := by
  decide +kernel

private theorem check_81_5377 : rowCheck 81 5377 256 = true := by
  decide +kernel

private theorem check_81_5633 : rowCheck 81 5633 256 = true := by
  decide +kernel

private theorem check_81_5889 : rowCheck 81 5889 256 = true := by
  decide +kernel

private theorem check_81_6145 : rowCheck 81 6145 256 = true := by
  decide +kernel

private theorem check_81_6401 : rowCheck 81 6401 256 = true := by
  decide +kernel

private theorem check_81_6657 : rowCheck 81 6657 256 = true := by
  decide +kernel

private theorem check_81_6913 : rowCheck 81 6913 256 = true := by
  decide +kernel

private theorem check_81_7169 : rowCheck 81 7169 256 = true := by
  decide +kernel

private theorem check_81_7425 : rowCheck 81 7425 256 = true := by
  decide +kernel

private theorem check_81_7681 : rowCheck 81 7681 256 = true := by
  decide +kernel

private theorem check_81_7937 : rowCheck 81 7937 256 = true := by
  decide +kernel

private theorem check_81_8193 : rowCheck 81 8193 256 = true := by
  decide +kernel

private theorem check_81_8449 : rowCheck 81 8449 256 = true := by
  decide +kernel

private theorem check_81_8705 : rowCheck 81 8705 256 = true := by
  decide +kernel

private theorem check_81_8961 : rowCheck 81 8961 256 = true := by
  decide +kernel

private theorem check_81_9217 : rowCheck 81 9217 256 = true := by
  decide +kernel

private theorem check_81_9473 : rowCheck 81 9473 256 = true := by
  decide +kernel

private theorem check_81_9729 : rowCheck 81 9729 256 = true := by
  decide +kernel

private theorem check_81_9985 : rowCheck 81 9985 256 = true := by
  decide +kernel

private theorem check_81_10241 : rowCheck 81 10241 256 = true := by
  decide +kernel

private theorem check_81_10497 : rowCheck 81 10497 256 = true := by
  decide +kernel

private theorem check_81_10753 : rowCheck 81 10753 256 = true := by
  decide +kernel

private theorem check_81_11009 : rowCheck 81 11009 256 = true := by
  decide +kernel

private theorem check_81_11265 : rowCheck 81 11265 256 = true := by
  decide +kernel

private theorem check_81_11521 : rowCheck 81 11521 256 = true := by
  decide +kernel

private theorem check_81_11777 : rowCheck 81 11777 256 = true := by
  decide +kernel

private theorem check_81_12033 : rowCheck 81 12033 256 = true := by
  decide +kernel

private theorem check_81_12289 : rowCheck 81 12289 256 = true := by
  decide +kernel

private theorem check_81_12545 : rowCheck 81 12545 256 = true := by
  decide +kernel

private theorem check_81_12801 : rowCheck 81 12801 160 = true := by
  decide +kernel

private theorem table_81 (t : ℕ) (ht : 0 < t) (hb : t ≤ 12960)
    (hp : modularPower 2 (1 + 2 * 81 * t) 21 81 = 1 + 2 * 81 * t - 1) :
    (81, 1 + 2 * 81 * t) ∈ orderPairs := by
  by_cases h1 : t < 257
  · exact row_of_check check_81_1 (by omega) h1 hp
  by_cases h257 : t < 513
  · exact row_of_check check_81_257 (by omega) h257 hp
  by_cases h513 : t < 769
  · exact row_of_check check_81_513 (by omega) h513 hp
  by_cases h769 : t < 1025
  · exact row_of_check check_81_769 (by omega) h769 hp
  by_cases h1025 : t < 1281
  · exact row_of_check check_81_1025 (by omega) h1025 hp
  by_cases h1281 : t < 1537
  · exact row_of_check check_81_1281 (by omega) h1281 hp
  by_cases h1537 : t < 1793
  · exact row_of_check check_81_1537 (by omega) h1537 hp
  by_cases h1793 : t < 2049
  · exact row_of_check check_81_1793 (by omega) h1793 hp
  by_cases h2049 : t < 2305
  · exact row_of_check check_81_2049 (by omega) h2049 hp
  by_cases h2305 : t < 2561
  · exact row_of_check check_81_2305 (by omega) h2305 hp
  by_cases h2561 : t < 2817
  · exact row_of_check check_81_2561 (by omega) h2561 hp
  by_cases h2817 : t < 3073
  · exact row_of_check check_81_2817 (by omega) h2817 hp
  by_cases h3073 : t < 3329
  · exact row_of_check check_81_3073 (by omega) h3073 hp
  by_cases h3329 : t < 3585
  · exact row_of_check check_81_3329 (by omega) h3329 hp
  by_cases h3585 : t < 3841
  · exact row_of_check check_81_3585 (by omega) h3585 hp
  by_cases h3841 : t < 4097
  · exact row_of_check check_81_3841 (by omega) h3841 hp
  by_cases h4097 : t < 4353
  · exact row_of_check check_81_4097 (by omega) h4097 hp
  by_cases h4353 : t < 4609
  · exact row_of_check check_81_4353 (by omega) h4353 hp
  by_cases h4609 : t < 4865
  · exact row_of_check check_81_4609 (by omega) h4609 hp
  by_cases h4865 : t < 5121
  · exact row_of_check check_81_4865 (by omega) h4865 hp
  by_cases h5121 : t < 5377
  · exact row_of_check check_81_5121 (by omega) h5121 hp
  by_cases h5377 : t < 5633
  · exact row_of_check check_81_5377 (by omega) h5377 hp
  by_cases h5633 : t < 5889
  · exact row_of_check check_81_5633 (by omega) h5633 hp
  by_cases h5889 : t < 6145
  · exact row_of_check check_81_5889 (by omega) h5889 hp
  by_cases h6145 : t < 6401
  · exact row_of_check check_81_6145 (by omega) h6145 hp
  by_cases h6401 : t < 6657
  · exact row_of_check check_81_6401 (by omega) h6401 hp
  by_cases h6657 : t < 6913
  · exact row_of_check check_81_6657 (by omega) h6657 hp
  by_cases h6913 : t < 7169
  · exact row_of_check check_81_6913 (by omega) h6913 hp
  by_cases h7169 : t < 7425
  · exact row_of_check check_81_7169 (by omega) h7169 hp
  by_cases h7425 : t < 7681
  · exact row_of_check check_81_7425 (by omega) h7425 hp
  by_cases h7681 : t < 7937
  · exact row_of_check check_81_7681 (by omega) h7681 hp
  by_cases h7937 : t < 8193
  · exact row_of_check check_81_7937 (by omega) h7937 hp
  by_cases h8193 : t < 8449
  · exact row_of_check check_81_8193 (by omega) h8193 hp
  by_cases h8449 : t < 8705
  · exact row_of_check check_81_8449 (by omega) h8449 hp
  by_cases h8705 : t < 8961
  · exact row_of_check check_81_8705 (by omega) h8705 hp
  by_cases h8961 : t < 9217
  · exact row_of_check check_81_8961 (by omega) h8961 hp
  by_cases h9217 : t < 9473
  · exact row_of_check check_81_9217 (by omega) h9217 hp
  by_cases h9473 : t < 9729
  · exact row_of_check check_81_9473 (by omega) h9473 hp
  by_cases h9729 : t < 9985
  · exact row_of_check check_81_9729 (by omega) h9729 hp
  by_cases h9985 : t < 10241
  · exact row_of_check check_81_9985 (by omega) h9985 hp
  by_cases h10241 : t < 10497
  · exact row_of_check check_81_10241 (by omega) h10241 hp
  by_cases h10497 : t < 10753
  · exact row_of_check check_81_10497 (by omega) h10497 hp
  by_cases h10753 : t < 11009
  · exact row_of_check check_81_10753 (by omega) h10753 hp
  by_cases h11009 : t < 11265
  · exact row_of_check check_81_11009 (by omega) h11009 hp
  by_cases h11265 : t < 11521
  · exact row_of_check check_81_11265 (by omega) h11265 hp
  by_cases h11521 : t < 11777
  · exact row_of_check check_81_11521 (by omega) h11521 hp
  by_cases h11777 : t < 12033
  · exact row_of_check check_81_11777 (by omega) h11777 hp
  by_cases h12033 : t < 12289
  · exact row_of_check check_81_12033 (by omega) h12033 hp
  by_cases h12289 : t < 12545
  · exact row_of_check check_81_12289 (by omega) h12289 hp
  by_cases h12545 : t < 12801
  · exact row_of_check check_81_12545 (by omega) h12545 hp
  exact row_of_check check_81_12801 (by omega) (by omega) hp

private theorem check_163_1 : rowCheck 163 1 256 = true := by
  decide +kernel

private theorem check_163_257 : rowCheck 163 257 256 = true := by
  decide +kernel

private theorem check_163_513 : rowCheck 163 513 256 = true := by
  decide +kernel

private theorem check_163_769 : rowCheck 163 769 256 = true := by
  decide +kernel

private theorem check_163_1025 : rowCheck 163 1025 256 = true := by
  decide +kernel

private theorem check_163_1281 : rowCheck 163 1281 256 = true := by
  decide +kernel

private theorem check_163_1537 : rowCheck 163 1537 256 = true := by
  decide +kernel

private theorem check_163_1793 : rowCheck 163 1793 256 = true := by
  decide +kernel

private theorem check_163_2049 : rowCheck 163 2049 256 = true := by
  decide +kernel

private theorem check_163_2305 : rowCheck 163 2305 256 = true := by
  decide +kernel

private theorem check_163_2561 : rowCheck 163 2561 256 = true := by
  decide +kernel

private theorem check_163_2817 : rowCheck 163 2817 256 = true := by
  decide +kernel

private theorem check_163_3073 : rowCheck 163 3073 256 = true := by
  decide +kernel

private theorem check_163_3329 : rowCheck 163 3329 256 = true := by
  decide +kernel

private theorem check_163_3585 : rowCheck 163 3585 256 = true := by
  decide +kernel

private theorem check_163_3841 : rowCheck 163 3841 256 = true := by
  decide +kernel

private theorem check_163_4097 : rowCheck 163 4097 256 = true := by
  decide +kernel

private theorem check_163_4353 : rowCheck 163 4353 256 = true := by
  decide +kernel

private theorem check_163_4609 : rowCheck 163 4609 256 = true := by
  decide +kernel

private theorem check_163_4865 : rowCheck 163 4865 256 = true := by
  decide +kernel

private theorem check_163_5121 : rowCheck 163 5121 256 = true := by
  decide +kernel

private theorem check_163_5377 : rowCheck 163 5377 256 = true := by
  decide +kernel

private theorem check_163_5633 : rowCheck 163 5633 256 = true := by
  decide +kernel

private theorem check_163_5889 : rowCheck 163 5889 256 = true := by
  decide +kernel

private theorem check_163_6145 : rowCheck 163 6145 256 = true := by
  decide +kernel

private theorem check_163_6401 : rowCheck 163 6401 40 = true := by
  decide +kernel

private theorem table_163 (t : ℕ) (ht : 0 < t) (hb : t ≤ 6440)
    (hp : modularPower 2 (1 + 2 * 163 * t) 21 163 = 1 + 2 * 163 * t - 1) :
    (163, 1 + 2 * 163 * t) ∈ orderPairs := by
  by_cases h1 : t < 257
  · exact row_of_check check_163_1 (by omega) h1 hp
  by_cases h257 : t < 513
  · exact row_of_check check_163_257 (by omega) h257 hp
  by_cases h513 : t < 769
  · exact row_of_check check_163_513 (by omega) h513 hp
  by_cases h769 : t < 1025
  · exact row_of_check check_163_769 (by omega) h769 hp
  by_cases h1025 : t < 1281
  · exact row_of_check check_163_1025 (by omega) h1025 hp
  by_cases h1281 : t < 1537
  · exact row_of_check check_163_1281 (by omega) h1281 hp
  by_cases h1537 : t < 1793
  · exact row_of_check check_163_1537 (by omega) h1537 hp
  by_cases h1793 : t < 2049
  · exact row_of_check check_163_1793 (by omega) h1793 hp
  by_cases h2049 : t < 2305
  · exact row_of_check check_163_2049 (by omega) h2049 hp
  by_cases h2305 : t < 2561
  · exact row_of_check check_163_2305 (by omega) h2305 hp
  by_cases h2561 : t < 2817
  · exact row_of_check check_163_2561 (by omega) h2561 hp
  by_cases h2817 : t < 3073
  · exact row_of_check check_163_2817 (by omega) h2817 hp
  by_cases h3073 : t < 3329
  · exact row_of_check check_163_3073 (by omega) h3073 hp
  by_cases h3329 : t < 3585
  · exact row_of_check check_163_3329 (by omega) h3329 hp
  by_cases h3585 : t < 3841
  · exact row_of_check check_163_3585 (by omega) h3585 hp
  by_cases h3841 : t < 4097
  · exact row_of_check check_163_3841 (by omega) h3841 hp
  by_cases h4097 : t < 4353
  · exact row_of_check check_163_4097 (by omega) h4097 hp
  by_cases h4353 : t < 4609
  · exact row_of_check check_163_4353 (by omega) h4353 hp
  by_cases h4609 : t < 4865
  · exact row_of_check check_163_4609 (by omega) h4609 hp
  by_cases h4865 : t < 5121
  · exact row_of_check check_163_4865 (by omega) h4865 hp
  by_cases h5121 : t < 5377
  · exact row_of_check check_163_5121 (by omega) h5121 hp
  by_cases h5377 : t < 5633
  · exact row_of_check check_163_5377 (by omega) h5377 hp
  by_cases h5633 : t < 5889
  · exact row_of_check check_163_5633 (by omega) h5633 hp
  by_cases h5889 : t < 6145
  · exact row_of_check check_163_5889 (by omega) h5889 hp
  by_cases h6145 : t < 6401
  · exact row_of_check check_163_6145 (by omega) h6145 hp
  exact row_of_check check_163_6401 (by omega) (by omega) hp

private theorem check_171_1 : rowCheck 171 1 256 = true := by
  decide +kernel

private theorem check_171_257 : rowCheck 171 257 256 = true := by
  decide +kernel

private theorem check_171_513 : rowCheck 171 513 256 = true := by
  decide +kernel

private theorem check_171_769 : rowCheck 171 769 256 = true := by
  decide +kernel

private theorem check_171_1025 : rowCheck 171 1025 256 = true := by
  decide +kernel

private theorem check_171_1281 : rowCheck 171 1281 256 = true := by
  decide +kernel

private theorem check_171_1537 : rowCheck 171 1537 256 = true := by
  decide +kernel

private theorem check_171_1793 : rowCheck 171 1793 256 = true := by
  decide +kernel

private theorem check_171_2049 : rowCheck 171 2049 256 = true := by
  decide +kernel

private theorem check_171_2305 : rowCheck 171 2305 256 = true := by
  decide +kernel

private theorem check_171_2561 : rowCheck 171 2561 256 = true := by
  decide +kernel

private theorem check_171_2817 : rowCheck 171 2817 256 = true := by
  decide +kernel

private theorem check_171_3073 : rowCheck 171 3073 256 = true := by
  decide +kernel

private theorem check_171_3329 : rowCheck 171 3329 256 = true := by
  decide +kernel

private theorem check_171_3585 : rowCheck 171 3585 256 = true := by
  decide +kernel

private theorem check_171_3841 : rowCheck 171 3841 256 = true := by
  decide +kernel

private theorem check_171_4097 : rowCheck 171 4097 256 = true := by
  decide +kernel

private theorem check_171_4353 : rowCheck 171 4353 256 = true := by
  decide +kernel

private theorem check_171_4609 : rowCheck 171 4609 256 = true := by
  decide +kernel

private theorem check_171_4865 : rowCheck 171 4865 256 = true := by
  decide +kernel

private theorem check_171_5121 : rowCheck 171 5121 256 = true := by
  decide +kernel

private theorem check_171_5377 : rowCheck 171 5377 256 = true := by
  decide +kernel

private theorem check_171_5633 : rowCheck 171 5633 256 = true := by
  decide +kernel

private theorem check_171_5889 : rowCheck 171 5889 251 = true := by
  decide +kernel

private theorem table_171 (t : ℕ) (ht : 0 < t) (hb : t ≤ 6139)
    (hp : modularPower 2 (1 + 2 * 171 * t) 21 171 = 1 + 2 * 171 * t - 1) :
    (171, 1 + 2 * 171 * t) ∈ orderPairs := by
  by_cases h1 : t < 257
  · exact row_of_check check_171_1 (by omega) h1 hp
  by_cases h257 : t < 513
  · exact row_of_check check_171_257 (by omega) h257 hp
  by_cases h513 : t < 769
  · exact row_of_check check_171_513 (by omega) h513 hp
  by_cases h769 : t < 1025
  · exact row_of_check check_171_769 (by omega) h769 hp
  by_cases h1025 : t < 1281
  · exact row_of_check check_171_1025 (by omega) h1025 hp
  by_cases h1281 : t < 1537
  · exact row_of_check check_171_1281 (by omega) h1281 hp
  by_cases h1537 : t < 1793
  · exact row_of_check check_171_1537 (by omega) h1537 hp
  by_cases h1793 : t < 2049
  · exact row_of_check check_171_1793 (by omega) h1793 hp
  by_cases h2049 : t < 2305
  · exact row_of_check check_171_2049 (by omega) h2049 hp
  by_cases h2305 : t < 2561
  · exact row_of_check check_171_2305 (by omega) h2305 hp
  by_cases h2561 : t < 2817
  · exact row_of_check check_171_2561 (by omega) h2561 hp
  by_cases h2817 : t < 3073
  · exact row_of_check check_171_2817 (by omega) h2817 hp
  by_cases h3073 : t < 3329
  · exact row_of_check check_171_3073 (by omega) h3073 hp
  by_cases h3329 : t < 3585
  · exact row_of_check check_171_3329 (by omega) h3329 hp
  by_cases h3585 : t < 3841
  · exact row_of_check check_171_3585 (by omega) h3585 hp
  by_cases h3841 : t < 4097
  · exact row_of_check check_171_3841 (by omega) h3841 hp
  by_cases h4097 : t < 4353
  · exact row_of_check check_171_4097 (by omega) h4097 hp
  by_cases h4353 : t < 4609
  · exact row_of_check check_171_4353 (by omega) h4353 hp
  by_cases h4609 : t < 4865
  · exact row_of_check check_171_4609 (by omega) h4609 hp
  by_cases h4865 : t < 5121
  · exact row_of_check check_171_4865 (by omega) h4865 hp
  by_cases h5121 : t < 5377
  · exact row_of_check check_171_5121 (by omega) h5121 hp
  by_cases h5377 : t < 5633
  · exact row_of_check check_171_5377 (by omega) h5377 hp
  by_cases h5633 : t < 5889
  · exact row_of_check check_171_5633 (by omega) h5633 hp
  exact row_of_check check_171_5889 (by omega) (by omega) hp

private theorem check_243_1 : rowCheck 243 1 256 = true := by
  decide +kernel

private theorem check_243_257 : rowCheck 243 257 256 = true := by
  decide +kernel

private theorem check_243_513 : rowCheck 243 513 256 = true := by
  decide +kernel

private theorem check_243_769 : rowCheck 243 769 256 = true := by
  decide +kernel

private theorem check_243_1025 : rowCheck 243 1025 256 = true := by
  decide +kernel

private theorem check_243_1281 : rowCheck 243 1281 256 = true := by
  decide +kernel

private theorem check_243_1537 : rowCheck 243 1537 256 = true := by
  decide +kernel

private theorem check_243_1793 : rowCheck 243 1793 256 = true := by
  decide +kernel

private theorem check_243_2049 : rowCheck 243 2049 256 = true := by
  decide +kernel

private theorem check_243_2305 : rowCheck 243 2305 256 = true := by
  decide +kernel

private theorem check_243_2561 : rowCheck 243 2561 256 = true := by
  decide +kernel

private theorem check_243_2817 : rowCheck 243 2817 256 = true := by
  decide +kernel

private theorem check_243_3073 : rowCheck 243 3073 256 = true := by
  decide +kernel

private theorem check_243_3329 : rowCheck 243 3329 256 = true := by
  decide +kernel

private theorem check_243_3585 : rowCheck 243 3585 256 = true := by
  decide +kernel

private theorem check_243_3841 : rowCheck 243 3841 256 = true := by
  decide +kernel

private theorem check_243_4097 : rowCheck 243 4097 224 = true := by
  decide +kernel

private theorem table_243 (t : ℕ) (ht : 0 < t) (hb : t ≤ 4320)
    (hp : modularPower 2 (1 + 2 * 243 * t) 21 243 = 1 + 2 * 243 * t - 1) :
    (243, 1 + 2 * 243 * t) ∈ orderPairs := by
  by_cases h1 : t < 257
  · exact row_of_check check_243_1 (by omega) h1 hp
  by_cases h257 : t < 513
  · exact row_of_check check_243_257 (by omega) h257 hp
  by_cases h513 : t < 769
  · exact row_of_check check_243_513 (by omega) h513 hp
  by_cases h769 : t < 1025
  · exact row_of_check check_243_769 (by omega) h769 hp
  by_cases h1025 : t < 1281
  · exact row_of_check check_243_1025 (by omega) h1025 hp
  by_cases h1281 : t < 1537
  · exact row_of_check check_243_1281 (by omega) h1281 hp
  by_cases h1537 : t < 1793
  · exact row_of_check check_243_1537 (by omega) h1537 hp
  by_cases h1793 : t < 2049
  · exact row_of_check check_243_1793 (by omega) h1793 hp
  by_cases h2049 : t < 2305
  · exact row_of_check check_243_2049 (by omega) h2049 hp
  by_cases h2305 : t < 2561
  · exact row_of_check check_243_2305 (by omega) h2305 hp
  by_cases h2561 : t < 2817
  · exact row_of_check check_243_2561 (by omega) h2561 hp
  by_cases h2817 : t < 3073
  · exact row_of_check check_243_2817 (by omega) h2817 hp
  by_cases h3073 : t < 3329
  · exact row_of_check check_243_3073 (by omega) h3073 hp
  by_cases h3329 : t < 3585
  · exact row_of_check check_243_3329 (by omega) h3329 hp
  by_cases h3585 : t < 3841
  · exact row_of_check check_243_3585 (by omega) h3585 hp
  by_cases h3841 : t < 4097
  · exact row_of_check check_243_3841 (by omega) h3841 hp
  exact row_of_check check_243_4097 (by omega) (by omega) hp

private theorem check_361_1 : rowCheck 361 1 256 = true := by
  decide +kernel

private theorem check_361_257 : rowCheck 361 257 256 = true := by
  decide +kernel

private theorem check_361_513 : rowCheck 361 513 256 = true := by
  decide +kernel

private theorem check_361_769 : rowCheck 361 769 256 = true := by
  decide +kernel

private theorem check_361_1025 : rowCheck 361 1025 256 = true := by
  decide +kernel

private theorem check_361_1281 : rowCheck 361 1281 256 = true := by
  decide +kernel

private theorem check_361_1537 : rowCheck 361 1537 256 = true := by
  decide +kernel

private theorem check_361_1793 : rowCheck 361 1793 256 = true := by
  decide +kernel

private theorem check_361_2049 : rowCheck 361 2049 256 = true := by
  decide +kernel

private theorem check_361_2305 : rowCheck 361 2305 256 = true := by
  decide +kernel

private theorem check_361_2561 : rowCheck 361 2561 256 = true := by
  decide +kernel

private theorem check_361_2817 : rowCheck 361 2817 92 = true := by
  decide +kernel

private theorem table_361 (t : ℕ) (ht : 0 < t) (hb : t ≤ 2908)
    (hp : modularPower 2 (1 + 2 * 361 * t) 21 361 = 1 + 2 * 361 * t - 1) :
    (361, 1 + 2 * 361 * t) ∈ orderPairs := by
  by_cases h1 : t < 257
  · exact row_of_check check_361_1 (by omega) h1 hp
  by_cases h257 : t < 513
  · exact row_of_check check_361_257 (by omega) h257 hp
  by_cases h513 : t < 769
  · exact row_of_check check_361_513 (by omega) h513 hp
  by_cases h769 : t < 1025
  · exact row_of_check check_361_769 (by omega) h769 hp
  by_cases h1025 : t < 1281
  · exact row_of_check check_361_1025 (by omega) h1025 hp
  by_cases h1281 : t < 1537
  · exact row_of_check check_361_1281 (by omega) h1281 hp
  by_cases h1537 : t < 1793
  · exact row_of_check check_361_1537 (by omega) h1537 hp
  by_cases h1793 : t < 2049
  · exact row_of_check check_361_1793 (by omega) h1793 hp
  by_cases h2049 : t < 2305
  · exact row_of_check check_361_2049 (by omega) h2049 hp
  by_cases h2305 : t < 2561
  · exact row_of_check check_361_2305 (by omega) h2305 hp
  by_cases h2561 : t < 2817
  · exact row_of_check check_361_2561 (by omega) h2561 hp
  exact row_of_check check_361_2817 (by omega) (by omega) hp

private theorem check_489_1 : rowCheck 489 1 256 = true := by
  decide +kernel

private theorem check_489_257 : rowCheck 489 257 256 = true := by
  decide +kernel

private theorem check_489_513 : rowCheck 489 513 256 = true := by
  decide +kernel

private theorem check_489_769 : rowCheck 489 769 256 = true := by
  decide +kernel

private theorem check_489_1025 : rowCheck 489 1025 256 = true := by
  decide +kernel

private theorem check_489_1281 : rowCheck 489 1281 256 = true := by
  decide +kernel

private theorem check_489_1537 : rowCheck 489 1537 256 = true := by
  decide +kernel

private theorem check_489_1793 : rowCheck 489 1793 256 = true := by
  decide +kernel

private theorem check_489_2049 : rowCheck 489 2049 98 = true := by
  decide +kernel

private theorem table_489 (t : ℕ) (ht : 0 < t) (hb : t ≤ 2146)
    (hp : modularPower 2 (1 + 2 * 489 * t) 21 489 = 1 + 2 * 489 * t - 1) :
    (489, 1 + 2 * 489 * t) ∈ orderPairs := by
  by_cases h1 : t < 257
  · exact row_of_check check_489_1 (by omega) h1 hp
  by_cases h257 : t < 513
  · exact row_of_check check_489_257 (by omega) h257 hp
  by_cases h513 : t < 769
  · exact row_of_check check_489_513 (by omega) h513 hp
  by_cases h769 : t < 1025
  · exact row_of_check check_489_769 (by omega) h769 hp
  by_cases h1025 : t < 1281
  · exact row_of_check check_489_1025 (by omega) h1025 hp
  by_cases h1281 : t < 1537
  · exact row_of_check check_489_1281 (by omega) h1281 hp
  by_cases h1537 : t < 1793
  · exact row_of_check check_489_1537 (by omega) h1537 hp
  by_cases h1793 : t < 2049
  · exact row_of_check check_489_1793 (by omega) h1793 hp
  exact row_of_check check_489_2049 (by omega) (by omega) hp

private theorem check_513_1 : rowCheck 513 1 256 = true := by
  decide +kernel

private theorem check_513_257 : rowCheck 513 257 256 = true := by
  decide +kernel

private theorem check_513_513 : rowCheck 513 513 256 = true := by
  decide +kernel

private theorem check_513_769 : rowCheck 513 769 256 = true := by
  decide +kernel

private theorem check_513_1025 : rowCheck 513 1025 256 = true := by
  decide +kernel

private theorem check_513_1281 : rowCheck 513 1281 256 = true := by
  decide +kernel

private theorem check_513_1537 : rowCheck 513 1537 256 = true := by
  decide +kernel

private theorem check_513_1793 : rowCheck 513 1793 254 = true := by
  decide +kernel

private theorem table_513 (t : ℕ) (ht : 0 < t) (hb : t ≤ 2046)
    (hp : modularPower 2 (1 + 2 * 513 * t) 21 513 = 1 + 2 * 513 * t - 1) :
    (513, 1 + 2 * 513 * t) ∈ orderPairs := by
  by_cases h1 : t < 257
  · exact row_of_check check_513_1 (by omega) h1 hp
  by_cases h257 : t < 513
  · exact row_of_check check_513_257 (by omega) h257 hp
  by_cases h513 : t < 769
  · exact row_of_check check_513_513 (by omega) h513 hp
  by_cases h769 : t < 1025
  · exact row_of_check check_513_769 (by omega) h769 hp
  by_cases h1025 : t < 1281
  · exact row_of_check check_513_1025 (by omega) h1025 hp
  by_cases h1281 : t < 1537
  · exact row_of_check check_513_1281 (by omega) h1281 hp
  by_cases h1537 : t < 1793
  · exact row_of_check check_513_1537 (by omega) h1537 hp
  exact row_of_check check_513_1793 (by omega) (by omega) hp

private theorem check_571_1 : rowCheck 571 1 256 = true := by
  decide +kernel

private theorem check_571_257 : rowCheck 571 257 256 = true := by
  decide +kernel

private theorem check_571_513 : rowCheck 571 513 256 = true := by
  decide +kernel

private theorem check_571_769 : rowCheck 571 769 256 = true := by
  decide +kernel

private theorem check_571_1025 : rowCheck 571 1025 256 = true := by
  decide +kernel

private theorem check_571_1281 : rowCheck 571 1281 256 = true := by
  decide +kernel

private theorem check_571_1537 : rowCheck 571 1537 256 = true := by
  decide +kernel

private theorem check_571_1793 : rowCheck 571 1793 46 = true := by
  decide +kernel

private theorem table_571 (t : ℕ) (ht : 0 < t) (hb : t ≤ 1838)
    (hp : modularPower 2 (1 + 2 * 571 * t) 21 571 = 1 + 2 * 571 * t - 1) :
    (571, 1 + 2 * 571 * t) ∈ orderPairs := by
  by_cases h1 : t < 257
  · exact row_of_check check_571_1 (by omega) h1 hp
  by_cases h257 : t < 513
  · exact row_of_check check_571_257 (by omega) h257 hp
  by_cases h513 : t < 769
  · exact row_of_check check_571_513 (by omega) h513 hp
  by_cases h769 : t < 1025
  · exact row_of_check check_571_769 (by omega) h769 hp
  by_cases h1025 : t < 1281
  · exact row_of_check check_571_1025 (by omega) h1025 hp
  by_cases h1281 : t < 1537
  · exact row_of_check check_571_1281 (by omega) h1281 hp
  by_cases h1537 : t < 1793
  · exact row_of_check check_571_1537 (by omega) h1537 hp
  exact row_of_check check_571_1793 (by omega) (by omega) hp

private theorem check_729_1 : rowCheck 729 1 256 = true := by
  decide +kernel

private theorem check_729_257 : rowCheck 729 257 256 = true := by
  decide +kernel

private theorem check_729_513 : rowCheck 729 513 256 = true := by
  decide +kernel

private theorem check_729_769 : rowCheck 729 769 256 = true := by
  decide +kernel

private theorem check_729_1025 : rowCheck 729 1025 256 = true := by
  decide +kernel

private theorem check_729_1281 : rowCheck 729 1281 160 = true := by
  decide +kernel

private theorem table_729 (t : ℕ) (ht : 0 < t) (hb : t ≤ 1440)
    (hp : modularPower 2 (1 + 2 * 729 * t) 21 729 = 1 + 2 * 729 * t - 1) :
    (729, 1 + 2 * 729 * t) ∈ orderPairs := by
  by_cases h1 : t < 257
  · exact row_of_check check_729_1 (by omega) h1 hp
  by_cases h257 : t < 513
  · exact row_of_check check_729_257 (by omega) h257 hp
  by_cases h513 : t < 769
  · exact row_of_check check_729_513 (by omega) h513 hp
  by_cases h769 : t < 1025
  · exact row_of_check check_729_769 (by omega) h769 hp
  by_cases h1025 : t < 1281
  · exact row_of_check check_729_1025 (by omega) h1025 hp
  exact row_of_check check_729_1281 (by omega) (by omega) hp

private theorem check_1083_1 : rowCheck 1083 1 256 = true := by
  decide +kernel

private theorem check_1083_257 : rowCheck 1083 257 256 = true := by
  decide +kernel

private theorem check_1083_513 : rowCheck 1083 513 256 = true := by
  decide +kernel

private theorem check_1083_769 : rowCheck 1083 769 201 = true := by
  decide +kernel

private theorem table_1083 (t : ℕ) (ht : 0 < t) (hb : t ≤ 969)
    (hp : modularPower 2 (1 + 2 * 1083 * t) 21 1083 = 1 + 2 * 1083 * t - 1) :
    (1083, 1 + 2 * 1083 * t) ∈ orderPairs := by
  by_cases h1 : t < 257
  · exact row_of_check check_1083_1 (by omega) h1 hp
  by_cases h257 : t < 513
  · exact row_of_check check_1083_257 (by omega) h257 hp
  by_cases h513 : t < 769
  · exact row_of_check check_1083_513 (by omega) h513 hp
  exact row_of_check check_1083_769 (by omega) (by omega) hp

private theorem check_1459_1 : rowCheck 1459 1 256 = true := by
  decide +kernel

private theorem check_1459_257 : rowCheck 1459 257 256 = true := by
  decide +kernel

private theorem check_1459_513 : rowCheck 1459 513 207 = true := by
  decide +kernel

private theorem table_1459 (t : ℕ) (ht : 0 < t) (hb : t ≤ 719)
    (hp : modularPower 2 (1 + 2 * 1459 * t) 21 1459 = 1 + 2 * 1459 * t - 1) :
    (1459, 1 + 2 * 1459 * t) ∈ orderPairs := by
  by_cases h1 : t < 257
  · exact row_of_check check_1459_1 (by omega) h1 hp
  by_cases h257 : t < 513
  · exact row_of_check check_1459_257 (by omega) h257 hp
  exact row_of_check check_1459_513 (by omega) (by omega) hp

private theorem check_1467_1 : rowCheck 1467 1 256 = true := by
  decide +kernel

private theorem check_1467_257 : rowCheck 1467 257 256 = true := by
  decide +kernel

private theorem check_1467_513 : rowCheck 1467 513 203 = true := by
  decide +kernel

private theorem table_1467 (t : ℕ) (ht : 0 < t) (hb : t ≤ 715)
    (hp : modularPower 2 (1 + 2 * 1467 * t) 21 1467 = 1 + 2 * 1467 * t - 1) :
    (1467, 1 + 2 * 1467 * t) ∈ orderPairs := by
  by_cases h1 : t < 257
  · exact row_of_check check_1467_1 (by omega) h1 hp
  by_cases h257 : t < 513
  · exact row_of_check check_1467_257 (by omega) h257 hp
  exact row_of_check check_1467_513 (by omega) (by omega) hp

private theorem check_1539_1 : rowCheck 1539 1 256 = true := by
  decide +kernel

private theorem check_1539_257 : rowCheck 1539 257 256 = true := by
  decide +kernel

private theorem check_1539_513 : rowCheck 1539 513 170 = true := by
  decide +kernel

private theorem table_1539 (t : ℕ) (ht : 0 < t) (hb : t ≤ 682)
    (hp : modularPower 2 (1 + 2 * 1539 * t) 21 1539 = 1 + 2 * 1539 * t - 1) :
    (1539, 1 + 2 * 1539 * t) ∈ orderPairs := by
  by_cases h1 : t < 257
  · exact row_of_check check_1539_1 (by omega) h1 hp
  by_cases h257 : t < 513
  · exact row_of_check check_1539_257 (by omega) h257 hp
  exact row_of_check check_1539_513 (by omega) (by omega) hp

private theorem check_1713_1 : rowCheck 1713 1 256 = true := by
  decide +kernel

private theorem check_1713_257 : rowCheck 1713 257 256 = true := by
  decide +kernel

private theorem check_1713_513 : rowCheck 1713 513 100 = true := by
  decide +kernel

private theorem table_1713 (t : ℕ) (ht : 0 < t) (hb : t ≤ 612)
    (hp : modularPower 2 (1 + 2 * 1713 * t) 21 1713 = 1 + 2 * 1713 * t - 1) :
    (1713, 1 + 2 * 1713 * t) ∈ orderPairs := by
  by_cases h1 : t < 257
  · exact row_of_check check_1713_1 (by omega) h1 hp
  by_cases h257 : t < 513
  · exact row_of_check check_1713_257 (by omega) h257 hp
  exact row_of_check check_1713_513 (by omega) (by omega) hp

private theorem check_2187_1 : rowCheck 2187 1 256 = true := by
  decide +kernel

private theorem check_2187_257 : rowCheck 2187 257 224 = true := by
  decide +kernel

private theorem table_2187 (t : ℕ) (ht : 0 < t) (hb : t ≤ 480)
    (hp : modularPower 2 (1 + 2 * 2187 * t) 21 2187 = 1 + 2 * 2187 * t - 1) :
    (2187, 1 + 2 * 2187 * t) ∈ orderPairs := by
  by_cases h1 : t < 257
  · exact row_of_check check_2187_1 (by omega) h1 hp
  exact row_of_check check_2187_257 (by omega) (by omega) hp

private theorem check_3097_1 : rowCheck 3097 1 256 = true := by
  decide +kernel

private theorem check_3097_257 : rowCheck 3097 257 82 = true := by
  decide +kernel

private theorem table_3097 (t : ℕ) (ht : 0 < t) (hb : t ≤ 338)
    (hp : modularPower 2 (1 + 2 * 3097 * t) 21 3097 = 1 + 2 * 3097 * t - 1) :
    (3097, 1 + 2 * 3097 * t) ∈ orderPairs := by
  by_cases h1 : t < 257
  · exact row_of_check check_3097_1 (by omega) h1 hp
  exact row_of_check check_3097_257 (by omega) (by omega) hp

private theorem check_3249_1 : rowCheck 3249 1 256 = true := by
  decide +kernel

private theorem check_3249_257 : rowCheck 3249 257 67 = true := by
  decide +kernel

private theorem table_3249 (t : ℕ) (ht : 0 < t) (hb : t ≤ 323)
    (hp : modularPower 2 (1 + 2 * 3249 * t) 21 3249 = 1 + 2 * 3249 * t - 1) :
    (3249, 1 + 2 * 3249 * t) ∈ orderPairs := by
  by_cases h1 : t < 257
  · exact row_of_check check_3249_1 (by omega) h1 hp
  exact row_of_check check_3249_257 (by omega) (by omega) hp

private theorem check_4377_1 : rowCheck 4377 1 239 = true := by
  decide +kernel

private theorem table_4377 (t : ℕ) (ht : 0 < t) (hb : t ≤ 239)
    (hp : modularPower 2 (1 + 2 * 4377 * t) 21 4377 = 1 + 2 * 4377 * t - 1) :
    (4377, 1 + 2 * 4377 * t) ∈ orderPairs := by
  exact row_of_check check_4377_1 (by omega) (by omega) hp

private theorem check_4401_1 : rowCheck 4401 1 238 = true := by
  decide +kernel

private theorem table_4401 (t : ℕ) (ht : 0 < t) (hb : t ≤ 238)
    (hp : modularPower 2 (1 + 2 * 4401 * t) 21 4401 = 1 + 2 * 4401 * t - 1) :
    (4401, 1 + 2 * 4401 * t) ∈ orderPairs := by
  exact row_of_check check_4401_1 (by omega) (by omega) hp

private theorem check_4617_1 : rowCheck 4617 1 227 = true := by
  decide +kernel

private theorem table_4617 (t : ℕ) (ht : 0 < t) (hb : t ≤ 227)
    (hp : modularPower 2 (1 + 2 * 4617 * t) 21 4617 = 1 + 2 * 4617 * t - 1) :
    (4617, 1 + 2 * 4617 * t) ∈ orderPairs := by
  exact row_of_check check_4617_1 (by omega) (by omega) hp

private theorem check_5139_1 : rowCheck 5139 1 204 = true := by
  decide +kernel

private theorem table_5139 (t : ℕ) (ht : 0 < t) (hb : t ≤ 204)
    (hp : modularPower 2 (1 + 2 * 5139 * t) 21 5139 = 1 + 2 * 5139 * t - 1) :
    (5139, 1 + 2 * 5139 * t) ∈ orderPairs := by
  exact row_of_check check_5139_1 (by omega) (by omega) hp

private theorem check_6561_1 : rowCheck 6561 1 160 = true := by
  decide +kernel

private theorem table_6561 (t : ℕ) (ht : 0 < t) (hb : t ≤ 160)
    (hp : modularPower 2 (1 + 2 * 6561 * t) 21 6561 = 1 + 2 * 6561 * t - 1) :
    (6561, 1 + 2 * 6561 * t) ∈ orderPairs := by
  exact row_of_check check_6561_1 (by omega) (by omega) hp

private theorem check_6859_1 : rowCheck 6859 1 153 = true := by
  decide +kernel

private theorem table_6859 (t : ℕ) (ht : 0 < t) (hb : t ≤ 153)
    (hp : modularPower 2 (1 + 2 * 6859 * t) 21 6859 = 1 + 2 * 6859 * t - 1) :
    (6859, 1 + 2 * 6859 * t) ∈ orderPairs := by
  exact row_of_check check_6859_1 (by omega) (by omega) hp

private theorem check_8803_1 : rowCheck 8803 1 119 = true := by
  decide +kernel

private theorem table_8803 (t : ℕ) (ht : 0 < t) (hb : t ≤ 119)
    (hp : modularPower 2 (1 + 2 * 8803 * t) 21 8803 = 1 + 2 * 8803 * t - 1) :
    (8803, 1 + 2 * 8803 * t) ∈ orderPairs := by
  exact row_of_check check_8803_1 (by omega) (by omega) hp

private theorem check_9137_1 : rowCheck 9137 1 114 = true := by
  decide +kernel

private theorem table_9137 (t : ℕ) (ht : 0 < t) (hb : t ≤ 114)
    (hp : modularPower 2 (1 + 2 * 9137 * t) 21 9137 = 1 + 2 * 9137 * t - 1) :
    (9137, 1 + 2 * 9137 * t) ∈ orderPairs := by
  exact row_of_check check_9137_1 (by omega) (by omega) hp

private theorem check_9291_1 : rowCheck 9291 1 112 = true := by
  decide +kernel

private theorem table_9291 (t : ℕ) (ht : 0 < t) (hb : t ≤ 112)
    (hp : modularPower 2 (1 + 2 * 9291 * t) 21 9291 = 1 + 2 * 9291 * t - 1) :
    (9291, 1 + 2 * 9291 * t) ∈ orderPairs := by
  exact row_of_check check_9291_1 (by omega) (by omega) hp

private theorem check_9747_1 : rowCheck 9747 1 107 = true := by
  decide +kernel

private theorem table_9747 (t : ℕ) (ht : 0 < t) (hb : t ≤ 107)
    (hp : modularPower 2 (1 + 2 * 9747 * t) 21 9747 = 1 + 2 * 9747 * t - 1) :
    (9747, 1 + 2 * 9747 * t) ∈ orderPairs := by
  exact row_of_check check_9747_1 (by omega) (by omega) hp

private theorem check_10849_1 : rowCheck 10849 1 96 = true := by
  decide +kernel

private theorem table_10849 (t : ℕ) (ht : 0 < t) (hb : t ≤ 96)
    (hp : modularPower 2 (1 + 2 * 10849 * t) 21 10849 = 1 + 2 * 10849 * t - 1) :
    (10849, 1 + 2 * 10849 * t) ∈ orderPairs := by
  exact row_of_check check_10849_1 (by omega) (by omega) hp

private theorem check_13131_1 : rowCheck 13131 1 79 = true := by
  decide +kernel

private theorem table_13131 (t : ℕ) (ht : 0 < t) (hb : t ≤ 79)
    (hp : modularPower 2 (1 + 2 * 13131 * t) 21 13131 = 1 + 2 * 13131 * t - 1) :
    (13131, 1 + 2 * 13131 * t) ∈ orderPairs := by
  exact row_of_check check_13131_1 (by omega) (by omega) hp

private theorem check_13203_1 : rowCheck 13203 1 79 = true := by
  decide +kernel

private theorem table_13203 (t : ℕ) (ht : 0 < t) (hb : t ≤ 79)
    (hp : modularPower 2 (1 + 2 * 13203 * t) 21 13203 = 1 + 2 * 13203 * t - 1) :
    (13203, 1 + 2 * 13203 * t) ∈ orderPairs := by
  exact row_of_check check_13203_1 (by omega) (by omega) hp

private theorem check_13851_1 : rowCheck 13851 1 75 = true := by
  decide +kernel

private theorem table_13851 (t : ℕ) (ht : 0 < t) (hb : t ≤ 75)
    (hp : modularPower 2 (1 + 2 * 13851 * t) 21 13851 = 1 + 2 * 13851 * t - 1) :
    (13851, 1 + 2 * 13851 * t) ∈ orderPairs := by
  exact row_of_check check_13851_1 (by omega) (by omega) hp

private theorem check_15417_1 : rowCheck 15417 1 68 = true := by
  decide +kernel

private theorem table_15417 (t : ℕ) (ht : 0 < t) (hb : t ≤ 68)
    (hp : modularPower 2 (1 + 2 * 15417 * t) 21 15417 = 1 + 2 * 15417 * t - 1) :
    (15417, 1 + 2 * 15417 * t) ∈ orderPairs := by
  exact row_of_check check_15417_1 (by omega) (by omega) hp

private theorem check_17497_1 : rowCheck 17497 1 60 = true := by
  decide +kernel

private theorem table_17497 (t : ℕ) (ht : 0 < t) (hb : t ≤ 60)
    (hp : modularPower 2 (1 + 2 * 17497 * t) 21 17497 = 1 + 2 * 17497 * t - 1) :
    (17497, 1 + 2 * 17497 * t) ∈ orderPairs := by
  exact row_of_check check_17497_1 (by omega) (by omega) hp

private theorem check_19683_1 : rowCheck 19683 1 53 = true := by
  decide +kernel

private theorem table_19683 (t : ℕ) (ht : 0 < t) (hb : t ≤ 53)
    (hp : modularPower 2 (1 + 2 * 19683 * t) 21 19683 = 1 + 2 * 19683 * t - 1) :
    (19683, 1 + 2 * 19683 * t) ∈ orderPairs := by
  exact row_of_check check_19683_1 (by omega) (by omega) hp

private theorem check_20577_1 : rowCheck 20577 1 51 = true := by
  decide +kernel

private theorem table_20577 (t : ℕ) (ht : 0 < t) (hb : t ≤ 51)
    (hp : modularPower 2 (1 + 2 * 20577 * t) 21 20577 = 1 + 2 * 20577 * t - 1) :
    (20577, 1 + 2 * 20577 * t) ∈ orderPairs := by
  exact row_of_check check_20577_1 (by omega) (by omega) hp

private theorem check_26409_1 : rowCheck 26409 1 39 = true := by
  decide +kernel

private theorem table_26409 (t : ℕ) (ht : 0 < t) (hb : t ≤ 39)
    (hp : modularPower 2 (1 + 2 * 26409 * t) 21 26409 = 1 + 2 * 26409 * t - 1) :
    (26409, 1 + 2 * 26409 * t) ∈ orderPairs := by
  exact row_of_check check_26409_1 (by omega) (by omega) hp

private theorem check_26569_1 : rowCheck 26569 1 39 = true := by
  decide +kernel

private theorem table_26569 (t : ℕ) (ht : 0 < t) (hb : t ≤ 39)
    (hp : modularPower 2 (1 + 2 * 26569 * t) 21 26569 = 1 + 2 * 26569 * t - 1) :
    (26569, 1 + 2 * 26569 * t) ∈ orderPairs := by
  exact row_of_check check_26569_1 (by omega) (by omega) hp

private theorem check_27411_1 : rowCheck 27411 1 38 = true := by
  decide +kernel

private theorem table_27411 (t : ℕ) (ht : 0 < t) (hb : t ≤ 38)
    (hp : modularPower 2 (1 + 2 * 27411 * t) 21 27411 = 1 + 2 * 27411 * t - 1) :
    (27411, 1 + 2 * 27411 * t) ∈ orderPairs := by
  exact row_of_check check_27411_1 (by omega) (by omega) hp

private theorem check_27721_1 : rowCheck 27721 1 37 = true := by
  decide +kernel

private theorem table_27721 (t : ℕ) (ht : 0 < t) (hb : t ≤ 37)
    (hp : modularPower 2 (1 + 2 * 27721 * t) 21 27721 = 1 + 2 * 27721 * t - 1) :
    (27721, 1 + 2 * 27721 * t) ∈ orderPairs := by
  exact row_of_check check_27721_1 (by omega) (by omega) hp

private theorem check_27873_1 : rowCheck 27873 1 37 = true := by
  decide +kernel

private theorem table_27873 (t : ℕ) (ht : 0 < t) (hb : t ≤ 37)
    (hp : modularPower 2 (1 + 2 * 27873 * t) 21 27873 = 1 + 2 * 27873 * t - 1) :
    (27873, 1 + 2 * 27873 * t) ∈ orderPairs := by
  exact row_of_check check_27873_1 (by omega) (by omega) hp

private theorem check_29241_1 : rowCheck 29241 1 35 = true := by
  decide +kernel

private theorem table_29241 (t : ℕ) (ht : 0 < t) (hb : t ≤ 35)
    (hp : modularPower 2 (1 + 2 * 29241 * t) 21 29241 = 1 + 2 * 29241 * t - 1) :
    (29241, 1 + 2 * 29241 * t) ∈ orderPairs := by
  exact row_of_check check_29241_1 (by omega) (by omega) hp

private theorem check_32547_1 : rowCheck 32547 1 32 = true := by
  decide +kernel

private theorem table_32547 (t : ℕ) (ht : 0 < t) (hb : t ≤ 32)
    (hp : modularPower 2 (1 + 2 * 32547 * t) 21 32547 = 1 + 2 * 32547 * t - 1) :
    (32547, 1 + 2 * 32547 * t) ∈ orderPairs := by
  exact row_of_check check_32547_1 (by omega) (by omega) hp

private theorem check_39393_1 : rowCheck 39393 1 26 = true := by
  decide +kernel

private theorem table_39393 (t : ℕ) (ht : 0 < t) (hb : t ≤ 26)
    (hp : modularPower 2 (1 + 2 * 39393 * t) 21 39393 = 1 + 2 * 39393 * t - 1) :
    (39393, 1 + 2 * 39393 * t) ∈ orderPairs := by
  exact row_of_check check_39393_1 (by omega) (by omega) hp

private theorem check_39609_1 : rowCheck 39609 1 26 = true := by
  decide +kernel

private theorem table_39609 (t : ℕ) (ht : 0 < t) (hb : t ≤ 26)
    (hp : modularPower 2 (1 + 2 * 39609 * t) 21 39609 = 1 + 2 * 39609 * t - 1) :
    (39609, 1 + 2 * 39609 * t) ∈ orderPairs := by
  exact row_of_check check_39609_1 (by omega) (by omega) hp

private theorem check_41113_1 : rowCheck 41113 1 25 = true := by
  decide +kernel

private theorem table_41113 (t : ℕ) (ht : 0 < t) (hb : t ≤ 25)
    (hp : modularPower 2 (1 + 2 * 41113 * t) 21 41113 = 1 + 2 * 41113 * t - 1) :
    (41113, 1 + 2 * 41113 * t) ∈ orderPairs := by
  exact row_of_check check_41113_1 (by omega) (by omega) hp

private theorem check_41553_1 : rowCheck 41553 1 25 = true := by
  decide +kernel

private theorem table_41553 (t : ℕ) (ht : 0 < t) (hb : t ≤ 25)
    (hp : modularPower 2 (1 + 2 * 41553 * t) 21 41553 = 1 + 2 * 41553 * t - 1) :
    (41553, 1 + 2 * 41553 * t) ∈ orderPairs := by
  exact row_of_check check_41553_1 (by omega) (by omega) hp

private theorem check_46251_1 : rowCheck 46251 1 22 = true := by
  decide +kernel

private theorem table_46251 (t : ℕ) (ht : 0 < t) (hb : t ≤ 22)
    (hp : modularPower 2 (1 + 2 * 46251 * t) 21 46251 = 1 + 2 * 46251 * t - 1) :
    (46251, 1 + 2 * 46251 * t) ∈ orderPairs := by
  exact row_of_check check_46251_1 (by omega) (by omega) hp

private theorem check_52489_1 : rowCheck 52489 1 20 = true := by
  decide +kernel

private theorem table_52489 (t : ℕ) (ht : 0 < t) (hb : t ≤ 20)
    (hp : modularPower 2 (1 + 2 * 52489 * t) 21 52489 = 1 + 2 * 52489 * t - 1) :
    (52489, 1 + 2 * 52489 * t) ∈ orderPairs := by
  exact row_of_check check_52489_1 (by omega) (by omega) hp

private theorem check_52491_1 : rowCheck 52491 1 20 = true := by
  decide +kernel

private theorem table_52491 (t : ℕ) (ht : 0 < t) (hb : t ≤ 20)
    (hp : modularPower 2 (1 + 2 * 52491 * t) 21 52491 = 1 + 2 * 52491 * t - 1) :
    (52491, 1 + 2 * 52491 * t) ∈ orderPairs := by
  exact row_of_check check_52491_1 (by omega) (by omega) hp

private theorem check_58843_1 : rowCheck 58843 1 17 = true := by
  decide +kernel

private theorem table_58843 (t : ℕ) (ht : 0 < t) (hb : t ≤ 17)
    (hp : modularPower 2 (1 + 2 * 58843 * t) 21 58843 = 1 + 2 * 58843 * t - 1) :
    (58843, 1 + 2 * 58843 * t) ∈ orderPairs := by
  exact row_of_check check_58843_1 (by omega) (by omega) hp

private theorem check_59049_1 : rowCheck 59049 1 17 = true := by
  decide +kernel

private theorem table_59049 (t : ℕ) (ht : 0 < t) (hb : t ≤ 17)
    (hp : modularPower 2 (1 + 2 * 59049 * t) 21 59049 = 1 + 2 * 59049 * t - 1) :
    (59049, 1 + 2 * 59049 * t) ∈ orderPairs := by
  exact row_of_check check_59049_1 (by omega) (by omega) hp

private theorem check_61731_1 : rowCheck 61731 1 17 = true := by
  decide +kernel

private theorem table_61731 (t : ℕ) (ht : 0 < t) (hb : t ≤ 17)
    (hp : modularPower 2 (1 + 2 * 61731 * t) 21 61731 = 1 + 2 * 61731 * t - 1) :
    (61731, 1 + 2 * 61731 * t) ∈ orderPairs := by
  exact row_of_check check_61731_1 (by omega) (by omega) hp

private theorem check_78787_1 : rowCheck 78787 1 13 = true := by
  decide +kernel

private theorem table_78787 (t : ℕ) (ht : 0 < t) (hb : t ≤ 13)
    (hp : modularPower 2 (1 + 2 * 78787 * t) 21 78787 = 1 + 2 * 78787 * t - 1) :
    (78787, 1 + 2 * 78787 * t) ∈ orderPairs := by
  exact row_of_check check_78787_1 (by omega) (by omega) hp

private theorem check_79227_1 : rowCheck 79227 1 13 = true := by
  decide +kernel

private theorem table_79227 (t : ℕ) (ht : 0 < t) (hb : t ≤ 13)
    (hp : modularPower 2 (1 + 2 * 79227 * t) 21 79227 = 1 + 2 * 79227 * t - 1) :
    (79227, 1 + 2 * 79227 * t) ∈ orderPairs := by
  exact row_of_check check_79227_1 (by omega) (by omega) hp

private theorem check_79707_1 : rowCheck 79707 1 13 = true := by
  decide +kernel

private theorem table_79707 (t : ℕ) (ht : 0 < t) (hb : t ≤ 13)
    (hp : modularPower 2 (1 + 2 * 79707 * t) 21 79707 = 1 + 2 * 79707 * t - 1) :
    (79707, 1 + 2 * 79707 * t) ∈ orderPairs := by
  exact row_of_check check_79707_1 (by omega) (by omega) hp

private theorem check_82233_1 : rowCheck 82233 1 12 = true := by
  decide +kernel

private theorem table_82233 (t : ℕ) (ht : 0 < t) (hb : t ≤ 12)
    (hp : modularPower 2 (1 + 2 * 82233 * t) 21 82233 = 1 + 2 * 82233 * t - 1) :
    (82233, 1 + 2 * 82233 * t) ∈ orderPairs := by
  exact row_of_check check_82233_1 (by omega) (by omega) hp

private theorem check_83163_1 : rowCheck 83163 1 12 = true := by
  decide +kernel

private theorem table_83163 (t : ℕ) (ht : 0 < t) (hb : t ≤ 12)
    (hp : modularPower 2 (1 + 2 * 83163 * t) 21 83163 = 1 + 2 * 83163 * t - 1) :
    (83163, 1 + 2 * 83163 * t) ∈ orderPairs := by
  exact row_of_check check_83163_1 (by omega) (by omega) hp

private theorem check_83619_1 : rowCheck 83619 1 12 = true := by
  decide +kernel

private theorem table_83619 (t : ℕ) (ht : 0 < t) (hb : t ≤ 12)
    (hp : modularPower 2 (1 + 2 * 83619 * t) 21 83619 = 1 + 2 * 83619 * t - 1) :
    (83619, 1 + 2 * 83619 * t) ∈ orderPairs := by
  exact row_of_check check_83619_1 (by omega) (by omega) hp

private theorem check_87211_1 : rowCheck 87211 1 12 = true := by
  decide +kernel

private theorem table_87211 (t : ℕ) (ht : 0 < t) (hb : t ≤ 12)
    (hp : modularPower 2 (1 + 2 * 87211 * t) 21 87211 = 1 + 2 * 87211 * t - 1) :
    (87211, 1 + 2 * 87211 * t) ∈ orderPairs := by
  exact row_of_check check_87211_1 (by omega) (by omega) hp

private theorem check_87723_1 : rowCheck 87723 1 11 = true := by
  decide +kernel

private theorem table_87723 (t : ℕ) (ht : 0 < t) (hb : t ≤ 11)
    (hp : modularPower 2 (1 + 2 * 87723 * t) 21 87723 = 1 + 2 * 87723 * t - 1) :
    (87723, 1 + 2 * 87723 * t) ∈ orderPairs := by
  exact row_of_check check_87723_1 (by omega) (by omega) hp

private theorem check_93073_1 : rowCheck 93073 1 11 = true := by
  decide +kernel

private theorem table_93073 (t : ℕ) (ht : 0 < t) (hb : t ≤ 11)
    (hp : modularPower 2 (1 + 2 * 93073 * t) 21 93073 = 1 + 2 * 93073 * t - 1) :
    (93073, 1 + 2 * 93073 * t) ∈ orderPairs := by
  exact row_of_check check_93073_1 (by omega) (by omega) hp

private theorem check_97641_1 : rowCheck 97641 1 10 = true := by
  decide +kernel

private theorem table_97641 (t : ℕ) (ht : 0 < t) (hb : t ≤ 10)
    (hp : modularPower 2 (1 + 2 * 97641 * t) 21 97641 = 1 + 2 * 97641 * t - 1) :
    (97641, 1 + 2 * 97641 * t) ∈ orderPairs := by
  exact row_of_check check_97641_1 (by omega) (by omega) hp

private theorem check_118179_1 : rowCheck 118179 1 8 = true := by
  decide +kernel

private theorem table_118179 (t : ℕ) (ht : 0 < t) (hb : t ≤ 8)
    (hp : modularPower 2 (1 + 2 * 118179 * t) 21 118179 = 1 + 2 * 118179 * t - 1) :
    (118179, 1 + 2 * 118179 * t) ∈ orderPairs := by
  exact row_of_check check_118179_1 (by omega) (by omega) hp

private theorem check_118827_1 : rowCheck 118827 1 8 = true := by
  decide +kernel

private theorem table_118827 (t : ℕ) (ht : 0 < t) (hb : t ≤ 8)
    (hp : modularPower 2 (1 + 2 * 118827 * t) 21 118827 = 1 + 2 * 118827 * t - 1) :
    (118827, 1 + 2 * 118827 * t) ∈ orderPairs := by
  exact row_of_check check_118827_1 (by omega) (by omega) hp

private theorem check_123339_1 : rowCheck 123339 1 8 = true := by
  decide +kernel

private theorem table_123339 (t : ℕ) (ht : 0 < t) (hb : t ≤ 8)
    (hp : modularPower 2 (1 + 2 * 123339 * t) 21 123339 = 1 + 2 * 123339 * t - 1) :
    (123339, 1 + 2 * 123339 * t) ∈ orderPairs := by
  exact row_of_check check_123339_1 (by omega) (by omega) hp

private theorem check_124659_1 : rowCheck 124659 1 8 = true := by
  decide +kernel

private theorem table_124659 (t : ℕ) (ht : 0 < t) (hb : t ≤ 8)
    (hp : modularPower 2 (1 + 2 * 124659 * t) 21 124659 = 1 + 2 * 124659 * t - 1) :
    (124659, 1 + 2 * 124659 * t) ∈ orderPairs := by
  exact row_of_check check_124659_1 (by omega) (by omega) hp

private theorem check_130321_1 : rowCheck 130321 1 8 = true := by
  decide +kernel

private theorem table_130321 (t : ℕ) (ht : 0 < t) (hb : t ≤ 8)
    (hp : modularPower 2 (1 + 2 * 130321 * t) 21 130321 = 1 + 2 * 130321 * t - 1) :
    (130321, 1 + 2 * 130321 * t) ∈ orderPairs := by
  exact row_of_check check_130321_1 (by omega) (by omega) hp

private theorem check_135433_1 : rowCheck 135433 1 7 = true := by
  decide +kernel

private theorem table_135433 (t : ℕ) (ht : 0 < t) (hb : t ≤ 7)
    (hp : modularPower 2 (1 + 2 * 135433 * t) 21 135433 = 1 + 2 * 135433 * t - 1) :
    (135433, 1 + 2 * 135433 * t) ∈ orderPairs := by
  exact row_of_check check_135433_1 (by omega) (by omega) hp

private theorem check_138753_1 : rowCheck 138753 1 7 = true := by
  decide +kernel

private theorem table_138753 (t : ℕ) (ht : 0 < t) (hb : t ≤ 7)
    (hp : modularPower 2 (1 + 2 * 138753 * t) 21 138753 = 1 + 2 * 138753 * t - 1) :
    (138753, 1 + 2 * 138753 * t) ∈ orderPairs := by
  exact row_of_check check_138753_1 (by omega) (by omega) hp

private theorem check_139483_1 : rowCheck 139483 1 7 = true := by
  decide +kernel

private theorem table_139483 (t : ℕ) (ht : 0 < t) (hb : t ≤ 7)
    (hp : modularPower 2 (1 + 2 * 139483 * t) 21 139483 = 1 + 2 * 139483 * t - 1) :
    (139483, 1 + 2 * 139483 * t) ∈ orderPairs := by
  exact row_of_check check_139483_1 (by omega) (by omega) hp

private theorem check_144667_1 : rowCheck 144667 1 7 = true := by
  decide +kernel

private theorem table_144667 (t : ℕ) (ht : 0 < t) (hb : t ≤ 7)
    (hp : modularPower 2 (1 + 2 * 144667 * t) 21 144667 = 1 + 2 * 144667 * t - 1) :
    (144667, 1 + 2 * 144667 * t) ∈ orderPairs := by
  exact row_of_check check_144667_1 (by omega) (by omega) hp

private theorem check_157467_1 : rowCheck 157467 1 6 = true := by
  decide +kernel

private theorem table_157467 (t : ℕ) (ht : 0 < t) (hb : t ≤ 6)
    (hp : modularPower 2 (1 + 2 * 157467 * t) 21 157467 = 1 + 2 * 157467 * t - 1) :
    (157467, 1 + 2 * 157467 * t) ∈ orderPairs := by
  exact row_of_check check_157467_1 (by omega) (by omega) hp

private theorem check_157473_1 : rowCheck 157473 1 6 = true := by
  decide +kernel

private theorem table_157473 (t : ℕ) (ht : 0 < t) (hb : t ≤ 6)
    (hp : modularPower 2 (1 + 2 * 157473 * t) 21 157473 = 1 + 2 * 157473 * t - 1) :
    (157473, 1 + 2 * 157473 * t) ∈ orderPairs := by
  exact row_of_check check_157473_1 (by omega) (by omega) hp

private theorem check_164617_1 : rowCheck 164617 1 6 = true := by
  decide +kernel

private theorem table_164617 (t : ℕ) (ht : 0 < t) (hb : t ≤ 6)
    (hp : modularPower 2 (1 + 2 * 164617 * t) 21 164617 = 1 + 2 * 164617 * t - 1) :
    (164617, 1 + 2 * 164617 * t) ∈ orderPairs := by
  exact row_of_check check_164617_1 (by omega) (by omega) hp

private theorem check_167257_1 : rowCheck 167257 1 6 = true := by
  decide +kernel

private theorem table_167257 (t : ℕ) (ht : 0 < t) (hb : t ≤ 6)
    (hp : modularPower 2 (1 + 2 * 167257 * t) 21 167257 = 1 + 2 * 167257 * t - 1) :
    (167257, 1 + 2 * 167257 * t) ∈ orderPairs := by
  exact row_of_check check_167257_1 (by omega) (by omega) hp

private theorem check_173603_1 : rowCheck 173603 1 6 = true := by
  decide +kernel

private theorem table_173603 (t : ℕ) (ht : 0 < t) (hb : t ≤ 6)
    (hp : modularPower 2 (1 + 2 * 173603 * t) 21 173603 = 1 + 2 * 173603 * t - 1) :
    (173603, 1 + 2 * 173603 * t) ∈ orderPairs := by
  exact row_of_check check_173603_1 (by omega) (by omega) hp

private theorem check_174763_1 : rowCheck 174763 1 6 = true := by
  decide +kernel

private theorem table_174763 (t : ℕ) (ht : 0 < t) (hb : t ≤ 6)
    (hp : modularPower 2 (1 + 2 * 174763 * t) 21 174763 = 1 + 2 * 174763 * t - 1) :
    (174763, 1 + 2 * 174763 * t) ∈ orderPairs := by
  exact row_of_check check_174763_1 (by omega) (by omega) hp

private theorem check_176529_1 : rowCheck 176529 1 5 = true := by
  decide +kernel

private theorem table_176529 (t : ℕ) (ht : 0 < t) (hb : t ≤ 5)
    (hp : modularPower 2 (1 + 2 * 176529 * t) 21 176529 = 1 + 2 * 176529 * t - 1) :
    (176529, 1 + 2 * 176529 * t) ∈ orderPairs := by
  exact row_of_check check_176529_1 (by omega) (by omega) hp

private theorem check_177147_1 : rowCheck 177147 1 5 = true := by
  decide +kernel

private theorem table_177147 (t : ℕ) (ht : 0 < t) (hb : t ≤ 5)
    (hp : modularPower 2 (1 + 2 * 177147 * t) 21 177147 = 1 + 2 * 177147 * t - 1) :
    (177147, 1 + 2 * 177147 * t) ∈ orderPairs := by
  exact row_of_check check_177147_1 (by omega) (by omega) hp

private theorem check_185193_1 : rowCheck 185193 1 5 = true := by
  decide +kernel

private theorem table_185193 (t : ℕ) (ht : 0 < t) (hb : t ≤ 5)
    (hp : modularPower 2 (1 + 2 * 185193 * t) 21 185193 = 1 + 2 * 185193 * t - 1) :
    (185193, 1 + 2 * 185193 * t) ∈ orderPairs := by
  exact row_of_check check_185193_1 (by omega) (by omega) hp

private theorem check_196579_1 : rowCheck 196579 1 5 = true := by
  decide +kernel

private theorem table_196579 (t : ℕ) (ht : 0 < t) (hb : t ≤ 5)
    (hp : modularPower 2 (1 + 2 * 196579 * t) 21 196579 = 1 + 2 * 196579 * t - 1) :
    (196579, 1 + 2 * 196579 * t) ∈ orderPairs := by
  exact row_of_check check_196579_1 (by omega) (by omega) hp

private theorem check_206131_1 : rowCheck 206131 1 5 = true := by
  decide +kernel

private theorem table_206131 (t : ℕ) (ht : 0 < t) (hb : t ≤ 5)
    (hp : modularPower 2 (1 + 2 * 206131 * t) 21 206131 = 1 + 2 * 206131 * t - 1) :
    (206131, 1 + 2 * 206131 * t) ∈ orderPairs := by
  exact row_of_check check_206131_1 (by omega) (by omega) hp

private theorem check_236361_1 : rowCheck 236361 1 4 = true := by
  decide +kernel

private theorem table_236361 (t : ℕ) (ht : 0 < t) (hb : t ≤ 4)
    (hp : modularPower 2 (1 + 2 * 236361 * t) 21 236361 = 1 + 2 * 236361 * t - 1) :
    (236361, 1 + 2 * 236361 * t) ∈ orderPairs := by
  exact row_of_check check_236361_1 (by omega) (by omega) hp

private theorem check_237681_1 : rowCheck 237681 1 4 = true := by
  decide +kernel

private theorem table_237681 (t : ℕ) (ht : 0 < t) (hb : t ≤ 4)
    (hp : modularPower 2 (1 + 2 * 237681 * t) 21 237681 = 1 + 2 * 237681 * t - 1) :
    (237681, 1 + 2 * 237681 * t) ∈ orderPairs := by
  exact row_of_check check_237681_1 (by omega) (by omega) hp

private theorem check_237817_1 : rowCheck 237817 1 4 = true := by
  decide +kernel

private theorem table_237817 (t : ℕ) (ht : 0 < t) (hb : t ≤ 4)
    (hp : modularPower 2 (1 + 2 * 237817 * t) 21 237817 = 1 + 2 * 237817 * t - 1) :
    (237817, 1 + 2 * 237817 * t) ∈ orderPairs := by
  exact row_of_check check_237817_1 (by omega) (by omega) hp

private theorem check_239121_1 : rowCheck 239121 1 4 = true := by
  decide +kernel

private theorem table_239121 (t : ℕ) (ht : 0 < t) (hb : t ≤ 4)
    (hp : modularPower 2 (1 + 2 * 239121 * t) 21 239121 = 1 + 2 * 239121 * t - 1) :
    (239121, 1 + 2 * 239121 * t) ∈ orderPairs := by
  exact row_of_check check_239121_1 (by omega) (by omega) hp

private theorem check_246699_1 : rowCheck 246699 1 4 = true := by
  decide +kernel

private theorem table_246699 (t : ℕ) (ht : 0 < t) (hb : t ≤ 4)
    (hp : modularPower 2 (1 + 2 * 246699 * t) 21 246699 = 1 + 2 * 246699 * t - 1) :
    (246699, 1 + 2 * 246699 * t) ∈ orderPairs := by
  exact row_of_check check_246699_1 (by omega) (by omega) hp

private theorem check_249489_1 : rowCheck 249489 1 4 = true := by
  decide +kernel

private theorem table_249489 (t : ℕ) (ht : 0 < t) (hb : t ≤ 4)
    (hp : modularPower 2 (1 + 2 * 249489 * t) 21 249489 = 1 + 2 * 249489 * t - 1) :
    (249489, 1 + 2 * 249489 * t) ∈ orderPairs := by
  exact row_of_check check_249489_1 (by omega) (by omega) hp

private theorem check_250857_1 : rowCheck 250857 1 4 = true := by
  decide +kernel

private theorem table_250857 (t : ℕ) (ht : 0 < t) (hb : t ≤ 4)
    (hp : modularPower 2 (1 + 2 * 250857 * t) 21 250857 = 1 + 2 * 250857 * t - 1) :
    (250857, 1 + 2 * 250857 * t) ∈ orderPairs := by
  exact row_of_check check_250857_1 (by omega) (by omega) hp

private theorem check_261633_1 : rowCheck 261633 1 4 = true := by
  decide +kernel

private theorem table_261633 (t : ℕ) (ht : 0 < t) (hb : t ≤ 4)
    (hp : modularPower 2 (1 + 2 * 261633 * t) 21 261633 = 1 + 2 * 261633 * t - 1) :
    (261633, 1 + 2 * 261633 * t) ∈ orderPairs := by
  exact row_of_check check_261633_1 (by omega) (by omega) hp

private theorem check_263169_1 : rowCheck 263169 1 3 = true := by
  decide +kernel

private theorem table_263169 (t : ℕ) (ht : 0 < t) (hb : t ≤ 3)
    (hp : modularPower 2 (1 + 2 * 263169 * t) 21 263169 = 1 + 2 * 263169 * t - 1) :
    (263169, 1 + 2 * 263169 * t) ∈ orderPairs := by
  exact row_of_check check_263169_1 (by omega) (by omega) hp

private theorem check_274081_1 : rowCheck 274081 1 3 = true := by
  decide +kernel

private theorem table_274081 (t : ℕ) (ht : 0 < t) (hb : t ≤ 3)
    (hp : modularPower 2 (1 + 2 * 274081 * t) 21 274081 = 1 + 2 * 274081 * t - 1) :
    (274081, 1 + 2 * 274081 * t) ∈ orderPairs := by
  exact row_of_check check_274081_1 (by omega) (by omega) hp

private theorem check_279219_1 : rowCheck 279219 1 3 = true := by
  decide +kernel

private theorem table_279219 (t : ℕ) (ht : 0 < t) (hb : t ≤ 3)
    (hp : modularPower 2 (1 + 2 * 279219 * t) 21 279219 = 1 + 2 * 279219 * t - 1) :
    (279219, 1 + 2 * 279219 * t) ∈ orderPairs := by
  exact row_of_check check_279219_1 (by omega) (by omega) hp

private theorem check_292923_1 : rowCheck 292923 1 3 = true := by
  decide +kernel

private theorem table_292923 (t : ℕ) (ht : 0 < t) (hb : t ≤ 3)
    (hp : modularPower 2 (1 + 2 * 292923 * t) 21 292923 = 1 + 2 * 292923 * t - 1) :
    (292923, 1 + 2 * 292923 * t) ∈ orderPairs := by
  exact row_of_check check_292923_1 (by omega) (by omega) hp

private theorem check_326041_1 : rowCheck 326041 1 3 = true := by
  decide +kernel

private theorem table_326041 (t : ℕ) (ht : 0 < t) (hb : t ≤ 3)
    (hp : modularPower 2 (1 + 2 * 326041 * t) 21 326041 = 1 + 2 * 326041 * t - 1) :
    (326041, 1 + 2 * 326041 * t) ∈ orderPairs := by
  exact row_of_check check_326041_1 (by omega) (by omega) hp

private theorem check_332443_1 : rowCheck 332443 1 3 = true := by
  decide +kernel

private theorem table_332443 (t : ℕ) (ht : 0 < t) (hb : t ≤ 3)
    (hp : modularPower 2 (1 + 2 * 332443 * t) 21 332443 = 1 + 2 * 332443 * t - 1) :
    (332443, 1 + 2 * 332443 * t) ∈ orderPairs := by
  exact row_of_check check_332443_1 (by omega) (by omega) hp

private theorem check_354537_1 : rowCheck 354537 1 2 = true := by
  decide +kernel

private theorem table_354537 (t : ℕ) (ht : 0 < t) (hb : t ≤ 2)
    (hp : modularPower 2 (1 + 2 * 354537 * t) 21 354537 = 1 + 2 * 354537 * t - 1) :
    (354537, 1 + 2 * 354537 * t) ∈ orderPairs := by
  exact row_of_check check_354537_1 (by omega) (by omega) hp

private theorem check_356481_1 : rowCheck 356481 1 2 = true := by
  decide +kernel

private theorem table_356481 (t : ℕ) (ht : 0 < t) (hb : t ≤ 2)
    (hp : modularPower 2 (1 + 2 * 356481 * t) 21 356481 = 1 + 2 * 356481 * t - 1) :
    (356481, 1 + 2 * 356481 * t) ∈ orderPairs := by
  exact row_of_check check_356481_1 (by omega) (by omega) hp

private theorem check_370009_1 : rowCheck 370009 1 2 = true := by
  decide +kernel

private theorem table_370009 (t : ℕ) (ht : 0 < t) (hb : t ≤ 2)
    (hp : modularPower 2 (1 + 2 * 370009 * t) 21 370009 = 1 + 2 * 370009 * t - 1) :
    (370009, 1 + 2 * 370009 * t) ∈ orderPairs := by
  exact row_of_check check_370009_1 (by omega) (by omega) hp

private theorem check_370017_1 : rowCheck 370017 1 2 = true := by
  decide +kernel

private theorem table_370017 (t : ℕ) (ht : 0 < t) (hb : t ≤ 2)
    (hp : modularPower 2 (1 + 2 * 370017 * t) 21 370017 = 1 + 2 * 370017 * t - 1) :
    (370017, 1 + 2 * 370017 * t) ∈ orderPairs := by
  exact row_of_check check_370017_1 (by omega) (by omega) hp

private theorem check_370387_1 : rowCheck 370387 1 2 = true := by
  decide +kernel

private theorem table_370387 (t : ℕ) (ht : 0 < t) (hb : t ≤ 2)
    (hp : modularPower 2 (1 + 2 * 370387 * t) 21 370387 = 1 + 2 * 370387 * t - 1) :
    (370387, 1 + 2 * 370387 * t) ∈ orderPairs := by
  exact row_of_check check_370387_1 (by omega) (by omega) hp

private theorem check_373977_1 : rowCheck 373977 1 2 = true := by
  decide +kernel

private theorem table_373977 (t : ℕ) (ht : 0 < t) (hb : t ≤ 2)
    (hp : modularPower 2 (1 + 2 * 373977 * t) 21 373977 = 1 + 2 * 373977 * t - 1) :
    (373977, 1 + 2 * 373977 * t) ∈ orderPairs := by
  exact row_of_check check_373977_1 (by omega) (by omega) hp

private theorem check_390963_1 : rowCheck 390963 1 2 = true := by
  decide +kernel

private theorem table_390963 (t : ℕ) (ht : 0 < t) (hb : t ≤ 2)
    (hp : modularPower 2 (1 + 2 * 390963 * t) 21 390963 = 1 + 2 * 390963 * t - 1) :
    (390963, 1 + 2 * 390963 * t) ∈ orderPairs := by
  exact row_of_check check_390963_1 (by omega) (by omega) hp

private theorem check_406299_1 : rowCheck 406299 1 2 = true := by
  decide +kernel

private theorem table_406299 (t : ℕ) (ht : 0 < t) (hb : t ≤ 2)
    (hp : modularPower 2 (1 + 2 * 406299 * t) 21 406299 = 1 + 2 * 406299 * t - 1) :
    (406299, 1 + 2 * 406299 * t) ∈ orderPairs := by
  exact row_of_check check_406299_1 (by omega) (by omega) hp

private theorem check_416259_1 : rowCheck 416259 1 2 = true := by
  decide +kernel

private theorem table_416259 (t : ℕ) (ht : 0 < t) (hb : t ≤ 2)
    (hp : modularPower 2 (1 + 2 * 416259 * t) 21 416259 = 1 + 2 * 416259 * t - 1) :
    (416259, 1 + 2 * 416259 * t) ∈ orderPairs := by
  exact row_of_check check_416259_1 (by omega) (by omega) hp

private theorem check_418449_1 : rowCheck 418449 1 2 = true := by
  decide +kernel

private theorem table_418449 (t : ℕ) (ht : 0 < t) (hb : t ≤ 2)
    (hp : modularPower 2 (1 + 2 * 418449 * t) 21 418449 = 1 + 2 * 418449 * t - 1) :
    (418449, 1 + 2 * 418449 * t) ∈ orderPairs := by
  exact row_of_check check_418449_1 (by omega) (by omega) hp

private theorem check_434001_1 : rowCheck 434001 1 2 = true := by
  decide +kernel

private theorem table_434001 (t : ℕ) (ht : 0 < t) (hb : t ≤ 2)
    (hp : modularPower 2 (1 + 2 * 434001 * t) 21 434001 = 1 + 2 * 434001 * t - 1) :
    (434001, 1 + 2 * 434001 * t) ∈ orderPairs := by
  exact row_of_check check_434001_1 (by omega) (by omega) hp

private theorem check_472401_1 : rowCheck 472401 1 2 = true := by
  decide +kernel

private theorem table_472401 (t : ℕ) (ht : 0 < t) (hb : t ≤ 2)
    (hp : modularPower 2 (1 + 2 * 472401 * t) 21 472401 = 1 + 2 * 472401 * t - 1) :
    (472401, 1 + 2 * 472401 * t) ∈ orderPairs := by
  exact row_of_check check_472401_1 (by omega) (by omega) hp

private theorem check_472419_1 : rowCheck 472419 1 2 = true := by
  decide +kernel

private theorem table_472419 (t : ℕ) (ht : 0 < t) (hb : t ≤ 2)
    (hp : modularPower 2 (1 + 2 * 472419 * t) 21 472419 = 1 + 2 * 472419 * t - 1) :
    (472419, 1 + 2 * 472419 * t) ∈ orderPairs := by
  exact row_of_check check_472419_1 (by omega) (by omega) hp

private theorem check_478243_1 : rowCheck 478243 1 2 = true := by
  decide +kernel

private theorem table_478243 (t : ℕ) (ht : 0 < t) (hb : t ≤ 2)
    (hp : modularPower 2 (1 + 2 * 478243 * t) 21 478243 = 1 + 2 * 478243 * t - 1) :
    (478243, 1 + 2 * 478243 * t) ∈ orderPairs := by
  exact row_of_check check_478243_1 (by omega) (by omega) hp

private theorem check_493851_1 : rowCheck 493851 1 2 = true := by
  decide +kernel

private theorem table_493851 (t : ℕ) (ht : 0 < t) (hb : t ≤ 2)
    (hp : modularPower 2 (1 + 2 * 493851 * t) 21 493851 = 1 + 2 * 493851 * t - 1) :
    (493851, 1 + 2 * 493851 * t) ∈ orderPairs := by
  exact row_of_check check_493851_1 (by omega) (by omega) hp

private theorem check_501771_1 : rowCheck 501771 1 2 = true := by
  decide +kernel

private theorem table_501771 (t : ℕ) (ht : 0 < t) (hb : t ≤ 2)
    (hp : modularPower 2 (1 + 2 * 501771 * t) 21 501771 = 1 + 2 * 501771 * t - 1) :
    (501771, 1 + 2 * 501771 * t) ∈ orderPairs := by
  exact row_of_check check_501771_1 (by omega) (by omega) hp

private theorem check_504811_1 : rowCheck 504811 1 2 = true := by
  decide +kernel

private theorem table_504811 (t : ℕ) (ht : 0 < t) (hb : t ≤ 2)
    (hp : modularPower 2 (1 + 2 * 504811 * t) 21 504811 = 1 + 2 * 504811 * t - 1) :
    (504811, 1 + 2 * 504811 * t) ∈ orderPairs := by
  exact row_of_check check_504811_1 (by omega) (by omega) hp

private theorem check_520809_1 : rowCheck 520809 1 2 = true := by
  decide +kernel

private theorem table_520809 (t : ℕ) (ht : 0 < t) (hb : t ≤ 2)
    (hp : modularPower 2 (1 + 2 * 520809 * t) 21 520809 = 1 + 2 * 520809 * t - 1) :
    (520809, 1 + 2 * 520809 * t) ∈ orderPairs := by
  exact row_of_check check_520809_1 (by omega) (by omega) hp

private theorem check_524289_1 : rowCheck 524289 1 2 = true := by
  decide +kernel

private theorem table_524289 (t : ℕ) (ht : 0 < t) (hb : t ≤ 2)
    (hp : modularPower 2 (1 + 2 * 524289 * t) 21 524289 = 1 + 2 * 524289 * t - 1) :
    (524289, 1 + 2 * 524289 * t) ∈ orderPairs := by
  exact row_of_check check_524289_1 (by omega) (by omega) hp

private theorem check_526699_1 : rowCheck 526699 1 1 = true := by
  decide +kernel

private theorem table_526699 (t : ℕ) (ht : 0 < t) (hb : t ≤ 1)
    (hp : modularPower 2 (1 + 2 * 526699 * t) 21 526699 = 1 + 2 * 526699 * t - 1) :
    (526699, 1 + 2 * 526699 * t) ∈ orderPairs := by
  exact row_of_check check_526699_1 (by omega) (by omega) hp

private theorem check_529587_1 : rowCheck 529587 1 1 = true := by
  decide +kernel

private theorem table_529587 (t : ℕ) (ht : 0 < t) (hb : t ≤ 1)
    (hp : modularPower 2 (1 + 2 * 529587 * t) 21 529587 = 1 + 2 * 529587 * t - 1) :
    (529587, 1 + 2 * 529587 * t) ∈ orderPairs := by
  exact row_of_check check_529587_1 (by omega) (by omega) hp

private theorem check_531441_1 : rowCheck 531441 1 1 = true := by
  decide +kernel

private theorem table_531441 (t : ℕ) (ht : 0 < t) (hb : t ≤ 1)
    (hp : modularPower 2 (1 + 2 * 531441 * t) 21 531441 = 1 + 2 * 531441 * t - 1) :
    (531441, 1 + 2 * 531441 * t) ∈ orderPairs := by
  exact row_of_check check_531441_1 (by omega) (by omega) hp

private theorem check_555579_1 : rowCheck 555579 1 1 = true := by
  decide +kernel

private theorem table_555579 (t : ℕ) (ht : 0 < t) (hb : t ≤ 1)
    (hp : modularPower 2 (1 + 2 * 555579 * t) 21 555579 = 1 + 2 * 555579 * t - 1) :
    (555579, 1 + 2 * 555579 * t) ∈ orderPairs := by
  exact row_of_check check_555579_1 (by omega) (by omega) hp

private theorem check_589737_1 : rowCheck 589737 1 1 = true := by
  decide +kernel

private theorem table_589737 (t : ℕ) (ht : 0 < t) (hb : t ≤ 1)
    (hp : modularPower 2 (1 + 2 * 589737 * t) 21 589737 = 1 + 2 * 589737 * t - 1) :
    (589737, 1 + 2 * 589737 * t) ∈ orderPairs := by
  exact row_of_check check_589737_1 (by omega) (by omega) hp

private theorem check_618393_1 : rowCheck 618393 1 1 = true := by
  decide +kernel

private theorem table_618393 (t : ℕ) (ht : 0 < t) (hb : t ≤ 1)
    (hp : modularPower 2 (1 + 2 * 618393 * t) 21 618393 = 1 + 2 * 618393 * t - 1) :
    (618393, 1 + 2 * 618393 * t) ∈ orderPairs := by
  exact row_of_check check_618393_1 (by omega) (by omega) hp

private theorem check_709083_1 : rowCheck 709083 1 1 = true := by
  decide +kernel

private theorem table_709083 (t : ℕ) (ht : 0 < t) (hb : t ≤ 1)
    (hp : modularPower 2 (1 + 2 * 709083 * t) 21 709083 = 1 + 2 * 709083 * t - 1) :
    (709083, 1 + 2 * 709083 * t) ∈ orderPairs := by
  exact row_of_check check_709083_1 (by omega) (by omega) hp

private theorem check_713043_1 : rowCheck 713043 1 1 = true := by
  decide +kernel

private theorem table_713043 (t : ℕ) (ht : 0 < t) (hb : t ≤ 1)
    (hp : modularPower 2 (1 + 2 * 713043 * t) 21 713043 = 1 + 2 * 713043 * t - 1) :
    (713043, 1 + 2 * 713043 * t) ∈ orderPairs := by
  exact row_of_check check_713043_1 (by omega) (by omega) hp

private theorem check_713451_1 : rowCheck 713451 1 1 = true := by
  decide +kernel

private theorem table_713451 (t : ℕ) (ht : 0 < t) (hb : t ≤ 1)
    (hp : modularPower 2 (1 + 2 * 713451 * t) 21 713451 = 1 + 2 * 713451 * t - 1) :
    (713451, 1 + 2 * 713451 * t) ∈ orderPairs := by
  exact row_of_check check_713451_1 (by omega) (by omega) hp

private theorem check_717363_1 : rowCheck 717363 1 1 = true := by
  decide +kernel

private theorem table_717363 (t : ℕ) (ht : 0 < t) (hb : t ≤ 1)
    (hp : modularPower 2 (1 + 2 * 717363 * t) 21 717363 = 1 + 2 * 717363 * t - 1) :
    (717363, 1 + 2 * 717363 * t) ∈ orderPairs := by
  exact row_of_check check_717363_1 (by omega) (by omega) hp

private theorem check_740097_1 : rowCheck 740097 1 1 = true := by
  decide +kernel

private theorem table_740097 (t : ℕ) (ht : 0 < t) (hb : t ≤ 1)
    (hp : modularPower 2 (1 + 2 * 740097 * t) 21 740097 = 1 + 2 * 740097 * t - 1) :
    (740097, 1 + 2 * 740097 * t) ∈ orderPairs := by
  exact row_of_check check_740097_1 (by omega) (by omega) hp

private theorem check_748467_1 : rowCheck 748467 1 1 = true := by
  decide +kernel

private theorem table_748467 (t : ℕ) (ht : 0 < t) (hb : t ≤ 1)
    (hp : modularPower 2 (1 + 2 * 748467 * t) 21 748467 = 1 + 2 * 748467 * t - 1) :
    (748467, 1 + 2 * 748467 * t) ∈ orderPairs := by
  exact row_of_check check_748467_1 (by omega) (by omega) hp

private theorem check_752571_1 : rowCheck 752571 1 1 = true := by
  decide +kernel

private theorem table_752571 (t : ℕ) (ht : 0 < t) (hb : t ≤ 1)
    (hp : modularPower 2 (1 + 2 * 752571 * t) 21 752571 = 1 + 2 * 752571 * t - 1) :
    (752571, 1 + 2 * 752571 * t) ∈ orderPairs := by
  exact row_of_check check_752571_1 (by omega) (by omega) hp

private theorem check_760267_1 : rowCheck 760267 1 1 = true := by
  decide +kernel

private theorem table_760267 (t : ℕ) (ht : 0 < t) (hb : t ≤ 1)
    (hp : modularPower 2 (1 + 2 * 760267 * t) 21 760267 = 1 + 2 * 760267 * t - 1) :
    (760267, 1 + 2 * 760267 * t) ∈ orderPairs := by
  exact row_of_check check_760267_1 (by omega) (by omega) hp

private theorem check_781147_1 : rowCheck 781147 1 1 = true := by
  decide +kernel

private theorem table_781147 (t : ℕ) (ht : 0 < t) (hb : t ≤ 1)
    (hp : modularPower 2 (1 + 2 * 781147 * t) 21 781147 = 1 + 2 * 781147 * t - 1) :
    (781147, 1 + 2 * 781147 * t) ∈ orderPairs := by
  exact row_of_check check_781147_1 (by omega) (by omega) hp

private theorem check_784899_1 : rowCheck 784899 1 1 = true := by
  decide +kernel

private theorem table_784899 (t : ℕ) (ht : 0 < t) (hb : t ≤ 1)
    (hp : modularPower 2 (1 + 2 * 784899 * t) 21 784899 = 1 + 2 * 784899 * t - 1) :
    (784899, 1 + 2 * 784899 * t) ∈ orderPairs := by
  exact row_of_check check_784899_1 (by omega) (by omega) hp

private theorem check_789507_1 : rowCheck 789507 1 1 = true := by
  decide +kernel

private theorem table_789507 (t : ℕ) (ht : 0 < t) (hb : t ≤ 1)
    (hp : modularPower 2 (1 + 2 * 789507 * t) 21 789507 = 1 + 2 * 789507 * t - 1) :
    (789507, 1 + 2 * 789507 * t) ∈ orderPairs := by
  exact row_of_check check_789507_1 (by omega) (by omega) hp

private theorem check_822243_1 : rowCheck 822243 1 1 = true := by
  decide +kernel

private theorem table_822243 (t : ℕ) (ht : 0 < t) (hb : t ≤ 1)
    (hp : modularPower 2 (1 + 2 * 822243 * t) 21 822243 = 1 + 2 * 822243 * t - 1) :
    (822243, 1 + 2 * 822243 * t) ∈ orderPairs := by
  exact row_of_check check_822243_1 (by omega) (by omega) hp

private theorem check_833089_1 : rowCheck 833089 1 1 = true := by
  decide +kernel

private theorem table_833089 (t : ℕ) (ht : 0 < t) (hb : t ≤ 1)
    (hp : modularPower 2 (1 + 2 * 833089 * t) 21 833089 = 1 + 2 * 833089 * t - 1) :
    (833089, 1 + 2 * 833089 * t) ∈ orderPairs := by
  exact row_of_check check_833089_1 (by omega) (by omega) hp

private theorem check_837657_1 : rowCheck 837657 1 1 = true := by
  decide +kernel

private theorem table_837657 (t : ℕ) (ht : 0 < t) (hb : t ≤ 1)
    (hp : modularPower 2 (1 + 2 * 837657 * t) 21 837657 = 1 + 2 * 837657 * t - 1) :
    (837657, 1 + 2 * 837657 * t) ∈ orderPairs := by
  exact row_of_check check_837657_1 (by omega) (by omega) hp

private theorem check_878769_1 : rowCheck 878769 1 1 = true := by
  decide +kernel

private theorem table_878769 (t : ℕ) (ht : 0 < t) (hb : t ≤ 1)
    (hp : modularPower 2 (1 + 2 * 878769 * t) 21 878769 = 1 + 2 * 878769 * t - 1) :
    (878769, 1 + 2 * 878769 * t) ∈ orderPairs := by
  exact row_of_check check_878769_1 (by omega) (by omega) hp

private theorem check_941489_1 : rowCheck 941489 1 1 = true := by
  decide +kernel

private theorem table_941489 (t : ℕ) (ht : 0 < t) (hb : t ≤ 1)
    (hp : modularPower 2 (1 + 2 * 941489 * t) 21 941489 = 1 + 2 * 941489 * t - 1) :
    (941489, 1 + 2 * 941489 * t) ∈ orderPairs := by
  exact row_of_check check_941489_1 (by omega) (by omega) hp

private theorem check_944803_1 : rowCheck 944803 1 1 = true := by
  decide +kernel

private theorem table_944803 (t : ℕ) (ht : 0 < t) (hb : t ≤ 1)
    (hp : modularPower 2 (1 + 2 * 944803 * t) 21 944803 = 1 + 2 * 944803 * t - 1) :
    (944803, 1 + 2 * 944803 * t) ∈ orderPairs := by
  exact row_of_check check_944803_1 (by omega) (by omega) hp

private theorem check_978123_1 : rowCheck 978123 1 1 = true := by
  decide +kernel

private theorem table_978123 (t : ℕ) (ht : 0 < t) (hb : t ≤ 1)
    (hp : modularPower 2 (1 + 2 * 978123 * t) 21 978123 = 1 + 2 * 978123 * t - 1) :
    (978123, 1 + 2 * 978123 * t) ∈ orderPairs := by
  exact row_of_check check_978123_1 (by omega) (by omega) hp

private theorem check_997291_1 : rowCheck 997291 1 1 = true := by
  decide +kernel

private theorem table_997291 (t : ℕ) (ht : 0 < t) (hb : t ≤ 1)
    (hp : modularPower 2 (1 + 2 * 997291 * t) 21 997291 = 1 + 2 * 997291 * t - 1) :
    (997291, 1 + 2 * 997291 * t) ∈ orderPairs := by
  exact row_of_check check_997291_1 (by omega) (by omega) hp

private theorem check_997329_1 : rowCheck 997329 1 1 = true := by
  decide +kernel

private theorem table_997329 (t : ℕ) (ht : 0 < t) (hb : t ≤ 1)
    (hp : modularPower 2 (1 + 2 * 997329 * t) 21 997329 = 1 + 2 * 997329 * t - 1) :
    (997329, 1 + 2 * 997329 * t) ∈ orderPairs := by
  exact row_of_check check_997329_1 (by omega) (by omega) hp

private theorem check_1041619_1 : rowCheck 1041619 1 1 = true := by
  decide +kernel

private theorem table_1041619 (t : ℕ) (ht : 0 < t) (hb : t ≤ 1)
    (hp : modularPower 2 (1 + 2 * 1041619 * t) 21 1041619 = 1 + 2 * 1041619 * t - 1) :
    (1041619, 1 + 2 * 1041619 * t) ∈ orderPairs := by
  exact row_of_check check_1041619_1 (by omega) (by omega) hp

theorem large_order_table (d t : ℕ) (hd : d ∈ smoothOrders)
    (hlarge : 60 < d) (ht : 0 < t) (hle : t ≤ 2099640 / (2*d))
    (hp : modularPower 2 (1 + 2 * d * t) 21 d = 1 + 2 * d * t - 1) :
    (d, 1 + 2 * d * t) ∈ orderPairs := by
  simp only [smoothOrders, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact table_81 t ht hle hp
  · exact table_163 t ht hle hp
  · exact table_171 t ht hle hp
  · exact table_243 t ht hle hp
  · exact table_361 t ht hle hp
  · exact table_489 t ht hle hp
  · exact table_513 t ht hle hp
  · exact table_571 t ht hle hp
  · exact table_729 t ht hle hp
  · exact table_1083 t ht hle hp
  · exact table_1459 t ht hle hp
  · exact table_1467 t ht hle hp
  · exact table_1539 t ht hle hp
  · exact table_1713 t ht hle hp
  · exact table_2187 t ht hle hp
  · exact table_3097 t ht hle hp
  · exact table_3249 t ht hle hp
  · exact table_4377 t ht hle hp
  · exact table_4401 t ht hle hp
  · exact table_4617 t ht hle hp
  · exact table_5139 t ht hle hp
  · exact table_6561 t ht hle hp
  · exact table_6859 t ht hle hp
  · exact table_8803 t ht hle hp
  · exact table_9137 t ht hle hp
  · exact table_9291 t ht hle hp
  · exact table_9747 t ht hle hp
  · exact table_10849 t ht hle hp
  · exact table_13131 t ht hle hp
  · exact table_13203 t ht hle hp
  · exact table_13851 t ht hle hp
  · exact table_15417 t ht hle hp
  · exact table_17497 t ht hle hp
  · exact table_19683 t ht hle hp
  · exact table_20577 t ht hle hp
  · exact table_26409 t ht hle hp
  · exact table_26569 t ht hle hp
  · exact table_27411 t ht hle hp
  · exact table_27721 t ht hle hp
  · exact table_27873 t ht hle hp
  · exact table_29241 t ht hle hp
  · exact table_32547 t ht hle hp
  · exact table_39393 t ht hle hp
  · exact table_39609 t ht hle hp
  · exact table_41113 t ht hle hp
  · exact table_41553 t ht hle hp
  · exact table_46251 t ht hle hp
  · exact table_52489 t ht hle hp
  · exact table_52491 t ht hle hp
  · exact table_58843 t ht hle hp
  · exact table_59049 t ht hle hp
  · exact table_61731 t ht hle hp
  · exact table_78787 t ht hle hp
  · exact table_79227 t ht hle hp
  · exact table_79707 t ht hle hp
  · exact table_82233 t ht hle hp
  · exact table_83163 t ht hle hp
  · exact table_83619 t ht hle hp
  · exact table_87211 t ht hle hp
  · exact table_87723 t ht hle hp
  · exact table_93073 t ht hle hp
  · exact table_97641 t ht hle hp
  · exact table_118179 t ht hle hp
  · exact table_118827 t ht hle hp
  · exact table_123339 t ht hle hp
  · exact table_124659 t ht hle hp
  · exact table_130321 t ht hle hp
  · exact table_135433 t ht hle hp
  · exact table_138753 t ht hle hp
  · exact table_139483 t ht hle hp
  · exact table_144667 t ht hle hp
  · exact table_157467 t ht hle hp
  · exact table_157473 t ht hle hp
  · exact table_164617 t ht hle hp
  · exact table_167257 t ht hle hp
  · exact table_173603 t ht hle hp
  · exact table_174763 t ht hle hp
  · exact table_176529 t ht hle hp
  · exact table_177147 t ht hle hp
  · exact table_185193 t ht hle hp
  · exact table_196579 t ht hle hp
  · exact table_206131 t ht hle hp
  · exact table_236361 t ht hle hp
  · exact table_237681 t ht hle hp
  · exact table_237817 t ht hle hp
  · exact table_239121 t ht hle hp
  · exact table_246699 t ht hle hp
  · exact table_249489 t ht hle hp
  · exact table_250857 t ht hle hp
  · exact table_261633 t ht hle hp
  · exact table_263169 t ht hle hp
  · exact table_274081 t ht hle hp
  · exact table_279219 t ht hle hp
  · exact table_292923 t ht hle hp
  · exact table_326041 t ht hle hp
  · exact table_332443 t ht hle hp
  · exact table_354537 t ht hle hp
  · exact table_356481 t ht hle hp
  · exact table_370009 t ht hle hp
  · exact table_370017 t ht hle hp
  · exact table_370387 t ht hle hp
  · exact table_373977 t ht hle hp
  · exact table_390963 t ht hle hp
  · exact table_406299 t ht hle hp
  · exact table_416259 t ht hle hp
  · exact table_418449 t ht hle hp
  · exact table_434001 t ht hle hp
  · exact table_472401 t ht hle hp
  · exact table_472419 t ht hle hp
  · exact table_478243 t ht hle hp
  · exact table_493851 t ht hle hp
  · exact table_501771 t ht hle hp
  · exact table_504811 t ht hle hp
  · exact table_520809 t ht hle hp
  · exact table_524289 t ht hle hp
  · exact table_526699 t ht hle hp
  · exact table_529587 t ht hle hp
  · exact table_531441 t ht hle hp
  · exact table_555579 t ht hle hp
  · exact table_589737 t ht hle hp
  · exact table_618393 t ht hle hp
  · exact table_709083 t ht hle hp
  · exact table_713043 t ht hle hp
  · exact table_713451 t ht hle hp
  · exact table_717363 t ht hle hp
  · exact table_740097 t ht hle hp
  · exact table_748467 t ht hle hp
  · exact table_752571 t ht hle hp
  · exact table_760267 t ht hle hp
  · exact table_781147 t ht hle hp
  · exact table_784899 t ht hle hp
  · exact table_789507 t ht hle hp
  · exact table_822243 t ht hle hp
  · exact table_833089 t ht hle hp
  · exact table_837657 t ht hle hp
  · exact table_878769 t ht hle hp
  · exact table_941489 t ht hle hp
  · exact table_944803 t ht hle hp
  · exact table_978123 t ht hle hp
  · exact table_997291 t ht hle hp
  · exact table_997329 t ht hle hp
  · exact table_1041619 t ht hle hp

end A306401

end

section

namespace A306401

private theorem smooth_product_checked :
    (smoothOrders.all fun e =>
      admissiblePrimes.all fun q =>
        decide (e * q ≤ 1049820 → e * q ∈ smoothOrders)) = true := by
  decide +kernel

theorem smooth_mem {d : ℕ} (hd : 0 < d) (hbound : d ≤ 1049820)
    (hprimes : ∀ q : ℕ, q.Prime → q ∣ d → q ∈ admissiblePrimes) : d ∈ smoothOrders := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases he : d = 1
    · subst d
      decide
    let q := d.minFac
    have hq : q.Prime := Nat.minFac_prime he
    have hqd : q ∣ d := Nat.minFac_dvd d
    have hqm : q ∈ admissiblePrimes := hprimes q hq hqd
    have hlt : d / q < d := Nat.div_lt_self hd hq.one_lt
    have hprod : d / q * q = d := Nat.div_mul_cancel hqd
    have hpos : 0 < d / q := Nat.pos_of_ne_zero (fun hz => by
      rw [hz, zero_mul] at hprod
      exact hd.ne' hprod.symm)
    have hm := ih (d / q) hlt hpos (by omega) (fun r hr hrd =>
      hprimes r hr (hrd.trans (Nat.div_dvd_of_dvd hqd)))
    have hrow := List.all_eq_true.mp smooth_product_checked (d / q) hm
    have hh := of_decide_eq_true (List.all_eq_true.mp hrow q hqm)
    rw [hprod] at hh
    exact hh hbound

private theorem order_data_checked :
    (smoothOrders.all fun d =>
      decide (d ≤ 60 → d ∈ ([1, 3, 9, 19, 27, 57] : List ℕ))) = true := by
  decide +kernel

theorem prime_of_pair_mem {d p : ℕ} (h : (d,p) ∈ orderPairs) : p ∈ admissiblePrimes := by
  have hcheck : (orderPairs.all fun z => decide (z.2 ∈ admissiblePrimes)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hcheck _ h)

private theorem small_order_table {d p : ℕ} (hd : d ∈ smoothOrders) (hsmall : d ≤ 60)
    (hp : p.Prime) (hle : p ≤ 2099641) (hpow : p ∣ 2^d+1) : (d,p) ∈ orderPairs := by
  have hs := (of_decide_eq_true (List.all_eq_true.mp order_data_checked d hd)) hsmall
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  have prime3 : Nat.Prime 3 := by decide
  have prime19 : Nat.Prime 19 := by decide
  have prime571 : Nat.Prime 571 := by decide
  have prime87211 : Nat.Prime 87211 := by norm_num
  have prime174763 : Nat.Prime 174763 := by norm_num
  have prime160465489 : Nat.Prime 160465489 := by norm_num
  have eq3 (h : p ∣ 3) : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime3).mp h
  have eq19 (h : p ∣ 19) : p = 19 := (Nat.prime_dvd_prime_iff_eq hp prime19).mp h
  have eq571 (h : p ∣ 571) : p = 571 := (Nat.prime_dvd_prime_iff_eq hp prime571).mp h
  have eq87211 (h : p ∣ 87211) : p = 87211 := (Nat.prime_dvd_prime_iff_eq hp prime87211).mp h
  have eq174763 (h : p ∣ 174763) : p = 174763 := (Nat.prime_dvd_prime_iff_eq hp prime174763).mp h
  have eq160465489 (h : p ∣ 160465489) : p = 160465489 :=
    (Nat.prime_dvd_prime_iff_eq hp prime160465489).mp h
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [eq3 hpow]; decide
  · have h : p ∣ 3 := hp.dvd_of_dvd_pow (show p ∣ 3^2 from hpow)
    rw [eq3 h]; decide
  · obtain h | h := hp.dvd_mul.mp (show p ∣ 3^3*19 from hpow)
    · rw [eq3 (hp.dvd_of_dvd_pow h)]; decide
    · rw [eq19 h]; decide
  · obtain h | h := hp.dvd_mul.mp (show p ∣ 3*174763 from hpow)
    · rw [eq3 h]; decide
    · rw [eq174763 h]; decide
  · obtain h | h := hp.dvd_mul.mp (show p ∣ (3^4*19)*87211 from hpow)
    · obtain h | h := hp.dvd_mul.mp h
      · rw [eq3 (hp.dvd_of_dvd_pow h)]; decide
      · rw [eq19 h]; decide
    · rw [eq87211 h]; decide
  · obtain h | h := hp.dvd_mul.mp (show p ∣ ((3^2*571)*174763)*160465489 from hpow)
    · obtain h | h := hp.dvd_mul.mp h
      · obtain h | h := hp.dvd_mul.mp h
        · rw [eq3 (hp.dvd_of_dvd_pow h)]; decide
        · rw [eq571 h]; decide
      · rw [eq174763 h]; decide
    · have he := eq160465489 h
      omega

theorem half_order_table {d p : ℕ} (hd : d ∈ smoothOrders) (hp : p.Prime)
    (hle : p ≤ 2099641) (hcong : 2*d ∣ p-1) (hpow : p ∣ 2^d+1) :
    (d,p) ∈ orderPairs := by
  by_cases hsmall : d ≤ 60
  · exact small_order_table hd hsmall hp hle hpow
  have hpos : 0 < d := by omega
  obtain ⟨t, ht⟩ := hcong
  have hep : p = 1 + 2 * d * t := by
    have := hp.one_lt
    omega
  have htp : 0 < t := by
    by_contra! he
    have hz : t = 0 := by omega
    rw [hz] at hep
    exact hp.ne_one (by simpa using hep)
  have htBound : t ≤ 2099640 / (2*d) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [Nat.mul_comm t]
    omega
  have hdo : d ≤ 1049820 := by
    have hmul : 2 * d * 1 ≤ 2 * d * t := Nat.mul_le_mul_left _ htp
    omega
  have hr := residue_of_dvd hp.one_lt hpow
  rw [hep] at hr ⊢
  exact large_order_table d t hd (by omega) htp htBound
    ((modularPower_correct 2 (1 + 2 * d * t) 21 d (by norm_num; omega)).trans hr)

end A306401

end

section

namespace OEISA306401

theorem admissible_odd {n : ℕ} (hn : 0 < n) (h : n ∣ 2 ^ n + 1) : Odd n := by
  rw [Nat.odd_iff]
  by_contra hm
  have hn2 : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
  have hp : 2 ∣ 2 ^ n := dvd_pow_self 2 hn.ne'
  have htwo := hn2.trans h
  have hone : 2 ∣ 1 := (Nat.dvd_add_iff_right hp).mpr htwo
  exact (by decide : ¬ 2 ∣ (1 : ℕ)) hone

theorem half_order {n p : ℕ} (hn : 0 < n) (h : n ∣ 2 ^ n + 1)
    (hp : p.Prime) (hpn : p ∣ n) :
    ∃ d : ℕ, 0 < d ∧ Odd d ∧ d ∣ n ∧ 2 * d ∣ p - 1 ∧ p ∣ 2 ^ d + 1 := by
  have hodd := admissible_odd hn h
  have htwo : 2 < p := by
    have hmin := hp.two_le
    by_contra! hlt
    have he : p = 2 := by omega
    have hno := Nat.odd_iff.mp hodd
    subst p
    have hzero := Nat.mod_eq_zero_of_dvd hpn
    omega
  let : Fact p.Prime := ⟨hp⟩
  let b : ZMod p := 2
  have hb : b ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (show (2 : ZMod p) = 0 from hz)
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hneg : b ^ n = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (2 ^ n + 1) p).mpr (hpn.trans h)
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro h1
    apply hb
    change (2 : ZMod p) = 0
    calc
      (2 : ZMod p) = 1 + 1 := by norm_num
      _ = -1 + 1 := by rw [h1]
      _ = 0 := neg_add_cancel 1
  let e := orderOf b
  have hep : e ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hb)
  have hepos : 0 < e := Nat.pos_of_dvd_of_pos hep (by omega)
  have hen : e ∣ 2 * n := by
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm, pow_mul, hneg]
    norm_num
  have henot : ¬ e ∣ n := by
    intro hd
    have h1 : b ^ n = 1 := (orderOf_dvd_iff_pow_eq_one).mp hd
    exact hne (hneg.symm.trans h1)
  have heeven : 2 ∣ e := by
    by_contra hno
    have heodd : Odd e := by
      rw [Nat.odd_iff]
      have hz : e % 2 ≠ 0 := fun h0 => hno (Nat.dvd_of_mod_eq_zero h0)
      omega
    exact henot ((Nat.coprime_two_right.mpr heodd).dvd_of_dvd_mul_left hen)
  obtain ⟨d, he⟩ := heeven
  have hdpos : 0 < d := by omega
  have hdn : d ∣ n := by
    rw [he] at hen
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hen
  have hdodd : Odd d := by
    obtain ⟨c, hc⟩ := hdn
    exact (Nat.odd_mul.mp (hc ▸ hodd)).1
  have hdneg : b ^ d = -1 := by
    have hsquare : (b ^ d) * (b ^ d) = 1 := by
      rw [← pow_add, ← two_mul, ← he]
      exact pow_orderOf_eq_one b
    rcases mul_self_eq_one_iff.mp hsquare with h1 | h1
    · have hde : e ∣ d := orderOf_dvd_of_pow_eq_one h1
      have hle := Nat.le_of_dvd hdpos hde
      omega
    · exact h1
  refine ⟨d, hdpos, hdodd, hdn, he ▸ hep, ?_⟩
  apply (ZMod.natCast_eq_zero_iff (2 ^ d + 1) p).mp
  push_cast
  change b ^ d + 1 = 0
  rw [hdneg, neg_add_cancel]

theorem quotient_bound {A q p d : ℕ} (hA : 0 < A) (hq : 0 < q)
    (hp : p.Prime) (hpq : p ∣ A * q) (hpA : ¬ p ∣ A) (hdpos : 0 < d)
    (hdn : d ∣ A * q) (hdp : 2 * d ∣ p - 1) :
    p ≤ q ∧ p * (d / Nat.gcd A d) ≤ q := by
  have hpq' := (hp.dvd_mul.mp hpq).resolve_left hpA
  have hp_le := Nat.le_of_dvd hq hpq'
  obtain ⟨r, hr⟩ := hpq'
  have hd_le : d < p := by
    have hle := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p - 1) hdp
    omega
  have hpd : p.Coprime d := hp.coprime_iff_not_dvd.mpr
    (fun h => (not_le_of_gt hd_le) (Nat.le_of_dvd hdpos h))
  have hdr : d ∣ A * r := hpd.symm.dvd_of_dvd_mul_left (by
    simpa only [hr, Nat.mul_left_comm A p r] using hdn)
  have hlcm := Nat.lcm_dvd (dvd_mul_right A r) hdr
  rw [Nat.lcm_eq_mul_div, Nat.mul_div_assoc A (Nat.gcd_dvd_right A d)] at hlcm
  have hdr' := Nat.dvd_of_mul_dvd_mul_left hA hlcm
  have hbound : p * (d / Nat.gcd A d) ∣ q := by
    rw [hr]
    exact mul_dvd_mul_left p hdr'
  exact ⟨hp_le, Nat.le_of_dvd hq hbound⟩

end OEISA306401

end

section

namespace A306401

def HasHalfOrders : Prop :=
  ∀ {n p : ℕ}, 0 < n → n ∣ 2 ^ n + 1 → p.Prime → p ∣ n →
    ∃ d : ℕ, 0 < d ∧ Odd d ∧ d ∣ n ∧ 2 * d ∣ p - 1 ∧ p ∣ 2 ^ d + 1

theorem prime_mem_of_admissible (half_order : HasHalfOrders) {n p : ℕ}
    (hn : 0 < n) (ha : n ∣ 2 ^ n + 1) (hp : p.Prime) (hd : p ∣ n)
    (hbound : p ≤ 2099641) : p ∈ admissiblePrimes := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    obtain ⟨d, hpos, _, hdn, hdp, hpow⟩ := half_order hn ha hp hd
    have hle : 2 * d ≤ p - 1 :=
      Nat.le_of_dvd (by have := hp.two_le; omega) hdp
    have hsm := smooth_mem hpos (by omega : d ≤ 1049820) (fun q hq hqd => by
      have hqdle := Nat.le_of_dvd hpos hqd
      exact ih q (by omega) hq (hqd.trans hdn) (by omega))
    exact prime_of_pair_mem (half_order_table hsm hp hbound hdp hpow)

theorem order_pair_mem_of_admissible {n p d : ℕ}
    (hn : 0 < n) (ha : n ∣ 2 ^ n + 1) (hp : p.Prime)
    (hpos : 0 < d) (hdn : d ∣ n) (hdp : 2 * d ∣ p - 1)
    (hpow : p ∣ 2 ^ d + 1) (hbound : p ≤ 2099641) : (d,p) ∈ orderPairs := by
  have hle : 2 * d ≤ p - 1 :=
    Nat.le_of_dvd (by have := hp.two_le; omega) hdp
  have hsm := smooth_mem hpos (by omega : d ≤ 1049820) (fun q hq hqd => by
    have hqdle := Nat.le_of_dvd hpos hqd
    exact prime_mem_of_admissible OEISA306401.half_order hn ha hq
      (hqd.trans hdn) (by omega))
  exact half_order_table hsm hp hbound hdp hpow

end A306401

end

section

namespace OEISA306401

def Admissible (k x : ℕ) : Prop :=
  1 ≤ x ∧ x ∣ 2 ^ x + 1 ∧ x.primeFactors.card = k

noncomputable def first (k : ℕ) : ℕ := sInf {x | Admissible k x}

theorem first_mem {k w : ℕ} (hw : Admissible k w) : Admissible k (first k) :=
  Nat.sInf_mem (s := {x | Admissible k x}) ⟨w, hw⟩

theorem first_le {k w : ℕ} (hw : Admissible k w) : first k ≤ w :=
  Nat.sInf_le (s := {x | Admissible k x}) hw

theorem extract_extension {k A q : ℕ} (hA : Admissible k A)
    (hq : Admissible (k + 1) (A * q)) :
    ∃ p d : ℕ, p.Prime ∧ ¬ p ∣ A ∧ 0 < d ∧ Odd d ∧ d ∣ A * q ∧
      2 * d ∣ p - 1 ∧ p ∣ 2 ^ d + 1 ∧ p ≤ q ∧ p * (d / Nat.gcd A d) ≤ q := by
  have hAp : 0 < A := hA.1
  have hqp : 0 < q := Nat.pos_of_ne_zero fun h0 => by simpa [h0] using hq.1
  have hcard : A.primeFactors.card < (A * q).primeFactors.card := by
    rw [hA.2.2, hq.2.2]
    omega
  obtain ⟨p, hpn, hpA⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨hp, hpd, _⟩ := Nat.mem_primeFactors.mp hpn
  have hpnot : ¬ p ∣ A := fun hx => hpA (Nat.mem_primeFactors.mpr ⟨hp, hx, hAp.ne'⟩)
  obtain ⟨d, hdpos, hdodd, hdn, hdp, hpow⟩ := half_order hq.1 hq.2.1 hp hpd
  obtain ⟨hpq, hbound⟩ := quotient_bound hAp hqp hp hpd hpnot hdpos hdn hdp
  exact ⟨p, d, hp, hpnot, hdpos, hdodd, hdn, hdp, hpow, hpq, hbound⟩

theorem force_step {k A R : ℕ}
    (hdivide : first k ∣ first (k + 1))
    (hfirst : first k = A) (hA : Admissible k A)
    (hw : Admissible (k + 1) (A * R))
    (exclude : ∀ q, q < R → ¬ Admissible (k + 1) (A * q)) :
    first (k + 1) = A * R := by
  rw [hfirst] at hdivide
  obtain ⟨q, hq⟩ := hdivide
  have hmem := first_mem hw
  rw [hq] at hmem
  have hmin := first_le hw
  rw [hq] at hmin
  have hle := Nat.le_of_mul_le_mul_left hmin hA.1
  have hge : R ≤ q := Nat.le_of_not_gt fun hlt => exclude q hlt hmem
  rw [hq, le_antisymm hle hge]

theorem obstruct_step {k A W R : ℕ}
    (hdivide : first k ∣ first (k + 1))
    (hfirst : first k = A) (hA : Admissible k A)
    (hw : Admissible (k + 1) W) (hW : W < A * R)
    (exclude : ∀ q, q < R → ¬ Admissible (k + 1) (A * q)) : False := by
  rw [hfirst] at hdivide
  obtain ⟨q, hq⟩ := hdivide
  have hmem := first_mem hw
  rw [hq] at hmem
  have hmin := lt_of_le_of_lt (first_le hw) hW
  rw [hq] at hmin
  exact exclude q (Nat.lt_of_mul_lt_mul_left hmin) hmem

end OEISA306401

end

section

namespace OEISA306401

private theorem factors_of_product (fs : List ℕ) (h : ∀ p ∈ fs, p.Prime) :
    0 < fs.prod ∧ fs.prod.primeFactors = fs.toFinset := by
  induction fs with
  | nil => simp
  | cons p fs ih =>
    obtain ⟨hp, hfs⟩ := List.forall_mem_cons.mp h
    obtain ⟨hpos, hfac⟩ := ih hfs
    rw [List.prod_cons, Nat.primeFactors_mul hp.ne_zero hpos.ne', hp.primeFactors,
      hfac, List.toFinset_cons, Finset.singleton_union]
    exact ⟨Nat.mul_pos hp.pos hpos, rfl⟩

private theorem certified_witness {k n : ℕ} (fs : List ℕ) (h : ∀ p ∈ fs, p.Prime)
    (hprod : fs.prod = n) (hcard : fs.toFinset.card = k)
    (hlarge : 1 < n) (hsize : n < 2 ^ 450)
    (hmod : A306401.modularPower 2 n 450 n = n - 1) : Admissible k n := by
  obtain ⟨_, hfac⟩ := factors_of_product fs h
  rw [hprod] at hfac
  refine ⟨hlarge.le, A306401.dvd_of_residue hlarge ?_, (congrArg Finset.card hfac).trans hcard⟩
  rw [← A306401.modularPower_correct 2 n 450 n hsize, hmod]

def chosen0 : ℕ := 1

theorem witness0 : Admissible 0 chosen0 := by
  simp [Admissible, chosen0]

private theorem prime_3 : Nat.Prime 3 := by norm_num

private theorem prime_19 : Nat.Prime 19 := by norm_num

private theorem prime_163 : Nat.Prime 163 := by norm_num

private theorem prime_571 : Nat.Prime 571 := by norm_num

private theorem prime_1459 : Nat.Prime 1459 := by norm_num

private theorem prime_8803 : Nat.Prime 8803 := by norm_num

private theorem prime_9137 : Nat.Prime 9137 := by norm_num

private theorem prime_17497 : Nat.Prime 17497 := by norm_num

private theorem prime_41113 : Nat.Prime 41113 := by norm_num

private theorem prime_52489 : Nat.Prime 52489 := by norm_num

private theorem prime_78787 : Nat.Prime 78787 := by norm_num

private theorem prime_87211 : Nat.Prime 87211 := by norm_num

private theorem prime_135433 : Nat.Prime 135433 := by norm_num

private theorem prime_139483 : Nat.Prime 139483 := by norm_num

private theorem prime_144667 : Nat.Prime 144667 := by norm_num

private theorem prime_164617 : Nat.Prime 164617 := by norm_num

private theorem prime_174763 : Nat.Prime 174763 := by norm_num

private theorem prime_196579 : Nat.Prime 196579 := by norm_num

private theorem prime_274081 : Nat.Prime 274081 := by norm_num

private theorem prime_370009 : Nat.Prime 370009 := by norm_num

private theorem prime_370387 : Nat.Prime 370387 := by norm_num

private theorem prime_760267 : Nat.Prime 760267 := by norm_num

private theorem prime_941489 : Nat.Prime 941489 := by norm_num

private theorem prime_944803 : Nat.Prime 944803 := by norm_num

private theorem prime_1041619 : Nat.Prime 1041619 := by norm_num

private theorem prime_1236787 : Nat.Prime 1236787 := by norm_num

private theorem prime_1319323 : Nat.Prime 1319323 := by norm_num

private theorem prime_1465129 : Nat.Prime 1465129 := by norm_num

private theorem prime_1663579 : Nat.Prime 1663579 := by norm_num

private theorem prime_1994659 : Nat.Prime 1994659 := by norm_num

private theorem prime_2099641 : Nat.Prime 2099641 := by norm_num

def chosen1 : ℕ :=
  3

theorem witness1 : Admissible 1 chosen1 := by
  refine certified_witness [3] ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact prime_3
  all_goals decide +kernel

def chosen2 : ℕ :=
  171

theorem witness2 : Admissible 2 chosen2 := by
  refine certified_witness [3, 3, 19] ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_3, prime_3, prime_19⟩
  all_goals decide +kernel

def chosen3 : ℕ :=
  97641

theorem witness3 : Admissible 3 chosen3 := by
  refine certified_witness [3, 3, 19, 571] ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_3, prime_3, prime_19, prime_571⟩
  all_goals decide +kernel

def chosen4 : ℕ :=
  143239347

theorem witness4 : Admissible 4 chosen4 := by
  refine certified_witness [3, 3, 3, 3, 19, 163, 571] ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_3, prime_3, prime_3, prime_3, prime_19, prime_163, prime_571⟩
  all_goals decide +kernel

def chosen5 : ℕ :=
  626958621819

theorem witness5 : Admissible 5 chosen5 := by
  refine certified_witness [3, 3, 3, 3, 3, 19, 163, 571, 1459] ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_3, prime_3, prime_3, prime_3, prime_3, prime_19, prime_163, prime_571, prime_1459⟩
  all_goals decide +kernel

def chosen6 : ℕ :=
  5519116747872657

theorem witness6 : Admissible 6 chosen6 := by
  refine certified_witness [3, 3, 3, 3, 3, 19, 163, 571, 1459, 8803] ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_3, prime_3, prime_3, prime_3, prime_3, prime_19, prime_163, prime_571, prime_1459,
      prime_8803⟩
  all_goals decide +kernel

def chosen7 : ℕ :=
  50428169725312467009

theorem witness7 : Admissible 7 chosen7 := by
  refine certified_witness [3, 3, 3, 3, 3, 19, 163, 571, 1459, 8803, 9137] ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_3, prime_3, prime_3, prime_3, prime_3, prime_19, prime_163, prime_571, prime_1459,
      prime_8803, prime_9137⟩
  all_goals decide +kernel

def chosen8 : ℕ :=
  2073253341916771456141017

theorem witness8 : Admissible 8 chosen8 := by
  refine certified_witness [3, 3, 3, 3, 3, 19, 163, 571, 1459, 8803, 9137, 41113] ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_3, prime_3, prime_3, prime_3, prime_3, prime_19, prime_163, prime_571, prime_1459,
      prime_8803, prime_9137, prime_41113⟩
  all_goals decide +kernel

def chosen9 : ℕ :=
  163345411049596672714982306379

theorem witness9 : Admissible 9 chosen9 := by
  refine certified_witness [3, 3, 3, 3, 3, 19, 163, 571, 1459, 8803, 9137, 41113, 78787] ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_3, prime_3, prime_3, prime_3, prime_3, prime_19, prime_163, prime_571, prime_1459,
      prime_8803, prime_9137, prime_41113, prime_78787⟩
  all_goals decide +kernel

def chosen10 : ℕ :=
  14245516643046375424146321921618969

theorem witness10 : Admissible 10 chosen10 := by
  refine certified_witness [3, 3, 3, 3, 3, 19, 163, 571, 1459, 8803, 9137, 41113, 78787, 87211] ?_ ?_ ?_ ?_ ?_
    ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_3, prime_3, prime_3, prime_3, prime_3, prime_19, prime_163, prime_571, prime_1459,
      prime_8803, prime_9137, prime_41113, prime_78787, prime_87211⟩
  all_goals decide +kernel

def chosen11 : ℕ :=
  1929313055517699762818408816810621828577

theorem witness11 : Admissible 11 chosen11 := by
  refine certified_witness [3, 3, 3, 3, 3, 19, 163, 571, 1459, 8803, 9137, 41113, 78787, 87211, 135433] ?_ ?_ ?_
    ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_3, prime_3, prime_3, prime_3, prime_3, prime_19, prime_163, prime_571, prime_1459,
      prime_8803, prime_9137, prime_41113, prime_78787, prime_87211, prime_135433⟩
  all_goals decide +kernel

def chosen12 : ℕ :=
  269106372922775316017200116995195964515405691

theorem witness12 : Admissible 12 chosen12 := by
  refine certified_witness [3, 3, 3, 3, 3, 19, 163, 571, 1459, 8803, 9137, 41113, 78787, 87211, 135433, 139483]
    ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_3, prime_3, prime_3, prime_3, prime_3, prime_19, prime_163, prime_571, prime_1459,
      prime_8803, prime_9137, prime_41113, prime_78787, prime_87211, prime_135433, prime_139483⟩
  all_goals decide +kernel

def chosen13 : ℕ :=
  38930811651619136642260289325344014598550195099897

theorem witness13 : Admissible 13 chosen13 := by
  refine certified_witness [3, 3, 3, 3, 3, 19, 163, 571, 1459, 8803, 9137, 41113, 78787, 87211, 135433, 139483,
    144667] ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_3, prime_3, prime_3, prime_3, prime_3, prime_19, prime_163, prime_571, prime_1459,
      prime_8803, prime_9137, prime_41113, prime_78787, prime_87211, prime_135433, prime_139483, prime_144667⟩
  all_goals decide +kernel

def chosen14 : ℕ :=
  6130551703215420304466654540929898010877494872966080281

theorem witness14 : Admissible 14 chosen14 := by
  refine certified_witness [3, 3, 3, 3, 3, 3, 3, 19, 163, 571, 1459, 8803, 9137, 17497, 41113, 78787, 87211,
    135433, 139483, 144667] ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_19, prime_163, prime_571,
      prime_1459, prime_8803, prime_9137, prime_17497, prime_41113, prime_78787, prime_87211, prime_135433,
      prime_139483, prime_144667⟩
  all_goals decide +kernel

def chosen15 : ℕ :=
  965359585050222589083450690596608250078846485161349763608227

theorem witness15 : Admissible 15 chosen15 := by
  refine certified_witness [3, 3, 3, 3, 3, 3, 3, 3, 19, 163, 571, 1459, 8803, 9137, 17497, 41113, 52489, 78787,
    87211, 135433, 139483, 144667] ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_19, prime_163,
      prime_571, prime_1459, prime_8803, prime_9137, prime_17497, prime_41113, prime_52489, prime_78787,
      prime_87211, prime_135433, prime_139483, prime_144667⟩
  all_goals decide +kernel

def chosen16 : ℕ :=
  168709137162132050335991093040735047608529448286252968737464575201

theorem witness16 : Admissible 16 chosen16 := by
  refine certified_witness [3, 3, 3, 3, 3, 3, 3, 3, 19, 163, 571, 1459, 8803, 9137, 17497, 41113, 52489, 78787,
    87211, 135433, 139483, 144667, 174763] ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_19, prime_163,
      prime_571, prime_1459, prime_8803, prime_9137, prime_17497, prime_41113, prime_52489, prime_78787,
      prime_87211, prime_135433, prime_139483, prime_144667, prime_174763⟩
  all_goals decide +kernel

def chosen17 : ℕ :=
  33164673474194756322998793078854654923837110414663322341442048728437379

theorem witness17 : Admissible 17 chosen17 := by
  refine certified_witness [3, 3, 3, 3, 3, 3, 3, 3, 19, 163, 571, 1459, 8803, 9137, 17497, 41113, 52489, 78787,
    87211, 135433, 139483, 144667, 174763, 196579] ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_19, prime_163,
      prime_571, prime_1459, prime_8803, prime_9137, prime_17497, prime_41113, prime_52489, prime_78787,
      prime_87211, prime_135433, prime_139483, prime_144667, prime_174763, prime_196579⟩
  all_goals decide +kernel

def chosen18 : ℕ :=
  9089806870480773007763832205845562676180199059561338050664778157538845273699

theorem witness18 : Admissible 18 chosen18 := by
  refine certified_witness [3, 3, 3, 3, 3, 3, 3, 3, 19, 163, 571, 1459, 8803, 9137, 17497, 41113, 52489, 78787,
    87211, 135433, 139483, 144667, 174763, 196579, 274081] ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_19, prime_163,
      prime_571, prime_1459, prime_8803, prime_9137, prime_17497, prime_41113, prime_52489, prime_78787,
      prime_87211, prime_135433, prime_139483, prime_144667, prime_174763, prime_196579, prime_274081⟩
  all_goals decide +kernel

def chosen19 : ℕ :=
  3363310350339720339829687790652710800250759273829231130788423901292790600876093291

theorem witness19 : Admissible 19 chosen19 := by
  refine certified_witness [3, 3, 3, 3, 3, 3, 3, 3, 19, 163, 571, 1459, 8803, 9137, 17497, 41113, 52489, 78787,
    87211, 135433, 139483, 144667, 174763, 196579, 274081, 370009] ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_19, prime_163,
      prime_571, prime_1459, prime_8803, prime_9137, prime_17497, prime_41113, prime_52489, prime_78787,
      prime_87211, prime_135433, prime_139483, prime_144667, prime_174763, prime_196579, prime_274081,
      prime_370009⟩
  all_goals decide +kernel

def chosen20 : ℕ :=
  3177665708932018796232108513672053122209318114191679060062295267213132438079535569616673

theorem witness20 : Admissible 20 chosen20 := by
  refine certified_witness [3, 3, 3, 3, 3, 3, 3, 3, 19, 163, 571, 1459, 8803, 9137, 17497, 41113, 52489, 78787,
    87211, 135433, 139483, 144667, 174763, 196579, 274081, 370009, 944803] ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_19, prime_163,
      prime_571, prime_1459, prime_8803, prime_9137, prime_17497, prime_41113, prime_52489, prime_78787,
      prime_87211, prime_135433, prime_139483, prime_144667, prime_174763, prime_196579, prime_274081,
      prime_370009, prime_944803⟩
  all_goals decide +kernel

def chosen21 : ℕ :=
  3309916978072060486512492637902570301102547724786222550863027933939275797019967760488549313587

theorem witness21 : Admissible 21 chosen21 := by
  refine certified_witness [3, 3, 3, 3, 3, 3, 3, 3, 19, 163, 571, 1459, 8803, 9137, 17497, 41113, 52489, 78787,
    87211, 135433, 139483, 144667, 174763, 196579, 274081, 370009, 944803, 1041619] ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_19, prime_163,
      prime_571, prime_1459, prime_8803, prime_9137, prime_17497, prime_41113, prime_52489, prime_78787,
      prime_87211, prime_135433, prime_139483, prime_144667, prime_174763, prime_196579, prime_274081,
      prime_370009, prime_944803, prime_1041619⟩
  all_goals decide +kernel

def chosen22 : ℕ :=
  4366849597260965057247121324515532757361516571908133494472262602888567162351774925671034346049541601

theorem witness22 : Admissible 22 chosen22 := by
  refine certified_witness [3, 3, 3, 3, 3, 3, 3, 3, 19, 163, 571, 1459, 8803, 9137, 17497, 41113, 52489, 78787,
    87211, 135433, 139483, 144667, 174763, 196579, 274081, 370009, 944803, 1041619, 1319323] ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_19, prime_163,
      prime_571, prime_1459, prime_8803, prime_9137, prime_17497, prime_41113, prime_52489, prime_78787,
      prime_87211, prime_135433, prime_139483, prime_144667, prime_174763, prime_196579, prime_274081,
      prime_370009, prime_944803, prime_1041619, prime_1319323⟩
  all_goals decide +kernel

def chosen23 : ℕ :=
  6397997983585360473359417619066117993260321413483191718622651635107523518009293645073476880393218836331529

theorem witness23 : Admissible 23 chosen23 := by
  refine certified_witness [3, 3, 3, 3, 3, 3, 3, 3, 19, 163, 571, 1459, 8803, 9137, 17497, 41113, 52489, 78787,
    87211, 135433, 139483, 144667, 174763, 196579, 274081, 370009, 944803, 1041619, 1319323, 1465129] ?_ ?_ ?_
    ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_19, prime_163,
      prime_571, prime_1459, prime_8803, prime_9137, prime_17497, prime_41113, prime_52489, prime_78787,
      prime_87211, prime_135433, prime_139483, prime_144667, prime_174763, prime_196579, prime_274081,
      prime_370009, prime_944803, prime_1041619, prime_1319323, prime_1465129⟩
  all_goals decide +kernel

def chosen24 : ℕ :=
  10643575087534950390910786603308393505110012236720954596074552184480538866566382712777689595207670598525568682291

theorem witness24 : Admissible 24 chosen24 := by
  refine certified_witness [3, 3, 3, 3, 3, 3, 3, 3, 19, 163, 571, 1459, 8803, 9137, 17497, 41113, 52489, 78787,
    87211, 135433, 139483, 144667, 174763, 196579, 274081, 370009, 944803, 1041619, 1319323, 1465129, 1663579]
    ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_19, prime_163,
      prime_571, prime_1459, prime_8803, prime_9137, prime_17497, prime_41113, prime_52489, prime_78787,
      prime_87211, prime_135433, prime_139483, prime_144667, prime_174763, prime_196579, prime_274081,
      prime_370009, prime_944803, prime_1041619, prime_1319323, prime_1465129, prime_1663579⟩
  all_goals decide +kernel

def chosen25 : ℕ :=
  21230302840527376611783718695368516880509231898085582573651470185743767175046434375486433550287337028384412302249883769

theorem witness25 : Admissible 25 chosen25 := by
  refine certified_witness [3, 3, 3, 3, 3, 3, 3, 3, 19, 163, 571, 1459, 8803, 9137, 17497, 41113, 52489, 78787,
    87211, 135433, 139483, 144667, 174763, 196579, 274081, 370009, 944803, 1041619, 1319323, 1465129, 1663579,
    1994659] ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_19, prime_163,
      prime_571, prime_1459, prime_8803, prime_9137, prime_17497, prime_41113, prime_52489, prime_78787,
      prime_87211, prime_135433, prime_139483, prime_144667, prime_174763, prime_196579, prime_274081,
      prime_370009, prime_944803, prime_1041619, prime_1319323, prime_1465129, prime_1663579, prime_1994659⟩
  all_goals decide +kernel

def chosen26 : ℕ :=
  44576014286387741556542178905262248151509284171728310680524146512265229055181670518580710825958854605614075830708248206626929

theorem witness26 : Admissible 26 chosen26 := by
  refine certified_witness [3, 3, 3, 3, 3, 3, 3, 3, 19, 163, 571, 1459, 8803, 9137, 17497, 41113, 52489, 78787,
    87211, 135433, 139483, 144667, 174763, 196579, 274081, 370009, 944803, 1041619, 1319323, 1465129, 1663579,
    1994659, 2099641] ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_19, prime_163,
      prime_571, prime_1459, prime_8803, prime_9137, prime_17497, prime_41113, prime_52489, prime_78787,
      prime_87211, prime_135433, prime_139483, prime_144667, prime_174763, prime_196579, prime_274081,
      prime_370009, prime_944803, prime_1041619, prime_1319323, prime_1465129, prime_1663579, prime_1994659,
      prime_2099641⟩
  all_goals decide +kernel

def chosen27 : ℕ :=
  85090711693935102158797412584617940197122502350566279309653722745834222355723434795594208527064988492948127637276300026854786567139

theorem witness27 : Admissible 27 chosen27 := by
  refine certified_witness [3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 163, 571, 1459, 8803, 9137, 17497, 41113, 52489,
    78787, 87211, 135433, 139483, 144667, 164617, 174763, 196579, 274081, 370009, 370387, 760267, 941489,
    944803, 1041619, 1236787, 1319323] ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_19, prime_19,
      prime_19, prime_163, prime_571, prime_1459, prime_8803, prime_9137, prime_17497, prime_41113,
      prime_52489, prime_78787, prime_87211, prime_135433, prime_139483, prime_144667, prime_164617,
      prime_174763, prime_196579, prime_274081, prime_370009, prime_370387, prime_760267, prime_941489,
      prime_944803, prime_1041619, prime_1236787, prime_1319323⟩
  all_goals decide +kernel

end OEISA306401

end

section

namespace OEISA306401

private def Coverage : Prop :=
  ∀ {n p d : ℕ}, 0 < n → n ∣ 2 ^ n + 1 → p.Prime → 0 < d → d ∣ n →
    2 * d ∣ p - 1 → p ∣ 2 ^ d + 1 → p ≤ 2099641 → (d, p) ∈ A306401.orderPairs

private def exclusionCheck (A R : ℕ) : Bool :=
  A306401.orderPairs.all fun (d, p) => A % p == 0 || decide (R ≤ p * (d / Nat.gcd A d))

private theorem exclude_below (coverage : Coverage) {k A R : ℕ}
    (hA : Admissible k A) (hR : R ≤ 2099641) (hcheck : exclusionCheck A R = true) :
    ∀ q, q < R → ¬ Admissible (k + 1) (A * q) := by
  intro q hq hB
  obtain ⟨p, d, hp, hpA, hd, _, hdn, hcong, hpow, hpq, hbound⟩ :=
    extract_extension hA hB
  have hrow := coverage hB.1 hB.2.1 hp hd hdn hcong hpow (by omega)
  have hcheck' := List.all_eq_true.mp hcheck (d, p) hrow
  change (A % p == 0 || decide (R ≤ p * (d / Nat.gcd A d))) = true at hcheck'
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcheck'
  rcases hcheck' with hzero | hle
  · exact hpA (Nat.dvd_of_mod_eq_zero hzero)
  · omega

theorem disprove_with_coverage (coverage : Coverage) : ¬ ∀ k, first k ∣ first (k + 1) := by
  intro hall
  have h0 : first 0 = chosen0 := le_antisymm (first_le witness0) (first_mem witness0).1

  have h1 : first 1 = chosen1 := by
    have hw : Admissible 1 (chosen0 * 3) := by
      rw [show chosen0 * 3 = chosen1 by decide +kernel]
      exact witness1
    calc
      first 1 = chosen0 * 3 :=
        force_step (hall 0) h0 witness0 hw
          (exclude_below coverage witness0 (by decide +kernel) (by decide +kernel))
      _ = chosen1 := by decide +kernel
  have h2 : first 2 = chosen2 := by
    have hw : Admissible 2 (chosen1 * 57) := by
      rw [show chosen1 * 57 = chosen2 by decide +kernel]
      exact witness2
    calc
      first 2 = chosen1 * 57 :=
        force_step (hall 1) h1 witness1 hw
          (exclude_below coverage witness1 (by decide +kernel) (by decide +kernel))
      _ = chosen2 := by decide +kernel
  have h3 : first 3 = chosen3 := by
    have hw : Admissible 3 (chosen2 * 571) := by
      rw [show chosen2 * 571 = chosen3 by decide +kernel]
      exact witness3
    calc
      first 3 = chosen2 * 571 :=
        force_step (hall 2) h2 witness2 hw
          (exclude_below coverage witness2 (by decide +kernel) (by decide +kernel))
      _ = chosen3 := by decide +kernel
  have h4 : first 4 = chosen4 := by
    have hw : Admissible 4 (chosen3 * 1467) := by
      rw [show chosen3 * 1467 = chosen4 by decide +kernel]
      exact witness4
    calc
      first 4 = chosen3 * 1467 :=
        force_step (hall 3) h3 witness3 hw
          (exclude_below coverage witness3 (by decide +kernel) (by decide +kernel))
      _ = chosen4 := by decide +kernel
  have h5 : first 5 = chosen5 := by
    have hw : Admissible 5 (chosen4 * 4377) := by
      rw [show chosen4 * 4377 = chosen5 by decide +kernel]
      exact witness5
    calc
      first 5 = chosen4 * 4377 :=
        force_step (hall 4) h4 witness4 hw
          (exclude_below coverage witness4 (by decide +kernel) (by decide +kernel))
      _ = chosen5 := by decide +kernel
  have h6 : first 6 = chosen6 := by
    have hw : Admissible 6 (chosen5 * 8803) := by
      rw [show chosen5 * 8803 = chosen6 by decide +kernel]
      exact witness6
    calc
      first 6 = chosen5 * 8803 :=
        force_step (hall 5) h5 witness5 hw
          (exclude_below coverage witness5 (by decide +kernel) (by decide +kernel))
      _ = chosen6 := by decide +kernel
  have h7 : first 7 = chosen7 := by
    have hw : Admissible 7 (chosen6 * 9137) := by
      rw [show chosen6 * 9137 = chosen7 by decide +kernel]
      exact witness7
    calc
      first 7 = chosen6 * 9137 :=
        force_step (hall 6) h6 witness6 hw
          (exclude_below coverage witness6 (by decide +kernel) (by decide +kernel))
      _ = chosen7 := by decide +kernel
  have h8 : first 8 = chosen8 := by
    have hw : Admissible 8 (chosen7 * 41113) := by
      rw [show chosen7 * 41113 = chosen8 by decide +kernel]
      exact witness8
    calc
      first 8 = chosen7 * 41113 :=
        force_step (hall 7) h7 witness7 hw
          (exclude_below coverage witness7 (by decide +kernel) (by decide +kernel))
      _ = chosen8 := by decide +kernel
  have h9 : first 9 = chosen9 := by
    have hw : Admissible 9 (chosen8 * 78787) := by
      rw [show chosen8 * 78787 = chosen9 by decide +kernel]
      exact witness9
    calc
      first 9 = chosen8 * 78787 :=
        force_step (hall 8) h8 witness8 hw
          (exclude_below coverage witness8 (by decide +kernel) (by decide +kernel))
      _ = chosen9 := by decide +kernel
  have h10 : first 10 = chosen10 := by
    have hw : Admissible 10 (chosen9 * 87211) := by
      rw [show chosen9 * 87211 = chosen10 by decide +kernel]
      exact witness10
    calc
      first 10 = chosen9 * 87211 :=
        force_step (hall 9) h9 witness9 hw
          (exclude_below coverage witness9 (by decide +kernel) (by decide +kernel))
      _ = chosen10 := by decide +kernel
  have h11 : first 11 = chosen11 := by
    have hw : Admissible 11 (chosen10 * 135433) := by
      rw [show chosen10 * 135433 = chosen11 by decide +kernel]
      exact witness11
    calc
      first 11 = chosen10 * 135433 :=
        force_step (hall 10) h10 witness10 hw
          (exclude_below coverage witness10 (by decide +kernel) (by decide +kernel))
      _ = chosen11 := by decide +kernel
  have h12 : first 12 = chosen12 := by
    have hw : Admissible 12 (chosen11 * 139483) := by
      rw [show chosen11 * 139483 = chosen12 by decide +kernel]
      exact witness12
    calc
      first 12 = chosen11 * 139483 :=
        force_step (hall 11) h11 witness11 hw
          (exclude_below coverage witness11 (by decide +kernel) (by decide +kernel))
      _ = chosen12 := by decide +kernel
  have h13 : first 13 = chosen13 := by
    have hw : Admissible 13 (chosen12 * 144667) := by
      rw [show chosen12 * 144667 = chosen13 by decide +kernel]
      exact witness13
    calc
      first 13 = chosen12 * 144667 :=
        force_step (hall 12) h12 witness12 hw
          (exclude_below coverage witness12 (by decide +kernel) (by decide +kernel))
      _ = chosen13 := by decide +kernel
  have h14 : first 14 = chosen14 := by
    have hw : Admissible 14 (chosen13 * 157473) := by
      rw [show chosen13 * 157473 = chosen14 by decide +kernel]
      exact witness14
    calc
      first 14 = chosen13 * 157473 :=
        force_step (hall 13) h13 witness13 hw
          (exclude_below coverage witness13 (by decide +kernel) (by decide +kernel))
      _ = chosen14 := by decide +kernel
  have h15 : first 15 = chosen15 := by
    have hw : Admissible 15 (chosen14 * 157467) := by
      rw [show chosen14 * 157467 = chosen15 by decide +kernel]
      exact witness15
    calc
      first 15 = chosen14 * 157467 :=
        force_step (hall 14) h14 witness14 hw
          (exclude_below coverage witness14 (by decide +kernel) (by decide +kernel))
      _ = chosen15 := by decide +kernel
  have h16 : first 16 = chosen16 := by
    have hw : Admissible 16 (chosen15 * 174763) := by
      rw [show chosen15 * 174763 = chosen16 by decide +kernel]
      exact witness16
    calc
      first 16 = chosen15 * 174763 :=
        force_step (hall 15) h15 witness15 hw
          (exclude_below coverage witness15 (by decide +kernel) (by decide +kernel))
      _ = chosen16 := by decide +kernel
  have h17 : first 17 = chosen17 := by
    have hw : Admissible 17 (chosen16 * 196579) := by
      rw [show chosen16 * 196579 = chosen17 by decide +kernel]
      exact witness17
    calc
      first 17 = chosen16 * 196579 :=
        force_step (hall 16) h16 witness16 hw
          (exclude_below coverage witness16 (by decide +kernel) (by decide +kernel))
      _ = chosen17 := by decide +kernel
  have h18 : first 18 = chosen18 := by
    have hw : Admissible 18 (chosen17 * 274081) := by
      rw [show chosen17 * 274081 = chosen18 by decide +kernel]
      exact witness18
    calc
      first 18 = chosen17 * 274081 :=
        force_step (hall 17) h17 witness17 hw
          (exclude_below coverage witness17 (by decide +kernel) (by decide +kernel))
      _ = chosen18 := by decide +kernel
  have h19 : first 19 = chosen19 := by
    have hw : Admissible 19 (chosen18 * 370009) := by
      rw [show chosen18 * 370009 = chosen19 by decide +kernel]
      exact witness19
    calc
      first 19 = chosen18 * 370009 :=
        force_step (hall 18) h18 witness18 hw
          (exclude_below coverage witness18 (by decide +kernel) (by decide +kernel))
      _ = chosen19 := by decide +kernel
  have h20 : first 20 = chosen20 := by
    have hw : Admissible 20 (chosen19 * 944803) := by
      rw [show chosen19 * 944803 = chosen20 by decide +kernel]
      exact witness20
    calc
      first 20 = chosen19 * 944803 :=
        force_step (hall 19) h19 witness19 hw
          (exclude_below coverage witness19 (by decide +kernel) (by decide +kernel))
      _ = chosen20 := by decide +kernel
  have h21 : first 21 = chosen21 := by
    have hw : Admissible 21 (chosen20 * 1041619) := by
      rw [show chosen20 * 1041619 = chosen21 by decide +kernel]
      exact witness21
    calc
      first 21 = chosen20 * 1041619 :=
        force_step (hall 20) h20 witness20 hw
          (exclude_below coverage witness20 (by decide +kernel) (by decide +kernel))
      _ = chosen21 := by decide +kernel
  have h22 : first 22 = chosen22 := by
    have hw : Admissible 22 (chosen21 * 1319323) := by
      rw [show chosen21 * 1319323 = chosen22 by decide +kernel]
      exact witness22
    calc
      first 22 = chosen21 * 1319323 :=
        force_step (hall 21) h21 witness21 hw
          (exclude_below coverage witness21 (by decide +kernel) (by decide +kernel))
      _ = chosen22 := by decide +kernel
  have h23 : first 23 = chosen23 := by
    have hw : Admissible 23 (chosen22 * 1465129) := by
      rw [show chosen22 * 1465129 = chosen23 by decide +kernel]
      exact witness23
    calc
      first 23 = chosen22 * 1465129 :=
        force_step (hall 22) h22 witness22 hw
          (exclude_below coverage witness22 (by decide +kernel) (by decide +kernel))
      _ = chosen23 := by decide +kernel
  have h24 : first 24 = chosen24 := by
    have hw : Admissible 24 (chosen23 * 1663579) := by
      rw [show chosen23 * 1663579 = chosen24 by decide +kernel]
      exact witness24
    calc
      first 24 = chosen23 * 1663579 :=
        force_step (hall 23) h23 witness23 hw
          (exclude_below coverage witness23 (by decide +kernel) (by decide +kernel))
      _ = chosen24 := by decide +kernel
  have h25 : first 25 = chosen25 := by
    have hw : Admissible 25 (chosen24 * 1994659) := by
      rw [show chosen24 * 1994659 = chosen25 by decide +kernel]
      exact witness25
    calc
      first 25 = chosen24 * 1994659 :=
        force_step (hall 24) h24 witness24 hw
          (exclude_below coverage witness24 (by decide +kernel) (by decide +kernel))
      _ = chosen25 := by decide +kernel
  have h26 : first 26 = chosen26 := by
    have hw : Admissible 26 (chosen25 * 2099641) := by
      rw [show chosen25 * 2099641 = chosen26 by decide +kernel]
      exact witness26
    calc
      first 26 = chosen25 * 2099641 :=
        force_step (hall 25) h25 witness25 hw
          (exclude_below coverage witness25 (by decide +kernel) (by decide +kernel))
      _ = chosen26 := by decide +kernel
  exact obstruct_step (hall 26) h26 witness26 witness27
    (show chosen27 < chosen26 * 1908891 by decide +kernel)
    (exclude_below coverage witness26 (by decide +kernel) (by decide +kernel))

end OEISA306401

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a306401.main) :=
  OEISA306401.disprove_with_coverage (@A306401.order_pair_mem_of_admissible)

end
end
