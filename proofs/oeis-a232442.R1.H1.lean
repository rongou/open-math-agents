import OMAReductions.R_oeis_a232442_R1

/-! oeis-a232442.R1.H1: the range `214 < n ≤ 611`, one explicit `k` per `n`.
Primes below 61 certify (by trial division) primality below 3721; they generate the primes
below 1400, which certify primality below 1960000. A single upward walk with a running prime
count identifies the first 510 primes as `Nat.nth Nat.Prime 0, ..., 509` (via `Nat.nth_count`).
The 397 cases are then checked by kernel evaluation in chunks of 20. -/

namespace OMA.P_oeis_a232442_R1_H1

/-- Trial division of `m` by the members of `S` up to `√m`. -/
def td (S : List ℕ) (m : ℕ) : Bool := 2 ≤ m && S.all (fun d => m < d * d || m % d != 0)

theorem td_prime (S : List ℕ) (B : ℕ) (hS : ∀ d, d < B → d.Prime → d ∈ S) (m : ℕ)
    (hm : m < B * B) (h : td S m = true) : m.Prime := by
  simp only [td, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at h
  obtain ⟨h2, hall⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  have hlt : m.minFac < B := by
    by_contra hc
    have : B * B ≤ m.minFac ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    omega
  rcases hall _ (hS _ hlt hp) with h | h
  · rw [sq] at hsq; omega
  · exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))

theorem prime_td (S : List ℕ) (hS : ∀ d ∈ S, d.Prime) (m : ℕ) (hm : m.Prime) : td S m = true := by
  simp only [td, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq]
  refine ⟨hm.two_le, fun d hd => ?_⟩
  by_cases h : m < d * d
  · exact Or.inl h
  · right
    intro hmod
    have hd2 := (hS d hd).two_le
    rcases (Nat.dvd_prime hm).mp (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1
    · omega
    · subst h1
      have : d * 2 ≤ d * d := Nat.mul_le_mul_left d hd2
      omega

/-- Walk upwards from `v`, keeping `c = count Prime v`; the targets `t :: ts` are to be the
primes with indices `j, j + 1, ...`. -/
def walk (S : List ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _ => false
  | _ + 1, _, _, _, [] => true
  | f + 1, v, c, j, t :: ts =>
    if v = t then (c == j && td S v && walk S f (v + 1) (c + 1) (j + 1) ts)
    else if v < t then walk S f (v + 1) (c + if td S v then 1 else 0) j (t :: ts)
    else false

theorem walk_ok (S : List ℕ) (V : ℕ) (hS : ∀ x, x < V → (td S x = true ↔ x.Prime)) :
    ∀ f v c j ts, walk S f v c j ts = true → c = Nat.count Nat.Prime v → (∀ t ∈ ts, t < V) →
      ∀ i (hi : i < ts.length), Nat.nth Nat.Prime (j + i) = ts[i] := by
  intro f
  induction f with
  | zero => intro v c j ts h; simp [walk] at h
  | succ f ih =>
    intro v c j ts h hc hV i hi
    cases ts with
    | nil => simp at hi
    | cons t ts =>
      have htV : t < V := hV t (by simp)
      simp only [walk] at h
      by_cases h1 : v = t
      · rw [if_pos h1] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨hcj, htd⟩, hw⟩ := h
        subst h1
        have hp : v.Prime := (hS v htV).mp htd
        cases i with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero]
          rw [← hcj, hc, Nat.nth_count hp]
        | succ i =>
          have := ih (v + 1) (c + 1) (j + 1) ts hw (by rw [Nat.count_succ, if_pos hp, hc])
            (fun t ht => hV t (List.mem_cons_of_mem _ ht)) i (by simp at hi; omega)
          rw [List.getElem_cons_succ, ← this]
          congr 1
          omega
      · rw [if_neg h1] at h
        by_cases h2 : v < t
        · rw [if_pos h2] at h
          have hvV : v < V := lt_trans h2 htV
          apply ih (v + 1) _ j (t :: ts) h _ hV i hi
          rw [Nat.count_succ, hc]
          by_cases hp : v.Prime
          · rw [if_pos hp, if_pos ((hS v hvV).mpr hp)]
          · rw [if_neg hp, if_neg (fun h => hp ((hS v hvV).mp h))]
        · rw [if_neg h2] at h
          exact absurd h Bool.false_ne_true

def SP0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]

theorem SP0_complete : ∀ d, d < 61 → d.Prime → d ∈ SP0 := by decide +kernel

theorem SP0_prime : ∀ d ∈ SP0, d.Prime := by decide +kernel

theorem td0 (x : ℕ) (hx : x < 3721) : td SP0 x = true ↔ x.Prime :=
  ⟨td_prime SP0 61 SP0_complete x (by omega), prime_td SP0 SP0_prime x⟩

/-- The primes below 1400. -/
def SP1 : List ℕ := (List.range 1400).filter (td SP0)

theorem SP1_complete : ∀ d, d < 1400 → d.Prime → d ∈ SP1 := fun d hd hp =>
  List.mem_filter.mpr ⟨List.mem_range.mpr hd, (td0 d (by omega)).mpr hp⟩

theorem td1_prime (x : ℕ) (hx : x < 1960000) (h : td SP1 x = true) : x.Prime :=
  td_prime SP1 1400 SP1_complete x (by omega) h

/-- The first 510 primes. -/
def PT : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643]

theorem PT_walk : walk SP0 3700 0 0 0 PT = true := by decide +kernel

theorem PT_lt : ∀ t ∈ PT, t < 3721 := by decide +kernel

theorem PT_len : PT.length = 510 := by decide +kernel

theorem nth_PT (i : ℕ) (hi : i < 510) : Nat.nth Nat.Prime i = PT.getD i 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [PT_len]; exact hi)]
  simpa using walk_ok SP0 3721 td0 3700 0 0 0 PT PT_walk (by simp) PT_lt i (by rw [PT_len]; exact hi)

/-- Witnesses `k` for `n = 215, ..., 611`. -/
def W : List ℕ := [73, 3, 39, 11, 65, 24, 77, 42, 39, 14, 15, 20, 33, 33, 35, 35, 59, 26, 23, 38, 103, 46, 55, 154, 14, 15, 33, 44, 35, 154, 14, 15, 7, 12, 56, 96, 37, 30, 21, 23, 47, 99, 31, 14, 15, 105, 57, 14, 15, 10, 110, 114, 23, 46, 39, 135, 17, 62, 35, 6, 13, 147, 55, 138, 11, 46, 7, 24, 5, 130, 28, 201, 3, 22, 42, 57, 20, 51, 33, 65, 35, 38, 26, 46, 22, 14, 15, 21, 51, 28, 60, 125, 47, 87, 23, 69, 21, 5, 33, 57, 35, 27, 30, 24, 79, 39, 31, 14, 15, 14, 15, 102, 14, 6, 30, 105, 23, 33, 11, 35, 30, 5, 14, 15, 33, 21, 35, 55, 135, 161, 27, 22, 6, 110, 62, 31, 22, 11, 10, 55, 30, 33, 66, 35, 47, 17, 70, 102, 20, 14, 15, 12, 38, 33, 21, 35, 35, 141, 23, 69, 42, 21, 92, 87, 14, 14, 15, 47, 28, 41, 14, 14, 15, 23, 23, 55, 105, 127, 33, 23, 23, 69, 105, 33, 30, 22, 105, 69, 129, 60, 24, 71, 47, 6, 14, 14, 15, 47, 11, 70, 30, 107, 209, 23, 23, 6, 60, 7, 33, 55, 11, 88, 42, 77, 3, 60, 44, 84, 66, 118, 143, 51, 47, 27, 22, 54, 24, 54, 181, 56, 22, 59, 24, 78, 118, 114, 94, 60, 33, 66, 35, 70, 116, 66, 6, 110, 38, 70, 111, 11, 15, 60, 47, 69, 14, 15, 42, 56, 14, 15, 22, 14, 15, 23, 38, 51, 95, 23, 95, 55, 14, 15, 63, 33, 133, 35, 14, 15, 123, 23, 6, 33, 85, 35, 173, 11, 14, 15, 75, 3, 6, 47, 42, 66, 159, 7, 46, 30, 30, 66, 123, 33, 93, 30, 6, 55, 14, 15, 57, 11, 30, 30, 62, 46, 46, 23, 58, 3, 51, 46, 63, 42, 40, 42, 51, 28, 46, 28, 55, 62, 79, 38, 51, 54, 105, 55, 39, 44, 39, 61, 30, 5, 62, 62, 71, 42, 105, 20, 61, 5, 69, 30, 42, 26, 14, 15, 35, 28, 6, 42, 27, 22, 187, 11, 26, 24, 43, 46, 21, 94, 141, 54, 51, 33, 21, 28, 10, 38, 31, 38, 29, 28, 58, 14, 14, 15, 39, 30, 111, 30, 19, 14, 15, 23, 77, 6, 122]

def chk (n k : ℕ) : Bool :=
  0 < k && k < n && 0 < ArithmeticFunction.sigma 1 k + Nat.totient (n - k) &&
    ArithmeticFunction.sigma 1 k + Nat.totient (n - k) ≤ 510 &&
    (ArithmeticFunction.sigma 1 k + Nat.totient (n - k)) *
      PT.getD (ArithmeticFunction.sigma 1 k + Nat.totient (n - k) - 1) 0 + 1 < 1960000 &&
    td SP1 ((ArithmeticFunction.sigma 1 k + Nat.totient (n - k)) *
      PT.getD (ArithmeticFunction.sigma 1 k + Nat.totient (n - k) - 1) 0 - 1) &&
    td SP1 ((ArithmeticFunction.sigma 1 k + Nat.totient (n - k)) *
      PT.getD (ArithmeticFunction.sigma 1 k + Nat.totient (n - k) - 1) 0 + 1)

theorem chk0 : ∀ i < 20, chk (215 + i) (W.getD (0 + i) 0) = true := by decide +kernel

theorem chk1 : ∀ i < 20, chk (235 + i) (W.getD (20 + i) 0) = true := by decide +kernel

theorem chk2 : ∀ i < 20, chk (255 + i) (W.getD (40 + i) 0) = true := by decide +kernel

theorem chk3 : ∀ i < 20, chk (275 + i) (W.getD (60 + i) 0) = true := by decide +kernel

theorem chk4 : ∀ i < 20, chk (295 + i) (W.getD (80 + i) 0) = true := by decide +kernel

theorem chk5 : ∀ i < 20, chk (315 + i) (W.getD (100 + i) 0) = true := by decide +kernel

theorem chk6 : ∀ i < 20, chk (335 + i) (W.getD (120 + i) 0) = true := by decide +kernel

theorem chk7 : ∀ i < 20, chk (355 + i) (W.getD (140 + i) 0) = true := by decide +kernel

theorem chk8 : ∀ i < 20, chk (375 + i) (W.getD (160 + i) 0) = true := by decide +kernel

theorem chk9 : ∀ i < 20, chk (395 + i) (W.getD (180 + i) 0) = true := by decide +kernel

theorem chk10 : ∀ i < 20, chk (415 + i) (W.getD (200 + i) 0) = true := by decide +kernel

theorem chk11 : ∀ i < 20, chk (435 + i) (W.getD (220 + i) 0) = true := by decide +kernel

theorem chk12 : ∀ i < 20, chk (455 + i) (W.getD (240 + i) 0) = true := by decide +kernel

theorem chk13 : ∀ i < 20, chk (475 + i) (W.getD (260 + i) 0) = true := by decide +kernel

theorem chk14 : ∀ i < 20, chk (495 + i) (W.getD (280 + i) 0) = true := by decide +kernel

theorem chk15 : ∀ i < 20, chk (515 + i) (W.getD (300 + i) 0) = true := by decide +kernel

theorem chk16 : ∀ i < 20, chk (535 + i) (W.getD (320 + i) 0) = true := by decide +kernel

theorem chk17 : ∀ i < 20, chk (555 + i) (W.getD (340 + i) 0) = true := by decide +kernel

theorem chk18 : ∀ i < 20, chk (575 + i) (W.getD (360 + i) 0) = true := by decide +kernel

theorem chk19 : ∀ i < 17, chk (595 + i) (W.getD (380 + i) 0) = true := by decide +kernel

theorem chk_all (n : ℕ) (h1 : 214 < n) (h2 : n ≤ 611) : chk n (W.getD (n - 215) 0) = true := by
  have hc : (n - 215) / 20 < 20 := by omega
  generalize hK : (n - 215) / 20 = c at hc
  interval_cases c
  · have := chk0 (n - 215) (by omega)
    rwa [show 215 + (n - 215) = n by omega, show 0 + (n - 215) = n - 215 by omega] at this
  · have := chk1 (n - 235) (by omega)
    rwa [show 235 + (n - 235) = n by omega, show 20 + (n - 235) = n - 215 by omega] at this
  · have := chk2 (n - 255) (by omega)
    rwa [show 255 + (n - 255) = n by omega, show 40 + (n - 255) = n - 215 by omega] at this
  · have := chk3 (n - 275) (by omega)
    rwa [show 275 + (n - 275) = n by omega, show 60 + (n - 275) = n - 215 by omega] at this
  · have := chk4 (n - 295) (by omega)
    rwa [show 295 + (n - 295) = n by omega, show 80 + (n - 295) = n - 215 by omega] at this
  · have := chk5 (n - 315) (by omega)
    rwa [show 315 + (n - 315) = n by omega, show 100 + (n - 315) = n - 215 by omega] at this
  · have := chk6 (n - 335) (by omega)
    rwa [show 335 + (n - 335) = n by omega, show 120 + (n - 335) = n - 215 by omega] at this
  · have := chk7 (n - 355) (by omega)
    rwa [show 355 + (n - 355) = n by omega, show 140 + (n - 355) = n - 215 by omega] at this
  · have := chk8 (n - 375) (by omega)
    rwa [show 375 + (n - 375) = n by omega, show 160 + (n - 375) = n - 215 by omega] at this
  · have := chk9 (n - 395) (by omega)
    rwa [show 395 + (n - 395) = n by omega, show 180 + (n - 395) = n - 215 by omega] at this
  · have := chk10 (n - 415) (by omega)
    rwa [show 415 + (n - 415) = n by omega, show 200 + (n - 415) = n - 215 by omega] at this
  · have := chk11 (n - 435) (by omega)
    rwa [show 435 + (n - 435) = n by omega, show 220 + (n - 435) = n - 215 by omega] at this
  · have := chk12 (n - 455) (by omega)
    rwa [show 455 + (n - 455) = n by omega, show 240 + (n - 455) = n - 215 by omega] at this
  · have := chk13 (n - 475) (by omega)
    rwa [show 475 + (n - 475) = n by omega, show 260 + (n - 475) = n - 215 by omega] at this
  · have := chk14 (n - 495) (by omega)
    rwa [show 495 + (n - 495) = n by omega, show 280 + (n - 495) = n - 215 by omega] at this
  · have := chk15 (n - 515) (by omega)
    rwa [show 515 + (n - 515) = n by omega, show 300 + (n - 515) = n - 215 by omega] at this
  · have := chk16 (n - 535) (by omega)
    rwa [show 535 + (n - 535) = n by omega, show 320 + (n - 535) = n - 215 by omega] at this
  · have := chk17 (n - 555) (by omega)
    rwa [show 555 + (n - 555) = n by omega, show 340 + (n - 555) = n - 215 by omega] at this
  · have := chk18 (n - 575) (by omega)
    rwa [show 575 + (n - 575) = n by omega, show 360 + (n - 575) = n - 215 by omega] at this
  · have := chk19 (n - 595) (by omega)
    rwa [show 595 + (n - 595) = n by omega, show 380 + (n - 595) = n - 215 by omega] at this

end OMA.P_oeis_a232442_R1_H1

theorem OMA.solution : OMA.R_oeis_a232442_R1.H1 := by
  intro n h1 h2
  have h := OMA.P_oeis_a232442_R1_H1.chk_all n h1 h2
  generalize OMA.P_oeis_a232442_R1_H1.W.getD (n - 215) 0 = k at h
  simp only [OMA.P_oeis_a232442_R1_H1.chk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hk0, hkn⟩, hm0⟩, hm⟩, hb⟩, hp1⟩, hp2⟩ := h
  refine ⟨k, _, hk0, hkn, rfl, ?_, ?_⟩
  · rw [OMA.P_oeis_a232442_R1_H1.nth_PT _ (by omega)]
    exact OMA.P_oeis_a232442_R1_H1.td1_prime _ (by omega) hp1
  · rw [OMA.P_oeis_a232442_R1_H1.nth_PT _ (by omega)]
    exact OMA.P_oeis_a232442_R1_H1.td1_prime _ hb hp2
