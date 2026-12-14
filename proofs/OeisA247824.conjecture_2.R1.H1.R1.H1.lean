import OMAReductions.R_OeisA247824_conjecture_2_R1_H1_R1
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic

/- Credit: @connoranderson. Certifies H1 of physbuzz's Legendre and Meissel
reduction by evaluating the Legendre recurrence against a checked list of primes. -/

/- Split certificates for the primes below the sieve cutoff. -/
namespace A247824Checked

private def P67 : ℕ := 7858321551080267055879090

private def quick (n : ℕ) : Bool :=
  match Nat.blt n 68 with
  | true => (n == 2) || (n == 3) || (n == 5) || (n == 7) || (n == 11) || (n == 13) || (n == 17) || (n == 19) || (n == 23) || (n == 29) || (n == 31) || (n == 37) || (n == 41) || (n == 43) || (n == 47) || (n == 53) || (n == 59) || (n == 61) || (n == 67)
  | false => (n.gcd P67 == 1)

private theorem quick_small : ∀ n : Fin 68, (quick n.1 = true) ↔ n.1.Prime := by
  decide +kernel

private theorem p67_dvd_all : ∀ p : Fin 68, p.1.Prime → p.1 ∣ P67 := by
  decide +kernel

private theorem p67_dvd_fac : P67 ∣ Nat.factorial 67 := by decide +kernel

private theorem quick_spec {n : ℕ} (h : n ≤ 4568) : quick n = true ↔ n.Prime := by
  by_cases hs : n < 68
  · exact quick_small ⟨n, hs⟩
  · have hbf : Nat.blt n 68 = false := by
      cases hb : Nat.blt n 68
      · rfl
      · exact absurd (Nat.blt_eq.mp hb) hs
    simp only [quick, hbf, beq_iff_eq]
    constructor
    · intro hg
      by_contra hnp
      have hp := Nat.minFac_prime (n := n) (by omega)
      have hsq := Nat.minFac_sq_le_self (n := n) (by omega) hnp
      have hm : n.minFac < 68 := by
        by_contra! hi
        have z := Nat.mul_le_mul hi hi
        rw [pow_two] at hsq
        omega
      have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (p67_dvd_all ⟨n.minFac, hm⟩ hp)
      rw [hg] at hd
      exact hp.not_dvd_one hd
    · intro hp
      exact Nat.Coprime.coprime_dvd_right p67_dvd_fac (hp.coprime_factorial_of_lt (by omega))

private def hi : List ℕ := [
  4567, 4561, 4549, 4547, 4523, 4519, 4517, 4513, 4507, 4493, 4483, 4481, 4463, 4457, 4451, 4447, 4441, 4423, 4421, 4409,
  4397, 4391, 4373, 4363, 4357, 4349, 4339, 4337, 4327, 4297, 4289, 4283, 4273, 4271, 4261, 4259, 4253, 4243, 4241, 4231,
  4229, 4219, 4217, 4211, 4201, 4177, 4159, 4157, 4153, 4139, 4133, 4129, 4127, 4111, 4099, 4093, 4091, 4079, 4073, 4057,
  4051, 4049, 4027, 4021, 4019, 4013, 4007, 4003, 4001, 3989, 3967, 3947, 3943, 3931, 3929, 3923, 3919, 3917, 3911, 3907,
  3889, 3881, 3877, 3863, 3853, 3851, 3847, 3833, 3823, 3821, 3803, 3797, 3793, 3779, 3769, 3767, 3761, 3739, 3733, 3727,
  3719, 3709, 3701, 3697, 3691, 3677, 3673, 3671, 3659, 3643, 3637, 3631, 3623, 3617, 3613, 3607, 3593, 3583, 3581, 3571,
  3559, 3557, 3547, 3541, 3539, 3533, 3529, 3527, 3517, 3511, 3499, 3491, 3469, 3467, 3463, 3461, 3457, 3449, 3433, 3413,
  3407, 3391, 3389, 3373, 3371, 3361, 3359, 3347, 3343, 3331, 3329, 3323, 3319, 3313, 3307, 3301, 3299, 3271, 3259, 3257,
  3253, 3251, 3229, 3221, 3217, 3209, 3203, 3191, 3187, 3181, 3169, 3167, 3163, 3137, 3121, 3119, 3109, 3089, 3083, 3079,
  3067, 3061, 3049, 3041, 3037, 3023, 3019, 3011, 3001, 2999, 2971, 2969, 2963, 2957, 2953, 2939, 2927, 2917, 2909, 2903,
  2897, 2887, 2879, 2861, 2857, 2851, 2843, 2837, 2833, 2819, 2803, 2801, 2797, 2791, 2789, 2777, 2767, 2753, 2749, 2741,
  2731, 2729, 2719, 2713, 2711, 2707, 2699, 2693, 2689, 2687, 2683, 2677, 2671, 2663, 2659, 2657, 2647, 2633, 2621, 2617,
  2609, 2593, 2591, 2579, 2557, 2551, 2549, 2543, 2539, 2531, 2521, 2503, 2477, 2473, 2467, 2459, 2447, 2441, 2437, 2423,
  2417, 2411, 2399, 2393, 2389, 2383, 2381, 2377, 2371, 2357, 2351, 2347, 2341, 2339, 2333, 2311, 2309, 2297, 2293, 2287,
  2281, 2273, 2269, 2267, 2251, 2243, 2239, 2237, 2221, 2213, 2207, 2203, 2179, 2161, 2153, 2143, 2141, 2137, 2131, 2129,
  2113, 2111, 2099, 2089, 2087, 2083, 2081, 2069, 2063, 2053, 2039, 2029, 2027, 2017, 2011, 2003, 1999, 1997, 1993, 1987,
  1979, 1973, 1951, 1949, 1933, 1931, 1913, 1907, 1901, 1889, 1879, 1877, 1873, 1871, 1867, 1861, 1847, 1831, 1823, 1811,
  1801, 1789, 1787, 1783, 1777, 1759, 1753, 1747, 1741, 1733, 1723, 1721, 1709, 1699, 1697, 1693, 1669, 1667, 1663, 1657,
  1637, 1627, 1621, 1619, 1613, 1609, 1607, 1601, 1597, 1583, 1579, 1571, 1567, 1559, 1553, 1549, 1543, 1531, 1523, 1511,
  1499, 1493, 1489, 1487, 1483, 1481, 1471, 1459, 1453, 1451, 1447, 1439, 1433, 1429, 1427, 1423, 1409, 1399, 1381, 1373,
  1367, 1361, 1327, 1321, 1319, 1307, 1303, 1301, 1297, 1291, 1289, 1283, 1279, 1277, 1259, 1249, 1237, 1231, 1229, 1223,
  1217, 1213, 1201, 1193, 1187, 1181, 1171, 1163, 1153, 1151, 1129, 1123, 1117, 1109, 1103, 1097, 1093, 1091, 1087, 1069,
  1063, 1061, 1051, 1049, 1039, 1033, 1031, 1021, 1019, 1013, 1009, 997, 991, 983, 977, 971, 967, 953, 947, 941,
  937, 929, 919, 911, 907, 887, 883, 881, 877, 863, 859, 857, 853, 839, 829, 827, 823, 821, 811, 809,
  797, 787, 773, 769, 761, 757, 751, 743, 739, 733, 727, 719, 709, 701, 691, 683, 677, 673, 661, 659,
  653, 647, 643, 641, 631, 619, 617, 613, 607, 601, 599, 593, 587, 577, 571, 569, 563, 557, 547, 541,
  523, 521, 509, 503, 499, 491, 487, 479, 467, 463, 461, 457, 449, 443, 439, 433, 431, 421, 419, 409,
  401, 397, 389, 383, 379, 373, 367, 359, 353, 349, 347, 337, 331, 317, 313, 311, 307, 293, 283, 281,
  277, 271, 269, 263, 257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173,
  167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71,
  67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13]

private def primes : List ℕ := hi ++ [11, 7, 5, 3, 2]

private def primesAsc : List ℕ := primes.reverse

private def pq0 : PLift ((List.range' 0 286).filter quick = (primesAsc.drop 0).take 61) := ⟨by decide +kernel⟩
private def pq1 : PLift ((List.range' 286 286).filter quick = (primesAsc.drop 61).take 44) := ⟨by decide +kernel⟩
private def pq2 : PLift ((List.range' 572 286).filter quick = (primesAsc.drop 105).take 43) := ⟨by decide +kernel⟩
private def pq3 : PLift ((List.range' 858 286).filter quick = (primesAsc.drop 148).take 41) := ⟨by decide +kernel⟩
private def pq4 : PLift ((List.range' 1144 286).filter quick = (primesAsc.drop 189).take 37) := ⟨by decide +kernel⟩
private def pq5 : PLift ((List.range' 1430 286).filter quick = (primesAsc.drop 226).take 41) := ⟨by decide +kernel⟩
private def pq6 : PLift ((List.range' 1716 286).filter quick = (primesAsc.drop 267).take 36) := ⟨by decide +kernel⟩
private def pq7 : PLift ((List.range' 2002 286).filter quick = (primesAsc.drop 303).take 37) := ⟨by decide +kernel⟩
private def pq8 : PLift ((List.range' 2288 286).filter quick = (primesAsc.drop 340).take 35) := ⟨by decide +kernel⟩
private def pq9 : PLift ((List.range' 2574 286).filter quick = (primesAsc.drop 375).take 40) := ⟨by decide +kernel⟩
private def pq10 : PLift ((List.range' 2860 286).filter quick = (primesAsc.drop 415).take 31) := ⟨by decide +kernel⟩
private def pq11 : PLift ((List.range' 3146 286).filter quick = (primesAsc.drop 446).take 34) := ⟨by decide +kernel⟩
private def pq12 : PLift ((List.range' 3432 286).filter quick = (primesAsc.drop 480).take 38) := ⟨by decide +kernel⟩
private def pq13 : PLift ((List.range' 3718 286).filter quick = (primesAsc.drop 518).take 34) := ⟨by decide +kernel⟩
private def pq14 : PLift ((List.range' 4004 286).filter quick = (primesAsc.drop 552).take 37) := ⟨by decide +kernel⟩
private def pq15 : PLift ((List.range' 4290 279).filter quick = (primesAsc.drop 589).take 30) := ⟨by decide +kernel⟩

private theorem range_filter_step {s m n o k : ℕ} {l : List ℕ}
    (h1 : (List.range' s m).filter quick = (l.drop o).take k)
    (h2 : (List.range' (s + m) n).filter quick = l.drop (o + k)) :
    (List.range' s (m + n)).filter quick = l.drop o := by
  rw [← List.range'_append_1, List.filter_append, h1, h2, ← List.drop_drop, List.take_append_drop]

private theorem primes_eq : ((List.range 4569).filter quick).reverse = primes := by
  have hrev : primesAsc.reverse = primes := by decide +kernel
  rw [← hrev]
  apply congrArg List.reverse
  rw [List.range_eq_range']
  change (List.range' 0 4569).filter quick = primesAsc.drop 0
  rw [show 4569 = 286 + 4283 from rfl]
  refine range_filter_step pq0.1 ?_
  rw [show 0 + 286 = 286 from rfl, show 0 + 61 = 61 from rfl]
  rw [show 4283 = 286 + 3997 from rfl]
  refine range_filter_step pq1.1 ?_
  rw [show 286 + 286 = 572 from rfl, show 61 + 44 = 105 from rfl]
  rw [show 3997 = 286 + 3711 from rfl]
  refine range_filter_step pq2.1 ?_
  rw [show 572 + 286 = 858 from rfl, show 105 + 43 = 148 from rfl]
  rw [show 3711 = 286 + 3425 from rfl]
  refine range_filter_step pq3.1 ?_
  rw [show 858 + 286 = 1144 from rfl, show 148 + 41 = 189 from rfl]
  rw [show 3425 = 286 + 3139 from rfl]
  refine range_filter_step pq4.1 ?_
  rw [show 1144 + 286 = 1430 from rfl, show 189 + 37 = 226 from rfl]
  rw [show 3139 = 286 + 2853 from rfl]
  refine range_filter_step pq5.1 ?_
  rw [show 1430 + 286 = 1716 from rfl, show 226 + 41 = 267 from rfl]
  rw [show 2853 = 286 + 2567 from rfl]
  refine range_filter_step pq6.1 ?_
  rw [show 1716 + 286 = 2002 from rfl, show 267 + 36 = 303 from rfl]
  rw [show 2567 = 286 + 2281 from rfl]
  refine range_filter_step pq7.1 ?_
  rw [show 2002 + 286 = 2288 from rfl, show 303 + 37 = 340 from rfl]
  rw [show 2281 = 286 + 1995 from rfl]
  refine range_filter_step pq8.1 ?_
  rw [show 2288 + 286 = 2574 from rfl, show 340 + 35 = 375 from rfl]
  rw [show 1995 = 286 + 1709 from rfl]
  refine range_filter_step pq9.1 ?_
  rw [show 2574 + 286 = 2860 from rfl, show 375 + 40 = 415 from rfl]
  rw [show 1709 = 286 + 1423 from rfl]
  refine range_filter_step pq10.1 ?_
  rw [show 2860 + 286 = 3146 from rfl, show 415 + 31 = 446 from rfl]
  rw [show 1423 = 286 + 1137 from rfl]
  refine range_filter_step pq11.1 ?_
  rw [show 3146 + 286 = 3432 from rfl, show 446 + 34 = 480 from rfl]
  rw [show 1137 = 286 + 851 from rfl]
  refine range_filter_step pq12.1 ?_
  rw [show 3432 + 286 = 3718 from rfl, show 480 + 38 = 518 from rfl]
  rw [show 851 = 286 + 565 from rfl]
  refine range_filter_step pq13.1 ?_
  rw [show 3718 + 286 = 4004 from rfl, show 518 + 34 = 552 from rfl]
  rw [show 565 = 286 + 279 from rfl]
  refine range_filter_step pq14.1 ?_
  rw [show 4004 + 286 = 4290 from rfl, show 552 + 37 = 589 from rfl]
  have h15 : (primesAsc.drop 589).take 30 = primesAsc.drop 589 := List.take_of_length_le (by decide +kernel)
  rw [pq15.1, h15]

private theorem list_cert : ((List.range (4568 + 1)).filter (fun p => decide p.Prime)).reverse = primes := by
  rw [← primes_eq]
  exact congrArg List.reverse <| List.filter_congr fun t ht =>
    Bool.eq_iff_iff.mpr (by simpa using (quick_spec (n := t) (by have := List.mem_range.mp ht; omega)).symm)

private theorem small_card : (Nat.primesLE 4568).card = 619 := by
  let l := ((List.range (4568 + 1)).filter (fun p => decide p.Prime)).reverse
  have hn : l.Nodup := List.nodup_reverse.mpr (List.nodup_range.filter _)
  have heq : Nat.primesLE 4568 = l.toFinset := by
    ext n; simp [l, Nat.mem_primesLE]; omega
  rw [heq, List.toFinset_card_of_nodup hn]
  change ((List.range (4568 + 1)).filter (fun p => decide p.Prime)).reverse.length = 619
  rw [list_cert]
  decide +kernel

/- Legendre sieve certificates for the first rank. -/

private def phi : List ℕ → ℕ → ℕ
  | [], t => t
  | p :: ps, t => if t < p then (if t = 0 then 0 else 1) else phi ps t - phi ps (t / p)

private theorem foldr_eq_phi (ps : List ℕ) (t : ℕ) :
    ps.foldr (fun (p : ℕ) (f : ℕ → ℕ) (t : ℕ) =>
      if t < p then (if t = 0 then 0 else 1) else f t - f (t / p)) id t = phi ps t := by
  induction ps generalizing t with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldr_cons, phi]
    split_ifs <;> simp [ih]

private theorem blt_false {a b : ℕ} (h : Nat.blt a b = false) : ¬ a < b := by
  intro hlt
  have ht : Nat.blt a b = true := Nat.blt_eq.mpr hlt
  rw [h] at ht
  exact Bool.noConfusion ht

private def nz : ℕ → ℕ | 0 => 0 | _ => 1

private theorem nz_eq (t : ℕ) : nz t = if t = 0 then 0 else 1 := by
  cases t <;> rfl

private def phi3 (t : ℕ) : ℕ := (t + 1) / 2 - (t / 3 + 1) / 2

private def phi5 (t : ℕ) : ℕ :=
  match Nat.blt t 5 with | true => nz t | false => phi3 t - phi3 (t / 5)

private def phi7 (t : ℕ) : ℕ :=
  match Nat.blt t 7 with | true => nz t | false => phi5 t - phi5 (t / 7)

private def phi11 (t : ℕ) : ℕ :=
  match Nat.blt t 11 with | true => nz t | false => phi7 t - phi7 (t / 11)

private theorem phi2_eq (t : ℕ) : phi [2] t = (t + 1) / 2 := by
  simp only [phi]; split_ifs <;> omega

private theorem phi3_eq (t : ℕ) : phi [3, 2] t = phi3 t := by
  change (if t < 3 then (if t = 0 then 0 else 1) else phi [2] t - phi [2] (t / 3)) = phi3 t
  rw [phi2_eq, phi2_eq]; unfold phi3; split_ifs <;> omega

private theorem phi5_eq (t : ℕ) : phi [5, 3, 2] t = phi5 t := by
  change (if t < 5 then (if t = 0 then 0 else 1) else phi [3, 2] t - phi [3, 2] (t / 5)) = phi5 t
  rw [phi3_eq, phi3_eq]; unfold phi5
  cases h : Nat.blt t 5
  · rw [if_neg (blt_false h)]
  · rw [if_pos (Nat.blt_eq.mp h), nz_eq]

private theorem phi7_eq (t : ℕ) : phi [7, 5, 3, 2] t = phi7 t := by
  change (if t < 7 then (if t = 0 then 0 else 1) else phi [5, 3, 2] t - phi [5, 3, 2] (t / 7)) = phi7 t
  rw [phi5_eq, phi5_eq]; unfold phi7
  cases h : Nat.blt t 7
  · rw [if_neg (blt_false h)]
  · rw [if_pos (Nat.blt_eq.mp h), nz_eq]

private theorem phi11_eq (t : ℕ) : phi [11, 7, 5, 3, 2] t = phi11 t := by
  change (if t < 11 then (if t = 0 then 0 else 1) else phi [7, 5, 3, 2] t - phi [7, 5, 3, 2] (t / 11)) = phi11 t
  rw [phi7_eq, phi7_eq]; unfold phi11
  cases h : Nat.blt t 11
  · rw [if_neg (blt_false h)]
  · rw [if_pos (Nat.blt_eq.mp h), nz_eq]

private def phiH : List ℕ → ℕ → ℕ
  | [], t => phi11 t
  | p :: ps, t =>
    match Nat.blt t p with
    | true => nz t
    | false => match ps with
      | [] => phi11 t - phi11 (t / p)
      | q :: _ =>
        match Nat.blt t (p * q) with
        | true => phiH ps t - 1
        | false => phiH ps t - phiH ps (t / p)

private theorem phiH_eq (ps : List ℕ) (t : ℕ) : phiH ps t = phi (ps ++ [11, 7, 5, 3, 2]) t := by
  induction ps generalizing t with
  | nil => exact (phi11_eq t).symm
  | cons p ps ih =>
    simp only [phiH, List.cons_append, phi]
    cases h1 : Nat.blt t p
    · have hge : ¬ t < p := blt_false h1
      rw [if_neg hge]
      cases ps with
      | nil => simp [phi11_eq]
      | cons q rest =>
        simp only [List.cons_append]
        cases h2 : Nat.blt t (p * q)
        · exact congrArg₂ (· - ·) (ih t) (ih (t / p))
        · have hlt : t < p * q := Nat.blt_eq.mp h2
          rw [ih t]
          have hpos : 0 < p := by
            by_contra! hp0
            have : p = 0 := by omega
            subst this; simp at hlt
          have hq1 : t / p ≠ 0 := by intro h0; have := Nat.div_eq_zero_iff.mp h0; omega
          have hq2 : t / p < q := (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [mul_comm]; exact hlt)
          simp [phi, hq2, hq1]
    · rw [if_pos (Nat.blt_eq.mp h1), nz_eq]

private def sumTerms : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: ps, N => phiH ps (N / p) + sumTerms ps N

private theorem phiH_eq_sub (ps : List ℕ) (N : ℕ) (h : ∀ p ∈ ps, p ≤ N) :
    phiH ps N = phi11 N - sumTerms ps N := by
  rw [phiH_eq]
  induction ps with
  | nil => simp [sumTerms, phi11_eq]
  | cons p ps ih =>
    have hp : p ≤ N := h p List.mem_cons_self
    have hps : ∀ q ∈ ps, q ≤ N := fun q hq => h q (List.mem_cons_of_mem p hq)
    simp only [List.cons_append, phi, not_lt.mpr hp, ↓reduceIte, sumTerms]
    rw [ih hps, ← phiH_eq, Nat.sub_sub, Nat.add_comm]

private def sumChunk (ps : List ℕ) (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => match ps with
    | [] => 0
    | p :: ps' => phiH ps' (N / p) + sumChunk ps' N k

private theorem sumTerms_split (ps : List ℕ) (N k : ℕ) :
    sumTerms ps N = sumChunk ps N k + sumTerms (ps.drop k) N := by
  induction k generalizing ps with
  | zero => simp [sumChunk]
  | succ k ih =>
    cases ps with
    | nil => simp [sumTerms, sumChunk]
    | cons p ps' =>
      simp only [sumTerms, sumChunk, List.drop_succ_cons]
      rw [ih ps', Nat.add_assoc]

private theorem hi_le : hi.all (· ≤ 20868472) = true := by decide +kernel
private theorem hi_drop_end : hi.drop 614 = [] := by decide +kernel

private def ck0 : PLift (sumChunk (hi.drop 0) 20868472 17 = 294) := ⟨by decide +kernel⟩
private def ck1 : PLift (sumChunk (hi.drop 17) 20868472 17 = 898) := ⟨by decide +kernel⟩
private def ck2 : PLift (sumChunk (hi.drop 34) 20868472 17 = 1502) := ⟨by decide +kernel⟩
private def ck3 : PLift (sumChunk (hi.drop 51) 20868472 18 = 2305) := ⟨by decide +kernel⟩
private def ck4 : PLift (sumChunk (hi.drop 69) 20868472 18 = 2998) := ⟨by decide +kernel⟩
private def ck5 : PLift (sumChunk (hi.drop 87) 20868472 18 = 3790) := ⟨by decide +kernel⟩
private def ck6 : PLift (sumChunk (hi.drop 105) 20868472 19 = 4879) := ⟨by decide +kernel⟩
private def ck7 : PLift (sumChunk (hi.drop 124) 20868472 19 = 5738) := ⟨by decide +kernel⟩
private def ck8 : PLift (sumChunk (hi.drop 143) 20868472 20 = 7107) := ⟨by decide +kernel⟩
private def ck9 : PLift (sumChunk (hi.drop 163) 20868472 20 = 8256) := ⟨by decide +kernel⟩
private def ck10 : PLift (sumChunk (hi.drop 183) 20868472 20 = 9595) := ⟨by decide +kernel⟩
private def ck11 : PLift (sumChunk (hi.drop 203) 20868472 21 = 11466) := ⟨by decide +kernel⟩
private def ck12 : PLift (sumChunk (hi.drop 224) 20868472 21 = 12855) := ⟨by decide +kernel⟩
private def ck13 : PLift (sumChunk (hi.drop 245) 20868472 22 = 15364) := ⟨by decide +kernel⟩
private def ck14 : PLift (sumChunk (hi.drop 267) 20868472 22 = 17310) := ⟨by decide +kernel⟩
private def ck15 : PLift (sumChunk (hi.drop 289) 20868472 22 = 19680) := ⟨by decide +kernel⟩
private def ck16 : PLift (sumChunk (hi.drop 311) 20868472 22 = 22139) := ⟨by decide +kernel⟩
private def ck17 : PLift (sumChunk (hi.drop 333) 20868472 21 = 23816) := ⟨by decide +kernel⟩
private def ck18 : PLift (sumChunk (hi.drop 354) 20868472 21 = 26949) := ⟨by decide +kernel⟩
private def ck19 : PLift (sumChunk (hi.drop 375) 20868472 21 = 30065) := ⟨by decide +kernel⟩
private def ck20 : PLift (sumChunk (hi.drop 396) 20868472 21 = 34375) := ⟨by decide +kernel⟩
private def ck21 : PLift (sumChunk (hi.drop 417) 20868472 20 = 37342) := ⟨by decide +kernel⟩
private def ck22 : PLift (sumChunk (hi.drop 437) 20868472 18 = 38040) := ⟨by decide +kernel⟩
private def ck23 : PLift (sumChunk (hi.drop 455) 20868472 17 = 40910) := ⟨by decide +kernel⟩
private def ck24 : PLift (sumChunk (hi.drop 472) 20868472 16 = 43921) := ⟨by decide +kernel⟩
private def ck25 : PLift (sumChunk (hi.drop 488) 20868472 14 = 44084) := ⟨by decide +kernel⟩
private def ck26 : PLift (sumChunk (hi.drop 502) 20868472 13 = 46327) := ⟨by decide +kernel⟩
private def ck27 : PLift (sumChunk (hi.drop 515) 20868472 11 = 44658) := ⟨by decide +kernel⟩
private def ck28 : PLift (sumChunk (hi.drop 526) 20868472 10 = 46427) := ⟨by decide +kernel⟩
private def ck29 : PLift (sumChunk (hi.drop 536) 20868472 9 = 47014) := ⟨by decide +kernel⟩
private def ck30 : PLift (sumChunk (hi.drop 545) 20868472 8 = 47420) := ⟨by decide +kernel⟩
private def ck31 : PLift (sumChunk (hi.drop 553) 20868472 6 = 40637) := ⟨by decide +kernel⟩
private def ck32 : PLift (sumChunk (hi.drop 559) 20868472 6 = 45404) := ⟨by decide +kernel⟩
private def ck33 : PLift (sumChunk (hi.drop 565) 20868472 7 = 61211) := ⟨by decide +kernel⟩
private def ck34 : PLift (sumChunk (hi.drop 572) 20868472 9 = 102302) := ⟨by decide +kernel⟩
private def ck35 : PLift (sumChunk (hi.drop 581) 20868472 11 = 192994) := ⟨by decide +kernel⟩
private def ck36 : PLift (sumChunk (hi.drop 592) 20868472 22 = 1874688) := ⟨by decide +kernel⟩

private theorem sum_all : sumTerms hi 20868472 = 3014760 := by
  have h0 : hi = hi.drop 0 := rfl
  rw [h0]
  rw [sumTerms_split _ _ 17, ck0.1, List.drop_drop, show 0 + 17 = 17 from rfl]
  rw [sumTerms_split _ _ 17, ck1.1, List.drop_drop, show 17 + 17 = 34 from rfl]
  rw [sumTerms_split _ _ 17, ck2.1, List.drop_drop, show 34 + 17 = 51 from rfl]
  rw [sumTerms_split _ _ 18, ck3.1, List.drop_drop, show 51 + 18 = 69 from rfl]
  rw [sumTerms_split _ _ 18, ck4.1, List.drop_drop, show 69 + 18 = 87 from rfl]
  rw [sumTerms_split _ _ 18, ck5.1, List.drop_drop, show 87 + 18 = 105 from rfl]
  rw [sumTerms_split _ _ 19, ck6.1, List.drop_drop, show 105 + 19 = 124 from rfl]
  rw [sumTerms_split _ _ 19, ck7.1, List.drop_drop, show 124 + 19 = 143 from rfl]
  rw [sumTerms_split _ _ 20, ck8.1, List.drop_drop, show 143 + 20 = 163 from rfl]
  rw [sumTerms_split _ _ 20, ck9.1, List.drop_drop, show 163 + 20 = 183 from rfl]
  rw [sumTerms_split _ _ 20, ck10.1, List.drop_drop, show 183 + 20 = 203 from rfl]
  rw [sumTerms_split _ _ 21, ck11.1, List.drop_drop, show 203 + 21 = 224 from rfl]
  rw [sumTerms_split _ _ 21, ck12.1, List.drop_drop, show 224 + 21 = 245 from rfl]
  rw [sumTerms_split _ _ 22, ck13.1, List.drop_drop, show 245 + 22 = 267 from rfl]
  rw [sumTerms_split _ _ 22, ck14.1, List.drop_drop, show 267 + 22 = 289 from rfl]
  rw [sumTerms_split _ _ 22, ck15.1, List.drop_drop, show 289 + 22 = 311 from rfl]
  rw [sumTerms_split _ _ 22, ck16.1, List.drop_drop, show 311 + 22 = 333 from rfl]
  rw [sumTerms_split _ _ 21, ck17.1, List.drop_drop, show 333 + 21 = 354 from rfl]
  rw [sumTerms_split _ _ 21, ck18.1, List.drop_drop, show 354 + 21 = 375 from rfl]
  rw [sumTerms_split _ _ 21, ck19.1, List.drop_drop, show 375 + 21 = 396 from rfl]
  rw [sumTerms_split _ _ 21, ck20.1, List.drop_drop, show 396 + 21 = 417 from rfl]
  rw [sumTerms_split _ _ 20, ck21.1, List.drop_drop, show 417 + 20 = 437 from rfl]
  rw [sumTerms_split _ _ 18, ck22.1, List.drop_drop, show 437 + 18 = 455 from rfl]
  rw [sumTerms_split _ _ 17, ck23.1, List.drop_drop, show 455 + 17 = 472 from rfl]
  rw [sumTerms_split _ _ 16, ck24.1, List.drop_drop, show 472 + 16 = 488 from rfl]
  rw [sumTerms_split _ _ 14, ck25.1, List.drop_drop, show 488 + 14 = 502 from rfl]
  rw [sumTerms_split _ _ 13, ck26.1, List.drop_drop, show 502 + 13 = 515 from rfl]
  rw [sumTerms_split _ _ 11, ck27.1, List.drop_drop, show 515 + 11 = 526 from rfl]
  rw [sumTerms_split _ _ 10, ck28.1, List.drop_drop, show 526 + 10 = 536 from rfl]
  rw [sumTerms_split _ _ 9, ck29.1, List.drop_drop, show 536 + 9 = 545 from rfl]
  rw [sumTerms_split _ _ 8, ck30.1, List.drop_drop, show 545 + 8 = 553 from rfl]
  rw [sumTerms_split _ _ 6, ck31.1, List.drop_drop, show 553 + 6 = 559 from rfl]
  rw [sumTerms_split _ _ 6, ck32.1, List.drop_drop, show 559 + 6 = 565 from rfl]
  rw [sumTerms_split _ _ 7, ck33.1, List.drop_drop, show 565 + 7 = 572 from rfl]
  rw [sumTerms_split _ _ 9, ck34.1, List.drop_drop, show 572 + 9 = 581 from rfl]
  rw [sumTerms_split _ _ 11, ck35.1, List.drop_drop, show 581 + 11 = 592 from rfl]
  rw [sumTerms_split _ _ 22, ck36.1, List.drop_drop, show 592 + 22 = 614 from rfl]
  rw [hi_drop_end]; rfl

theorem child_value : OMA.R_OeisA247824_conjecture_2_R1_H1_R1.H1 := by
  unfold OMA.R_OeisA247824_conjecture_2_R1_H1_R1.H1
  rw [foldr_eq_phi, list_cert, small_card, primes, ← phiH_eq]
  rw [phiH_eq_sub hi 20868472 (fun p hp => by simpa using List.all_eq_true.mp hi_le p hp), sum_all]
  decide +kernel

end A247824Checked

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R1_H1_R1.H1 :=
  A247824Checked.child_value
