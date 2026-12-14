import OMAReductions.R_oeis_a342839_R1

/-!
# Step H3 of oeis-a342839.R1: finite verification for `k < 4000000`

We verify `2 * π (4 * 11895) < π (3 * 11895) + π (5 * 11895)`,
`∀ k, 11895 < k → k < 4000000 → ¬ (2 * π (4 * k) < π (3 * k) + π (5 * k))`, and
`Nat.count (fun k => 2 * π (4 * k) < π (3 * k) + π (5 * k)) 4000000 = 876`.

For `k < 20000` (`5 * k < 100000`), we compute exact prime indicators via a base-16
geometric-series odd sieve and stream-count all reversals.
For `20000 ≤ k < 4000000` (`5 * k ≤ 20000000`), we use a wheel-30 base-16 carry-free
geometric-series sieve over `(7680, 20160000]` and three-pointer streaming over coarse
prime-counting prefix sums at resolutions `D = 60, 240, 960, 3840`.
-/

-- Credit: @Jakeybakeypants

namespace OMA.P_oeis_a342839_R1_H3

open scoped Nat.Prime

def q0 : List ℕ := [
  3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
  101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
  229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317
]

def q1 : List (ℕ × ℕ) := [
  (7, 4), (11, 7), (13, 10), (17, 4), (19, 7), (23, 10), (29, 1), (31, 30), (37, 21), (41, 26), (43, 33), (47, 11), (53, 23), (59, 2), (61, 59), (67, 38),
  (71, 45), (73, 56), (79, 29), (83, 36), (89, 3), (97, 55), (101, 64), (103, 79), (107, 25), (109, 40), (113, 49), (127, 72), (131, 83), (137, 32), (139, 51), (149, 5),
  (151, 146), (157, 89), (163, 125), (167, 39), (173, 75), (179, 6), (181, 175), (191, 121), (193, 148), (197, 46), (199, 73), (211, 204), (223, 171), (227, 53), (229, 84), (233, 101),
  (239, 8), (241, 233), (251, 159), (257, 60), (263, 114), (269, 9), (271, 262), (277, 157), (281, 178), (283, 217), (293, 127), (307, 174), (311, 197), (313, 240), (317, 74), (331, 320),
  (337, 191), (347, 81), (349, 128), (353, 153), (359, 12), (367, 208), (373, 286), (379, 139), (383, 166), (389, 13), (397, 225), (401, 254), (409, 150), (419, 14), (421, 407), (431, 273),
  (433, 332), (439, 161), (443, 192), (449, 15), (457, 259), (461, 292), (463, 355), (467, 109), (479, 16), (487, 276), (491, 311), (499, 183), (503, 218), (509, 17), (521, 330), (523, 401),
  (541, 523), (547, 310), (557, 130), (563, 244), (569, 19), (571, 552), (577, 327), (587, 137), (593, 257), (599, 20), (601, 581), (607, 344), (613, 470), (617, 144), (619, 227), (631, 610),
  (641, 406), (643, 493), (647, 151), (653, 283), (659, 22), (661, 639), (673, 516), (677, 158), (683, 296), (691, 668), (701, 444), (709, 260), (719, 24), (727, 412), (733, 562), (739, 271),
  (743, 322), (751, 726), (757, 429), (761, 482), (769, 282), (773, 335), (787, 446), (797, 186), (809, 27), (811, 784), (821, 520), (823, 631), (827, 193), (829, 304), (839, 28), (853, 654),
  (857, 200), (859, 315), (863, 374), (877, 497), (881, 558), (883, 677), (887, 207), (907, 514), (911, 577), (919, 337), (929, 31), (937, 531), (941, 596), (947, 221), (953, 413), (967, 548),
  (971, 615), (977, 228), (983, 426), (991, 958), (997, 565), (1009, 370), (1013, 439), (1019, 34), (1021, 987), (1031, 653), (1033, 792), (1039, 381), (1049, 35), (1051, 1016), (1061, 672), (1063, 815),
  (1069, 392), (1087, 616), (1091, 691), (1093, 838), (1097, 256), (1103, 478), (1109, 37), (1117, 633), (1123, 861), (1129, 414), (1151, 729), (1153, 884), (1163, 504), (1171, 1132), (1181, 748), (1187, 277),
  (1193, 517), (1201, 1161), (1213, 930), (1217, 284), (1223, 530), (1229, 41), (1231, 1190), (1237, 701), (1249, 458), (1259, 42), (1277, 298), (1279, 469), (1283, 556), (1289, 43), (1291, 1248), (1297, 735),
  (1301, 824), (1303, 999), (1307, 305), (1319, 44), (1321, 1277), (1327, 752), (1361, 862), (1367, 319), (1373, 595), (1381, 1335), (1399, 513), (1409, 47), (1423, 1091), (1427, 333), (1429, 524), (1433, 621),
  (1439, 48), (1447, 820), (1451, 919), (1453, 1114), (1459, 535), (1471, 1422), (1481, 938), (1483, 1137), (1487, 347), (1489, 546), (1493, 647), (1499, 50), (1511, 957), (1523, 660), (1531, 1480), (1543, 1183),
  (1549, 568), (1553, 673), (1559, 52), (1567, 888), (1571, 995), (1579, 579), (1583, 686), (1597, 905), (1601, 1014), (1607, 375), (1609, 590), (1613, 699), (1619, 54), (1621, 1567), (1627, 922), (1637, 382),
  (1657, 939), (1663, 1275), (1667, 389), (1669, 612), (1693, 1298), (1697, 396), (1699, 623), (1709, 57), (1721, 1090), (1723, 1321), (1733, 751), (1741, 1683), (1747, 990), (1753, 1344), (1759, 645), (1777, 1007),
  (1783, 1367), (1787, 417), (1789, 656), (1801, 1741), (1811, 1147), (1823, 790), (1831, 1770), (1847, 431), (1861, 1799), (1867, 1058), (1871, 1185), (1873, 1436), (1877, 438), (1879, 689), (1889, 63), (1901, 1204),
  (1907, 445), (1913, 829), (1931, 1223), (1933, 1482), (1949, 65), (1951, 1886), (1973, 855), (1979, 66), (1987, 1126), (1993, 1528), (1997, 466), (1999, 733), (2003, 868), (2011, 1944), (2017, 1143), (2027, 473),
  (2029, 744), (2039, 68), (2053, 1574), (2063, 894), (2069, 69), (2081, 1318), (2083, 1597), (2087, 487), (2089, 766), (2099, 70), (2111, 1337), (2113, 1620), (2129, 71), (2131, 2060), (2137, 1211), (2141, 1356),
  (2143, 1643), (2153, 933), (2161, 2089), (2179, 799), (2203, 1689), (2207, 515), (2213, 959), (2221, 2147), (2237, 522), (2239, 821), (2243, 972), (2251, 2176), (2267, 529), (2269, 832), (2273, 985), (2281, 2205),
  (2287, 1296), (2293, 1758), (2297, 536), (2309, 77), (2311, 2234), (2333, 1011), (2339, 78), (2341, 2263), (2347, 1330), (2351, 1489), (2357, 550), (2371, 2292), (2377, 1347), (2381, 1508), (2383, 1827), (2389, 876),
  (2393, 1037), (2399, 80), (2411, 1527), (2417, 564), (2423, 1050), (2437, 1381), (2441, 1546), (2447, 571), (2459, 82), (2467, 1398), (2473, 1896), (2477, 578), (2503, 1919), (2521, 2437), (2531, 1603), (2539, 931),
  (2543, 1102), (2549, 85), (2551, 2466), (2557, 1449), (2579, 86), (2591, 1641), (2593, 1988), (2609, 87), (2617, 1483), (2621, 1660), (2633, 1141), (2647, 1500), (2657, 620), (2659, 975), (2663, 1154), (2671, 2582),
  (2677, 1517), (2683, 2057), (2687, 627), (2689, 986), (2693, 1167), (2699, 90), (2707, 1534), (2711, 1717), (2713, 2080), (2719, 997), (2729, 91), (2731, 2640), (2741, 1736), (2749, 1008), (2753, 1193), (2767, 1568),
  (2777, 648), (2789, 93), (2791, 2698), (2797, 1585), (2801, 1774), (2803, 2149), (2819, 94), (2833, 2172), (2837, 662), (2843, 1232), (2851, 2756), (2857, 1619), (2861, 1812), (2879, 96), (2887, 1636), (2897, 676),
  (2903, 1258), (2909, 97), (2917, 1653), (2927, 683), (2939, 98), (2953, 2264), (2957, 690), (2963, 1284), (2969, 99), (2971, 2872), (2999, 100), (3001, 2901), (3011, 1907), (3019, 1107), (3023, 1310), (3037, 1721),
  (3041, 1926), (3049, 1118), (3061, 2959), (3067, 1738), (3079, 1129), (3083, 1336), (3089, 103), (3109, 1140), (3119, 104), (3121, 3017), (3137, 732), (3163, 2425), (3167, 739), (3169, 1162), (3181, 3075), (3187, 1806),
  (3191, 2021), (3203, 1388), (3209, 107), (3217, 1823), (3221, 2040), (3229, 1184), (3251, 2059), (3253, 2494), (3257, 760), (3259, 1195), (3271, 3162), (3299, 110), (3301, 3191), (3307, 1874), (3313, 2540), (3319, 1217),
  (3323, 1440), (3329, 111), (3331, 3220), (3343, 2563), (3347, 781), (3359, 112), (3361, 3249), (3371, 2135), (3373, 2586), (3389, 113), (3391, 3278), (3407, 795), (3413, 1479), (3433, 2632), (3449, 115), (3457, 1959),
  (3461, 2192), (3463, 2655), (3467, 809), (3469, 1272), (3491, 2211), (3499, 1283), (3511, 3394), (3517, 1993), (3527, 823), (3529, 1294), (3533, 1531), (3539, 118), (3541, 3423), (3547, 2010), (3557, 830), (3559, 1305),
  (3571, 3452), (3581, 2268), (3583, 2747), (3593, 1557), (3607, 2044), (3613, 2770), (3617, 844), (3623, 1570), (3631, 3510), (3637, 2061), (3643, 2793), (3659, 122), (3671, 2325), (3673, 2816), (3677, 858), (3691, 3568),
  (3697, 2095), (3701, 2344), (3709, 1360), (3719, 124), (3727, 2112), (3733, 2862), (3739, 1371), (3761, 2382), (3767, 879), (3769, 1382), (3779, 126), (3793, 2908), (3797, 886), (3803, 1648), (3821, 2420), (3823, 2931),
  (3833, 1661), (3847, 2180), (3851, 2439), (3853, 2954), (3863, 1674), (3877, 2197), (3881, 2458), (3889, 1426), (3907, 2214), (3911, 2477), (3917, 914), (3919, 1437), (3923, 1700), (3929, 131), (3931, 3800), (3943, 3023),
  (3947, 921), (3967, 2248), (3989, 133), (4001, 2534), (4003, 3069), (4007, 935), (4013, 1739), (4019, 134), (4021, 3887), (4027, 2282), (4049, 135), (4051, 3916), (4057, 2299), (4073, 1765), (4079, 136), (4091, 2591),
  (4093, 3138), (4099, 1503), (4111, 3974), (4127, 963), (4129, 1514), (4133, 1791), (4139, 138), (4153, 3184), (4157, 970), (4159, 1525), (4177, 2367), (4201, 4061), (4211, 2667), (4217, 984), (4219, 1547), (4229, 141),
  (4231, 4090), (4241, 2686), (4243, 3253), (4253, 1843), (4259, 142), (4261, 4119), (4271, 2705), (4273, 3276), (4283, 1856), (4289, 143), (4297, 2435), (4327, 2452), (4337, 1012), (4339, 1591), (4349, 145), (4357, 2469),
  (4363, 3345), (4373, 1895), (4391, 2781), (4397, 1026), (4409, 147), (4421, 2800), (4423, 3391), (4441, 4293), (4447, 2520), (4451, 2819), (4457, 1040), (4463, 1934), (4481, 2838), (4483, 3437)
]

def q2 (bound n : ℕ) : Bool :=
  (List.range' 2 (bound - 1)).any (fun d => Nat.blt d n && Nat.beq (n % d) 0)

def q3 : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: xs => Nat.blt a b && q3 (b :: xs)

def q4 (bound : ℕ) : List ℕ → List ℕ → Bool
  | [], _ => true
  | q :: qs, [] => q2 bound q && q4 bound qs []
  | q :: qs, p :: pt =>
    match Nat.beq q p with
    | true => q4 bound qs pt
    | false => q2 bound q && q4 bound qs (p :: pt)

private lemma q5 (bound : ℕ) : ∀ (qs ps : List ℕ),
    q4 bound qs ps = true → ∀ q ∈ qs, q2 bound q = true ∨ q ∈ ps
  | [], _, _, _, hq => by simp at hq
  | q :: qs, [], hok, x, hx => by
    simp only [q4, Bool.and_eq_true] at hok
    rcases List.mem_cons.mp hx with rfl | hxs
    · exact Or.inl hok.1
    · exact q5 bound qs [] hok.2 x hxs
  | q :: qs, p :: pt, hok, x, hx => by
    simp only [q4] at hok
    cases heq : Nat.beq q p
    · rw [heq] at hok
      simp only [Bool.and_eq_true] at hok
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact Or.inl hok.1
      · exact q5 bound qs (p :: pt) hok.2 x hxs
    · rw [heq] at hok
      have hqp : q = p := Nat.beq_eq.mp heq
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact Or.inr (hqp ▸ List.mem_cons_self)
      · rcases q5 bound qs pt hok x hxs with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem p h)

private lemma q6 : ∀ l : List ℕ, q3 l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: xs, h => by
    simp only [q3, Bool.and_eq_true, Nat.blt_eq] at h
    have hpw := q6 (b :: xs) h.2
    refine List.pairwise_cons.mpr ⟨?_, hpw⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxs
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp hpw).1 x hxs)

private lemma q7 {bound p : ℕ} (hp : p.Prime) : q2 bound p = false := by
  by_contra h
  have ht : q2 bound p = true := by cases hc : q2 bound p <;> simp_all
  simp only [q2, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at ht
  obtain ⟨d, hd, hlt, hmod⟩ := ht
  rw [List.mem_range'_1] at hd
  have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega

private lemma q8 {bound p : ℕ} (hb : 2 ≤ bound) (h3 : 3 ≤ p)
    (hle : p < (bound + 1) ^ 2) (hnd : q2 bound p = false) : p.Prime := by
  by_contra hnp
  have hmf_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hmf_lt : p.minFac < p := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => hnp (heq ▸ hmf_prime))
  have hmf_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hmf_le : p.minFac ≤ bound := by nlinarith
  have hmf_ge : 2 ≤ p.minFac := hmf_prime.two_le
  have htrue : q2 bound p = true := by
    simp only [q2, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]
    exact ⟨p.minFac, List.mem_range'_1.mpr ⟨by omega, by omega⟩, hmf_lt, Nat.mod_eq_zero_of_dvd hmf_dvd⟩
  rw [hnd] at htrue
  exact Bool.false_ne_true htrue

private lemma q9 (a : ℕ) (s : Finset ℕ) (h : ∀ p ∈ s, Nat.Coprime a p) :
    Nat.Coprime a (∏ p ∈ s, p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b t hb ih =>
    rw [Finset.prod_insert hb]
    exact (h b (Finset.mem_insert_self b t)).mul_right (ih (fun p hp => h p (Finset.mem_insert_of_mem hp)))

private lemma q10 (n : ℕ) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hd : ∀ p ∈ S, p ∣ n) : (∏ p ∈ S, p) ∣ n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_p : a.Prime := hp a (Finset.mem_insert_self a s)
    have ha_d : a ∣ n := hd a (Finset.mem_insert_self a s)
    have hs_d : (∏ p ∈ s, p) ∣ n := ih (fun p h => hp p (Finset.mem_insert_of_mem h))
      (fun p h => hd p (Finset.mem_insert_of_mem h))
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      apply q9
      intro p hps
      have hpp : p.Prime := hp p (Finset.mem_insert_of_mem hps)
      have hne : a ≠ p := fun heq => ha (heq ▸ hps)
      exact (Nat.coprime_primes ha_p hpp).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd ha_d hs_d

-- Prime list certificates for q0 and q1
private theorem q11 :
    q0.all (fun p => Nat.ble 3 p && Nat.ble p 317 && Nat.beq (p % 2) 1 && !q2 18 p) = true := by
  decide +kernel

private theorem q12 : q3 q0 = true := by decide +kernel

private theorem q13 :
    q4 18 ((List.range' 1 164).map (fun m => 2 * m + 1)) q0 = true := by
  decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q14 :
    q1.all (fun pi => Nat.ble 7 pi.1 && Nat.ble pi.1 4483 && Nat.beq ((30 * pi.2) % pi.1) 1 && !q2 67 pi.1) = true := by
  decide +kernel

private theorem q15 : q3 (q1.map Prod.fst) = true := by decide +kernel

def q16 : List ℕ :=
  ((List.range' 0 150).flatMap (fun m =>
    ([1, 7, 11, 13, 17, 19, 23, 29] : List ℕ).map (fun r => 30 * m + r))).filter
    (fun q => Nat.ble 7 q && Nat.ble q 4492)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q17 :
    q4 67 q16 (q1.map Prod.fst) = true := by
  decide +kernel

private lemma q18 : q0.Nodup :=
  (q6 q0 q12).imp (fun h => ne_of_lt h)

private lemma q19 {p : ℕ} (hp : p ∈ q0) :
    p.Prime ∧ 3 ≤ p ∧ p ≤ 317 ∧ p % 2 = 1 := by
  have h := List.all_eq_true.mp q11 p hp
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Bool.not_eq_true'] at h
  exact ⟨q8 (by norm_num) h.1.1.1 (by omega) h.2, h.1.1.1, h.1.1.2, h.1.2⟩

private lemma q20 {q : ℕ} (hq : q.Prime) (h3 : 3 ≤ q) (h330 : q ≤ 330) :
    q ∈ q0 := by
  have hodd : q % 2 = 1 := by rcases hq.eq_two_or_odd with rfl | h <;> omega
  have hmem : q ∈ (List.range' 1 164).map (fun m => 2 * m + 1) := by
    rw [List.mem_map]
    exact ⟨q / 2, List.mem_range'_1.mpr ⟨by omega, by omega⟩, by omega⟩
  rcases q5 18 _ _ q13 q hmem with hd | hp
  · exact absurd (q7 hq) (by rw [hd]; decide)
  · exact hp

def q21 (n : ℕ) : ℕ :=
  (q0.filter (fun p => decide (p ∣ n))).length

private lemma q22 {n : ℕ} (hlo : 318 ≤ n) (hhi : n < 331 ^ 2) (hodd : n % 2 = 1) :
    n.Prime ↔ q21 n = 0 := by
  unfold q21
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  constructor
  · intro hn p hp
    have ⟨_, h3, h317, _⟩ := q19 hp
    simp only [decide_eq_true_eq]
    intro hdvd
    rcases hn.eq_one_or_self_of_dvd p hdvd with h1 | hself <;> omega
  · intro hnone
    by_contra hnp
    have hq : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hqdvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hqsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hqle : n.minFac ≤ 330 := by nlinarith
    have hq3 : 3 ≤ n.minFac := by
      rcases hq.eq_two_or_odd with h2 | h
      · rw [h2] at hqdvd; omega
      · have := hq.two_le; omega
    have hmem := q20 hq hq3 hqle
    have hbad := hnone n.minFac hmem
    simp [hqdvd] at hbad

private lemma q23 {n : ℕ} (hpos : 0 < n) (hhi : n < 331 ^ 2) : q21 n < 16 := by
  unfold q21
  set L := q0.filter (fun p => decide (p ∣ n))
  have hnd : L.Nodup := q18.filter _
  set S : Finset ℕ := L.toFinset
  have hcard : S.card = L.length := List.toFinset_card_of_nodup hnd
  have hdvd : (∏ p ∈ S, p) ∣ n := by
    apply q10
    · intro p hp; have hm := List.mem_toFinset.mp hp; rw [List.mem_filter] at hm
      exact (q19 hm.1).1
    · intro p hp; have hm := List.mem_toFinset.mp hp; rw [List.mem_filter, decide_eq_true_eq] at hm
      exact hm.2
  have hle : ∏ p ∈ S, p ≤ n := Nat.le_of_dvd hpos hdvd
  have hpow : 3 ^ S.card ≤ ∏ p ∈ S, p := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod'
    intro p hp; have hm := List.mem_toFinset.mp hp; rw [List.mem_filter] at hm
    exact (q19 hm.1).2.1
  have hlt : 3 ^ S.card < 3 ^ 16 := by
    have : 331 ^ 2 < 3 ^ 16 := by norm_num
    omega
  rw [← hcard]
  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 3)).mp hlt

private lemma q24 : (q1.map Prod.fst).Nodup :=
  (q6 _ q15).imp (fun h => ne_of_lt h)

private lemma q25 {pi : ℕ × ℕ} (hpi : pi ∈ q1) :
    pi.1.Prime ∧ 7 ≤ pi.1 ∧ pi.1 ≤ 4483 ∧ (30 * pi.2) % pi.1 = 1 := by
  have h := List.all_eq_true.mp q14 pi hpi
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Bool.not_eq_true'] at h
  exact ⟨q8 (by norm_num) (by omega) (by omega) h.2, h.1.1.1, h.1.1.2, h.1.2⟩

private lemma q26 {p : ℕ} (hp : p ∈ q1.map Prod.fst) :
    p.Prime ∧ 7 ≤ p ∧ p ≤ 4483 := by
  obtain ⟨pi, hpi, rfl⟩ := List.mem_map.mp hp
  have ⟨h1, h2, h3, _⟩ := q25 hpi
  exact ⟨h1, h2, h3⟩

private lemma q27 {q : ℕ} (hq : q.Prime) (h7 : 7 ≤ q) :
    q % 30 ∈ ([1, 7, 11, 13, 17, 19, 23, 29] : List ℕ) := by
  have hnd2 : ¬ 2 ∣ q := fun h => by rcases hq.eq_one_or_self_of_dvd 2 h with h1 | h2 <;> omega
  have hnd3 : ¬ 3 ∣ q := fun h => by rcases hq.eq_one_or_self_of_dvd 3 h with h1 | h2 <;> omega
  have hnd5 : ¬ 5 ∣ q := fun h => by rcases hq.eq_one_or_self_of_dvd 5 h with h1 | h2 <;> omega
  set r := q % 30
  have hr : r < 30 := Nat.mod_lt q (by norm_num)
  have hq30 : q = 30 * (q / 30) + r := (Nat.div_add_mod q 30).symm
  have h2 : r % 2 ≠ 0 := by intro h; exact hnd2 ⟨15 * (q / 30) + r / 2, by omega⟩
  have h3 : r % 3 ≠ 0 := by intro h; exact hnd3 ⟨10 * (q / 30) + r / 3, by omega⟩
  have h5 : r % 5 ≠ 0 := by intro h; exact hnd5 ⟨6 * (q / 30) + r / 5, by omega⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  have hfin : ∀ m : Fin 30, m.1 % 2 ≠ 0 → m.1 % 3 ≠ 0 → m.1 % 5 ≠ 0 →
      m.1 = 1 ∨ m.1 = 7 ∨ m.1 = 11 ∨ m.1 = 13 ∨ m.1 = 17 ∨ m.1 = 19 ∨ m.1 = 23 ∨ m.1 = 29 := by decide
  exact hfin ⟨r, hr⟩ h2 h3 h5

private lemma q28 {q : ℕ} (hq : q.Prime) (h7 : 7 ≤ q) (h4492 : q ≤ 4492) :
    q ∈ q1.map Prod.fst := by
  have hmem : q ∈ q16 := by
    unfold q16
    rw [List.mem_filter, List.mem_flatMap]
    refine ⟨⟨q / 30, List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩, ?_⟩, ?_⟩
    · rw [List.mem_map]
      exact ⟨q % 30, q27 hq h7, by omega⟩
    · simp only [Bool.and_eq_true, Nat.ble_eq]; exact ⟨h7, h4492⟩
  rcases q5 67 _ _ q17 q hmem with hd | hp
  · exact absurd (q7 hq) (by rw [hd]; decide)
  · exact hp

def q29 (n : ℕ) : ℕ :=
  ((q1.map Prod.fst).filter (fun p => decide (p ∣ n))).length

private lemma q30 {n : ℕ} (hlo : 4484 ≤ n) (hhi : n < 4493 ^ 2)
    (hr : n % 30 ∈ ([1, 7, 11, 13, 17, 19, 23, 29] : List ℕ)) :
    n.Prime ↔ q29 n = 0 := by
  unfold q29
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  constructor
  · intro hn p hp
    have ⟨_, h7, h4483⟩ := q26 hp
    simp only [decide_eq_true_eq]
    intro hdvd
    rcases hn.eq_one_or_self_of_dvd p hdvd with h1 | hself <;> omega
  · intro hnone
    by_contra hnp
    have hq : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hqdvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hqsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hqle : n.minFac ≤ 4492 := by nlinarith
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    have hnd2 : ¬ 2 ∣ n := by intro ⟨k, hk⟩; omega
    have hnd3 : ¬ 3 ∣ n := by intro ⟨k, hk⟩; omega
    have hnd5 : ¬ 5 ∣ n := by intro ⟨k, hk⟩; omega
    have hq7 : 7 ≤ n.minFac := by
      have h2 := hq.two_le
      by_contra hlt
      have hcases : n.minFac = 2 ∨ n.minFac = 3 ∨ n.minFac = 4 ∨ n.minFac = 5 ∨ n.minFac = 6 := by omega
      rcases hcases with h | h | h | h | h
      · exact hnd2 (h ▸ hqdvd)
      · exact hnd3 (h ▸ hqdvd)
      · exact absurd (h ▸ hq) (by decide)
      · exact hnd5 (h ▸ hqdvd)
      · exact absurd (h ▸ hq) (by decide)
    have hmem := q28 hq hq7 hqle
    have hbad := hnone n.minFac hmem
    simp [hqdvd] at hbad

private lemma q31 {n : ℕ} (hpos : 0 < n) (hhi : n < 4493 ^ 2) : q29 n < 16 := by
  unfold q29
  set L := (q1.map Prod.fst).filter (fun p => decide (p ∣ n))
  have hnd : L.Nodup := q24.filter _
  set S : Finset ℕ := L.toFinset
  have hcard : S.card = L.length := List.toFinset_card_of_nodup hnd
  have hdvd : (∏ p ∈ S, p) ∣ n := by
    apply q10
    · intro p hp; have hm := List.mem_toFinset.mp hp; rw [List.mem_filter] at hm
      exact (q26 hm.1).1
    · intro p hp; have hm := List.mem_toFinset.mp hp; rw [List.mem_filter, decide_eq_true_eq] at hm
      exact hm.2
  have hle : ∏ p ∈ S, p ≤ n := Nat.le_of_dvd hpos hdvd
  have hpow : 7 ^ S.card ≤ ∏ p ∈ S, p := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod'
    intro p hp; have hm := List.mem_toFinset.mp hp; rw [List.mem_filter] at hm
    exact (q26 hm.1).2.1
  have hlt : 7 ^ S.card < 7 ^ 16 := by
    have : 4493 ^ 2 < 7 ^ 16 := by norm_num
    omega
  rw [← hcard]
  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 7)).mp hlt

-- Base-16 geometric series and encoding
private lemma q32 (p m : ℕ) (hp : 0 < p) :
    (∑ j ∈ Finset.range m, 16 ^ (j * p)) * (16 ^ p - 1) = 16 ^ (m * p) - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have h1 : 1 ≤ 16 ^ (m * p) := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 1 ≤ 16 ^ p := Nat.one_le_pow _ _ (by norm_num)
    have h3 : 16 ^ (m * p) * 16 ^ p = 16 ^ ((m + 1) * p) := by
      rw [← pow_add]; congr 1; ring
    have h4 : 1 ≤ 16 ^ ((m + 1) * p) := Nat.one_le_pow _ _ (by norm_num)
    have h5 : 16 ^ (m * p) ≤ 16 ^ ((m + 1) * p) :=
      Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    rw [Nat.mul_sub_left_distrib, mul_one, h3]
    omega

private lemma q33 (p m : ℕ) (hp : 0 < p) :
    (16 ^ (m * p) - 1) / (16 ^ p - 1) = ∑ j ∈ Finset.range m, 16 ^ (j * p) := by
  have hpos : 0 < 16 ^ p - 1 := by
    have : 16 ^ 1 ≤ 16 ^ p := Nat.pow_le_pow_right (by norm_num) hp
    omega
  rw [← q32 p m hp, Nat.mul_div_cancel _ hpos]

private lemma q34 (B p r : ℕ) (hp : 0 < p) (hr_lt : r < p) :
    (match Nat.ble B r with
      | true => 0
      | false => 16 ^ r * ((16 ^ (((B - 1 - r) / p + 1) * p) - 1) / (16 ^ p - 1))) =
      ∑ i ∈ (Finset.range B).filter (fun i => i % p = r), 16 ^ i := by
  cases hle : Nat.ble B r
  · dsimp only
    have hrb : r < B := by
      have hnot : ¬ B ≤ r := by rw [← Nat.ble_eq, hle]; decide
      omega
    set m := (B - 1 - r) / p + 1
    rw [q33 p m hp, Finset.mul_sum]
    symm
    refine Finset.sum_nbij' (fun i => i / p) (fun j => r + j * p) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      rw [Finset.mem_range]
      have hdm : r + (i / p) * p = i := by
        have := Nat.div_add_mod i p; rw [hi.2] at this; linarith
      have hmul_le : (i / p) * p ≤ B - 1 - r := by omega
      have hdiv_le : i / p ≤ (B - 1 - r) / p := (Nat.le_div_iff_mul_le hp).mpr hmul_le
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      simp only [Finset.mem_filter, Finset.mem_range]
      have hjp : j * p ≤ B - 1 - r := by
        have : j ≤ (B - 1 - r) / p := by omega
        calc j * p ≤ (B - 1 - r) / p * p := Nat.mul_le_mul_right p this
        _ ≤ B - 1 - r := Nat.div_mul_le_self _ _
      refine ⟨by omega, ?_⟩
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      have := Nat.div_add_mod i p; rw [hi.2] at this; linarith
    · intro j _
      rw [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hr_lt, zero_add]
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      have heq : r + (i / p) * p = i := by
        have := Nat.div_add_mod i p; rw [hi.2] at this; linarith
      rw [← pow_add, heq]
  · dsimp only
    have hbr : B ≤ r := Nat.ble_eq.mp hle
    symm
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    rw [Nat.mod_eq_of_lt (by omega : i < p)] at hi
    omega

private lemma q35 {α : Type*} (g : α → ℕ) :
    ∀ (l : List α) (init : ℕ), l.foldl (fun acc x => acc + g x) init = init + (l.map g).sum
  | [], init => by simp
  | x :: xs, init => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [q35 g xs (init + g x)]
    omega

private lemma q36 {α : Type*} (B : ℕ) (L : List α) (f : α → ℕ → ℕ) :
    (L.map (fun p => ∑ i ∈ Finset.range B, f p i)).sum =
      ∑ i ∈ Finset.range B, (L.map (fun p => f p i)).sum := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

private lemma q37 (L : List ℕ) (n : ℕ) :
    (L.filter (fun p => decide (p ∣ n))).length =
      (L.map (fun p => if p ∣ n then 1 else 0)).sum := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    by_cases h : p ∣ n
    · simp [h, ih]; omega
    · simp [h, ih]

def q38 (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, f i * 16 ^ i

private lemma q39 (f : ℕ → ℕ) : ∀ n, (∀ i < n, f i < 16) → q38 f n < 16 ^ n
  | 0, _ => by simp [q38]
  | n + 1, hf => by
    unfold q38
    rw [Finset.sum_range_succ]
    have ih := q39 f n (fun i hi => hf i (by omega))
    have hlast : f n ≤ 15 := Nat.lt_succ_iff.mp (hf n (by omega))
    have hmul : f n * 16 ^ n ≤ 15 * 16 ^ n := Nat.mul_le_mul_right _ hlast
    rw [pow_succ']
    unfold q38 at ih
    omega

private lemma q40 (f : ℕ → ℕ) (a b : ℕ) :
    q38 f (a + b) = q38 f a + 16 ^ a * q38 (fun i => f (a + i)) b := by
  unfold q38
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_add]; ring

private lemma q41 (f : ℕ → ℕ) (a b : ℕ) (hf : ∀ i < a, f i < 16) :
    q38 f (a + b) % 16 ^ a = q38 f a := by
  rw [q40, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (q39 f a hf)]

private lemma q42 (f : ℕ → ℕ) (a b : ℕ) (hf : ∀ i < a, f i < 16) :
    q38 f (a + b) / 16 ^ a = q38 (fun i => f (a + i)) b := by
  rw [q40, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (q39 f a hf), zero_add]

private lemma q43 (f : ℕ → ℕ) (n k : ℕ) (hk : k < n) (hf : ∀ i < n, f i < 16) :
    (q38 f n / 16 ^ k) % 16 = f k := by
  have hn1 : n = k + (n - k) := by omega
  rw [hn1, q42 f k (n - k) (fun i hi => hf i (by omega))]
  have hn2 : n - k = 1 + (n - k - 1) := by omega
  rw [hn2]
  have hm := q41 (fun i => f (k + i)) 1 (n - k - 1) (fun i hi => hf (k + i) (by omega))
  simpa [q38] using hm

-- Odd sieve for Part 1 (n <= 100536)
def q44 (s B p : ℕ) : ℕ :=
  let first := (p - (2 * s + 1) % p) % p
  let r := match Nat.beq (first % 2) 0 with | true => first / 2 | false => (first + p) / 2
  match Nat.ble B r with
  | true => 0
  | false =>
    let m := (B - 1 - r) / p + 1
    16 ^ r * ((16 ^ (m * p) - 1) / (16 ^ p - 1))

def q45 (s B : ℕ) : ℕ :=
  q0.foldl (fun acc p => acc + q44 s B p) 0

private lemma q46 (first p : ℕ) (hfirst_lt : first < p) (hodd : p % 2 = 1) :
    let r := match Nat.beq (first % 2) 0 with | true => first / 2 | false => (first + p) / 2
    r < p ∧ (2 * r = first ∨ 2 * r = first + p) := by
  dsimp only
  cases hfe : Nat.beq (first % 2) 0
  · dsimp only
    have hne : first % 2 ≠ 0 := fun h => Bool.false_ne_true (hfe ▸ Nat.beq_eq.mpr h)
    have heven : 2 ∣ first + p := Nat.dvd_of_mod_eq_zero (by omega)
    set q := (first + p) / 2
    have hmul : 2 * q = first + p := Nat.mul_div_cancel' heven
    exact ⟨by omega, Or.inr hmul⟩
  · dsimp only
    have heq : first % 2 = 0 := Nat.beq_eq.mp hfe
    have heven : 2 ∣ first := Nat.dvd_of_mod_eq_zero heq
    set q := first / 2
    have hmul : 2 * q = first := Nat.mul_div_cancel' heven
    exact ⟨by omega, Or.inl hmul⟩

private lemma q47 (s B p : ℕ) (hp : 0 < p) (hodd : p % 2 = 1) :
    q44 s B p = ∑ i ∈ Finset.range B, (if p ∣ (2 * (s + i) + 1) then 1 else 0) * 16 ^ i := by
  unfold q44
  have hfirst_lt : (p - (2 * s + 1) % p) % p < p := Nat.mod_lt _ hp
  have ⟨hr_lt, h2r⟩ := q46 ((p - (2 * s + 1) % p) % p) p hfirst_lt hodd
  set first := (p - (2 * s + 1) % p) % p
  set r := match Nat.beq (first % 2) 0 with | true => first / 2 | false => (first + p) / 2
  have h2r_mod : (2 * r + (2 * s + 1)) % p = 0 := by
    have hmod_s : (2 * s + 1) % p < p := Nat.mod_lt _ hp
    have hsum : (first + (2 * s + 1)) % p = 0 := by
      rw [Nat.add_mod]
      dsimp only [first]
      rw [Nat.mod_mod]
      by_cases hz : (2 * s + 1) % p = 0
      · simp [hz]
      · have hlt : p - (2 * s + 1) % p < p := by omega
        rw [Nat.mod_eq_of_lt hlt, show p - (2 * s + 1) % p + (2 * s + 1) % p = p by omega, Nat.mod_self]
    rcases h2r with h | h
    · rw [h]; exact hsum
    · rw [h, show first + p + (2 * s + 1) = (first + (2 * s + 1)) + p by ring, Nat.add_mod_right]; exact hsum
  have hcop : Nat.Coprime 2 p :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (fun ⟨k, hk⟩ => by omega)
  have hdiv_iff : ∀ i, p ∣ (2 * (s + i) + 1) ↔ i % p = r := by
    intro i
    rw [show 2 * (s + i) + 1 = 2 * i + (2 * s + 1) by ring]
    constructor
    · intro hdvd
      have h1 : 2 * i + (2 * s + 1) ≡ 2 * r + (2 * s + 1) [MOD p] := by
        change (2 * i + (2 * s + 1)) % p = (2 * r + (2 * s + 1)) % p
        rw [Nat.mod_eq_zero_of_dvd hdvd, h2r_mod]
      have h2 : 2 * i ≡ 2 * r [MOD p] := Nat.ModEq.add_right_cancel' (2 * s + 1) h1
      have h3 : i ≡ r [MOD p] := Nat.ModEq.cancel_left_of_coprime hcop.symm h2
      exact Eq.trans h3 (Nat.mod_eq_of_lt hr_lt)
    · intro himod
      have h1 : 2 * i ≡ 2 * r [MOD p] := by
        change (2 * i) % p = (2 * r) % p
        rw [Nat.mul_mod, himod, ← Nat.mod_eq_of_lt hr_lt, ← Nat.mul_mod, Nat.mod_eq_of_lt hr_lt]
      have h2 : (2 * i + (2 * s + 1)) % p = (2 * r + (2 * s + 1)) % p := h1.add_right (2 * s + 1)
      exact Nat.dvd_of_mod_eq_zero (h2.trans h2r_mod)
  have hrhs : ∑ i ∈ Finset.range B, (if p ∣ (2 * (s + i) + 1) then 1 else 0) * 16 ^ i =
      ∑ i ∈ (Finset.range B).filter (fun i => i % p = r), 16 ^ i := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : p ∣ (2 * (s + i) + 1)
    · simp [h, (hdiv_iff i).mp h]
    · simp [h, mt (hdiv_iff i).mpr h]
  rw [hrhs]
  exact q34 B p r hp hr_lt

private lemma q48 (s B : ℕ) :
    q45 s B = q38 (fun i => q21 (2 * (s + i) + 1)) B := by
  unfold q45 q38 q21
  rw [q35, zero_add]
  have hmap : q0.map (q44 s B) =
      q0.map (fun p => ∑ i ∈ Finset.range B, (if p ∣ (2 * (s + i) + 1) then 1 else 0) * 16 ^ i) := by
    apply List.map_congr_left
    intro p hp
    have ⟨_, h3, _, hodd⟩ := q19 hp
    exact q47 s B p (by omega) hodd
  rw [hmap, q36]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [q37]
  clear hmap
  induction q0 with
  | nil => simp
  | cons p ps ih => simp only [List.map_cons, List.sum_cons, add_mul, ih]

-- Wheel-30 sieve for Parts 2-5 (7680 < n <= 20160000)
def q49 (s B r p inv : ℕ) : ℕ :=
  let first := (p - (30 * s + r) % p) % p
  let r0 := (first * inv) % p
  match Nat.ble B r0 with
  | true => 0
  | false =>
    let m := (B - 1 - r0) / p + 1
    16 ^ r0 * ((16 ^ (m * p) - 1) / (16 ^ p - 1))

def q50 (s B r : ℕ) : ℕ :=
  q1.foldl (fun acc pi => acc + q49 s B r pi.1 pi.2) 0

private lemma q51 (s B r p inv : ℕ) (hp : 2 ≤ p) (hinv : (30 * inv) % p = 1) :
    q49 s B r p inv = ∑ i ∈ Finset.range B, (if p ∣ (30 * (s + i) + r) then 1 else 0) * 16 ^ i := by
  unfold q49
  have hp0 : 0 < p := by omega
  set first := (p - (30 * s + r) % p) % p
  set r0 := (first * inv) % p
  have hr0_lt : r0 < p := Nat.mod_lt _ hp0
  have hsum : (first + (30 * s + r)) % p = 0 := by
    rw [Nat.add_mod]
    dsimp only [first]
    rw [Nat.mod_mod]
    have hmod : (30 * s + r) % p < p := Nat.mod_lt _ hp0
    by_cases hz : (30 * s + r) % p = 0
    · simp [hz]
    · have hlt : p - (30 * s + r) % p < p := by omega
      rw [Nat.mod_eq_of_lt hlt, show p - (30 * s + r) % p + (30 * s + r) % p = p by omega, Nat.mod_self]
  have h30r0 : (30 * r0) % p = first := by
    have hf_lt : first < p := Nat.mod_lt _ hp0
    calc (30 * r0) % p
        = (30 * (first * inv)) % p := by
          dsimp only [r0]; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = ((30 * inv) * first) % p := by congr 1; ring
      _ = ((30 * inv) % p * (first % p)) % p := Nat.mul_mod _ _ _
      _ = (1 * first) % p := by rw [hinv, Nat.mod_eq_of_lt hf_lt]
      _ = first := by rw [one_mul, Nat.mod_eq_of_lt hf_lt]
  have h30r0_mod : (30 * r0 + (30 * s + r)) % p = 0 := by
    calc (30 * r0 + (30 * s + r)) % p
        = ((30 * r0) % p + (30 * s + r) % p) % p := Nat.add_mod _ _ _
      _ = (first % p + (30 * s + r) % p) % p := by rw [h30r0, Nat.mod_eq_of_lt (Nat.mod_lt _ hp0)]
      _ = (first + (30 * s + r)) % p := (Nat.add_mod _ _ _).symm
      _ = 0 := hsum
  have hcop : Nat.Coprime 30 p := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hg1 : Nat.gcd 30 p ∣ 30 * inv := dvd_mul_of_dvd_left (Nat.gcd_dvd_left 30 p) inv
    have hg2 : Nat.gcd 30 p ∣ p := Nat.gcd_dvd_right 30 p
    have hg3 : Nat.gcd 30 p ∣ (30 * inv) % p := (Nat.dvd_mod_iff hg2).mpr hg1
    rw [hinv] at hg3
    exact Nat.dvd_one.mp hg3
  have hdiv_iff : ∀ i, p ∣ (30 * (s + i) + r) ↔ i % p = r0 := by
    intro i
    rw [show 30 * (s + i) + r = 30 * i + (30 * s + r) by ring]
    constructor
    · intro hdvd
      have h1 : 30 * i + (30 * s + r) ≡ 30 * r0 + (30 * s + r) [MOD p] := by
        change (30 * i + (30 * s + r)) % p = (30 * r0 + (30 * s + r)) % p
        rw [Nat.mod_eq_zero_of_dvd hdvd, h30r0_mod]
      have h2 : 30 * i ≡ 30 * r0 [MOD p] := Nat.ModEq.add_right_cancel' (30 * s + r) h1
      have h3 : i ≡ r0 [MOD p] := Nat.ModEq.cancel_left_of_coprime hcop.symm h2
      exact Eq.trans h3 (Nat.mod_eq_of_lt hr0_lt)
    · intro himod
      have h1 : 30 * i ≡ 30 * r0 [MOD p] := by
        change (30 * i) % p = (30 * r0) % p
        rw [Nat.mul_mod, himod, ← Nat.mod_eq_of_lt hr0_lt, ← Nat.mul_mod, Nat.mod_eq_of_lt hr0_lt]
      have h2 : (30 * i + (30 * s + r)) % p = (30 * r0 + (30 * s + r)) % p := h1.add_right (30 * s + r)
      exact Nat.dvd_of_mod_eq_zero (h2.trans h30r0_mod)
  have hrhs : ∑ i ∈ Finset.range B, (if p ∣ (30 * (s + i) + r) then 1 else 0) * 16 ^ i =
      ∑ i ∈ (Finset.range B).filter (fun i => i % p = r0), 16 ^ i := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : p ∣ (30 * (s + i) + r)
    · simp [h, (hdiv_iff i).mp h]
    · simp [h, mt (hdiv_iff i).mpr h]
  rw [hrhs]
  exact q34 B p r0 hp0 hr0_lt

private lemma q52 (s B r : ℕ) :
    q50 s B r = q38 (fun i => q29 (30 * (s + i) + r)) B := by
  unfold q50 q38 q29
  rw [q35, zero_add]
  have hmap : q1.map (fun pi => q49 s B r pi.1 pi.2) =
      q1.map (fun pi => ∑ i ∈ Finset.range B, (if pi.1 ∣ (30 * (s + i) + r) then 1 else 0) * 16 ^ i) := by
    apply List.map_congr_left
    intro pi hpi
    have ⟨_, h7, _, hinv⟩ := q25 hpi
    exact q51 s B r pi.1 pi.2 (by omega) hinv
  rw [hmap, q36]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [q37, List.map_map]
  clear hmap
  induction q1 with
  | nil => simp
  | cons pi ps ih => simp only [List.map_cons, List.sum_cons, Function.comp_apply, add_mul, ih]

-- Fast unrolled digit counters & extractors
def q53 : ℕ → ℕ
  | 0 => 1
  | _ + 1 => 0

private lemma q54 (d : ℕ) : q53 d = if d = 0 then 1 else 0 := by
  cases d <;> rfl

def q55 (x : ℕ) : ℕ :=
  q53 (x % 16) + q53 ((x / 16) % 16)

def q56 (x : ℕ) : ℕ :=
  q53 (x % 16) +
  q53 ((x / 16) % 16) +
  q53 ((x / 256) % 16) +
  q53 ((x / 4096) % 16) +
  q53 ((x / 65536) % 16) +
  q53 ((x / 1048576) % 16) +
  q53 ((x / 16777216) % 16) +
  q53 ((x / 268435456) % 16)

def q57 : ℕ → ℕ → ℕ
  | 0, x => q56 x
  | d + 1, x =>
    let base := 16 ^ (8 * 2 ^ d)
    q57 d (x % base) + q57 d (x / base)

def q58 : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, leafD, x, acc => q57 leafD x :: acc
  | d + 1, leafD, x, acc =>
    let base := 16 ^ (8 * 2 ^ (d + leafD))
    q58 d leafD (x % base) (q58 d leafD (x / base) acc)

def q59 : ℕ → ℕ → List ℕ → List ℕ
  | 0, x, acc => q55 x :: acc
  | d + 1, x, acc =>
    let base := 16 ^ (2 * 2 ^ d)
    q59 d (x % base) (q59 d (x / base) acc)

def q60 (x : ℕ) (acc : List ℕ) : List ℕ :=
  q53 (x % 16) ::
  q53 ((x / 16) % 16) ::
  q53 ((x / 256) % 16) ::
  q53 ((x / 4096) % 16) ::
  q53 ((x / 65536) % 16) ::
  q53 ((x / 1048576) % 16) ::
  q53 ((x / 16777216) % 16) ::
  q53 ((x / 268435456) % 16) :: acc

def q61 : ℕ → ℕ → List ℕ → List ℕ
  | 0, x, acc => q60 x acc
  | d + 1, x, acc =>
    let base := 16 ^ (8 * 2 ^ d)
    q61 d (x % base) (q61 d (x / base) acc)

private lemma q62 (f : ℕ → ℕ) (hf : ∀ i < 2, f i < 16) :
    q55 (q38 f 2) = ((Finset.range 2).filter (fun i => f i = 0)).card := by
  unfold q55
  have d0 : q38 f 2 % 16 = f 0 := by simpa using q43 f 2 0 (by omega) hf
  have d1 : (q38 f 2 / 16) % 16 = f 1 := by simpa using q43 f 2 1 (by omega) hf
  rw [d0, d1, q54, q54, Finset.card_filter, Finset.sum_range_succ, Finset.sum_range_one]

private lemma q63 (f : ℕ → ℕ) (hf : ∀ i < 8, f i < 16) :
    q56 (q38 f 8) = ((Finset.range 8).filter (fun i => f i = 0)).card := by
  unfold q56
  have d0 : q38 f 8 % 16 = f 0 := by simpa using q43 f 8 0 (by omega) hf
  have d1 : (q38 f 8 / 16) % 16 = f 1 := by simpa using q43 f 8 1 (by omega) hf
  have d2 : (q38 f 8 / 256) % 16 = f 2 := by simpa using q43 f 8 2 (by omega) hf
  have d3 : (q38 f 8 / 4096) % 16 = f 3 := by simpa using q43 f 8 3 (by omega) hf
  have d4 : (q38 f 8 / 65536) % 16 = f 4 := by simpa using q43 f 8 4 (by omega) hf
  have d5 : (q38 f 8 / 1048576) % 16 = f 5 := by simpa using q43 f 8 5 (by omega) hf
  have d6 : (q38 f 8 / 16777216) % 16 = f 6 := by simpa using q43 f 8 6 (by omega) hf
  have d7 : (q38 f 8 / 268435456) % 16 = f 7 := by simpa using q43 f 8 7 (by omega) hf
  rw [d0, d1, d2, d3, d4, d5, d6, d7]
  simp only [q54, Finset.card_filter, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

private lemma q64 (f : ℕ → ℕ) (acc : List ℕ) (hf : ∀ i < 8, f i < 16) :
    q60 (q38 f 8) acc = (List.range 8).map (fun i => if f i = 0 then 1 else 0) ++ acc := by
  unfold q60
  have d0 : q38 f 8 % 16 = f 0 := by simpa using q43 f 8 0 (by omega) hf
  have d1 : (q38 f 8 / 16) % 16 = f 1 := by simpa using q43 f 8 1 (by omega) hf
  have d2 : (q38 f 8 / 256) % 16 = f 2 := by simpa using q43 f 8 2 (by omega) hf
  have d3 : (q38 f 8 / 4096) % 16 = f 3 := by simpa using q43 f 8 3 (by omega) hf
  have d4 : (q38 f 8 / 65536) % 16 = f 4 := by simpa using q43 f 8 4 (by omega) hf
  have d5 : (q38 f 8 / 1048576) % 16 = f 5 := by simpa using q43 f 8 5 (by omega) hf
  have d6 : (q38 f 8 / 16777216) % 16 = f 6 := by simpa using q43 f 8 6 (by omega) hf
  have d7 : (q38 f 8 / 268435456) % 16 = f 7 := by simpa using q43 f 8 7 (by omega) hf
  rw [d0, d1, d2, d3, d4, d5, d6, d7]
  have hr8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [hr8]
  simp only [q54, List.map_cons, List.map_nil, List.cons_append, List.nil_append]

private lemma q65 : ∀ (d : ℕ) (f : ℕ → ℕ), (∀ i < 8 * 2 ^ d, f i < 16) →
    q57 d (q38 f (8 * 2 ^ d)) = ((Finset.range (8 * 2 ^ d)).filter (fun i => f i = 0)).card
  | 0, f, hf => by simpa [q57] using q63 f hf
  | d + 1, f, hf => by
    simp only [q57]
    set m := 8 * 2 ^ d
    have hm2 : 8 * 2 ^ (d + 1) = m + m := by dsimp [m]; ring
    rw [hm2, q41 f m m (fun i hi => hf i (by omega)),
      q42 f m m (fun i hi => hf i (by omega)),
      q65 d f (fun i hi => hf i (by omega)),
      q65 d (fun i => f (m + i)) (fun i hi => hf (m + i) (by omega))]
    simp only [Finset.card_filter, Finset.sum_range_add]
    dsimp [m]

private lemma q66 : ∀ (sd ld : ℕ) (f : ℕ → ℕ) (acc : List ℕ),
    (∀ i < 8 * 2 ^ (sd + ld), f i < 16) →
    q58 sd ld (q38 f (8 * 2 ^ (sd + ld))) acc =
      (List.range (2 ^ sd)).map (fun j =>
        ((Finset.range (8 * 2 ^ ld)).filter (fun i => f (j * (8 * 2 ^ ld) + i) = 0)).card) ++ acc
  | 0, ld, f, acc, hf => by
    simp only [q58, pow_zero, List.range_one, List.map_cons, List.map_nil,
      List.singleton_append, zero_mul, zero_add]
    congr 1
    exact q65 ld f (by simpa using hf)
  | sd + 1, ld, f, acc, hf => by
    simp only [q58]
    set m := 8 * 2 ^ (sd + ld)
    have hm2 : 8 * 2 ^ (sd + 1 + ld) = m + m := by
      dsimp [m]; rw [show sd + 1 + ld = (sd + ld) + 1 by omega, pow_succ]; ring
    rw [hm2, q41 f m m (fun i hi => hf i (by omega)),
      q42 f m m (fun i hi => hf i (by omega)),
      q66 sd ld (fun i => f (m + i)) acc (fun i hi => hf (m + i) (by omega)),
      q66 sd ld f _ (fun i hi => hf i (by omega))]
    rw [← List.append_assoc]
    congr 1
    rw [pow_succ, mul_two, List.range_add, List.map_append]
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro j _
    congr 1
    apply Finset.filter_congr
    intro i _
    have hidx : m + (j * (8 * 2 ^ ld) + i) = (2 ^ sd + j) * (8 * 2 ^ ld) + i := by
      dsimp [m]; rw [pow_add]; ring
    rw [hidx]

private lemma q67 : ∀ (d : ℕ) (f : ℕ → ℕ) (acc : List ℕ),
    (∀ i < 2 * 2 ^ d, f i < 16) →
    q59 d (q38 f (2 * 2 ^ d)) acc =
      (List.range (2 ^ d)).map (fun j =>
        ((Finset.range 2).filter (fun i => f (j * 2 + i) = 0)).card) ++ acc
  | 0, f, acc, hf => by
    simp only [q59, pow_zero, List.range_one, List.map_cons, List.map_nil,
      List.singleton_append, zero_mul, zero_add]
    congr 1
    exact q62 f (by simpa using hf)
  | d + 1, f, acc, hf => by
    simp only [q59]
    set m := 2 * 2 ^ d
    have hm2 : 2 * 2 ^ (d + 1) = m + m := by dsimp [m]; ring
    rw [hm2, q41 f m m (fun i hi => hf i (by omega)),
      q42 f m m (fun i hi => hf i (by omega)),
      q67 d (fun i => f (m + i)) acc (fun i hi => hf (m + i) (by omega)),
      q67 d f _ (fun i hi => hf i (by omega))]
    rw [← List.append_assoc]
    congr 1
    rw [pow_succ, mul_two, List.range_add, List.map_append]
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro j _
    congr 1
    apply Finset.filter_congr
    intro i _
    have hidx : m + (j * 2 + i) = (2 ^ d + j) * 2 + i := by dsimp [m]; ring
    rw [hidx]

private lemma q68 : ∀ (d : ℕ) (f : ℕ → ℕ) (acc : List ℕ),
    (∀ i < 8 * 2 ^ d, f i < 16) →
    q61 d (q38 f (8 * 2 ^ d)) acc =
      (List.range (8 * 2 ^ d)).map (fun i => if f i = 0 then 1 else 0) ++ acc
  | 0, f, acc, hf => by simpa [q61] using q64 f acc hf
  | d + 1, f, acc, hf => by
    simp only [q61]
    set m := 8 * 2 ^ d
    have hm2 : 8 * 2 ^ (d + 1) = m + m := by dsimp [m]; ring
    rw [hm2, q41 f m m (fun i hi => hf i (by omega)),
      q42 f m m (fun i hi => hf i (by omega)),
      q68 d (fun i => f (m + i)) acc (fun i hi => hf (m + i) (by omega)),
      q68 d f _ (fun i hi => hf i (by omega))]
    rw [← List.append_assoc, List.range_add, List.map_append, List.map_map]
    rfl

-- Prime counting bridge lemmas
private lemma q69 {n : ℕ} (h2 : 2 ≤ n) : π n = π (2 * ((n + 1) / 2)) := by
  by_cases he : n % 2 = 0
  · congr 1; omega
  · have heq : 2 * ((n + 1) / 2) = n + 1 := by omega
    rw [heq]
    have hnp : ¬ (n + 1).Prime := by intro hp; rcases hp.eq_two_or_odd with h | h <;> omega
    simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, hnp, if_false, add_zero]

private lemma q70 {m : ℕ} (hm : 1 ≤ m) :
    (if Nat.Prime (2 * m + 1) then 1 else 0) = π (2 * (m + 1)) - π (2 * m) := by
  have hnp : ¬ (2 * m + 2).Prime := by intro hp; rcases hp.eq_two_or_odd with h | h <;> omega
  have h1 : π (2 * (m + 1)) = π (2 * m) + (if Nat.Prime (2 * m + 1) then 1 else 0) := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
    simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, hnp, if_false, add_zero]
  omega

def q71 (n : ℕ) : ℕ := π n - π 7680

private lemma q72 {a b : ℕ} (h : a ≤ b) : q71 a ≤ q71 b :=
  Nat.sub_le_sub_right (Nat.monotone_primeCounting h) _

private lemma q73 {a b c : ℕ} (ha : 7680 ≤ a) (hb : 7680 ≤ b) (hc : 7680 ≤ c)
    (h : q71 a + q71 c ≤ 2 * q71 b) : ¬ (2 * π b < π a + π c) := by
  have ha' := Nat.monotone_primeCounting ha
  have hb' := Nat.monotone_primeCounting hb
  have hc' := Nat.monotone_primeCounting hc
  unfold q71 at h; omega

private lemma q74 {a b : ℕ} (ha : 256 ≤ a) (hab : a ≤ b) :
    ((Finset.range (b - a)).filter (fun i => Nat.Prime (30 * (a + i) + 1))).card +
    ((Finset.range (b - a)).filter (fun i => Nat.Prime (30 * (a + i) + 7))).card +
    (((Finset.range (b - a)).filter (fun i => Nat.Prime (30 * (a + i) + 11))).card +
     ((Finset.range (b - a)).filter (fun i => Nat.Prime (30 * (a + i) + 13))).card) +
    (((Finset.range (b - a)).filter (fun i => Nat.Prime (30 * (a + i) + 17))).card +
     ((Finset.range (b - a)).filter (fun i => Nat.Prime (30 * (a + i) + 19))).card +
    (((Finset.range (b - a)).filter (fun i => Nat.Prime (30 * (a + i) + 23))).card +
     ((Finset.range (b - a)).filter (fun i => Nat.Prime (30 * (a + i) + 29))).card)) =
      q71 (30 * b) - q71 (30 * a) := by
  have hle1 : π 7680 ≤ π (30 * a) := Nat.monotone_primeCounting (by omega)
  have hle2 : π (30 * a) ≤ π (30 * b) := Nat.monotone_primeCounting (by omega)
  have hsub : q71 (30 * b) - q71 (30 * a) = π (30 * b) - π (30 * a) := by
    unfold q71; omega
  rw [hsub]
  have hpi : ∀ m, π m = ((Finset.range (m + 1)).filter Nat.Prime).card := fun m => by
    simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  rw [hpi (30 * b), hpi (30 * a)]
  have hsubf : (Finset.range (30 * a + 1)).filter Nat.Prime ⊆ (Finset.range (30 * b + 1)).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.range_mono (by omega))
  rw [← Finset.card_sdiff_of_subset hsubf]
  set S := (Finset.range (30 * b + 1)).filter Nat.Prime \ (Finset.range (30 * a + 1)).filter Nat.Prime
  set R : Finset ℕ := {1, 7, 11, 13, 17, 19, 23, 29}
  have hpart : S = R.biUnion (fun r => S.filter (fun p => p % 30 = r)) := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hp
      have hpS := hp
      simp only [S, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, not_and] at hpS
      have hgt : 30 * a + 1 ≤ p := by by_contra h; exact hpS.2 (by omega) hpS.1.2
      have hrm := q27 hpS.1.2 (by omega)
      refine ⟨p % 30, ?_, hp, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm
      simp only [R, Finset.mem_insert, Finset.mem_singleton]
      exact hrm
    · rintro ⟨_, _, hp, _⟩; exact hp
  have hdisj : Set.PairwiseDisjoint (R : Set ℕ) (fun r => S.filter (fun p => p % 30 = r)) := by
    intro r1 _ r2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have hcard : S.card = ∑ r ∈ R, (S.filter (fun p => p % 30 = r)).card := by
    conv_lhs => rw [hpart]
    exact Finset.card_biUnion hdisj
  have hfib : ∀ r ∈ R, (S.filter (fun p => p % 30 = r)).card =
      ((Finset.range (b - a)).filter (fun i => Nat.Prime (30 * (a + i) + r))).card := by
    intro r hr
    have hr_lt : r < 30 := by
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at hr; omega
    have hr_pos : 1 ≤ r := by
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at hr; omega
    symm
    refine Finset.card_bij (fun i _ => 30 * (a + i) + r) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      simp only [S, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range, not_and]
      refine ⟨⟨⟨by omega, hi.2⟩, fun h => by omega⟩, by omega⟩
    · intro i1 _ i2 _ heq; omega
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range, not_and] at hp
      have hgt : 30 * a + 1 ≤ p := by by_contra h; exact hp.1.2 (by omega) hp.1.1.2
      refine ⟨(p - 30 * a) / 30, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by convert hp.1.1.2 using 1; omega⟩
  rw [hcard, Finset.sum_congr rfl hfib]
  dsimp only [R]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  omega

-- List addition & wheel-30 chunks
def q75 : List ℕ → List ℕ → List ℕ
  | a :: as, b :: bs => (a + b) :: q75 as bs
  | _, _ => []

private lemma q76 (n : ℕ) (f g : ℕ → ℕ) :
    q75 ((List.range n).map f) ((List.range n).map g) = (List.range n).map (fun j => f j + g j) := by
  have hgen : ∀ l : List ℕ, q75 (l.map f) (l.map g) = l.map (fun j => f j + g j) := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih => simp [q75, ih]
  exact hgen (List.range n)

def q77 (sd ld s : ℕ) : List ℕ :=
  let B := 8 * 2 ^ (sd + ld)
  let c1  := q58 sd ld (q50 s B 1) []
  let c7  := q58 sd ld (q50 s B 7) []
  let c11 := q58 sd ld (q50 s B 11) []
  let c13 := q58 sd ld (q50 s B 13) []
  let c17 := q58 sd ld (q50 s B 17) []
  let c19 := q58 sd ld (q50 s B 19) []
  let c23 := q58 sd ld (q50 s B 23) []
  let c29 := q58 sd ld (q50 s B 29) []
  q75 (q75 (q75 c1 c7) (q75 c11 c13))
           (q75 (q75 c17 c19) (q75 c23 c29))

def q78 (s : ℕ) : List ℕ := q77 9 0 s
def q79 (s : ℕ) : List ℕ := q77 9 2 s
def q80 (s : ℕ) : List ℕ := q77 7 4 s

def q81 (d s : ℕ) : List ℕ :=
  let B := 2 * 2 ^ d
  let c1  := q59 d (q50 s B 1) []
  let c7  := q59 d (q50 s B 7) []
  let c11 := q59 d (q50 s B 11) []
  let c13 := q59 d (q50 s B 13) []
  let c17 := q59 d (q50 s B 17) []
  let c19 := q59 d (q50 s B 19) []
  let c23 := q59 d (q50 s B 23) []
  let c29 := q59 d (q50 s B 29) []
  q75 (q75 (q75 c1 c7) (q75 c11 c13))
           (q75 (q75 c17 c19) (q75 c23 c29))

private lemma q82 (sd ld s r : ℕ) (hs : 256 ≤ s)
    (hhi : 30 * (s + 8 * 2 ^ (sd + ld)) < 4493 ^ 2)
    (hr : r ∈ ([1, 7, 11, 13, 17, 19, 23, 29] : List ℕ)) :
    q58 sd ld (q50 s (8 * 2 ^ (sd + ld)) r) [] =
      (List.range (2 ^ sd)).map (fun j =>
        ((Finset.range (8 * 2 ^ ld)).filter (fun i =>
          Nat.Prime (30 * ((s + j * (8 * 2 ^ ld)) + i) + r))).card) := by
  have hr30 : r < 30 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
  rw [q52, q66 sd ld _ [] (fun i hi => q31 (by omega) (by omega)),
    List.append_nil]
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  congr 1
  apply Finset.filter_congr
  intro i hi
  rw [Finset.mem_range] at hi
  set w := 8 * 2 ^ ld
  have h1 : s + (j * w + i) = (s + j * w) + i := by omega
  rw [h1]
  have hbound : j * w + i < 8 * 2 ^ (sd + ld) := by
    have h1 : (j + 1) * w ≤ 2 ^ sd * w := Nat.mul_le_mul_right w (by omega)
    have h2 : 2 ^ sd * w = 8 * 2 ^ (sd + ld) := by dsimp [w]; rw [pow_add]; ring
    linarith
  have hrm : (30 * (s + j * w + i) + r) % 30 ∈ ([1, 7, 11, 13, 17, 19, 23, 29] : List ℕ) := by
    rw [show (30 * (s + j * w + i) + r) % 30 = r by omega]; exact hr
  exact (q30 (by omega) (by omega) hrm).symm

private lemma q83 (sd ld s : ℕ) (hs : 256 ≤ s)
    (hhi : 30 * (s + 8 * 2 ^ (sd + ld)) < 4493 ^ 2) :
    q77 sd ld s =
      (List.range (2 ^ sd)).map (fun j =>
        q71 (30 * s + 30 * (8 * 2 ^ ld) * (j + 1)) - q71 (30 * s + 30 * (8 * 2 ^ ld) * j)) := by
  unfold q77
  dsimp only
  rw [q82 sd ld s 1 hs hhi (by decide),
    q82 sd ld s 7 hs hhi (by decide),
    q82 sd ld s 11 hs hhi (by decide),
    q82 sd ld s 13 hs hhi (by decide),
    q82 sd ld s 17 hs hhi (by decide),
    q82 sd ld s 19 hs hhi (by decide),
    q82 sd ld s 23 hs hhi (by decide),
    q82 sd ld s 29 hs hhi (by decide)]
  simp only [q76]
  apply List.map_congr_left
  intro j _
  set w := 8 * 2 ^ ld
  have hd := q74 (a := s + j * w) (b := s + j * w + w) (by omega) (by omega)
  simp only [Nat.add_sub_cancel_left] at hd
  rw [hd]
  rw [show 30 * (s + j * w + w) = 30 * s + 30 * w * (j + 1) by ring,
    show 30 * (s + j * w) = 30 * s + 30 * w * j by ring]

private lemma q84 (d s r : ℕ) (hs : 256 ≤ s)
    (hhi : 30 * (s + 2 * 2 ^ d) < 4493 ^ 2)
    (hr : r ∈ ([1, 7, 11, 13, 17, 19, 23, 29] : List ℕ)) :
    q59 d (q50 s (2 * 2 ^ d) r) [] =
      (List.range (2 ^ d)).map (fun j =>
        ((Finset.range 2).filter (fun i => Nat.Prime (30 * ((s + j * 2) + i) + r))).card) := by
  have hr30 : r < 30 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
  rw [q52, q67 d _ [] (fun i hi => q31 (by omega) (by omega)),
    List.append_nil]
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  congr 1
  apply Finset.filter_congr
  intro i hi
  rw [Finset.mem_range] at hi
  have h1 : s + (j * 2 + i) = (s + j * 2) + i := by omega
  rw [h1]
  have hrm : (30 * (s + j * 2 + i) + r) % 30 ∈ ([1, 7, 11, 13, 17, 19, 23, 29] : List ℕ) := by
    rw [show (30 * (s + j * 2 + i) + r) % 30 = r by omega]; exact hr
  exact (q30 (by omega) (by omega) hrm).symm

private lemma q85 (d s : ℕ) (hs : 256 ≤ s) (hhi : 30 * (s + 2 * 2 ^ d) < 4493 ^ 2) :
    q81 d s =
      (List.range (2 ^ d)).map (fun j =>
        q71 (30 * s + 60 * (j + 1)) - q71 (30 * s + 60 * j)) := by
  unfold q81
  dsimp only
  rw [q84 d s 1 hs hhi (by decide),
    q84 d s 7 hs hhi (by decide),
    q84 d s 11 hs hhi (by decide),
    q84 d s 13 hs hhi (by decide),
    q84 d s 17 hs hhi (by decide),
    q84 d s 19 hs hhi (by decide),
    q84 d s 23 hs hhi (by decide),
    q84 d s 29 hs hhi (by decide)]
  simp only [q76]
  apply List.map_congr_left
  intro j _
  have hd := q74 (a := s + j * 2) (b := s + j * 2 + 2) (by omega) (by omega)
  simp only [Nat.add_sub_cancel_left] at hd
  rw [hd]
  rw [show 30 * (s + j * 2 + 2) = 30 * s + 60 * (j + 1) by ring,
    show 30 * (s + j * 2) = 30 * s + 60 * j by ring]

-- Joining helpers & q91
private lemma q86 (a b : ℕ) (g : ℕ → ℕ) :
    (List.range a).map g ++ (List.range b).map (fun j => g (a + j)) = (List.range (a + b)).map g := by
  rw [List.range_add, List.map_append, List.map_map]; rfl

private lemma q87 {ys : List ℕ} (hy : q78 256 = ys) :
    ys = (List.range 512).map (fun j => q71 (7680 + 240 * (j + 1)) - q71 (7680 + 240 * j)) := by
  rw [← hy]
  have hb := q83 9 0 256 (le_refl 256) (by norm_num)
  have h512 : (2 : ℕ) ^ 9 = 512 := by norm_num
  have h240 : 30 * (8 * 2 ^ 0) = 240 := by norm_num
  have h7680 : 30 * 256 = 7680 := by norm_num
  change q77 9 0 256 = _
  rw [hb, h512, h240, h7680]

private lemma q88 {m : ℕ} {xs ys : List ℕ}
    (hx : xs = (List.range m).map (fun j => q71 (7680 + 240 * (j + 1)) - q71 (7680 + 240 * j)))
    (hy : q78 (256 + 8 * m) = ys)
    (hhi : 30 * (256 + 8 * m + 4096) < 4493 ^ 2) :
    xs ++ ys = (List.range (m + 512)).map (fun j => q71 (7680 + 240 * (j + 1)) - q71 (7680 + 240 * j)) := by
  rw [hx, ← hy]
  have h4k : (8 : ℕ) * 2 ^ (9 + 0) = 4096 := by norm_num
  have hb := q83 9 0 (256 + 8 * m) (Nat.le_add_right 256 _) (by rw [h4k]; exact hhi)
  change (List.range m).map _ ++ q77 9 0 (256 + 8 * m) = _
  rw [hb]
  have h512 : (2 : ℕ) ^ 9 = 512 := by norm_num
  have h240 : 30 * (8 * 2 ^ 0) = 240 := by norm_num
  rw [h512, h240]
  have hcongr : (List.range 512).map (fun j =>
      q71 (30 * (256 + 8 * m) + 240 * (j + 1)) - q71 (30 * (256 + 8 * m) + 240 * j)) =
      (List.range 512).map (fun j =>
      q71 (7680 + 240 * (m + j + 1)) - q71 (7680 + 240 * (m + j))) := by
    apply List.map_congr_left; intro j _
    rw [show 30 * (256 + 8 * m) + 240 * (j + 1) = 7680 + 240 * (m + j + 1) by ring,
      show 30 * (256 + 8 * m) + 240 * j = 7680 + 240 * (m + j) by ring]
  rw [hcongr]
  exact q86 m 512 (fun j => q71 (7680 + 240 * (j + 1)) - q71 (7680 + 240 * j))

private lemma q89 {m : ℕ} {xs ys : List ℕ}
    (hx : xs = (List.range m).map (fun j => q71 (7680 + 960 * (j + 1)) - q71 (7680 + 960 * j)))
    (hy : q79 (256 + 32 * m) = ys)
    (hhi : 30 * (256 + 32 * m + 16384) < 4493 ^ 2) :
    xs ++ ys = (List.range (m + 512)).map (fun j => q71 (7680 + 960 * (j + 1)) - q71 (7680 + 960 * j)) := by
  rw [hx, ← hy]
  have h16k : (8 : ℕ) * 2 ^ (9 + 2) = 16384 := by norm_num
  have hb := q83 9 2 (256 + 32 * m) (Nat.le_add_right 256 _) (by rw [h16k]; exact hhi)
  change (List.range m).map _ ++ q77 9 2 (256 + 32 * m) = _
  rw [hb]
  have h512 : (2 : ℕ) ^ 9 = 512 := by norm_num
  have h960 : 30 * (8 * 2 ^ 2) = 960 := by norm_num
  rw [h512, h960]
  have hcongr : (List.range 512).map (fun j =>
      q71 (30 * (256 + 32 * m) + 960 * (j + 1)) - q71 (30 * (256 + 32 * m) + 960 * j)) =
      (List.range 512).map (fun j =>
      q71 (7680 + 960 * (m + j + 1)) - q71 (7680 + 960 * (m + j))) := by
    apply List.map_congr_left; intro j _
    rw [show 30 * (256 + 32 * m) + 960 * (j + 1) = 7680 + 960 * (m + j + 1) by ring,
      show 30 * (256 + 32 * m) + 960 * j = 7680 + 960 * (m + j) by ring]
  rw [hcongr]
  exact q86 m 512 (fun j => q71 (7680 + 960 * (j + 1)) - q71 (7680 + 960 * j))

private lemma q90 {m : ℕ} {xs ys : List ℕ}
    (hx : xs = (List.range m).map (fun j => q71 (7680 + 3840 * (j + 1)) - q71 (7680 + 3840 * j)))
    (hy : q80 (256 + 128 * m) = ys)
    (hhi : 30 * (256 + 128 * m + 16384) < 4493 ^ 2) :
    xs ++ ys = (List.range (m + 128)).map (fun j => q71 (7680 + 3840 * (j + 1)) - q71 (7680 + 3840 * j)) := by
  rw [hx, ← hy]
  have h16k : (8 : ℕ) * 2 ^ (7 + 4) = 16384 := by norm_num
  have hb := q83 7 4 (256 + 128 * m) (Nat.le_add_right 256 _) (by rw [h16k]; exact hhi)
  change (List.range m).map _ ++ q77 7 4 (256 + 128 * m) = _
  rw [hb]
  have h128 : (2 : ℕ) ^ 7 = 128 := by norm_num
  have h3840 : 30 * (8 * 2 ^ 4) = 3840 := by norm_num
  rw [h128, h3840]
  have hcongr : (List.range 128).map (fun j =>
      q71 (30 * (256 + 128 * m) + 3840 * (j + 1)) - q71 (30 * (256 + 128 * m) + 3840 * j)) =
      (List.range 128).map (fun j =>
      q71 (7680 + 3840 * (m + j + 1)) - q71 (7680 + 3840 * (m + j))) := by
    apply List.map_congr_left; intro j _
    rw [show 30 * (256 + 128 * m) + 3840 * (j + 1) = 7680 + 3840 * (m + j + 1) by ring,
      show 30 * (256 + 128 * m) + 3840 * j = 7680 + 3840 * (m + j) by ring]
  rw [hcongr]
  exact q86 m 128 (fun j => q71 (7680 + 3840 * (j + 1)) - q71 (7680 + 3840 * j))

def q91 : List ℕ → List ℕ
  | a :: b :: c :: d :: rest => (a + b + c + d) :: q91 rest
  | _ => []

private lemma q92 (g : ℕ → ℕ) (hg : ∀ i, g i ≤ g (i + 1)) : ∀ m : ℕ,
    q91 ((List.range (4 * m)).map (fun j => g (j + 1) - g j)) =
      (List.range m).map (fun i => g (4 * (i + 1)) - g (4 * i))
  | 0 => rfl
  | m + 1 => by
    have h4 : 4 * (m + 1) = 4 + 4 * m := by ring
    rw [h4, ← q86 4 (4 * m) (fun j => g (j + 1) - g j)]
    have hr4 : List.range 4 = [0, 1, 2, 3] := by decide
    rw [hr4]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, q91]
    have htele : (g 1 - g 0) + (g 2 - g 1) + (g 3 - g 2) + (g 4 - g 3) = g 4 - g 0 := by
      have h0 := hg 0; have h1 := hg 1; have h2 := hg 2; have h3 := hg 3
      norm_num at h0 h1 h2 h3; omega
    rw [htele]
    have ih := q92 (fun j => g (4 + j)) (fun j => hg (4 + j)) m
    have hshift : (List.range (4 * m)).map (fun j => g (4 + j + 1) - g (4 + j)) =
        (List.range (4 * m)).map (fun j => g (4 + (j + 1)) - g (4 + j)) := by
      apply List.map_congr_left; intro j _; congr 2
    rw [hshift, ih]
    rw [show m + 1 = 1 + m by omega, ← q86 1 m (fun i => g (4 * (i + 1)) - g (4 * i))]
    have hr1 : List.range 1 = [0] := rfl
    rw [hr1]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    congr 1
    apply List.map_congr_left
    intro i _
    congr 2 <;> ring

-- Prefix sums and 3-pointer stream checkers
def q93 (acc : ℕ) : List ℕ → List ℕ
  | [] => [acc]
  | x :: xs => acc :: q93 (acc + x) xs

private lemma q94 (acc : ℕ) : ∀ xs : List ℕ, (q93 acc xs).length = xs.length + 1
  | [] => rfl
  | x :: xs => by simp [q93, q94 (acc + x) xs]

private lemma q95 (acc : ℕ) : ∀ (xs : List ℕ) (i : ℕ) (hi : i < (q93 acc xs).length),
    (q93 acc xs)[i] = acc + (xs.take i).sum
  | [], 0, _ => by simp [q93]
  | [], i + 1, hi => by simp [q93] at hi
  | x :: xs, 0, _ => by simp [q93]
  | x :: xs, i + 1, hi => by
    simp only [q93, List.getElem_cons_succ, List.take_succ_cons, List.sum_cons]
    rw [q95 (acc + x) xs i (by simpa [q93] using hi)]
    omega

private lemma q96 (g : ℕ → ℕ) (hg : ∀ i, g i ≤ g (i + 1)) (n : ℕ) :
    ∀ k ≤ n, (((List.range n).map (fun j => g (j + 1) - g j)).take k).sum = g k - g 0
  | 0, _ => by simp
  | k + 1, hk => by
    rw [← List.map_take, List.take_range, Nat.min_eq_left hk, List.range_succ, List.map_append,
      List.map_singleton, List.sum_append, List.sum_singleton]
    have ih := q96 g hg n k (by omega)
    rw [← List.map_take, List.take_range, Nat.min_eq_left (by omega : k ≤ n)] at ih
    rw [ih]
    have h0k : g 0 ≤ g k := by
      clear ih hk
      induction k with
      | zero => exact le_rfl
      | succ k ihk => exact ihk.trans (hg k)
    have hkk : g k ≤ g (k + 1) := hg k
    omega

private lemma q97 {D M : ℕ} {xs : List ℕ}
    (hxs : xs = (List.range M).map (fun j => q71 (7680 + D * (j + 1)) - q71 (7680 + D * j)))
    {i : ℕ} (hi : i < (q93 0 xs).length) :
    (q93 0 xs)[i] = q71 (7680 + D * i) := by
  have hlen : xs.length = M := by rw [hxs, List.length_map, List.length_range]
  have hl := q94 0 xs
  have him : i ≤ M := by omega
  rw [q95 0 xs i hi, zero_add, hxs]
  have ht := q96 (fun j => q71 (7680 + D * j))
    (fun j => q72 (Nat.add_le_add_left (Nat.mul_le_mul_left D (Nat.le_succ j)) 7680)) M i him
  rw [ht]
  have h0 : q71 (7680 + D * 0) = 0 := by simp [q71]
  rw [h0, Nat.sub_zero]

def q98 (d : ℕ) (xs : List ℕ) : List ℕ :=
  match d with
  | 0 => xs
  | 1 => xs.tail
  | 2 => xs.tail.tail
  | 3 => xs.tail.tail.tail
  | _ => xs.drop d

private lemma q99 (xs : List ℕ) (a d : ℕ) :
    q98 d (xs.drop a) = xs.drop (a + d) := by
  match d with
  | 0 => simp [q98]
  | 1 => simp [q98]
  | 2 => simp [q98, Nat.add_assoc]
  | 3 => simp [q98, Nat.add_assoc]
  | d + 4 => simp [q98, List.drop_drop]

def q100 (j3 j4 j5 : ℕ → ℕ) : ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _, _ => true
  | steps + 1, t, p3, p4, p5 =>
    match p3, p4, p5 with
    | v3 :: _, v4 :: _, v5 :: _ =>
      Nat.ble (v3 + v5) (2 * v4) &&
      q100 j3 j4 j5 steps (t + 1)
        (q98 (j3 (t + 1) - j3 t) p3)
        (q98 (j4 (t + 1) - j4 t) p4)
        (q98 (j5 (t + 1) - j5 t) p5)
    | _, _, _ => false

private lemma q101 (P : List ℕ) (j3 j4 j5 : ℕ → ℕ)
    (h3 : ∀ t, j3 t ≤ j3 (t + 1)) (h4 : ∀ t, j4 t ≤ j4 (t + 1)) (h5 : ∀ t, j5 t ≤ j5 (t + 1)) :
    ∀ steps t0,
    q100 j3 j4 j5 steps t0 (P.drop (j3 t0)) (P.drop (j4 t0)) (P.drop (j5 t0)) = true →
    ∀ t, t0 ≤ t → t < t0 + steps →
      ∃ (hi3 : j3 t < P.length) (hi4 : j4 t < P.length) (hi5 : j5 t < P.length),
        P[j3 t] + P[j5 t] ≤ 2 * P[j4 t]
  | 0, _, _, _, h1, h2 => by omega
  | steps + 1, t0, hok, t, ht1, ht2 => by
    simp only [q100] at hok
    cases hp3 : P.drop (j3 t0) with
    | nil => rw [hp3] at hok; simp at hok
    | cons v3 r3 =>
      cases hp4 : P.drop (j4 t0) with
      | nil => rw [hp3, hp4] at hok; simp at hok
      | cons v4 r4 =>
        cases hp5 : P.drop (j5 t0) with
        | nil => rw [hp3, hp4, hp5] at hok; simp at hok
        | cons v5 r5 =>
          rw [hp3, hp4, hp5] at hok
          simp only [Bool.and_eq_true, Nat.ble_eq] at hok
          rcases Nat.eq_or_lt_of_le ht1 with rfl | hlt
          · have hi3 : j3 t0 < P.length := by
              by_contra h; rw [List.drop_eq_nil_of_le (by omega)] at hp3; cases hp3
            have hi4 : j4 t0 < P.length := by
              by_contra h; rw [List.drop_eq_nil_of_le (by omega)] at hp4; cases hp4
            have hi5 : j5 t0 < P.length := by
              by_contra h; rw [List.drop_eq_nil_of_le (by omega)] at hp5; cases hp5
            have hv3 : P[j3 t0] = v3 := by
              have hlen : 0 < (P.drop (j3 t0)).length := by rw [hp3]; simp
              have := List.getElem_drop (xs := P) (i := j3 t0) (j := 0) (h := hlen)
              simp only [Nat.add_zero, hp3, List.getElem_cons_zero] at this; exact this.symm
            have hv4 : P[j4 t0] = v4 := by
              have hlen : 0 < (P.drop (j4 t0)).length := by rw [hp4]; simp
              have := List.getElem_drop (xs := P) (i := j4 t0) (j := 0) (h := hlen)
              simp only [Nat.add_zero, hp4, List.getElem_cons_zero] at this; exact this.symm
            have hv5 : P[j5 t0] = v5 := by
              have hlen : 0 < (P.drop (j5 t0)).length := by rw [hp5]; simp
              have := List.getElem_drop (xs := P) (i := j5 t0) (j := 0) (h := hlen)
              simp only [Nat.add_zero, hp5, List.getElem_cons_zero] at this; exact this.symm
            exact ⟨hi3, hi4, hi5, by omega⟩
          · have hd3 : q98 (j3 (t0 + 1) - j3 t0) (v3 :: r3) = P.drop (j3 (t0 + 1)) := by
              rw [← hp3, q99, Nat.add_sub_of_le (h3 t0)]
            have hd4 : q98 (j4 (t0 + 1) - j4 t0) (v4 :: r4) = P.drop (j4 (t0 + 1)) := by
              rw [← hp4, q99, Nat.add_sub_of_le (h4 t0)]
            have hd5 : q98 (j5 (t0 + 1) - j5 t0) (v5 :: r5) = P.drop (j5 (t0 + 1)) := by
              rw [← hp5, q99, Nat.add_sub_of_le (h5 t0)]
            rw [hd3, hd4, hd5] at hok
            exact q101 P j3 j4 j5 h3 h4 h5 steps (t0 + 1) hok.2 t (by omega) (by omega)

def q102 (j3 j4 j5 : ℕ → ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → ℕ
  | 0, _, acc, _, _, _ => acc
  | steps + 1, k, acc, p3, p4, p5 =>
    match p3, p4, p5 with
    | v3 :: _, v4 :: _, v5 :: _ =>
      let inc := match Nat.blt (2 * v4) (v3 + v5) with | true => 1 | false => 0
      q102 j3 j4 j5 steps (k + 1) (acc + inc)
        (q98 (j3 (k + 1) - j3 k) p3)
        (q98 (j4 (k + 1) - j4 k) p4)
        (q98 (j5 (k + 1) - j5 k) p5)
    | _, _, _ => 0

private lemma q103 (P : List ℕ) (j3 j4 j5 : ℕ → ℕ)
    (h3 : ∀ k, j3 k ≤ j3 (k + 1)) (h4 : ∀ k, j4 k ≤ j4 (k + 1)) (h5 : ∀ k, j5 k ≤ j5 (k + 1)) :
    ∀ steps k0 acc,
    (∀ k, k0 ≤ k → k < k0 + steps → j3 k < P.length ∧ j4 k < P.length ∧ j5 k < P.length) →
    q102 j3 j4 j5 steps k0 acc (P.drop (j3 k0)) (P.drop (j4 k0)) (P.drop (j5 k0)) =
      acc + ((Finset.Ico k0 (k0 + steps)).filter (fun k =>
        2 * P.getD (j4 k) 0 < P.getD (j3 k) 0 + P.getD (j5 k) 0)).card
  | 0, k0, acc, _ => by simp [q102]
  | steps + 1, k0, acc, hbd => by
    simp only [q102]
    have h0 := hbd k0 (le_refl k0) (by omega)
    cases hp3 : P.drop (j3 k0) with
    | nil =>
      have : P.length ≤ j3 k0 := by have := congrArg List.length hp3; simp at this; omega
      omega
    | cons v3 r3 =>
      cases hp4 : P.drop (j4 k0) with
      | nil =>
        have : P.length ≤ j4 k0 := by have := congrArg List.length hp4; simp at this; omega
        omega
      | cons v4 r4 =>
        cases hp5 : P.drop (j5 k0) with
        | nil =>
          have : P.length ≤ j5 k0 := by have := congrArg List.length hp5; simp at this; omega
          omega
        | cons v5 r5 =>
          dsimp only
          have hv3 : P.getD (j3 k0) 0 = v3 := by
            rw [List.getD_eq_getElem _ _ h0.1]
            have hlen : 0 < (P.drop (j3 k0)).length := by rw [hp3]; simp
            have := List.getElem_drop (xs := P) (i := j3 k0) (j := 0) (h := hlen)
            simp only [Nat.add_zero, hp3, List.getElem_cons_zero] at this; exact this.symm
          have hv4 : P.getD (j4 k0) 0 = v4 := by
            rw [List.getD_eq_getElem _ _ h0.2.1]
            have hlen : 0 < (P.drop (j4 k0)).length := by rw [hp4]; simp
            have := List.getElem_drop (xs := P) (i := j4 k0) (j := 0) (h := hlen)
            simp only [Nat.add_zero, hp4, List.getElem_cons_zero] at this; exact this.symm
          have hv5 : P.getD (j5 k0) 0 = v5 := by
            rw [List.getD_eq_getElem _ _ h0.2.2]
            have hlen : 0 < (P.drop (j5 k0)).length := by rw [hp5]; simp
            have := List.getElem_drop (xs := P) (i := j5 k0) (j := 0) (h := hlen)
            simp only [Nat.add_zero, hp5, List.getElem_cons_zero] at this; exact this.symm
          have hd3 : q98 (j3 (k0 + 1) - j3 k0) (v3 :: r3) = P.drop (j3 (k0 + 1)) := by
            rw [← hp3, q99, Nat.add_sub_of_le (h3 k0)]
          have hd4 : q98 (j4 (k0 + 1) - j4 k0) (v4 :: r4) = P.drop (j4 (k0 + 1)) := by
            rw [← hp4, q99, Nat.add_sub_of_le (h4 k0)]
          have hd5 : q98 (j5 (k0 + 1) - j5 k0) (v5 :: r5) = P.drop (j5 (k0 + 1)) := by
            rw [← hp5, q99, Nat.add_sub_of_le (h5 k0)]
          rw [hd3, hd4, hd5]
          have ih := q103 P j3 j4 j5 h3 h4 h5 steps (k0 + 1)
            (acc + match Nat.blt (2 * v4) (v3 + v5) with | true => 1 | false => 0)
            (fun k hk1 hk2 => hbd k (by omega) (by omega))
          rw [ih]
          have hico : Finset.Ico k0 (k0 + (steps + 1)) = insert k0 (Finset.Ico (k0 + 1) (k0 + 1 + steps)) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hico, Finset.filter_insert]
          have hni : k0 ∉ (Finset.Ico (k0 + 1) (k0 + 1 + steps)).filter
              (fun k => 2 * P.getD (j4 k) 0 < P.getD (j3 k) 0 + P.getD (j5 k) 0) := by
            simp only [Finset.mem_filter, Finset.mem_Ico]; omega
          have hinc : (match Nat.blt (2 * v4) (v3 + v5) with | true => 1 | false => 0) =
              if 2 * P.getD (j4 k0) 0 < P.getD (j3 k0) 0 + P.getD (j5 k0) 0 then 1 else 0 := by
            rw [hv3, hv4, hv5]
            cases hb : Nat.blt (2 * v4) (v3 + v5)
            · have hnot : ¬ 2 * v4 < v3 + v5 := by rw [← Nat.blt_eq, hb]; decide
              simp [hnot]
            · have hlt : 2 * v4 < v3 + v5 := Nat.blt_eq.mp hb
              simp [hlt]
          rw [hinc]
          split_ifs with hc
          · rw [Finset.card_insert_of_notMem hni]; omega
          · omega

-- Part 1a: exact count & witness for k < 11896 (n <= 66048)
def q104 (k : ℕ) : ℕ := (3 * k + 1) / 2
def q105 (k : ℕ) : ℕ := 2 * k
def q106 (k : ℕ) : ℕ := (5 * k + 1) / 2

def q107 : List ℕ :=
  (List.range' 1 255).map (fun m => match q2 22 (2 * m + 1) with | true => 0 | false => 1)

def q108 : List ℕ :=
  1 :: (q107 ++
    q61 11 (q45 256 16384)
      (q61 11 (q45 16640 16384) []))

def q109 : List ℕ := q93 0 q108

def q110 (P : List ℕ) : Bool :=
  Nat.beq (q102 q104 q105 q106 11894 1 0
    (P.drop (q104 1)) (P.drop (q105 1)) (P.drop (q106 1))) 875 &&
  Nat.beq (q102 q104 q105 q106 1 11895 0
    (P.drop (q104 11895)) (P.drop (q105 11895)) (P.drop (q106 11895))) 1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q111 : q110 q109 = true := by decide +kernel

private lemma q112 (s len : ℕ) (hs : 256 ≤ s) (hhi : 2 * (s + len) < 331 ^ 2) :
    (List.range len).map (fun i => if q21 (2 * (s + i) + 1) = 0 then 1 else 0) =
      (List.range len).map (fun j => π (2 * (s + j + 1)) - π (2 * (s + j))) := by
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  rw [← q70 (m := s + j) (by omega)]
  have hp := q22 (n := 2 * (s + j) + 1) (by omega) (by omega) (by omega)
  by_cases h : q21 (2 * (s + j) + 1) = 0
  · simp [h, hp.mpr h]
  · simp [h, mt hp.mp h]

private lemma q113 :
    q108 = (List.range 33024).map (fun m => π (2 * (m + 1)) - π (2 * m)) := by
  unfold q108 q107
  have h11 : (16384 : ℕ) = 8 * 2 ^ 11 := by norm_num
  rw [q48 16640 16384, q48 256 16384, h11,
    q68 11 _ [] (fun i hi => q23 (by omega) (by omega)), List.append_nil,
    q68 11 _ _ (fun i hi => q23 (by omega) (by omega))]
  rw [← h11]
  have hsmall : (List.range' 1 255).map (fun m => match q2 22 (2 * m + 1) with | true => 0 | false => 1) =
      (List.range 255).map (fun j => π (2 * (1 + j + 1)) - π (2 * (1 + j))) := by
    have hrange : List.range' 1 255 = (List.range 255).map (fun j => 1 + j) :=
      List.ext_getElem (by simp) (fun i h1 h2 => by simp)
    rw [hrange, List.map_map]
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    dsimp only [Function.comp_apply]
    rw [← q70 (m := 1 + j) (by omega)]
    cases hc : q2 22 (2 * (1 + j) + 1)
    · have hp : (2 * (1 + j) + 1).Prime := q8 (by norm_num) (by omega) (by omega) hc
      simp [hp]
    · have hnp : ¬ (2 * (1 + j) + 1).Prime := fun hp =>
        Bool.false_ne_true ((q7 (bound := 22) hp).symm.trans hc)
      simp [hnp]
  rw [hsmall, q112 256 16384 (by omega) (by norm_num),
    q112 16640 16384 (by omega) (by norm_num)]
  have hc1 : 1 :: (List.range 255).map (fun j => π (2 * (1 + j + 1)) - π (2 * (1 + j))) =
      (List.range 256).map (fun m => π (2 * (m + 1)) - π (2 * m)) := by
    rw [show (256 : ℕ) = 1 + 255 by norm_num, ← q86 1 255]
    simp only [List.range_one, List.map_cons, List.map_nil, List.singleton_append]
    congr 1
  rw [← List.cons_append, hc1, ← List.append_assoc]
  have ha1 := q86 256 16384 (fun m => π (2 * (m + 1)) - π (2 * m))
  have ha2 := q86 16640 16384 (fun m => π (2 * (m + 1)) - π (2 * m))
  rw [show (256 + 16384 : ℕ) = 16640 by norm_num] at ha1
  rw [show (16640 + 16384 : ℕ) = 33024 by norm_num] at ha2
  rw [ha1, ha2]

private lemma q114 : q109.length = 33025 := by
  unfold q109
  rw [q94, q113, List.length_map, List.length_range]

private lemma q115 {i : ℕ} (hi : i < q109.length) :
    q109[i] = π (2 * i) := by
  have him : i ≤ 33024 := by have := q114; omega
  unfold q109
  rw [q95 0 q108 i hi, zero_add, q113]
  have ht := q96 (fun m => π (2 * m))
    (fun m => Nat.monotone_primeCounting (by omega)) 33024 i him
  rw [ht]
  have h0 : π (2 * 0) = 0 := by decide
  rw [h0, Nat.sub_zero]

private lemma q116 (P : List ℕ) (hlen : P.length = 33025)
    (hok : q110 P = true) :
    ((Finset.Ico 1 11895).filter (fun k =>
      2 * P.getD (q105 k) 0 < P.getD (q104 k) 0 + P.getD (q106 k) 0)).card = 875 ∧
    ((Finset.Ico 11895 11896).filter (fun k =>
      2 * P.getD (q105 k) 0 < P.getD (q104 k) 0 + P.getD (q106 k) 0)).card = 1 := by
  dsimp only [q110] at hok
  rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at hok
  have h1 := q103 P q104 q105 q106
    (fun k => by unfold q104; omega) (fun k => by unfold q105; omega) (fun k => by unfold q106; omega)
    11894 1 0 (fun k hk1 hk2 => by unfold q104 q105 q106; omega)
  have h2 := q103 P q104 q105 q106
    (fun k => by unfold q104; omega) (fun k => by unfold q105; omega) (fun k => by unfold q106; omega)
    1 11895 0 (fun k hk1 hk2 => by unfold q104 q105 q106; omega)
  have h1' : q102 q104 q105 q106 11894 1 0
      (P.drop (q104 1)) (P.drop (q105 1)) (P.drop (q106 1)) =
      ((Finset.Ico 1 11895).filter (fun k =>
        2 * P.getD (q105 k) 0 < P.getD (q104 k) 0 + P.getD (q106 k) 0)).card := by
    rw [show (11895 : ℕ) = 1 + 11894 by norm_num]; exact h1.trans (Nat.zero_add _)
  have h2' : q102 q104 q105 q106 1 11895 0
      (P.drop (q104 11895)) (P.drop (q105 11895)) (P.drop (q106 11895)) =
      ((Finset.Ico 11895 11896).filter (fun k =>
        2 * P.getD (q105 k) 0 < P.getD (q104 k) 0 + P.getD (q106 k) 0)).card := by
    rw [show (11896 : ℕ) = 11895 + 1 by norm_num]; exact h2.trans (Nat.zero_add _)
  exact ⟨h1'.symm.trans hok.1, h2'.symm.trans hok.2⟩

private lemma q117 :
    Nat.count (fun k : ℕ => 2 * π (4 * k) < π (3 * k) + π (5 * k)) 11896 = 876 ∧
    (2 * π (4 * 11895) < π (3 * 11895) + π (5 * 11895)) := by
  have ⟨hc1, hc2⟩ := q116 q109 q114 q111
  have hlen := q114
  have hcongr : ∀ a b, 1 ≤ a → b ≤ 11896 →
      (Finset.Ico a b).filter (fun k => 2 * π (4 * k) < π (3 * k) + π (5 * k)) =
      (Finset.Ico a b).filter (fun k =>
        2 * q109.getD (q105 k) 0 < q109.getD (q104 k) 0 + q109.getD (q106 k) 0) := by
    intro a b ha hb
    apply Finset.filter_congr
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk3 : q104 k < q109.length := by unfold q104; omega
    have hk4 : q105 k < q109.length := by unfold q105; omega
    have hk5 : q106 k < q109.length := by unfold q106; omega
    rw [List.getD_eq_getElem _ _ hk3, List.getD_eq_getElem _ _ hk4, List.getD_eq_getElem _ _ hk5,
      q115 hk3, q115 hk4, q115 hk5]
    have h3e : π (2 * q104 k) = π (3 * k) := (q69 (n := 3 * k) (by omega)).symm
    have h4e : π (2 * q105 k) = π (4 * k) := by rw [show 2 * q105 k = 4 * k by unfold q105; omega]
    have h5e : π (2 * q106 k) = π (5 * k) := (q69 (n := 5 * k) (by omega)).symm
    rw [h3e, h4e, h5e]
  have hwit_card : ((Finset.Ico 11895 11896).filter (fun k => 2 * π (4 * k) < π (3 * k) + π (5 * k))).card = 1 := by
    rw [hcongr 11895 11896 (by omega) (by omega)]; exact hc2
  have hwit : 2 * π (4 * 11895) < π (3 * 11895) + π (5 * 11895) := by
    have hne : ((Finset.Ico 11895 11896).filter (fun k => 2 * π (4 * k) < π (3 * k) + π (5 * k))).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨k, hk⟩ := hne
    simp only [Finset.mem_filter, Finset.mem_Ico] at hk
    have hk_eq : k = 11895 := by omega
    exact hk_eq ▸ hk.2
  refine ⟨?_, hwit⟩
  rw [Nat.count_eq_card_filter_range]
  have hsplit : (Finset.range 11896).filter (fun k => 2 * π (4 * k) < π (3 * k) + π (5 * k)) =
      (Finset.Ico 1 11895).filter (fun k => 2 * π (4 * k) < π (3 * k) + π (5 * k)) ∪
      (Finset.Ico 11895 11896).filter (fun k => 2 * π (4 * k) < π (3 * k) + π (5 * k)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    constructor
    · rintro ⟨hk, hlt⟩
      have hk0 : 1 ≤ k := by
        by_contra h
        have hkz : k = 0 := by omega
        subst hkz; simp only [mul_zero] at hlt; omega
      by_cases h11 : k < 11895
      · exact Or.inl ⟨⟨hk0, h11⟩, hlt⟩
      · exact Or.inr ⟨⟨by omega, hk⟩, hlt⟩
    · rintro (⟨⟨_, hk⟩, hlt⟩ | ⟨⟨_, hk⟩, hlt⟩) <;> exact ⟨by omega, hlt⟩
  have hdisj : Disjoint
      ((Finset.Ico 1 11895).filter (fun k => 2 * π (4 * k) < π (3 * k) + π (5 * k)))
      ((Finset.Ico 11895 11896).filter (fun k => 2 * π (4 * k) < π (3 * k) + π (5 * k))) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [Finset.mem_filter, Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hcongr 1 11895 (by omega) (by omega), hc1, hwit_card]

-- Part 1b: exact verification for 11896 ≤ k < 20000 (origin 35000 = 2 * 17500, up to 100536)
def q118 (t : ℕ) : ℕ := 344 + (3 * t + 1) / 2
def q119 (t : ℕ) : ℕ := 6292 + 2 * t
def q120 (t : ℕ) : ℕ := 12240 + (5 * t + 1) / 2

def q121 : List ℕ :=
  q61 11 (q45 17500 16384)
    (q61 11 (q45 33884 16384) [])

def q122 : List ℕ := q93 0 q121

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q123 :
    q100 q118 q119 q120 8104 0
      (q122.drop (q118 0)) (q122.drop (q119 0)) (q122.drop (q120 0)) = true := by
  decide +kernel

private lemma q124 :
    q121 = (List.range 32768).map (fun j => π (35000 + 2 * (j + 1)) - π (35000 + 2 * j)) := by
  unfold q121
  have h11 : (16384 : ℕ) = 8 * 2 ^ 11 := by norm_num
  rw [q48 33884 16384, q48 17500 16384, h11,
    q68 11 _ [] (fun i hi => q23 (by omega) (by omega)), List.append_nil,
    q68 11 _ _ (fun i hi => q23 (by omega) (by omega))]
  rw [← h11, q112 17500 16384 (by omega) (by norm_num),
    q112 33884 16384 (by omega) (by norm_num)]
  have h1 : (List.range 16384).map (fun j => π (2 * (17500 + j + 1)) - π (2 * (17500 + j))) =
      (List.range 16384).map (fun j => π (35000 + 2 * (j + 1)) - π (35000 + 2 * j)) := by
    apply List.map_congr_left; intro j _
    rw [show 2 * (17500 + j + 1) = 35000 + 2 * (j + 1) by ring, show 2 * (17500 + j) = 35000 + 2 * j by ring]
  have h2 : (List.range 16384).map (fun j => π (2 * (33884 + j + 1)) - π (2 * (33884 + j))) =
      (List.range 16384).map (fun j => π (35000 + 2 * (16384 + j + 1)) - π (35000 + 2 * (16384 + j))) := by
    apply List.map_congr_left; intro j _
    rw [show 2 * (33884 + j + 1) = 35000 + 2 * (16384 + j + 1) by ring,
      show 2 * (33884 + j) = 35000 + 2 * (16384 + j) by ring]
  rw [h1, h2]
  have ha := q86 16384 16384 (fun j => π (35000 + 2 * (j + 1)) - π (35000 + 2 * j))
  rw [show (16384 + 16384 : ℕ) = 32768 by norm_num] at ha
  exact ha

private lemma q125 {i : ℕ} (hi : i < q122.length) :
    q122[i] = π (35000 + 2 * i) - π 35000 := by
  have hlen : q121.length = 32768 := by rw [q124, List.length_map, List.length_range]
  have hl := q94 0 q121
  have him : i ≤ 32768 := by unfold q122 at hi; omega
  unfold q122
  rw [q95 0 q121 i hi, zero_add, q124]
  have ht := q96 (fun j => π (35000 + 2 * j))
    (fun j => Nat.monotone_primeCounting (by omega)) 32768 i him
  simpa using ht

private lemma q126 :
    ∀ k : ℕ, 11896 ≤ k → k < 20000 → ¬ (2 * π (4 * k) < π (3 * k) + π (5 * k)) := by
  have hst := q101 q122 q118 q119 q120
    (fun t => by unfold q118; omega)
    (fun t => by unfold q119; omega)
    (fun t => by unfold q120; omega) 8104 0 q123
  intro k hk1 hk2
  set t := k - 11896
  have ht0 : 0 ≤ t := Nat.zero_le _
  have ht1 : t < 8104 := by omega
  have h3e : π (35000 + 2 * q118 t) = π (3 * k) := by
    have := q69 (n := 3 * k) (by omega)
    rw [show 2 * ((3 * k + 1) / 2) = 35000 + 2 * q118 t by unfold q118; omega] at this
    exact this.symm
  have h4e : π (35000 + 2 * q119 t) = π (4 * k) := by
    rw [show 35000 + 2 * q119 t = 4 * k by unfold q119; omega]
  have h5e : π (35000 + 2 * q120 t) = π (5 * k) := by
    have := q69 (n := 5 * k) (by omega)
    rw [show 2 * ((5 * k + 1) / 2) = 35000 + 2 * q120 t by unfold q120; omega] at this
    exact this.symm
  have hm3 : π 35000 ≤ π (3 * k) := Nat.monotone_primeCounting (by omega)
  have hm4 : π 35000 ≤ π (4 * k) := Nat.monotone_primeCounting (by omega)
  have hm5 : π 35000 ≤ π (5 * k) := Nat.monotone_primeCounting (by omega)
  obtain ⟨hi3, hi4, hi5, hineq⟩ := hst t ht0 ht1
  have hp3 := q125 hi3
  have hp4 := q125 hi4
  have hp5 := q125 hi5
  rw [hp3, hp4, hp5, h3e, h4e, h5e] at hineq
  clear hi3 hi4 hi5 hp3 hp4 hp5 h3e h4e h5e hst
  omega

-- Part 2: coarse verification for 20000 ≤ k < 60000 (D = 60, step = 10)
def q127 (t : ℕ) : ℕ := 873 + t / 2
def q128 (t : ℕ) : ℕ := 1205 + (1 + 2 * t) / 3
def q129 (t : ℕ) : ℕ := 1540 + (2 + 5 * t) / 6

def q130 : List ℕ := q81 12 256 ++ q81 10 8448
def q131 : List ℕ := q93 0 q130

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q132 :
    q100 q127 q128 q129 4000 0
      (q131.drop (q127 0)) (q131.drop (q128 0)) (q131.drop (q129 0)) = true := by
  decide +kernel

private lemma q133 :
    q130 = (List.range 5120).map (fun j => q71 (7680 + 60 * (j + 1)) - q71 (7680 + 60 * j)) := by
  unfold q130
  have h1 := q85 12 256 (by norm_num) (by norm_num)
  have h2 := q85 10 8448 (by norm_num) (by norm_num)
  rw [h1, h2]
  have hd12 : (2 : ℕ) ^ 12 = 4096 := by norm_num
  have hd10 : (2 : ℕ) ^ 10 = 1024 := by norm_num
  have hs1 : 30 * 256 = 7680 := by norm_num
  rw [hd12, hd10, hs1]
  have hcongr : (List.range 1024).map (fun j =>
      q71 (30 * 8448 + 60 * (j + 1)) - q71 (30 * 8448 + 60 * j)) =
      (List.range 1024).map (fun j =>
      q71 (7680 + 60 * (4096 + j + 1)) - q71 (7680 + 60 * (4096 + j))) := by
    apply List.map_congr_left; intro j _
    rw [show 30 * 8448 + 60 * (j + 1) = 7680 + 60 * (4096 + j + 1) by ring,
      show 30 * 8448 + 60 * j = 7680 + 60 * (4096 + j) by ring]
  rw [hcongr]
  have ha := q86 4096 1024 (fun j => q71 (7680 + 60 * (j + 1)) - q71 (7680 + 60 * j))
  rw [show (4096 + 1024 : ℕ) = 5120 by norm_num] at ha
  exact ha

private lemma q134 {i : ℕ} (hi : i < q131.length) :
    q131[i] = q71 (7680 + 60 * i) :=
  q97 q133 hi

private lemma q135 :
    ∀ k : ℕ, 20000 ≤ k → k < 60000 → ¬ (2 * π (4 * k) < π (3 * k) + π (5 * k)) := by
  have hst := q101 q131 q127 q128 q129
    (fun t => by unfold q127; omega)
    (fun t => by unfold q128; omega)
    (fun t => by unfold q129; omega) 4000 0 q132
  intro k hk1 hk2
  set t := (k - 20000) / 10
  have ht0 : 0 ≤ t := Nat.zero_le _
  have ht1 : t < 4000 := by omega
  have h3k : 7680 ≤ 3 * k := by omega
  have h4k : 7680 ≤ 4 * k := by omega
  have h5k : 7680 ≤ 5 * k := by omega
  have hle3 : q71 (3 * k) ≤ q71 (7680 + 60 * q127 t) := q72 (by unfold q127; omega)
  have hle4 : q71 (7680 + 60 * q128 t) ≤ q71 (4 * k) := q72 (by unfold q128; omega)
  have hle5 : q71 (5 * k) ≤ q71 (7680 + 60 * q129 t) := q72 (by unfold q129; omega)
  obtain ⟨hi3, hi4, hi5, hineq⟩ := hst t ht0 ht1
  have hp3 := q134 hi3
  have hp4 := q134 hi4
  have hp5 := q134 hi5
  rw [hp3, hp4, hp5] at hineq
  have hmain : q71 (3 * k) + q71 (5 * k) ≤ 2 * q71 (4 * k) :=
    (Nat.add_le_add hle3 hle5).trans (hineq.trans (Nat.mul_le_mul_left 2 hle4))
  exact q73 h3k h4k h5k hmain

private def q136 : List ℕ := [
  27, 23, 28, 24, 31, 24, 28, 26, 30, 23, 28, 24, 26, 22, 27, 25, 20, 29, 24, 27, 29, 25, 27, 22, 23, 30, 22, 19, 29, 28, 22, 29,
  24, 29, 24, 22, 23, 23, 26, 21, 30, 22, 26, 26, 26, 21, 19, 20, 27, 23, 26, 28, 25, 21, 22, 25, 24, 28, 24, 26, 25, 21, 26, 24,
  24, 19, 28, 26, 29, 19, 20, 21, 24, 23, 25, 22, 23, 26, 20, 28, 26, 17, 21, 28, 22, 23, 22, 29, 23, 22, 23, 22, 19, 24, 21, 24,
  23, 25, 23, 22, 20, 23, 26, 27, 21, 27, 23, 24, 26, 20, 24, 24, 23, 19, 24, 22, 20, 24, 21, 23, 25, 27, 21, 21, 28, 19, 18, 25,
  18, 26, 23, 24, 21, 23, 22, 22, 21, 18, 25, 27, 20, 24, 26, 25, 27, 23, 23, 20, 18, 23, 18, 27, 22, 21, 24, 19, 24, 21, 21, 19,
  23, 21, 23, 18, 22, 24, 25, 23, 19, 21, 22, 24, 25, 23, 22, 22, 28, 20, 20, 19, 19, 24, 27, 23, 22, 22, 18, 22, 22, 25, 19, 23,
  23, 18, 24, 25, 20, 19, 22, 22, 25, 22, 20, 26, 23, 26, 24, 19, 25, 22, 22, 22, 22, 20, 26, 24, 23, 16, 22, 19, 22, 24, 16, 19,
  27, 17, 25, 18, 23, 19, 21, 19, 26, 28, 18, 20, 15, 22, 21, 23, 20, 28, 22, 19, 18, 21, 24, 22, 23, 23, 22, 22, 17, 21, 20, 21,
  20, 21, 18, 21, 25, 21, 20, 26, 20, 27, 19, 26, 22, 19, 23, 23, 19, 18, 23, 20, 20, 24, 22, 23, 18, 23, 22, 24, 18, 21, 21, 19,
  21, 23, 21, 28, 19, 21, 17, 22, 21, 19, 24, 19, 24, 19, 23, 19, 25, 26, 21, 18, 22, 26, 21, 21, 23, 16, 23, 20, 19, 19, 23, 22,
  21, 16, 23, 21, 23, 19, 17, 28, 20, 18, 19, 22, 23, 24, 21, 13, 17, 19, 24, 24, 21, 22, 23, 27, 19, 21, 18, 23, 21, 18, 18, 21,
  27, 20, 28, 20, 23, 21, 15, 24, 18, 25, 20, 21, 26, 20, 22, 23, 19, 21, 17, 23, 21, 17, 22, 19, 18, 19, 22, 20, 26, 19, 21, 24,
  18, 18, 25, 16, 19, 23, 23, 23, 21, 26, 19, 23, 17, 18, 17, 20, 18, 24, 22, 18, 26, 17, 20, 22, 19, 18, 24, 22, 24, 20, 22, 14,
  17, 21, 24, 19, 18, 26, 22, 20, 24, 22, 14, 16, 25, 18, 23, 20, 19, 22, 19, 25, 16, 19, 22, 27, 18, 16, 21, 22, 17, 21, 19, 20,
  21, 20, 29, 18, 19, 18, 19, 23, 20, 20, 24, 22, 18, 18, 21, 19, 21, 16, 24, 23, 21, 17, 21, 27, 20, 21, 24, 14, 25, 23, 20, 20,
  19, 17, 25, 23, 16, 23, 20, 24, 16, 21, 20, 23, 17, 24, 18, 21, 17, 16, 21, 23, 23, 17, 23, 22, 21, 23, 19, 25, 16, 21, 19, 24
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q137 : q78 256 = q136 := by decide +kernel

private def q138 : List ℕ := [
  19, 17, 18, 23, 19, 20, 17, 21, 25, 20, 21, 22, 18, 18, 19, 25, 16, 18, 20, 21, 23, 22, 19, 20, 30, 19, 21, 20, 22, 17, 20, 20,
  22, 21, 20, 15, 23, 18, 21, 18, 21, 25, 23, 17, 23, 16, 27, 21, 19, 18, 20, 17, 17, 21, 20, 19, 15, 22, 19, 19, 19, 18, 24, 20,
  22, 22, 18, 19, 20, 23, 19, 23, 15, 18, 21, 20, 22, 24, 23, 20, 20, 24, 18, 18, 20, 21, 22, 25, 23, 18, 19, 22, 22, 20, 17, 22,
  15, 22, 21, 17, 23, 19, 19, 20, 26, 16, 18, 16, 23, 16, 21, 27, 19, 19, 16, 20, 21, 17, 17, 19, 22, 25, 18, 19, 17, 25, 20, 18,
  18, 22, 22, 13, 18, 24, 22, 21, 19, 20, 19, 20, 22, 20, 16, 17, 17, 23, 20, 16, 19, 14, 24, 24, 23, 19, 18, 17, 17, 18, 19, 17,
  20, 20, 20, 22, 19, 27, 17, 23, 19, 17, 19, 23, 19, 21, 20, 23, 20, 19, 14, 22, 21, 20, 21, 19, 21, 13, 17, 17, 22, 23, 24, 26,
  19, 20, 17, 17, 16, 20, 20, 21, 21, 24, 20, 23, 24, 24, 17, 22, 17, 15, 15, 19, 16, 22, 25, 18, 23, 20, 21, 17, 26, 15, 20, 20,
  18, 20, 19, 22, 18, 26, 23, 23, 19, 18, 19, 23, 21, 19, 17, 16, 19, 19, 23, 17, 20, 25, 19, 21, 16, 16, 24, 19, 18, 20, 21, 18,
  22, 19, 21, 22, 22, 17, 21, 22, 21, 13, 14, 24, 19, 24, 18, 17, 22, 20, 16, 20, 18, 22, 19, 22, 20, 18, 24, 19, 21, 16, 18, 20,
  21, 19, 21, 16, 16, 20, 18, 20, 25, 22, 16, 17, 21, 21, 14, 22, 15, 23, 17, 20, 19, 18, 20, 21, 24, 12, 22, 25, 21, 13, 20, 21,
  26, 19, 20, 21, 23, 18, 18, 20, 21, 21, 23, 23, 21, 18, 20, 19, 21, 19, 21, 17, 15, 19, 16, 19, 24, 17, 17, 24, 18, 21, 22, 15,
  18, 21, 15, 20, 18, 15, 19, 21, 17, 27, 15, 19, 20, 13, 24, 22, 23, 14, 21, 26, 23, 14, 22, 18, 19, 22, 18, 22, 17, 21, 19, 17,
  20, 18, 27, 17, 17, 19, 20, 21, 16, 21, 23, 18, 22, 17, 19, 19, 20, 15, 21, 21, 24, 12, 18, 23, 20, 25, 18, 21, 20, 25, 22, 24,
  15, 21, 19, 17, 22, 17, 19, 15, 19, 18, 18, 18, 18, 19, 15, 22, 19, 18, 23, 22, 13, 21, 17, 17, 17, 16, 21, 19, 21, 12, 17, 21,
  24, 21, 18, 20, 18, 17, 22, 19, 21, 18, 18, 21, 18, 21, 23, 22, 19, 18, 22, 19, 15, 17, 23, 18, 16, 22, 23, 23, 19, 17, 18, 23,
  18, 18, 18, 22, 24, 13, 21, 18, 22, 21, 21, 22, 23, 16, 18, 24, 16, 24, 13, 12, 19, 19, 26, 22, 17, 21, 19, 20, 15, 21, 14, 18
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q139 : q78 4352 = q138 := by decide +kernel

private def q140 : List ℕ := [
  22, 23, 19, 17, 13, 22, 23, 21, 20, 18, 24, 18, 16, 18, 15, 18, 24, 15, 19, 19, 21, 24, 17, 19, 17, 20, 18, 17, 17, 21, 20, 20,
  15, 19, 19, 15, 20, 21, 20, 14, 23, 19, 19, 21, 20, 17, 15, 24, 20, 19, 18, 21, 24, 16, 15, 21, 19, 22, 27, 28, 19, 16, 14, 18,
  24, 21, 20, 19, 15, 21, 20, 23, 17, 19, 18, 19, 20, 15, 28, 17, 16, 23, 19, 10, 18, 18, 23, 14, 18, 23, 19, 20, 21, 20, 21, 20,
  18, 22, 16, 19, 18, 20, 16, 18, 22, 20, 16, 17, 19, 18, 18, 19, 18, 22, 23, 19, 15, 24, 25, 18, 19, 20, 17, 22, 10, 20, 18, 20,
  19, 22, 26, 18, 17, 18, 23, 17, 9, 24, 20, 11, 24, 16, 14, 16, 16, 19, 19, 18, 28, 20, 17, 18, 22, 18, 22, 21, 19, 18, 19, 17,
  18, 18, 19, 20, 16, 21, 15, 16, 15, 21, 24, 13, 23, 18, 20, 11, 23, 19, 18, 19, 23, 19, 13, 18, 20, 19, 19, 15, 21, 16, 16, 22,
  19, 17, 19, 17, 22, 22, 20, 19, 21, 19, 14, 17, 19, 18, 25, 17, 24, 21, 19, 17, 25, 18, 24, 16, 23, 19, 17, 18, 22, 18, 23, 18,
  20, 18, 16, 17, 15, 21, 15, 22, 20, 22, 16, 15, 19, 20, 19, 20, 14, 16, 22, 13, 22, 22, 20, 18, 18, 21, 21, 18, 23, 20, 20, 17,
  18, 13, 25, 17, 19, 20, 18, 22, 21, 19, 19, 21, 21, 18, 23, 18, 21, 19, 21, 20, 20, 25, 18, 17, 19, 17, 21, 18, 21, 20, 17, 19,
  20, 18, 17, 18, 17, 16, 21, 20, 20, 21, 22, 18, 19, 23, 23, 11, 20, 17, 18, 21, 24, 20, 20, 16, 18, 18, 16, 20, 19, 21, 19, 21,
  20, 18, 19, 16, 21, 20, 19, 19, 18, 19, 14, 21, 19, 21, 20, 16, 16, 21, 22, 16, 21, 17, 19, 16, 21, 14, 24, 20, 17, 22, 19, 22,
  13, 27, 18, 18, 13, 19, 12, 23, 17, 15, 18, 21, 22, 17, 20, 19, 19, 20, 21, 17, 17, 17, 22, 20, 17, 14, 27, 15, 19, 20, 14, 18,
  24, 16, 19, 26, 18, 14, 25, 15, 18, 22, 17, 23, 16, 19, 18, 21, 16, 21, 19, 13, 19, 20, 23, 20, 19, 18, 19, 18, 25, 15, 19, 18,
  18, 19, 19, 20, 28, 15, 18, 25, 13, 23, 18, 17, 15, 16, 13, 20, 20, 17, 27, 13, 20, 16, 23, 22, 19, 20, 18, 11, 18, 16, 11, 19,
  14, 22, 21, 19, 20, 23, 15, 14, 20, 18, 26, 17, 19, 17, 21, 18, 20, 17, 23, 19, 14, 24, 22, 15, 20, 20, 19, 20, 22, 17, 17, 17,
  17, 16, 18, 11, 16, 20, 16, 19, 17, 13, 20, 22, 13, 19, 16, 22, 18, 22, 19, 18, 18, 13, 24, 18, 12, 24, 25, 21, 22, 18, 18, 17
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q141 : q78 8448 = q140 := by decide +kernel

private def q142 : List ℕ := [
  15, 22, 21, 16, 17, 20, 16, 19, 16, 20, 19, 22, 17, 19, 21, 16, 21, 16, 17, 19, 16, 22, 17, 18, 13, 17, 21, 19, 19, 16, 22, 21,
  19, 21, 19, 17, 21, 18, 21, 16, 21, 20, 19, 15, 18, 18, 14, 18, 14, 23, 16, 17, 19, 20, 16, 21, 23, 20, 22, 15, 20, 21, 20, 15,
  21, 21, 24, 17, 20, 22, 19, 23, 18, 21, 16, 16, 20, 20, 21, 18, 17, 13, 19, 19, 22, 12, 17, 20, 17, 18, 22, 20, 22, 15, 19, 18,
  21, 19, 19, 20, 14, 17, 16, 17, 17, 15, 19, 18, 18, 18, 21, 17, 18, 16, 18, 18, 22, 17, 13, 17, 19, 18, 22, 19, 14, 19, 17, 13,
  19, 20, 20, 21, 19, 21, 19, 17, 17, 19, 17, 24, 18, 20, 19, 18, 19, 16, 20, 23, 19, 22, 12, 18, 15, 23, 9, 20, 14, 21, 22, 22,
  22, 21, 13, 22, 17, 20, 16, 23, 12, 15, 20, 20, 20, 22, 16, 20, 19, 21, 17, 21, 20, 17, 13, 25, 15, 19, 21, 16, 17, 18, 20, 19,
  15, 18, 21, 22, 20, 17, 19, 22, 17, 17, 21, 17, 21, 12, 21, 16, 14, 16, 22, 17, 23, 14, 18, 22, 16, 19, 19, 11, 19, 26, 19, 24,
  14, 15, 21, 23, 20, 17, 18, 21, 22, 22, 18, 18, 20, 24, 18, 17, 16, 23, 17, 21, 19, 22, 21, 19, 18, 20, 17, 16, 18, 19, 17, 18,
  14, 14, 19, 19, 18, 17, 15, 19, 23, 15, 23, 17, 20, 21, 18, 16, 18, 18, 21, 17, 20, 21, 25, 19, 20, 21, 19, 20, 20, 20, 19, 12,
  18, 17, 15, 20, 15, 13, 19, 19, 16, 18, 18, 18, 12, 15, 20, 22, 18, 20, 18, 22, 22, 20, 25, 16, 17, 18, 21, 17, 16, 17, 15, 11,
  21, 13, 19, 21, 17, 17, 16, 19, 18, 23, 19, 19, 16, 15, 23, 17, 19, 23, 18, 15, 14, 17, 18, 16, 24, 18, 15, 17, 14, 19, 14, 19,
  22, 17, 19, 16, 14, 16, 16, 24, 17, 9, 21, 21, 21, 20, 19, 19, 20, 26, 20, 14, 17, 19, 16, 15, 18, 15, 16, 20, 25, 18, 22, 16,
  25, 19, 14, 21, 15, 20, 16, 22, 24, 18, 19, 19, 18, 20, 20, 20, 16, 18, 16, 16, 23, 16, 20, 19, 18, 20, 21, 15, 23, 18, 25, 22,
  15, 19, 18, 17, 14, 17, 18, 16, 18, 21, 20, 24, 16, 19, 13, 20, 21, 19, 17, 17, 25, 16, 16, 21, 15, 19, 20, 24, 12, 19, 19, 22,
  16, 18, 17, 17, 9, 17, 16, 15, 13, 19, 19, 24, 17, 18, 18, 18, 22, 16, 26, 18, 20, 17, 17, 19, 19, 20, 21, 17, 17, 19, 17, 20,
  20, 17, 14, 17, 19, 15, 22, 20, 16, 19, 20, 19, 18, 22, 17, 20, 22, 24, 19, 15, 17, 13, 18, 19, 20, 21, 19, 14, 17, 18, 19, 23
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q143 : q78 12544 = q142 := by decide +kernel

private def q144 : List ℕ := [
  17, 22, 17, 17, 22, 17, 17, 22, 22, 14, 18, 17, 15, 16, 17, 15, 15, 19, 17, 22, 18, 19, 16, 19, 23, 20, 22, 17, 13, 19, 20, 18,
  20, 16, 17, 19, 16, 18, 19, 15, 20, 14, 17, 24, 18, 21, 18, 17, 15, 19, 20, 21, 17, 15, 11, 20, 19, 24, 19, 16, 19, 19, 20, 17,
  20, 15, 14, 14, 18, 20, 19, 22, 22, 18, 19, 22, 24, 15, 21, 17, 17, 21, 17, 18, 20, 17, 20, 14, 19, 19, 18, 18, 21, 20, 20, 20,
  18, 19, 20, 12, 15, 22, 16, 18, 21, 13, 16, 21, 19, 23, 18, 21, 19, 17, 24, 16, 20, 18, 17, 17, 17, 16, 18, 15, 22, 19, 15, 16,
  21, 22, 17, 23, 14, 21, 11, 16, 19, 18, 21, 21, 17, 20, 15, 15, 20, 20, 16, 20, 15, 15, 15, 19, 15, 21, 20, 21, 22, 22, 18, 12,
  16, 16, 21, 18, 20, 16, 20, 18, 16, 14, 17, 19, 21, 14, 15, 19, 21, 17, 24, 15, 19, 16, 17, 27, 12, 21, 21, 16, 14, 16, 19, 17,
  12, 21, 16, 21, 17, 19, 13, 15, 19, 23, 19, 14, 17, 20, 21, 18, 19, 19, 21, 16, 18, 17, 19, 22, 16, 17, 21, 17, 18, 15, 17, 18,
  21, 15, 22, 19, 17, 17, 16, 23, 21, 14, 14, 15, 15, 18, 17, 26, 23, 13, 16, 20, 15, 18, 17, 18, 18, 15, 18, 24, 19, 20, 22, 19,
  20, 21, 13, 14, 12, 14, 18, 20, 25, 20, 17, 17, 12, 17, 19, 24, 16, 13, 18, 22, 24, 14, 15, 15, 20, 19, 17, 11, 17, 19, 21, 21,
  15, 15, 18, 25, 12, 20, 20, 24, 15, 25, 18, 17, 18, 14, 22, 16, 19, 23, 21, 17, 15, 20, 16, 19, 19, 16, 18, 15, 21, 15, 21, 17,
  22, 16, 22, 16, 19, 16, 21, 17, 15, 18, 22, 20, 16, 15, 21, 19, 17, 15, 17, 21, 17, 21, 19, 20, 18, 20, 14, 15, 20, 19, 20, 21,
  17, 15, 15, 17, 20, 24, 14, 18, 18, 23, 17, 17, 19, 23, 21, 19, 24, 20, 20, 15, 18, 19, 14, 17, 16, 18, 18, 19, 12, 18, 16, 16,
  16, 17, 16, 17, 21, 21, 17, 23, 22, 15, 15, 17, 21, 18, 19, 23, 21, 13, 13, 25, 17, 16, 21, 15, 16, 23, 19, 15, 16, 17, 18, 20,
  13, 20, 19, 17, 15, 24, 16, 17, 18, 22, 12, 20, 20, 20, 19, 19, 18, 14, 17, 19, 26, 12, 17, 19, 21, 18, 16, 17, 19, 17, 15, 17,
  19, 26, 19, 11, 17, 20, 19, 18, 19, 19, 20, 22, 18, 14, 15, 17, 20, 22, 16, 15, 16, 21, 23, 16, 15, 19, 18, 19, 23, 16, 17, 14,
  18, 20, 16, 15, 21, 22, 15, 22, 23, 19, 18, 21, 20, 19, 18, 13, 20, 18, 12, 21, 15, 15, 20, 14, 22, 19, 19, 19, 17, 13, 20, 17
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q145 : q78 16640 = q144 := by decide +kernel

private def q146 : List ℕ := [
  19, 17, 19, 16, 12, 18, 22, 19, 19, 19, 18, 17, 20, 15, 19, 14, 15, 18, 16, 18, 19, 17, 14, 19, 17, 18, 14, 18, 19, 11, 18, 19,
  22, 16, 13, 20, 16, 15, 17, 23, 21, 20, 23, 15, 16, 17, 16, 19, 18, 15, 23, 17, 21, 19, 14, 24, 16, 21, 15, 20, 15, 20, 15, 20,
  19, 20, 13, 14, 15, 12, 15, 18, 18, 18, 20, 21, 12, 18, 17, 18, 18, 13, 22, 19, 12, 14, 20, 19, 13, 18, 17, 23, 18, 20, 22, 21,
  11, 22, 19, 17, 21, 14, 14, 22, 17, 20, 22, 17, 22, 18, 15, 15, 19, 16, 24, 23, 12, 15, 18, 14, 16, 21, 13, 19, 17, 17, 22, 22,
  20, 14, 14, 20, 20, 23, 13, 20, 20, 16, 21, 20, 14, 14, 18, 15, 19, 19, 16, 20, 14, 16, 20, 17, 17, 21, 17, 15, 22, 17, 21, 17,
  21, 22, 19, 16, 16, 14, 19, 17, 17, 18, 18, 19, 19, 15, 21, 19, 16, 27, 14, 23, 16, 17, 17, 21, 13, 18, 18, 15, 18, 19, 19, 18,
  9, 18, 19, 16, 16, 16, 18, 22, 18, 20, 17, 18, 18, 18, 16, 20, 23, 15, 13, 22, 18, 21, 24, 11, 16, 18, 11, 27, 15, 21, 17, 16,
  22, 15, 15, 16, 22, 16, 15, 16, 13, 18, 18, 21, 23, 16, 21, 15, 25, 19, 21, 20, 15, 19, 16, 20, 19, 19, 16, 20, 16, 9, 15, 22,
  17, 22, 16, 19, 15, 18, 22, 17, 19, 14, 23, 15, 15, 16, 24, 19, 22, 19, 16, 16, 17, 22, 14, 20, 17, 14, 26, 12, 17, 16, 14, 18,
  15, 14, 26, 19, 20, 18, 18, 17, 15, 17, 24, 15, 16, 24, 16, 17, 18, 21, 19, 16, 13, 19, 19, 19, 20, 18, 19, 18, 15, 18, 17, 12,
  17, 19, 21, 15, 12, 20, 16, 18, 20, 13, 22, 20, 12, 18, 22, 20, 19, 14, 19, 17, 18, 20, 20, 19, 25, 19, 17, 13, 16, 20, 22, 14,
  21, 19, 16, 13, 19, 23, 23, 18, 17, 15, 14, 19, 19, 22, 15, 19, 22, 16, 21, 17, 17, 20, 18, 16, 18, 16, 20, 19, 21, 14, 17, 14,
  10, 18, 22, 18, 18, 19, 22, 16, 13, 20, 19, 17, 16, 18, 13, 14, 13, 23, 13, 17, 20, 13, 21, 17, 18, 19, 17, 19, 25, 22, 15, 14,
  20, 20, 17, 13, 22, 21, 21, 16, 19, 17, 18, 22, 15, 16, 20, 15, 17, 19, 17, 21, 16, 18, 19, 16, 20, 14, 15, 16, 23, 19, 16, 21,
  19, 18, 12, 14, 21, 18, 21, 14, 19, 21, 21, 14, 16, 17, 18, 21, 12, 19, 18, 17, 17, 21, 20, 21, 19, 16, 20, 16, 17, 12, 18, 19,
  19, 20, 18, 16, 18, 14, 19, 22, 23, 17, 16, 18, 16, 16, 14, 21, 16, 19, 15, 18, 19, 18, 17, 14, 24, 10, 14, 18, 14, 15, 16, 18
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q147 : q78 20736 = q146 := by decide +kernel

private def q148 : List ℕ := [
  15, 15, 14, 16, 20, 20, 15, 19, 16, 14, 22, 16, 18, 15, 17, 20, 21, 21, 18, 12, 19, 21, 11, 17, 16, 22, 21, 18, 21, 17, 19, 17,
  18, 15, 14, 18, 23, 16, 24, 18, 16, 20, 18, 19, 16, 15, 15, 18, 18, 12, 13, 21, 15, 16, 18, 20, 18, 19, 19, 16, 21, 21, 14, 22,
  19, 15, 20, 19, 22, 19, 17, 15, 16, 15, 19, 18, 18, 21, 18, 21, 17, 16, 13, 22, 24, 17, 15, 21, 20, 23, 13, 19, 14, 17, 20, 15,
  20, 23, 14, 18, 17, 18, 19, 14, 21, 17, 20, 18, 20, 16, 19, 16, 18, 16, 17, 18, 19, 16, 16, 18, 21, 23, 11, 18, 19, 17, 13, 17,
  15, 18, 16, 18, 16, 17, 21, 18, 17, 17, 20, 20, 20, 19, 15, 12, 22, 18, 16, 16, 16, 18, 20, 23, 19, 16, 24, 18, 11, 15, 16, 20,
  16, 27, 7, 21, 23, 16, 15, 18, 22, 18, 16, 18, 16, 17, 16, 17, 16, 19, 19, 19, 22, 17, 16, 21, 13, 18, 17, 17, 16, 20, 19, 20,
  17, 17, 12, 21, 19, 20, 25, 14, 15, 13, 20, 19, 25, 17, 18, 13, 18, 20, 14, 23, 16, 17, 18, 20, 24, 13, 16, 22, 15, 22, 15, 18,
  15, 12, 16, 22, 15, 21, 17, 23, 21, 20, 15, 16, 17, 14, 18, 13, 22, 12, 16, 21, 16, 15, 20, 15, 20, 20, 21, 21, 17, 20, 19, 18,
  13, 12, 18, 15, 20, 15, 14, 16, 19, 21, 11, 21, 19, 18, 19, 17, 23, 18, 16, 18, 15, 18, 18, 16, 24, 17, 15, 15, 19, 17, 15, 21,
  16, 18, 18, 17, 16, 17, 19, 15, 22, 13, 16, 22, 20, 16, 13, 24, 13, 22, 11, 12, 17, 18, 24, 23, 13, 19, 19, 21, 15, 18, 20, 12,
  19, 20, 19, 21, 21, 15, 17, 21, 22, 17, 13, 16, 20, 23, 20, 19, 19, 17, 16, 18, 22, 19, 13, 15, 16, 22, 19, 11, 16, 21, 17, 11,
  17, 20, 15, 20, 21, 16, 18, 13, 21, 24, 15, 17, 20, 25, 20, 14, 18, 17, 16, 14, 13, 20, 17, 14, 16, 19, 17, 20, 19, 14, 22, 16,
  12, 16, 17, 16, 14, 20, 21, 20, 12, 19, 16, 20, 16, 17, 14, 19, 19, 22, 13, 13, 21, 22, 22, 14, 16, 17, 20, 18, 12, 22, 23, 17,
  15, 18, 16, 13, 19, 13, 19, 12, 20, 23, 17, 18, 16, 17, 15, 19, 22, 18, 18, 15, 16, 19, 20, 18, 12, 15, 21, 20, 17, 16, 19, 15,
  16, 22, 15, 14, 13, 21, 21, 14, 19, 10, 19, 18, 15, 20, 18, 19, 21, 17, 21, 16, 17, 21, 17, 16, 18, 14, 18, 16, 17, 19, 16, 20,
  18, 17, 16, 24, 14, 16, 17, 21, 25, 20, 17, 17, 13, 11, 15, 19, 25, 17, 19, 16, 17, 21, 17, 23, 19, 14, 13, 19, 17, 20, 21, 20
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q149 : q78 24832 = q148 := by decide +kernel

private def q150 : List ℕ := [
  14, 18, 20, 18, 21, 16, 20, 16, 18, 21, 18, 16, 20, 15, 11, 17, 13, 21, 22, 19, 14, 15, 15, 17, 17, 11, 19, 17, 21, 17, 17, 23,
  21, 16, 23, 16, 16, 19, 15, 20, 13, 16, 19, 16, 17, 23, 17, 19, 13, 23, 19, 17, 19, 18, 21, 19, 18, 15, 13, 18, 17, 18, 16, 16,
  23, 15, 15, 18, 20, 16, 13, 17, 18, 18, 17, 23, 16, 22, 16, 16, 17, 15, 24, 14, 17, 22, 14, 19, 18, 20, 12, 17, 19, 12, 13, 19,
  20, 14, 23, 21, 18, 18, 17, 17, 16, 20, 18, 14, 16, 23, 18, 17, 14, 17, 21, 18, 22, 14, 15, 19, 13, 18, 19, 19, 16, 16, 24, 18,
  15, 14, 18, 13, 13, 16, 18, 14, 22, 17, 19, 17, 18, 16, 17, 15, 18, 18, 15, 15, 17, 15, 15, 19, 15, 24, 18, 21, 15, 18, 15, 18,
  20, 20, 21, 15, 22, 18, 20, 17, 15, 24, 21, 21, 20, 17, 20, 16, 20, 10, 19, 14, 21, 18, 17, 20, 17, 17, 14, 19, 15, 14, 12, 12,
  11, 20, 20, 20, 16, 18, 14, 18, 17, 20, 18, 14, 16, 22, 16, 19, 20, 19, 19, 15, 20, 18, 19, 11, 18, 16, 20, 14, 21, 16, 19, 15,
  19, 21, 16, 19, 18, 12, 19, 20, 19, 20, 17, 18, 19, 19, 25, 17, 20, 13, 20, 18, 18, 18, 16, 14, 15, 18, 13, 19, 16, 18, 17, 20,
  18, 21, 16, 19, 14, 18, 14, 18, 14, 13, 21, 18, 16, 22, 16, 18, 17, 13, 18, 23, 16, 18, 19, 21, 17, 16, 18, 14, 16, 16, 20, 18,
  14, 13, 20, 20, 20, 19, 14, 14, 18, 16, 15, 18, 17, 18, 19, 15, 20, 19, 21, 20, 15, 20, 16, 16, 18, 19, 21, 13, 22, 14, 16, 20,
  17, 14, 13, 17, 18, 18, 16, 17, 16, 20, 10, 20, 18, 16, 17, 20, 12, 15, 17, 15, 21, 14, 21, 18, 20, 21, 21, 13, 19, 14, 15, 22,
  15, 17, 21, 16, 15, 16, 16, 17, 19, 16, 16, 19, 19, 14, 20, 18, 17, 10, 12, 21, 16, 15, 16, 19, 13, 25, 14, 18, 18, 17, 15, 18,
  18, 13, 20, 12, 28, 13, 23, 21, 18, 12, 22, 19, 14, 22, 12, 23, 16, 19, 17, 17, 17, 21, 19, 14, 15, 16, 21, 17, 15, 12, 17, 15,
  20, 21, 19, 16, 17, 17, 16, 19, 17, 19, 19, 13, 17, 24, 20, 20, 16, 18, 21, 20, 16, 14, 19, 17, 12, 17, 14, 17, 22, 21, 19, 17,
  18, 16, 16, 19, 17, 15, 13, 17, 14, 14, 13, 27, 19, 15, 17, 17, 21, 11, 14, 15, 13, 18, 15, 20, 18, 20, 17, 15, 18, 13, 19, 15,
  20, 19, 12, 19, 14, 23, 16, 17, 14, 16, 21, 15, 21, 15, 21, 19, 22, 13, 16, 11, 18, 18, 15, 19, 14, 13, 18, 16, 23, 14, 21, 17
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q151 : q78 28928 = q150 := by decide +kernel

private def q152 : List ℕ := [
  15, 21, 15, 19, 17, 21, 16, 16, 15, 16, 18, 15, 14, 20, 19, 16, 18, 20, 13, 18, 21, 15, 18, 16, 17, 15, 25, 21, 16, 18, 17, 17,
  17, 18, 20, 15, 15, 15, 15, 22, 17, 18, 18, 18, 20, 18, 17, 16, 20, 20, 23, 17, 19, 14, 20, 15, 14, 15, 16, 18, 20, 19, 15, 13,
  26, 21, 15, 17, 16, 18, 20, 20, 19, 19, 17, 20, 18, 22, 19, 13, 15, 12, 18, 18, 20, 18, 15, 18, 15, 21, 23, 22, 14, 14, 12, 20,
  18, 18, 18, 15, 18, 20, 12, 20, 21, 19, 15, 16, 15, 19, 20, 15, 18, 14, 16, 13, 18, 21, 17, 20, 21, 14, 20, 18, 15, 18, 24, 23,
  15, 17, 15, 18, 18, 15, 18, 21, 17, 13, 14, 15, 18, 17, 20, 22, 19, 17, 16, 18, 19, 15, 19, 17, 16, 15, 18, 21, 18, 13, 16, 16,
  20, 21, 15, 22, 14, 15, 16, 17, 13, 19, 19, 10, 13, 19, 19, 20, 17, 20, 21, 15, 13, 23, 17, 20, 14, 16, 21, 15, 15, 21, 17, 19,
  14, 15, 18, 16, 16, 19, 16, 20, 15, 17, 14, 15, 12, 21, 15, 15, 22, 16, 24, 16, 15, 17, 21, 15, 18, 14, 17, 15, 20, 19, 19, 21,
  13, 22, 20, 18, 19, 13, 13, 18, 13, 17, 17, 21, 17, 18, 21, 13, 13, 19, 16, 22, 16, 18, 20, 16, 18, 8, 17, 19, 13, 20, 17, 17,
  16, 18, 15, 18, 13, 22, 15, 15, 17, 20, 16, 14, 17, 17, 14, 20, 18, 20, 18, 16, 15, 15, 17, 15, 19, 18, 16, 23, 16, 20, 14, 17,
  16, 17, 22, 15, 10, 17, 16, 20, 18, 9, 15, 15, 17, 20, 14, 22, 22, 18, 19, 15, 16, 22, 16, 13, 19, 16, 16, 17, 16, 18, 15, 18,
  19, 18, 14, 22, 19, 17, 16, 15, 23, 14, 20, 22, 20, 14, 12, 23, 19, 16, 14, 13, 18, 9, 22, 21, 16, 16, 16, 15, 18, 20, 17, 24,
  17, 22, 18, 19, 16, 19, 17, 12, 16, 13, 19, 17, 14, 16, 14, 20, 19, 19, 17, 22, 19, 22, 15, 23, 17, 19, 10, 24, 17, 19, 16, 12,
  19, 17, 17, 16, 18, 16, 17, 19, 17, 15, 15, 14, 18, 17, 22, 17, 17, 12, 16, 18, 20, 17, 14, 22, 18, 16, 12, 16, 12, 14, 17, 16,
  16, 25, 24, 17, 21, 12, 19, 23, 11, 18, 20, 19, 19, 19, 23, 12, 23, 18, 20, 16, 19, 18, 15, 13, 21, 14, 20, 16, 17, 17, 18, 17,
  16, 15, 9, 17, 18, 21, 19, 19, 19, 16, 16, 13, 15, 22, 18, 17, 20, 17, 16, 22, 17, 15, 18, 15, 17, 18, 16, 26, 13, 17, 24, 17,
  13, 18, 21, 17, 20, 11, 21, 16, 17, 17, 21, 25, 15, 14, 20, 13, 19, 15, 19, 18, 19, 22, 18, 18, 15, 23, 17, 18, 19, 18, 17, 16
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q153 : q78 33024 = q152 := by decide +kernel

private def q154 : List ℕ := [
  14, 19, 15, 15, 18, 21, 15, 19, 21, 16, 12, 18, 16, 14, 19, 15, 20, 20, 22, 14, 13, 21, 16, 13, 11, 19, 12, 18, 21, 23, 21, 17,
  17, 14, 12, 17, 17, 15, 13, 10, 21, 20, 19, 18, 16, 15, 19, 13, 20, 20, 14, 16, 12, 20, 18, 17, 17, 21, 16, 18, 14, 16, 25, 21,
  16, 16, 18, 19, 15, 15, 18, 18, 16, 21, 16, 20, 18, 12, 18, 21, 19, 18, 16, 17, 20, 18, 16, 20, 13, 21, 20, 12, 20, 19, 17, 17,
  17, 15, 18, 13, 17, 18, 11, 17, 20, 17, 16, 18, 15, 19, 14, 18, 16, 15, 21, 22, 16, 13, 16, 19, 14, 16, 23, 15, 14, 15, 13, 19,
  20, 16, 18, 16, 20, 15, 14, 12, 14, 17, 25, 19, 20, 19, 13, 13, 16, 13, 19, 16, 17, 20, 15, 19, 18, 16, 22, 17, 21, 20, 20, 13,
  18, 11, 16, 17, 21, 18, 18, 15, 13, 20, 19, 12, 18, 14, 15, 19, 27, 17, 19, 17, 15, 23, 16, 19, 16, 14, 21, 22, 15, 19, 17, 15,
  15, 14, 19, 20, 12, 22, 17, 22, 16, 19, 15, 20, 22, 23, 23, 14, 24, 16, 16, 13, 19, 16, 21, 17, 10, 21, 21, 11, 22, 17, 13, 20,
  14, 22, 16, 14, 19, 14, 23, 13, 20, 17, 12, 22, 14, 22, 16, 16, 15, 18, 13, 22, 12, 19, 17, 16, 16, 19, 11, 18, 18, 19, 20, 17,
  14, 16, 18, 21, 18, 15, 18, 17, 17, 14, 20, 18, 19, 22, 15, 18, 17, 22, 20, 11, 24, 19, 17, 17, 25, 17, 16, 17, 16, 11, 23, 16,
  18, 19, 18, 13, 19, 23, 17, 19, 14, 19, 14, 17, 23, 20, 13, 14, 15, 15, 16, 23, 18, 20, 19, 17, 18, 15, 20, 14, 20, 20, 14, 12,
  18, 18, 22, 17, 14, 21, 14, 20, 17, 13, 20, 19, 17, 18, 20, 13, 18, 15, 21, 19, 11, 16, 19, 14, 17, 18, 17, 18, 22, 13, 15, 18,
  18, 18, 13, 16, 14, 20, 19, 20, 12, 18, 15, 18, 20, 13, 16, 16, 19, 17, 19, 17, 10, 19, 14, 20, 18, 16, 15, 16, 12, 15, 14, 22,
  14, 19, 18, 16, 15, 17, 21, 12, 12, 18, 16, 11, 20, 13, 20, 16, 17, 18, 15, 20, 14, 21, 15, 16, 24, 18, 16, 20, 16, 21, 21, 13,
  21, 17, 18, 15, 20, 18, 17, 18, 19, 16, 14, 11, 20, 18, 21, 23, 19, 16, 18, 13, 19, 14, 18, 12, 16, 20, 28, 14, 14, 10, 19, 20,
  12, 22, 16, 14, 16, 12, 21, 18, 17, 16, 17, 15, 20, 17, 11, 17, 23, 14, 18, 19, 17, 19, 17, 23, 10, 18, 12, 13, 18, 19, 19, 16,
  19, 19, 19, 15, 15, 14, 21, 13, 15, 19, 23, 18, 22, 10, 17, 16, 15, 15, 13, 22, 13, 14, 13, 16, 16, 15, 19, 21, 10, 20, 11, 12
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q155 : q78 37120 = q154 := by decide +kernel

private def q156 : List ℕ := [
  18, 18, 18, 19, 18, 16, 18, 16, 17, 21, 16, 17, 22, 15, 18, 19, 15, 17, 15, 15, 22, 13, 19, 19, 14, 11, 20, 15, 16, 17, 17, 24,
  16, 21, 18, 15, 11, 13, 20, 16, 19, 27, 17, 15, 15, 19, 18, 17, 22, 18, 17, 16, 22, 18, 16, 20, 17, 13, 19, 17, 17, 13, 13, 14,
  22, 17, 15, 15, 18, 14, 13, 15, 17, 22, 17, 21, 16, 23, 20, 15, 15, 15, 15, 14, 20, 24, 19, 17, 12, 16, 23, 20, 20, 18, 20, 11,
  22, 13, 16, 17, 18, 19, 15, 17, 12, 20, 17, 14, 20, 15, 20, 21, 17, 15, 20, 12, 11, 17, 20, 21, 18, 17, 23, 17, 22, 16, 24, 15,
  11, 17, 18, 17, 17, 18, 18, 18, 19, 16, 11, 19, 18, 20, 17, 16, 21, 20, 16, 17, 19, 19, 13, 17, 18, 20, 16, 19, 16, 15, 14, 13,
  11, 16, 15, 19, 21, 17, 13, 19, 18, 17, 14, 16, 16, 17, 18, 17, 14, 22, 13, 21, 19, 15, 15, 15, 19, 14, 17, 18, 20, 17, 18, 20,
  20, 18, 15, 13, 18, 16, 12, 18, 17, 16, 20, 17, 17, 22, 16, 18, 16, 20, 16, 17, 19, 20, 22, 15, 17, 17, 24, 14, 15, 20, 15, 17,
  16, 19, 11, 16, 18, 15, 12, 18, 17, 19, 16, 14, 19, 18, 13, 20, 17, 12, 18, 13, 19, 18, 18, 15, 18, 15, 20, 15, 20, 23, 21, 11,
  16, 16, 9, 16, 18, 20, 14, 17, 17, 20, 16, 17, 18, 18, 17, 16, 18, 20, 17, 13, 15, 21, 19, 18, 19, 17, 18, 15, 13, 14, 15, 19,
  16, 15, 20, 20, 15, 16, 19, 18, 15, 13, 14, 16, 23, 16, 16, 17, 14, 21, 22, 20, 16, 15, 18, 19, 19, 16, 14, 16, 17, 17, 17, 12,
  17, 16, 19, 20, 14, 15, 14, 14, 15, 23, 17, 15, 16, 17, 18, 18, 18, 21, 17, 18, 17, 14, 17, 22, 13, 18, 15, 14, 18, 18, 6, 20,
  16, 23, 21, 17, 18, 24, 20, 17, 20, 19, 19, 13, 17, 14, 14, 22, 16, 17, 14, 15, 16, 17, 21, 19, 19, 16, 17, 10, 15, 13, 19, 19,
  18, 17, 16, 16, 18, 15, 16, 16, 15, 14, 17, 19, 21, 17, 13, 20, 18, 19, 16, 14, 18, 20, 17, 15, 19, 12, 11, 17, 15, 16, 20, 20,
  19, 16, 20, 12, 19, 19, 17, 9, 22, 17, 20, 18, 18, 16, 18, 19, 16, 18, 20, 17, 14, 19, 14, 20, 22, 16, 19, 17, 14, 20, 18, 17,
  15, 14, 16, 20, 13, 15, 19, 15, 19, 15, 16, 14, 19, 16, 16, 17, 17, 12, 21, 15, 18, 16, 13, 12, 14, 17, 20, 18, 18, 22, 20, 11,
  18, 15, 21, 12, 17, 20, 18, 12, 17, 22, 15, 15, 13, 18, 16, 23, 17, 22, 19, 17, 20, 18, 15, 8, 16, 16, 14, 25, 14, 19, 16, 15
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q157 : q78 41216 = q156 := by decide +kernel

private def q158 : List ℕ := [
  16, 16, 17, 23, 15, 19, 17, 16, 18, 14, 18, 14, 23, 16, 12, 19, 20, 15, 18, 15, 24, 15, 13, 19, 19, 16, 12, 13, 15, 19, 20, 19,
  16, 16, 15, 19, 18, 23, 12, 17, 19, 18, 14, 18, 17, 16, 19, 16, 20, 14, 16, 16, 15, 16, 18, 15, 16, 19, 16, 14, 16, 17, 16, 21,
  16, 19, 17, 14, 20, 16, 17, 21, 15, 15, 18, 19, 20, 22, 20, 14, 20, 20, 18, 19, 14, 20, 13, 20, 17, 17, 15, 23, 20, 14, 18, 15,
  15, 11, 15, 12, 18, 15, 18, 17, 12, 16, 22, 18, 23, 12, 23, 18, 16, 15, 20, 16, 17, 12, 17, 19, 18, 15, 15, 11, 21, 19, 14, 18,
  15, 19, 20, 19, 16, 17, 19, 12, 11, 17, 15, 17, 18, 16, 18, 17, 24, 13, 17, 17, 19, 16, 17, 20, 20, 17, 19, 19, 19, 23, 15, 16,
  17, 22, 21, 18, 13, 20, 21, 25, 19, 15, 14, 14, 16, 16, 15, 14, 22, 12, 17, 18, 13, 14, 14, 21, 17, 22, 11, 15, 15, 18, 19, 18,
  14, 15, 14, 12, 19, 17, 18, 18, 21, 17, 16, 13, 13, 22, 18, 16, 16, 17, 16, 19, 18, 14, 19, 20, 15, 16, 16, 18, 22, 17, 23, 18,
  14, 18, 16, 13, 14, 14, 14, 12, 16, 16, 12, 16, 24, 10, 15, 17, 12, 21, 18, 16, 19, 15, 14, 13, 15, 18, 16, 21, 15, 18, 11, 18,
  21, 15, 16, 21, 13, 18, 13, 16, 13, 19, 23, 18, 15, 17, 15, 20, 20, 18, 16, 16, 15, 18, 26, 18, 17, 22, 10, 21, 18, 16, 17, 10,
  17, 18, 14, 18, 20, 22, 10, 16, 12, 21, 20, 20, 20, 17, 17, 15, 20, 17, 18, 18, 16, 20, 15, 18, 19, 18, 19, 20, 17, 22, 13, 17,
  17, 18, 13, 17, 20, 16, 17, 19, 21, 10, 16, 23, 17, 18, 17, 13, 11, 18, 18, 18, 17, 20, 17, 16, 15, 16, 17, 15, 18, 16, 19, 16,
  13, 16, 14, 18, 19, 17, 21, 17, 15, 23, 16, 16, 15, 18, 24, 16, 16, 15, 13, 13, 21, 12, 17, 20, 16, 20, 17, 18, 17, 19, 19, 9,
  20, 14, 15, 20, 15, 17, 18, 15, 19, 17, 18, 15, 20, 17, 26, 20, 16, 17, 19, 16, 15, 16, 15, 17, 19, 9, 20, 17, 18, 19, 11, 15,
  15, 14, 14, 24, 15, 16, 16, 17, 19, 19, 23, 20, 15, 17, 20, 17, 19, 13, 14, 20, 13, 21, 12, 19, 20, 19, 19, 17, 17, 19, 14, 19,
  16, 23, 15, 12, 12, 10, 17, 19, 14, 17, 16, 21, 19, 12, 16, 13, 13, 16, 20, 21, 20, 12, 15, 20, 17, 24, 13, 17, 14, 19, 21, 13,
  16, 13, 14, 15, 14, 13, 21, 16, 16, 18, 24, 17, 18, 18, 18, 18, 16, 16, 21, 21, 17, 17, 18, 15, 15, 22, 16, 15, 14, 17, 19, 17
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q159 : q78 45312 = q158 := by decide +kernel

private def q160 : List ℕ := [
  71, 68, 68, 54, 74, 67, 66, 77, 70, 66, 72, 77, 69, 60, 72, 65, 63, 62, 65, 68, 72, 68, 68, 82, 70, 73, 57, 76, 64, 75, 67, 62,
  75, 69, 56, 71, 70, 64, 66, 66, 61, 65, 64, 77, 69, 65, 59, 68, 66, 70, 61, 60, 59, 70, 62, 75, 67, 67, 72, 61, 71, 66, 68, 59,
  64, 69, 71, 64, 72, 68, 71, 63, 62, 70, 69, 67, 72, 74, 59, 76, 70, 63, 66, 51, 75, 66, 73, 64, 76, 58, 64, 64, 69, 75, 64, 72,
  64, 64, 68, 68, 63, 66, 71, 61, 63, 68, 70, 64, 62, 59, 71, 76, 65, 58, 59, 71, 66, 75, 66, 61, 71, 61, 65, 68, 73, 78, 77, 66,
  61, 73, 67, 63, 64, 69, 70, 64, 57, 69, 66, 69, 61, 75, 61, 71, 67, 63, 72, 63, 63, 77, 74, 69, 71, 61, 68, 66, 72, 71, 74, 68,
  73, 60, 53, 57, 69, 59, 68, 68, 72, 64, 75, 66, 62, 56, 79, 64, 64, 75, 69, 68, 71, 74, 60, 62, 65, 67, 58, 73, 66, 57, 68, 75,
  70, 76, 72, 63, 72, 52, 70, 69, 74, 69, 65, 66, 78, 67, 68, 68, 63, 57, 59, 72, 76, 62, 65, 57, 68, 68, 70, 64, 72, 60, 70, 62,
  78, 68, 72, 67, 75, 68, 56, 66, 67, 69, 61, 70, 68, 72, 63, 67, 55, 69, 66, 73, 64, 62, 68, 71, 61, 72, 56, 58, 74, 62, 76, 71,
  58, 71, 61, 59, 69, 70, 63, 63, 66, 66, 63, 75, 75, 63, 59, 66, 68, 62, 68, 79, 65, 72, 73, 71, 65, 78, 66, 65, 66, 60, 60, 68,
  66, 51, 59, 62, 66, 76, 58, 70, 63, 69, 71, 68, 67, 55, 67, 79, 67, 65, 66, 61, 78, 64, 77, 63, 68, 68, 64, 66, 65, 72, 59, 62,
  64, 70, 74, 67, 63, 71, 72, 57, 62, 82, 66, 72, 63, 60, 69, 59, 69, 76, 65, 68, 75, 67, 63, 68, 60, 67, 70, 73, 57, 58, 64, 64,
  73, 62, 64, 75, 76, 68, 70, 69, 71, 65, 68, 68, 71, 63, 67, 66, 59, 59, 61, 57, 69, 65, 66, 78, 66, 65, 66, 69, 71, 61, 72, 54,
  75, 71, 65, 70, 72, 68, 68, 64, 71, 66, 66, 65, 64, 70, 70, 77, 68, 69, 67, 58, 70, 67, 64, 63, 60, 70, 74, 64, 71, 61, 62, 77,
  68, 64, 58, 69, 69, 69, 66, 62, 71, 69, 66, 70, 73, 57, 64, 72, 62, 71, 61, 67, 55, 67, 65, 66, 63, 64, 66, 76, 72, 64, 73, 60,
  71, 68, 64, 74, 68, 72, 61, 57, 72, 68, 56, 70, 63, 66, 76, 74, 70, 65, 72, 61, 70, 57, 65, 68, 60, 67, 67, 65, 76, 64, 66, 67,
  71, 64, 76, 68, 65, 71, 51, 69, 61, 65, 70, 73, 65, 64, 62, 58, 69, 70, 64, 72, 66, 65, 58, 69, 66, 57, 64, 60, 66, 58, 65, 71
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q161 : q79 49408 = q160 := by decide +kernel

private def q162 : List ℕ := [
  52, 67, 60, 68, 70, 73, 67, 62, 69, 72, 70, 63, 62, 66, 66, 70, 55, 73, 70, 67, 64, 67, 64, 78, 72, 72, 63, 66, 64, 61, 68, 64,
  73, 66, 66, 79, 65, 69, 62, 62, 65, 71, 74, 69, 66, 66, 60, 66, 69, 71, 63, 70, 64, 57, 64, 69, 70, 69, 66, 61, 63, 82, 70, 67,
  62, 66, 60, 62, 70, 65, 58, 75, 70, 60, 63, 64, 69, 59, 61, 70, 68, 55, 69, 65, 71, 54, 71, 76, 62, 73, 59, 68, 67, 71, 72, 61,
  66, 63, 67, 66, 71, 63, 66, 64, 65, 56, 72, 56, 65, 75, 64, 62, 63, 68, 64, 61, 69, 69, 70, 72, 63, 66, 62, 68, 66, 59, 66, 60,
  67, 64, 69, 64, 73, 64, 67, 70, 65, 67, 75, 60, 72, 60, 67, 66, 57, 66, 65, 73, 68, 72, 64, 59, 65, 58, 71, 63, 68, 53, 78, 67,
  67, 68, 69, 61, 67, 69, 63, 57, 67, 73, 67, 68, 57, 70, 66, 74, 61, 73, 73, 63, 64, 64, 67, 53, 71, 64, 70, 66, 67, 66, 67, 77,
  75, 67, 61, 64, 67, 70, 58, 64, 61, 59, 69, 66, 69, 59, 71, 73, 62, 60, 67, 69, 71, 64, 67, 61, 64, 59, 66, 68, 67, 68, 57, 72,
  70, 69, 62, 62, 70, 70, 58, 66, 65, 58, 60, 56, 73, 59, 73, 66, 68, 56, 75, 72, 62, 70, 78, 55, 72, 57, 52, 71, 64, 70, 55, 63,
  65, 59, 67, 63, 67, 70, 62, 68, 79, 67, 65, 61, 67, 63, 68, 69, 70, 68, 61, 63, 64, 62, 74, 55, 67, 58, 74, 70, 57, 72, 70, 55,
  59, 62, 64, 72, 68, 68, 77, 67, 72, 58, 79, 59, 59, 65, 76, 60, 70, 67, 71, 65, 71, 71, 72, 67, 66, 69, 66, 61, 67, 63, 61, 62,
  66, 57, 57, 60, 71, 61, 73, 59, 65, 71, 64, 70, 62, 68, 60, 65, 60, 77, 63, 69, 71, 70, 59, 65, 67, 55, 61, 69, 74, 70, 64, 69,
  54, 62, 59, 72, 63, 57, 64, 68, 63, 65, 61, 64, 69, 57, 60, 72, 78, 61, 62, 58, 61, 66, 69, 69, 69, 69, 63, 60, 58, 69, 67, 71,
  66, 62, 64, 56, 57, 71, 68, 58, 74, 57, 67, 62, 67, 64, 63, 67, 65, 75, 65, 61, 64, 74, 69, 69, 63, 65, 66, 68, 63, 67, 56, 76,
  59, 55, 65, 69, 63, 65, 64, 68, 71, 70, 65, 60, 56, 75, 74, 65, 61, 77, 66, 63, 61, 66, 54, 61, 72, 68, 75, 67, 62, 56, 68, 68,
  63, 69, 58, 72, 53, 70, 53, 70, 63, 66, 74, 62, 70, 64, 70, 66, 63, 66, 68, 72, 59, 56, 66, 70, 66, 65, 63, 58, 69, 61, 61, 67,
  68, 64, 61, 60, 62, 67, 75, 60, 62, 71, 66, 71, 60, 60, 71, 70, 58, 68, 72, 72, 61, 63, 65, 61, 70, 69, 63, 75, 58, 61, 70, 75
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q163 : q79 65792 = q162 := by decide +kernel

private def q164 : List ℕ := [
  58, 62, 65, 58, 65, 64, 68, 66, 60, 65, 61, 68, 63, 68, 61, 64, 64, 65, 57, 64, 72, 68, 72, 73, 59, 64, 66, 63, 56, 63, 75, 57,
  68, 69, 63, 64, 65, 62, 77, 63, 67, 68, 62, 62, 68, 63, 58, 74, 64, 68, 66, 68, 64, 55, 58, 67, 68, 60, 64, 67, 71, 80, 73, 63,
  62, 53, 74, 77, 63, 69, 64, 52, 74, 59, 60, 59, 75, 57, 67, 63, 59, 65, 71, 66, 60, 55, 71, 72, 55, 62, 70, 70, 68, 65, 65, 56,
  67, 60, 72, 71, 63, 67, 69, 60, 54, 68, 70, 71, 54, 72, 62, 76, 57, 67, 67, 71, 71, 71, 61, 58, 80, 71, 66, 67, 62, 60, 74, 58,
  63, 71, 60, 65, 61, 62, 68, 71, 65, 68, 60, 67, 68, 56, 66, 59, 61, 71, 57, 61, 63, 66, 63, 68, 63, 69, 63, 67, 79, 64, 66, 63,
  53, 64, 58, 72, 67, 67, 65, 56, 67, 55, 65, 74, 73, 72, 67, 66, 67, 57, 61, 64, 57, 70, 64, 73, 60, 68, 63, 74, 61, 67, 71, 64,
  63, 68, 70, 52, 70, 65, 72, 74, 60, 74, 62, 61, 63, 59, 59, 79, 71, 58, 56, 69, 62, 52, 63, 65, 59, 71, 65, 68, 62, 63, 61, 70,
  66, 63, 64, 65, 68, 66, 62, 70, 62, 69, 68, 66, 63, 63, 73, 60, 68, 65, 68, 66, 67, 64, 63, 54, 66, 76, 66, 63, 61, 74, 63, 65,
  58, 71, 62, 70, 64, 66, 70, 71, 77, 52, 62, 57, 65, 70, 55, 62, 62, 57, 69, 64, 66, 64, 69, 57, 60, 61, 55, 61, 70, 69, 66, 66,
  72, 66, 68, 58, 60, 70, 67, 58, 58, 65, 71, 61, 61, 59, 65, 67, 62, 64, 69, 66, 71, 70, 68, 55, 65, 67, 70, 66, 68, 47, 72, 68,
  65, 64, 67, 59, 61, 70, 57, 66, 63, 63, 65, 64, 71, 69, 63, 68, 53, 61, 59, 65, 69, 66, 67, 62, 55, 63, 67, 71, 70, 64, 66, 70,
  72, 65, 62, 67, 53, 75, 75, 64, 72, 67, 75, 60, 63, 62, 71, 66, 64, 66, 66, 70, 66, 69, 61, 66, 51, 55, 65, 72, 67, 64, 64, 79,
  75, 60, 69, 67, 68, 61, 63, 66, 59, 74, 66, 53, 58, 72, 62, 70, 67, 65, 65, 61, 66, 63, 68, 49, 73, 59, 59, 67, 67, 64, 58, 69,
  66, 72, 67, 66, 54, 54, 69, 59, 71, 68, 63, 52, 67, 65, 57, 62, 69, 63, 68, 58, 72, 61, 67, 61, 69, 66, 66, 64, 56, 66, 58, 70,
  59, 68, 59, 61, 73, 64, 60, 66, 61, 69, 67, 65, 60, 71, 71, 58, 66, 57, 67, 63, 59, 65, 62, 66, 70, 66, 71, 59, 74, 51, 73, 67,
  63, 55, 60, 66, 74, 58, 63, 60, 61, 64, 72, 70, 67, 68, 63, 56, 60, 54, 67, 64, 65, 63, 54, 72, 68, 68, 69, 66, 55, 63, 65, 57
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q165 : q79 82176 = q164 := by decide +kernel

private def q166 : List ℕ := [
  54, 64, 64, 71, 62, 75, 66, 61, 69, 62, 71, 65, 67, 63, 66, 56, 68, 59, 64, 66, 63, 61, 62, 67, 67, 70, 68, 68, 65, 67, 67, 62,
  57, 65, 51, 66, 71, 63, 66, 65, 64, 62, 73, 67, 65, 58, 67, 67, 73, 61, 69, 53, 68, 66, 60, 64, 70, 74, 60, 64, 60, 63, 55, 69,
  53, 62, 77, 61, 58, 64, 63, 61, 69, 70, 65, 53, 68, 60, 67, 64, 66, 58, 57, 64, 74, 61, 54, 65, 70, 66, 72, 60, 62, 59, 71, 57,
  60, 66, 59, 68, 66, 65, 59, 64, 58, 61, 79, 54, 71, 68, 55, 56, 52, 69, 63, 70, 65, 72, 63, 72, 63, 58, 82, 63, 69, 66, 62, 64,
  63, 74, 59, 64, 57, 68, 67, 62, 72, 69, 70, 61, 72, 63, 68, 51, 68, 67, 59, 66, 55, 48, 63, 68, 73, 63, 66, 65, 62, 71, 64, 66,
  70, 56, 59, 64, 67, 67, 68, 65, 78, 57, 64, 66, 59, 70, 58, 58, 62, 66, 64, 66, 74, 73, 51, 64, 68, 60, 62, 64, 57, 62, 72, 57,
  61, 73, 52, 68, 66, 65, 57, 71, 58, 71, 64, 70, 68, 75, 55, 70, 68, 58, 56, 68, 57, 52, 62, 73, 68, 71, 75, 62, 50, 68, 63, 72,
  70, 66, 62, 60, 61, 61, 67, 61, 52, 70, 66, 74, 72, 59, 62, 66, 61, 69, 71, 60, 65, 64, 69, 64, 63, 64, 64, 66, 71, 73, 62, 79,
  61, 60, 60, 61, 73, 60, 72, 65, 67, 72, 55, 54, 72, 66, 70, 65, 69, 50, 71, 66, 58, 64, 67, 66, 64, 59, 73, 67, 57, 61, 64, 68,
  68, 62, 67, 76, 62, 72, 61, 60, 57, 61, 61, 65, 61, 71, 67, 59, 61, 61, 69, 64, 59, 64, 57, 67, 67, 65, 62, 72, 67, 62, 59, 66,
  59, 73, 64, 65, 65, 62, 64, 59, 61, 63, 66, 65, 70, 70, 76, 57, 51, 70, 55, 67, 69, 59, 60, 70, 64, 66, 62, 75, 63, 64, 52, 62,
  65, 60, 72, 60, 62, 54, 57, 67, 57, 62, 71, 64, 65, 60, 75, 66, 60, 72, 64, 64, 59, 69, 64, 61, 62, 61, 58, 63, 72, 55, 69, 74,
  63, 61, 63, 66, 64, 66, 55, 59, 64, 59, 66, 56, 68, 64, 63, 67, 76, 73, 59, 63, 57, 61, 60, 67, 70, 60, 68, 54, 63, 58, 65, 61,
  57, 63, 54, 56, 68, 67, 48, 64, 71, 73, 70, 61, 71, 67, 64, 71, 59, 58, 56, 69, 62, 71, 71, 65, 56, 63, 58, 64, 69, 65, 65, 65,
  75, 59, 65, 66, 64, 52, 64, 61, 69, 70, 66, 65, 59, 63, 61, 68, 75, 67, 65, 60, 59, 60, 67, 68, 66, 71, 68, 61, 72, 51, 62, 66,
  63, 63, 62, 64, 64, 57, 70, 67, 64, 66, 68, 62, 58, 60, 67, 66, 68, 62, 61, 73, 74, 64, 67, 63, 59, 67, 65, 69, 68, 63, 54, 63
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q167 : q79 98560 = q166 := by decide +kernel

private def q168 : List ℕ := [
  65, 75, 67, 54, 57, 58, 71, 65, 59, 64, 64, 56, 63, 63, 55, 67, 59, 58, 67, 60, 68, 66, 66, 51, 64, 68, 66, 62, 59, 52, 64, 64,
  59, 64, 62, 54, 60, 68, 55, 65, 61, 59, 63, 56, 75, 63, 71, 61, 64, 61, 63, 52, 66, 68, 54, 59, 62, 79, 63, 67, 55, 63, 62, 63,
  64, 66, 67, 72, 60, 65, 59, 57, 60, 62, 68, 66, 58, 60, 56, 65, 57, 55, 63, 67, 53, 65, 75, 66, 63, 61, 74, 58, 59, 63, 53, 67,
  55, 67, 60, 66, 66, 61, 67, 70, 60, 55, 64, 62, 64, 59, 60, 70, 72, 58, 63, 71, 64, 58, 59, 70, 59, 73, 64, 61, 74, 55, 72, 65,
  62, 51, 66, 61, 64, 63, 60, 67, 55, 64, 64, 61, 63, 71, 59, 68, 71, 65, 54, 69, 63, 51, 59, 66, 73, 60, 65, 74, 63, 62, 71, 63,
  61, 59, 70, 64, 64, 75, 62, 71, 70, 63, 65, 69, 68, 62, 60, 65, 73, 59, 59, 63, 70, 76, 61, 69, 57, 70, 58, 66, 68, 60, 63, 68,
  69, 57, 62, 60, 58, 64, 60, 65, 66, 65, 58, 67, 55, 70, 63, 56, 60, 55, 68, 47, 60, 59, 61, 64, 74, 68, 66, 62, 57, 57, 57, 78,
  61, 67, 65, 62, 58, 69, 64, 64, 61, 75, 61, 62, 65, 70, 70, 70, 73, 62, 58, 56, 65, 59, 62, 64, 65, 62, 65, 60, 71, 63, 57, 64,
  70, 69, 72, 57, 64, 70, 58, 70, 65, 60, 66, 64, 57, 58, 66, 69, 46, 67, 68, 68, 63, 63, 60, 66, 68, 63, 70, 63, 62, 63, 60, 67,
  69, 68, 63, 72, 72, 64, 66, 70, 59, 55, 63, 72, 64, 64, 60, 55, 59, 65, 61, 62, 57, 64, 67, 56, 67, 67, 68, 69, 61, 68, 67, 60,
  66, 64, 61, 60, 62, 52, 55, 53, 65, 60, 65, 63, 71, 59, 63, 57, 57, 62, 64, 69, 64, 59, 71, 62, 68, 60, 60, 64, 58, 67, 68, 66,
  64, 64, 55, 64, 58, 65, 67, 57, 53, 63, 68, 66, 70, 63, 68, 63, 59, 58, 70, 73, 60, 57, 64, 51, 75, 72, 56, 66, 58, 72, 72, 64,
  67, 66, 60, 67, 65, 74, 61, 59, 70, 53, 55, 73, 64, 72, 60, 65, 60, 57, 56, 64, 61, 69, 63, 62, 63, 77, 62, 60, 59, 72, 70, 57,
  64, 69, 58, 57, 64, 60, 66, 60, 61, 66, 63, 70, 62, 60, 63, 65, 59, 66, 58, 55, 70, 65, 61, 59, 63, 53, 64, 68, 65, 60, 56, 67,
  66, 65, 63, 62, 65, 66, 53, 65, 70, 68, 54, 66, 71, 60, 65, 76, 74, 54, 70, 56, 66, 60, 60, 60, 61, 56, 63, 60, 56, 77, 69, 61,
  71, 67, 63, 58, 53, 66, 67, 64, 57, 59, 73, 63, 57, 66, 60, 74, 65, 59, 66, 69, 64, 64, 65, 67, 63, 58, 60, 60, 58, 76, 62, 58
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q169 : q79 114944 = q168 := by decide +kernel

private def q170 : List ℕ := [
  77, 56, 60, 71, 68, 56, 66, 64, 66, 74, 64, 62, 60, 53, 57, 68, 62, 63, 62, 59, 64, 60, 58, 64, 56, 65, 59, 55, 67, 61, 63, 68,
  62, 63, 66, 66, 67, 59, 69, 72, 60, 58, 60, 72, 53, 59, 54, 60, 65, 62, 63, 57, 58, 61, 73, 64, 58, 62, 65, 48, 63, 60, 69, 69,
  66, 63, 56, 59, 53, 77, 68, 65, 58, 71, 61, 63, 54, 66, 71, 62, 63, 63, 60, 58, 64, 67, 74, 61, 58, 68, 64, 58, 62, 66, 66, 64,
  64, 61, 64, 72, 68, 59, 74, 64, 65, 68, 61, 66, 61, 72, 65, 66, 65, 63, 63, 62, 58, 65, 64, 53, 63, 53, 72, 68, 61, 59, 62, 64,
  63, 63, 61, 55, 67, 66, 66, 58, 62, 60, 71, 68, 65, 60, 62, 70, 69, 59, 66, 60, 56, 59, 64, 64, 69, 66, 68, 61, 57, 60, 69, 65,
  65, 62, 64, 68, 57, 72, 52, 64, 55, 64, 59, 67, 64, 76, 62, 54, 74, 67, 57, 67, 53, 57, 65, 68, 60, 55, 60, 60, 63, 63, 53, 59,
  70, 64, 65, 60, 68, 58, 60, 56, 59, 61, 63, 54, 59, 64, 59, 69, 61, 69, 62, 62, 73, 56, 62, 53, 69, 65, 71, 67, 59, 61, 61, 62,
  72, 64, 63, 63, 64, 68, 60, 78, 64, 63, 65, 72, 52, 65, 54, 64, 59, 65, 59, 61, 64, 61, 64, 55, 71, 65, 57, 64, 71, 59, 70, 63,
  70, 62, 66, 62, 72, 61, 66, 60, 56, 65, 64, 64, 59, 59, 61, 70, 61, 62, 61, 66, 67, 71, 62, 62, 59, 67, 62, 69, 58, 60, 60, 61,
  59, 65, 64, 56, 69, 75, 59, 66, 62, 62, 61, 59, 62, 65, 52, 65, 61, 64, 77, 50, 62, 47, 66, 55, 67, 69, 64, 68, 64, 63, 55, 57,
  60, 67, 67, 67, 67, 64, 74, 62, 58, 60, 63, 58, 63, 67, 64, 63, 59, 67, 69, 51, 61, 54, 67, 57, 68, 65, 64, 62, 69, 60, 52, 61,
  64, 62, 71, 56, 66, 56, 60, 57, 65, 60, 66, 52, 66, 60, 61, 70, 55, 64, 61, 59, 59, 68, 65, 65, 64, 58, 83, 61, 53, 54, 74, 59,
  65, 57, 61, 64, 69, 65, 55, 61, 64, 70, 67, 68, 59, 55, 50, 63, 59, 64, 72, 68, 58, 69, 58, 59, 64, 66, 58, 57, 59, 78, 62, 61,
  65, 67, 57, 61, 60, 61, 64, 55, 64, 65, 63, 59, 64, 54, 70, 66, 58, 61, 57, 61, 64, 61, 60, 62, 65, 66, 61, 57, 66, 55, 73, 58,
  62, 61, 75, 78, 61, 58, 57, 62, 62, 57, 76, 55, 69, 61, 69, 64, 57, 65, 60, 52, 73, 60, 68, 59, 55, 59, 61, 68, 55, 62, 59, 68,
  55, 70, 61, 62, 68, 54, 64, 56, 59, 69, 65, 57, 68, 73, 60, 61, 65, 62, 66, 68, 67, 61, 68, 64, 66, 64, 66, 64, 70, 62, 65, 62
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q171 : q79 131328 = q170 := by decide +kernel

private def q172 : List ℕ := [
  63, 60, 61, 60, 63, 63, 73, 66, 64, 68, 69, 63, 68, 60, 65, 63, 56, 65, 67, 63, 65, 62, 59, 71, 60, 56, 65, 66, 65, 61, 68, 63,
  66, 54, 63, 63, 62, 67, 65, 63, 58, 60, 63, 60, 65, 65, 60, 69, 65, 63, 59, 62, 60, 65, 64, 74, 67, 70, 60, 67, 63, 59, 62, 67,
  53, 66, 60, 67, 58, 60, 60, 66, 63, 63, 60, 68, 68, 63, 61, 63, 55, 59, 58, 62, 59, 59, 65, 58, 69, 55, 64, 63, 68, 53, 68, 53,
  57, 67, 58, 68, 63, 62, 63, 64, 62, 57, 63, 60, 59, 63, 55, 60, 66, 65, 65, 56, 64, 66, 64, 65, 69, 56, 52, 66, 60, 60, 69, 73,
  66, 63, 64, 58, 55, 61, 54, 71, 65, 75, 64, 61, 61, 68, 68, 64, 53, 62, 54, 56, 65, 70, 60, 66, 61, 70, 64, 60, 59, 63, 70, 65,
  55, 57, 69, 55, 63, 64, 69, 62, 66, 66, 59, 70, 60, 63, 58, 56, 62, 59, 65, 61, 65, 60, 64, 68, 66, 67, 65, 63, 63, 67, 56, 59,
  52, 65, 69, 70, 60, 63, 49, 66, 63, 74, 60, 58, 53, 65, 69, 67, 55, 56, 66, 61, 62, 68, 62, 62, 59, 70, 63, 54, 62, 55, 60, 68,
  72, 62, 61, 64, 61, 62, 53, 61, 62, 59, 48, 66, 63, 55, 71, 63, 67, 59, 69, 56, 59, 58, 71, 70, 56, 67, 65, 56, 70, 60, 73, 55,
  66, 58, 75, 61, 64, 66, 66, 58, 69, 72, 65, 63, 60, 52, 61, 59, 60, 59, 74, 68, 66, 66, 61, 54, 72, 59, 58, 67, 68, 57, 55, 55,
  69, 64, 58, 60, 65, 61, 56, 68, 64, 69, 60, 70, 60, 60, 69, 58, 50, 63, 74, 53, 71, 56, 62, 64, 64, 71, 70, 62, 61, 60, 76, 61,
  56, 56, 57, 71, 67, 62, 52, 63, 58, 67, 59, 60, 63, 52, 63, 53, 65, 72, 58, 63, 59, 70, 61, 68, 59, 61, 52, 70, 70, 61, 61, 69,
  57, 60, 56, 50, 61, 70, 71, 56, 59, 67, 49, 71, 62, 70, 61, 53, 64, 60, 61, 66, 63, 62, 51, 63, 62, 57, 65, 66, 62, 63, 63, 63,
  63, 61, 67, 70, 70, 62, 60, 63, 62, 56, 56, 64, 63, 60, 65, 56, 68, 63, 66, 64, 63, 61, 64, 68, 58, 60, 52, 55, 64, 63, 63, 59,
  52, 74, 59, 62, 68, 77, 65, 75, 62, 57, 56, 63, 61, 57, 62, 58, 60, 68, 65, 62, 63, 65, 69, 59, 58, 61, 57, 63, 61, 62, 71, 57,
  62, 58, 76, 55, 65, 70, 62, 68, 61, 56, 72, 61, 60, 53, 64, 56, 66, 58, 61, 68, 66, 67, 59, 62, 63, 66, 63, 63, 69, 65, 72, 63,
  57, 71, 63, 64, 67, 64, 63, 64, 78, 66, 53, 58, 61, 58, 62, 68, 69, 64, 52, 56, 63, 61, 58, 71, 56, 62, 50, 70, 61, 62, 73, 60
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q173 : q79 147712 = q172 := by decide +kernel

private def q174 : List ℕ := [
  64, 64, 60, 60, 66, 60, 61, 64, 57, 71, 60, 59, 64, 64, 58, 63, 63, 60, 61, 68, 53, 65, 74, 61, 71, 56, 54, 69, 63, 57, 65, 61,
  66, 64, 63, 70, 60, 47, 61, 67, 70, 69, 57, 68, 76, 53, 71, 63, 61, 50, 61, 67, 57, 57, 69, 66, 73, 66, 59, 66, 52, 66, 52, 67,
  70, 69, 61, 68, 59, 67, 67, 69, 61, 62, 53, 60, 60, 56, 57, 69, 59, 72, 52, 59, 66, 58, 57, 68, 68, 51, 64, 64, 60, 60, 56, 59,
  70, 66, 53, 67, 61, 70, 59, 53, 62, 64, 66, 68, 64, 63, 66, 62, 54, 67, 54, 65, 65, 58, 55, 67, 58, 67, 61, 67, 59, 64, 57, 58,
  58, 64, 55, 60, 61, 65, 61, 65, 72, 61, 64, 73, 60, 64, 60, 61, 48, 75, 51, 66, 59, 65, 59, 59, 64, 72, 65, 52, 57, 65, 68, 59,
  62, 60, 70, 65, 53, 69, 60, 60, 67, 65, 59, 73, 55, 60, 66, 58, 62, 68, 57, 61, 54, 74, 62, 59, 57, 70, 57, 59, 64, 62, 52, 55,
  68, 60, 62, 68, 56, 63, 66, 64, 60, 54, 63, 62, 59, 65, 61, 71, 69, 66, 55, 69, 65, 48, 69, 52, 64, 62, 74, 64, 63, 64, 57, 59,
  65, 65, 66, 59, 62, 60, 63, 62, 63, 60, 54, 62, 64, 62, 63, 63, 61, 67, 50, 67, 63, 59, 64, 65, 63, 64, 53, 67, 58, 63, 58, 61,
  66, 63, 64, 71, 54, 58, 67, 56, 55, 67, 60, 56, 61, 65, 55, 63, 68, 57, 68, 50, 63, 65, 59, 64, 57, 59, 67, 58, 72, 57, 61, 67,
  58, 62, 63, 70, 71, 62, 63, 75, 58, 56, 57, 61, 60, 57, 70, 61, 72, 59, 56, 67, 57, 70, 63, 61, 57, 57, 74, 57, 62, 60, 65, 61,
  67, 60, 55, 67, 63, 59, 55, 64, 67, 72, 57, 65, 49, 77, 66, 61, 58, 70, 65, 61, 71, 65, 62, 71, 56, 56, 61, 60, 54, 61, 61, 64,
  63, 66, 61, 67, 62, 62, 59, 58, 61, 64, 67, 68, 64, 62, 62, 55, 64, 56, 67, 60, 66, 52, 62, 53, 62, 53, 57, 66, 70, 62, 64, 71,
  60, 58, 69, 63, 62, 62, 62, 61, 59, 66, 63, 66, 64, 66, 61, 66, 61, 57, 54, 59, 53, 67, 58, 64, 61, 68, 65, 56, 72, 51, 53, 65,
  66, 56, 68, 67, 54, 70, 57, 64, 66, 62, 60, 68, 61, 66, 58, 60, 65, 54, 69, 67, 60, 63, 70, 50, 77, 63, 49, 58, 59, 55, 64, 63,
  61, 66, 63, 66, 58, 61, 57, 70, 66, 62, 58, 59, 60, 59, 58, 66, 63, 57, 59, 54, 64, 70, 63, 69, 69, 61, 61, 64, 55, 66, 73, 71,
  64, 59, 52, 66, 64, 61, 57, 61, 65, 60, 56, 60, 59, 66, 58, 66, 63, 58, 61, 60, 59, 56, 56, 66, 67, 60, 68, 55, 69, 57, 61, 69
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q175 : q79 164096 = q174 := by decide +kernel

private def q176 : List ℕ := [
  59, 66, 59, 58, 56, 66, 62, 62, 66, 65, 61, 63, 64, 55, 69, 60, 66, 58, 65, 57, 65, 52, 62, 69, 68, 56, 67, 60, 59, 54, 55, 75,
  57, 57, 70, 65, 58, 73, 66, 51, 63, 62, 61, 61, 63, 74, 51, 68, 66, 62, 66, 59, 62, 62, 56, 64, 59, 58, 56, 64, 66, 63, 58, 61,
  59, 62, 58, 52, 71, 65, 66, 56, 65, 59, 64, 57, 61, 64, 56, 54, 68, 57, 66, 67, 65, 56, 61, 66, 63, 63, 64, 62, 64, 56, 63, 71,
  66, 55, 66, 54, 59, 60, 54, 61, 70, 65, 54, 69, 48, 54, 68, 59, 59, 63, 61, 61, 56, 62, 56, 60, 61, 59, 64, 60, 72, 72, 63, 66,
  69, 56, 64, 62, 56, 56, 55, 60, 62, 54, 58, 65, 65, 62, 56, 61, 66, 65, 50, 65, 55, 67, 57, 69, 55, 76, 56, 56, 58, 61, 72, 65,
  62, 65, 73, 63, 66, 61, 51, 65, 57, 56, 53, 55, 77, 60, 60, 61, 70, 66, 58, 60, 65, 50, 58, 64, 63, 62, 69, 62, 57, 65, 57, 65,
  63, 66, 56, 60, 60, 57, 54, 65, 60, 70, 62, 68, 63, 63, 63, 59, 50, 68, 60, 62, 61, 61, 53, 60, 61, 67, 61, 55, 61, 69, 68, 55,
  62, 68, 62, 62, 63, 59, 67, 65, 56, 61, 55, 61, 55, 61, 59, 61, 67, 49, 70, 56, 57, 67, 69, 58, 56, 61, 67, 61, 52, 59, 68, 59,
  61, 65, 66, 62, 56, 60, 61, 56, 63, 57, 68, 54, 73, 54, 60, 69, 57, 66, 59, 58, 65, 51, 63, 59, 66, 63, 59, 67, 61, 59, 58, 71,
  73, 57, 65, 60, 56, 70, 65, 67, 66, 67, 62, 62, 65, 59, 66, 52, 62, 58, 63, 57, 59, 62, 65, 71, 63, 64, 62, 61, 73, 63, 57, 62,
  69, 59, 56, 57, 63, 68, 63, 58, 54, 65, 72, 54, 55, 59, 59, 56, 57, 62, 66, 69, 60, 67, 63, 60, 59, 58, 61, 63, 62, 70, 61, 62,
  54, 70, 68, 54, 57, 64, 57, 63, 56, 68, 57, 58, 63, 59, 60, 63, 52, 58, 64, 58, 77, 59, 61, 51, 69, 52, 60, 62, 50, 69, 59, 68,
  53, 65, 60, 58, 62, 61, 62, 63, 55, 70, 64, 59, 56, 57, 70, 62, 64, 54, 54, 73, 50, 79, 59, 65, 61, 64, 66, 62, 67, 57, 56, 56,
  66, 64, 64, 55, 59, 62, 59, 71, 55, 63, 58, 56, 56, 59, 62, 62, 64, 63, 69, 60, 50, 68, 65, 56, 54, 66, 64, 57, 69, 53, 69, 67,
  50, 64, 73, 64, 65, 54, 62, 70, 66, 56, 62, 63, 61, 56, 61, 51, 67, 60, 56, 55, 70, 54, 63, 64, 60, 63, 60, 58, 68, 74, 52, 54,
  71, 56, 69, 59, 52, 70, 65, 72, 66, 65, 63, 66, 66, 59, 58, 57, 66, 59, 69, 62, 65, 68, 53, 59, 58, 64, 64, 63, 61, 63, 61, 65
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q177 : q79 180480 = q176 := by decide +kernel

private def q178 : List ℕ := [
  56, 68, 64, 56, 66, 65, 62, 74, 65, 59, 63, 65, 71, 53, 68, 60, 61, 67, 60, 61, 67, 61, 61, 56, 64, 63, 53, 76, 61, 61, 64, 56,
  64, 65, 61, 58, 66, 63, 61, 63, 56, 59, 59, 65, 60, 57, 65, 58, 65, 54, 68, 64, 56, 60, 58, 64, 55, 75, 59, 56, 63, 62, 65, 61,
  59, 57, 61, 56, 60, 53, 67, 61, 56, 55, 67, 71, 59, 59, 60, 48, 69, 60, 66, 64, 70, 68, 51, 64, 64, 68, 45, 65, 60, 58, 51, 60,
  64, 67, 64, 55, 63, 55, 77, 58, 65, 68, 62, 65, 63, 68, 57, 53, 67, 63, 63, 59, 61, 63, 58, 65, 58, 67, 67, 63, 67, 64, 66, 67,
  56, 62, 63, 55, 56, 49, 53, 53, 60, 67, 57, 59, 62, 69, 65, 62, 60, 58, 54, 58, 53, 64, 65, 76, 58, 63, 66, 55, 66, 70, 53, 69,
  57, 56, 53, 59, 62, 65, 57, 64, 53, 58, 65, 62, 73, 61, 60, 60, 70, 63, 55, 66, 58, 61, 60, 59, 56, 62, 48, 56, 68, 66, 67, 59,
  58, 71, 61, 56, 53, 68, 61, 59, 68, 67, 62, 68, 60, 64, 65, 58, 62, 53, 63, 69, 61, 61, 67, 59, 57, 63, 62, 63, 64, 57, 64, 58,
  59, 60, 62, 58, 60, 63, 62, 68, 62, 58, 55, 62, 63, 57, 64, 60, 57, 63, 67, 64, 65, 57, 59, 60, 59, 64, 56, 57, 69, 62, 68, 61,
  65, 75, 53, 57, 57, 61, 70, 51, 65, 71, 52, 60, 64, 64, 54, 71, 66, 62, 68, 57, 64, 60, 58, 58, 64, 57, 64, 61, 64, 59, 62, 59,
  47, 62, 60, 60, 59, 63, 57, 66, 57, 55, 53, 63, 67, 62, 67, 62, 74, 61, 69, 59, 61, 64, 64, 59, 59, 60, 54, 63, 66, 62, 54, 59,
  61, 57, 62, 60, 54, 56, 53, 68, 62, 65, 57, 68, 49, 64, 63, 68, 68, 55, 58, 53, 70, 68, 66, 59, 61, 54, 63, 58, 63, 71, 54, 63,
  57, 60, 62, 62, 54, 57, 74, 57, 68, 51, 71, 57, 63, 67, 68, 62, 54, 65, 59, 65, 65, 68, 58, 57, 57, 64, 63, 64, 62, 66, 65, 50,
  68, 60, 60, 54, 61, 69, 71, 65, 59, 70, 59, 63, 57, 70, 63, 55, 59, 65, 57, 57, 69, 66, 66, 65, 68, 64, 65, 59, 69, 68, 63, 60,
  62, 60, 61, 52, 62, 64, 60, 55, 58, 49, 72, 65, 61, 64, 62, 62, 66, 54, 64, 66, 60, 65, 63, 63, 55, 72, 65, 59, 63, 52, 60, 63,
  62, 62, 64, 54, 51, 65, 63, 62, 62, 59, 61, 46, 68, 67, 64, 58, 61, 54, 66, 64, 57, 66, 65, 58, 58, 60, 54, 56, 63, 64, 65, 64,
  60, 66, 49, 61, 48, 61, 62, 60, 64, 52, 61, 57, 57, 60, 63, 64, 59, 66, 60, 56, 58, 52, 55, 65, 64, 61, 56, 61, 67, 62, 56, 65
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q179 : q79 196864 = q178 := by decide +kernel

private def q180 : List ℕ := [
  244, 258, 240, 239, 244, 248, 246, 251, 234, 236, 237, 244, 245, 251, 252, 237, 254, 249, 231, 237, 254, 233, 253, 238, 248, 243, 257, 253, 235, 251, 236, 246,
  243, 237, 267, 224, 254, 244, 251, 236, 246, 239, 267, 235, 240, 251, 249, 242, 268, 243, 231, 242, 249, 247, 250, 247, 258, 250, 230, 240, 245, 230, 241, 256,
  245, 233, 238, 240, 244, 245, 247, 239, 243, 241, 229, 243, 254, 247, 247, 243, 256, 252, 259, 229, 260, 246, 237, 249, 241, 230, 257, 247, 250, 254, 248, 240,
  237, 242, 240, 251, 237, 242, 221, 236, 262, 246, 251, 243, 246, 249, 241, 247, 240, 244, 243, 250, 250, 228, 254, 256, 252, 256, 254, 234, 241, 251, 255, 236
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q181 : q80 213248 = q180 := by decide +kernel

private def q182 : List ℕ := [
  258, 245, 227, 234, 250, 251, 229, 262, 242, 230, 248, 249, 260, 234, 234, 260, 271, 228, 239, 257, 233, 244, 252, 232, 236, 245, 241, 251, 248, 242, 238, 233,
  238, 257, 249, 241, 258, 254, 250, 249, 245, 256, 236, 246, 239, 226, 228, 259, 243, 247, 241, 243, 257, 233, 250, 267, 244, 238, 251, 226, 240, 237, 222, 236,
  244, 247, 245, 246, 248, 239, 244, 242, 248, 238, 222, 253, 238, 249, 246, 229, 252, 249, 240, 242, 240, 249, 239, 248, 227, 250, 240, 247, 248, 250, 239, 239,
  242, 253, 240, 251, 244, 243, 240, 236, 261, 238, 245, 231, 246, 242, 228, 257, 244, 243, 242, 240, 239, 232, 234, 248, 246, 249, 243, 238, 253, 228, 267, 242
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q183 : q80 229632 = q182 := by decide +kernel

private def q184 : List ℕ := [
  253, 215, 250, 233, 238, 247, 235, 237, 254, 237, 250, 247, 241, 242, 233, 252, 253, 253, 237, 239, 239, 229, 230, 232, 263, 250, 241, 247, 237, 217, 255, 227,
  246, 233, 246, 251, 235, 231, 238, 253, 243, 246, 246, 253, 245, 244, 247, 233, 221, 255, 227, 240, 239, 248, 243, 254, 248, 246, 252, 253, 238, 231, 224, 262,
  258, 222, 247, 236, 240, 258, 239, 242, 247, 236, 240, 253, 232, 243, 245, 244, 250, 248, 237, 248, 231, 235, 251, 245, 243, 248, 237, 231, 234, 247, 233, 236,
  251, 231, 239, 252, 229, 241, 253, 233, 251, 216, 235, 240, 254, 236, 253, 245, 256, 230, 244, 241, 235, 229, 249, 251, 259, 255, 237, 239, 242, 255, 225, 253
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q185 : q80 246016 = q184 := by decide +kernel

private def q186 : List ℕ := [
  242, 249, 255, 228, 250, 242, 237, 229, 238, 256, 241, 237, 237, 240, 246, 246, 235, 243, 247, 254, 236, 224, 246, 242, 232, 242, 250, 247, 234, 258, 227, 241,
  248, 232, 240, 251, 229, 234, 240, 250, 235, 230, 237, 244, 247, 237, 236, 258, 246, 256, 240, 242, 228, 239, 224, 246, 239, 228, 229, 244, 231, 245, 244, 245,
  238, 268, 248, 227, 236, 227, 240, 225, 261, 250, 243, 252, 245, 228, 233, 239, 261, 246, 239, 230, 238, 248, 244, 249, 250, 246, 227, 237, 251, 242, 243, 241,
  256, 233, 240, 236, 238, 234, 227, 248, 246, 244, 243, 257, 221, 240, 243, 245, 242, 237, 249, 235, 247, 236, 242, 229, 243, 240, 258, 247, 251, 235, 241, 217
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q187 : q80 262400 = q186 := by decide +kernel

private def q188 : List ℕ := [
  239, 242, 235, 256, 235, 252, 234, 243, 234, 255, 224, 241, 243, 242, 242, 242, 233, 231, 236, 234, 226, 240, 235, 251, 246, 241, 232, 228, 250, 241, 246, 259,
  230, 253, 238, 238, 244, 242, 249, 235, 245, 253, 250, 234, 243, 240, 249, 230, 243, 257, 234, 238, 222, 249, 259, 253, 249, 224, 241, 241, 251, 232, 243, 242,
  256, 244, 231, 243, 242, 220, 250, 252, 231, 222, 250, 254, 247, 255, 223, 245, 232, 226, 236, 253, 240, 248, 235, 244, 240, 237, 248, 253, 245, 239, 241, 252,
  225, 240, 245, 223, 250, 225, 258, 249, 244, 250, 241, 225, 247, 261, 239, 232, 232, 233, 253, 223, 226, 253, 231, 234, 266, 236, 226, 235, 231, 244, 239, 260
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q189 : q80 278784 = q188 := by decide +kernel

private def q190 : List ℕ := [
  214, 247, 221, 233, 263, 240, 233, 231, 251, 236, 241, 242, 221, 246, 245, 248, 246, 242, 250, 233, 245, 246, 233, 245, 235, 250, 220, 228, 249, 227, 241, 241,
  233, 254, 249, 242, 254, 234, 212, 237, 227, 236, 242, 246, 223, 241, 238, 236, 241, 255, 227, 226, 236, 243, 235, 250, 237, 240, 230, 256, 250, 234, 242, 238,
  257, 227, 229, 223, 247, 231, 239, 232, 244, 249, 253, 250, 227, 238, 228, 240, 239, 245, 236, 246, 247, 234, 248, 241, 245, 241, 220, 248, 237, 247, 240, 256,
  240, 250, 236, 242, 240, 227, 250, 244, 253, 222, 235, 238, 246, 237, 243, 234, 230, 233, 249, 245, 248, 225, 251, 251, 222, 228, 244, 234, 248, 248, 223, 252
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q191 : q80 295168 = q190 := by decide +kernel

private def q192 : List ℕ := [
  247, 237, 243, 230, 259, 234, 235, 229, 234, 242, 244, 238, 233, 239, 233, 246, 230, 245, 235, 236, 235, 233, 230, 232, 249, 230, 261, 227, 224, 239, 239, 245,
  236, 247, 231, 226, 254, 234, 241, 229, 249, 246, 249, 235, 227, 246, 235, 224, 258, 226, 251, 233, 237, 233, 252, 232, 227, 238, 253, 243, 243, 263, 248, 243,
  226, 248, 230, 232, 227, 246, 244, 236, 252, 235, 228, 244, 228, 247, 258, 227, 243, 239, 236, 258, 232, 227, 254, 234, 239, 234, 234, 226, 235, 247, 240, 229,
  225, 244, 244, 252, 242, 248, 229, 255, 232, 234, 224, 250, 232, 227, 235, 235, 235, 239, 235, 242, 250, 243, 243, 248, 227, 228, 257, 247, 230, 246, 233, 232
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q193 : q80 311552 = q192 := by decide +kernel

private def q194 : List ℕ := [
  232, 219, 253, 218, 237, 250, 234, 234, 242, 231, 237, 233, 232, 250, 247, 230, 242, 232, 227, 227, 253, 229, 231, 242, 251, 233, 244, 235, 225, 241, 238, 230,
  232, 246, 232, 240, 238, 220, 232, 232, 239, 240, 234, 236, 238, 243, 231, 251, 247, 231, 234, 243, 244, 251, 234, 244, 237, 238, 255, 227, 229, 239, 243, 256,
  232, 227, 243, 232, 242, 228, 247, 237, 234, 233, 258, 230, 223, 247, 246, 252, 229, 252, 226, 237, 231, 233, 228, 253, 228, 231, 242, 230, 216, 239, 242, 236,
  227, 239, 224, 238, 253, 249, 238, 242, 227, 236, 237, 236, 245, 240, 247, 242, 241, 242, 245, 219, 239, 244, 234, 241, 220, 234, 246, 214, 260, 225, 247, 239
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q195 : q80 327936 = q194 := by decide +kernel

private def q196 : List ℕ := [
  250, 233, 250, 226, 222, 245, 234, 241, 235, 240, 255, 225, 225, 238, 251, 239, 244, 246, 252, 219, 234, 246, 244, 241, 231, 245, 240, 239, 238, 227, 245, 231,
  248, 234, 234, 253, 244, 237, 238, 233, 237, 255, 226, 250, 235, 236, 250, 234, 235, 223, 244, 221, 238, 240, 236, 233, 257, 235, 246, 228, 252, 243, 235, 228,
  227, 234, 248, 231, 245, 225, 243, 235, 231, 239, 233, 233, 244, 243, 238, 237, 237, 236, 253, 240, 230, 234, 242, 229, 257, 247, 243, 239, 241, 241, 242, 236,
  233, 244, 244, 240, 253, 238, 227, 240, 225, 227, 245, 244, 226, 243, 227, 241, 230, 235, 209, 238, 254, 235, 230, 220, 238, 236, 247, 234, 242, 247, 233, 222
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q197 : q80 344320 = q196 := by decide +kernel

private def q198 : List ℕ := [
  232, 244, 223, 252, 248, 248, 235, 243, 230, 237, 243, 241, 238, 220, 235, 225, 227, 251, 237, 240, 243, 254, 220, 235, 234, 239, 241, 254, 223, 236, 249, 238,
  248, 237, 235, 229, 253, 230, 236, 217, 244, 240, 244, 224, 240, 237, 239, 242, 221, 231, 228, 229, 240, 241, 236, 232, 239, 236, 248, 231, 249, 246, 238, 241,
  229, 237, 248, 244, 224, 236, 253, 241, 240, 227, 246, 247, 238, 231, 209, 226, 233, 237, 232, 240, 234, 245, 234, 242, 244, 244, 231, 246, 253, 228, 252, 220,
  246, 227, 247, 235, 229, 238, 229, 240, 226, 239, 223, 237, 244, 235, 236, 252, 232, 232, 241, 234, 226, 230, 226, 246, 230, 235, 264, 228, 210, 242, 226, 252
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q199 : q80 360704 = q198 := by decide +kernel

private def q200 : List ℕ := [
  231, 239, 233, 259, 223, 232, 233, 225, 235, 245, 244, 237, 229, 234, 225, 246, 227, 232, 235, 230, 239, 252, 229, 235, 233, 233, 230, 251, 236, 241, 221, 225,
  240, 238, 239, 220, 249, 252, 246, 238, 232, 260, 229, 235, 216, 237, 226, 252, 236, 239, 221, 235, 229, 231, 242, 254, 233, 239, 244, 266, 223, 238, 243, 224,
  232, 247, 230, 238, 222, 247, 251, 232, 230, 237, 223, 244, 250, 255, 246, 247, 246, 240, 222, 224, 225, 219, 234, 244, 259, 239, 234, 230, 233, 238, 218, 219,
  248, 239, 246, 231, 252, 235, 224, 236, 233, 234, 245, 223, 232, 244, 233, 242, 228, 246, 233, 233, 236, 212, 251, 226, 235, 236, 252, 239, 238, 230, 243, 246
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q201 : q80 377088 = q200 := by decide +kernel

private def q202 : List ℕ := [
  241, 227, 241, 229, 234, 234, 233, 230, 236, 217, 228, 248, 225, 240, 247, 251, 230, 219, 243, 259, 224, 238, 230, 228, 245, 233, 244, 228, 234, 243, 228, 251,
  249, 222, 235, 226, 250, 241, 251, 232, 248, 227, 235, 214, 253, 221, 250, 231, 238, 237, 224, 227, 234, 238, 240, 241, 227, 226, 241, 228, 229, 243, 230, 241,
  228, 250, 252, 237, 223, 230, 241, 231, 228, 233, 231, 220, 231, 239, 243, 239, 244, 240, 240, 223, 224, 238, 239, 249, 247, 241, 217, 237, 232, 227, 239, 231,
  239, 220, 240, 247, 228, 237, 224, 228, 232, 242, 255, 228, 236, 236, 247, 255, 220, 227, 237, 216, 236, 227, 251, 234, 237, 236, 243, 229, 222, 242, 243, 239
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q203 : q80 393472 = q202 := by decide +kernel

private def q204 : List ℕ := [
  238, 234, 243, 251, 248, 231, 241, 229, 222, 234, 232, 219, 238, 235, 231, 247, 238, 261, 261, 228, 223, 244, 239, 222, 236, 235, 239, 235, 237, 246, 238, 237,
  247, 226, 235, 225, 236, 227, 245, 229, 241, 228, 247, 240, 216, 229, 236, 252, 239, 219, 243, 226, 220, 216, 224, 241, 239, 253, 244, 240, 229, 237, 209, 228,
  251, 227, 239, 244, 218, 224, 231, 244, 227, 233, 243, 235, 237, 236, 232, 239, 245, 243, 224, 248, 229, 231, 238, 248, 224, 241, 225, 242, 226, 232, 228, 239,
  222, 233, 237, 250, 238, 231, 239, 222, 245, 234, 229, 226, 252, 263, 218, 250, 224, 252, 231, 245, 237, 236, 225, 247, 233, 233, 234, 245, 233, 248, 226, 233
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q205 : q80 409856 = q204 := by decide +kernel

private def q206 : List ℕ := [
  227, 237, 237, 238, 243, 208, 244, 237, 227, 242, 243, 244, 227, 239, 224, 245, 238, 238, 224, 246, 244, 243, 218, 229, 226, 220, 244, 240, 225, 219, 230, 231,
  236, 226, 233, 231, 235, 234, 229, 232, 228, 242, 231, 242, 227, 223, 244, 239, 233, 223, 215, 236, 236, 232, 246, 246, 239, 238, 231, 231, 251, 224, 225, 225,
  227, 246, 221, 242, 240, 236, 208, 222, 225, 233, 248, 236, 219, 240, 226, 211, 248, 226, 238, 245, 225, 224, 235, 238, 241, 233, 234, 243, 240, 221, 239, 223,
  239, 220, 235, 220, 248, 235, 250, 237, 238, 234, 238, 238, 237, 228, 234, 244, 222, 246, 233, 234, 228, 228, 229, 246, 225, 247, 208, 227, 240, 237, 240, 234
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q207 : q80 426240 = q206 := by decide +kernel

private def q208 : List ℕ := [
  236, 239, 233, 202, 249, 238, 242, 242, 235, 244, 238, 211, 228, 232, 250, 226, 237, 235, 230, 229, 242, 246, 242, 222, 244, 236, 230, 229, 234, 231, 244, 239,
  223, 226, 222, 239, 230, 232, 235, 232, 244, 238, 227, 215, 245, 224, 229, 229, 222, 241, 234, 246, 226, 238, 222, 244, 225, 239, 226, 227, 232, 229, 246, 226,
  235, 228, 233, 243, 216, 221, 255, 227, 235, 232, 228, 236, 229, 245, 229, 235, 260, 225, 229, 227, 244, 250, 240, 233, 228, 228, 225, 242, 241, 227, 244, 226,
  225, 240, 245, 237, 236, 249, 247, 222, 240, 221, 247, 225, 232, 227, 240, 237, 226, 234, 244, 230, 239, 231, 216, 235, 223, 243, 243, 244, 230, 220, 233, 236
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q209 : q80 442624 = q208 := by decide +kernel

private def q210 : List ℕ := [
  217, 230, 249, 245, 257, 230, 236, 221, 229, 236, 242, 220, 246, 229, 232, 235, 225, 221, 256, 243, 240, 233, 232, 243, 213, 247, 227, 235, 241, 237, 240, 229,
  240, 246, 239, 226, 247, 226, 249, 233, 231, 221, 236, 217, 246, 221, 242, 209, 233, 236, 230, 230, 223, 225, 233, 236, 226, 224, 233, 237, 219, 231, 247, 224,
  237, 236, 237, 238, 234, 227, 234, 226, 224, 236, 214, 254, 219, 232, 248, 225, 247, 246, 221, 239, 232, 231, 225, 242, 263, 226, 234, 226, 228, 237, 238, 231,
  257, 216, 225, 233, 238, 227, 226, 238, 238, 223, 234, 221, 232, 210, 242, 225, 227, 244, 231, 232, 237, 230, 234, 225, 237, 242, 241, 228, 232, 226, 248, 236
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q211 : q80 459008 = q210 := by decide +kernel

private def q212 : List ℕ := [
  234, 232, 224, 243, 246, 238, 233, 236, 228, 229, 225, 232, 240, 235, 250, 216, 224, 237, 242, 234, 238, 226, 233, 271, 249, 224, 231, 227, 229, 238, 229, 256,
  236, 244, 234, 237, 218, 232, 238, 222, 243, 228, 230, 227, 229, 226, 240, 241, 227, 230, 229, 235, 228, 224, 237, 235, 258, 230, 221, 228, 232, 218, 242, 223,
  243, 223, 221, 234, 246, 228, 230, 234, 239, 229, 227, 238, 235, 238, 225, 233, 238, 239, 242, 237, 225, 246, 220, 248, 234, 216, 229, 226, 237, 213, 223, 244,
  227, 230, 240, 227, 207, 252, 232, 222, 237, 239, 225, 241, 239, 257, 222, 227, 240, 213, 229, 239, 233, 237, 229, 236, 231, 245, 230, 233, 231, 230, 227, 242
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q213 : q80 475392 = q212 := by decide +kernel

private def q214 : List ℕ := [
  236, 235, 227, 241, 242, 256, 223, 230, 233, 245, 213, 235, 231, 249, 220, 231, 233, 229, 239, 227, 236, 229, 250, 248, 223, 210, 239, 230, 240, 218, 246, 219,
  231, 219, 235, 233, 244, 224, 231, 216, 231, 228, 229, 237, 219, 239, 233, 226, 247, 237, 245, 236, 239, 206, 216, 227, 232, 231, 231, 224, 226, 239, 253, 219,
  230, 232, 231, 225, 232, 237, 241, 238, 228, 228, 245, 228, 230, 239, 234, 236, 219, 229, 234, 226, 237, 216, 243, 235, 228, 240, 234, 230, 217, 242, 225, 236,
  228, 232, 232, 251, 212, 233, 227, 238, 228, 229, 250, 244, 241, 223, 227, 214, 238, 230, 218, 224, 229, 231, 240, 225, 241, 232, 221, 224, 258, 230, 236, 241
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q215 : q80 491776 = q214 := by decide +kernel

private def q216 : List ℕ := [
  236, 224, 239, 232, 240, 239, 224, 237, 238, 238, 222, 232, 239, 223, 238, 229, 227, 232, 240, 240, 226, 224, 227, 241, 221, 234, 239, 236, 236, 237, 237, 227,
  198, 237, 233, 213, 228, 243, 217, 227, 219, 228, 230, 233, 234, 246, 219, 226, 236, 224, 229, 235, 214, 230, 246, 226, 242, 231, 226, 248, 223, 228, 228, 238,
  224, 242, 237, 242, 237, 234, 235, 248, 230, 232, 230, 244, 225, 224, 236, 240, 241, 236, 242, 228, 232, 225, 234, 230, 224, 258, 233, 232, 220, 236, 231, 236,
  239, 222, 226, 242, 235, 232, 227, 224, 232, 228, 240, 230, 234, 253, 230, 234, 216, 230, 229, 242, 233, 222, 225, 241, 225, 245, 243, 217, 233, 218, 225, 228
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q217 : q80 508160 = q216 := by decide +kernel

private def q218 : List ℕ := [
  259, 224, 227, 231, 228, 225, 245, 235, 219, 227, 221, 233, 242, 224, 227, 222, 228, 232, 234, 233, 219, 230, 244, 236, 232, 237, 233, 228, 239, 248, 254, 230,
  234, 233, 240, 225, 240, 238, 223, 240, 221, 224, 232, 229, 233, 222, 227, 237, 251, 232, 225, 243, 228, 224, 212, 233, 233, 236, 232, 238, 237, 220, 234, 226,
  238, 232, 230, 228, 236, 223, 226, 228, 238, 233, 229, 236, 244, 226, 222, 219, 236, 229, 217, 223, 218, 252, 245, 235, 248, 217, 223, 235, 227, 220, 246, 229,
  219, 233, 234, 230, 237, 238, 223, 224, 238, 239, 240, 221, 219, 218, 230, 238, 227, 228, 216, 239, 228, 223, 242, 246, 221, 238, 242, 231, 236, 241, 227, 226
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q219 : q80 524544 = q218 := by decide +kernel

private def q220 : List ℕ := [
  231, 225, 256, 229, 225, 218, 242, 223, 241, 238, 248, 221, 231, 217, 224, 242, 229, 245, 224, 234, 243, 227, 223, 224, 220, 220, 233, 224, 213, 235, 226, 241,
  230, 222, 223, 244, 221, 244, 217, 244, 221, 228, 245, 223, 227, 230, 237, 233, 232, 223, 256, 241, 218, 245, 227, 227, 236, 215, 234, 219, 228, 233, 230, 235,
  249, 224, 235, 230, 250, 228, 241, 218, 236, 234, 222, 227, 230, 225, 229, 237, 218, 234, 229, 210, 228, 224, 242, 231, 229, 219, 214, 250, 228, 241, 246, 237,
  232, 232, 240, 233, 236, 240, 221, 219, 234, 227, 232, 236, 233, 231, 238, 238, 223, 222, 234, 237, 238, 222, 236, 226, 235, 234, 208, 238, 224, 234, 234, 224
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q221 : q80 540928 = q220 := by decide +kernel

private def q222 : List ℕ := [
  240, 217, 248, 233, 236, 240, 225, 227, 240, 233, 229, 238, 215, 239, 235, 232, 230, 228, 257, 232, 232, 216, 229, 234, 243, 244, 224, 230, 215, 230, 245, 224,
  239, 214, 222, 224, 237, 233, 229, 231, 238, 216, 231, 222, 231, 240, 229, 237, 236, 223, 225, 242, 224, 222, 240, 230, 223, 236, 245, 231, 251, 252, 243, 217,
  219, 241, 233, 241, 237, 223, 219, 248, 222, 229, 240, 242, 240, 224, 228, 234, 241, 227, 230, 223, 228, 229, 209, 230, 245, 235, 235, 243, 226, 233, 228, 215,
  251, 235, 239, 222, 217, 237, 223, 235, 226, 228, 238, 224, 229, 214, 238, 231, 216, 239, 223, 224, 227, 223, 228, 223, 216, 230, 223, 226, 227, 232, 229, 225
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q223 : q80 557312 = q222 := by decide +kernel

private def q224 : List ℕ := [
  217, 244, 231, 227, 243, 233, 235, 240, 228, 217, 220, 237, 234, 230, 215, 239, 222, 237, 239, 226, 230, 248, 230, 246, 235, 227, 224, 243, 253, 242, 236, 237,
  225, 233, 236, 205, 229, 232, 236, 222, 214, 233, 228, 241, 227, 239, 219, 229, 238, 249, 237, 244, 241, 227, 221, 229, 220, 239, 229, 232, 230, 242, 216, 227,
  224, 228, 234, 240, 236, 249, 230, 235, 231, 226, 237, 262, 235, 224, 222, 216, 234, 219, 233, 235, 225, 234, 240, 240, 232, 232, 215, 228, 237, 240, 228, 238,
  229, 238, 235, 229, 220, 209, 230, 226, 237, 223, 235, 246, 223, 238, 232, 240, 223, 228, 206, 235, 221, 230, 219, 230, 214, 228, 240, 235, 232, 237, 237, 222
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q225 : q80 573696 = q224 := by decide +kernel

private def q226 : List ℕ := [
  238, 228, 224, 215, 241, 210, 244, 238, 226, 222, 232, 209, 218, 233, 233, 222, 223, 229, 236, 236, 238, 235, 253, 239, 230, 218, 227, 246, 213, 232, 222, 231,
  215, 232, 229, 220, 236, 225, 220, 223, 232, 248, 244, 224, 232, 232, 226, 226, 219, 242, 219, 241, 221, 227, 227, 220, 234, 229, 240, 226, 235, 242, 230, 232,
  249, 246, 231, 241, 234, 234, 234, 236, 235, 233, 225, 226, 239, 230, 215, 223, 227, 235, 218, 233, 219, 216, 244, 229, 218, 223, 230, 233, 240, 229, 215, 214,
  228, 242, 215, 211, 213, 247, 242, 233, 235, 239, 220, 221, 236, 216, 236, 222, 234, 236, 243, 218, 230, 215, 231, 222, 219, 236, 236, 234, 222, 209, 224, 237
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q227 : q80 590080 = q226 := by decide +kernel

private def q228 : List ℕ := [
  229, 222, 234, 210, 246, 231, 241, 227, 208, 252, 246, 255, 236, 219, 224, 236, 229, 236, 249, 232, 211, 239, 239, 236, 221, 241, 226, 216, 232, 251, 219, 244,
  226, 243, 237, 231, 224, 227, 226, 221, 221, 232, 206, 225, 221, 235, 222, 233, 234, 224, 230, 224, 224, 235, 243, 232, 237, 239, 231, 205, 222, 229, 226, 245,
  238, 224, 227, 223, 232, 241, 219, 216, 220, 219, 230, 237, 223, 228, 226, 220, 219, 232, 225, 231, 230, 225, 235, 232, 228, 226, 235, 223, 240, 224, 233, 218,
  239, 226, 237, 229, 228, 234, 244, 229, 240, 221, 233, 232, 225, 239, 218, 236, 233, 228, 231, 236, 227, 239, 238, 238, 233, 229, 229, 237, 227, 216, 220, 219
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q229 : q80 606464 = q228 := by decide +kernel

private def q230 : List ℕ := [
  213, 231, 233, 230, 213, 232, 241, 227, 230, 209, 241, 240, 244, 235, 239, 218, 228, 235, 225, 238, 233, 222, 241, 230, 215, 235, 224, 239, 209, 222, 225, 234,
  221, 226, 225, 230, 246, 227, 226, 244, 220, 216, 242, 242, 225, 228, 230, 248, 222, 229, 217, 230, 221, 213, 233, 234, 216, 205, 243, 230, 227, 234, 228, 247,
  241, 227, 236, 231, 245, 226, 226, 215, 236, 219, 224, 220, 229, 247, 234, 229, 236, 223, 220, 220, 243, 218, 240, 208, 222, 235, 249, 217, 237, 227, 234, 230,
  225, 226, 212, 227, 244, 219, 236, 228, 245, 219, 224, 227, 210, 245, 203, 222, 239, 253, 225, 216, 237, 238, 218, 233, 228, 224, 246, 235, 213, 233, 223, 217
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q231 : q80 622848 = q230 := by decide +kernel

private def q232 : List ℕ := [
  229, 234, 238, 221, 229, 243, 233, 212, 219, 230, 218, 229, 237, 227, 221, 221, 226, 241, 227, 237, 237, 228, 230, 218, 235, 218, 237, 222, 229, 227, 228, 212,
  255, 237, 226, 233, 217, 246, 234, 231, 232, 214, 226, 224, 224, 250, 226, 233, 231, 231, 222, 219, 229, 245, 244, 240, 222, 216, 221, 228, 260, 229, 223, 238,
  220, 229, 226, 240, 241, 241, 221, 218, 246, 230, 214, 220, 224, 234, 235, 229, 212, 213, 219, 233, 247, 216, 232, 230, 230, 217, 234, 224, 221, 225, 233, 218,
  225, 223, 223, 224, 227, 221, 231, 222, 207, 234, 210, 232, 243, 229, 228, 246, 233, 211, 243, 234, 236, 231, 229, 212, 242, 210, 222, 225, 236, 224, 224, 238
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q233 : q80 639232 = q232 := by decide +kernel

private def q234 : List ℕ := [
  230, 220, 230, 228, 223, 232, 241, 232, 234, 231, 239, 233, 219, 221, 219, 221, 229, 230, 236, 231, 242, 228, 232, 226, 235, 230, 229, 231, 223, 221, 241, 232,
  236, 231, 242, 235, 228, 218, 219, 233, 241, 224, 217, 232, 209, 246, 232, 235, 233, 224, 230, 221, 213, 239, 237, 221, 253, 224, 217, 209, 220, 234, 233, 229,
  235, 245, 235, 224, 224, 234, 225, 232, 229, 233, 226, 250, 224, 221, 213, 227, 232, 223, 243, 233, 222, 238, 223, 229, 226, 227, 238, 228, 221, 248, 230, 240,
  217, 229, 227, 239, 220, 224, 222, 246, 216, 238, 233, 221, 228, 236, 226, 238, 213, 244, 223, 223, 220, 222, 226, 229, 227, 224, 205, 240, 220, 240, 223, 231
]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q235 : q80 655616 = q234 := by decide +kernel

private def q236 : List ℕ := q136 ++ q138 ++ q140 ++ q142
private def q237 : List ℕ := q144 ++ q146 ++ q148 ++ q150
private def q238 : List ℕ := q152 ++ q154 ++ q156 ++ q158
private def q239 : List ℕ := q236 ++ q237 ++ q238

private def q240 : List ℕ := q160 ++ q162 ++ q164 ++ q166 ++ q168
private def q241 : List ℕ := q170 ++ q172 ++ q174 ++ q176 ++ q178
private def q242 : List ℕ := q91 q239 ++ q240 ++ q241

private def q243 : List ℕ := q180 ++ q182 ++ q184 ++ q186 ++ q188 ++ q190 ++ q192
private def q244 : List ℕ := q194 ++ q196 ++ q198 ++ q200 ++ q202 ++ q204 ++ q206
private def q245 : List ℕ := q208 ++ q210 ++ q212 ++ q214 ++ q216 ++ q218 ++ q220
private def q246 : List ℕ := q222 ++ q224 ++ q226 ++ q228 ++ q230 ++ q232 ++ q234
private def q247 : List ℕ := q91 q242 ++ q243 ++ q244 ++ q245 ++ q246

private lemma q248 :
    q239 = (List.range 6144).map (fun j => q71 (7680 + 240 * (j + 1)) - q71 (7680 + 240 * j)) := by
  have h0 := q87 q137
  have h1 := q88 h0 q139 (by norm_num)
  have h2 := q88 h1 q141 (by norm_num)
  have h3 := q88 h2 q143 (by norm_num)
  have h4 := q88 h3 q145 (by norm_num)
  have h5 := q88 h4 q147 (by norm_num)
  have h6 := q88 h5 q149 (by norm_num)
  have h7 := q88 h6 q151 (by norm_num)
  have h8 := q88 h7 q153 (by norm_num)
  have h9 := q88 h8 q155 (by norm_num)
  have h10 := q88 h9 q157 (by norm_num)
  have h11 := q88 h10 q159 (by norm_num)
  simpa only [q239, q236, q237, q238, List.append_assoc] using h11

private lemma q249 :
    q242 = (List.range 6656).map (fun j => q71 (7680 + 960 * (j + 1)) - q71 (7680 + 960 * j)) := by
  have h2 : q91 q239 = (List.range 1536).map (fun j => q71 (7680 + 960 * (j + 1)) - q71 (7680 + 960 * j)) := by
    rw [q248, show (6144 : ℕ) = 4 * 1536 by norm_num,
      q92 (fun j => q71 (7680 + 240 * j)) (fun j => q72 (by omega)) 1536]
    apply List.map_congr_left; intro j _
    rw [show 7680 + 240 * (4 * (j + 1)) = 7680 + 960 * (j + 1) by ring,
      show 7680 + 240 * (4 * j) = 7680 + 960 * j by ring]
  have h3 := q89 h2 q161 (by norm_num)
  have h4 := q89 h3 q163 (by norm_num)
  have h5 := q89 h4 q165 (by norm_num)
  have h6 := q89 h5 q167 (by norm_num)
  have h7 := q89 h6 q169 (by norm_num)
  have h8 := q89 h7 q171 (by norm_num)
  have h9 := q89 h8 q173 (by norm_num)
  have h10 := q89 h9 q175 (by norm_num)
  have h11 := q89 h10 q177 (by norm_num)
  have h12 := q89 h11 q179 (by norm_num)
  simpa only [q242, q240, q241, List.append_assoc] using h12

private lemma q250 :
    q247 = (List.range 5248).map (fun j => q71 (7680 + 3840 * (j + 1)) - q71 (7680 + 3840 * j)) := by
  have h12 : q91 q242 = (List.range 1664).map (fun j => q71 (7680 + 3840 * (j + 1)) - q71 (7680 + 3840 * j)) := by
    rw [q249, show (6656 : ℕ) = 4 * 1664 by norm_num,
      q92 (fun j => q71 (7680 + 960 * j)) (fun j => q72 (by omega)) 1664]
    apply List.map_congr_left; intro j _
    rw [show 7680 + 960 * (4 * (j + 1)) = 7680 + 3840 * (j + 1) by ring,
      show 7680 + 960 * (4 * j) = 7680 + 3840 * j by ring]
  have h13 := q90 h12 q181 (by norm_num)
  have h14 := q90 h13 q183 (by norm_num)
  have h15 := q90 h14 q185 (by norm_num)
  have h16 := q90 h15 q187 (by norm_num)
  have h17 := q90 h16 q189 (by norm_num)
  have h18 := q90 h17 q191 (by norm_num)
  have h19 := q90 h18 q193 (by norm_num)
  have h20 := q90 h19 q195 (by norm_num)
  have h21 := q90 h20 q197 (by norm_num)
  have h22 := q90 h21 q199 (by norm_num)
  have h23 := q90 h22 q201 (by norm_num)
  have h24 := q90 h23 q203 (by norm_num)
  have h25 := q90 h24 q205 (by norm_num)
  have h26 := q90 h25 q207 (by norm_num)
  have h27 := q90 h26 q209 (by norm_num)
  have h28 := q90 h27 q211 (by norm_num)
  have h29 := q90 h28 q213 (by norm_num)
  have h30 := q90 h29 q215 (by norm_num)
  have h31 := q90 h30 q217 (by norm_num)
  have h32 := q90 h31 q219 (by norm_num)
  have h33 := q90 h32 q221 (by norm_num)
  have h34 := q90 h33 q223 (by norm_num)
  have h35 := q90 h34 q225 (by norm_num)
  have h36 := q90 h35 q227 (by norm_num)
  have h37 := q90 h36 q229 (by norm_num)
  have h38 := q90 h37 q231 (by norm_num)
  have h39 := q90 h38 q233 (by norm_num)
  have h40 := q90 h39 q235 (by norm_num)
  simpa only [q247, q243, q244, q245, q246, List.append_assoc] using h40

-- Part 3: coarse verification for 60000 ≤ k < 294000 (D = 240, step = 30)
def q251 (t : ℕ) : ℕ := 719 + (2 + 3 * t) / 8
def q252 (t : ℕ) : ℕ := 968 + t / 2
def q253 (t : ℕ) : ℕ := 1219 + (4 + 5 * t) / 8

private def q254 : List ℕ := q93 0 q239

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q255 :
    q100 q251 q252 q253 7800 0
      (q254.drop (q251 0)) (q254.drop (q252 0)) (q254.drop (q253 0)) = true := by
  decide +kernel

private lemma q256 {i : ℕ} (hi : i < q254.length) :
    q254[i] = q71 (7680 + 240 * i) :=
  q97 q248 hi

private lemma q257 :
    ∀ k : ℕ, 60000 ≤ k → k < 294000 → ¬ (2 * π (4 * k) < π (3 * k) + π (5 * k)) := by
  have hst := q101 q254 q251 q252 q253
    (fun t => by unfold q251; omega)
    (fun t => by unfold q252; omega)
    (fun t => by unfold q253; omega) 7800 0 q255
  intro k hk1 hk2
  set t := (k - 60000) / 30
  have ht0 : 0 ≤ t := Nat.zero_le _
  have ht1 : t < 7800 := by omega
  have h3k : 7680 ≤ 3 * k := by omega
  have h4k : 7680 ≤ 4 * k := by omega
  have h5k : 7680 ≤ 5 * k := by omega
  have hle3 : q71 (3 * k) ≤ q71 (7680 + 240 * q251 t) := q72 (by unfold q251; omega)
  have hle4 : q71 (7680 + 240 * q252 t) ≤ q71 (4 * k) := q72 (by unfold q252; omega)
  have hle5 : q71 (5 * k) ≤ q71 (7680 + 240 * q253 t) := q72 (by unfold q253; omega)
  obtain ⟨hi3, hi4, hi5, hineq⟩ := hst t ht0 ht1
  have hp3 := q256 hi3
  have hp4 := q256 hi4
  have hp5 := q256 hi5
  rw [hp3, hp4, hp5] at hineq
  have hmain : q71 (3 * k) + q71 (5 * k) ≤ 2 * q71 (4 * k) :=
    (Nat.add_le_add hle3 hle5).trans (hineq.trans (Nat.mul_le_mul_left 2 hle4))
  exact q73 h3k h4k h5k hmain

-- Part 4: coarse verification for 294000 ≤ k < 1200000 (D = 960, step = 120)
def q258 (t : ℕ) : ℕ := 912 + (3 * t) / 8
def q259 (t : ℕ) : ℕ := 1217 + t / 2
def q260 (t : ℕ) : ℕ := 1524 + (6 + 5 * t) / 8

private def q261 : List ℕ := q93 0 q242

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q262 :
    q100 q258 q259 q260 7550 0
      (q261.drop (q258 0)) (q261.drop (q259 0)) (q261.drop (q260 0)) = true := by
  decide +kernel

private lemma q263 {i : ℕ} (hi : i < q261.length) :
    q261[i] = q71 (7680 + 960 * i) :=
  q97 q249 hi

private lemma q264 :
    ∀ k : ℕ, 294000 ≤ k → k < 1200000 → ¬ (2 * π (4 * k) < π (3 * k) + π (5 * k)) := by
  have hst := q101 q261 q258 q259 q260
    (fun t => by unfold q258; omega)
    (fun t => by unfold q259; omega)
    (fun t => by unfold q260; omega) 7550 0 q262
  intro k hk1 hk2
  set t := (k - 294000) / 120
  have ht0 : 0 ≤ t := Nat.zero_le _
  have ht1 : t < 7550 := by omega
  have h3k : 7680 ≤ 3 * k := by omega
  have h4k : 7680 ≤ 4 * k := by omega
  have h5k : 7680 ≤ 5 * k := by omega
  have hle3 : q71 (3 * k) ≤ q71 (7680 + 960 * q258 t) := q72 (by unfold q258; omega)
  have hle4 : q71 (7680 + 960 * q259 t) ≤ q71 (4 * k) := q72 (by unfold q259; omega)
  have hle5 : q71 (5 * k) ≤ q71 (7680 + 960 * q260 t) := q72 (by unfold q260; omega)
  obtain ⟨hi3, hi4, hi5, hineq⟩ := hst t ht0 ht1
  have hp3 := q263 hi3
  have hp4 := q263 hi4
  have hp5 := q263 hi5
  rw [hp3, hp4, hp5] at hineq
  have hmain : q71 (3 * k) + q71 (5 * k) ≤ 2 * q71 (4 * k) :=
    (Nat.add_le_add hle3 hle5).trans (hineq.trans (Nat.mul_le_mul_left 2 hle4))
  exact q73 h3k h4k h5k hmain

-- Part 5: coarse verification for 1200000 ≤ k < 4000000 (D = 3840, step = 480)
def q265 (t : ℕ) : ℕ := 936 + (6 + 3 * t) / 8
def q266 (t : ℕ) : ℕ := 1248 + t / 2
def q267 (t : ℕ) : ℕ := 1562 + (5 * t) / 8

private def q268 : List ℕ := q93 0 q247

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem q269 :
    q100 q265 q266 q267 5834 0
      (q268.drop (q265 0)) (q268.drop (q266 0)) (q268.drop (q267 0)) = true := by
  decide +kernel

private lemma q270 {i : ℕ} (hi : i < q268.length) :
    q268[i] = q71 (7680 + 3840 * i) :=
  q97 q250 hi

private lemma q271 :
    ∀ k : ℕ, 1200000 ≤ k → k < 4000000 → ¬ (2 * π (4 * k) < π (3 * k) + π (5 * k)) := by
  have hst := q101 q268 q265 q266 q267
    (fun t => by unfold q265; omega)
    (fun t => by unfold q266; omega)
    (fun t => by unfold q267; omega) 5834 0 q269
  intro k hk1 hk2
  set t := (k - 1200000) / 480
  have ht0 : 0 ≤ t := Nat.zero_le _
  have ht1 : t < 5834 := by omega
  have h3k : 7680 ≤ 3 * k := by omega
  have h4k : 7680 ≤ 4 * k := by omega
  have h5k : 7680 ≤ 5 * k := by omega
  have hle3 : q71 (3 * k) ≤ q71 (7680 + 3840 * q265 t) := q72 (by unfold q265; omega)
  have hle4 : q71 (7680 + 3840 * q266 t) ≤ q71 (4 * k) := q72 (by unfold q266; omega)
  have hle5 : q71 (5 * k) ≤ q71 (7680 + 3840 * q267 t) := q72 (by unfold q267; omega)
  obtain ⟨hi3, hi4, hi5, hineq⟩ := hst t ht0 ht1
  have hp3 := q270 hi3
  have hp4 := q270 hi4
  have hp5 := q270 hi5
  rw [hp3, hp4, hp5] at hineq
  have hmain : q71 (3 * k) + q71 (5 * k) ≤ 2 * q71 (4 * k) :=
    (Nat.add_le_add hle3 hle5).trans (hineq.trans (Nat.mul_le_mul_left 2 hle4))
  exact q73 h3k h4k h5k hmain

theorem q272 : OMA.R_oeis_a342839_R1.H3 := by
  have hall : ∀ k : ℕ, 11895 < k → k < 4000000 → ¬ (2 * π (4 * k) < π (3 * k) + π (5 * k)) := by
    intro k hk1 hk2
    by_cases h1 : k < 20000
    · exact q126 k (by omega) h1
    · by_cases h2 : k < 60000
      · exact q135 k (by omega) h2
      · by_cases h3 : k < 294000
        · exact q257 k (by omega) h3
        · by_cases h4 : k < 1200000
          · exact q264 k (by omega) h4
          · exact q271 k (by omega) hk2
  refine ⟨q117.2, hall, ?_⟩
  have hcnt_eq : Nat.count (fun k : ℕ => 2 * π (4 * k) < π (3 * k) + π (5 * k)) 4000000 =
      Nat.count (fun k : ℕ => 2 * π (4 * k) < π (3 * k) + π (5 * k)) 11896 := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    apply congrArg Finset.card
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hk, hlt⟩
      refine ⟨?_, hlt⟩
      by_contra hge
      exact hall k (by omega) hk hlt
    · rintro ⟨hk, hlt⟩
      exact ⟨by omega, hlt⟩
  rw [hcnt_eq]
  exact q117.1

end OMA.P_oeis_a342839_R1_H3

theorem OMA.solution : OMA.R_oeis_a342839_R1.H3 :=
  OMA.P_oeis_a342839_R1_H3.q272
