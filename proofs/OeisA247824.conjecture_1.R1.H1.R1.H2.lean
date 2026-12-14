import OMAReductions.R_OeisA247824_conjecture_1_R1_H1_R1

namespace OMA
open OMA.R_OeisA247824_conjecture_1_R1_H1_R1

private abbrev Ev := ℕ × ℕ

private def P59 : ℕ := 64092011671807087969
private def P3137 : ℕ := 65076274383760706028321548783249582540474411591632877994000468525882138605648172468265674978105463030981024503407327352664621693725141396703559243001717868609568382498600147009302265297618771401620915036461413545597742794423398969886148585980446799276283565720154045903366309852118074367551674437668395894464448269515223920118239770236236568244170067840174503963634427549612850765952944873012489186728514961834273890971973650402925505935065505752923483655743934439660592888729210342549821458341899375607227295725632295264251563441762409911486607045196980893623116725618183224080878737316468038000509379004102787981023175185661076105081186014547124550009491694813436483275473949592431468196064573183466364844515168012333272123417478998043292508352123143199214849077490488240343417249336809749486836958412690076184706085517580194207177168281473130349616263363571559339412162789672777606828773998765677876471048857785529688296730213189693411229749866827055024003382432109729059593331564032880093121011432209715938031211804098270888499891963285029355088143129444195763962580319116339836949449319962129021182517504268397180984414883126527613185064336791527711530035102853004312946104483874415122723813182933986474706906363060421589715171859994969706297567767545463099751909124728964873394327428303301429007179266236758537482717659233

set_option maxRecDepth 4000 in
private def primes7_3137 : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137]

private def isP59 (x : ℕ) : Bool :=
  decide (x = 2 ∨ x = 3 ∨ x = 5) ||
  (decide (7 ≤ x) && decide (Nat.gcd x 30 = 1) &&
    (decide (x ≤ 59) && decide (P59 % x = 0) || decide (59 < x) && decide (Nat.gcd x P59 = 1)))

private theorem P59_eq_prod :
    P59 = ([7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59] : List ℕ).prod := rfl

private theorem P59_prime_factors_le {p : ℕ} (hp : p.Prime) (hd : p ∣ P59) : p ≤ 59 := by
  rw [P59_eq_prod] at hd
  have hmem : ∀ L : List ℕ, (∀ q ∈ L, q.Prime ∧ q ≤ 59) → p ∣ L.prod → p ≤ 59 := by
    intro L hL hdiv
    induction L with
    | nil => simp at hdiv; exact absurd hdiv hp.ne_one
    | cons a t ih =>
      simp only [List.prod_cons] at hdiv
      rcases hp.dvd_mul.mp hdiv with ha | ht
      · have hpa := hL a List.mem_cons_self
        rw [(Nat.prime_dvd_prime_iff_eq hp hpa.1).mp ha]
        exact hpa.2
      · exact ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)) ht
  exact hmem _ (by decide) hd

private theorem P59_dvd {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (h59 : p ≤ 59) : p ∣ P59 := by
  have hall : (List.range 60).all (fun x =>
      decide (x < 7 ∨ P59 % x = 0 ∨ x % 2 = 0 ∨ x % 3 = 0 ∨ x % 5 = 0 ∨ x = 49)) = true := by decide
  have hx := List.all_eq_true.mp hall p (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at hx
  rcases hx with hlt | hd | h2 | h3 | h5 | h49
  · omega
  · exact Nat.dvd_of_mod_eq_zero hd
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero h2); omega
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h3); omega
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp (Nat.dvd_of_mod_eq_zero h5); omega
  · subst h49; exact absurd hp (by decide)

private theorem isP59_iff {x : ℕ} (hx : x ≤ 3150) : isP59 x = true ↔ x.Prime := by
  unfold isP59
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (hsmall | ⟨⟨h7, h30⟩, ⟨hle59, hdvd⟩ | ⟨hgt59, hgcd⟩⟩)
    · rcases hsmall with rfl | rfl | rfl <;> decide
    · have hall : (List.range 60).all (fun y =>
          decide (y < 7 ∨ Nat.gcd y 30 ≠ 1 ∨ P59 % y ≠ 0 ∨
            y ∈ ([7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59] : List ℕ))) = true := by decide
      have hy := List.all_eq_true.mp hall x (List.mem_range.mpr (by omega))
      simp only [decide_eq_true_eq] at hy
      rcases hy with h1 | h2 | h3 | hmem
      · omega
      · exact absurd h30 h2
      · exact absurd hdvd h3
      · revert hmem; generalize x = y; revert y; decide
    · by_contra hnp
      have hm_pr : x.minFac.Prime := Nat.minFac_prime (by omega)
      have hm_dvd : x.minFac ∣ x := Nat.minFac_dvd x
      have hm_sq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hnp
      have hm_le : x.minFac ≤ 59 := by nlinarith
      have hm_ge7 : 7 ≤ x.minFac := by
        have h2 := hm_pr.two_le
        have hn2 : x.minFac ≠ 2 := by
          intro h
          have : x.minFac ∣ Nat.gcd x 30 := Nat.dvd_gcd hm_dvd (by rw [h]; decide)
          rw [h30] at this; exact hm_pr.not_dvd_one this
        have hn3 : x.minFac ≠ 3 := by
          intro h
          have : x.minFac ∣ Nat.gcd x 30 := Nat.dvd_gcd hm_dvd (by rw [h]; decide)
          rw [h30] at this; exact hm_pr.not_dvd_one this
        have hn5 : x.minFac ≠ 5 := by
          intro h
          have : x.minFac ∣ Nat.gcd x 30 := Nat.dvd_gcd hm_dvd (by rw [h]; decide)
          rw [h30] at this; exact hm_pr.not_dvd_one this
        have hn4 : x.minFac ≠ 4 := fun h => by rw [h] at hm_pr; exact absurd hm_pr (by decide)
        have hn6 : x.minFac ≠ 6 := fun h => by rw [h] at hm_pr; exact absurd hm_pr (by decide)
        omega
      have hd59 : x.minFac ∣ P59 := P59_dvd hm_pr hm_ge7 hm_le
      have hdg : x.minFac ∣ Nat.gcd x P59 := Nat.dvd_gcd hm_dvd hd59
      rw [hgcd] at hdg
      exact hm_pr.not_dvd_one hdg
  · intro hpr
    by_cases hsmall : x = 2 ∨ x = 3 ∨ x = 5
    · exact Or.inl hsmall
    · right
      have h7 : 7 ≤ x := by
        have h2 := hpr.two_le
        have hn4 : x ≠ 4 := fun h => by rw [h] at hpr; exact absurd hpr (by decide)
        have hn6 : x ≠ 6 := fun h => by rw [h] at hpr; exact absurd hpr (by decide)
        omega
      have h30 : Nat.gcd x 30 = 1 := by
        rw [← Nat.coprime_iff_gcd_eq_one, Nat.Prime.coprime_iff_not_dvd hpr]
        intro hd
        have : x ≤ 30 := Nat.le_of_dvd (by omega) hd
        have hall : (List.range 31).all (fun y => decide (y < 7 ∨ 30 % y ≠ 0 ∨ y % 2 = 0 ∨ y % 3 = 0 ∨ y % 5 = 0)) = true := by decide
        have hy := List.all_eq_true.mp hall x (List.mem_range.mpr (by omega))
        simp only [decide_eq_true_eq] at hy
        rcases hy with h1 | h2 | h2' | h3' | h5'
        · omega
        · exact h2 (Nat.mod_eq_zero_of_dvd hd)
        · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp (Nat.dvd_of_mod_eq_zero h2'); omega
        · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp (Nat.dvd_of_mod_eq_zero h3'); omega
        · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hpr).mp (Nat.dvd_of_mod_eq_zero h5'); omega
      refine ⟨⟨h7, h30⟩, ?_⟩
      by_cases hle59 : x ≤ 59
      · left; exact ⟨hle59, Nat.mod_eq_zero_of_dvd (P59_dvd hpr h7 hle59)⟩
      · right
        refine ⟨by omega, ?_⟩
        rw [← Nat.coprime_iff_gcd_eq_one, Nat.Prime.coprime_iff_not_dvd hpr]
        intro hd
        have := P59_prime_factors_le hpr hd
        omega

set_option maxRecDepth 4000 in
private theorem P3137_eq_prod : P3137 = primes7_3137.prod := rfl

set_option maxRecDepth 16000 in
private theorem primes7_3137_all_ok :
    primes7_3137.all (fun p => decide (7 ≤ p ∧ p ≤ 3137) && isP59 p) = true := by decide

set_option maxRecDepth 16000 in
private theorem primes7_3137_complete_ok :
    (List.range 3138).all (fun p => decide (p < 7) || !(isP59 p) || primes7_3137.contains p) = true := by decide

private theorem P3137_prime_factors_le {p : ℕ} (hp : p.Prime) (hd : p ∣ P3137) : p ≤ 3137 := by
  rw [P3137_eq_prod] at hd
  have hall : ∀ q ∈ primes7_3137, q.Prime ∧ q ≤ 3137 := by
    intro q hq
    have h := List.all_eq_true.mp primes7_3137_all_ok q hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨(isP59_iff (by omega)).mp h.2, h.1.2⟩
  have hmem : ∀ L : List ℕ, (∀ q ∈ L, q.Prime ∧ q ≤ 3137) → p ∣ L.prod → p ≤ 3137 := by
    intro L hL hdiv
    induction L with
    | nil => simp at hdiv; exact absurd hdiv hp.ne_one
    | cons a t ih =>
      simp only [List.prod_cons] at hdiv
      rcases hp.dvd_mul.mp hdiv with ha | ht
      · have hpa := hL a List.mem_cons_self
        rw [(Nat.prime_dvd_prime_iff_eq hp hpa.1).mp ha]
        exact hpa.2
      · exact ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)) ht
  exact hmem primes7_3137 hall hd

private theorem P3137_dvd {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (hle : p ≤ 3137) : p ∣ P3137 := by
  have h := List.all_eq_true.mp primes7_3137_complete_ok p (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h with (h1 | h2) | hmem
  · omega
  · have htr := (isP59_iff (by omega)).mpr hp
    rw [htr] at h2; cases h2
  · rw [P3137_eq_prod]
    exact List.dvd_prod (List.contains_iff_mem.mp hmem)

private theorem isP_iff {x : ℕ} (hlo : 3137 < x) (hhi : x ≤ 9833550) (h30 : Nat.gcd x 30 = 1) :
    Nat.gcd x P3137 = 1 ↔ x.Prime := by
  constructor
  · intro hgcd
    by_contra hnp
    have hm_pr : x.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_dvd : x.minFac ∣ x := Nat.minFac_dvd x
    have hm_sq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hnp
    have hm_le : x.minFac ≤ 3137 := by nlinarith
    have hm_ge7 : 7 ≤ x.minFac := by
      have h2 := hm_pr.two_le
      have hn2 : x.minFac ≠ 2 := by
        intro h
        have : x.minFac ∣ Nat.gcd x 30 := Nat.dvd_gcd hm_dvd (by rw [h]; decide)
        rw [h30] at this; exact hm_pr.not_dvd_one this
      have hn3 : x.minFac ≠ 3 := by
        intro h
        have : x.minFac ∣ Nat.gcd x 30 := Nat.dvd_gcd hm_dvd (by rw [h]; decide)
        rw [h30] at this; exact hm_pr.not_dvd_one this
      have hn5 : x.minFac ≠ 5 := by
        intro h
        have : x.minFac ∣ Nat.gcd x 30 := Nat.dvd_gcd hm_dvd (by rw [h]; decide)
        rw [h30] at this; exact hm_pr.not_dvd_one this
      have hn4 : x.minFac ≠ 4 := fun h => by rw [h] at hm_pr; exact absurd hm_pr (by decide)
      have hn6 : x.minFac ≠ 6 := fun h => by rw [h] at hm_pr; exact absurd hm_pr (by decide)
      omega
    have hd : x.minFac ∣ P3137 := P3137_dvd hm_pr hm_ge7 hm_le
    have hdg : x.minFac ∣ Nat.gcd x P3137 := Nat.dvd_gcd hm_dvd hd
    rw [hgcd] at hdg
    exact hm_pr.not_dvd_one hdg
  · intro hpr
    rw [← Nat.coprime_iff_gcd_eq_one, Nat.Prime.coprime_iff_not_dvd hpr]
    intro hd
    have := P3137_prime_factors_le hpr hd
    omega

private def isP (n : ℕ) : ℕ :=
  if Nat.gcd n P3137 == 1 then 1 else 0

private def isPFull (n : ℕ) : ℕ :=
  if n % 2 != 0 && n % 3 != 0 && n % 5 != 0 && Nat.gcd n P3137 == 1 then 1 else 0

private theorem gcd30_of_mods {x : ℕ} (h2 : x % 2 ≠ 0) (h3 : x % 3 ≠ 0) (h5 : x % 5 ≠ 0) :
    Nat.gcd x 30 = 1 := by
  have h : x % 30 < 30 := Nat.mod_lt x (by omega)
  rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
  have hm2 : (x % 30) % 2 ≠ 0 := by omega
  have hm3 : (x % 30) % 3 ≠ 0 := by omega
  have hm5 : (x % 30) % 5 ≠ 0 := by omega
  revert h hm2 hm3 hm5
  generalize x % 30 = r
  intro h hm2 hm3 hm5
  interval_cases r <;> simp_all

private theorem isPFull_eq {x : ℕ} (hlo : 3137 < x) (hhi : x ≤ 9833550) :
    isPFull x = if x.Prime then 1 else 0 := by
  unfold isPFull
  by_cases h2 : x % 2 = 0
  · have hnp : ¬ x.Prime := fun hp => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero h2); omega
    simp [h2, hnp]
  · by_cases h3 : x % 3 = 0
    · have hnp : ¬ x.Prime := fun hp => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h3); omega
      simp [h3, hnp]
    · by_cases h5 : x % 5 = 0
      · have hnp : ¬ x.Prime := fun hp => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp (Nat.dvd_of_mod_eq_zero h5); omega
        simp [h5, hnp]
      · have h30 := gcd30_of_mods h2 h3 h5
        have hiff := isP_iff hlo hhi h30
        have hb2 : (x % 2 != 0) = true := bne_iff_ne.mpr h2
        have hb3 : (x % 3 != 0) = true := bne_iff_ne.mpr h3
        have hb5 : (x % 5 != 0) = true := bne_iff_ne.mpr h5
        rw [hb2, hb3, hb5]
        by_cases hg : Nat.gcd x P3137 = 1
        · simp [hg, hiff.mp hg]
        · have hnp : ¬ x.Prime := fun hp => hg (hiff.mpr hp)
          simp [hg, hnp]

private theorem isP_eq_of_gcd30 {x : ℕ} (hlo : 3137 < x) (hhi : x ≤ 9833550) (h30 : Nat.gcd x 30 = 1) :
    isP x = if x.Prime then 1 else 0 := by
  unfold isP
  have hiff := isP_iff hlo hhi h30
  by_cases hg : Nat.gcd x P3137 = 1
  · simp [hg, hiff.mp hg]
  · have hnp : ¬ x.Prime := fun hp => hg (hiff.mpr hp)
    simp [hg, hnp]

private theorem not_prime_of_mod {x d : ℕ} (hd : d.Prime) (hgt : d < x) (hm : x % d = 0) :
    ¬ x.Prime := fun hp => by
  have := (Nat.prime_dvd_prime_iff_eq hd hp).mp (Nat.dvd_of_mod_eq_zero hm)
  omega

private def block30 (b : ℕ) : ℕ :=
  isP (b + 1) + isP (b + 7) + isP (b + 11) + isP (b + 13) +
  isP (b + 17) + isP (b + 19) + isP (b + 23) + isP (b + 29)

private def countTree : ℕ → ℕ → ℕ
  | 0, b => block30 b
  | d + 1, b => countTree d b + countTree d (b + 30 * (1 <<< d))

private theorem primeCounting'_succ (m : ℕ) :
    Nat.primeCounting' (m + 1) = Nat.primeCounting' m + if m.Prime then 1 else 0 := by
  simp only [Nat.primeCounting', Nat.count_succ]

private theorem block30_eq {b : ℕ} (h30 : 30 ∣ b) (hlo : 3137 < b) (hhi : b + 30 ≤ 9833550) :
    Nat.primeCounting' (b + 30) = Nat.primeCounting' b + block30 b := by
  obtain ⟨q, rfl⟩ := h30
  have step_np : ∀ r : ℕ, (r % 2 = 0 ∨ r % 3 = 0 ∨ r % 5 = 0) → r < 30 →
      ¬ (30 * q + r).Prime := by
    intro r hr _
    rcases hr with h2 | h3 | h5
    · exact not_prime_of_mod Nat.prime_two (by omega) (by omega)
    · exact not_prime_of_mod Nat.prime_three (by omega) (by omega)
    · exact not_prime_of_mod Nat.prime_five (by omega) (by omega)
  have step_p : ∀ r : ℕ, r % 2 ≠ 0 → r % 3 ≠ 0 → r % 5 ≠ 0 → r < 30 →
      (if (30 * q + r).Prime then 1 else 0) = isP (30 * q + r) := by
    intro r h2 h3 h5 hr
    exact (isP_eq_of_gcd30 (by omega) (by omega) (gcd30_of_mods (by omega) (by omega) (by omega))).symm
  unfold block30
  have h1 := step_p 1 (by decide) (by decide) (by decide) (by decide)
  have h7 := step_p 7 (by decide) (by decide) (by decide) (by decide)
  have h11 := step_p 11 (by decide) (by decide) (by decide) (by decide)
  have h13 := step_p 13 (by decide) (by decide) (by decide) (by decide)
  have h17 := step_p 17 (by decide) (by decide) (by decide) (by decide)
  have h19 := step_p 19 (by decide) (by decide) (by decide) (by decide)
  have h23 := step_p 23 (by decide) (by decide) (by decide) (by decide)
  have h29 := step_p 29 (by decide) (by decide) (by decide) (by decide)
  have np0 : ¬ (30 * q).Prime := by simpa using step_np 0 (by decide) (by decide)
  have np2 := step_np 2 (by decide) (by decide)
  have np3 := step_np 3 (by decide) (by decide)
  have np4 := step_np 4 (by decide) (by decide)
  have np5 := step_np 5 (by decide) (by decide)
  have np6 := step_np 6 (by decide) (by decide)
  have np8 := step_np 8 (by decide) (by decide)
  have np9 := step_np 9 (by decide) (by decide)
  have np10 := step_np 10 (by decide) (by decide)
  have np12 := step_np 12 (by decide) (by decide)
  have np14 := step_np 14 (by decide) (by decide)
  have np15 := step_np 15 (by decide) (by decide)
  have np16 := step_np 16 (by decide) (by decide)
  have np18 := step_np 18 (by decide) (by decide)
  have np20 := step_np 20 (by decide) (by decide)
  have np21 := step_np 21 (by decide) (by decide)
  have np22 := step_np 22 (by decide) (by decide)
  have np24 := step_np 24 (by decide) (by decide)
  have np25 := step_np 25 (by decide) (by decide)
  have np26 := step_np 26 (by decide) (by decide)
  have np27 := step_np 27 (by decide) (by decide)
  have np28 := step_np 28 (by decide) (by decide)
  have hu29 : Nat.primeCounting' (30 * q + 30) = Nat.primeCounting' (30 * q + 29) + isP (30 * q + 29) := by rw [show 30 * q + 30 = (30 * q + 29) + 1 from rfl, primeCounting'_succ, h29]
  have hu28 : Nat.primeCounting' (30 * q + 29) = Nat.primeCounting' (30 * q + 28) + 0 := by rw [show 30 * q + 29 = (30 * q + 28) + 1 from rfl, primeCounting'_succ, if_neg np28]
  have hu27 : Nat.primeCounting' (30 * q + 28) = Nat.primeCounting' (30 * q + 27) + 0 := by rw [show 30 * q + 28 = (30 * q + 27) + 1 from rfl, primeCounting'_succ, if_neg np27]
  have hu26 : Nat.primeCounting' (30 * q + 27) = Nat.primeCounting' (30 * q + 26) + 0 := by rw [show 30 * q + 27 = (30 * q + 26) + 1 from rfl, primeCounting'_succ, if_neg np26]
  have hu25 : Nat.primeCounting' (30 * q + 26) = Nat.primeCounting' (30 * q + 25) + 0 := by rw [show 30 * q + 26 = (30 * q + 25) + 1 from rfl, primeCounting'_succ, if_neg np25]
  have hu24 : Nat.primeCounting' (30 * q + 25) = Nat.primeCounting' (30 * q + 24) + 0 := by rw [show 30 * q + 25 = (30 * q + 24) + 1 from rfl, primeCounting'_succ, if_neg np24]
  have hu23 : Nat.primeCounting' (30 * q + 24) = Nat.primeCounting' (30 * q + 23) + isP (30 * q + 23) := by rw [show 30 * q + 24 = (30 * q + 23) + 1 from rfl, primeCounting'_succ, h23]
  have hu22 : Nat.primeCounting' (30 * q + 23) = Nat.primeCounting' (30 * q + 22) + 0 := by rw [show 30 * q + 23 = (30 * q + 22) + 1 from rfl, primeCounting'_succ, if_neg np22]
  have hu21 : Nat.primeCounting' (30 * q + 22) = Nat.primeCounting' (30 * q + 21) + 0 := by rw [show 30 * q + 22 = (30 * q + 21) + 1 from rfl, primeCounting'_succ, if_neg np21]
  have hu20 : Nat.primeCounting' (30 * q + 21) = Nat.primeCounting' (30 * q + 20) + 0 := by rw [show 30 * q + 21 = (30 * q + 20) + 1 from rfl, primeCounting'_succ, if_neg np20]
  have hu19 : Nat.primeCounting' (30 * q + 20) = Nat.primeCounting' (30 * q + 19) + isP (30 * q + 19) := by rw [show 30 * q + 20 = (30 * q + 19) + 1 from rfl, primeCounting'_succ, h19]
  have hu18 : Nat.primeCounting' (30 * q + 19) = Nat.primeCounting' (30 * q + 18) + 0 := by rw [show 30 * q + 19 = (30 * q + 18) + 1 from rfl, primeCounting'_succ, if_neg np18]
  have hu17 : Nat.primeCounting' (30 * q + 18) = Nat.primeCounting' (30 * q + 17) + isP (30 * q + 17) := by rw [show 30 * q + 18 = (30 * q + 17) + 1 from rfl, primeCounting'_succ, h17]
  have hu16 : Nat.primeCounting' (30 * q + 17) = Nat.primeCounting' (30 * q + 16) + 0 := by rw [show 30 * q + 17 = (30 * q + 16) + 1 from rfl, primeCounting'_succ, if_neg np16]
  have hu15 : Nat.primeCounting' (30 * q + 16) = Nat.primeCounting' (30 * q + 15) + 0 := by rw [show 30 * q + 16 = (30 * q + 15) + 1 from rfl, primeCounting'_succ, if_neg np15]
  have hu14 : Nat.primeCounting' (30 * q + 15) = Nat.primeCounting' (30 * q + 14) + 0 := by rw [show 30 * q + 15 = (30 * q + 14) + 1 from rfl, primeCounting'_succ, if_neg np14]
  have hu13 : Nat.primeCounting' (30 * q + 14) = Nat.primeCounting' (30 * q + 13) + isP (30 * q + 13) := by rw [show 30 * q + 14 = (30 * q + 13) + 1 from rfl, primeCounting'_succ, h13]
  have hu12 : Nat.primeCounting' (30 * q + 13) = Nat.primeCounting' (30 * q + 12) + 0 := by rw [show 30 * q + 13 = (30 * q + 12) + 1 from rfl, primeCounting'_succ, if_neg np12]
  have hu11 : Nat.primeCounting' (30 * q + 12) = Nat.primeCounting' (30 * q + 11) + isP (30 * q + 11) := by rw [show 30 * q + 12 = (30 * q + 11) + 1 from rfl, primeCounting'_succ, h11]
  have hu10 : Nat.primeCounting' (30 * q + 11) = Nat.primeCounting' (30 * q + 10) + 0 := by rw [show 30 * q + 11 = (30 * q + 10) + 1 from rfl, primeCounting'_succ, if_neg np10]
  have hu9 : Nat.primeCounting' (30 * q + 10) = Nat.primeCounting' (30 * q + 9) + 0 := by rw [show 30 * q + 10 = (30 * q + 9) + 1 from rfl, primeCounting'_succ, if_neg np9]
  have hu8 : Nat.primeCounting' (30 * q + 9) = Nat.primeCounting' (30 * q + 8) + 0 := by rw [show 30 * q + 9 = (30 * q + 8) + 1 from rfl, primeCounting'_succ, if_neg np8]
  have hu7 : Nat.primeCounting' (30 * q + 8) = Nat.primeCounting' (30 * q + 7) + isP (30 * q + 7) := by rw [show 30 * q + 8 = (30 * q + 7) + 1 from rfl, primeCounting'_succ, h7]
  have hu6 : Nat.primeCounting' (30 * q + 7) = Nat.primeCounting' (30 * q + 6) + 0 := by rw [show 30 * q + 7 = (30 * q + 6) + 1 from rfl, primeCounting'_succ, if_neg np6]
  have hu5 : Nat.primeCounting' (30 * q + 6) = Nat.primeCounting' (30 * q + 5) + 0 := by rw [show 30 * q + 6 = (30 * q + 5) + 1 from rfl, primeCounting'_succ, if_neg np5]
  have hu4 : Nat.primeCounting' (30 * q + 5) = Nat.primeCounting' (30 * q + 4) + 0 := by rw [show 30 * q + 5 = (30 * q + 4) + 1 from rfl, primeCounting'_succ, if_neg np4]
  have hu3 : Nat.primeCounting' (30 * q + 4) = Nat.primeCounting' (30 * q + 3) + 0 := by rw [show 30 * q + 4 = (30 * q + 3) + 1 from rfl, primeCounting'_succ, if_neg np3]
  have hu2 : Nat.primeCounting' (30 * q + 3) = Nat.primeCounting' (30 * q + 2) + 0 := by rw [show 30 * q + 3 = (30 * q + 2) + 1 from rfl, primeCounting'_succ, if_neg np2]
  have hu1 : Nat.primeCounting' (30 * q + 2) = Nat.primeCounting' (30 * q + 1) + isP (30 * q + 1) := by rw [show 30 * q + 2 = (30 * q + 1) + 1 from rfl, primeCounting'_succ, h1]
  have hu0 : Nat.primeCounting' (30 * q + 1) = Nat.primeCounting' (30 * q) + 0 := by rw [primeCounting'_succ, if_neg np0]
  omega

private theorem countTree_eq (d b : ℕ) (h30 : 30 ∣ b) (hlo : 3137 < b)
    (hhi : b + 30 * 2 ^ d ≤ 9833550) :
    Nat.primeCounting' (b + 30 * 2 ^ d) = Nat.primeCounting' b + countTree d b := by
  induction d generalizing b with
  | zero => simpa [countTree] using block30_eq h30 hlo (by simpa using hhi)
  | succ d ih =>
    unfold countTree
    have hsh : 1 <<< d = 2 ^ d := by simp [Nat.shiftLeft_eq]
    rw [hsh]
    have h2d : 30 * 2 ^ (d + 1) = 30 * 2 ^ d + 30 * 2 ^ d := by ring
    have h1 := ih b h30 hlo (by omega)
    have h30' : 30 ∣ b + 30 * 2 ^ d := dvd_add h30 (dvd_mul_right 30 _)
    have h2 := ih (b + 30 * 2 ^ d) h30' (by omega) (by omega)
    rw [h2d, ← Nat.add_assoc, h2, h1, Nat.add_assoc]

private def EvHolds (ev : Ev) : Prop :=
  ev.1.Prime ∧ Nat.primeCounting' ev.1 = ev.2

private def checkEvAt (x pi : ℕ) (isPr : Bool) : List Ev → Option (List Ev)
  | [] => some []
  | (x', idx) :: rest =>
    if x' == x then
      if isPr && (pi == idx) then checkEvAt x pi isPr rest else none
    else some ((x', idx) :: rest)

private theorem checkEvAt_sound (x pi : ℕ) (isPr : Bool) (evs evs' : List Ev)
    (hpr : isPr = true → x.Prime) (hpi : Nat.primeCounting' x = pi)
    (h : checkEvAt x pi isPr evs = some evs') :
    ∃ pre, evs = pre ++ evs' ∧ ∀ ev ∈ pre, EvHolds ev := by
  induction evs with
  | nil =>
    simp only [checkEvAt, Option.some.injEq] at h
    exact ⟨[], by simp [h], by simp⟩
  | cons a rest ih =>
    rcases a with ⟨x', idx⟩
    unfold checkEvAt at h
    by_cases hxeq : x' = x
    · subst hxeq
      simp only [beq_self_eq_true, ↓reduceIte] at h
      by_cases hok : (isPr && (pi == idx)) = true
      · simp only [hok, ↓reduceIte] at h
        obtain ⟨pre, hpre, hall⟩ := ih h
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        refine ⟨(x', idx) :: pre, by simp [hpre], fun ev hev => ?_⟩
        rcases List.mem_cons.mp hev with rfl | hmem
        · exact ⟨hpr hok.1, hpi.trans hok.2⟩
        · exact hall ev hmem
      · simp only [hok, ↓reduceIte] at h
        cases h
    · have hbf : (x' == x) = false := beq_false_of_ne hxeq
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      exact ⟨[], by simp [h], by simp⟩

private def walkSteps : ℕ → ℕ → ℕ → List Ev → Option (ℕ × List Ev)
  | 0, _, pi, evs => some (pi, evs)
  | k + 1, x, pi, evs =>
    let ip := isPFull x
    match checkEvAt x pi (ip == 1) evs with
    | none => none
    | some evs' => walkSteps k (x + 1) (pi + ip) evs'

private theorem walkSteps_sound (k x pi pi' : ℕ) (evs evs' : List Ev)
    (hlo : 3137 < x) (hhi : x + k ≤ 9833550)
    (hpi : Nat.primeCounting' x = pi) (h : walkSteps k x pi evs = some (pi', evs')) :
    Nat.primeCounting' (x + k) = pi' ∧ ∃ pre, evs = pre ++ evs' ∧ ∀ ev ∈ pre, EvHolds ev := by
  induction k generalizing x pi pi' evs evs' with
  | zero =>
    simp only [walkSteps, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨by simpa [h.1] using hpi, [], by simp [h.2], by simp⟩
  | succ k ih =>
    unfold walkSteps at h
    dsimp only at h
    cases hc : checkEvAt x pi (isPFull x == 1) evs with
    | none => rw [hc] at h; cases h
    | some evs1 =>
      rw [hc] at h
      have hpr : (isPFull x == 1) = true → x.Prime := by
        intro h1
        have h1' : isPFull x = 1 := beq_iff_eq.mp h1
        rw [isPFull_eq hlo (by omega)] at h1'
        by_contra hnp
        simp [hnp] at h1'
      obtain ⟨pre1, hpre1, hall1⟩ := checkEvAt_sound x pi (isPFull x == 1) evs evs1 hpr hpi hc
      have hpi1 : Nat.primeCounting' (x + 1) = pi + isPFull x := by
        rw [primeCounting'_succ, hpi, isPFull_eq hlo (by omega)]
      obtain ⟨hpi2, pre2, hpre2, hall2⟩ := ih (x + 1) (pi + isPFull x) pi' evs1 evs' (by omega) (by omega) hpi1 h
      refine ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hpi2,
        pre1 ++ pre2, by rw [hpre1, hpre2, List.append_assoc], fun ev hev => ?_⟩
      rcases List.mem_append.mp hev with h1 | h2
      · exact hall1 ev h1
      · exact hall2 ev h2

private def walk30 (b pi : ℕ) (evs : List Ev) : Option (ℕ × List Ev) :=
  match evs with
  | [] => some (pi + block30 b, [])
  | (x', _) :: _ =>
    if b + 30 ≤ x' then some (pi + block30 b, evs)
    else walkSteps 30 b pi evs

private theorem walk30_sound (b pi pi' : ℕ) (evs evs' : List Ev)
    (h30 : 30 ∣ b) (hlo : 3137 < b) (hhi : b + 30 ≤ 9833550)
    (hpi : Nat.primeCounting' b = pi) (h : walk30 b pi evs = some (pi', evs')) :
    Nat.primeCounting' (b + 30) = pi' ∧ ∃ pre, evs = pre ++ evs' ∧ ∀ ev ∈ pre, EvHolds ev := by
  unfold walk30 at h
  cases evs with
  | nil =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨by rw [block30_eq h30 hlo hhi, hpi, h.1], [], by simp [h.2], by simp⟩
  | cons a rest =>
    rcases a with ⟨x', idx⟩
    dsimp only at h
    split_ifs at h with hle
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨by rw [block30_eq h30 hlo hhi, hpi, h.1], [], by simp [h.2], by simp⟩
    · exact walkSteps_sound 30 b pi pi' ((x', idx) :: rest) evs' hlo hhi hpi h

private def walkTree : ℕ → ℕ → ℕ → List Ev → Option (ℕ × List Ev)
  | 0, b, pi, evs => walk30 b pi evs
  | d + 1, b, pi, evs =>
    match evs with
    | [] => some (pi + countTree (d + 1) b, [])
    | (x', _) :: _ =>
      if b + 30 * (1 <<< (d + 1)) ≤ x' then
        some (pi + countTree (d + 1) b, evs)
      else
        match walkTree d b pi evs with
        | none => none
        | some (pi1, evs1) => walkTree d (b + 30 * (1 <<< d)) pi1 evs1

private theorem walkTree_sound_gen (d b pi pi' : ℕ) (evs evs' : List Ev)
    (h30 : 30 ∣ b) (hlo : 3137 < b) (hhi : b + 30 * 2 ^ d ≤ 9833550)
    (hpi : Nat.primeCounting' b = pi) (h : walkTree d b pi evs = some (pi', evs')) :
    Nat.primeCounting' (b + 30 * 2 ^ d) = pi' ∧ ∃ pre, evs = pre ++ evs' ∧ ∀ ev ∈ pre, EvHolds ev := by
  induction d generalizing b pi pi' evs evs' with
  | zero =>
    simpa [walkTree] using walk30_sound b pi pi' evs evs' h30 hlo (by simpa using hhi) hpi h
  | succ d ih =>
    unfold walkTree at h
    cases evs with
    | nil =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨by rw [countTree_eq (d + 1) b h30 hlo hhi, hpi, h.1], [], by simp [h.2], by simp⟩
    | cons a rest =>
      rcases a with ⟨x', idx⟩
      dsimp only at h
      split_ifs at h with hle
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨by rw [countTree_eq (d + 1) b h30 hlo hhi, hpi, h.1], [], by simp [h.2], by simp⟩
      · cases h1 : walkTree d b pi ((x', idx) :: rest) with
        | none => rw [h1] at h; cases h
        | some res1 =>
          rcases res1 with ⟨pi1, evs1⟩
          rw [h1] at h
          have hsh : 1 <<< d = 2 ^ d := by simp [Nat.shiftLeft_eq]
          rw [hsh] at h
          have h2d : 30 * 2 ^ (d + 1) = 30 * 2 ^ d + 30 * 2 ^ d := by ring
          obtain ⟨hpi1, pre1, hpre1, hall1⟩ := ih b pi pi1 ((x', idx) :: rest) evs1 h30 hlo (by omega) hpi h1
          have h30' : 30 ∣ b + 30 * 2 ^ d := dvd_add h30 (dvd_mul_right 30 _)
          obtain ⟨hpi2, pre2, hpre2, hall2⟩ := ih (b + 30 * 2 ^ d) pi1 pi' evs1 evs' h30' (by omega) (by omega) hpi1 h
          refine ⟨by simpa [h2d, Nat.add_assoc] using hpi2,
            pre1 ++ pre2, by rw [hpre1, hpre2, List.append_assoc], fun ev hev => ?_⟩
          rcases List.mem_append.mp hev with ha | hb
          · exact hall1 ev ha
          · exact hall2 ev hb

private theorem walkTree_sound (d b pi pi' : ℕ) (evs : List Ev)
    (h30 : 30 ∣ b) (hlo : 3137 < b) (hhi : b + 30 * 2 ^ d ≤ 9833550)
    (hpi : Nat.primeCounting' b = pi) (h : walkTree d b pi evs = some (pi', [])) :
    Nat.primeCounting' (b + 30 * 2 ^ d) = pi' ∧ ∀ ev ∈ evs, EvHolds ev := by
  obtain ⟨hpi', pre, hpre, hall⟩ := walkTree_sound_gen d b pi pi' evs [] h30 hlo hhi hpi h
  simp only [List.append_nil] at hpre
  subst hpre
  exact ⟨hpi', hall⟩

private def walkInit : ℕ → ℕ → ℕ → List Ev → Option (ℕ × List Ev)
  | 0, _, pi, evs => some (pi, evs)
  | k + 1, x, pi, evs =>
    let b := isP59 x
    match checkEvAt x pi b evs with
    | none => none
    | some evs' => walkInit k (x + 1) (pi + if b then 1 else 0) evs'

private theorem walkInit_sound (k x pi pi' : ℕ) (evs evs' : List Ev)
    (hhi : x + k ≤ 3150) (hpi : Nat.primeCounting' x = pi)
    (h : walkInit k x pi evs = some (pi', evs')) :
    Nat.primeCounting' (x + k) = pi' ∧ ∃ pre, evs = pre ++ evs' ∧ ∀ ev ∈ pre, EvHolds ev := by
  induction k generalizing x pi pi' evs evs' with
  | zero =>
    simp only [walkInit, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨by simpa [h.1] using hpi, [], by simp [h.2], by simp⟩
  | succ k ih =>
    unfold walkInit at h
    dsimp only at h
    cases hc : checkEvAt x pi (isP59 x) evs with
    | none => rw [hc] at h; cases h
    | some evs1 =>
      rw [hc] at h
      obtain ⟨pre1, hpre1, hall1⟩ := checkEvAt_sound x pi (isP59 x) evs evs1 (fun hb => (isP59_iff (by omega)).mp hb) hpi hc
      have hpi1 : Nat.primeCounting' (x + 1) = pi + if isP59 x then 1 else 0 := by
        rw [primeCounting'_succ, hpi]
        by_cases hp : x.Prime
        · simp [hp, (isP59_iff (by omega)).mpr hp]
        · have hf : isP59 x = false := by
            cases hb : isP59 x
            · rfl
            · exact absurd ((isP59_iff (by omega)).mp hb) hp
          simp [hp, hf]
      obtain ⟨hpi2, pre2, hpre2, hall2⟩ := ih (x + 1) _ pi' evs1 evs' (by omega) hpi1 h
      refine ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hpi2,
        pre1 ++ pre2, by rw [hpre1, hpre2, List.append_assoc], fun ev hev => ?_⟩
      rcases List.mem_append.mp hev with h1 | h2
      · exact hall1 ev h1
      · exact hall2 ev h2

set_option maxRecDepth 16000 in
private def initEvs : List Ev := [(3, 1), (5, 2), (7, 3), (11, 4), (13, 5), (17, 6), (19, 7), (23, 8), (29, 9), (31, 10), (37, 11), (41, 12), (43, 13), (47, 14), (53, 15), (59, 16), (61, 17), (67, 18), (71, 19), (73, 20), (79, 21), (83, 22), (89, 23), (101, 25), (103, 26), (107, 27), (109, 28), (113, 29), (127, 30), (131, 31), (139, 33), (149, 34), (151, 35), (157, 36), (163, 37), (167, 38), (179, 40), (181, 41), (193, 43), (197, 44), (199, 45), (223, 47), (227, 48), (233, 50), (239, 51), (241, 52), (251, 53), (257, 54), (263, 55), (269, 56), (271, 57), (277, 58), (281, 59), (283, 60), (293, 61), (307, 62), (311, 63), (313, 64), (317, 65), (331, 66), (353, 70), (359, 71), (373, 73), (379, 74), (383, 75), (389, 76), (419, 80), (421, 81), (431, 82), (439, 84), (443, 85), (449, 86), (461, 88), (463, 89), (467, 90), (487, 92), (499, 94), (503, 95), (509, 96), (521, 97), (523, 98), (541, 99), (563, 102), (601, 109), (613, 111), (617, 112), (619, 113), (643, 116), (647, 117), (653, 118), (659, 119), (661, 120), (673, 121), (683, 123), (739, 130), (743, 131), (757, 133), (787, 137), (821, 141), (829, 144), (859, 148), (863, 149), (881, 151), (883, 152), (887, 153), (941, 159), (953, 161), (997, 167), (1019, 170), (1051, 176), (1063, 178), (1069, 179), (1097, 183), (1103, 184), (1109, 185), (1129, 188), (1163, 191), (1231, 201), (1297, 210), (1301, 211), (1303, 212), (1307, 213), (1321, 215), (1327, 216), (1471, 232), (1493, 237), (1549, 243), (1601, 251), (1613, 254), (1619, 255), (1621, 256), (1627, 257), (1759, 273), (1831, 281), (1931, 293), (1979, 298), (1993, 300), (1997, 301), (1999, 302), (2003, 303), (2011, 304), (2017, 305), (2027, 306), (2029, 307), (2039, 308), (2053, 309), (2063, 310), (2069, 311), (2081, 312), (2083, 313), (2087, 314), (2089, 315), (2099, 316), (2111, 317), (2113, 318), (2129, 319), (2131, 320), (2137, 321), (2141, 322), (2143, 323), (2153, 324), (2161, 325), (2179, 326), (2203, 327), (2207, 328), (2213, 329), (2221, 330), (2237, 331), (2239, 332), (2243, 333), (2251, 334), (2267, 335), (2269, 336), (2273, 337), (2281, 338), (2287, 339), (2293, 340), (2297, 341), (2309, 342), (2311, 343), (2333, 344), (2339, 345), (2341, 346), (2347, 347), (2351, 348), (2357, 349), (2371, 350), (2377, 351), (2381, 352), (2383, 353), (2389, 354), (2393, 355), (2399, 356), (2411, 357), (2417, 358), (2423, 359), (2437, 360), (2441, 361), (2447, 362), (2459, 363), (2467, 364), (2473, 365), (2477, 366), (2503, 367), (2521, 368), (2531, 369), (2539, 370), (2543, 371), (2549, 372), (2551, 373), (2557, 374), (2579, 375), (2591, 376), (2593, 377), (2609, 378), (2617, 379), (2621, 380), (2633, 381), (2647, 382), (2657, 383), (2659, 384), (2663, 385), (2671, 386), (2677, 387), (2683, 388), (2687, 389), (2689, 390), (2693, 391), (2699, 392), (2707, 393), (2711, 394), (2713, 395), (2719, 396), (2729, 397), (2731, 398), (2741, 399), (2749, 400), (2753, 401), (2767, 402), (2777, 403), (2789, 404), (2791, 405), (2797, 406), (2801, 407), (2803, 408), (2819, 409), (2833, 410), (2837, 411), (2843, 412), (2851, 413), (2857, 414), (2861, 415), (2879, 416), (2887, 417), (2897, 418), (2903, 419), (2909, 420), (2917, 421), (2927, 422), (2939, 423), (2953, 424), (2957, 425), (2963, 426), (2969, 427), (2971, 428), (2999, 429), (3001, 430), (3011, 431), (3019, 432), (3023, 433), (3037, 434), (3041, 435), (3049, 436), (3061, 437), (3067, 438), (3079, 439), (3083, 440), (3089, 441), (3109, 442), (3119, 443), (3121, 444), (3137, 445)]

set_option maxRecDepth 65536 in set_option maxHeartbeats 4000000 in
private theorem init_ok : walkInit 3150 0 0 initEvs = some (446, []) := rfl

private theorem init_pi_ok : Nat.primeCounting' 3150 = 446 := by
  have h := walkInit_sound 3150 0 0 446 initEvs [] (by omega) (by simp [Nat.primeCounting']) init_ok
  exact h.1

private theorem init_evs_ok : ∀ ev ∈ initEvs, EvHolds ev := by
  obtain ⟨_, pre, hpre, hall⟩ := walkInit_sound 3150 0 0 446 initEvs [] (by omega) (by simp [Nat.primeCounting']) init_ok
  simp only [List.append_nil] at hpre
  subst hpre
  exact hall

set_option maxRecDepth 65536 in
private def evs0 : List Ev := [(3163, 446), (3167, 447), (3169, 448), (3181, 449), (3187, 450), (3191, 451), (3203, 452), (3209, 453), (3217, 454), (3221, 455), (3229, 456), (3251, 457), (3253, 458), (3257, 459), (3259, 460), (3271, 461), (3299, 462), (3301, 463), (3307, 464), (3313, 465), (3319, 466), (3323, 467), (3329, 468), (3331, 469), (3343, 470), (3347, 471), (3359, 472), (3361, 473), (3371, 474), (3373, 475), (3389, 476), (3391, 477), (3407, 478), (3413, 479), (3433, 480), (3449, 481), (3457, 482), (3461, 483), (3463, 484), (3467, 485), (3469, 486), (3491, 487), (3499, 488), (3511, 489), (3517, 490), (3527, 491), (3529, 492), (3533, 493), (3539, 494), (3541, 495), (3547, 496), (3557, 497), (3559, 498), (3571, 499), (3581, 500), (3583, 501), (3593, 502), (3607, 503), (3613, 504), (3617, 505), (3623, 506), (3631, 507), (3637, 508), (3643, 509), (3659, 510), (3671, 511), (3673, 512), (3677, 513), (3691, 514), (3697, 515), (3701, 516), (3709, 517), (3719, 518), (3727, 519), (3733, 520), (3739, 521), (3761, 522), (3767, 523), (3769, 524), (3779, 525), (3793, 526), (3797, 527), (3803, 528), (3821, 529), (3823, 530), (3833, 531), (3847, 532), (3851, 533), (3853, 534), (3863, 535), (3877, 536), (3881, 537), (3889, 538), (3907, 539), (3911, 540), (3917, 541), (3919, 542), (3923, 543), (3929, 544), (3931, 545), (3943, 546), (3947, 547), (3967, 548), (3989, 549), (4001, 550), (4003, 551), (4007, 552), (4013, 553), (4019, 554), (4021, 555), (4027, 556), (4049, 557), (4051, 558), (4057, 559), (4073, 560), (4079, 561), (4091, 562), (4093, 563), (4099, 564), (4111, 565), (4127, 566), (4129, 567), (4133, 568), (4139, 569), (4153, 570), (4157, 571), (4159, 572), (4177, 573), (4201, 574), (4211, 575), (4217, 576), (4219, 577), (4229, 578), (4231, 579), (4241, 580), (4243, 581), (4253, 582), (4259, 583), (4261, 584), (4271, 585), (4273, 586), (4283, 587), (4289, 588), (4297, 589), (4327, 590), (4337, 591), (4339, 592), (4349, 593), (4357, 594), (4363, 595), (4373, 596), (4391, 597), (4397, 598), (4409, 599), (4421, 600), (4423, 601), (4441, 602), (4447, 603), (4451, 604), (4457, 605), (4463, 606), (4481, 607), (4483, 608), (4493, 609), (4507, 610), (4513, 611), (4517, 612), (4519, 613), (4523, 614), (4547, 615), (4549, 616), (4561, 617), (4567, 618), (4583, 619), (4591, 620), (4597, 621), (4603, 622), (4621, 623), (4637, 624), (4639, 625), (4643, 626), (4649, 627), (4651, 628), (4657, 629), (4663, 630), (4673, 631), (4679, 632), (4691, 633), (4703, 634), (4721, 635), (4723, 636), (4729, 637), (4733, 638), (4751, 639), (4759, 640), (4783, 641), (4787, 642), (4789, 643), (4793, 644), (4799, 645), (4801, 646), (4813, 647), (4817, 648), (4831, 649), (4861, 650), (4871, 651), (4877, 652), (4889, 653), (4903, 654), (4909, 655), (4919, 656), (4931, 657), (4933, 658), (4937, 659), (4943, 660), (4951, 661), (4957, 662), (4967, 663), (4969, 664), (4973, 665), (4987, 666), (4993, 667), (4999, 668), (5003, 669), (5009, 670), (5011, 671), (5021, 672), (5023, 673), (5039, 674), (5051, 675), (5059, 676)]
set_option maxRecDepth 65536 in set_option maxHeartbeats 4000000 in
private theorem seg0_ok : walkTree 6 3150 446 evs0 = some (677, []) := rfl
set_option maxRecDepth 65536 in
private def evs1 : List Ev := [(5077, 677), (5081, 678), (5087, 679), (5099, 680), (5101, 681), (5107, 682), (5113, 683), (5119, 684), (5147, 685), (5153, 686), (5167, 687), (5171, 688), (5179, 689), (5189, 690), (5197, 691), (5209, 692), (5227, 693), (5231, 694), (5233, 695), (5237, 696), (5261, 697), (5273, 698), (5279, 699), (5281, 700), (5297, 701), (5303, 702), (5309, 703), (5323, 704), (5333, 705), (5347, 706), (5351, 707), (5381, 708), (5387, 709), (5393, 710), (5399, 711), (5407, 712), (5413, 713), (5417, 714), (5419, 715), (5431, 716), (5437, 717), (5441, 718), (5443, 719), (5449, 720), (5471, 721), (5477, 722), (5479, 723), (5483, 724), (5501, 725), (5503, 726), (5507, 727), (5519, 728), (5521, 729), (5527, 730), (5531, 731), (5557, 732), (5563, 733), (5569, 734), (5573, 735), (5581, 736), (5591, 737), (5623, 738), (5639, 739), (5641, 740), (5647, 741), (5651, 742), (5653, 743), (5657, 744), (5659, 745), (5669, 746), (5683, 747), (5689, 748), (5693, 749), (5701, 750), (5711, 751), (5717, 752), (5737, 753), (5741, 754), (5743, 755), (5749, 756), (5779, 757), (5783, 758), (5791, 759), (5801, 760), (5807, 761), (5813, 762), (5821, 763), (5827, 764), (5839, 765), (5843, 766), (5849, 767), (5851, 768), (5857, 769), (5861, 770), (5867, 771), (5869, 772), (5879, 773), (5881, 774), (5897, 775), (5903, 776), (5923, 777), (5927, 778), (5939, 779), (5953, 780), (5981, 781), (5987, 782), (6007, 783), (6011, 784), (6029, 785), (6037, 786), (6043, 787), (6047, 788), (6053, 789), (6067, 790), (6073, 791), (6079, 792), (6089, 793), (6091, 794), (6101, 795), (6113, 796), (6121, 797), (6131, 798), (6133, 799), (6143, 800), (6151, 801), (6163, 802), (6173, 803), (6197, 804), (6199, 805), (6203, 806), (6211, 807), (6217, 808), (6221, 809), (6229, 810), (6247, 811), (6257, 812), (6263, 813), (6269, 814), (6271, 815), (6277, 816), (6287, 817), (6299, 818), (6301, 819), (6311, 820), (6317, 821), (6323, 822), (6329, 823), (6337, 824), (6343, 825), (6353, 826), (6359, 827), (6361, 828), (6367, 829), (6373, 830), (6379, 831), (6389, 832), (6397, 833), (6421, 834), (6427, 835), (6449, 836), (6451, 837), (6469, 838), (6473, 839), (6481, 840), (6491, 841), (6521, 842), (6529, 843), (6547, 844), (6551, 845), (6553, 846), (6563, 847), (6569, 848), (6571, 849), (6577, 850), (6581, 851), (6599, 852), (6607, 853), (6619, 854), (6637, 855), (6653, 856), (6659, 857), (6661, 858), (6673, 859), (6679, 860), (6689, 861), (6691, 862), (6701, 863), (6703, 864), (6709, 865), (6719, 866), (6733, 867), (6737, 868), (6761, 869), (6763, 870), (6779, 871), (6781, 872), (6791, 873), (6793, 874), (6803, 875), (6823, 876), (6827, 877), (6829, 878), (6833, 879), (6841, 880), (6857, 881), (6863, 882), (6869, 883), (6871, 884), (6883, 885), (6899, 886), (6907, 887), (6911, 888), (6917, 889), (6947, 890), (6949, 891), (6959, 892), (6961, 893), (6967, 894), (6971, 895), (6977, 896), (6983, 897)]
set_option maxRecDepth 65536 in set_option maxHeartbeats 4000000 in
private theorem seg1_ok : walkTree 6 5070 677 evs1 = some (898, []) := rfl
set_option maxRecDepth 65536 in
private def evs2 : List Ev := [(6991, 898), (6997, 899), (7001, 900), (7013, 901), (7019, 902), (7027, 903), (7039, 904), (7043, 905), (7057, 906), (7069, 907), (7079, 908), (7103, 909), (7109, 910), (7121, 911), (7127, 912), (7129, 913), (7151, 914), (7159, 915), (7177, 916), (7187, 917), (7193, 918), (7207, 919), (7211, 920), (7213, 921), (7219, 922), (7229, 923), (7237, 924), (7243, 925), (7247, 926), (7253, 927), (7283, 928), (7297, 929), (7307, 930), (7309, 931), (7321, 932), (7331, 933), (7333, 934), (7349, 935), (7351, 936), (7369, 937), (7393, 938), (7411, 939), (7417, 940), (7433, 941), (7451, 942), (7457, 943), (7459, 944), (7477, 945), (7481, 946), (7487, 947), (7489, 948), (7499, 949), (7507, 950), (7517, 951), (7523, 952), (7529, 953), (7537, 954), (7541, 955), (7547, 956), (7549, 957), (7559, 958), (7561, 959), (7573, 960), (7577, 961), (7583, 962), (7589, 963), (7591, 964), (7603, 965), (7607, 966), (7621, 967), (7639, 968), (7643, 969), (7649, 970), (7669, 971), (7673, 972), (7681, 973), (7687, 974), (7691, 975), (7699, 976), (7703, 977), (7717, 978), (7723, 979), (7727, 980), (7741, 981), (7753, 982), (7757, 983), (7759, 984), (7789, 985), (7793, 986), (7817, 987), (7823, 988), (7829, 989), (7841, 990), (7853, 991), (7867, 992), (7873, 993), (7877, 994), (7879, 995), (7883, 996), (7901, 997), (7907, 998), (7919, 999), (7927, 1000), (7933, 1001), (7937, 1002), (7949, 1003), (7951, 1004), (7963, 1005), (7993, 1006), (8009, 1007), (8011, 1008), (8017, 1009), (8039, 1010), (8053, 1011), (8059, 1012), (8069, 1013), (8081, 1014), (8087, 1015), (8089, 1016), (8093, 1017), (8101, 1018), (8111, 1019), (8117, 1020), (8123, 1021), (8147, 1022), (8161, 1023), (8167, 1024), (8171, 1025), (8179, 1026), (8191, 1027), (8209, 1028), (8219, 1029), (8221, 1030), (8231, 1031), (8233, 1032), (8237, 1033), (8243, 1034), (8263, 1035), (8269, 1036), (8273, 1037), (8287, 1038), (8291, 1039), (8293, 1040), (8297, 1041), (8311, 1042), (8317, 1043), (8329, 1044), (8353, 1045), (8363, 1046), (8369, 1047), (8377, 1048), (8387, 1049), (8389, 1050), (8419, 1051), (8423, 1052), (8429, 1053), (8431, 1054), (8443, 1055), (8447, 1056), (8461, 1057), (8467, 1058), (8501, 1059), (8513, 1060), (8521, 1061), (8527, 1062), (8537, 1063), (8539, 1064), (8543, 1065), (8563, 1066), (8573, 1067), (8581, 1068), (8597, 1069), (8599, 1070), (8609, 1071), (8623, 1072), (8627, 1073), (8629, 1074), (8641, 1075), (8647, 1076), (8663, 1077), (8669, 1078), (8677, 1079), (8681, 1080), (8689, 1081), (8693, 1082), (8699, 1083), (8707, 1084), (8713, 1085), (8719, 1086), (8731, 1087), (8737, 1088), (8741, 1089), (8747, 1090), (8753, 1091), (8761, 1092), (8779, 1093), (8783, 1094), (8803, 1095), (8807, 1096), (8819, 1097), (8821, 1098), (8831, 1099), (8837, 1100), (8839, 1101), (8849, 1102), (8861, 1103), (8863, 1104), (8867, 1105), (8887, 1106), (8893, 1107)]
set_option maxRecDepth 65536 in set_option maxHeartbeats 4000000 in
private theorem seg2_ok : walkTree 6 6990 898 evs2 = some (1108, []) := rfl
set_option maxRecDepth 65536 in
private def evs3 : List Ev := [(8923, 1108), (8929, 1109), (8933, 1110), (8941, 1111), (8951, 1112), (8963, 1113), (8969, 1114), (8971, 1115), (8999, 1116), (9001, 1117), (9007, 1118), (9011, 1119), (9013, 1120), (9029, 1121), (9041, 1122), (9043, 1123), (9049, 1124), (9059, 1125), (9067, 1126), (9091, 1127), (9103, 1128), (9109, 1129), (9127, 1130), (9133, 1131), (9137, 1132), (9151, 1133), (9157, 1134), (9161, 1135), (9173, 1136), (9181, 1137), (9187, 1138), (9199, 1139), (9203, 1140), (9209, 1141), (9221, 1142), (9227, 1143), (9239, 1144), (9241, 1145), (9257, 1146), (9277, 1147), (9281, 1148), (9283, 1149), (9293, 1150), (9311, 1151), (9319, 1152), (9323, 1153), (9337, 1154), (9341, 1155), (9343, 1156), (9349, 1157), (9371, 1158), (9377, 1159), (9391, 1160), (9397, 1161), (9403, 1162), (9413, 1163), (9419, 1164), (9421, 1165), (9431, 1166), (9433, 1167), (9437, 1168), (9439, 1169), (9461, 1170), (9463, 1171), (9467, 1172), (9473, 1173), (9479, 1174), (9491, 1175), (9497, 1176), (9511, 1177), (9521, 1178), (9533, 1179), (9539, 1180), (9547, 1181), (9551, 1182), (9587, 1183), (9601, 1184), (9613, 1185), (9619, 1186), (9623, 1187), (9629, 1188), (9631, 1189), (9643, 1190), (9649, 1191), (9661, 1192), (9677, 1193), (9679, 1194), (9689, 1195), (9697, 1196), (9719, 1197), (9721, 1198), (9733, 1199), (9739, 1200), (9743, 1201), (9749, 1202), (9767, 1203), (9769, 1204), (9781, 1205), (9787, 1206), (9791, 1207), (9803, 1208), (9811, 1209), (9817, 1210), (9829, 1211), (9833, 1212), (9839, 1213), (9851, 1214), (9857, 1215), (9859, 1216), (9871, 1217), (9883, 1218), (9887, 1219), (9901, 1220), (9907, 1221), (9923, 1222), (9929, 1223), (9931, 1224), (9941, 1225), (9949, 1226), (9967, 1227), (9973, 1228), (10007, 1229), (10009, 1230), (10037, 1231), (10039, 1232), (10061, 1233), (10067, 1234), (10069, 1235), (10079, 1236), (10091, 1237), (10093, 1238), (10099, 1239), (10103, 1240), (10111, 1241), (10133, 1242), (10139, 1243), (10141, 1244), (10151, 1245), (10159, 1246), (10163, 1247), (10169, 1248), (10177, 1249), (10181, 1250), (10193, 1251), (10211, 1252), (10223, 1253), (10243, 1254), (10247, 1255), (10253, 1256), (10259, 1257), (10267, 1258), (10271, 1259), (10273, 1260), (10289, 1261), (10301, 1262), (10303, 1263), (10313, 1264), (10321, 1265), (10331, 1266), (10333, 1267), (10337, 1268), (10343, 1269), (10357, 1270), (10369, 1271), (10391, 1272), (10399, 1273), (10427, 1274), (10429, 1275), (10433, 1276), (10453, 1277), (10457, 1278), (10459, 1279), (10463, 1280), (10477, 1281), (10487, 1282), (10499, 1283), (10501, 1284), (10513, 1285), (10529, 1286), (10531, 1287), (10559, 1288), (10567, 1289), (10589, 1290), (10597, 1291), (10601, 1292), (10607, 1293), (10613, 1294), (10627, 1295), (10631, 1296), (10639, 1297), (10651, 1298), (10657, 1299), (10663, 1300), (10667, 1301), (10687, 1302), (10691, 1303), (10709, 1304), (10711, 1305), (10723, 1306), (10729, 1307), (10733, 1308), (10739, 1309), (10753, 1310), (10771, 1311), (10781, 1312), (10789, 1313), (10799, 1314)]
set_option maxRecDepth 65536 in set_option maxHeartbeats 4000000 in
private theorem seg3_ok : walkTree 6 8910 1108 evs3 = some (1315, []) := rfl
set_option maxRecDepth 65536 in
private def evs4 : List Ev := [(10831, 1315), (10837, 1316), (10847, 1317), (10853, 1318), (10859, 1319), (10861, 1320), (10867, 1321), (10883, 1322), (10889, 1323), (10891, 1324), (10903, 1325), (10909, 1326), (10937, 1327), (10939, 1328), (10949, 1329), (10957, 1330), (10973, 1331), (10979, 1332), (10987, 1333), (10993, 1334), (11003, 1335), (11027, 1336), (11047, 1337), (11057, 1338), (11059, 1339), (11069, 1340), (11071, 1341), (11083, 1342), (11087, 1343), (11093, 1344), (11113, 1345), (11117, 1346), (11119, 1347), (11131, 1348), (11149, 1349), (11159, 1350), (11161, 1351), (11171, 1352), (11173, 1353), (11177, 1354), (11197, 1355), (11213, 1356), (11239, 1357), (11243, 1358), (11251, 1359), (11257, 1360), (11261, 1361), (11273, 1362), (11279, 1363), (11287, 1364), (11299, 1365), (11311, 1366), (11317, 1367), (11321, 1368), (11329, 1369), (11351, 1370), (11353, 1371), (11369, 1372), (11383, 1373), (11393, 1374), (11399, 1375), (11411, 1376), (11423, 1377), (11437, 1378), (11443, 1379), (11447, 1380), (11467, 1381), (11471, 1382), (11483, 1383), (11489, 1384), (11491, 1385), (11497, 1386), (11503, 1387), (11519, 1388), (11527, 1389), (11549, 1390), (11551, 1391), (11579, 1392), (11587, 1393), (11593, 1394), (11597, 1395), (11617, 1396), (11621, 1397), (11633, 1398), (11657, 1399), (11677, 1400), (11681, 1401), (11689, 1402), (11699, 1403), (11701, 1404), (11717, 1405), (11719, 1406), (11731, 1407), (11743, 1408), (11777, 1409), (11779, 1410), (11783, 1411), (11789, 1412), (11801, 1413), (11807, 1414), (11813, 1415), (11821, 1416), (11827, 1417), (11831, 1418), (11833, 1419), (11839, 1420), (11863, 1421), (11867, 1422), (11887, 1423), (11897, 1424), (11903, 1425), (11909, 1426), (11923, 1427), (11927, 1428), (11933, 1429), (11939, 1430), (11941, 1431), (11953, 1432), (11959, 1433), (11969, 1434), (11971, 1435), (11981, 1436), (11987, 1437), (12007, 1438), (12011, 1439), (12037, 1440), (12041, 1441), (12043, 1442), (12049, 1443), (12071, 1444), (12073, 1445), (12097, 1446), (12101, 1447), (12107, 1448), (12109, 1449), (12113, 1450), (12119, 1451), (12143, 1452), (12149, 1453), (12157, 1454), (12161, 1455), (12163, 1456), (12197, 1457), (12203, 1458), (12211, 1459), (12227, 1460), (12239, 1461), (12241, 1462), (12251, 1463), (12253, 1464), (12263, 1465), (12269, 1466), (12277, 1467), (12281, 1468), (12289, 1469), (12301, 1470), (12323, 1471), (12329, 1472), (12343, 1473), (12347, 1474), (12373, 1475), (12377, 1476), (12379, 1477), (12391, 1478), (12401, 1479), (12409, 1480), (12413, 1481), (12421, 1482), (12433, 1483), (12437, 1484), (12451, 1485), (12457, 1486), (12473, 1487), (12479, 1488), (12487, 1489), (12491, 1490), (12497, 1491), (12503, 1492), (12511, 1493), (12517, 1494), (12527, 1495), (12539, 1496), (12541, 1497), (12547, 1498), (12553, 1499), (12569, 1500), (12577, 1501), (12583, 1502), (12589, 1503), (12601, 1504), (12611, 1505), (12613, 1506), (12619, 1507), (12637, 1508), (12641, 1509), (12647, 1510), (12653, 1511), (12659, 1512), (12671, 1513), (12689, 1514), (12697, 1515), (12703, 1516), (12713, 1517), (12721, 1518), (12739, 1519), (12743, 1520)]
set_option maxRecDepth 65536 in set_option maxHeartbeats 4000000 in
private theorem seg4_ok : walkTree 6 10830 1315 evs4 = some (1521, []) := rfl
set_option maxRecDepth 65536 in
private def evs5 : List Ev := [(12757, 1521), (12763, 1522), (12781, 1523), (12791, 1524), (12799, 1525), (12809, 1526), (12821, 1527), (12823, 1528), (12829, 1529), (12841, 1530), (12853, 1531), (12889, 1532), (12893, 1533), (12899, 1534), (12907, 1535), (12911, 1536), (12917, 1537), (12919, 1538), (12923, 1539), (12941, 1540), (12953, 1541), (12959, 1542), (12967, 1543), (12973, 1544), (12979, 1545), (12983, 1546), (13001, 1547), (13003, 1548), (13007, 1549), (13009, 1550), (13033, 1551), (13037, 1552), (13043, 1553), (13049, 1554), (13063, 1555), (13093, 1556), (13099, 1557), (13103, 1558), (13109, 1559), (13121, 1560), (13127, 1561), (13147, 1562), (13151, 1563), (13159, 1564), (13163, 1565), (13171, 1566), (13177, 1567), (13183, 1568), (13187, 1569), (13217, 1570), (13219, 1571), (13229, 1572), (13241, 1573), (13249, 1574), (13259, 1575), (13267, 1576), (13291, 1577), (13297, 1578), (13309, 1579), (13313, 1580), (13327, 1581), (13331, 1582), (13337, 1583), (13339, 1584), (13367, 1585), (13381, 1586), (13397, 1587), (13399, 1588), (13411, 1589), (13417, 1590), (13421, 1591), (13441, 1592), (13451, 1593), (13457, 1594), (13463, 1595), (13469, 1596), (13477, 1597), (13487, 1598), (13499, 1599), (13513, 1600), (13523, 1601), (13537, 1602), (13553, 1603), (13567, 1604), (13577, 1605), (13591, 1606), (13597, 1607), (13613, 1608), (13619, 1609), (13627, 1610), (13633, 1611), (13649, 1612), (13669, 1613), (13679, 1614), (13681, 1615), (13687, 1616), (13691, 1617), (13693, 1618), (13697, 1619), (13709, 1620), (13711, 1621), (13721, 1622), (13723, 1623), (13729, 1624), (13751, 1625), (13757, 1626), (13759, 1627), (13763, 1628), (13781, 1629), (13789, 1630), (13799, 1631), (13807, 1632), (13829, 1633), (13831, 1634), (13841, 1635), (13859, 1636), (13873, 1637), (13877, 1638), (13879, 1639), (13883, 1640), (13901, 1641), (13903, 1642), (13907, 1643), (13913, 1644), (13921, 1645), (13931, 1646), (13933, 1647), (13963, 1648), (13967, 1649), (13997, 1650), (13999, 1651), (14009, 1652), (14011, 1653), (14029, 1654), (14033, 1655), (14051, 1656), (14057, 1657), (14071, 1658), (14081, 1659), (14083, 1660), (14087, 1661), (14107, 1662), (14143, 1663), (14149, 1664), (14153, 1665), (14159, 1666), (14173, 1667), (14177, 1668), (14197, 1669), (14207, 1670), (14221, 1671), (14243, 1672), (14249, 1673), (14251, 1674), (14281, 1675), (14293, 1676), (14303, 1677), (14321, 1678), (14323, 1679), (14327, 1680), (14341, 1681), (14347, 1682), (14369, 1683), (14387, 1684), (14389, 1685), (14401, 1686), (14407, 1687), (14411, 1688), (14419, 1689), (14423, 1690), (14431, 1691), (14437, 1692), (14447, 1693), (14449, 1694), (14461, 1695), (14479, 1696), (14489, 1697), (14503, 1698), (14519, 1699), (14533, 1700), (14537, 1701), (14543, 1702), (14549, 1703), (14551, 1704), (14557, 1705), (14561, 1706), (14563, 1707), (14591, 1708), (14593, 1709), (14621, 1710), (14627, 1711), (14629, 1712), (14633, 1713), (14639, 1714), (14653, 1715), (14657, 1716), (14669, 1717)]
set_option maxRecDepth 65536 in set_option maxHeartbeats 4000000 in
private theorem seg5_ok : walkTree 6 12750 1521 evs5 = some (1718, []) := rfl
set_option maxRecDepth 65536 in
private def evs6 : List Ev := [(14683, 1718), (14699, 1719), (14713, 1720), (14717, 1721), (14723, 1722), (14731, 1723), (14737, 1724), (14741, 1725), (14747, 1726), (14753, 1727), (14759, 1728), (14767, 1729), (14771, 1730), (14779, 1731), (14783, 1732), (14797, 1733), (14813, 1734), (14821, 1735), (14827, 1736), (14831, 1737), (14843, 1738), (14851, 1739), (14867, 1740), (14869, 1741), (14879, 1742), (14887, 1743), (14891, 1744), (14897, 1745), (14923, 1746), (14929, 1747), (14939, 1748), (14947, 1749), (14951, 1750), (14957, 1751), (14969, 1752), (14983, 1753), (15013, 1754), (15017, 1755), (15031, 1756), (15053, 1757), (15061, 1758), (15073, 1759), (15077, 1760), (15083, 1761), (15091, 1762), (15101, 1763), (15107, 1764), (15121, 1765), (15131, 1766), (15137, 1767), (15139, 1768), (15149, 1769), (15161, 1770), (15173, 1771), (15187, 1772), (15193, 1773), (15199, 1774), (15217, 1775), (15227, 1776), (15233, 1777), (15241, 1778), (15259, 1779), (15263, 1780), (15269, 1781), (15271, 1782), (15277, 1783), (15287, 1784), (15289, 1785), (15299, 1786), (15307, 1787), (15313, 1788), (15319, 1789), (15329, 1790), (15331, 1791), (15349, 1792), (15359, 1793), (15361, 1794), (15373, 1795), (15377, 1796), (15383, 1797), (15391, 1798), (15401, 1799), (15413, 1800), (15427, 1801), (15439, 1802), (15443, 1803), (15451, 1804), (15461, 1805), (15467, 1806), (15473, 1807), (15493, 1808), (15497, 1809), (15511, 1810), (15527, 1811), (15541, 1812), (15551, 1813), (15559, 1814), (15569, 1815), (15581, 1816), (15583, 1817), (15601, 1818), (15607, 1819), (15619, 1820), (15629, 1821), (15641, 1822), (15643, 1823), (15647, 1824), (15649, 1825), (15661, 1826), (15667, 1827), (15671, 1828), (15679, 1829), (15683, 1830), (15727, 1831), (15731, 1832), (15733, 1833), (15737, 1834), (15739, 1835), (15749, 1836), (15761, 1837), (15767, 1838), (15773, 1839), (15787, 1840), (15791, 1841), (15797, 1842), (15803, 1843), (15809, 1844), (15817, 1845), (15823, 1846), (15859, 1847), (15877, 1848), (15881, 1849), (15887, 1850), (15889, 1851), (15901, 1852), (15907, 1853), (15913, 1854), (15919, 1855), (15923, 1856), (15937, 1857), (15959, 1858), (15971, 1859), (15973, 1860), (15991, 1861), (16001, 1862), (16007, 1863), (16033, 1864), (16057, 1865), (16061, 1866), (16063, 1867), (16067, 1868), (16069, 1869), (16073, 1870), (16087, 1871), (16091, 1872), (16097, 1873), (16103, 1874), (16111, 1875), (16127, 1876), (16139, 1877), (16141, 1878), (16183, 1879), (16187, 1880), (16189, 1881), (16193, 1882), (16217, 1883), (16223, 1884), (16229, 1885), (16231, 1886), (16249, 1887), (16253, 1888), (16267, 1889), (16273, 1890), (16301, 1891), (16319, 1892), (16333, 1893), (16339, 1894), (16349, 1895), (16361, 1896), (16363, 1897), (16369, 1898), (16381, 1899), (16411, 1900), (16417, 1901), (16421, 1902), (16427, 1903), (16433, 1904), (16447, 1905), (16451, 1906), (16453, 1907), (16477, 1908), (16481, 1909), (16487, 1910), (16493, 1911), (16519, 1912), (16529, 1913), (16547, 1914), (16553, 1915), (16561, 1916), (16567, 1917), (16573, 1918)]
set_option maxRecDepth 65536 in set_option maxHeartbeats 4000000 in
private theorem seg6_ok : walkTree 6 14670 1718 evs6 = some (1919, []) := rfl
set_option maxRecDepth 65536 in
private def evs7 : List Ev := [(16603, 1919), (16607, 1920), (16619, 1921), (16631, 1922), (16633, 1923), (16649, 1924), (16651, 1925), (16657, 1926), (16661, 1927), (16673, 1928), (16691, 1929), (16693, 1930), (16699, 1931), (16703, 1932), (16729, 1933), (16741, 1934), (16747, 1935), (16759, 1936), (16763, 1937), (16787, 1938), (16811, 1939), (16823, 1940), (16829, 1941), (16831, 1942), (16843, 1943), (16871, 1944), (16879, 1945), (16883, 1946), (16889, 1947), (16901, 1948), (16903, 1949), (16921, 1950), (16927, 1951), (16931, 1952), (16937, 1953), (16943, 1954), (16963, 1955), (16979, 1956), (16981, 1957), (16987, 1958), (16993, 1959), (17011, 1960), (17021, 1961), (17027, 1962), (17029, 1963), (17033, 1964), (17041, 1965), (17047, 1966), (17053, 1967), (17077, 1968), (17093, 1969), (17099, 1970), (17107, 1971), (17117, 1972), (17123, 1973), (17137, 1974), (17159, 1975), (17167, 1976), (17183, 1977), (17189, 1978), (17191, 1979), (17203, 1980), (17207, 1981), (17209, 1982), (17231, 1983), (17239, 1984), (17257, 1985), (17291, 1986), (17293, 1987), (17299, 1988), (17317, 1989), (17321, 1990), (17327, 1991), (17333, 1992), (17341, 1993), (17351, 1994), (17359, 1995), (17377, 1996), (17383, 1997), (17387, 1998), (17389, 1999)]
set_option maxRecDepth 65536 in set_option maxHeartbeats 4000000 in
private theorem seg7_ok : walkTree 6 16590 1919 evs7 = some (2119, []) := rfl
set_option maxRecDepth 16000 in
private def evs8 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg8_ok : walkTree 8 18510 2119 evs8 = some (2879, []) := rfl
set_option maxRecDepth 65536 in
private def evs9 : List Ev := [(28393, 3088), (28403, 3089), (28493, 3098), (28499, 3099), (28513, 3100), (28541, 3103), (28559, 3106), (29017, 3154), (29021, 3155), (29059, 3159), (29101, 3162), (29123, 3163), (29129, 3164), (29131, 3165), (29147, 3167), (29179, 3171), (29209, 3175), (29231, 3177), (29269, 3180), (29287, 3181), (29311, 3184), (29327, 3185), (29383, 3190), (29387, 3191), (29389, 3192), (29443, 3199), (29483, 3202), (29527, 3204), (29531, 3205), (29537, 3206), (29567, 3207), (29569, 3208), (29573, 3209), (29587, 3211), (29629, 3214), (29633, 3215), (29663, 3217), (29669, 3218), (29671, 3219), (29717, 3221), (29723, 3222), (29753, 3224), (29761, 3226), (29789, 3227), (29803, 3228), (29819, 3229), (29833, 3230), (29867, 3234), (29879, 3236), (29881, 3237), (29917, 3238), (29921, 3239), (29927, 3240), (29947, 3241), (29959, 3242), (29983, 3243), (29989, 3244), (30011, 3245), (30013, 3246), (30047, 3248), (30059, 3249), (30071, 3250), (30089, 3251), (30091, 3252), (30097, 3253), (30103, 3254), (30113, 3256), (30133, 3258), (30161, 3261), (30211, 3267), (30293, 3274), (30319, 3277), (30427, 3285), (30449, 3287), (30467, 3288), (30469, 3289), (30491, 3290), (30493, 3291), (30497, 3292), (30509, 3293), (30517, 3294), (30553, 3297), (30577, 3300), (30593, 3301), (30631, 3302), (30637, 3303), (30643, 3304), (30649, 3305), (30671, 3307), (30677, 3308), (30707, 3312), (30713, 3313), (30727, 3314), (30757, 3315), (30773, 3317), (30803, 3319), (30809, 3320), (30817, 3321), (30829, 3322), (30841, 3324), (30851, 3325), (30859, 3327), (30869, 3328), (30881, 3330), (30893, 3331), (30911, 3332), (30931, 3333), (30971, 3337), (30977, 3338), (31013, 3340), (31019, 3341), (31033, 3342), (31039, 3343), (31063, 3345), (31079, 3347), (31081, 3348), (31123, 3351), (31181, 3358), (31193, 3361), (31219, 3362), (31249, 3367), (31253, 3368), (31267, 3370), (31327, 3376), (31333, 3377), (31469, 3385), (31477, 3386), (31489, 3388), (31511, 3389), (31583, 3398), (31607, 3400), (31657, 3404), (31667, 3406), (31687, 3407), (31699, 3408), (31721, 3409), (31723, 3410), (31727, 3411), (31799, 3418), (31817, 3419), (31847, 3420), (31849, 3421), (31859, 3422), (31873, 3423), (31907, 3426), (31973, 3429), (32003, 3432), (32059, 3438), (32069, 3440), (32077, 3441), (32083, 3442), (32099, 3444), (32141, 3447), (32467, 3483)]
set_option maxRecDepth 65536 in set_option maxHeartbeats 4000000 in
private theorem seg9_ok : walkTree 8 26190 2879 evs9 = some (3627, []) := rfl
set_option maxRecDepth 16000 in
private def evs10 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg10_ok : walkTree 8 33870 3627 evs10 = some (4346, []) := rfl
set_option maxRecDepth 16000 in
private def evs11 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg11_ok : walkTree 8 41550 4346 evs11 = some (5061, []) := rfl
set_option maxRecDepth 16000 in
private def evs12 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg12_ok : walkTree 8 49230 5061 evs12 = some (5770, []) := rfl
set_option maxRecDepth 16000 in
private def evs13 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg13_ok : walkTree 8 56910 5770 evs13 = some (6458, []) := rfl
set_option maxRecDepth 16000 in
private def evs14 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg14_ok : walkTree 8 64590 6458 evs14 = some (7153, []) := rfl
set_option maxRecDepth 16000 in
private def evs15 : List Ev := [(74903, 7387), (75149, 7403), (75169, 7406), (75181, 7407), (75217, 7411), (75503, 7435), (76213, 7500), (76487, 7523), (76753, 7545), (76871, 7556), (76913, 7560), (76949, 7563), (76961, 7564), (76991, 7566), (77017, 7568), (77029, 7570), (77081, 7574), (77291, 7594), (79693, 7807), (79697, 7808), (79829, 7818)]
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg15_ok : walkTree 8 72270 7153 evs15 = some (7831, []) := rfl
set_option maxRecDepth 65536 in
private def evs16 : List Ev := [(80051, 7839), (80141, 7844), (80147, 7845), (80471, 7875), (80489, 7877), (80491, 7878), (80513, 7879), (80557, 7882), (80599, 7884), (80669, 7892), (80671, 7893), (80681, 7895), (80749, 7902), (80923, 7919), (81559, 7977), (81611, 7980), (81817, 8000), (81847, 8002), (81901, 8007), (82009, 8019), (82457, 8057), (82463, 8058), (82471, 8060), (82483, 8061), (82493, 8063), (82963, 8103), (82981, 8104), (83003, 8106), (83009, 8107), (83047, 8109), (83059, 8110), (83089, 8114), (83177, 8119), (83203, 8120), (83219, 8122), (83257, 8128), (83389, 8138), (83537, 8152), (83557, 8153), (83561, 8154), (83621, 8161), (83689, 8166), (84047, 8192), (84053, 8193), (84163, 8203), (84247, 8213), (84629, 8245), (84697, 8252), (84859, 8266), (85429, 8314), (85513, 8321), (85577, 8327), (85819, 8348), (85931, 8358), (86083, 8368), (86209, 8381), (86239, 8382), (86693, 8425), (86813, 8434), (86837, 8435), (86843, 8436), (86851, 8437), (86857, 8438), (86861, 8439), (86923, 8441), (86927, 8442), (86929, 8443), (86951, 8445), (86993, 8449), (87011, 8450), (87037, 8452), (87049, 8454), (87071, 8455), (87083, 8456), (87103, 8457), (87107, 8458), (87119, 8459), (87179, 8464), (87181, 8465), (87253, 8471), (87257, 8472), (87277, 8473), (87359, 8481), (87403, 8483), (87473, 8489), (87481, 8490), (87557, 8500), (87629, 8507)]
set_option maxRecDepth 65536 in set_option maxHeartbeats 4000000 in
private theorem seg16_ok : walkTree 8 79950 7831 evs16 = some (8508, []) := rfl
set_option maxRecDepth 16000 in
private def evs17 : List Ev := [(87793, 8524), (87869, 8530), (87881, 8532), (88117, 8551), (88129, 8552), (88169, 8553), (88177, 8554)]
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg17_ok : walkTree 8 87630 8508 evs17 = some (9188, []) := rfl
set_option maxRecDepth 16000 in
private def evs18 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg18_ok : walkTree 8 95310 9188 evs18 = some (9853, []) := rfl
set_option maxRecDepth 16000 in
private def evs19 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg19_ok : walkTree 8 102990 9853 evs19 = some (10507, []) := rfl
set_option maxRecDepth 16000 in
private def evs20 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg20_ok : walkTree 8 110670 10507 evs20 = some (11160, []) := rfl
set_option maxRecDepth 16000 in
private def evs21 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg21_ok : walkTree 8 118350 11160 evs21 = some (11823, []) := rfl
set_option maxRecDepth 65536 in
private def evs22 : List Ev := [(191519, 17286), (193573, 17460), (202613, 18191), (202859, 18212), (204797, 18366), (204871, 18371), (206467, 18508), (206887, 18536), (207953, 18629), (208931, 18712), (214483, 19168), (217271, 19384), (217411, 19400), (217909, 19437), (218107, 19451), (218461, 19479), (218531, 19485), (218719, 19502), (219767, 19593), (221171, 19707), (221173, 19708), (221203, 19711), (221209, 19712), (221399, 19725), (221411, 19727), (221413, 19728), (221453, 19730), (221471, 19732), (221509, 19736), (221539, 19738), (221653, 19746), (221723, 19755), (221989, 19774), (222043, 19781), (222127, 19788), (222247, 19797), (222361, 19808), (222367, 19809), (222493, 19816), (222499, 19817), (222527, 19819), (222553, 19821), (222587, 19823), (222601, 19824), (222619, 19826), (222647, 19828), (222659, 19829), (222773, 19834), (222787, 19836), (222913, 19847), (223063, 19864)]
set_option maxRecDepth 65536 in set_option maxHeartbeats 4000000 in
private theorem seg22_ok : walkTree 12 126030 11823 evs22 = some (21961, []) := rfl
set_option maxRecDepth 16000 in
private def evs23 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg23_ok : walkTree 12 248910 21961 evs23 = some (31650, []) := rfl
set_option maxRecDepth 16000 in
private def evs24 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg24_ok : walkTree 12 371790 31650 evs24 = some (41121, []) := rfl
set_option maxRecDepth 16000 in
private def evs25 : List Ev := [(518699, 42957), (525253, 43461), (527843, 43664), (540041, 44572), (545827, 45005), (546587, 45061), (550447, 45354), (550577, 45364), (550679, 45374), (551269, 45420), (551297, 45422), (551461, 45433), (551483, 45434), (552029, 45478), (552379, 45503), (552491, 45510), (552527, 45514), (552649, 45520), (552677, 45522), (552703, 45523), (552707, 45524), (552751, 45528), (553051, 45550), (553073, 45553), (553139, 45559), (553249, 45568), (553463, 45582), (553681, 45602), (554087, 45632), (554117, 45634), (554573, 45665), (554639, 45670), (555251, 45719)]
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg25_ok : walkTree 12 494670 41121 evs25 = some (50438, []) := rfl
set_option maxRecDepth 16000 in
private def evs26 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg26_ok : walkTree 12 617550 50438 evs26 = some (59561, []) := rfl
set_option maxRecDepth 16000 in
private def evs27 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg27_ok : walkTree 12 740430 59561 evs27 = some (68594, []) := rfl
set_option maxRecDepth 16000 in
private def evs28 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg28_ok : walkTree 12 863310 68594 evs28 = some (77508, []) := rfl
set_option maxRecDepth 16000 in
private def evs29 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg29_ok : walkTree 12 986190 77508 evs29 = some (86385, []) := rfl
set_option maxRecDepth 16000 in
private def evs30 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg30_ok : walkTree 12 1109070 86385 evs30 = some (95197, []) := rfl
set_option maxRecDepth 16000 in
private def evs31 : List Ev := [(1332077, 102290)]
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg31_ok : walkTree 12 1231950 95197 evs31 = some (103889, []) := rfl
set_option maxRecDepth 16000 in
private def evs32 : List Ev := [(1361707, 104380), (1381187, 105771), (1394021, 106670), (1394089, 106675), (1406033, 107527)]
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg32_ok : walkTree 12 1354830 103889 evs32 = some (112580, []) := rfl
set_option maxRecDepth 16000 in
private def evs33 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg33_ok : walkTree 12 1477710 112580 evs33 = some (121167, []) := rfl
set_option maxRecDepth 16000 in
private def evs34 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg34_ok : walkTree 12 1600590 121167 evs34 = some (129753, []) := rfl
set_option maxRecDepth 16000 in
private def evs35 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg35_ok : walkTree 12 1723470 129753 evs35 = some (138288, []) := rfl
set_option maxRecDepth 16000 in
private def evs36 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg36_ok : walkTree 12 1846350 138288 evs36 = some (146812, []) := rfl
set_option maxRecDepth 16000 in
private def evs37 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg37_ok : walkTree 12 1969230 146812 evs37 = some (155276, []) := rfl
set_option maxRecDepth 16000 in
private def evs38 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg38_ok : walkTree 12 2092110 155276 evs38 = some (163687, []) := rfl
set_option maxRecDepth 16000 in
private def evs39 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg39_ok : walkTree 12 2214990 163687 evs39 = some (172070, []) := rfl
set_option maxRecDepth 16000 in
private def evs40 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg40_ok : walkTree 12 2337870 172070 evs40 = some (180425, []) := rfl
set_option maxRecDepth 16000 in
private def evs41 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg41_ok : walkTree 12 2460750 180425 evs41 = some (188774, []) := rfl
set_option maxRecDepth 16000 in
private def evs42 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg42_ok : walkTree 12 2583630 188774 evs42 = some (197086, []) := rfl
set_option maxRecDepth 16000 in
private def evs43 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg43_ok : walkTree 12 2706510 197086 evs43 = some (205369, []) := rfl
set_option maxRecDepth 16000 in
private def evs44 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg44_ok : walkTree 12 2829390 205369 evs44 = some (213610, []) := rfl
set_option maxRecDepth 16000 in
private def evs45 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg45_ok : walkTree 12 2952270 213610 evs45 = some (221823, []) := rfl
set_option maxRecDepth 16000 in
private def evs46 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg46_ok : walkTree 12 3075150 221823 evs46 = some (230073, []) := rfl
set_option maxRecDepth 16000 in
private def evs47 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg47_ok : walkTree 12 3198030 230073 evs47 = some (238290, []) := rfl
set_option maxRecDepth 16000 in
private def evs48 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg48_ok : walkTree 12 3320910 238290 evs48 = some (246493, []) := rfl
set_option maxRecDepth 16000 in
private def evs49 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg49_ok : walkTree 12 3443790 246493 evs49 = some (254519, []) := rfl
set_option maxRecDepth 16000 in
private def evs50 : List Ev := [(3651281, 260144), (3660367, 260736), (3660413, 260740), (3660607, 260752)]
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg50_ok : walkTree 12 3566670 254519 evs50 = some (262688, []) := rfl
set_option maxRecDepth 16000 in
private def evs51 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg51_ok : walkTree 12 3689550 262688 evs51 = some (270809, []) := rfl
set_option maxRecDepth 16000 in
private def evs52 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg52_ok : walkTree 12 3812430 270809 evs52 = some (278933, []) := rfl
set_option maxRecDepth 16000 in
private def evs53 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg53_ok : walkTree 12 3935310 278933 evs53 = some (287018, []) := rfl
set_option maxRecDepth 16000 in
private def evs54 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg54_ok : walkTree 12 4058190 287018 evs54 = some (295055, []) := rfl
set_option maxRecDepth 16000 in
private def evs55 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg55_ok : walkTree 12 4181070 295055 evs55 = some (303099, []) := rfl
set_option maxRecDepth 16000 in
private def evs56 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg56_ok : walkTree 12 4303950 303099 evs56 = some (311111, []) := rfl
set_option maxRecDepth 16000 in
private def evs57 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg57_ok : walkTree 12 4426830 311111 evs57 = some (319145, []) := rfl
set_option maxRecDepth 16000 in
private def evs58 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg58_ok : walkTree 12 4549710 319145 evs58 = some (327156, []) := rfl
set_option maxRecDepth 16000 in
private def evs59 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg59_ok : walkTree 12 4672590 327156 evs59 = some (335136, []) := rfl
set_option maxRecDepth 16000 in
private def evs60 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg60_ok : walkTree 12 4795470 335136 evs60 = some (343160, []) := rfl
set_option maxRecDepth 16000 in
private def evs61 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg61_ok : walkTree 12 4918350 343160 evs61 = some (351164, []) := rfl
set_option maxRecDepth 16000 in
private def evs62 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg62_ok : walkTree 12 5041230 351164 evs62 = some (359105, []) := rfl
set_option maxRecDepth 16000 in
private def evs63 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg63_ok : walkTree 12 5164110 359105 evs63 = some (367040, []) := rfl
set_option maxRecDepth 16000 in
private def evs64 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg64_ok : walkTree 12 5286990 367040 evs64 = some (374986, []) := rfl
set_option maxRecDepth 16000 in
private def evs65 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg65_ok : walkTree 12 5409870 374986 evs65 = some (382869, []) := rfl
set_option maxRecDepth 16000 in
private def evs66 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg66_ok : walkTree 12 5532750 382869 evs66 = some (390751, []) := rfl
set_option maxRecDepth 16000 in
private def evs67 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg67_ok : walkTree 12 5655630 390751 evs67 = some (398627, []) := rfl
set_option maxRecDepth 16000 in
private def evs68 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg68_ok : walkTree 12 5778510 398627 evs68 = some (406518, []) := rfl
set_option maxRecDepth 16000 in
private def evs69 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg69_ok : walkTree 12 5901390 406518 evs69 = some (414429, []) := rfl
set_option maxRecDepth 16000 in
private def evs70 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg70_ok : walkTree 12 6024270 414429 evs70 = some (422257, []) := rfl
set_option maxRecDepth 16000 in
private def evs71 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg71_ok : walkTree 12 6147150 422257 evs71 = some (430116, []) := rfl
set_option maxRecDepth 16000 in
private def evs72 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg72_ok : walkTree 12 6270030 430116 evs72 = some (437943, []) := rfl
set_option maxRecDepth 16000 in
private def evs73 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg73_ok : walkTree 12 6392910 437943 evs73 = some (445766, []) := rfl
set_option maxRecDepth 16000 in
private def evs74 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg74_ok : walkTree 12 6515790 445766 evs74 = some (453621, []) := rfl
set_option maxRecDepth 16000 in
private def evs75 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg75_ok : walkTree 12 6638670 453621 evs75 = some (461468, []) := rfl
set_option maxRecDepth 16000 in
private def evs76 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg76_ok : walkTree 12 6761550 461468 evs76 = some (469298, []) := rfl
set_option maxRecDepth 16000 in
private def evs77 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg77_ok : walkTree 12 6884430 469298 evs77 = some (477105, []) := rfl
set_option maxRecDepth 16000 in
private def evs78 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg78_ok : walkTree 12 7007310 477105 evs78 = some (484912, []) := rfl
set_option maxRecDepth 16000 in
private def evs79 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg79_ok : walkTree 12 7130190 484912 evs79 = some (492681, []) := rfl
set_option maxRecDepth 16000 in
private def evs80 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg80_ok : walkTree 12 7253070 492681 evs80 = some (500458, []) := rfl
set_option maxRecDepth 16000 in
private def evs81 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg81_ok : walkTree 12 7375950 500458 evs81 = some (508185, []) := rfl
set_option maxRecDepth 16000 in
private def evs82 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg82_ok : walkTree 12 7498830 508185 evs82 = some (515934, []) := rfl
set_option maxRecDepth 16000 in
private def evs83 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg83_ok : walkTree 12 7621710 515934 evs83 = some (523695, []) := rfl
set_option maxRecDepth 16000 in
private def evs84 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg84_ok : walkTree 12 7744590 523695 evs84 = some (531437, []) := rfl
set_option maxRecDepth 16000 in
private def evs85 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg85_ok : walkTree 12 7867470 531437 evs85 = some (539182, []) := rfl
set_option maxRecDepth 16000 in
private def evs86 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg86_ok : walkTree 12 7990350 539182 evs86 = some (546847, []) := rfl
set_option maxRecDepth 16000 in
private def evs87 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg87_ok : walkTree 12 8113230 546847 evs87 = some (554604, []) := rfl
set_option maxRecDepth 16000 in
private def evs88 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg88_ok : walkTree 12 8236110 554604 evs88 = some (562328, []) := rfl
set_option maxRecDepth 16000 in
private def evs89 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg89_ok : walkTree 12 8358990 562328 evs89 = some (569978, []) := rfl
set_option maxRecDepth 16000 in
private def evs90 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg90_ok : walkTree 12 8481870 569978 evs90 = some (577742, []) := rfl
set_option maxRecDepth 16000 in
private def evs91 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg91_ok : walkTree 12 8604750 577742 evs91 = some (585472, []) := rfl
set_option maxRecDepth 16000 in
private def evs92 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg92_ok : walkTree 12 8727630 585472 evs92 = some (593144, []) := rfl
set_option maxRecDepth 16000 in
private def evs93 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg93_ok : walkTree 12 8850510 593144 evs93 = some (600796, []) := rfl
set_option maxRecDepth 16000 in
private def evs94 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg94_ok : walkTree 12 8973390 600796 evs94 = some (608445, []) := rfl
set_option maxRecDepth 16000 in
private def evs95 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg95_ok : walkTree 12 9096270 608445 evs95 = some (616104, []) := rfl
set_option maxRecDepth 16000 in
private def evs96 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg96_ok : walkTree 12 9219150 616104 evs96 = some (623774, []) := rfl
set_option maxRecDepth 16000 in
private def evs97 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg97_ok : walkTree 12 9342030 623774 evs97 = some (631402, []) := rfl
set_option maxRecDepth 16000 in
private def evs98 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg98_ok : walkTree 12 9464910 631402 evs98 = some (639101, []) := rfl
set_option maxRecDepth 16000 in
private def evs99 : List Ev := []
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg99_ok : walkTree 12 9587790 639101 evs99 = some (646715, []) := rfl
set_option maxRecDepth 16000 in
private def evs100 : List Ev := [(9721721, 647385)]
set_option maxRecDepth 16000 in set_option maxHeartbeats 4000000 in
private theorem seg100_ok : walkTree 12 9710670 646715 evs100 = some (654364, []) := rfl

private def segEvsList : List (List Ev) := [initEvs, evs0, evs1, evs2, evs3, evs4, evs5, evs6, evs7, evs8, evs9, evs10, evs11, evs12, evs13, evs14, evs15, evs16, evs17, evs18, evs19, evs20, evs21, evs22, evs23, evs24, evs25, evs26, evs27, evs28, evs29, evs30, evs31, evs32, evs33, evs34, evs35, evs36, evs37, evs38, evs39, evs40, evs41, evs42, evs43, evs44, evs45, evs46, evs47, evs48, evs49, evs50, evs51, evs52, evs53, evs54, evs55, evs56, evs57, evs58, evs59, evs60, evs61, evs62, evs63, evs64, evs65, evs66, evs67, evs68, evs69, evs70, evs71, evs72, evs73, evs74, evs75, evs76, evs77, evs78, evs79, evs80, evs81, evs82, evs83, evs84, evs85, evs86, evs87, evs88, evs89, evs90, evs91, evs92, evs93, evs94, evs95, evs96, evs97, evs98, evs99, evs100]

private theorem all_seg_evs_hold : ∀ L ∈ segEvsList, ∀ ev ∈ L, EvHolds ev := by
  have hpi0 : Nat.primeCounting' 3150 = 446 := init_pi_ok
  have hev_init : ∀ ev ∈ initEvs, EvHolds ev := init_evs_ok
  have ⟨hpi1, hev0⟩ := walkTree_sound 6 3150 446 677 evs0 (by decide) (by omega) (by omega) hpi0 seg0_ok
  have ⟨hpi2, hev1⟩ := walkTree_sound 6 5070 677 898 evs1 (by decide) (by omega) (by omega) hpi1 seg1_ok
  have ⟨hpi3, hev2⟩ := walkTree_sound 6 6990 898 1108 evs2 (by decide) (by omega) (by omega) hpi2 seg2_ok
  have ⟨hpi4, hev3⟩ := walkTree_sound 6 8910 1108 1315 evs3 (by decide) (by omega) (by omega) hpi3 seg3_ok
  have ⟨hpi5, hev4⟩ := walkTree_sound 6 10830 1315 1521 evs4 (by decide) (by omega) (by omega) hpi4 seg4_ok
  have ⟨hpi6, hev5⟩ := walkTree_sound 6 12750 1521 1718 evs5 (by decide) (by omega) (by omega) hpi5 seg5_ok
  have ⟨hpi7, hev6⟩ := walkTree_sound 6 14670 1718 1919 evs6 (by decide) (by omega) (by omega) hpi6 seg6_ok
  have ⟨hpi8, hev7⟩ := walkTree_sound 6 16590 1919 2119 evs7 (by decide) (by omega) (by omega) hpi7 seg7_ok
  have ⟨hpi9, hev8⟩ := walkTree_sound 8 18510 2119 2879 evs8 (by decide) (by omega) (by omega) hpi8 seg8_ok
  have ⟨hpi10, hev9⟩ := walkTree_sound 8 26190 2879 3627 evs9 (by decide) (by omega) (by omega) hpi9 seg9_ok
  have ⟨hpi11, hev10⟩ := walkTree_sound 8 33870 3627 4346 evs10 (by decide) (by omega) (by omega) hpi10 seg10_ok
  have ⟨hpi12, hev11⟩ := walkTree_sound 8 41550 4346 5061 evs11 (by decide) (by omega) (by omega) hpi11 seg11_ok
  have ⟨hpi13, hev12⟩ := walkTree_sound 8 49230 5061 5770 evs12 (by decide) (by omega) (by omega) hpi12 seg12_ok
  have ⟨hpi14, hev13⟩ := walkTree_sound 8 56910 5770 6458 evs13 (by decide) (by omega) (by omega) hpi13 seg13_ok
  have ⟨hpi15, hev14⟩ := walkTree_sound 8 64590 6458 7153 evs14 (by decide) (by omega) (by omega) hpi14 seg14_ok
  have ⟨hpi16, hev15⟩ := walkTree_sound 8 72270 7153 7831 evs15 (by decide) (by omega) (by omega) hpi15 seg15_ok
  have ⟨hpi17, hev16⟩ := walkTree_sound 8 79950 7831 8508 evs16 (by decide) (by omega) (by omega) hpi16 seg16_ok
  have ⟨hpi18, hev17⟩ := walkTree_sound 8 87630 8508 9188 evs17 (by decide) (by omega) (by omega) hpi17 seg17_ok
  have ⟨hpi19, hev18⟩ := walkTree_sound 8 95310 9188 9853 evs18 (by decide) (by omega) (by omega) hpi18 seg18_ok
  have ⟨hpi20, hev19⟩ := walkTree_sound 8 102990 9853 10507 evs19 (by decide) (by omega) (by omega) hpi19 seg19_ok
  have ⟨hpi21, hev20⟩ := walkTree_sound 8 110670 10507 11160 evs20 (by decide) (by omega) (by omega) hpi20 seg20_ok
  have ⟨hpi22, hev21⟩ := walkTree_sound 8 118350 11160 11823 evs21 (by decide) (by omega) (by omega) hpi21 seg21_ok
  have ⟨hpi23, hev22⟩ := walkTree_sound 12 126030 11823 21961 evs22 (by decide) (by omega) (by omega) hpi22 seg22_ok
  have ⟨hpi24, hev23⟩ := walkTree_sound 12 248910 21961 31650 evs23 (by decide) (by omega) (by omega) hpi23 seg23_ok
  have ⟨hpi25, hev24⟩ := walkTree_sound 12 371790 31650 41121 evs24 (by decide) (by omega) (by omega) hpi24 seg24_ok
  have ⟨hpi26, hev25⟩ := walkTree_sound 12 494670 41121 50438 evs25 (by decide) (by omega) (by omega) hpi25 seg25_ok
  have ⟨hpi27, hev26⟩ := walkTree_sound 12 617550 50438 59561 evs26 (by decide) (by omega) (by omega) hpi26 seg26_ok
  have ⟨hpi28, hev27⟩ := walkTree_sound 12 740430 59561 68594 evs27 (by decide) (by omega) (by omega) hpi27 seg27_ok
  have ⟨hpi29, hev28⟩ := walkTree_sound 12 863310 68594 77508 evs28 (by decide) (by omega) (by omega) hpi28 seg28_ok
  have ⟨hpi30, hev29⟩ := walkTree_sound 12 986190 77508 86385 evs29 (by decide) (by omega) (by omega) hpi29 seg29_ok
  have ⟨hpi31, hev30⟩ := walkTree_sound 12 1109070 86385 95197 evs30 (by decide) (by omega) (by omega) hpi30 seg30_ok
  have ⟨hpi32, hev31⟩ := walkTree_sound 12 1231950 95197 103889 evs31 (by decide) (by omega) (by omega) hpi31 seg31_ok
  have ⟨hpi33, hev32⟩ := walkTree_sound 12 1354830 103889 112580 evs32 (by decide) (by omega) (by omega) hpi32 seg32_ok
  have ⟨hpi34, hev33⟩ := walkTree_sound 12 1477710 112580 121167 evs33 (by decide) (by omega) (by omega) hpi33 seg33_ok
  have ⟨hpi35, hev34⟩ := walkTree_sound 12 1600590 121167 129753 evs34 (by decide) (by omega) (by omega) hpi34 seg34_ok
  have ⟨hpi36, hev35⟩ := walkTree_sound 12 1723470 129753 138288 evs35 (by decide) (by omega) (by omega) hpi35 seg35_ok
  have ⟨hpi37, hev36⟩ := walkTree_sound 12 1846350 138288 146812 evs36 (by decide) (by omega) (by omega) hpi36 seg36_ok
  have ⟨hpi38, hev37⟩ := walkTree_sound 12 1969230 146812 155276 evs37 (by decide) (by omega) (by omega) hpi37 seg37_ok
  have ⟨hpi39, hev38⟩ := walkTree_sound 12 2092110 155276 163687 evs38 (by decide) (by omega) (by omega) hpi38 seg38_ok
  have ⟨hpi40, hev39⟩ := walkTree_sound 12 2214990 163687 172070 evs39 (by decide) (by omega) (by omega) hpi39 seg39_ok
  have ⟨hpi41, hev40⟩ := walkTree_sound 12 2337870 172070 180425 evs40 (by decide) (by omega) (by omega) hpi40 seg40_ok
  have ⟨hpi42, hev41⟩ := walkTree_sound 12 2460750 180425 188774 evs41 (by decide) (by omega) (by omega) hpi41 seg41_ok
  have ⟨hpi43, hev42⟩ := walkTree_sound 12 2583630 188774 197086 evs42 (by decide) (by omega) (by omega) hpi42 seg42_ok
  have ⟨hpi44, hev43⟩ := walkTree_sound 12 2706510 197086 205369 evs43 (by decide) (by omega) (by omega) hpi43 seg43_ok
  have ⟨hpi45, hev44⟩ := walkTree_sound 12 2829390 205369 213610 evs44 (by decide) (by omega) (by omega) hpi44 seg44_ok
  have ⟨hpi46, hev45⟩ := walkTree_sound 12 2952270 213610 221823 evs45 (by decide) (by omega) (by omega) hpi45 seg45_ok
  have ⟨hpi47, hev46⟩ := walkTree_sound 12 3075150 221823 230073 evs46 (by decide) (by omega) (by omega) hpi46 seg46_ok
  have ⟨hpi48, hev47⟩ := walkTree_sound 12 3198030 230073 238290 evs47 (by decide) (by omega) (by omega) hpi47 seg47_ok
  have ⟨hpi49, hev48⟩ := walkTree_sound 12 3320910 238290 246493 evs48 (by decide) (by omega) (by omega) hpi48 seg48_ok
  have ⟨hpi50, hev49⟩ := walkTree_sound 12 3443790 246493 254519 evs49 (by decide) (by omega) (by omega) hpi49 seg49_ok
  have ⟨hpi51, hev50⟩ := walkTree_sound 12 3566670 254519 262688 evs50 (by decide) (by omega) (by omega) hpi50 seg50_ok
  have ⟨hpi52, hev51⟩ := walkTree_sound 12 3689550 262688 270809 evs51 (by decide) (by omega) (by omega) hpi51 seg51_ok
  have ⟨hpi53, hev52⟩ := walkTree_sound 12 3812430 270809 278933 evs52 (by decide) (by omega) (by omega) hpi52 seg52_ok
  have ⟨hpi54, hev53⟩ := walkTree_sound 12 3935310 278933 287018 evs53 (by decide) (by omega) (by omega) hpi53 seg53_ok
  have ⟨hpi55, hev54⟩ := walkTree_sound 12 4058190 287018 295055 evs54 (by decide) (by omega) (by omega) hpi54 seg54_ok
  have ⟨hpi56, hev55⟩ := walkTree_sound 12 4181070 295055 303099 evs55 (by decide) (by omega) (by omega) hpi55 seg55_ok
  have ⟨hpi57, hev56⟩ := walkTree_sound 12 4303950 303099 311111 evs56 (by decide) (by omega) (by omega) hpi56 seg56_ok
  have ⟨hpi58, hev57⟩ := walkTree_sound 12 4426830 311111 319145 evs57 (by decide) (by omega) (by omega) hpi57 seg57_ok
  have ⟨hpi59, hev58⟩ := walkTree_sound 12 4549710 319145 327156 evs58 (by decide) (by omega) (by omega) hpi58 seg58_ok
  have ⟨hpi60, hev59⟩ := walkTree_sound 12 4672590 327156 335136 evs59 (by decide) (by omega) (by omega) hpi59 seg59_ok
  have ⟨hpi61, hev60⟩ := walkTree_sound 12 4795470 335136 343160 evs60 (by decide) (by omega) (by omega) hpi60 seg60_ok
  have ⟨hpi62, hev61⟩ := walkTree_sound 12 4918350 343160 351164 evs61 (by decide) (by omega) (by omega) hpi61 seg61_ok
  have ⟨hpi63, hev62⟩ := walkTree_sound 12 5041230 351164 359105 evs62 (by decide) (by omega) (by omega) hpi62 seg62_ok
  have ⟨hpi64, hev63⟩ := walkTree_sound 12 5164110 359105 367040 evs63 (by decide) (by omega) (by omega) hpi63 seg63_ok
  have ⟨hpi65, hev64⟩ := walkTree_sound 12 5286990 367040 374986 evs64 (by decide) (by omega) (by omega) hpi64 seg64_ok
  have ⟨hpi66, hev65⟩ := walkTree_sound 12 5409870 374986 382869 evs65 (by decide) (by omega) (by omega) hpi65 seg65_ok
  have ⟨hpi67, hev66⟩ := walkTree_sound 12 5532750 382869 390751 evs66 (by decide) (by omega) (by omega) hpi66 seg66_ok
  have ⟨hpi68, hev67⟩ := walkTree_sound 12 5655630 390751 398627 evs67 (by decide) (by omega) (by omega) hpi67 seg67_ok
  have ⟨hpi69, hev68⟩ := walkTree_sound 12 5778510 398627 406518 evs68 (by decide) (by omega) (by omega) hpi68 seg68_ok
  have ⟨hpi70, hev69⟩ := walkTree_sound 12 5901390 406518 414429 evs69 (by decide) (by omega) (by omega) hpi69 seg69_ok
  have ⟨hpi71, hev70⟩ := walkTree_sound 12 6024270 414429 422257 evs70 (by decide) (by omega) (by omega) hpi70 seg70_ok
  have ⟨hpi72, hev71⟩ := walkTree_sound 12 6147150 422257 430116 evs71 (by decide) (by omega) (by omega) hpi71 seg71_ok
  have ⟨hpi73, hev72⟩ := walkTree_sound 12 6270030 430116 437943 evs72 (by decide) (by omega) (by omega) hpi72 seg72_ok
  have ⟨hpi74, hev73⟩ := walkTree_sound 12 6392910 437943 445766 evs73 (by decide) (by omega) (by omega) hpi73 seg73_ok
  have ⟨hpi75, hev74⟩ := walkTree_sound 12 6515790 445766 453621 evs74 (by decide) (by omega) (by omega) hpi74 seg74_ok
  have ⟨hpi76, hev75⟩ := walkTree_sound 12 6638670 453621 461468 evs75 (by decide) (by omega) (by omega) hpi75 seg75_ok
  have ⟨hpi77, hev76⟩ := walkTree_sound 12 6761550 461468 469298 evs76 (by decide) (by omega) (by omega) hpi76 seg76_ok
  have ⟨hpi78, hev77⟩ := walkTree_sound 12 6884430 469298 477105 evs77 (by decide) (by omega) (by omega) hpi77 seg77_ok
  have ⟨hpi79, hev78⟩ := walkTree_sound 12 7007310 477105 484912 evs78 (by decide) (by omega) (by omega) hpi78 seg78_ok
  have ⟨hpi80, hev79⟩ := walkTree_sound 12 7130190 484912 492681 evs79 (by decide) (by omega) (by omega) hpi79 seg79_ok
  have ⟨hpi81, hev80⟩ := walkTree_sound 12 7253070 492681 500458 evs80 (by decide) (by omega) (by omega) hpi80 seg80_ok
  have ⟨hpi82, hev81⟩ := walkTree_sound 12 7375950 500458 508185 evs81 (by decide) (by omega) (by omega) hpi81 seg81_ok
  have ⟨hpi83, hev82⟩ := walkTree_sound 12 7498830 508185 515934 evs82 (by decide) (by omega) (by omega) hpi82 seg82_ok
  have ⟨hpi84, hev83⟩ := walkTree_sound 12 7621710 515934 523695 evs83 (by decide) (by omega) (by omega) hpi83 seg83_ok
  have ⟨hpi85, hev84⟩ := walkTree_sound 12 7744590 523695 531437 evs84 (by decide) (by omega) (by omega) hpi84 seg84_ok
  have ⟨hpi86, hev85⟩ := walkTree_sound 12 7867470 531437 539182 evs85 (by decide) (by omega) (by omega) hpi85 seg85_ok
  have ⟨hpi87, hev86⟩ := walkTree_sound 12 7990350 539182 546847 evs86 (by decide) (by omega) (by omega) hpi86 seg86_ok
  have ⟨hpi88, hev87⟩ := walkTree_sound 12 8113230 546847 554604 evs87 (by decide) (by omega) (by omega) hpi87 seg87_ok
  have ⟨hpi89, hev88⟩ := walkTree_sound 12 8236110 554604 562328 evs88 (by decide) (by omega) (by omega) hpi88 seg88_ok
  have ⟨hpi90, hev89⟩ := walkTree_sound 12 8358990 562328 569978 evs89 (by decide) (by omega) (by omega) hpi89 seg89_ok
  have ⟨hpi91, hev90⟩ := walkTree_sound 12 8481870 569978 577742 evs90 (by decide) (by omega) (by omega) hpi90 seg90_ok
  have ⟨hpi92, hev91⟩ := walkTree_sound 12 8604750 577742 585472 evs91 (by decide) (by omega) (by omega) hpi91 seg91_ok
  have ⟨hpi93, hev92⟩ := walkTree_sound 12 8727630 585472 593144 evs92 (by decide) (by omega) (by omega) hpi92 seg92_ok
  have ⟨hpi94, hev93⟩ := walkTree_sound 12 8850510 593144 600796 evs93 (by decide) (by omega) (by omega) hpi93 seg93_ok
  have ⟨hpi95, hev94⟩ := walkTree_sound 12 8973390 600796 608445 evs94 (by decide) (by omega) (by omega) hpi94 seg94_ok
  have ⟨hpi96, hev95⟩ := walkTree_sound 12 9096270 608445 616104 evs95 (by decide) (by omega) (by omega) hpi95 seg95_ok
  have ⟨hpi97, hev96⟩ := walkTree_sound 12 9219150 616104 623774 evs96 (by decide) (by omega) (by omega) hpi96 seg96_ok
  have ⟨hpi98, hev97⟩ := walkTree_sound 12 9342030 623774 631402 evs97 (by decide) (by omega) (by omega) hpi97 seg97_ok
  have ⟨hpi99, hev98⟩ := walkTree_sound 12 9464910 631402 639101 evs98 (by decide) (by omega) (by omega) hpi98 seg98_ok
  have ⟨hpi100, hev99⟩ := walkTree_sound 12 9587790 639101 646715 evs99 (by decide) (by omega) (by omega) hpi99 seg99_ok
  have ⟨hpi101, hev100⟩ := walkTree_sound 12 9710670 646715 654364 evs100 (by decide) (by omega) (by omega) hpi100 seg100_ok
  rintro L hL ev hev
  simp only [segEvsList, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hev_init ev hev
  · exact hev0 ev hev
  · exact hev1 ev hev
  · exact hev2 ev hev
  · exact hev3 ev hev
  · exact hev4 ev hev
  · exact hev5 ev hev
  · exact hev6 ev hev
  · exact hev7 ev hev
  · exact hev8 ev hev
  · exact hev9 ev hev
  · exact hev10 ev hev
  · exact hev11 ev hev
  · exact hev12 ev hev
  · exact hev13 ev hev
  · exact hev14 ev hev
  · exact hev15 ev hev
  · exact hev16 ev hev
  · exact hev17 ev hev
  · exact hev18 ev hev
  · exact hev19 ev hev
  · exact hev20 ev hev
  · exact hev21 ev hev
  · exact hev22 ev hev
  · exact hev23 ev hev
  · exact hev24 ev hev
  · exact hev25 ev hev
  · exact hev26 ev hev
  · exact hev27 ev hev
  · exact hev28 ev hev
  · exact hev29 ev hev
  · exact hev30 ev hev
  · exact hev31 ev hev
  · exact hev32 ev hev
  · exact hev33 ev hev
  · exact hev34 ev hev
  · exact hev35 ev hev
  · exact hev36 ev hev
  · exact hev37 ev hev
  · exact hev38 ev hev
  · exact hev39 ev hev
  · exact hev40 ev hev
  · exact hev41 ev hev
  · exact hev42 ev hev
  · exact hev43 ev hev
  · exact hev44 ev hev
  · exact hev45 ev hev
  · exact hev46 ev hev
  · exact hev47 ev hev
  · exact hev48 ev hev
  · exact hev49 ev hev
  · exact hev50 ev hev
  · exact hev51 ev hev
  · exact hev52 ev hev
  · exact hev53 ev hev
  · exact hev54 ev hev
  · exact hev55 ev hev
  · exact hev56 ev hev
  · exact hev57 ev hev
  · exact hev58 ev hev
  · exact hev59 ev hev
  · exact hev60 ev hev
  · exact hev61 ev hev
  · exact hev62 ev hev
  · exact hev63 ev hev
  · exact hev64 ev hev
  · exact hev65 ev hev
  · exact hev66 ev hev
  · exact hev67 ev hev
  · exact hev68 ev hev
  · exact hev69 ev hev
  · exact hev70 ev hev
  · exact hev71 ev hev
  · exact hev72 ev hev
  · exact hev73 ev hev
  · exact hev74 ev hev
  · exact hev75 ev hev
  · exact hev76 ev hev
  · exact hev77 ev hev
  · exact hev78 ev hev
  · exact hev79 ev hev
  · exact hev80 ev hev
  · exact hev81 ev hev
  · exact hev82 ev hev
  · exact hev83 ev hev
  · exact hev84 ev hev
  · exact hev85 ev hev
  · exact hev86 ev hev
  · exact hev87 ev hev
  · exact hev88 ev hev
  · exact hev89 ev hev
  · exact hev90 ev hev
  · exact hev91 ev hev
  · exact hev92 ev hev
  · exact hev93 ev hev
  · exact hev94 ev hev
  · exact hev95 ev hev
  · exact hev96 ev hev
  · exact hev97 ev hev
  · exact hev98 ev hev
  · exact hev99 ev hev
  · exact hev100 ev hev

private inductive EvTree
  | leaf : EvTree
  | node : Ev → EvTree → EvTree → EvTree

private def EvTree.mem (e : Ev) : EvTree → Bool
  | .leaf => false
  | .node v l r =>
    if e == v then true
    else if e.1 < v.1 then l.mem e
    else r.mem e

private def EvTree.toListAcc : EvTree → List Ev → List Ev
  | .leaf, acc => acc
  | .node v l r, acc => l.toListAcc (v :: r.toListAcc acc)

private theorem toListAcc_mem {t : EvTree} {acc : List Ev} {e : Ev} :
    e ∈ t.toListAcc acc ↔ (e ∈ t.toListAcc [] ∨ e ∈ acc) := by
  induction t generalizing acc with
  | leaf => simp [EvTree.toListAcc]
  | node v l r ihl ihr =>
    simp only [EvTree.toListAcc]
    rw [ihl, ihl (acc := v :: r.toListAcc []), List.mem_cons, List.mem_cons, ihr]
    tauto

private theorem EvTree.mem_toList_of_mem {t : EvTree} {e : Ev} (h : t.mem e = true) :
    e ∈ t.toListAcc [] := by
  induction t with
  | leaf => simp [EvTree.mem] at h
  | node v l r ihl ihr =>
    unfold EvTree.mem at h
    by_cases heq : e = v
    · subst heq
      simp only [EvTree.toListAcc]
      rw [toListAcc_mem]
      right; exact List.mem_cons_self
    · have hbf : (e == v) = false := beq_false_of_ne heq
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
      split_ifs at h with hlt
      · simp only [EvTree.toListAcc]
        rw [toListAcc_mem]
        left; exact ihl h
      · simp only [EvTree.toListAcc]
        rw [toListAcc_mem]
        right; exact List.mem_cons_of_mem v (toListAcc_mem.mpr (Or.inl (ihr h)))

set_option maxRecDepth 32000 in
private def evTree : EvTree := (.node (10313, 1264) (.node (5417, 714) (.node (3079, 439) (.node (1997, 301) (.node (431, 82) (.node (163, 37) (.node (67, 18) (.node (29, 9) (.node (13, 5) (.node (7, 3) (.node (5, 2) (.node (3, 1) .leaf .leaf) .leaf) (.node (11, 4) .leaf .leaf)) (.node (19, 7) (.node (17, 6) .leaf .leaf) (.node (23, 8) .leaf .leaf))) (.node (47, 14) (.node (41, 12) (.node (37, 11) (.node (31, 10) .leaf .leaf) .leaf) (.node (43, 13) .leaf .leaf)) (.node (59, 16) (.node (53, 15) .leaf .leaf) (.node (61, 17) .leaf .leaf)))) (.node (109, 28) (.node (89, 23) (.node (79, 21) (.node (73, 20) (.node (71, 19) .leaf .leaf) .leaf) (.node (83, 22) .leaf .leaf)) (.node (103, 26) (.node (101, 25) .leaf .leaf) (.node (107, 27) .leaf .leaf))) (.node (139, 33) (.node (127, 30) (.node (113, 29) .leaf .leaf) (.node (131, 31) .leaf .leaf)) (.node (151, 35) (.node (149, 34) .leaf .leaf) (.node (157, 36) .leaf .leaf))))) (.node (277, 58) (.node (233, 50) (.node (197, 44) (.node (181, 41) (.node (179, 40) (.node (167, 38) .leaf .leaf) .leaf) (.node (193, 43) .leaf .leaf)) (.node (223, 47) (.node (199, 45) .leaf .leaf) (.node (227, 48) .leaf .leaf))) (.node (257, 54) (.node (241, 52) (.node (239, 51) .leaf .leaf) (.node (251, 53) .leaf .leaf)) (.node (269, 56) (.node (263, 55) .leaf .leaf) (.node (271, 57) .leaf .leaf)))) (.node (353, 70) (.node (311, 63) (.node (293, 61) (.node (283, 60) (.node (281, 59) .leaf .leaf) .leaf) (.node (307, 62) .leaf .leaf)) (.node (317, 65) (.node (313, 64) .leaf .leaf) (.node (331, 66) .leaf .leaf))) (.node (383, 75) (.node (373, 73) (.node (359, 71) .leaf .leaf) (.node (379, 74) .leaf .leaf)) (.node (419, 80) (.node (389, 76) .leaf .leaf) (.node (421, 81) .leaf .leaf)))))) (.node (883, 152) (.node (619, 113) (.node (503, 95) (.node (463, 89) (.node (449, 86) (.node (443, 85) (.node (439, 84) .leaf .leaf) .leaf) (.node (461, 88) .leaf .leaf)) (.node (487, 92) (.node (467, 90) .leaf .leaf) (.node (499, 94) .leaf .leaf))) (.node (563, 102) (.node (523, 98) (.node (521, 97) (.node (509, 96) .leaf .leaf) .leaf) (.node (541, 99) .leaf .leaf)) (.node (613, 111) (.node (601, 109) .leaf .leaf) (.node (617, 112) .leaf .leaf)))) (.node (743, 131) (.node (661, 120) (.node (653, 118) (.node (647, 117) (.node (643, 116) .leaf .leaf) .leaf) (.node (659, 119) .leaf .leaf)) (.node (683, 123) (.node (673, 121) .leaf .leaf) (.node (739, 130) .leaf .leaf))) (.node (829, 144) (.node (787, 137) (.node (757, 133) .leaf .leaf) (.node (821, 141) .leaf .leaf)) (.node (863, 149) (.node (859, 148) .leaf .leaf) (.node (881, 151) .leaf .leaf))))) (.node (1303, 212) (.node (1097, 183) (.node (1019, 170) (.node (953, 161) (.node (941, 159) (.node (887, 153) .leaf .leaf) .leaf) (.node (997, 167) .leaf .leaf)) (.node (1063, 178) (.node (1051, 176) .leaf .leaf) (.node (1069, 179) .leaf .leaf))) (.node (1163, 191) (.node (1109, 185) (.node (1103, 184) .leaf .leaf) (.node (1129, 188) .leaf .leaf)) (.node (1297, 210) (.node (1231, 201) .leaf .leaf) (.node (1301, 211) .leaf .leaf)))) (.node (1619, 255) (.node (1493, 237) (.node (1327, 216) (.node (1321, 215) (.node (1307, 213) .leaf .leaf) .leaf) (.node (1471, 232) .leaf .leaf)) (.node (1601, 251) (.node (1549, 243) .leaf .leaf) (.node (1613, 254) .leaf .leaf))) (.node (1831, 281) (.node (1627, 257) (.node (1621, 256) .leaf .leaf) (.node (1759, 273) .leaf .leaf)) (.node (1979, 298) (.node (1931, 293) .leaf .leaf) (.node (1993, 300) .leaf .leaf))))))) (.node (2539, 370) (.node (2269, 336) (.node (2129, 319) (.node (2063, 310) (.node (2027, 306) (.node (2011, 304) (.node (2003, 303) (.node (1999, 302) .leaf .leaf) .leaf) (.node (2017, 305) .leaf .leaf)) (.node (2039, 308) (.node (2029, 307) .leaf .leaf) (.node (2053, 309) .leaf .leaf))) (.node (2089, 315) (.node (2083, 313) (.node (2081, 312) (.node (2069, 311) .leaf .leaf) .leaf) (.node (2087, 314) .leaf .leaf)) (.node (2111, 317) (.node (2099, 316) .leaf .leaf) (.node (2113, 318) .leaf .leaf)))) (.node (2207, 328) (.node (2153, 324) (.node (2141, 322) (.node (2137, 321) (.node (2131, 320) .leaf .leaf) .leaf) (.node (2143, 323) .leaf .leaf)) (.node (2179, 326) (.node (2161, 325) .leaf .leaf) (.node (2203, 327) .leaf .leaf))) (.node (2239, 332) (.node (2221, 330) (.node (2213, 329) .leaf .leaf) (.node (2237, 331) .leaf .leaf)) (.node (2251, 334) (.node (2243, 333) .leaf .leaf) (.node (2267, 335) .leaf .leaf))))) (.node (2383, 353) (.node (2339, 345) (.node (2297, 341) (.node (2287, 339) (.node (2281, 338) (.node (2273, 337) .leaf .leaf) .leaf) (.node (2293, 340) .leaf .leaf)) (.node (2311, 343) (.node (2309, 342) .leaf .leaf) (.node (2333, 344) .leaf .leaf))) (.node (2357, 349) (.node (2347, 347) (.node (2341, 346) .leaf .leaf) (.node (2351, 348) .leaf .leaf)) (.node (2377, 351) (.node (2371, 350) .leaf .leaf) (.node (2381, 352) .leaf .leaf)))) (.node (2447, 362) (.node (2417, 358) (.node (2399, 356) (.node (2393, 355) (.node (2389, 354) .leaf .leaf) .leaf) (.node (2411, 357) .leaf .leaf)) (.node (2437, 360) (.node (2423, 359) .leaf .leaf) (.node (2441, 361) .leaf .leaf))) (.node (2477, 366) (.node (2467, 364) (.node (2459, 363) .leaf .leaf) (.node (2473, 365) .leaf .leaf)) (.node (2521, 368) (.node (2503, 367) .leaf .leaf) (.node (2531, 369) .leaf .leaf)))))) (.node (2791, 405) (.node (2683, 388) (.node (2617, 379) (.node (2579, 375) (.node (2551, 373) (.node (2549, 372) (.node (2543, 371) .leaf .leaf) .leaf) (.node (2557, 374) .leaf .leaf)) (.node (2593, 377) (.node (2591, 376) .leaf .leaf) (.node (2609, 378) .leaf .leaf))) (.node (2659, 384) (.node (2647, 382) (.node (2633, 381) (.node (2621, 380) .leaf .leaf) .leaf) (.node (2657, 383) .leaf .leaf)) (.node (2671, 386) (.node (2663, 385) .leaf .leaf) (.node (2677, 387) .leaf .leaf)))) (.node (2729, 397) (.node (2707, 393) (.node (2693, 391) (.node (2689, 390) (.node (2687, 389) .leaf .leaf) .leaf) (.node (2699, 392) .leaf .leaf)) (.node (2713, 395) (.node (2711, 394) .leaf .leaf) (.node (2719, 396) .leaf .leaf))) (.node (2753, 401) (.node (2741, 399) (.node (2731, 398) .leaf .leaf) (.node (2749, 400) .leaf .leaf)) (.node (2777, 403) (.node (2767, 402) .leaf .leaf) (.node (2789, 404) .leaf .leaf))))) (.node (2927, 422) (.node (2857, 414) (.node (2833, 410) (.node (2803, 408) (.node (2801, 407) (.node (2797, 406) .leaf .leaf) .leaf) (.node (2819, 409) .leaf .leaf)) (.node (2843, 412) (.node (2837, 411) .leaf .leaf) (.node (2851, 413) .leaf .leaf))) (.node (2897, 418) (.node (2879, 416) (.node (2861, 415) .leaf .leaf) (.node (2887, 417) .leaf .leaf)) (.node (2909, 420) (.node (2903, 419) .leaf .leaf) (.node (2917, 421) .leaf .leaf)))) (.node (3011, 431) (.node (2969, 427) (.node (2957, 425) (.node (2953, 424) (.node (2939, 423) .leaf .leaf) .leaf) (.node (2963, 426) .leaf .leaf)) (.node (2999, 429) (.node (2971, 428) .leaf .leaf) (.node (3001, 430) .leaf .leaf))) (.node (3041, 435) (.node (3023, 433) (.node (3019, 432) .leaf .leaf) (.node (3037, 434) .leaf .leaf)) (.node (3061, 437) (.node (3049, 436) .leaf .leaf) (.node (3067, 438) .leaf .leaf)))))))) (.node (4219, 577) (.node (3637, 508) (.node (3371, 474) (.node (3251, 457) (.node (3169, 448) (.node (3121, 444) (.node (3109, 442) (.node (3089, 441) (.node (3083, 440) .leaf .leaf) .leaf) (.node (3119, 443) .leaf .leaf)) (.node (3163, 446) (.node (3137, 445) .leaf .leaf) (.node (3167, 447) .leaf .leaf))) (.node (3209, 453) (.node (3191, 451) (.node (3187, 450) (.node (3181, 449) .leaf .leaf) .leaf) (.node (3203, 452) .leaf .leaf)) (.node (3221, 455) (.node (3217, 454) .leaf .leaf) (.node (3229, 456) .leaf .leaf)))) (.node (3319, 466) (.node (3299, 462) (.node (3259, 460) (.node (3257, 459) (.node (3253, 458) .leaf .leaf) .leaf) (.node (3271, 461) .leaf .leaf)) (.node (3307, 464) (.node (3301, 463) .leaf .leaf) (.node (3313, 465) .leaf .leaf))) (.node (3343, 470) (.node (3329, 468) (.node (3323, 467) .leaf .leaf) (.node (3331, 469) .leaf .leaf)) (.node (3359, 472) (.node (3347, 471) .leaf .leaf) (.node (3361, 473) .leaf .leaf))))) (.node (3527, 491) (.node (3461, 483) (.node (3413, 479) (.node (3391, 477) (.node (3389, 476) (.node (3373, 475) .leaf .leaf) .leaf) (.node (3407, 478) .leaf .leaf)) (.node (3449, 481) (.node (3433, 480) .leaf .leaf) (.node (3457, 482) .leaf .leaf))) (.node (3491, 487) (.node (3467, 485) (.node (3463, 484) .leaf .leaf) (.node (3469, 486) .leaf .leaf)) (.node (3511, 489) (.node (3499, 488) .leaf .leaf) (.node (3517, 490) .leaf .leaf)))) (.node (3581, 500) (.node (3547, 496) (.node (3539, 494) (.node (3533, 493) (.node (3529, 492) .leaf .leaf) .leaf) (.node (3541, 495) .leaf .leaf)) (.node (3559, 498) (.node (3557, 497) .leaf .leaf) (.node (3571, 499) .leaf .leaf))) (.node (3613, 504) (.node (3593, 502) (.node (3583, 501) .leaf .leaf) (.node (3607, 503) .leaf .leaf)) (.node (3623, 506) (.node (3617, 505) .leaf .leaf) (.node (3631, 507) .leaf .leaf)))))) (.node (3923, 543) (.node (3793, 526) (.node (3709, 517) (.node (3677, 513) (.node (3671, 511) (.node (3659, 510) (.node (3643, 509) .leaf .leaf) .leaf) (.node (3673, 512) .leaf .leaf)) (.node (3697, 515) (.node (3691, 514) .leaf .leaf) (.node (3701, 516) .leaf .leaf))) (.node (3761, 522) (.node (3733, 520) (.node (3727, 519) (.node (3719, 518) .leaf .leaf) .leaf) (.node (3739, 521) .leaf .leaf)) (.node (3769, 524) (.node (3767, 523) .leaf .leaf) (.node (3779, 525) .leaf .leaf)))) (.node (3863, 535) (.node (3833, 531) (.node (3821, 529) (.node (3803, 528) (.node (3797, 527) .leaf .leaf) .leaf) (.node (3823, 530) .leaf .leaf)) (.node (3851, 533) (.node (3847, 532) .leaf .leaf) (.node (3853, 534) .leaf .leaf))) (.node (3907, 539) (.node (3881, 537) (.node (3877, 536) .leaf .leaf) (.node (3889, 538) .leaf .leaf)) (.node (3917, 541) (.node (3911, 540) .leaf .leaf) (.node (3919, 542) .leaf .leaf))))) (.node (4073, 560) (.node (4007, 552) (.node (3967, 548) (.node (3943, 546) (.node (3931, 545) (.node (3929, 544) .leaf .leaf) .leaf) (.node (3947, 547) .leaf .leaf)) (.node (4001, 550) (.node (3989, 549) .leaf .leaf) (.node (4003, 551) .leaf .leaf))) (.node (4027, 556) (.node (4019, 554) (.node (4013, 553) .leaf .leaf) (.node (4021, 555) .leaf .leaf)) (.node (4051, 558) (.node (4049, 557) .leaf .leaf) (.node (4057, 559) .leaf .leaf)))) (.node (4139, 569) (.node (4111, 565) (.node (4093, 563) (.node (4091, 562) (.node (4079, 561) .leaf .leaf) .leaf) (.node (4099, 564) .leaf .leaf)) (.node (4129, 567) (.node (4127, 566) .leaf .leaf) (.node (4133, 568) .leaf .leaf))) (.node (4177, 573) (.node (4157, 571) (.node (4153, 570) .leaf .leaf) (.node (4159, 572) .leaf .leaf)) (.node (4211, 575) (.node (4201, 574) .leaf .leaf) (.node (4217, 576) .leaf .leaf))))))) (.node (4801, 646) (.node (4517, 612) (.node (4363, 595) (.node (4273, 586) (.node (4253, 582) (.node (4241, 580) (.node (4231, 579) (.node (4229, 578) .leaf .leaf) .leaf) (.node (4243, 581) .leaf .leaf)) (.node (4261, 584) (.node (4259, 583) .leaf .leaf) (.node (4271, 585) .leaf .leaf))) (.node (4337, 591) (.node (4297, 589) (.node (4289, 588) (.node (4283, 587) .leaf .leaf) .leaf) (.node (4327, 590) .leaf .leaf)) (.node (4349, 593) (.node (4339, 592) .leaf .leaf) (.node (4357, 594) .leaf .leaf)))) (.node (4451, 604) (.node (4421, 600) (.node (4397, 598) (.node (4391, 597) (.node (4373, 596) .leaf .leaf) .leaf) (.node (4409, 599) .leaf .leaf)) (.node (4441, 602) (.node (4423, 601) .leaf .leaf) (.node (4447, 603) .leaf .leaf))) (.node (4483, 608) (.node (4463, 606) (.node (4457, 605) .leaf .leaf) (.node (4481, 607) .leaf .leaf)) (.node (4507, 610) (.node (4493, 609) .leaf .leaf) (.node (4513, 611) .leaf .leaf))))) (.node (4657, 629) (.node (4597, 621) (.node (4561, 617) (.node (4547, 615) (.node (4523, 614) (.node (4519, 613) .leaf .leaf) .leaf) (.node (4549, 616) .leaf .leaf)) (.node (4583, 619) (.node (4567, 618) .leaf .leaf) (.node (4591, 620) .leaf .leaf))) (.node (4639, 625) (.node (4621, 623) (.node (4603, 622) .leaf .leaf) (.node (4637, 624) .leaf .leaf)) (.node (4649, 627) (.node (4643, 626) .leaf .leaf) (.node (4651, 628) .leaf .leaf)))) (.node (4733, 638) (.node (4703, 634) (.node (4679, 632) (.node (4673, 631) (.node (4663, 630) .leaf .leaf) .leaf) (.node (4691, 633) .leaf .leaf)) (.node (4723, 636) (.node (4721, 635) .leaf .leaf) (.node (4729, 637) .leaf .leaf))) (.node (4787, 642) (.node (4759, 640) (.node (4751, 639) .leaf .leaf) (.node (4783, 641) .leaf .leaf)) (.node (4793, 644) (.node (4789, 643) .leaf .leaf) (.node (4799, 645) .leaf .leaf)))))) (.node (5099, 680) (.node (4967, 663) (.node (4909, 655) (.node (4871, 651) (.node (4831, 649) (.node (4817, 648) (.node (4813, 647) .leaf .leaf) .leaf) (.node (4861, 650) .leaf .leaf)) (.node (4889, 653) (.node (4877, 652) .leaf .leaf) (.node (4903, 654) .leaf .leaf))) (.node (4937, 659) (.node (4931, 657) (.node (4919, 656) .leaf .leaf) (.node (4933, 658) .leaf .leaf)) (.node (4951, 661) (.node (4943, 660) .leaf .leaf) (.node (4957, 662) .leaf .leaf)))) (.node (5021, 672) (.node (4999, 668) (.node (4987, 666) (.node (4973, 665) (.node (4969, 664) .leaf .leaf) .leaf) (.node (4993, 667) .leaf .leaf)) (.node (5009, 670) (.node (5003, 669) .leaf .leaf) (.node (5011, 671) .leaf .leaf))) (.node (5059, 676) (.node (5039, 674) (.node (5023, 673) .leaf .leaf) (.node (5051, 675) .leaf .leaf)) (.node (5081, 678) (.node (5077, 677) .leaf .leaf) (.node (5087, 679) .leaf .leaf))))) (.node (5261, 697) (.node (5179, 689) (.node (5147, 685) (.node (5113, 683) (.node (5107, 682) (.node (5101, 681) .leaf .leaf) .leaf) (.node (5119, 684) .leaf .leaf)) (.node (5167, 687) (.node (5153, 686) .leaf .leaf) (.node (5171, 688) .leaf .leaf))) (.node (5227, 693) (.node (5197, 691) (.node (5189, 690) .leaf .leaf) (.node (5209, 692) .leaf .leaf)) (.node (5233, 695) (.node (5231, 694) .leaf .leaf) (.node (5237, 696) .leaf .leaf)))) (.node (5347, 706) (.node (5303, 702) (.node (5281, 700) (.node (5279, 699) (.node (5273, 698) .leaf .leaf) .leaf) (.node (5297, 701) .leaf .leaf)) (.node (5323, 704) (.node (5309, 703) .leaf .leaf) (.node (5333, 705) .leaf .leaf))) (.node (5393, 710) (.node (5381, 708) (.node (5351, 707) .leaf .leaf) (.node (5387, 709) .leaf .leaf)) (.node (5407, 712) (.node (5399, 711) .leaf .leaf) (.node (5413, 713) .leaf .leaf))))))))) (.node (7829, 989) (.node (6599, 852) (.node (6007, 783) (.node (5693, 749) (.node (5557, 732) (.node (5479, 723) (.node (5443, 719) (.node (5437, 717) (.node (5431, 716) (.node (5419, 715) .leaf .leaf) .leaf) (.node (5441, 718) .leaf .leaf)) (.node (5471, 721) (.node (5449, 720) .leaf .leaf) (.node (5477, 722) .leaf .leaf))) (.node (5519, 728) (.node (5503, 726) (.node (5501, 725) (.node (5483, 724) .leaf .leaf) .leaf) (.node (5507, 727) .leaf .leaf)) (.node (5527, 730) (.node (5521, 729) .leaf .leaf) (.node (5531, 731) .leaf .leaf)))) (.node (5647, 741) (.node (5591, 737) (.node (5573, 735) (.node (5569, 734) (.node (5563, 733) .leaf .leaf) .leaf) (.node (5581, 736) .leaf .leaf)) (.node (5639, 739) (.node (5623, 738) .leaf .leaf) (.node (5641, 740) .leaf .leaf))) (.node (5659, 745) (.node (5653, 743) (.node (5651, 742) .leaf .leaf) (.node (5657, 744) .leaf .leaf)) (.node (5683, 747) (.node (5669, 746) .leaf .leaf) (.node (5689, 748) .leaf .leaf))))) (.node (5843, 766) (.node (5783, 758) (.node (5741, 754) (.node (5717, 752) (.node (5711, 751) (.node (5701, 750) .leaf .leaf) .leaf) (.node (5737, 753) .leaf .leaf)) (.node (5749, 756) (.node (5743, 755) .leaf .leaf) (.node (5779, 757) .leaf .leaf))) (.node (5813, 762) (.node (5801, 760) (.node (5791, 759) .leaf .leaf) (.node (5807, 761) .leaf .leaf)) (.node (5827, 764) (.node (5821, 763) .leaf .leaf) (.node (5839, 765) .leaf .leaf)))) (.node (5897, 775) (.node (5867, 771) (.node (5857, 769) (.node (5851, 768) (.node (5849, 767) .leaf .leaf) .leaf) (.node (5861, 770) .leaf .leaf)) (.node (5879, 773) (.node (5869, 772) .leaf .leaf) (.node (5881, 774) .leaf .leaf))) (.node (5939, 779) (.node (5923, 777) (.node (5903, 776) .leaf .leaf) (.node (5927, 778) .leaf .leaf)) (.node (5981, 781) (.node (5953, 780) .leaf .leaf) (.node (5987, 782) .leaf .leaf)))))) (.node (6299, 818) (.node (6151, 801) (.node (6079, 792) (.node (6047, 788) (.node (6037, 786) (.node (6029, 785) (.node (6011, 784) .leaf .leaf) .leaf) (.node (6043, 787) .leaf .leaf)) (.node (6067, 790) (.node (6053, 789) .leaf .leaf) (.node (6073, 791) .leaf .leaf))) (.node (6121, 797) (.node (6101, 795) (.node (6091, 794) (.node (6089, 793) .leaf .leaf) .leaf) (.node (6113, 796) .leaf .leaf)) (.node (6133, 799) (.node (6131, 798) .leaf .leaf) (.node (6143, 800) .leaf .leaf)))) (.node (6229, 810) (.node (6203, 806) (.node (6197, 804) (.node (6173, 803) (.node (6163, 802) .leaf .leaf) .leaf) (.node (6199, 805) .leaf .leaf)) (.node (6217, 808) (.node (6211, 807) .leaf .leaf) (.node (6221, 809) .leaf .leaf))) (.node (6269, 814) (.node (6257, 812) (.node (6247, 811) .leaf .leaf) (.node (6263, 813) .leaf .leaf)) (.node (6277, 816) (.node (6271, 815) .leaf .leaf) (.node (6287, 817) .leaf .leaf))))) (.node (6427, 835) (.node (6359, 827) (.node (6329, 823) (.node (6317, 821) (.node (6311, 820) (.node (6301, 819) .leaf .leaf) .leaf) (.node (6323, 822) .leaf .leaf)) (.node (6343, 825) (.node (6337, 824) .leaf .leaf) (.node (6353, 826) .leaf .leaf))) (.node (6379, 831) (.node (6367, 829) (.node (6361, 828) .leaf .leaf) (.node (6373, 830) .leaf .leaf)) (.node (6397, 833) (.node (6389, 832) .leaf .leaf) (.node (6421, 834) .leaf .leaf)))) (.node (6547, 844) (.node (6481, 840) (.node (6469, 838) (.node (6451, 837) (.node (6449, 836) .leaf .leaf) .leaf) (.node (6473, 839) .leaf .leaf)) (.node (6521, 842) (.node (6491, 841) .leaf .leaf) (.node (6529, 843) .leaf .leaf))) (.node (6569, 848) (.node (6553, 846) (.node (6551, 845) .leaf .leaf) (.node (6563, 847) .leaf .leaf)) (.node (6577, 850) (.node (6571, 849) .leaf .leaf) (.node (6581, 851) .leaf .leaf))))))) (.node (7213, 921) (.node (6907, 887) (.node (6763, 870) (.node (6689, 861) (.node (6659, 857) (.node (6637, 855) (.node (6619, 854) (.node (6607, 853) .leaf .leaf) .leaf) (.node (6653, 856) .leaf .leaf)) (.node (6673, 859) (.node (6661, 858) .leaf .leaf) (.node (6679, 860) .leaf .leaf))) (.node (6719, 866) (.node (6703, 864) (.node (6701, 863) (.node (6691, 862) .leaf .leaf) .leaf) (.node (6709, 865) .leaf .leaf)) (.node (6737, 868) (.node (6733, 867) .leaf .leaf) (.node (6761, 869) .leaf .leaf)))) (.node (6833, 879) (.node (6803, 875) (.node (6791, 873) (.node (6781, 872) (.node (6779, 871) .leaf .leaf) .leaf) (.node (6793, 874) .leaf .leaf)) (.node (6827, 877) (.node (6823, 876) .leaf .leaf) (.node (6829, 878) .leaf .leaf))) (.node (6869, 883) (.node (6857, 881) (.node (6841, 880) .leaf .leaf) (.node (6863, 882) .leaf .leaf)) (.node (6883, 885) (.node (6871, 884) .leaf .leaf) (.node (6899, 886) .leaf .leaf))))) (.node (7039, 904) (.node (6977, 896) (.node (6959, 892) (.node (6947, 890) (.node (6917, 889) (.node (6911, 888) .leaf .leaf) .leaf) (.node (6949, 891) .leaf .leaf)) (.node (6967, 894) (.node (6961, 893) .leaf .leaf) (.node (6971, 895) .leaf .leaf))) (.node (7001, 900) (.node (6991, 898) (.node (6983, 897) .leaf .leaf) (.node (6997, 899) .leaf .leaf)) (.node (7019, 902) (.node (7013, 901) .leaf .leaf) (.node (7027, 903) .leaf .leaf)))) (.node (7129, 913) (.node (7103, 909) (.node (7069, 907) (.node (7057, 906) (.node (7043, 905) .leaf .leaf) .leaf) (.node (7079, 908) .leaf .leaf)) (.node (7121, 911) (.node (7109, 910) .leaf .leaf) (.node (7127, 912) .leaf .leaf))) (.node (7187, 917) (.node (7159, 915) (.node (7151, 914) .leaf .leaf) (.node (7177, 916) .leaf .leaf)) (.node (7207, 919) (.node (7193, 918) .leaf .leaf) (.node (7211, 920) .leaf .leaf)))))) (.node (7541, 955) (.node (7393, 938) (.node (7307, 930) (.node (7247, 926) (.node (7237, 924) (.node (7229, 923) (.node (7219, 922) .leaf .leaf) .leaf) (.node (7243, 925) .leaf .leaf)) (.node (7283, 928) (.node (7253, 927) .leaf .leaf) (.node (7297, 929) .leaf .leaf))) (.node (7333, 934) (.node (7321, 932) (.node (7309, 931) .leaf .leaf) (.node (7331, 933) .leaf .leaf)) (.node (7351, 936) (.node (7349, 935) .leaf .leaf) (.node (7369, 937) .leaf .leaf)))) (.node (7487, 947) (.node (7457, 943) (.node (7433, 941) (.node (7417, 940) (.node (7411, 939) .leaf .leaf) .leaf) (.node (7451, 942) .leaf .leaf)) (.node (7477, 945) (.node (7459, 944) .leaf .leaf) (.node (7481, 946) .leaf .leaf))) (.node (7517, 951) (.node (7499, 949) (.node (7489, 948) .leaf .leaf) (.node (7507, 950) .leaf .leaf)) (.node (7529, 953) (.node (7523, 952) .leaf .leaf) (.node (7537, 954) .leaf .leaf))))) (.node (7673, 972) (.node (7591, 964) (.node (7573, 960) (.node (7559, 958) (.node (7549, 957) (.node (7547, 956) .leaf .leaf) .leaf) (.node (7561, 959) .leaf .leaf)) (.node (7583, 962) (.node (7577, 961) .leaf .leaf) (.node (7589, 963) .leaf .leaf))) (.node (7639, 968) (.node (7607, 966) (.node (7603, 965) .leaf .leaf) (.node (7621, 967) .leaf .leaf)) (.node (7649, 970) (.node (7643, 969) .leaf .leaf) (.node (7669, 971) .leaf .leaf)))) (.node (7741, 981) (.node (7703, 977) (.node (7691, 975) (.node (7687, 974) (.node (7681, 973) .leaf .leaf) .leaf) (.node (7699, 976) .leaf .leaf)) (.node (7723, 979) (.node (7717, 978) .leaf .leaf) (.node (7727, 980) .leaf .leaf))) (.node (7789, 985) (.node (7757, 983) (.node (7753, 982) .leaf .leaf) (.node (7759, 984) .leaf .leaf)) (.node (7817, 987) (.node (7793, 986) .leaf .leaf) (.node (7823, 988) .leaf .leaf)))))))) (.node (9091, 1127) (.node (8467, 1058) (.node (8167, 1024) (.node (8009, 1007) (.node (7907, 998) (.node (7877, 994) (.node (7867, 992) (.node (7853, 991) (.node (7841, 990) .leaf .leaf) .leaf) (.node (7873, 993) .leaf .leaf)) (.node (7883, 996) (.node (7879, 995) .leaf .leaf) (.node (7901, 997) .leaf .leaf))) (.node (7949, 1003) (.node (7933, 1001) (.node (7927, 1000) (.node (7919, 999) .leaf .leaf) .leaf) (.node (7937, 1002) .leaf .leaf)) (.node (7963, 1005) (.node (7951, 1004) .leaf .leaf) (.node (7993, 1006) .leaf .leaf)))) (.node (8089, 1016) (.node (8059, 1012) (.node (8039, 1010) (.node (8017, 1009) (.node (8011, 1008) .leaf .leaf) .leaf) (.node (8053, 1011) .leaf .leaf)) (.node (8081, 1014) (.node (8069, 1013) .leaf .leaf) (.node (8087, 1015) .leaf .leaf))) (.node (8117, 1020) (.node (8101, 1018) (.node (8093, 1017) .leaf .leaf) (.node (8111, 1019) .leaf .leaf)) (.node (8147, 1022) (.node (8123, 1021) .leaf .leaf) (.node (8161, 1023) .leaf .leaf))))) (.node (8297, 1041) (.node (8237, 1033) (.node (8219, 1029) (.node (8191, 1027) (.node (8179, 1026) (.node (8171, 1025) .leaf .leaf) .leaf) (.node (8209, 1028) .leaf .leaf)) (.node (8231, 1031) (.node (8221, 1030) .leaf .leaf) (.node (8233, 1032) .leaf .leaf))) (.node (8273, 1037) (.node (8263, 1035) (.node (8243, 1034) .leaf .leaf) (.node (8269, 1036) .leaf .leaf)) (.node (8291, 1039) (.node (8287, 1038) .leaf .leaf) (.node (8293, 1040) .leaf .leaf)))) (.node (8389, 1050) (.node (8363, 1046) (.node (8329, 1044) (.node (8317, 1043) (.node (8311, 1042) .leaf .leaf) .leaf) (.node (8353, 1045) .leaf .leaf)) (.node (8377, 1048) (.node (8369, 1047) .leaf .leaf) (.node (8387, 1049) .leaf .leaf))) (.node (8431, 1054) (.node (8423, 1052) (.node (8419, 1051) .leaf .leaf) (.node (8429, 1053) .leaf .leaf)) (.node (8447, 1056) (.node (8443, 1055) .leaf .leaf) (.node (8461, 1057) .leaf .leaf)))))) (.node (8779, 1093) (.node (8647, 1076) (.node (8573, 1067) (.node (8537, 1063) (.node (8521, 1061) (.node (8513, 1060) (.node (8501, 1059) .leaf .leaf) .leaf) (.node (8527, 1062) .leaf .leaf)) (.node (8543, 1065) (.node (8539, 1064) .leaf .leaf) (.node (8563, 1066) .leaf .leaf))) (.node (8623, 1072) (.node (8599, 1070) (.node (8597, 1069) (.node (8581, 1068) .leaf .leaf) .leaf) (.node (8609, 1071) .leaf .leaf)) (.node (8629, 1074) (.node (8627, 1073) .leaf .leaf) (.node (8641, 1075) .leaf .leaf)))) (.node (8713, 1085) (.node (8689, 1081) (.node (8677, 1079) (.node (8669, 1078) (.node (8663, 1077) .leaf .leaf) .leaf) (.node (8681, 1080) .leaf .leaf)) (.node (8699, 1083) (.node (8693, 1082) .leaf .leaf) (.node (8707, 1084) .leaf .leaf))) (.node (8741, 1089) (.node (8731, 1087) (.node (8719, 1086) .leaf .leaf) (.node (8737, 1088) .leaf .leaf)) (.node (8753, 1091) (.node (8747, 1090) .leaf .leaf) (.node (8761, 1092) .leaf .leaf))))) (.node (8933, 1110) (.node (8849, 1102) (.node (8821, 1098) (.node (8807, 1096) (.node (8803, 1095) (.node (8783, 1094) .leaf .leaf) .leaf) (.node (8819, 1097) .leaf .leaf)) (.node (8837, 1100) (.node (8831, 1099) .leaf .leaf) (.node (8839, 1101) .leaf .leaf))) (.node (8887, 1106) (.node (8863, 1104) (.node (8861, 1103) .leaf .leaf) (.node (8867, 1105) .leaf .leaf)) (.node (8923, 1108) (.node (8893, 1107) .leaf .leaf) (.node (8929, 1109) .leaf .leaf)))) (.node (9011, 1119) (.node (8971, 1115) (.node (8963, 1113) (.node (8951, 1112) (.node (8941, 1111) .leaf .leaf) .leaf) (.node (8969, 1114) .leaf .leaf)) (.node (9001, 1117) (.node (8999, 1116) .leaf .leaf) (.node (9007, 1118) .leaf .leaf))) (.node (9043, 1123) (.node (9029, 1121) (.node (9013, 1120) .leaf .leaf) (.node (9041, 1122) .leaf .leaf)) (.node (9059, 1125) (.node (9049, 1124) .leaf .leaf) (.node (9067, 1126) .leaf .leaf))))))) (.node (9697, 1196) (.node (9403, 1162) (.node (9241, 1145) (.node (9173, 1136) (.node (9137, 1132) (.node (9127, 1130) (.node (9109, 1129) (.node (9103, 1128) .leaf .leaf) .leaf) (.node (9133, 1131) .leaf .leaf)) (.node (9157, 1134) (.node (9151, 1133) .leaf .leaf) (.node (9161, 1135) .leaf .leaf))) (.node (9209, 1141) (.node (9199, 1139) (.node (9187, 1138) (.node (9181, 1137) .leaf .leaf) .leaf) (.node (9203, 1140) .leaf .leaf)) (.node (9227, 1143) (.node (9221, 1142) .leaf .leaf) (.node (9239, 1144) .leaf .leaf)))) (.node (9337, 1154) (.node (9293, 1150) (.node (9281, 1148) (.node (9277, 1147) (.node (9257, 1146) .leaf .leaf) .leaf) (.node (9283, 1149) .leaf .leaf)) (.node (9319, 1152) (.node (9311, 1151) .leaf .leaf) (.node (9323, 1153) .leaf .leaf))) (.node (9371, 1158) (.node (9343, 1156) (.node (9341, 1155) .leaf .leaf) (.node (9349, 1157) .leaf .leaf)) (.node (9391, 1160) (.node (9377, 1159) .leaf .leaf) (.node (9397, 1161) .leaf .leaf))))) (.node (9533, 1179) (.node (9463, 1171) (.node (9433, 1167) (.node (9421, 1165) (.node (9419, 1164) (.node (9413, 1163) .leaf .leaf) .leaf) (.node (9431, 1166) .leaf .leaf)) (.node (9439, 1169) (.node (9437, 1168) .leaf .leaf) (.node (9461, 1170) .leaf .leaf))) (.node (9491, 1175) (.node (9473, 1173) (.node (9467, 1172) .leaf .leaf) (.node (9479, 1174) .leaf .leaf)) (.node (9511, 1177) (.node (9497, 1176) .leaf .leaf) (.node (9521, 1178) .leaf .leaf)))) (.node (9629, 1188) (.node (9601, 1184) (.node (9551, 1182) (.node (9547, 1181) (.node (9539, 1180) .leaf .leaf) .leaf) (.node (9587, 1183) .leaf .leaf)) (.node (9619, 1186) (.node (9613, 1185) .leaf .leaf) (.node (9623, 1187) .leaf .leaf))) (.node (9661, 1192) (.node (9643, 1190) (.node (9631, 1189) .leaf .leaf) (.node (9649, 1191) .leaf .leaf)) (.node (9679, 1194) (.node (9677, 1193) .leaf .leaf) (.node (9689, 1195) .leaf .leaf)))))) (.node (10009, 1230) (.node (9839, 1213) (.node (9781, 1205) (.node (9743, 1201) (.node (9733, 1199) (.node (9721, 1198) (.node (9719, 1197) .leaf .leaf) .leaf) (.node (9739, 1200) .leaf .leaf)) (.node (9767, 1203) (.node (9749, 1202) .leaf .leaf) (.node (9769, 1204) .leaf .leaf))) (.node (9811, 1209) (.node (9791, 1207) (.node (9787, 1206) .leaf .leaf) (.node (9803, 1208) .leaf .leaf)) (.node (9829, 1211) (.node (9817, 1210) .leaf .leaf) (.node (9833, 1212) .leaf .leaf)))) (.node (9923, 1222) (.node (9883, 1218) (.node (9859, 1216) (.node (9857, 1215) (.node (9851, 1214) .leaf .leaf) .leaf) (.node (9871, 1217) .leaf .leaf)) (.node (9901, 1220) (.node (9887, 1219) .leaf .leaf) (.node (9907, 1221) .leaf .leaf))) (.node (9949, 1226) (.node (9931, 1224) (.node (9929, 1223) .leaf .leaf) (.node (9941, 1225) .leaf .leaf)) (.node (9973, 1228) (.node (9967, 1227) .leaf .leaf) (.node (10007, 1229) .leaf .leaf))))) (.node (10163, 1247) (.node (10099, 1239) (.node (10069, 1235) (.node (10061, 1233) (.node (10039, 1232) (.node (10037, 1231) .leaf .leaf) .leaf) (.node (10067, 1234) .leaf .leaf)) (.node (10091, 1237) (.node (10079, 1236) .leaf .leaf) (.node (10093, 1238) .leaf .leaf))) (.node (10139, 1243) (.node (10111, 1241) (.node (10103, 1240) .leaf .leaf) (.node (10133, 1242) .leaf .leaf)) (.node (10151, 1245) (.node (10141, 1244) .leaf .leaf) (.node (10159, 1246) .leaf .leaf)))) (.node (10253, 1256) (.node (10211, 1252) (.node (10181, 1250) (.node (10177, 1249) (.node (10169, 1248) .leaf .leaf) .leaf) (.node (10193, 1251) .leaf .leaf)) (.node (10243, 1254) (.node (10223, 1253) .leaf .leaf) (.node (10247, 1255) .leaf .leaf))) (.node (10273, 1260) (.node (10267, 1258) (.node (10259, 1257) .leaf .leaf) (.node (10271, 1259) .leaf .leaf)) (.node (10301, 1262) (.node (10289, 1261) .leaf .leaf) (.node (10303, 1263) .leaf .leaf)))))))))) (.node (15569, 1815) (.node (12941, 1540) (.node (11689, 1402) (.node (10987, 1333) (.node (10657, 1299) (.node (10487, 1282) (.node (10399, 1273) (.node (10343, 1269) (.node (10333, 1267) (.node (10331, 1266) (.node (10321, 1265) .leaf .leaf) .leaf) (.node (10337, 1268) .leaf .leaf)) (.node (10369, 1271) (.node (10357, 1270) .leaf .leaf) (.node (10391, 1272) .leaf .leaf))) (.node (10457, 1278) (.node (10433, 1276) (.node (10429, 1275) (.node (10427, 1274) .leaf .leaf) .leaf) (.node (10453, 1277) .leaf .leaf)) (.node (10463, 1280) (.node (10459, 1279) .leaf .leaf) (.node (10477, 1281) .leaf .leaf)))) (.node (10597, 1291) (.node (10531, 1287) (.node (10513, 1285) (.node (10501, 1284) (.node (10499, 1283) .leaf .leaf) .leaf) (.node (10529, 1286) .leaf .leaf)) (.node (10567, 1289) (.node (10559, 1288) .leaf .leaf) (.node (10589, 1290) .leaf .leaf))) (.node (10627, 1295) (.node (10607, 1293) (.node (10601, 1292) .leaf .leaf) (.node (10613, 1294) .leaf .leaf)) (.node (10639, 1297) (.node (10631, 1296) .leaf .leaf) (.node (10651, 1298) .leaf .leaf))))) (.node (10837, 1316) (.node (10733, 1308) (.node (10709, 1304) (.node (10687, 1302) (.node (10667, 1301) (.node (10663, 1300) .leaf .leaf) .leaf) (.node (10691, 1303) .leaf .leaf)) (.node (10723, 1306) (.node (10711, 1305) .leaf .leaf) (.node (10729, 1307) .leaf .leaf))) (.node (10781, 1312) (.node (10753, 1310) (.node (10739, 1309) .leaf .leaf) (.node (10771, 1311) .leaf .leaf)) (.node (10799, 1314) (.node (10789, 1313) .leaf .leaf) (.node (10831, 1315) .leaf .leaf)))) (.node (10903, 1325) (.node (10867, 1321) (.node (10859, 1319) (.node (10853, 1318) (.node (10847, 1317) .leaf .leaf) .leaf) (.node (10861, 1320) .leaf .leaf)) (.node (10889, 1323) (.node (10883, 1322) .leaf .leaf) (.node (10891, 1324) .leaf .leaf))) (.node (10949, 1329) (.node (10937, 1327) (.node (10909, 1326) .leaf .leaf) (.node (10939, 1328) .leaf .leaf)) (.node (10973, 1331) (.node (10957, 1330) .leaf .leaf) (.node (10979, 1332) .leaf .leaf)))))) (.node (11321, 1368) (.node (11161, 1351) (.node (11083, 1342) (.node (11057, 1338) (.node (11027, 1336) (.node (11003, 1335) (.node (10993, 1334) .leaf .leaf) .leaf) (.node (11047, 1337) .leaf .leaf)) (.node (11069, 1340) (.node (11059, 1339) .leaf .leaf) (.node (11071, 1341) .leaf .leaf))) (.node (11119, 1347) (.node (11113, 1345) (.node (11093, 1344) (.node (11087, 1343) .leaf .leaf) .leaf) (.node (11117, 1346) .leaf .leaf)) (.node (11149, 1349) (.node (11131, 1348) .leaf .leaf) (.node (11159, 1350) .leaf .leaf)))) (.node (11257, 1360) (.node (11213, 1356) (.node (11177, 1354) (.node (11173, 1353) (.node (11171, 1352) .leaf .leaf) .leaf) (.node (11197, 1355) .leaf .leaf)) (.node (11243, 1358) (.node (11239, 1357) .leaf .leaf) (.node (11251, 1359) .leaf .leaf))) (.node (11287, 1364) (.node (11273, 1362) (.node (11261, 1361) .leaf .leaf) (.node (11279, 1363) .leaf .leaf)) (.node (11311, 1366) (.node (11299, 1365) .leaf .leaf) (.node (11317, 1367) .leaf .leaf))))) (.node (11491, 1385) (.node (11423, 1377) (.node (11383, 1373) (.node (11353, 1371) (.node (11351, 1370) (.node (11329, 1369) .leaf .leaf) .leaf) (.node (11369, 1372) .leaf .leaf)) (.node (11399, 1375) (.node (11393, 1374) .leaf .leaf) (.node (11411, 1376) .leaf .leaf))) (.node (11467, 1381) (.node (11443, 1379) (.node (11437, 1378) .leaf .leaf) (.node (11447, 1380) .leaf .leaf)) (.node (11483, 1383) (.node (11471, 1382) .leaf .leaf) (.node (11489, 1384) .leaf .leaf)))) (.node (11593, 1394) (.node (11549, 1390) (.node (11519, 1388) (.node (11503, 1387) (.node (11497, 1386) .leaf .leaf) .leaf) (.node (11527, 1389) .leaf .leaf)) (.node (11579, 1392) (.node (11551, 1391) .leaf .leaf) (.node (11587, 1393) .leaf .leaf))) (.node (11633, 1398) (.node (11617, 1396) (.node (11597, 1395) .leaf .leaf) (.node (11621, 1397) .leaf .leaf)) (.node (11677, 1400) (.node (11657, 1399) .leaf .leaf) (.node (11681, 1401) .leaf .leaf))))))) (.node (12323, 1471) (.node (11987, 1437) (.node (11839, 1420) (.node (11783, 1411) (.node (11731, 1407) (.node (11717, 1405) (.node (11701, 1404) (.node (11699, 1403) .leaf .leaf) .leaf) (.node (11719, 1406) .leaf .leaf)) (.node (11777, 1409) (.node (11743, 1408) .leaf .leaf) (.node (11779, 1410) .leaf .leaf))) (.node (11821, 1416) (.node (11807, 1414) (.node (11801, 1413) (.node (11789, 1412) .leaf .leaf) .leaf) (.node (11813, 1415) .leaf .leaf)) (.node (11831, 1418) (.node (11827, 1417) .leaf .leaf) (.node (11833, 1419) .leaf .leaf)))) (.node (11933, 1429) (.node (11903, 1425) (.node (11887, 1423) (.node (11867, 1422) (.node (11863, 1421) .leaf .leaf) .leaf) (.node (11897, 1424) .leaf .leaf)) (.node (11923, 1427) (.node (11909, 1426) .leaf .leaf) (.node (11927, 1428) .leaf .leaf))) (.node (11959, 1433) (.node (11941, 1431) (.node (11939, 1430) .leaf .leaf) (.node (11953, 1432) .leaf .leaf)) (.node (11971, 1435) (.node (11969, 1434) .leaf .leaf) (.node (11981, 1436) .leaf .leaf))))) (.node (12157, 1454) (.node (12097, 1446) (.node (12043, 1442) (.node (12037, 1440) (.node (12011, 1439) (.node (12007, 1438) .leaf .leaf) .leaf) (.node (12041, 1441) .leaf .leaf)) (.node (12071, 1444) (.node (12049, 1443) .leaf .leaf) (.node (12073, 1445) .leaf .leaf))) (.node (12113, 1450) (.node (12107, 1448) (.node (12101, 1447) .leaf .leaf) (.node (12109, 1449) .leaf .leaf)) (.node (12143, 1452) (.node (12119, 1451) .leaf .leaf) (.node (12149, 1453) .leaf .leaf)))) (.node (12251, 1463) (.node (12211, 1459) (.node (12197, 1457) (.node (12163, 1456) (.node (12161, 1455) .leaf .leaf) .leaf) (.node (12203, 1458) .leaf .leaf)) (.node (12239, 1461) (.node (12227, 1460) .leaf .leaf) (.node (12241, 1462) .leaf .leaf))) (.node (12277, 1467) (.node (12263, 1465) (.node (12253, 1464) .leaf .leaf) (.node (12269, 1466) .leaf .leaf)) (.node (12289, 1469) (.node (12281, 1468) .leaf .leaf) (.node (12301, 1470) .leaf .leaf)))))) (.node (12613, 1506) (.node (12487, 1489) (.node (12409, 1480) (.node (12377, 1476) (.node (12347, 1474) (.node (12343, 1473) (.node (12329, 1472) .leaf .leaf) .leaf) (.node (12373, 1475) .leaf .leaf)) (.node (12391, 1478) (.node (12379, 1477) .leaf .leaf) (.node (12401, 1479) .leaf .leaf))) (.node (12451, 1485) (.node (12433, 1483) (.node (12421, 1482) (.node (12413, 1481) .leaf .leaf) .leaf) (.node (12437, 1484) .leaf .leaf)) (.node (12473, 1487) (.node (12457, 1486) .leaf .leaf) (.node (12479, 1488) .leaf .leaf)))) (.node (12547, 1498) (.node (12517, 1494) (.node (12503, 1492) (.node (12497, 1491) (.node (12491, 1490) .leaf .leaf) .leaf) (.node (12511, 1493) .leaf .leaf)) (.node (12539, 1496) (.node (12527, 1495) .leaf .leaf) (.node (12541, 1497) .leaf .leaf))) (.node (12583, 1502) (.node (12569, 1500) (.node (12553, 1499) .leaf .leaf) (.node (12577, 1501) .leaf .leaf)) (.node (12601, 1504) (.node (12589, 1503) .leaf .leaf) (.node (12611, 1505) .leaf .leaf))))) (.node (12781, 1523) (.node (12697, 1515) (.node (12653, 1511) (.node (12641, 1509) (.node (12637, 1508) (.node (12619, 1507) .leaf .leaf) .leaf) (.node (12647, 1510) .leaf .leaf)) (.node (12671, 1513) (.node (12659, 1512) .leaf .leaf) (.node (12689, 1514) .leaf .leaf))) (.node (12739, 1519) (.node (12713, 1517) (.node (12703, 1516) .leaf .leaf) (.node (12721, 1518) .leaf .leaf)) (.node (12757, 1521) (.node (12743, 1520) .leaf .leaf) (.node (12763, 1522) .leaf .leaf)))) (.node (12889, 1532) (.node (12823, 1528) (.node (12809, 1526) (.node (12799, 1525) (.node (12791, 1524) .leaf .leaf) .leaf) (.node (12821, 1527) .leaf .leaf)) (.node (12841, 1530) (.node (12829, 1529) .leaf .leaf) (.node (12853, 1531) .leaf .leaf))) (.node (12911, 1536) (.node (12899, 1534) (.node (12893, 1533) .leaf .leaf) (.node (12907, 1535) .leaf .leaf)) (.node (12919, 1538) (.node (12917, 1537) .leaf .leaf) (.node (12923, 1539) .leaf .leaf)))))))) (.node (14321, 1678) (.node (13619, 1609) (.node (13259, 1575) (.node (13103, 1558) (.node (13007, 1549) (.node (12979, 1545) (.node (12967, 1543) (.node (12959, 1542) (.node (12953, 1541) .leaf .leaf) .leaf) (.node (12973, 1544) .leaf .leaf)) (.node (13001, 1547) (.node (12983, 1546) .leaf .leaf) (.node (13003, 1548) .leaf .leaf))) (.node (13049, 1554) (.node (13037, 1552) (.node (13033, 1551) (.node (13009, 1550) .leaf .leaf) .leaf) (.node (13043, 1553) .leaf .leaf)) (.node (13093, 1556) (.node (13063, 1555) .leaf .leaf) (.node (13099, 1557) .leaf .leaf)))) (.node (13177, 1567) (.node (13151, 1563) (.node (13127, 1561) (.node (13121, 1560) (.node (13109, 1559) .leaf .leaf) .leaf) (.node (13147, 1562) .leaf .leaf)) (.node (13163, 1565) (.node (13159, 1564) .leaf .leaf) (.node (13171, 1566) .leaf .leaf))) (.node (13219, 1571) (.node (13187, 1569) (.node (13183, 1568) .leaf .leaf) (.node (13217, 1570) .leaf .leaf)) (.node (13241, 1573) (.node (13229, 1572) .leaf .leaf) (.node (13249, 1574) .leaf .leaf))))) (.node (13441, 1592) (.node (13339, 1584) (.node (13313, 1580) (.node (13297, 1578) (.node (13291, 1577) (.node (13267, 1576) .leaf .leaf) .leaf) (.node (13309, 1579) .leaf .leaf)) (.node (13331, 1582) (.node (13327, 1581) .leaf .leaf) (.node (13337, 1583) .leaf .leaf))) (.node (13399, 1588) (.node (13381, 1586) (.node (13367, 1585) .leaf .leaf) (.node (13397, 1587) .leaf .leaf)) (.node (13417, 1590) (.node (13411, 1589) .leaf .leaf) (.node (13421, 1591) .leaf .leaf)))) (.node (13523, 1601) (.node (13477, 1597) (.node (13463, 1595) (.node (13457, 1594) (.node (13451, 1593) .leaf .leaf) .leaf) (.node (13469, 1596) .leaf .leaf)) (.node (13499, 1599) (.node (13487, 1598) .leaf .leaf) (.node (13513, 1600) .leaf .leaf))) (.node (13577, 1605) (.node (13553, 1603) (.node (13537, 1602) .leaf .leaf) (.node (13567, 1604) .leaf .leaf)) (.node (13597, 1607) (.node (13591, 1606) .leaf .leaf) (.node (13613, 1608) .leaf .leaf)))))) (.node (13913, 1644) (.node (13759, 1627) (.node (13693, 1618) (.node (13679, 1614) (.node (13649, 1612) (.node (13633, 1611) (.node (13627, 1610) .leaf .leaf) .leaf) (.node (13669, 1613) .leaf .leaf)) (.node (13687, 1616) (.node (13681, 1615) .leaf .leaf) (.node (13691, 1617) .leaf .leaf))) (.node (13723, 1623) (.node (13711, 1621) (.node (13709, 1620) (.node (13697, 1619) .leaf .leaf) .leaf) (.node (13721, 1622) .leaf .leaf)) (.node (13751, 1625) (.node (13729, 1624) .leaf .leaf) (.node (13757, 1626) .leaf .leaf)))) (.node (13859, 1636) (.node (13807, 1632) (.node (13789, 1630) (.node (13781, 1629) (.node (13763, 1628) .leaf .leaf) .leaf) (.node (13799, 1631) .leaf .leaf)) (.node (13831, 1634) (.node (13829, 1633) .leaf .leaf) (.node (13841, 1635) .leaf .leaf))) (.node (13883, 1640) (.node (13877, 1638) (.node (13873, 1637) .leaf .leaf) (.node (13879, 1639) .leaf .leaf)) (.node (13903, 1642) (.node (13901, 1641) .leaf .leaf) (.node (13907, 1643) .leaf .leaf))))) (.node (14087, 1661) (.node (14011, 1653) (.node (13967, 1649) (.node (13933, 1647) (.node (13931, 1646) (.node (13921, 1645) .leaf .leaf) .leaf) (.node (13963, 1648) .leaf .leaf)) (.node (13999, 1651) (.node (13997, 1650) .leaf .leaf) (.node (14009, 1652) .leaf .leaf))) (.node (14057, 1657) (.node (14033, 1655) (.node (14029, 1654) .leaf .leaf) (.node (14051, 1656) .leaf .leaf)) (.node (14081, 1659) (.node (14071, 1658) .leaf .leaf) (.node (14083, 1660) .leaf .leaf)))) (.node (14207, 1670) (.node (14159, 1666) (.node (14149, 1664) (.node (14143, 1663) (.node (14107, 1662) .leaf .leaf) .leaf) (.node (14153, 1665) .leaf .leaf)) (.node (14177, 1668) (.node (14173, 1667) .leaf .leaf) (.node (14197, 1669) .leaf .leaf))) (.node (14251, 1674) (.node (14243, 1672) (.node (14221, 1671) .leaf .leaf) (.node (14249, 1673) .leaf .leaf)) (.node (14293, 1676) (.node (14281, 1675) .leaf .leaf) (.node (14303, 1677) .leaf .leaf))))))) (.node (14929, 1747) (.node (14633, 1713) (.node (14479, 1696) (.node (14407, 1687) (.node (14369, 1683) (.node (14341, 1681) (.node (14327, 1680) (.node (14323, 1679) .leaf .leaf) .leaf) (.node (14347, 1682) .leaf .leaf)) (.node (14389, 1685) (.node (14387, 1684) .leaf .leaf) (.node (14401, 1686) .leaf .leaf))) (.node (14437, 1692) (.node (14423, 1690) (.node (14419, 1689) (.node (14411, 1688) .leaf .leaf) .leaf) (.node (14431, 1691) .leaf .leaf)) (.node (14449, 1694) (.node (14447, 1693) .leaf .leaf) (.node (14461, 1695) .leaf .leaf)))) (.node (14557, 1705) (.node (14537, 1701) (.node (14519, 1699) (.node (14503, 1698) (.node (14489, 1697) .leaf .leaf) .leaf) (.node (14533, 1700) .leaf .leaf)) (.node (14549, 1703) (.node (14543, 1702) .leaf .leaf) (.node (14551, 1704) .leaf .leaf))) (.node (14593, 1709) (.node (14563, 1707) (.node (14561, 1706) .leaf .leaf) (.node (14591, 1708) .leaf .leaf)) (.node (14627, 1711) (.node (14621, 1710) .leaf .leaf) (.node (14629, 1712) .leaf .leaf))))) (.node (14771, 1730) (.node (14723, 1722) (.node (14683, 1718) (.node (14657, 1716) (.node (14653, 1715) (.node (14639, 1714) .leaf .leaf) .leaf) (.node (14669, 1717) .leaf .leaf)) (.node (14713, 1720) (.node (14699, 1719) .leaf .leaf) (.node (14717, 1721) .leaf .leaf))) (.node (14747, 1726) (.node (14737, 1724) (.node (14731, 1723) .leaf .leaf) (.node (14741, 1725) .leaf .leaf)) (.node (14759, 1728) (.node (14753, 1727) .leaf .leaf) (.node (14767, 1729) .leaf .leaf)))) (.node (14851, 1739) (.node (14821, 1735) (.node (14797, 1733) (.node (14783, 1732) (.node (14779, 1731) .leaf .leaf) .leaf) (.node (14813, 1734) .leaf .leaf)) (.node (14831, 1737) (.node (14827, 1736) .leaf .leaf) (.node (14843, 1738) .leaf .leaf))) (.node (14887, 1743) (.node (14869, 1741) (.node (14867, 1740) .leaf .leaf) (.node (14879, 1742) .leaf .leaf)) (.node (14897, 1745) (.node (14891, 1744) .leaf .leaf) (.node (14923, 1746) .leaf .leaf)))))) (.node (15269, 1781) (.node (15107, 1764) (.node (15031, 1756) (.node (14969, 1752) (.node (14951, 1750) (.node (14947, 1749) (.node (14939, 1748) .leaf .leaf) .leaf) (.node (14957, 1751) .leaf .leaf)) (.node (15013, 1754) (.node (14983, 1753) .leaf .leaf) (.node (15017, 1755) .leaf .leaf))) (.node (15077, 1760) (.node (15061, 1758) (.node (15053, 1757) .leaf .leaf) (.node (15073, 1759) .leaf .leaf)) (.node (15091, 1762) (.node (15083, 1761) .leaf .leaf) (.node (15101, 1763) .leaf .leaf)))) (.node (15193, 1773) (.node (15149, 1769) (.node (15137, 1767) (.node (15131, 1766) (.node (15121, 1765) .leaf .leaf) .leaf) (.node (15139, 1768) .leaf .leaf)) (.node (15173, 1771) (.node (15161, 1770) .leaf .leaf) (.node (15187, 1772) .leaf .leaf))) (.node (15233, 1777) (.node (15217, 1775) (.node (15199, 1774) .leaf .leaf) (.node (15227, 1776) .leaf .leaf)) (.node (15259, 1779) (.node (15241, 1778) .leaf .leaf) (.node (15263, 1780) .leaf .leaf))))) (.node (15391, 1798) (.node (15329, 1790) (.node (15299, 1786) (.node (15287, 1784) (.node (15277, 1783) (.node (15271, 1782) .leaf .leaf) .leaf) (.node (15289, 1785) .leaf .leaf)) (.node (15313, 1788) (.node (15307, 1787) .leaf .leaf) (.node (15319, 1789) .leaf .leaf))) (.node (15361, 1794) (.node (15349, 1792) (.node (15331, 1791) .leaf .leaf) (.node (15359, 1793) .leaf .leaf)) (.node (15377, 1796) (.node (15373, 1795) .leaf .leaf) (.node (15383, 1797) .leaf .leaf)))) (.node (15473, 1807) (.node (15443, 1803) (.node (15427, 1801) (.node (15413, 1800) (.node (15401, 1799) .leaf .leaf) .leaf) (.node (15439, 1802) .leaf .leaf)) (.node (15461, 1805) (.node (15451, 1804) .leaf .leaf) (.node (15467, 1806) .leaf .leaf))) (.node (15527, 1811) (.node (15497, 1809) (.node (15493, 1808) .leaf .leaf) (.node (15511, 1810) .leaf .leaf)) (.node (15551, 1813) (.node (15541, 1812) .leaf .leaf) (.node (15559, 1814) .leaf .leaf))))))))) (.node (30707, 3312) (.node (16937, 1953) (.node (16223, 1884) (.node (15887, 1850) (.node (15733, 1833) (.node (15647, 1824) (.node (15619, 1820) (.node (15601, 1818) (.node (15583, 1817) (.node (15581, 1816) .leaf .leaf) .leaf) (.node (15607, 1819) .leaf .leaf)) (.node (15641, 1822) (.node (15629, 1821) .leaf .leaf) (.node (15643, 1823) .leaf .leaf))) (.node (15679, 1829) (.node (15667, 1827) (.node (15661, 1826) (.node (15649, 1825) .leaf .leaf) .leaf) (.node (15671, 1828) .leaf .leaf)) (.node (15727, 1831) (.node (15683, 1830) .leaf .leaf) (.node (15731, 1832) .leaf .leaf)))) (.node (15797, 1842) (.node (15767, 1838) (.node (15749, 1836) (.node (15739, 1835) (.node (15737, 1834) .leaf .leaf) .leaf) (.node (15761, 1837) .leaf .leaf)) (.node (15787, 1840) (.node (15773, 1839) .leaf .leaf) (.node (15791, 1841) .leaf .leaf))) (.node (15823, 1846) (.node (15809, 1844) (.node (15803, 1843) .leaf .leaf) (.node (15817, 1845) .leaf .leaf)) (.node (15877, 1848) (.node (15859, 1847) .leaf .leaf) (.node (15881, 1849) .leaf .leaf))))) (.node (16063, 1867) (.node (15971, 1859) (.node (15919, 1855) (.node (15907, 1853) (.node (15901, 1852) (.node (15889, 1851) .leaf .leaf) .leaf) (.node (15913, 1854) .leaf .leaf)) (.node (15937, 1857) (.node (15923, 1856) .leaf .leaf) (.node (15959, 1858) .leaf .leaf))) (.node (16007, 1863) (.node (15991, 1861) (.node (15973, 1860) .leaf .leaf) (.node (16001, 1862) .leaf .leaf)) (.node (16057, 1865) (.node (16033, 1864) .leaf .leaf) (.node (16061, 1866) .leaf .leaf)))) (.node (16127, 1876) (.node (16091, 1872) (.node (16073, 1870) (.node (16069, 1869) (.node (16067, 1868) .leaf .leaf) .leaf) (.node (16087, 1871) .leaf .leaf)) (.node (16103, 1874) (.node (16097, 1873) .leaf .leaf) (.node (16111, 1875) .leaf .leaf))) (.node (16187, 1880) (.node (16141, 1878) (.node (16139, 1877) .leaf .leaf) (.node (16183, 1879) .leaf .leaf)) (.node (16193, 1882) (.node (16189, 1881) .leaf .leaf) (.node (16217, 1883) .leaf .leaf)))))) (.node (16603, 1919) (.node (16421, 1902) (.node (16333, 1893) (.node (16267, 1889) (.node (16249, 1887) (.node (16231, 1886) (.node (16229, 1885) .leaf .leaf) .leaf) (.node (16253, 1888) .leaf .leaf)) (.node (16301, 1891) (.node (16273, 1890) .leaf .leaf) (.node (16319, 1892) .leaf .leaf))) (.node (16369, 1898) (.node (16361, 1896) (.node (16349, 1895) (.node (16339, 1894) .leaf .leaf) .leaf) (.node (16363, 1897) .leaf .leaf)) (.node (16411, 1900) (.node (16381, 1899) .leaf .leaf) (.node (16417, 1901) .leaf .leaf)))) (.node (16493, 1911) (.node (16453, 1907) (.node (16447, 1905) (.node (16433, 1904) (.node (16427, 1903) .leaf .leaf) .leaf) (.node (16451, 1906) .leaf .leaf)) (.node (16481, 1909) (.node (16477, 1908) .leaf .leaf) (.node (16487, 1910) .leaf .leaf))) (.node (16553, 1915) (.node (16529, 1913) (.node (16519, 1912) .leaf .leaf) (.node (16547, 1914) .leaf .leaf)) (.node (16567, 1917) (.node (16561, 1916) .leaf .leaf) (.node (16573, 1918) .leaf .leaf))))) (.node (16759, 1936) (.node (16673, 1928) (.node (16649, 1924) (.node (16631, 1922) (.node (16619, 1921) (.node (16607, 1920) .leaf .leaf) .leaf) (.node (16633, 1923) .leaf .leaf)) (.node (16657, 1926) (.node (16651, 1925) .leaf .leaf) (.node (16661, 1927) .leaf .leaf))) (.node (16703, 1932) (.node (16693, 1930) (.node (16691, 1929) .leaf .leaf) (.node (16699, 1931) .leaf .leaf)) (.node (16741, 1934) (.node (16729, 1933) .leaf .leaf) (.node (16747, 1935) .leaf .leaf)))) (.node (16879, 1945) (.node (16829, 1941) (.node (16811, 1939) (.node (16787, 1938) (.node (16763, 1937) .leaf .leaf) .leaf) (.node (16823, 1940) .leaf .leaf)) (.node (16843, 1943) (.node (16831, 1942) .leaf .leaf) (.node (16871, 1944) .leaf .leaf))) (.node (16903, 1949) (.node (16889, 1947) (.node (16883, 1946) .leaf .leaf) (.node (16901, 1948) .leaf .leaf)) (.node (16927, 1951) (.node (16921, 1950) .leaf .leaf) (.node (16931, 1952) .leaf .leaf))))))) (.node (29383, 3190) (.node (17299, 1988) (.node (17107, 1971) (.node (17027, 1962) (.node (16987, 1958) (.node (16979, 1956) (.node (16963, 1955) (.node (16943, 1954) .leaf .leaf) .leaf) (.node (16981, 1957) .leaf .leaf)) (.node (17011, 1960) (.node (16993, 1959) .leaf .leaf) (.node (17021, 1961) .leaf .leaf))) (.node (17053, 1967) (.node (17041, 1965) (.node (17033, 1964) (.node (17029, 1963) .leaf .leaf) .leaf) (.node (17047, 1966) .leaf .leaf)) (.node (17093, 1969) (.node (17077, 1968) .leaf .leaf) (.node (17099, 1970) .leaf .leaf)))) (.node (17203, 1980) (.node (17167, 1976) (.node (17137, 1974) (.node (17123, 1973) (.node (17117, 1972) .leaf .leaf) .leaf) (.node (17159, 1975) .leaf .leaf)) (.node (17189, 1978) (.node (17183, 1977) .leaf .leaf) (.node (17191, 1979) .leaf .leaf))) (.node (17239, 1984) (.node (17209, 1982) (.node (17207, 1981) .leaf .leaf) (.node (17231, 1983) .leaf .leaf)) (.node (17291, 1986) (.node (17257, 1985) .leaf .leaf) (.node (17293, 1987) .leaf .leaf))))) (.node (28541, 3103) (.node (17383, 1997) (.node (17341, 1993) (.node (17327, 1991) (.node (17321, 1990) (.node (17317, 1989) .leaf .leaf) .leaf) (.node (17333, 1992) .leaf .leaf)) (.node (17359, 1995) (.node (17351, 1994) .leaf .leaf) (.node (17377, 1996) .leaf .leaf))) (.node (28403, 3089) (.node (17389, 1999) (.node (17387, 1998) .leaf .leaf) (.node (28393, 3088) .leaf .leaf)) (.node (28499, 3099) (.node (28493, 3098) .leaf .leaf) (.node (28513, 3100) .leaf .leaf)))) (.node (29147, 3167) (.node (29101, 3162) (.node (29021, 3155) (.node (29017, 3154) (.node (28559, 3106) .leaf .leaf) .leaf) (.node (29059, 3159) .leaf .leaf)) (.node (29129, 3164) (.node (29123, 3163) .leaf .leaf) (.node (29131, 3165) .leaf .leaf))) (.node (29269, 3180) (.node (29209, 3175) (.node (29179, 3171) .leaf .leaf) (.node (29231, 3177) .leaf .leaf)) (.node (29311, 3184) (.node (29287, 3181) .leaf .leaf) (.node (29327, 3185) .leaf .leaf)))))) (.node (29989, 3244) (.node (29717, 3221) (.node (29569, 3208) (.node (29527, 3204) (.node (29443, 3199) (.node (29389, 3192) (.node (29387, 3191) .leaf .leaf) .leaf) (.node (29483, 3202) .leaf .leaf)) (.node (29537, 3206) (.node (29531, 3205) .leaf .leaf) (.node (29567, 3207) .leaf .leaf))) (.node (29633, 3215) (.node (29587, 3211) (.node (29573, 3209) .leaf .leaf) (.node (29629, 3214) .leaf .leaf)) (.node (29669, 3218) (.node (29663, 3217) .leaf .leaf) (.node (29671, 3219) .leaf .leaf)))) (.node (29879, 3236) (.node (29803, 3228) (.node (29761, 3226) (.node (29753, 3224) (.node (29723, 3222) .leaf .leaf) .leaf) (.node (29789, 3227) .leaf .leaf)) (.node (29833, 3230) (.node (29819, 3229) .leaf .leaf) (.node (29867, 3234) .leaf .leaf))) (.node (29927, 3240) (.node (29917, 3238) (.node (29881, 3237) .leaf .leaf) (.node (29921, 3239) .leaf .leaf)) (.node (29959, 3242) (.node (29947, 3241) .leaf .leaf) (.node (29983, 3243) .leaf .leaf))))) (.node (30449, 3287) (.node (30103, 3254) (.node (30071, 3250) (.node (30047, 3248) (.node (30013, 3246) (.node (30011, 3245) .leaf .leaf) .leaf) (.node (30059, 3249) .leaf .leaf)) (.node (30091, 3252) (.node (30089, 3251) .leaf .leaf) (.node (30097, 3253) .leaf .leaf))) (.node (30211, 3267) (.node (30133, 3258) (.node (30113, 3256) .leaf .leaf) (.node (30161, 3261) .leaf .leaf)) (.node (30319, 3277) (.node (30293, 3274) .leaf .leaf) (.node (30427, 3285) .leaf .leaf)))) (.node (30577, 3300) (.node (30497, 3292) (.node (30491, 3290) (.node (30469, 3289) (.node (30467, 3288) .leaf .leaf) .leaf) (.node (30493, 3291) .leaf .leaf)) (.node (30517, 3294) (.node (30509, 3293) .leaf .leaf) (.node (30553, 3297) .leaf .leaf))) (.node (30643, 3304) (.node (30631, 3302) (.node (30593, 3301) .leaf .leaf) (.node (30637, 3303) .leaf .leaf)) (.node (30671, 3307) (.node (30649, 3305) .leaf .leaf) (.node (30677, 3308) .leaf .leaf)))))))) (.node (85931, 8358) (.node (75503, 7435) (.node (31469, 3385) (.node (30977, 3338) (.node (30841, 3324) (.node (30803, 3319) (.node (30757, 3315) (.node (30727, 3314) (.node (30713, 3313) .leaf .leaf) .leaf) (.node (30773, 3317) .leaf .leaf)) (.node (30817, 3321) (.node (30809, 3320) .leaf .leaf) (.node (30829, 3322) .leaf .leaf))) (.node (30893, 3331) (.node (30869, 3328) (.node (30859, 3327) (.node (30851, 3325) .leaf .leaf) .leaf) (.node (30881, 3330) .leaf .leaf)) (.node (30931, 3333) (.node (30911, 3332) .leaf .leaf) (.node (30971, 3337) .leaf .leaf)))) (.node (31181, 3358) (.node (31063, 3345) (.node (31033, 3342) (.node (31019, 3341) (.node (31013, 3340) .leaf .leaf) .leaf) (.node (31039, 3343) .leaf .leaf)) (.node (31081, 3348) (.node (31079, 3347) .leaf .leaf) (.node (31123, 3351) .leaf .leaf))) (.node (31253, 3368) (.node (31219, 3362) (.node (31193, 3361) .leaf .leaf) (.node (31249, 3367) .leaf .leaf)) (.node (31327, 3376) (.node (31267, 3370) .leaf .leaf) (.node (31333, 3377) .leaf .leaf))))) (.node (31859, 3422) (.node (31699, 3408) (.node (31607, 3400) (.node (31511, 3389) (.node (31489, 3388) (.node (31477, 3386) .leaf .leaf) .leaf) (.node (31583, 3398) .leaf .leaf)) (.node (31667, 3406) (.node (31657, 3404) .leaf .leaf) (.node (31687, 3407) .leaf .leaf))) (.node (31799, 3418) (.node (31723, 3410) (.node (31721, 3409) .leaf .leaf) (.node (31727, 3411) .leaf .leaf)) (.node (31847, 3420) (.node (31817, 3419) .leaf .leaf) (.node (31849, 3421) .leaf .leaf)))) (.node (32099, 3444) (.node (32059, 3438) (.node (31973, 3429) (.node (31907, 3426) (.node (31873, 3423) .leaf .leaf) .leaf) (.node (32003, 3432) .leaf .leaf)) (.node (32077, 3441) (.node (32069, 3440) .leaf .leaf) (.node (32083, 3442) .leaf .leaf))) (.node (75149, 7403) (.node (32467, 3483) (.node (32141, 3447) .leaf .leaf) (.node (74903, 7387) .leaf .leaf)) (.node (75181, 7407) (.node (75169, 7406) .leaf .leaf) (.node (75217, 7411) .leaf .leaf)))))) (.node (82009, 8019) (.node (80147, 7845) (.node (77017, 7568) (.node (76913, 7560) (.node (76753, 7545) (.node (76487, 7523) (.node (76213, 7500) .leaf .leaf) .leaf) (.node (76871, 7556) .leaf .leaf)) (.node (76961, 7564) (.node (76949, 7563) .leaf .leaf) (.node (76991, 7566) .leaf .leaf))) (.node (79697, 7808) (.node (77291, 7594) (.node (77081, 7574) (.node (77029, 7570) .leaf .leaf) .leaf) (.node (79693, 7807) .leaf .leaf)) (.node (80051, 7839) (.node (79829, 7818) .leaf .leaf) (.node (80141, 7844) .leaf .leaf)))) (.node (80681, 7895) (.node (80557, 7882) (.node (80491, 7878) (.node (80489, 7877) (.node (80471, 7875) .leaf .leaf) .leaf) (.node (80513, 7879) .leaf .leaf)) (.node (80669, 7892) (.node (80599, 7884) .leaf .leaf) (.node (80671, 7893) .leaf .leaf))) (.node (81611, 7980) (.node (80923, 7919) (.node (80749, 7902) .leaf .leaf) (.node (81559, 7977) .leaf .leaf)) (.node (81847, 8002) (.node (81817, 8000) .leaf .leaf) (.node (81901, 8007) .leaf .leaf))))) (.node (83389, 8138) (.node (83009, 8107) (.node (82493, 8063) (.node (82471, 8060) (.node (82463, 8058) (.node (82457, 8057) .leaf .leaf) .leaf) (.node (82483, 8061) .leaf .leaf)) (.node (82981, 8104) (.node (82963, 8103) .leaf .leaf) (.node (83003, 8106) .leaf .leaf))) (.node (83177, 8119) (.node (83059, 8110) (.node (83047, 8109) .leaf .leaf) (.node (83089, 8114) .leaf .leaf)) (.node (83219, 8122) (.node (83203, 8120) .leaf .leaf) (.node (83257, 8128) .leaf .leaf)))) (.node (84247, 8213) (.node (83689, 8166) (.node (83561, 8154) (.node (83557, 8153) (.node (83537, 8152) .leaf .leaf) .leaf) (.node (83621, 8161) .leaf .leaf)) (.node (84053, 8193) (.node (84047, 8192) .leaf .leaf) (.node (84163, 8203) .leaf .leaf))) (.node (85429, 8314) (.node (84697, 8252) (.node (84629, 8245) .leaf .leaf) (.node (84859, 8266) .leaf .leaf)) (.node (85577, 8327) (.node (85513, 8321) .leaf .leaf) (.node (85819, 8348) .leaf .leaf))))))) (.node (221471, 19732) (.node (87793, 8524) (.node (87049, 8454) (.node (86857, 8438) (.node (86813, 8434) (.node (86239, 8382) (.node (86209, 8381) (.node (86083, 8368) .leaf .leaf) .leaf) (.node (86693, 8425) .leaf .leaf)) (.node (86843, 8436) (.node (86837, 8435) .leaf .leaf) (.node (86851, 8437) .leaf .leaf))) (.node (86951, 8445) (.node (86927, 8442) (.node (86923, 8441) (.node (86861, 8439) .leaf .leaf) .leaf) (.node (86929, 8443) .leaf .leaf)) (.node (87011, 8450) (.node (86993, 8449) .leaf .leaf) (.node (87037, 8452) .leaf .leaf)))) (.node (87257, 8472) (.node (87119, 8459) (.node (87103, 8457) (.node (87083, 8456) (.node (87071, 8455) .leaf .leaf) .leaf) (.node (87107, 8458) .leaf .leaf)) (.node (87181, 8465) (.node (87179, 8464) .leaf .leaf) (.node (87253, 8471) .leaf .leaf))) (.node (87473, 8489) (.node (87359, 8481) (.node (87277, 8473) .leaf .leaf) (.node (87403, 8483) .leaf .leaf)) (.node (87557, 8500) (.node (87481, 8490) .leaf .leaf) (.node (87629, 8507) .leaf .leaf))))) (.node (214483, 19168) (.node (202613, 18191) (.node (88169, 8553) (.node (88117, 8551) (.node (87881, 8532) (.node (87869, 8530) .leaf .leaf) .leaf) (.node (88129, 8552) .leaf .leaf)) (.node (191519, 17286) (.node (88177, 8554) .leaf .leaf) (.node (193573, 17460) .leaf .leaf))) (.node (206467, 18508) (.node (204797, 18366) (.node (202859, 18212) .leaf .leaf) (.node (204871, 18371) .leaf .leaf)) (.node (207953, 18629) (.node (206887, 18536) .leaf .leaf) (.node (208931, 18712) .leaf .leaf)))) (.node (221171, 19707) (.node (218461, 19479) (.node (217909, 19437) (.node (217411, 19400) (.node (217271, 19384) .leaf .leaf) .leaf) (.node (218107, 19451) .leaf .leaf)) (.node (218719, 19502) (.node (218531, 19485) .leaf .leaf) (.node (219767, 19593) .leaf .leaf))) (.node (221399, 19725) (.node (221203, 19711) (.node (221173, 19708) .leaf .leaf) (.node (221209, 19712) .leaf .leaf)) (.node (221413, 19728) (.node (221411, 19727) .leaf .leaf) (.node (221453, 19730) .leaf .leaf)))))) (.node (551297, 45422) (.node (222619, 19826) (.node (222361, 19808) (.node (221989, 19774) (.node (221653, 19746) (.node (221539, 19738) (.node (221509, 19736) .leaf .leaf) .leaf) (.node (221723, 19755) .leaf .leaf)) (.node (222127, 19788) (.node (222043, 19781) .leaf .leaf) (.node (222247, 19797) .leaf .leaf))) (.node (222527, 19819) (.node (222493, 19816) (.node (222367, 19809) .leaf .leaf) (.node (222499, 19817) .leaf .leaf)) (.node (222587, 19823) (.node (222553, 19821) .leaf .leaf) (.node (222601, 19824) .leaf .leaf)))) (.node (527843, 43664) (.node (222913, 19847) (.node (222773, 19834) (.node (222659, 19829) (.node (222647, 19828) .leaf .leaf) .leaf) (.node (222787, 19836) .leaf .leaf)) (.node (518699, 42957) (.node (223063, 19864) .leaf .leaf) (.node (525253, 43461) .leaf .leaf))) (.node (550447, 45354) (.node (545827, 45005) (.node (540041, 44572) .leaf .leaf) (.node (546587, 45061) .leaf .leaf)) (.node (550679, 45374) (.node (550577, 45364) .leaf .leaf) (.node (551269, 45420) .leaf .leaf))))) (.node (553681, 45602) (.node (552703, 45523) (.node (552491, 45510) (.node (552029, 45478) (.node (551483, 45434) (.node (551461, 45433) .leaf .leaf) .leaf) (.node (552379, 45503) .leaf .leaf)) (.node (552649, 45520) (.node (552527, 45514) .leaf .leaf) (.node (552677, 45522) .leaf .leaf))) (.node (553073, 45553) (.node (552751, 45528) (.node (552707, 45524) .leaf .leaf) (.node (553051, 45550) .leaf .leaf)) (.node (553249, 45568) (.node (553139, 45559) .leaf .leaf) (.node (553463, 45582) .leaf .leaf)))) (.node (1394021, 106670) (.node (555251, 45719) (.node (554573, 45665) (.node (554117, 45634) (.node (554087, 45632) .leaf .leaf) .leaf) (.node (554639, 45670) .leaf .leaf)) (.node (1361707, 104380) (.node (1332077, 102290) .leaf .leaf) (.node (1381187, 105771) .leaf .leaf))) (.node (3660367, 260736) (.node (1406033, 107527) (.node (1394089, 106675) .leaf .leaf) (.node (3651281, 260144) .leaf .leaf)) (.node (3660607, 260752) (.node (3660413, 260740) .leaf .leaf) (.node (9721721, 647385) .leaf .leaf)))))))))))

set_option maxRecDepth 32000 in set_option maxHeartbeats 4000000 in
private theorem evTree_eq_flatten : evTree.toListAcc [] = segEvsList.flatten := rfl

private theorem evTree_mem_nth {p idx : ℕ} (h : evTree.mem (p, idx) = true) :
    Nat.nth Nat.Prime idx = p := by
  have hmem : (p, idx) ∈ segEvsList.flatten := by
    rw [← evTree_eq_flatten]
    exact EvTree.mem_toList_of_mem h
  obtain ⟨L, hL, hev⟩ := List.mem_flatten.mp hmem
  obtain ⟨hpr, hpi⟩ := all_seg_evs_hold L hL (p, idx) hev
  dsimp only at hpr hpi
  rw [← hpi, Nat.primeCounting', Nat.nth_count hpr]

set_option maxRecDepth 32000 in
private def witList : List (ℕ × ℕ × ℕ) := [(1993, 545, 3929), (1997, 7388, 74903), (1999, 3225, 29753), (2003, 1396, 11597), (2011, 541, 3911), (2017, 3228, 29789), (2027, 1396, 11597), (2029, 540, 3907), (2039, 541, 3911), (2053, 3228, 29789), (2063, 545, 3929), (2069, 538, 3881), (2081, 17287, 191519), (2083, 538, 3881), (2087, 537, 3877), (2089, 542, 3917), (2099, 1398, 11621), (2111, 538, 3881), (2113, 3241, 29927), (2129, 530, 3821), (2131, 533, 3847), (2137, 3240, 29921), (2141, 3239, 29917), (2143, 7412, 75217), (2153, 3243, 29959), (2161, 7407, 75169), (2179, 1398, 11621), (2203, 1391, 11549), (2207, 3231, 29833), (2213, 526, 3779), (2221, 3241, 29927), (2237, 512, 3671), (2239, 3241, 29927), (2243, 1396, 11597), (2251, 525, 3769), (2267, 516, 3697), (2269, 7408, 75181), (2273, 3242, 29947), (2281, 7404, 75149), (2287, 1395, 11593), (2293, 525, 3769), (2297, 526, 3779), (2309, 1393, 11579), (2311, 526, 3779), (2333, 511, 3659), (2339, 492, 3527), (2341, 1393, 11579), (2347, 1398, 11621), (2351, 1397, 11617), (2357, 7436, 75503), (2371, 515, 3691), (2377, 512, 3671), (2381, 17461, 193573), (2383, 3262, 30161), (2389, 3249, 30047), (2393, 524, 3767), (2399, 523, 3761), (2411, 3254, 30097), (2417, 3253, 30091), (2423, 526, 3779), (2437, 3251, 30071), (2441, 3278, 30319), (2447, 525, 3769), (2459, 3278, 30319), (2467, 3275, 30293), (2473, 3252, 30089), (2477, 102291, 1332077), (2503, 484, 3461), (2521, 3257, 30113), (2531, 1396, 11597), (2539, 463, 3299), (2543, 1395, 11593), (2549, 1393, 11579), (2551, 1397, 11617), (2557, 485, 3463), (2579, 464, 3301), (2591, 473, 3359), (2593, 464, 3301), (2609, 3259, 30133), (2617, 472, 3347), (2621, 469, 3329), (2633, 470, 3331), (2647, 447, 3163), (2657, 448, 3167), (2659, 1391, 11549), (2663, 3254, 30097), (2671, 3251, 30071), (2677, 7501, 76213), (2683, 459, 3253), (2687, 472, 3347), (2689, 473, 3359), (2693, 466, 3313), (2699, 465, 3307), (2707, 466, 3313), (2711, 479, 3407), (2713, 7524, 76487), (2719, 487, 3469), (2729, 3286, 30427), (2731, 1405, 11701), (2741, 3290, 30469), (2749, 463, 3299), (2753, 1407, 11719), (2767, 479, 3407), (2777, 466, 3313), (2789, 469, 3329), (2791, 466, 3313), (2797, 465, 3307), (2801, 1407, 11719), (2803, 487, 3469), (2819, 466, 3313), (2833, 3289, 30467), (2837, 468, 3323), (2843, 473, 3359), (2851, 468, 3323), (2857, 473, 3359), (2861, 466, 3313), (2879, 459, 3253), (2887, 1400, 11657), (2897, 7546, 76753), (2903, 460, 3257), (2909, 7557, 76871), (2917, 460, 3257), (2927, 447, 3163), (2939, 456, 3221), (2953, 3291, 30491), (2957, 7561, 76913), (2963, 449, 3169), (2969, 452, 3191), (2971, 453, 3203), (2999, 444, 3119), (3001, 7564, 76949), (3011, 7564, 76949), (3019, 7565, 76961), (3023, 446, 3137), (3037, 443, 3109), (3041, 444, 3119), (3049, 7567, 76991), (3061, 7571, 77029), (3067, 445, 3121), (3079, 1397, 11617), (3083, 7569, 77017), (3089, 7575, 77081), (3109, 435, 3037), (3119, 2, 3), (3121, 439, 3067), (3137, 434, 3023), (3163, 383, 2647), (3167, 384, 2657), (3169, 427, 2963), (3181, 384, 2657), (3187, 1391, 11549), (3191, 428, 2969), (3203, 7, 17), (3209, 384, 2657), (3217, 7, 17), (3221, 6, 13), (3229, 7595, 77291), (3251, 3298, 30553), (3253, 9, 23), (3257, 8, 19), (3259, 7, 17), (3271, 8, 19), (3299, 15, 47), (3301, 376, 2579), (3307, 393, 2699), (3313, 392, 2693), (3319, 13, 41), (3323, 12, 37), (3329, 11, 31), (3331, 10, 29), (3343, 11, 31), (3347, 380, 2617), (3359, 377, 2591), (3361, 380, 2617), (3371, 11, 31), (3373, 10, 29), (3389, 13, 41), (3391, 1395, 11593), (3407, 395, 2711), (3413, 376, 2579), (3433, 19, 67), (3449, 22, 79), (3457, 1383, 11471), (3461, 368, 2503), (3463, 375, 2557), (3467, 18, 61), (3469, 17, 59), (3491, 22, 79), (3499, 3331, 30881), (3511, 26, 101), (3517, 1382, 11467), (3527, 346, 2339), (3529, 23, 83), (3533, 22, 79), (3539, 21, 73), (3541, 20, 71), (3547, 375, 2557), (3557, 3334, 30931), (3559, 19, 67), (3571, 1396, 11597), (3581, 21, 73), (3583, 20, 71), (3593, 3377, 31327), (3607, 24, 89), (3613, 23, 83), (3617, 22, 79), (3623, 21, 73), (3631, 22, 79), (3637, 21, 73), (3643, 368, 2503), (3659, 345, 2333), (3671, 332, 2237), (3673, 345, 2333), (3677, 24, 89), (3691, 27, 103), (3697, 336, 2267), (3701, 345, 2333), (3709, 346, 2339), (3719, 27, 103), (3727, 332, 2237), (3733, 27, 103), (3739, 336, 2267), (3761, 357, 2399), (3767, 34, 139), (3769, 29, 109), (3779, 30, 113), (3793, 3359, 31181), (3797, 36, 151), (3803, 357, 2399), (3821, 320, 2129), (3823, 39, 167), (3833, 3352, 31123), (3847, 49, 227), (3851, 42, 181), (3853, 41, 179), (3863, 320, 2129), (3877, 45, 197), (3881, 44, 193), (3889, 49, 227), (3907, 54, 251), (3911, 51, 233), (3917, 46, 199), (3919, 45, 197), (3923, 44, 193), (3929, 299, 1979), (3931, 1398, 11621), (3943, 299, 1979), (3947, 320, 2129), (3967, 51, 233), (3989, 60, 281), (4001, 61, 283), (4003, 60, 281), (4007, 59, 277), (4013, 58, 271), (4019, 63, 307), (4021, 56, 263), (4027, 55, 257), (4049, 282, 1831), (4051, 67, 331), (4057, 64, 311), (4073, 75, 379), (4079, 66, 317), (4091, 77, 389), (4093, 66, 317), (4099, 61, 283), (4111, 76, 383), (4127, 103, 563), (4129, 82, 421), (4133, 77, 389), (4139, 76, 383), (4153, 85, 439), (4157, 82, 421), (4159, 81, 419), (4177, 86, 443), (4201, 117, 643), (4211, 114, 619), (4217, 131, 739), (4219, 142, 821), (4229, 117, 643), (4231, 112, 613), (4241, 113, 617), (4243, 96, 503), (4253, 255, 1613), (4259, 112, 613), (4261, 95, 499), (4271, 96, 503), (4273, 93, 487), (4283, 90, 463), (4289, 95, 499), (4297, 90, 463), (4327, 179, 1063), (4337, 186, 1109), (4339, 153, 883), (4349, 154, 887), (4357, 185, 1103), (4363, 154, 887), (4373, 189, 1129), (4391, 1375, 11393), (4397, 1377, 11411), (4409, 1374, 11383), (4421, 3389, 31489), (4423, 1375, 11393), (4441, 1371, 11351), (4447, 1373, 11369), (4451, 3387, 31477), (4457, 1374, 11383), (4463, 1375, 11393), (4481, 1371, 11351), (4483, 3401, 31607), (4493, 7809, 79697), (4507, 3399, 31583), (4513, 1371, 11351), (4517, 7808, 79693), (4519, 1375, 11393), (4523, 3405, 31657), (4547, 7808, 79693), (4549, 3407, 31667), (4561, 1371, 11351), (4567, 1373, 11369), (4583, 1372, 11353), (4591, 1372, 11353), (4597, 3390, 31511), (4603, 3407, 31667), (4621, 1359, 11243), (4637, 3389, 31489), (4639, 1361, 11257), (4643, 1368, 11317), (4649, 1358, 11239), (4651, 7819, 79829), (4657, 1371, 11351), (4663, 1373, 11369), (4673, 1371, 11351), (4679, 1373, 11369), (4691, 3408, 31687), (4703, 1372, 11353), (4721, 1364, 11279), (4723, 1368, 11317), (4729, 1358, 11239), (4733, 3409, 31699), (4751, 1361, 11257), (4759, 1361, 11257), (4783, 3386, 31469), (4787, 1357, 11213), (4789, 7840, 80051), (4793, 1364, 11279), (4799, 1361, 11257), (4801, 1358, 11239), (4813, 1359, 11243), (4817, 1358, 11239), (4831, 1361, 11257), (4861, 1353, 11171), (4871, 1339, 11057), (4877, 1353, 11171), (4889, 1338, 11047), (4903, 1355, 11177), (4909, 1340, 11059), (4919, 1355, 11177), (4931, 1345, 11093), (4933, 1340, 11059), (4937, 1338, 11047), (4943, 1339, 11057), (4951, 1339, 11057), (4957, 1353, 11171), (4967, 1339, 11057), (4969, 1351, 11159), (4973, 7846, 80147), (4987, 1350, 11149), (4993, 1351, 11159), (4999, 7845, 80141), (5003, 1357, 11213), (5009, 7879, 80491), (5011, 1362, 11261), (5021, 7878, 80489), (5023, 1361, 11257), (5039, 7876, 80471), (5051, 1357, 11213), (5059, 1357, 11213), (5077, 1353, 11171), (5081, 1351, 11159), (5087, 7880, 80513), (5099, 1350, 11149), (5101, 3420, 31817), (5107, 1357, 11213), (5113, 7883, 80557), (5119, 7894, 80671), (5147, 1341, 11069), (5153, 1338, 11047), (5167, 1355, 11177), (5171, 1341, 11069), (5179, 1341, 11069), (5189, 1340, 11059), (5197, 1340, 11059), (5209, 1342, 11071), (5227, 3412, 31727), (5231, 3411, 31723), (5233, 1342, 11071), (5237, 1340, 11059), (5261, 7903, 80749), (5273, 3409, 31699), (5279, 7896, 80681), (5281, 3419, 31799), (5297, 7920, 80923), (5303, 3411, 31723), (5309, 7894, 80671), (5323, 1332, 10973), (5333, 1333, 10979), (5347, 1330, 10949), (5351, 1328, 10937), (5381, 1322, 10867), (5387, 1321, 10861), (5393, 1326, 10903), (5399, 1324, 10889), (5407, 1324, 10889), (5413, 1320, 10859), (5417, 1316, 10831), (5419, 1330, 10949), (5431, 7893, 80669), (5437, 1329, 10939), (5441, 7885, 80599), (5443, 1332, 10973), (5449, 42958, 518699), (5471, 7885, 80599), (5477, 1329, 10939), (5479, 1328, 10937), (5483, 1332, 10973), (5501, 1329, 10939), (5503, 1328, 10937), (5507, 1332, 10973), (5519, 1328, 10937), (5521, 7978, 81559), (5527, 3423, 31859), (5531, 3424, 31873), (5557, 1329, 10939), (5563, 1330, 10949), (5569, 18213, 202859), (5573, 1333, 10979), (5581, 1333, 10979), (5591, 1328, 10937), (5623, 3419, 31799), (5639, 18192, 202613), (5641, 3419, 31799), (5647, 3410, 31721), (5651, 1321, 10861), (5653, 1320, 10859), (5657, 1316, 10831), (5659, 1330, 10949), (5669, 1329, 10939), (5683, 1317, 10837), (5689, 1316, 10831), (5693, 1329, 10939), (5701, 1329, 10939), (5711, 3424, 31873), (5717, 1329, 10939), (5737, 1326, 10903), (5741, 1320, 10859), (5743, 8003, 81847), (5749, 1329, 10939), (5779, 7981, 81611), (5783, 8001, 81817), (5791, 8020, 82009), (5801, 8020, 82009), (5807, 3422, 31849), (5813, 1322, 10867), (5821, 1322, 10867), (5827, 1321, 10861), (5839, 8008, 81901), (5843, 1321, 10861), (5849, 1326, 10903), (5851, 1317, 10837), (5857, 1316, 10831), (5861, 1329, 10939), (5867, 1330, 10949), (5869, 1333, 10979), (5879, 1328, 10937), (5881, 3445, 32099), (5897, 8062, 82483), (5903, 1328, 10937), (5923, 1317, 10837), (5927, 8062, 82483), (5939, 1317, 10837), (5953, 1326, 10903), (5981, 1312, 10771), (5987, 1313, 10781), (6007, 1308, 10729), (6011, 1305, 10709), (6029, 1296, 10627), (6037, 1296, 10627), (6043, 1291, 10589), (6047, 1308, 10729), (6053, 1307, 10723), (6067, 1291, 10589), (6073, 1303, 10687), (6079, 1308, 10729), (6089, 1303, 10687), (6091, 1305, 10709), (6101, 1307, 10723), (6113, 1303, 10687), (6121, 1303, 10687), (6131, 1291, 10589), (6133, 1307, 10723), (6143, 1308, 10729), (6151, 1308, 10729), (6163, 1291, 10589), (6173, 1296, 10627), (6197, 8064, 82493), (6199, 8061, 82471), (6203, 1295, 10613), (6211, 1295, 10613), (6217, 1294, 10607), (6221, 1296, 10627), (6229, 1296, 10627), (6247, 8059, 82463), (6257, 1289, 10559), (6263, 8058, 82457), (6269, 1302, 10667), (6271, 1293, 10601), (6277, 1296, 10627), (6287, 1293, 10601), (6299, 1295, 10613), (6301, 1296, 10627), (6311, 1293, 10601), (6317, 1296, 10627), (6323, 1291, 10589), (6329, 1303, 10687), (6337, 1303, 10687), (6343, 1308, 10729), (6353, 1303, 10687), (6359, 1308, 10729), (6361, 3441, 32069), (6367, 3430, 31973), (6373, 1312, 10771), (6379, 1313, 10781), (6389, 1312, 10771), (6397, 1312, 10771), (6421, 1296, 10627), (6427, 1291, 10589), (6449, 1289, 10559), (6451, 1295, 10613), (6469, 18367, 204797), (6473, 1289, 10559), (6481, 1289, 10559), (6491, 8108, 83009), (6521, 1283, 10487), (6529, 1283, 10487), (6547, 3421, 31847), (6551, 1277, 10433), (6553, 1283, 10487), (6563, 1276, 10429), (6569, 1283, 10487), (6571, 1278, 10453), (6577, 8107, 83003), (6581, 8115, 83089), (6599, 1279, 10457), (6607, 1279, 10457), (6619, 1276, 10429), (6637, 8104, 82963), (6653, 1255, 10243), (6659, 18372, 204871), (6661, 8108, 83009), (6673, 1273, 10391), (6679, 8105, 82981), (6689, 1273, 10391), (6691, 8115, 83089), (6701, 8115, 83089), (6703, 1277, 10433), (6709, 1280, 10459), (6719, 1277, 10433), (6733, 8110, 83047), (6737, 1281, 10463), (6761, 1256, 10247), (6763, 8110, 83047), (6779, 1257, 10253), (6781, 1255, 10243), (6791, 8111, 83059), (6793, 1273, 10391), (6803, 43462, 525253), (6823, 1262, 10289), (6827, 1257, 10253), (6829, 1255, 10243), (6833, 1273, 10391), (6841, 1273, 10391), (6857, 1256, 10247), (6863, 8129, 83257), (6869, 1255, 10243), (6871, 3445, 32099), (6883, 8120, 83177), (6899, 1257, 10253), (6907, 1257, 10253), (6911, 18509, 206467), (6917, 1255, 10243), (6947, 1232, 10037), (6949, 1235, 10067), (6959, 1261, 10273), (6961, 1254, 10223), (6967, 1262, 10289), (6971, 1257, 10253), (6977, 1256, 10247), (6983, 3442, 32077), (6991, 3441, 32069), (6997, 1255, 10243), (7001, 1273, 10391), (7013, 1255, 10243), (7019, 3439, 32059), (7027, 3448, 32141), (7039, 3433, 32003), (7043, 3484, 32467), (7057, 1256, 10247), (7069, 1258, 10259), (7079, 1262, 10289), (7103, 1249, 10169), (7109, 1240, 10099), (7121, 1233, 10039), (7127, 1249, 10169), (7129, 1237, 10079), (7151, 8139, 83389), (7159, 8162, 83621), (7177, 8121, 83203), (7187, 8121, 83203), (7193, 104381, 1361707), (7207, 8121, 83203), (7211, 8139, 83389), (7213, 8153, 83537), (7219, 8155, 83561), (7229, 8155, 83561), (7237, 43665, 527843), (7243, 8154, 83557), (7247, 3443, 32083), (7253, 3442, 32077), (7283, 8153, 83537), (7297, 1228, 9967), (7307, 1229, 9973), (7309, 8155, 83561), (7321, 1228, 9967), (7331, 1229, 9973), (7333, 8154, 83557), (7349, 1223, 9923), (7351, 8167, 83689), (7369, 1198, 9719), (7393, 1188, 9623), (7411, 8123, 83219), (7417, 1190, 9631), (7433, 1161, 9391), (7451, 1148, 9277), (7457, 1152, 9311), (7459, 1162, 9397), (7477, 1154, 9323), (7481, 1152, 9311), (7487, 1155, 9337), (7489, 1161, 9391), (7499, 1162, 9397), (7507, 1162, 9397), (7517, 1159, 9371), (7523, 1162, 9397), (7529, 1161, 9391), (7537, 1161, 9391), (7541, 8167, 83689), (7547, 18537, 206887), (7549, 1184, 9587), (7559, 1192, 9649), (7561, 1188, 9623), (7573, 1184, 9587), (7577, 1188, 9623), (7583, 1185, 9601), (7589, 1187, 9619), (7591, 1199, 9721), (7603, 1186, 9613), (7607, 1199, 9721), (7621, 1187, 9619), (7639, 1192, 9649), (7643, 1189, 9629), (7649, 1188, 9623), (7669, 18630, 207953), (7673, 1190, 9631), (7681, 1190, 9631), (7687, 1192, 9649), (7691, 1189, 9629), (7699, 1189, 9629), (7703, 1185, 9601), (7717, 1184, 9587), (7723, 1189, 9629), (7727, 1185, 9601), (7741, 1184, 9587), (7753, 1190, 9631), (7757, 1184, 9587), (7759, 1185, 9601), (7789, 1159, 9371), (7793, 1161, 9391), (7817, 1157, 9343), (7823, 1149, 9281), (7829, 1154, 9323), (7841, 1157, 9343), (7853, 1150, 9283), (7867, 1132, 9133), (7873, 1131, 9127), (7877, 1150, 9283), (7879, 1149, 9281), (7883, 1148, 9277), (7901, 1150, 9283), (7907, 1151, 9293), (7919, 1147, 9257), (7927, 1147, 9257), (7933, 1150, 9283), (7937, 1157, 9343), (7949, 1150, 9283), (7951, 1149, 9281), (7963, 1151, 9293), (7993, 1117, 8999), (8009, 1119, 9007), (8011, 18713, 208931), (8017, 1117, 8999), (8039, 1110, 8929), (8053, 1116, 8971), (8059, 1111, 8933), (8069, 1116, 8971), (8081, 1073, 8623), (8087, 3424, 31873), (8089, 1113, 8951), (8093, 1109, 8923), (8101, 1109, 8923), (8111, 1110, 8929), (8117, 1109, 8923), (8123, 1122, 9029), (8147, 1070, 8597), (8161, 1071, 8599), (8167, 1072, 8609), (8171, 1070, 8597), (8179, 1070, 8597), (8191, 1072, 8609), (8209, 1063, 8527), (8219, 1060, 8501), (8221, 1067, 8563), (8231, 1061, 8513), (8233, 1071, 8599), (8237, 1074, 8627), (8243, 1070, 8597), (8263, 1061, 8513), (8269, 1067, 8563), (8273, 1071, 8599), (8287, 1061, 8513), (8291, 1068, 8573), (8293, 1074, 8627), (8297, 1073, 8623), (8311, 1072, 8609), (8317, 1074, 8627), (8329, 1071, 8599), (8353, 1066, 8543), (8363, 8214, 84247), (8369, 1066, 8543), (8377, 1066, 8543), (8387, 8194, 84053), (8389, 1065, 8539), (8419, 1054, 8429), (8423, 8214, 84247), (8429, 1052, 8419), (8431, 3427, 31907), (8443, 8193, 84047), (8447, 8204, 84163), (8461, 1052, 8419), (8467, 3427, 31907), (8501, 1030, 8219), (8513, 4, 7), (8521, 4, 7), (8527, 1029, 8209), (8537, 4, 7), (8539, 3, 5), (8543, 1046, 8353), (8563, 1031, 8221), (8573, 5, 11), (8581, 5, 11), (8597, 1023, 8147), (8599, 1024, 8161), (8609, 1025, 8167), (8623, 7, 17), (8627, 6, 13), (8629, 5, 11), (8641, 1025, 8167), (8647, 1024, 8161), (8663, 7, 17), (8669, 1023, 8147), (8677, 1023, 8147), (8681, 1025, 8167), (8689, 1025, 8167), (8693, 5, 11), (8699, 1031, 8221), (8707, 1031, 8221), (8713, 4, 7), (8719, 1029, 8209), (8731, 1031, 8221), (8737, 4, 7), (8741, 1030, 8219), (8747, 3, 5), (8753, 8253, 84697), (8761, 8246, 84629), (8779, 1031, 8221), (8783, 1029, 8209), (8803, 6, 13), (8807, 1024, 8161), (8819, 6, 13), (8821, 5, 11), (8831, 1024, 8161), (8837, 5, 11), (8839, 1029, 8209), (8849, 4, 7), (8861, 5, 11), (8863, 1029, 8209), (8867, 3, 5), (8887, 1024, 8161), (8893, 5, 11), (8923, 10, 29), (8929, 9, 23), (8933, 8, 19), (8941, 8, 19), (8951, 1017, 8089), (8963, 10, 29), (8969, 9, 23), (8971, 1012, 8053), (8999, 13, 41), (9001, 11, 31), (9007, 1008, 8009), (9011, 10, 29), (9013, 8, 19), (9029, 1022, 8123), (9041, 11, 31), (9043, 10, 29), (9049, 9, 23), (9059, 10, 29), (9067, 10, 29), (9091, 8267, 84859), (9103, 3421, 31847), (9109, 14, 43), (9127, 994, 7873), (9133, 17, 59), (9137, 15, 47), (9151, 994, 7873), (9157, 17, 59), (9161, 15, 47), (9173, 17, 59), (9181, 17, 59), (9187, 16, 53), (9199, 994, 7873), (9203, 16, 53), (9209, 15, 47), (9221, 17, 59), (9227, 16, 53), (9239, 994, 7873), (9241, 15, 47), (9257, 1000, 7919), (9277, 943, 7451), (9281, 20, 71), (9283, 18, 61), (9293, 19, 67), (9311, 21, 73), (9319, 21, 73), (9323, 946, 7477), (9337, 22, 79), (9341, 943, 7451), (9343, 988, 7817), (9349, 19, 67), (9371, 952, 7517), (9377, 22, 79), (9391, 24, 89), (9397, 23, 83), (9403, 952, 7517), (9413, 23, 83), (9419, 952, 7517), (9421, 943, 7451), (9431, 21, 73), (9433, 20, 71), (9437, 19, 67), (9439, 994, 7873), (9461, 943, 7451), (9463, 988, 7817), (9467, 18, 61), (9473, 1000, 7919), (9479, 994, 7873), (9491, 18, 61), (9497, 1000, 7919), (9511, 988, 7817), (9521, 20, 71), (9533, 943, 7451), (9539, 946, 7477), (9547, 946, 7477), (9551, 988, 7817), (9587, 958, 7549), (9601, 31, 127), (9613, 32, 131), (9619, 29, 109), (9623, 939, 7393), (9629, 28, 107), (9631, 941, 7417), (9643, 958, 7549), (9649, 27, 103), (9661, 28, 107), (9677, 32, 131), (9679, 939, 7393), (9689, 31, 127), (9697, 31, 127), (9719, 938, 7369), (9721, 965, 7591), (9733, 34, 139), (9739, 35, 149), (9743, 30, 113), (9749, 32, 131), (9767, 938, 7369), (9769, 965, 7591), (9781, 34, 139), (9787, 35, 149), (9791, 30, 113), (9803, 35, 149), (9811, 35, 149), (9817, 965, 7591), (9829, 34, 139), (9833, 965, 7591), (9839, 30, 113), (9851, 35, 149), (9857, 965, 7591), (9859, 29, 109), (9871, 30, 113), (9883, 35, 149), (9887, 30, 113), (9901, 34, 139), (9907, 35, 149), (9923, 37, 157), (9929, 36, 151), (9931, 35, 149), (9941, 34, 139), (9949, 34, 139), (9967, 930, 7297), (9973, 38, 163), (10007, 8322, 85513), (10009, 48, 223), (10037, 54, 251), (10039, 51, 233), (10061, 8315, 85429), (10067, 57, 269), (10069, 54, 251), (10079, 53, 241), (10091, 57, 269), (10093, 54, 251), (10099, 911, 7109), (10103, 51, 233), (10111, 51, 233), (10133, 8328, 85577), (10139, 57, 269), (10141, 54, 251), (10151, 53, 241), (10159, 53, 241), (10163, 911, 7109), (10169, 52, 239), (10177, 52, 239), (10181, 8349, 85819), (10193, 52, 239), (10211, 57, 269), (10223, 894, 6961), (10243, 62, 293), (10247, 60, 281), (10253, 63, 307), (10259, 59, 277), (10267, 59, 277), (10271, 894, 6961), (10273, 56, 263), (10289, 58, 271), (10301, 63, 307), (10303, 894, 6961), (10313, 58, 271), (10321, 58, 271), (10331, 59, 277), (10333, 105772, 1381187), (10337, 56, 263), (10343, 53, 241), (10357, 19169, 214483), (10369, 58, 271), (10391, 65, 313), (10399, 65, 313), (10427, 77, 389), (10429, 75, 379), (10433, 72, 359), (10453, 81, 419), (10457, 76, 383), (10459, 74, 373), (10463, 71, 353), (10477, 75, 379), (10487, 843, 6521), (10499, 77, 389), (10501, 75, 379), (10513, 76, 383), (10529, 83, 431), (10531, 77, 389), (10559, 87, 449), (10567, 87, 449), (10589, 91, 467), (10597, 91, 467), (10601, 90, 463), (10607, 809, 6217), (10613, 807, 6203), (10627, 100, 541), (10631, 809, 6217), (10639, 809, 6217), (10651, 100, 541), (10657, 90, 463), (10663, 809, 6217), (10667, 89, 461), (10687, 98, 521), (10691, 100, 541), (10709, 99, 523), (10711, 98, 521), (10723, 97, 509), (10729, 96, 503), (10733, 91, 467), (10739, 100, 541), (10753, 96, 503), (10771, 782, 5981), (10781, 783, 5987), (10789, 783, 5987), (10799, 110, 601), (10831, 122, 673), (10837, 120, 659), (10847, 122, 673), (10853, 120, 659), (10859, 119, 653), (10861, 114, 619), (10867, 709, 5381), (10883, 119, 653), (10889, 118, 647), (10891, 709, 5381), (10903, 711, 5393), (10909, 114, 619), (10937, 132, 743), (10939, 121, 661), (10949, 124, 683), (10957, 124, 683), (10973, 138, 787), (10979, 134, 757), (10987, 134, 757), (10993, 132, 743), (11003, 134, 757), (11027, 145, 829), (11047, 162, 953), (11057, 154, 887), (11059, 160, 941), (11069, 153, 883), (11071, 152, 881), (11083, 160, 941), (11087, 152, 881), (11093, 149, 859), (11113, 154, 887), (11117, 153, 883), (11119, 152, 881), (11131, 160, 941), (11149, 171, 1019), (11159, 665, 4969), (11161, 154, 887), (11171, 168, 997), (11173, 153, 883), (11177, 150, 863), (11197, 171, 1019), (11213, 643, 4787), (11239, 184, 1097), (11243, 180, 1069), (11251, 180, 1069), (11257, 179, 1063), (11261, 177, 1051), (11273, 179, 1063), (11279, 636, 4721), (11287, 636, 4721), (11299, 180, 1069), (11311, 184, 1097), (11317, 192, 1163), (11321, 179, 1063), (11329, 179, 1063), (11351, 189, 1129), (11353, 185, 1103), (11369, 202, 1231), (11383, 211, 1297), (11393, 233, 1471), (11399, 211, 1297), (11411, 212, 1301), (11423, 575, 4201), (11437, 214, 1307), (11443, 244, 1549), (11447, 575, 4201), (11467, 238, 1493), (11471, 216, 1321), (11483, 238, 1493), (11489, 217, 1327), (11491, 244, 1549), (11497, 213, 1303), (11503, 575, 4201), (11519, 216, 1321), (11527, 216, 1321), (11549, 294, 1931), (11551, 252, 1601), (11579, 257, 1621), (11587, 257, 1621), (11593, 274, 1759), (11597, 256, 1619), (11617, 344, 2311), (11621, 258, 1627), (11633, 344, 2311), (11657, 357, 2399), (11677, 409, 2803), (11681, 3368, 31249), (11689, 8359, 85931), (11699, 416, 2861), (11701, 399, 2731), (11717, 409, 2803), (11719, 402, 2753), (11731, 416, 2861), (11743, 44573, 540041), (11777, 3316, 30757), (11779, 3321, 30809), (11783, 3334, 30931), (11789, 3371, 31267), (11801, 3334, 30931), (11807, 3371, 31267), (11813, 3378, 31333), (11821, 3369, 31253), (11827, 3362, 31193), (11831, 3349, 31081), (11833, 3348, 31079), (11839, 3359, 31181), (11863, 3362, 31193), (11867, 3349, 31081), (11887, 3338, 30971), (11897, 3371, 31267), (11903, 3378, 31333), (11909, 3377, 31327), (11923, 3338, 30971), (11927, 3377, 31327), (11933, 3368, 31249), (11939, 3349, 31081), (11941, 3348, 31079), (11953, 3341, 31013), (11959, 3348, 31079), (11969, 3343, 31033), (11971, 8382, 86209), (11981, 3363, 31219), (11987, 3352, 31123), (12007, 3341, 31013), (12011, 3346, 31063), (12037, 3369, 31253), (12041, 3368, 31249), (12043, 3341, 31013), (12049, 3348, 31079), (12071, 3377, 31327), (12073, 3342, 31019), (12097, 3339, 30977), (12101, 3378, 31333), (12107, 3377, 31327), (12109, 3342, 31019), (12113, 3343, 31033), (12119, 3346, 31063), (12143, 3377, 31327), (12149, 3368, 31249), (12157, 8369, 86083), (12161, 3344, 31039), (12163, 3359, 31181), (12197, 3334, 30931), (12203, 3371, 31267), (12211, 3338, 30971), (12227, 3323, 30829), (12239, 3322, 30817), (12241, 3339, 30977), (12251, 3334, 30931), (12253, 3369, 31253), (12263, 3378, 31333), (12269, 3377, 31327), (12277, 3362, 31193), (12281, 3349, 31081), (12289, 3342, 31019), (12301, 8383, 86239), (12323, 3334, 30931), (12329, 3371, 31267), (12343, 3320, 30803), (12347, 3371, 31267), (12373, 3318, 30773), (12377, 3325, 30841), (12379, 3320, 30803), (12391, 3321, 30809), (12401, 3322, 30817), (12409, 3321, 30809), (12413, 3334, 30931), (12421, 3339, 30977), (12433, 3320, 30803), (12437, 3371, 31267), (12451, 3320, 30803), (12457, 3339, 30977), (12473, 3322, 30817), (12479, 3323, 30829), (12487, 3320, 30803), (12491, 3371, 31267), (12497, 3378, 31333), (12503, 3377, 31327), (12511, 3362, 31193), (12517, 8426, 86693), (12527, 3368, 31249), (12539, 3377, 31327), (12541, 3342, 31019), (12547, 3341, 31013), (12553, 3348, 31079), (12569, 3349, 31081), (12577, 3342, 31019), (12583, 3341, 31013), (12589, 3348, 31079), (12601, 3341, 31013), (12611, 3344, 31039), (12613, 3359, 31181), (12619, 8440, 86861), (12637, 3341, 31013), (12641, 3346, 31063), (12647, 3363, 31219), (12653, 3352, 31123), (12659, 8438, 86851), (12671, 3352, 31123), (12689, 3343, 31033), (12697, 3348, 31079), (12703, 3359, 31181), (12713, 3346, 31063), (12721, 3359, 31181), (12739, 3342, 31019), (12743, 3343, 31033), (12757, 3342, 31019), (12763, 3341, 31013), (12781, 3362, 31193), (12791, 3377, 31327), (12799, 3362, 31193), (12809, 3377, 31327), (12821, 3378, 31333), (12823, 8439, 86857), (12829, 3342, 31019), (12841, 19401, 217411), (12853, 3362, 31193), (12889, 3329, 30869), (12893, 3316, 30757), (12899, 3325, 30841), (12907, 3326, 30851), (12911, 3323, 30829), (12917, 3334, 30931), (12919, 3369, 31253), (12923, 3368, 31249), (12941, 3371, 31267), (12953, 3334, 30931), (12959, 3371, 31267), (12967, 3338, 30971), (12973, 3369, 31253), (12979, 3362, 31193), (12983, 3349, 31081), (13001, 3378, 31333), (13003, 19385, 217271), (13007, 3344, 31039), (13009, 3359, 31181), (13033, 3362, 31193), (13037, 3349, 31081), (13043, 3344, 31039), (13049, 3343, 31033), (13063, 3342, 31019), (13093, 3321, 30809), (13099, 3320, 30803), (13103, 3371, 31267), (13109, 3378, 31333), (13121, 3371, 31267), (13127, 3378, 31333), (13147, 3321, 30809), (13151, 3334, 30931), (13159, 3339, 30977), (13163, 3378, 31333), (13171, 3369, 31253), (13177, 3362, 31193), (13183, 8453, 87037), (13187, 3344, 31039), (13217, 3323, 30829), (13219, 3338, 30971), (13229, 3371, 31267), (13241, 3334, 30931), (13249, 3339, 30977), (13259, 3334, 30931), (13267, 3339, 30977), (13291, 3318, 30773), (13297, 3333, 30911), (13309, 3318, 30773), (13313, 3325, 30841), (13327, 3318, 30773), (13331, 3325, 30841), (13337, 3322, 30817), (13339, 3339, 30977), (13367, 3328, 30859), (13381, 3331, 30881), (13397, 3306, 30649), (13399, 3331, 30881), (13411, 3308, 30671), (13417, 3331, 30881), (13421, 3328, 30859), (13441, 3309, 30677), (13451, 3306, 30649), (13457, 3305, 30643), (13463, 3304, 30637), (13469, 3303, 30631), (13477, 3332, 30893), (13487, 3303, 30631), (13499, 3304, 30637), (13513, 3309, 30677), (13523, 3306, 30649), (13537, 3313, 30707), (13553, 19438, 217909), (13567, 106671, 1394021), (13577, 106676, 1394089), (13591, 3291, 30491), (13597, 3302, 30593), (13613, 3301, 30577), (13619, 3298, 30553), (13627, 3291, 30491), (13633, 3302, 30593), (13649, 3301, 30577), (13669, 3288, 30449), (13679, 8438, 86851), (13681, 3294, 30509), (13687, 3289, 30467), (13691, 3298, 30553), (13693, 8443, 86927), (13697, 8442, 86923), (13709, 8451, 87011), (13711, 3314, 30713), (13721, 45006, 545827), (13723, 8459, 87107), (13729, 3309, 30677), (13751, 19452, 218107), (13757, 8457, 87083), (13759, 8466, 87181), (13763, 3305, 30643), (13781, 8460, 87119), (13789, 3313, 30707), (13799, 8466, 87181), (13807, 3313, 30707), (13829, 8456, 87071), (13831, 8460, 87119), (13841, 8460, 87119), (13859, 8456, 87071), (13873, 8453, 87037), (13877, 8457, 87083), (13879, 8466, 87181), (13883, 8473, 87257), (13901, 8460, 87119), (13903, 8473, 87257), (13907, 8472, 87253), (13913, 3315, 30727), (13921, 8482, 87359), (13931, 3315, 30727), (13933, 3308, 30671), (13963, 8473, 87257), (13967, 8472, 87253), (13997, 3295, 30517), (13999, 8466, 87181), (14009, 3301, 30577), (14011, 3302, 30593), (14029, 3289, 30467), (14033, 3298, 30553), (14051, 3295, 30517), (14057, 3292, 30493), (14071, 3293, 30497), (14081, 3290, 30469), (14083, 3289, 30467), (14087, 3298, 30553), (14107, 3293, 30497), (14143, 8443, 86927), (14149, 8451, 87011), (14153, 8453, 87037), (14159, 8456, 87071), (14173, 8453, 87037), (14177, 8457, 87083), (14197, 8442, 86923), (14207, 8442, 86923), (14221, 8455, 87049), (14243, 3253, 30091), (14249, 3278, 30319), (14251, 8455, 87049), (14281, 3262, 30161), (14293, 3257, 30113), (14303, 3268, 30211), (14321, 3247, 30013), (14323, 3246, 30011), (14327, 3259, 30133), (14341, 3246, 30011), (14347, 3257, 30113), (14369, 3244, 29983), (14387, 8435, 86813), (14389, 8438, 86851), (14401, 45062, 546587), (14407, 8437, 86843), (14411, 3247, 30013), (14419, 647386, 9721721), (14423, 260145, 3651281), (14431, 3246, 30011), (14437, 3257, 30113), (14447, 3268, 30211), (14449, 3249, 30047), (14461, 3262, 30161), (14479, 8446, 86951), (14489, 8446, 86951), (14503, 19503, 218719), (14519, 19480, 218461), (14533, 8436, 86837), (14537, 19486, 218531), (14543, 3245, 29989), (14549, 3244, 29983), (14551, 8455, 87049), (14557, 3246, 30011), (14561, 3259, 30133), (14563, 3250, 30059), (14591, 3247, 30013), (14593, 3246, 30011), (14621, 8444, 86929), (14627, 8450, 86993), (14629, 8451, 87011), (14633, 8453, 87037), (14639, 8456, 87071), (14653, 8453, 87037), (14657, 8457, 87083), (14669, 8456, 87071), (14683, 8453, 87037), (14699, 8451, 87011), (14713, 8443, 86927), (14717, 8442, 86923), (14723, 3245, 29989), (14731, 19594, 219767), (14737, 8457, 87083), (14741, 8460, 87119), (14747, 8458, 87103), (14753, 3268, 30211), (14759, 3259, 30133), (14767, 3262, 30161), (14771, 3255, 30103), (14779, 3250, 30059), (14783, 3253, 30091), (14797, 3250, 30059), (14813, 3259, 30133), (14821, 3262, 30161), (14827, 3249, 30047), (14831, 3254, 30097), (14843, 3255, 30103), (14851, 3250, 30059), (14867, 3259, 30133), (14869, 3250, 30059), (14879, 3255, 30103), (14887, 3250, 30059), (14891, 3253, 30091), (14897, 3278, 30319), (14923, 3257, 30113), (14929, 3262, 30161), (14939, 3259, 30133), (14947, 3262, 30161), (14951, 3255, 30103), (14957, 3254, 30097), (14969, 3255, 30103), (14983, 3262, 30161), (15013, 8474, 87277), (15017, 3244, 29983), (15031, 8482, 87359), (15053, 3242, 29947), (15061, 8465, 87179), (15073, 8473, 87257), (15077, 3243, 29959), (15083, 8474, 87277), (15091, 8482, 87359), (15101, 8482, 87359), (15107, 8525, 87793), (15121, 8482, 87359), (15131, 3243, 29959), (15137, 8525, 87793), (15139, 8533, 87881), (15149, 8533, 87881), (15161, 8508, 87629), (15173, 8501, 87557), (15187, 8525, 87793), (15193, 8501, 87557), (15199, 8533, 87881), (15217, 8525, 87793), (15227, 3239, 29917), (15233, 3242, 29947), (15241, 8508, 87629), (15259, 3240, 29921), (15263, 3239, 29917), (15269, 3242, 29947), (15271, 8531, 87869), (15277, 8484, 87403), (15287, 8484, 87403), (15289, 8491, 87481), (15299, 3245, 29989), (15307, 8490, 87473), (15313, 19713, 221209), (15319, 19712, 221203), (15329, 3247, 30013), (15331, 3246, 30011), (15349, 19709, 221173), (15359, 3244, 29983), (15361, 45375, 550679), (15373, 19708, 221171), (15377, 45355, 550447), (15383, 3268, 30211), (15391, 3257, 30113), (15401, 3268, 30211), (15413, 8552, 88117), (15427, 45365, 550577), (15439, 19729, 221413), (15443, 8552, 88117), (15451, 8553, 88129), (15461, 8553, 88129), (15467, 19739, 221539), (15473, 3268, 30211), (15493, 8552, 88117), (15497, 19726, 221399), (15511, 8553, 88129), (15527, 45421, 551269), (15541, 19737, 221509), (15551, 19728, 221411), (15559, 45423, 551297), (15569, 19756, 221723), (15581, 3243, 29959), (15583, 8552, 88117), (15601, 19733, 221471), (15607, 19726, 221399), (15619, 19731, 221453), (15629, 3242, 29947), (15641, 3239, 29917), (15643, 8552, 88117), (15647, 45434, 551461), (15649, 45435, 551483), (15661, 19747, 221653), (15667, 19782, 222043), (15671, 3247, 30013), (15679, 45479, 552029), (15683, 8555, 88177), (15727, 3240, 29921), (15731, 3239, 29917), (15733, 19782, 222043), (15737, 19789, 222127), (15739, 19810, 222367), (15749, 3245, 29989), (15761, 19810, 222367), (15767, 3245, 29989), (15773, 3244, 29983), (15787, 19775, 221989), (15791, 3244, 29983), (15797, 3247, 30013), (15803, 107528, 1406033), (15809, 45504, 552379), (15817, 3246, 30011), (15823, 3257, 30113), (15859, 19798, 222247), (15877, 19809, 222361), (15881, 3242, 29947), (15887, 3243, 29959), (15889, 260741, 3660413), (15901, 8554, 88169), (15907, 260737, 3660367), (15913, 45515, 552527), (15919, 260753, 3660607), (15923, 3247, 30013), (15937, 19818, 222499), (15959, 3243, 29959), (15971, 3242, 29947), (15973, 45511, 552491), (15991, 8554, 88169), (16001, 3239, 29917), (16007, 3242, 29947), (16033, 3235, 29867), (16057, 3228, 29789), (16061, 3229, 29803), (16063, 3230, 29819), (16067, 3231, 29833), (16069, 3240, 29921), (16073, 3239, 29917), (16087, 3240, 29921), (16091, 3239, 29917), (16097, 3242, 29947), (16103, 3243, 29959), (16111, 45523, 552677), (16127, 3239, 29917), (16139, 45521, 552649), (16141, 19829, 222647), (16183, 3228, 29789), (16187, 3229, 29803), (16189, 3230, 29819), (16193, 3231, 29833), (16217, 3238, 29881), (16223, 3229, 29803), (16229, 45529, 552751), (16231, 3235, 29867), (16249, 45525, 552707), (16253, 19825, 222601), (16267, 19824, 222587), (16273, 3237, 29879), (16301, 19822, 222553), (16319, 3227, 29761), (16333, 19818, 222499), (16339, 3223, 29723), (16349, 19820, 222527), (16361, 19817, 222493), (16363, 3222, 29717), (16369, 45560, 553139), (16381, 3222, 29717), (16411, 3219, 29669), (16417, 3218, 29663), (16421, 45524, 552703), (16427, 45569, 553249), (16433, 19827, 222619), (16447, 45554, 553073), (16451, 19825, 222601), (16453, 3222, 29717), (16477, 19827, 222619), (16481, 19830, 222659), (16487, 45603, 553681), (16493, 8555, 88177), (16519, 3219, 29669), (16529, 45551, 553051), (16547, 3209, 29569), (16553, 3220, 29671), (16561, 19825, 222601), (16567, 3208, 29567), (16573, 3219, 29669), (16603, 3206, 29531), (16607, 3205, 29527), (16619, 3212, 29587), (16631, 8553, 88129), (16633, 3210, 29573), (16649, 19825, 222601), (16651, 3210, 29573), (16657, 45583, 553463), (16661, 3220, 29671), (16673, 3209, 29569), (16691, 3212, 29587), (16693, 19865, 223063), (16699, 3216, 29633), (16703, 3215, 29629), (16729, 3206, 29531), (16741, 3207, 29537), (16747, 3206, 29531), (16759, 3207, 29537), (16763, 3212, 29587), (16787, 3191, 29383), (16811, 3182, 29287), (16823, 3185, 29311), (16829, 3182, 29287), (16831, 3203, 29483), (16843, 3186, 29327), (16871, 3163, 29101), (16879, 3168, 29147), (16883, 3181, 29269), (16889, 3200, 29443), (16901, 3181, 29269), (16903, 3164, 29123), (16921, 45633, 554087), (16927, 45635, 554117), (16931, 3185, 29311), (16937, 3182, 29287), (16943, 3193, 29389), (16963, 8552, 88117), (16979, 3163, 29101), (16981, 8553, 88129), (16987, 3165, 29129), (16993, 3164, 29123), (17011, 8553, 88129), (17021, 3166, 29131), (17027, 3181, 29269), (17029, 3164, 29123), (17033, 3193, 29389), (17041, 3186, 29327), (17047, 3203, 29483), (17053, 3192, 29387), (17077, 3165, 29129), (17093, 3166, 29131), (17099, 3181, 29269), (17107, 19848, 222913), (17117, 3181, 29269), (17123, 3200, 29443), (17137, 19835, 222773), (17159, 3176, 29209), (17167, 19837, 222787), (17183, 3160, 29059), (17189, 3155, 29017), (17191, 3178, 29231), (17203, 19835, 222773), (17207, 3172, 29179), (17209, 45671, 554639), (17231, 3176, 29209), (17239, 45666, 554573), (17257, 3156, 29021), (17291, 3089, 28393), (17293, 3100, 28499), (17299, 3099, 28493), (17317, 3090, 28403), (17321, 19837, 222787), (17327, 19848, 222913), (17333, 3101, 28513), (17341, 3104, 28541), (17351, 3101, 28513), (17359, 3104, 28541), (17377, 3107, 28559), (17383, 3100, 28499), (17387, 3101, 28513), (17389, 45720, 555251)]

private def checkWits (n : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => n == 2001
  | (pn, m, pm) :: rest =>
    decide (0 < m) &&
    ((pm + pn) % (m + n) == 0) &&
    evTree.mem (pn, n - 1) &&
    evTree.mem (pm, m - 1) &&
    checkWits (n + 1) rest

set_option maxRecDepth 32000 in set_option maxHeartbeats 4000000 in
private theorem checkWits_ok : checkWits 301 witList = true := rfl

private theorem checkWits_sound (n0 : ℕ) (ws : List (ℕ × ℕ × ℕ)) (h : checkWits n0 ws = true) :
    ∀ n, n0 ≤ n → n ≤ 2000 →
      ∃ m, 0 < m ∧ (m + n) ∣ (Nat.nth Nat.Prime (m - 1) + Nat.nth Nat.Prime (n - 1)) := by
  induction ws generalizing n0 with
  | nil =>
    simp only [checkWits, beq_iff_eq] at h
    intro n hge hle; omega
  | cons w rest ih =>
    rcases w with ⟨pn, m, pm⟩
    simp only [checkWits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨hm0, hmod⟩, hpn⟩, hpm⟩, hrest⟩
    intro n hge hle
    by_cases heq : n = n0
    · subst heq
      refine ⟨m, hm0, ?_⟩
      rw [evTree_mem_nth hpm, evTree_mem_nth hpn]
      exact Nat.dvd_of_mod_eq_zero hmod
    · exact ih (n0 + 1) hrest n (by omega) hle

end OMA

theorem OMA.solution : OMA.R_OeisA247824_conjecture_1_R1_H1_R1.H2 := by
  intro n hlo hhi
  obtain ⟨m, hm0, hdvd⟩ := OMA.checkWits_sound 301 OMA.witList OMA.checkWits_ok n (by omega) hhi
  exact ⟨m, hm0, hdvd⟩
