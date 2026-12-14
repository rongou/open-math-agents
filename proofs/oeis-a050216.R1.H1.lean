import OMAReductions.R_oeis_a050216_R1

/-!
Source: https://oeis.org/A050216

Finite certificate for Brocard's bound `4 ≤ a n` on `2 ≤ n ≤ 200`:
- Certifies the first 201 primes `p_0 = 2 .. p_200 = 1229` via adjacency + small trial division.
- For each `2 ≤ n ≤ 200`, exhibits 4 explicit primes `q₁ < q₂ < q₃ < q₄` strictly between
  `pr n ^ 2` and `pr (n + 1) ^ 2` (all `< 1229^2 = 1,510,441`), checked by divisibility against `primes201`
  in 4 independent chunks of ≤ 50 rows.
- Concludes `4 ≤ Set.ncard {q | q.Prime ∧ pr n ^ 2 < q ∧ q < pr (n + 1) ^ 2}`.
-/

namespace OeisA050216Block200

private def primes201 : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
  53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
  127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
  199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
  283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379,
  383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
  467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571,
  577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
  661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761,
  769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863,
  877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977,
  983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069,
  1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187,
  1193, 1201, 1213, 1217, 1223, 1229
]

private def pAt (i : ℕ) : ℕ := primes201.getD i 0

private def smallPrime (n : ℕ) : Bool :=
  if n < 2 then false
  else if n ≤ 37 then decide n.Prime
  else (List.range 12).all (fun i => n % pAt i ≠ 0)

private theorem smallPrime_iff {n : ℕ} (hn : n < 1369) : smallPrime n = true ↔ n.Prime := by
  by_cases h2 : n < 2
  · simp only [smallPrime, h2, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro hp; have := hp.two_le; omega
  · by_cases h37 : n ≤ 37
    · simp [smallPrime, h2, h37]
    · simp only [smallPrime, h2, h37, ↓reduceIte, List.all_eq_true, List.mem_range, decide_eq_true_eq]
      constructor
      · intro h
        by_contra hnp
        have hsq := Nat.minFac_sq_le_self (n := n) (by omega) hnp
        have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
        have hle : n.minFac ≤ 36 := by
          by_contra! hgt
          have hmul := Nat.mul_le_mul hgt hgt
          rw [pow_two] at hsq
          omega
        have hmem : ∃ i < 12, pAt i = n.minFac := by
          have h37' : n.minFac ≤ 37 := by omega
          have hdec : ∀ m ≤ 37, m.Prime → ∃ i < 12, pAt i = m := by decide +kernel
          exact hdec n.minFac h37' hmp
        obtain ⟨i, hi, heq⟩ := hmem
        have hdvd : pAt i ∣ n := heq ▸ Nat.minFac_dvd n
        exact h i hi (Nat.mod_eq_zero_of_dvd hdvd)
      · intro hp i hi hmod
        have hdvd : pAt i ∣ n := Nat.dvd_of_mod_eq_zero hmod
        have hpi : 2 ≤ pAt i ∧ pAt i ≤ 37 := by
          have hdec : ∀ j < 12, 2 ≤ pAt j ∧ pAt j ≤ 37 := by decide +kernel
          exact hdec i hi
        rcases hp.eq_one_or_self_of_dvd (pAt i) hdvd with h1 | hself <;> omega

private def adjacent (i : ℕ) : Bool :=
  let a := pAt i
  let b := pAt (i + 1)
  decide (a < b ∧ b < 1369) && smallPrime b &&
    (List.range (b - a - 1)).all (fun j => !smallPrime (a + 1 + j))

private theorem allAdjacent : (List.range 200).all (fun i => adjacent i) = true := by decide +kernel

private theorem nth_prime_eq (i : ℕ) (hi : i < 201) : Nat.nth Nat.Prime i = pAt i := by
  induction i with
  | zero => rw [Nat.nth_prime_zero_eq_two]; decide
  | succ i ih =>
    have h := List.all_eq_true.mp allAdjacent i (List.mem_range.mpr (by omega))
    obtain ⟨⟨⟨hlt, hbound⟩, hprime⟩, hs⟩ := (show
        ((pAt i < pAt (i + 1) ∧ pAt (i + 1) < 1369) ∧
          smallPrime (pAt (i + 1)) = true) ∧
        (List.range (pAt (i + 1) - pAt i - 1)).all
          (fun j => !smallPrime (pAt i + 1 + j)) = true by
      simpa only [adjacent, Bool.and_eq_true, decide_eq_true_eq] using h)
    have hp := (smallPrime_iff hbound).1 hprime
    have hi' := ih (by omega)
    have hinc : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i + 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
    rw [hi'] at hinc
    apply le_antisymm
    · by_contra! hlt'
      exact hlt.not_ge (hi' ▸ Nat.le_nth_of_lt_nth_succ hlt' hp)
    · by_contra! hlt'
      let q := Nat.nth Nat.Prime (i + 1)
      have hq : q.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
      have hpast : pAt i < q := hinc
      have hbefore : q < pAt (i + 1) := hlt'
      have eq : pAt i + 1 + (q - pAt i - 1) = q := by omega
      have mem : q - pAt i - 1 < pAt (i + 1) - pAt i - 1 := by omega
      have hx := List.all_eq_true.mp hs _ (List.mem_range.mpr mem)
      have hqbound : q < 1369 := hbefore.trans hbound
      have hfast : smallPrime q = true := (smallPrime_iff hqbound).2 hq
      simp [eq, hfast] at hx

private def isPrime1510k (q : ℕ) : Bool :=
  if q ≤ 1229 then smallPrime q
  else (List.range 201).all (fun i => q % pAt i ≠ 0)

private theorem isPrime1510k_sound {q : ℕ} (hq : q < 1510441)
    (h : isPrime1510k q = true) : q.Prime := by
  by_cases hle : q ≤ 1229
  · simp only [isPrime1510k, hle, ↓reduceIte] at h
    exact (smallPrime_iff (by omega)).1 h
  · simp only [isPrime1510k, hle, ↓reduceIte, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    by_contra hnp
    have hsq := Nat.minFac_sq_le_self (n := q) (by omega) hnp
    have hmp : q.minFac.Prime := Nat.minFac_prime (by omega)
    have hlt1229 : q.minFac < 1229 := by
      by_contra! hge
      have hmul := Nat.mul_le_mul hge hge
      rw [pow_two] at hsq
      omega
    have hidx : Nat.count Nat.Prime q.minFac < 200 := by
      have h200 : Nat.nth Nat.Prime 200 = 1229 := by
        rw [nth_prime_eq 200 (by omega)]; decide
      by_contra! hge
      have hmono := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hge
      rw [h200, Nat.nth_count hmp] at hmono
      omega
    have heq : pAt (Nat.count Nat.Prime q.minFac) = q.minFac := by
      rw [← nth_prime_eq (Nat.count Nat.Prime q.minFac) (by omega), Nat.nth_count hmp]
    have hdvd : pAt (Nat.count Nat.Prime q.minFac) ∣ q := heq.symm ▸ Nat.minFac_dvd q
    exact h (Nat.count Nat.Prime q.minFac) (by omega) (Nat.mod_eq_zero_of_dvd hdvd)

private def witnesses : List (ℕ × ℕ × ℕ × ℕ) := [
  (11, 13, 17, 19),
  (29, 31, 37, 41),
  (53, 59, 61, 67),
  (127, 131, 137, 139),
  (173, 179, 181, 191),
  (293, 307, 311, 313),
  (367, 373, 379, 383),
  (541, 547, 557, 563),
  (853, 857, 859, 863),
  (967, 971, 977, 983),
  (1373, 1381, 1399, 1409),
  (1693, 1697, 1699, 1709),
  (1861, 1867, 1871, 1873),
  (2213, 2221, 2237, 2239),
  (2819, 2833, 2837, 2843),
  (3491, 3499, 3511, 3517),
  (3727, 3733, 3739, 3761),
  (4493, 4507, 4513, 4517),
  (5051, 5059, 5077, 5081),
  (5333, 5347, 5351, 5381),
  (6247, 6257, 6263, 6269),
  (6899, 6907, 6911, 6917),
  (7927, 7933, 7937, 7949),
  (9413, 9419, 9421, 9431),
  (10211, 10223, 10243, 10247),
  (10613, 10627, 10631, 10639),
  (11467, 11471, 11483, 11489),
  (11887, 11897, 11903, 11909),
  (12781, 12791, 12799, 12809),
  (16139, 16141, 16183, 16187),
  (17167, 17183, 17189, 17191),
  (18773, 18787, 18793, 18797),
  (19333, 19373, 19379, 19381),
  (22229, 22247, 22259, 22271),
  (22807, 22811, 22817, 22853),
  (24659, 24671, 24677, 24683),
  (26573, 26591, 26597, 26627),
  (27893, 27901, 27917, 27919),
  (29947, 29959, 29983, 29989),
  (32051, 32057, 32059, 32063),
  (32771, 32779, 32783, 32789),
  (36493, 36497, 36523, 36527),
  (37253, 37273, 37277, 37307),
  (38821, 38833, 38839, 38851),
  (39607, 39619, 39623, 39631),
  (44531, 44533, 44537, 44543),
  (49739, 49741, 49747, 49757),
  (51539, 51551, 51563, 51577),
  (52453, 52457, 52489, 52501),
  (54293, 54311, 54319, 54323),
  (57131, 57139, 57143, 57149),
  (58099, 58109, 58111, 58129),
  (63029, 63031, 63059, 63067),
  (66067, 66071, 66083, 66089),
  (69191, 69193, 69197, 69203),
  (72367, 72379, 72383, 72421),
  (73453, 73459, 73471, 73477),
  (76733, 76753, 76757, 76771),
  (78977, 78979, 78989, 79031),
  (80107, 80111, 80141, 80147),
  (85853, 85889, 85903, 85909),
  (94253, 94261, 94273, 94291),
  (96731, 96737, 96739, 96749),
  (97973, 97987, 98009, 98011),
  (100493, 100501, 100511, 100517),
  (109567, 109579, 109583, 109589),
  (113591, 113621, 113623, 113647),
  (120413, 120427, 120431, 120473),
  (121843, 121853, 121867, 121883),
  (124633, 124643, 124669, 124673),
  (128903, 128923, 128939, 128941),
  (134699, 134707, 134731, 134741),
  (139133, 139169, 139177, 139187),
  (143651, 143653, 143669, 143677),
  (146701, 146719, 146743, 146749),
  (151337, 151339, 151343, 151357),
  (157627, 157637, 157639, 157649),
  (160807, 160813, 160817, 160829),
  (167309, 167311, 167317, 167329),
  (175573, 175601, 175621, 175631),
  (177257, 177269, 177283, 177301),
  (185767, 185789, 185797, 185813),
  (187507, 187513, 187531, 187547),
  (192737, 192743, 192749, 192757),
  (196271, 196277, 196279, 196291),
  (201611, 201623, 201629, 201653),
  (208877, 208889, 208891, 208907),
  (212557, 212561, 212573, 212579),
  (214373, 214381, 214391, 214399),
  (218107, 218111, 218117, 218131),
  (229459, 229469, 229487, 229499),
  (237173, 237179, 237203, 237217),
  (241093, 241117, 241127, 241141),
  (249017, 249037, 249059, 249079),
  (253013, 253049, 253063, 253081),
  (259099, 259121, 259123, 259151),
  (271451, 271463, 271471, 271483),
  (273551, 273569, 273601, 273613),
  (292693, 292703, 292709, 292711),
  (299213, 299239, 299261, 299281),
  (310273, 310283, 310291, 310313),
  (316991, 317003, 317011, 317021),
  (323767, 323789, 323797, 323801),
  (326057, 326063, 326083, 326087),
  (332933, 332947, 332951, 332987),
  (344587, 344599, 344611, 344621),
  (351653, 351661, 351667, 351691),
  (358811, 358829, 358847, 358859),
  (361211, 361213, 361217, 361219),
  (368453, 368471, 368491, 368507),
  (375773, 375779, 375787, 375799),
  (380707, 380713, 380729, 380753),
  (383171, 383179, 383219, 383221),
  (398171, 398207, 398213, 398219),
  (410899, 410903, 410929, 410953),
  (413461, 413477, 413521, 413527),
  (418631, 418633, 418637, 418657),
  (426421, 426427, 426469, 426487),
  (434293, 434297, 434303, 434311),
  (436957, 436963, 436967, 436973),
  (452953, 452957, 452983, 452989),
  (458333, 458357, 458363, 458377),
  (466517, 466537, 466547, 466553),
  (477497, 477511, 477517, 477523),
  (491417, 491423, 491429, 491461),
  (502687, 502699, 502703, 502717),
  (516973, 516977, 516979, 516991),
  (528559, 528611, 528623, 528629),
  (537307, 537331, 537343, 537347),
  (546137, 546149, 546151, 546173),
  (552053, 552059, 552089, 552091),
  (564013, 564017, 564041, 564049),
  (573101, 573107, 573109, 573119),
  (579133, 579179, 579197, 579199),
  (591377, 591391, 591403, 591407),
  (597539, 597551, 597559, 597577),
  (619373, 619391, 619397, 619471),
  (635249, 635251, 635263, 635267),
  (654491, 654499, 654509, 654527),
  (657743, 657779, 657793, 657809),
  (674057, 674059, 674071, 674083),
  (677333, 677357, 677371, 677387),
  (683933, 683939, 683957, 683983),
  (687277, 687289, 687299, 687307),
  (703943, 703949, 703957, 703981),
  (727613, 727621, 727633, 727667),
  (734471, 734473, 734477, 734479),
  (737887, 737897, 737921, 737927),
  (744791, 744811, 744817, 744823),
  (769147, 769151, 769159, 769169),
  (776173, 776177, 776179, 776183),
  (779693, 779699, 779707, 779731),
  (786803, 786823, 786829, 786833),
  (822667, 822671, 822673, 822683),
  (829949, 829967, 829979, 829987),
  (844601, 844603, 844609, 844619),
  (863047, 863081, 863087, 863119),
  (877997, 878011, 878021, 878023),
  (885487, 885497, 885503, 885509),
  (896837, 896867, 896879, 896897),
  (908213, 908221, 908233, 908249),
  (935093, 935107, 935113, 935147),
  (942847, 942853, 942857, 942859),
  (954539, 954571, 954599, 954619),
  (966293, 966307, 966313, 966319),
  (982087, 982097, 982099, 982103),
  (994013, 994027, 994039, 994051),
  (1018091, 1018097, 1018109, 1018123),
  (1026197, 1026199, 1026217, 1026227),
  (1038383, 1038391, 1038409, 1038421),
  (1042451, 1042469, 1042487, 1042519),
  (1062977, 1062979, 1062989, 1063001),
  (1067137, 1067147, 1067159, 1067167),
  (1079527, 1079531, 1079539, 1079569),
  (1100419, 1100441, 1100443, 1100447),
  (1104613, 1104619, 1104659, 1104661),
  (1125739, 1125763, 1125767, 1125793),
  (1129991, 1130011, 1130023, 1130039),
  (1142773, 1142777, 1142783, 1142789),
  (1181573, 1181581, 1181611, 1181617),
  (1190291, 1190311, 1190347, 1190359),
  (1194659, 1194667, 1194671, 1194679),
  (1203421, 1203437, 1203443, 1203457),
  (1216619, 1216681, 1216693, 1216711),
  (1229897, 1229903, 1229911, 1229939),
  (1247693, 1247699, 1247737, 1247759),
  (1261133, 1261157, 1261171, 1261177),
  (1274671, 1274701, 1274719, 1274723),
  (1324819, 1324831, 1324837, 1324849),
  (1329437, 1329439, 1329457, 1329479),
  (1352597, 1352599, 1352627, 1352641),
  (1371259, 1371263, 1371301, 1371343),
  (1394777, 1394821, 1394831, 1394849),
  (1408987, 1408991, 1408993, 1408999),
  (1423259, 1423273, 1423277, 1423283),
  (1442411, 1442429, 1442437, 1442453),
  (1471397, 1471403, 1471409, 1471411),
  (1481099, 1481113, 1481143, 1481153),
  (1495751, 1495771, 1495777, 1495783)
]

private def checkRow (k : ℕ) : Bool :=
  let lo := pAt (k + 1) * pAt (k + 1)
  let hi := pAt (k + 2) * pAt (k + 2)
  let (q1, q2, q3, q4) := witnesses.getD k (0, 0, 0, 0)
  decide (lo < q1 ∧ q1 < q2 ∧ q2 < q3 ∧ q3 < q4 ∧ q4 < hi ∧ hi ≤ 1510441) &&
    isPrime1510k q1 && isPrime1510k q2 && isPrime1510k q3 && isPrime1510k q4

private theorem check_0 : (List.range 50).all (fun j => checkRow j) = true := by decide +kernel
private theorem check_50 : (List.range 50).all (fun j => checkRow (50 + j)) = true := by decide +kernel
private theorem check_100 : (List.range 50).all (fun j => checkRow (100 + j)) = true := by decide +kernel
private theorem check_150 : (List.range 49).all (fun j => checkRow (150 + j)) = true := by decide +kernel

private theorem checkRow_true (k : ℕ) (hk : k < 199) : checkRow k = true := by
  by_cases h0 : k < 50
  · exact List.all_eq_true.mp check_0 k (List.mem_range.mpr h0)
  · by_cases h1 : k < 100
    · have h := List.all_eq_true.mp check_50 (k - 50) (List.mem_range.mpr (by omega))
      rwa [show 50 + (k - 50) = k by omega] at h
    · by_cases h2 : k < 150
      · have h := List.all_eq_true.mp check_100 (k - 100) (List.mem_range.mpr (by omega))
        rwa [show 100 + (k - 100) = k by omega] at h
      · have h := List.all_eq_true.mp check_150 (k - 150) (List.mem_range.mpr (by omega))
        rwa [show 150 + (k - 150) = k by omega] at h

private theorem four_le_ncard {S : Set ℕ} (hfin : S.Finite)
    {q1 q2 q3 q4 : ℕ} (h12 : q1 < q2) (h23 : q2 < q3) (h34 : q3 < q4)
    (hq1 : q1 ∈ S) (hq2 : q2 ∈ S) (hq3 : q3 ∈ S) (hq4 : q4 ∈ S) : 4 ≤ S.ncard := by
  let T : Finset ℕ := {q1, q2, q3, q4}
  have hsub : (T : Set ℕ) ⊆ S := by
    intro x hx
    simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard : T.card = 4 := by
    dsimp [T]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp; omega
    · simp; omega
    · simp; omega
  have hle := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset, hcard] at hle
  exact hle

end OeisA050216Block200

theorem OMA.solution : OMA.R_oeis_a050216_R1.H1 := by
  intro n hn2 hn200
  have hne0 : n ≠ 0 := by omega
  simp only [OMA.S_oeis_a050216.a, hne0, ↓reduceIte]
  let k := n - 2
  have hk : k < 199 := by dsimp [k]; omega
  have hchk := OeisA050216Block200.checkRow_true k hk
  obtain ⟨q1, q2, q3, q4, hw⟩ :
      ∃ q1 q2 q3 q4, OeisA050216Block200.witnesses.getD k (0, 0, 0, 0) = (q1, q2, q3, q4) := by
    rcases OeisA050216Block200.witnesses.getD k (0, 0, 0, 0) with ⟨q1, q2, q3, q4⟩
    exact ⟨q1, q2, q3, q4, rfl⟩
  have hparts : (OeisA050216Block200.pAt (k + 1) * OeisA050216Block200.pAt (k + 1) < q1 ∧
      q1 < q2 ∧ q2 < q3 ∧ q3 < q4 ∧
      q4 < OeisA050216Block200.pAt (k + 2) * OeisA050216Block200.pAt (k + 2) ∧
      OeisA050216Block200.pAt (k + 2) * OeisA050216Block200.pAt (k + 2) ≤ 1510441) ∧
      OeisA050216Block200.isPrime1510k q1 = true ∧
      OeisA050216Block200.isPrime1510k q2 = true ∧
      OeisA050216Block200.isPrime1510k q3 = true ∧
      OeisA050216Block200.isPrime1510k q4 = true := by
    simpa only [OeisA050216Block200.checkRow, hw, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hchk
  rcases hparts with ⟨⟨hlo, h12, h23, h34, hhi, hbound⟩, hp1, hp2, hp3, hp4⟩
  have hpr1 : OMA.S_oeis_a050216.pr n = OeisA050216Block200.pAt (k + 1) := by
    unfold OMA.S_oeis_a050216.pr
    rw [show n - 1 = k + 1 by dsimp [k]; omega]
    exact OeisA050216Block200.nth_prime_eq (k + 1) (by omega)
  have hpr2 : OMA.S_oeis_a050216.pr (n + 1) = OeisA050216Block200.pAt (k + 2) := by
    unfold OMA.S_oeis_a050216.pr
    rw [show n + 1 - 1 = k + 2 by dsimp [k]; omega]
    exact OeisA050216Block200.nth_prime_eq (k + 2) (by omega)
  have hfin : {q : ℕ | q.Prime ∧ OMA.S_oeis_a050216.pr n ^ 2 < q ∧
      q < OMA.S_oeis_a050216.pr (n + 1) ^ 2}.Finite :=
    (Set.finite_lt_nat (OMA.S_oeis_a050216.pr (n + 1) ^ 2)).subset (fun _ hq => hq.2.2)
  apply OeisA050216Block200.four_le_ncard hfin h12 h23 h34
  · refine ⟨OeisA050216Block200.isPrime1510k_sound (by omega) hp1, ?_, ?_⟩
    · rw [hpr1, pow_two]; omega
    · rw [hpr2, pow_two]; omega
  · refine ⟨OeisA050216Block200.isPrime1510k_sound (by omega) hp2, ?_, ?_⟩
    · rw [hpr1, pow_two]; omega
    · rw [hpr2, pow_two]; omega
  · refine ⟨OeisA050216Block200.isPrime1510k_sound (by omega) hp3, ?_, ?_⟩
    · rw [hpr1, pow_two]; omega
    · rw [hpr2, pow_two]; omega
  · refine ⟨OeisA050216Block200.isPrime1510k_sound (by omega) hp4, ?_, ?_⟩
    · rw [hpr1, pow_two]; omega
    · rw [hpr2, pow_two]; omega
