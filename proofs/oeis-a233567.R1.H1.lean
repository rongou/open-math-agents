import OMAReductions.R_oeis_a233567_R1
import Mathlib.NumberTheory.LucasPrimality

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313]

private lemma smallPrimes_cover : ∀ q < 317, q.Prime → q ∈ smallPrimes := by decide +kernel

private def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && smallPrimes.all (fun q => decide (p < q * q ∨ p % q ≠ 0))

private lemma isPrimeB_sound (p : ℕ) (hp : p < 100489) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨hp2, hall⟩
  by_contra hnp
  have h1 : p ≠ 1 := by omega
  have hmf : p.minFac.Prime := Nat.minFac_prime h1
  have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hlt : p.minFac < 317 := by nlinarith
  have hmem : p.minFac ∈ smallPrimes := smallPrimes_cover p.minFac hlt hmf
  have hq := hall p.minFac hmem
  have hdvd : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
  rcases hq with hlt2 | hne
  · nlinarith
  · exact hne hdvd

private def powMod : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powMod fuel a (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 1 then (sq * (a % m)) % m else sq

private lemma powMod_eq : ∀ (fuel a e m : ℕ), e < 2 ^ fuel → powMod fuel a e m = a ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro a e m he
    have : e = 0 := by omega
    subst this; simp [powMod]
  | succ fuel ih =>
    intro a e m he
    simp only [powMod]
    split_ifs with he0 hodd
    · subst he0; simp
    · have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih a (e / 2) m hlt]
      have heq : e = e / 2 + e / 2 + 1 := by omega
      conv_rhs => rw [heq, pow_add, pow_add, pow_one]
      simp only [Nat.mul_mod, Nat.mod_mod]
    · have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih a (e / 2) m hlt]
      have heq : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [heq, pow_add]
      simp only [Nat.mul_mod, Nat.mod_mod]

private def stripOne : ℕ → ℕ → ℕ → ℕ
  | 0, n, _ => n
  | fuel + 1, n, q => if q ≤ 1 then n else if n % q = 0 then stripOne fuel (n / q) q else n

private lemma stripOne_dvd_preserved : ∀ (fuel n q r : ℕ), r.Prime → q.Prime → r ≠ q → r ∣ n →
    r ∣ stripOne fuel n q := by
  intro fuel
  induction fuel with
  | zero => intro n q r _ _ _ h; exact h
  | succ fuel ih =>
    intro n q r hr hq hne hdvd
    simp only [stripOne]
    split_ifs with hq1 hmod
    · exact hdvd
    · apply ih (n / q) q r hr hq hne
      have hmul : q * (n / q) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
      rw [← hmul] at hdvd
      rcases hr.dvd_mul.mp hdvd with hrq | hrdiv
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hq).mp hrq) hne
      · exact hrdiv
    · exact hdvd

private def stripAll : ℕ → List ℕ → ℕ
  | n, [] => n
  | n, q :: qs => stripAll (stripOne 32 n q) qs

private lemma stripAll_eq_one_mem : ∀ (qs : List ℕ) (n r : ℕ),
    (∀ q ∈ qs, q.Prime) → r.Prime → r ∣ n → stripAll n qs = 1 → r ∈ qs := by
  intro qs
  induction qs with
  | nil =>
    intro n r _ hr hdvd h1
    simp only [stripAll] at h1
    rw [h1] at hdvd
    exact absurd hdvd hr.not_dvd_one
  | cons q tl ih =>
    intro n r hqs hr hdvd h1
    simp only [stripAll] at h1
    by_cases hrq : r = q
    · subst hrq; exact List.mem_cons_self ..
    · right
      have hq : q.Prime := hqs q (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, x.Prime := fun x hx => hqs x (List.mem_cons_of_mem q hx)
      exact ih (stripOne 32 n q) r htl hr (stripOne_dvd_preserved 32 n q r hr hq hrq hdvd) h1

private def checkPrattNode (proved : List ℕ) (P a : ℕ) (qs : List ℕ) : Bool :=
  decide (2 ≤ P ∧ P < 2 ^ 32 ∧ powMod 32 a (P - 1) P = 1 ∧ stripAll (P - 1) qs = 1) &&
    qs.all (fun q =>
      ((decide (q < 100489) && isPrimeB q) || proved.contains q) &&
        decide (powMod 32 a ((P - 1) / q) P ≠ 1))

private lemma checkPrattNode_sound (proved : List ℕ) (hproved : ∀ x ∈ proved, x.Prime)
    (P a : ℕ) (qs : List ℕ) (h : checkPrattNode proved P a qs = true) : P.Prime := by
  simp only [checkPrattNode, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.contains_eq_mem] at h
  rcases h with ⟨⟨hP2, hP32, hpow1, hstrip⟩, hqs⟩
  haveI : NeZero P := ⟨by omega⟩
  have hqs_prime : ∀ q ∈ qs, q.Prime := by
    intro q hq
    rcases (hqs q hq).1 with ⟨hlt, hpb⟩ | hmem
    · exact isPrimeB_sound q hlt hpb
    · exact hproved q hmem
  have h1mod : a ^ (P - 1) % P = 1 := by
    rw [← powMod_eq 32 a (P - 1) P (by omega)]; exact hpow1
  have ha1 : (a : ZMod P) ^ (P - 1) = 1 := by
    have hcast : ((a ^ (P - 1) : ℕ) : ZMod P) = ((1 : ℕ) : ZMod P) := by
      rw [ZMod.natCast_eq_natCast_iff', h1mod, Nat.mod_eq_of_lt (by omega : 1 < P)]
    simpa using hcast
  apply lucas_primality P (a : ZMod P) ha1
  intro q hq hqdvd heq
  have hqmem : q ∈ qs := stripAll_eq_one_mem qs (P - 1) q hqs_prime hq hqdvd hstrip
  have hne : powMod 32 a ((P - 1) / q) P ≠ 1 := (hqs q hqmem).2
  have hmod : a ^ ((P - 1) / q) % P = 1 := by
    have hcast : ((a ^ ((P - 1) / q) : ℕ) : ZMod P) = ((1 : ℕ) : ZMod P) := by simpa using heq
    rw [ZMod.natCast_eq_natCast_iff'] at hcast
    rwa [Nat.mod_eq_of_lt (by omega : 1 < P)] at hcast
  have hlt : (P - 1) / q < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  rw [powMod_eq 32 a ((P - 1) / q) P hlt] at hne
  exact hne hmod

private def checkPrattChain : List ℕ → List (ℕ × ℕ × List ℕ) → Bool
  | _, [] => true
  | proved, (P, a, qs) :: rest =>
    checkPrattNode proved P a qs && checkPrattChain (P :: proved) rest

private lemma checkPrattChain_sound : ∀ (chain : List (ℕ × ℕ × List ℕ)) (proved : List ℕ),
    (∀ x ∈ proved, x.Prime) →
    checkPrattChain proved chain = true →
    ∀ node ∈ chain, node.1.Prime := by
  intro chain
  induction chain with
  | nil => intro _ _ _ _ h; cases h
  | cons hd tl ih =>
    rcases hd with ⟨P, a, qs⟩
    intro proved hproved h node hmem
    simp only [checkPrattChain, Bool.and_eq_true] at h
    have hP : P.Prime := checkPrattNode_sound proved hproved P a qs h.1
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact hP
    · apply ih (P :: proved) _ h.2 node htl
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxp
      · exact hP
      · exact hproved x hxp

private def prattChain : List (ℕ × ℕ × List ℕ) := [
  (105601, 17, [2, 3, 5, 11]),
  (106663, 5, [2, 3, 29, 613]),
  (107377, 10, [2, 3, 2237]),
  (111263, 5, [2, 55631]),
  (111977, 3, [2, 13997]),
  (119617, 15, [2, 3, 7, 89]),
  (124477, 2, [2, 3, 11, 23, 41]),
  (130631, 7, [2, 5, 13063]),
  (134047, 6, [2, 3, 11, 677]),
  (141067, 2, [2, 3, 17, 461]),
  (142067, 2, [2, 251, 283]),
  (149057, 3, [2, 17, 137]),
  (151057, 10, [2, 3, 1049]),
  (157349, 2, [2, 139, 283]),
  (160081, 28, [2, 3, 5, 23, 29]),
  (176611, 7, [2, 3, 5, 7, 29]),
  (178489, 14, [2, 3, 37, 67]),
  (187423, 5, [2, 3, 31237]),
  (188869, 2, [2, 3, 15739]),
  (221083, 2, [2, 3, 36847]),
  (235519, 13, [2, 3, 17, 2309]),
  (235889, 3, [2, 23, 641]),
  (236287, 3, [2, 3, 13127]),
  (243521, 6, [2, 5, 761]),
  (280097, 3, [2, 8753]),
  (303643, 2, [2, 3, 5623]),
  (317711, 7, [2, 5, 31771]),
  (334177, 5, [2, 3, 59]),
  (346417, 5, [2, 3, 7, 1031]),
  (360337, 5, [2, 3, 7507]),
  (404951, 7, [2, 5, 7, 13, 89]),
  (462097, 5, [2, 3, 3209]),
  (471439, 3, [2, 3, 11, 2381]),
  (473981, 2, [2, 5, 13, 1823]),
  (512767, 3, [2, 3, 61, 467]),
  (525739, 2, [2, 3, 87623]),
  (533033, 3, [2, 66629]),
  (605893, 5, [2, 3, 7, 7213]),
  (635423, 5, [2, 317711]),
  (645233, 3, [2, 7, 823]),
  (649661, 2, [2, 5, 11, 2953]),
  (679111, 11, [2, 3, 5, 22637]),
  (681949, 6, [2, 3, 19, 997]),
  (800483, 2, [2, 31, 12911]),
  (824641, 17, [2, 3, 5, 859]),
  (838561, 7, [2, 3, 5, 1747]),
  (867281, 3, [2, 5, 37, 293]),
  (870739, 10, [2, 3, 11, 79, 167]),
  (947963, 2, [2, 473981]),
  (1021159, 6, [2, 3, 56731]),
  (1037537, 3, [2, 32423]),
  (1049201, 3, [2, 5, 43, 61]),
  (1050977, 3, [2, 32843]),
  (1107811, 2, [2, 3, 5, 11, 373]),
  (1165711, 3, [2, 3, 5, 7, 13, 61]),
  (1178897, 3, [2, 73681]),
  (1328417, 3, [2, 41513]),
  (1371991, 3, [2, 3, 5, 19, 29, 83]),
  (1423073, 3, [2, 7, 6353]),
  (1682017, 5, [2, 3, 7, 2503]),
  (1763137, 7, [2, 3, 3061]),
  (1809937, 5, [2, 3, 12569]),
  (1828663, 6, [2, 3, 11, 103, 269]),
  (1959457, 5, [2, 3, 20411]),
  (1972097, 3, [2, 7, 31, 71]),
  (1978297, 5, [2, 3, 31, 2659]),
  (2419421, 2, [2, 5, 137, 883]),
  (2684161, 11, [2, 3, 5, 233]),
  (2690321, 3, [2, 5, 33629]),
  (2727797, 2, [2, 681949]),
  (2796203, 5, [2, 23, 89, 683]),
  (2839841, 3, [2, 5, 17749]),
  (2904133, 2, [2, 3, 7, 11, 449]),
  (2922737, 3, [2, 29, 6299]),
  (3157537, 7, [2, 3, 31, 1061]),
  (3195217, 10, [2, 3, 22189]),
  (3391537, 10, [2, 3, 70657]),
  (3553777, 5, [2, 3, 23, 29, 37]),
  (3823067, 2, [2, 13, 19, 71, 109]),
  (3874337, 3, [2, 41, 2953]),
  (4193249, 3, [2, 59, 2221]),
  (4505377, 11, [2, 3, 71, 661]),
  (4802899, 2, [2, 3, 800483]),
  (5309041, 7, [2, 3, 5, 11, 2011]),
  (5385761, 3, [2, 5, 41, 821]),
  (5391937, 5, [2, 3, 11, 23, 37]),
  (5592407, 5, [2, 2796203]),
  (5978801, 3, [2, 5, 14947]),
  (6015697, 5, [2, 3, 23, 5449]),
  (7166897, 3, [2, 11, 43, 947]),
  (7439681, 6, [2, 5, 67, 347]),
  (10450481, 6, [2, 5, 130631]),
  (10758017, 3, [2, 84047]),
  (12974641, 23, [2, 3, 5, 7, 7723]),
  (13253297, 3, [2, 7, 73, 1621]),
  (13883521, 13, [2, 3, 5, 7, 1033]),
  (14714177, 3, [2, 61, 3769]),
  (14834161, 14, [2, 3, 5, 11, 1873]),
  (15525457, 5, [2, 3, 181, 1787]),
  (17057057, 3, [2, 533033]),
  (17484497, 3, [2, 31, 35251]),
  (17700737, 3, [2, 61, 2267]),
  (17724977, 3, [2, 1107811]),
  (18651377, 3, [2, 1165711]),
  (20848897, 5, [2, 3, 9049]),
  (21951857, 3, [2, 1371991]),
  (22711121, 3, [2, 5, 23, 12343]),
  (25162337, 3, [2, 139, 5657]),
  (26874481, 17, [2, 3, 5, 111977]),
  (26876257, 5, [2, 3, 11, 31, 821]),
  (26902417, 5, [2, 3, 137, 4091]),
  (28497467, 2, [2, 401, 35533]),
  (28558241, 7, [2, 5, 178489]),
  (28748017, 5, [2, 3, 11, 18149]),
  (30720097, 13, [2, 3, 11, 9697]),
  (31092097, 5, [2, 3, 7, 43, 269]),
  (33914737, 5, [2, 3, 235519]),
  (35246177, 3, [2, 7, 157349]),
  (36928337, 5, [2, 59, 39119]),
  (38960081, 3, [2, 5, 659, 739]),
  (40719697, 5, [2, 3, 61, 13907]),
  (41358241, 19, [2, 3, 5, 7, 11, 373]),
  (44386417, 5, [2, 3, 241, 1279]),
  (44712691, 2, [2, 3, 5, 11, 23, 43, 137]),
  (48850481, 3, [2, 5, 7, 83, 1051]),
  (49801777, 5, [2, 3, 1037537]),
  (49870657, 5, [2, 3, 11, 17, 463]),
  (55272097, 7, [2, 3, 11, 73, 239]),
  (55727297, 3, [2, 870739]),
  (60053057, 3, [2, 7, 134047]),
  (60418321, 7, [2, 3, 5, 227, 1109]),
  (60893057, 3, [2, 7, 67961]),
  (61111121, 3, [2, 5, 7, 29, 53, 71]),
  (64849217, 3, [2, 271, 3739]),
  (67860017, 3, [2, 7, 605893]),
  (68050657, 7, [2, 3, 236287]),
  (69938257, 5, [2, 3, 29, 47, 1069]),
  (75198817, 5, [2, 3, 7, 11, 3391]),
  (76518977, 3, [2, 23, 227, 229]),
  (78185377, 10, [2, 3, 401, 677]),
  (79831771, 10, [2, 3, 5, 223, 11933]),
  (83756657, 3, [2, 409, 12799]),
  (85018177, 7, [2, 3, 67, 2203]),
  (87760417, 5, [2, 3, 571, 1601]),
  (88367777, 3, [2, 7, 83, 97]),
  (89616097, 5, [2, 3, 23, 83, 163]),
  (97052017, 5, [2, 3, 607, 3331]),
  (98780497, 5, [2, 3, 29, 2447]),
  (105306497, 3, [2, 61, 13487]),
  (113845841, 6, [2, 5, 1423073]),
  (122711777, 3, [2, 11, 89, 3917]),
  (123884737, 5, [2, 3, 645233]),
  (130934257, 5, [2, 3, 2727797]),
  (134381537, 3, [2, 43, 61, 1601]),
  (136063537, 5, [2, 3, 7, 404951]),
  (136077457, 5, [2, 3, 43, 65929]),
  (138316417, 5, [2, 3, 7, 7351]),
  (143939377, 10, [2, 3, 7, 47599]),
  (147676897, 5, [2, 3, 512767]),
  (148166257, 10, [2, 3, 7, 19, 23209]),
  (149894737, 5, [2, 3, 29, 257, 419]),
  (153510881, 3, [2, 5, 19, 50497]),
  (155935937, 3, [2, 13, 187423]),
  (156200017, 10, [2, 3, 7, 61, 7621]),
  (157482257, 3, [2, 277, 35533]),
  (172039601, 6, [2, 5, 29, 14831]),
  (183507217, 5, [2, 3, 3823067]),
  (188529281, 3, [2, 5, 271, 1087]),
  (198791137, 7, [2, 3, 743, 929]),
  (204810257, 3, [2, 7, 1828663]),
  (208067281, 13, [2, 3, 5, 37, 23431]),
  (209234161, 7, [2, 3, 5, 71, 4093]),
  (212239681, 7, [2, 3, 5, 221083]),
  (227511121, 13, [2, 3, 5, 947963]),
  (261412337, 3, [2, 19, 31, 27739]),
  (263047361, 3, [2, 5, 67, 12269]),
  (268435537, 7, [2, 3, 5592407]),
  (268450097, 3, [2, 37, 547, 829]),
  (269902817, 3, [2, 59, 2423]),
  (270102241, 11, [2, 3, 5, 107, 1753]),
  (293847137, 3, [2, 11, 79, 10567]),
  (295889281, 29, [2, 3, 5, 19, 8111]),
  (307385537, 3, [2, 4802899]),
  (315893777, 3, [2, 11, 23, 73, 1069]),
  (319910881, 7, [2, 3, 5, 37, 18013]),
  (335459921, 3, [2, 5, 4193249]),
  (348518161, 11, [2, 3, 5, 47, 3433]),
  (370407361, 23, [2, 3, 5, 241, 1601]),
  (392125057, 5, [2, 3, 1021159]),
  (393235361, 3, [2, 5, 7, 29, 12107]),
  (409593617, 3, [2, 821, 31181]),
  (411485777, 3, [2, 13, 1978297]),
  (430065217, 5, [2, 3, 7, 106663]),
  (430261537, 5, [2, 3, 19, 235889]),
  (430631297, 3, [2, 47, 1523]),
  (433400497, 5, [2, 3, 307, 29411]),
  (509627297, 3, [2, 2003, 7951]),
  (559635361, 7, [2, 3, 5, 37, 31511]),
  (561061297, 7, [2, 3, 383, 3391]),
  (571139857, 15, [2, 3, 7, 188869]),
  (580661041, 19, [2, 3, 5, 2419421]),
  (636871457, 3, [2, 13, 79, 19379]),
  (676896817, 5, [2, 3, 701, 20117]),
  (715403057, 3, [2, 44712691]),
  (814933201, 19, [2, 3, 5, 679111]),
  (841960657, 5, [2, 3, 649661]),
  (1006970897, 3, [2, 443, 142067]),
  (1022254817, 3, [2, 11, 2904133]),
  (1085125297, 17, [2, 3, 43, 525739]),
  (1135893457, 5, [2, 3, 23, 53, 719]),
  (1158217777, 5, [2, 3, 29, 337, 823]),
  (1199340817, 5, [2, 3, 53, 471439]),
  (1277308337, 3, [2, 79831771]),
  (1309904641, 7, [2, 3, 5, 11, 10337]),
  (1367878417, 5, [2, 3, 28497467]),
  (1370037217, 10, [2, 3, 47, 303643]),
  (1466543857, 5, [2, 3, 2621, 11657]),
  (1490034097, 7, [2, 3, 31, 111263]),
  (1503264817, 5, [2, 3, 173, 60343]),
  (1638950081, 3, [2, 5, 29, 176611]),
  (1639113137, 3, [2, 823, 124477]),
  (1869877297, 5, [2, 3, 7, 809, 2293]),
  (1986223361, 6, [2, 5, 11, 141067]),
  (2002853297, 3, [2, 197, 635423]),
  (2076385681, 7, [2, 3, 5, 179, 16111]),
  (2123043121, 14, [2, 3, 5, 11, 181, 1481])
]

private def certPrimes : List ℕ := prattChain.map Prod.fst

private lemma prattChain_ok : checkPrattChain [] prattChain = true := by decide +kernel

private lemma certPrimes_prime : ∀ p ∈ certPrimes, p.Prime := by
  intro p hp
  simp only [certPrimes, List.mem_map] at hp
  rcases hp with ⟨node, hmem, rfl⟩
  exact checkPrattChain_sound prattChain [] (fun _ h => by cases h) prattChain_ok node hmem

private def totientB (n : ℕ) : ℕ :=
  ((List.range n).filter (fun k => decide (Nat.Coprime n k))).length

private lemma totientB_eq (n : ℕ) : totientB n = Nat.totient n := by
  unfold totientB Nat.totient
  have hnodup : ((List.range n).filter (fun k => decide (Nat.Coprime n k))).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext k
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
    Finset.mem_filter, Finset.mem_range]

private def phiTable : List ℕ := [
  0, 1, 1, 2, 2, 4, 2, 6, 4, 6, 4, 10, 4, 12, 6, 8, 8, 16, 6, 18, 8, 12, 10, 22, 8,
  20, 12, 18, 12, 28, 8, 30, 16, 20, 16, 24, 12, 36, 18, 24, 16, 40, 12, 42, 20, 24, 22, 46, 16, 42,
  20, 32, 24, 52, 18, 40, 24, 36, 28, 58, 16, 60, 30, 36, 32, 48, 20, 66, 32, 44, 24, 70, 24, 72, 36,
  40, 36, 60, 24, 78, 32, 54, 40, 82, 24, 64, 42, 56, 40, 88, 24, 72, 44, 60, 46, 72, 32, 96, 42, 60,
  40, 100, 32, 102, 48, 48, 52, 106, 36, 108, 40, 72, 48, 112, 36, 88, 56, 72, 58, 96, 32, 110, 60, 80, 60,
  100, 36, 126, 64, 84, 48, 130, 40, 108, 66, 72, 64, 136, 44, 138, 48, 92, 70, 120, 48, 112, 72, 84, 72, 148,
  40, 150, 72, 96, 60, 120, 48, 156, 78, 104, 64, 132, 54, 162, 80, 80, 82, 166, 48, 156, 64, 108, 84, 172, 56,
  120, 80, 116, 88, 178, 48, 180, 72, 120, 88, 144, 60, 160, 92, 108, 72, 190, 64, 192, 96, 96, 84, 196, 60, 198,
  80, 132, 100, 168, 64, 160, 102, 132, 96, 180, 48, 210, 104, 140, 106, 168, 72, 180, 108, 144, 80, 192, 72, 222, 96,
  120, 112, 226, 72, 228, 88, 120, 112, 232, 72, 184, 116, 156, 96, 238, 64, 240, 110, 162, 120, 168, 80, 216, 120, 164,
  100, 250, 72, 220, 126, 128, 128, 256, 84, 216, 96, 168, 130, 262, 80, 208, 108, 176, 132, 268, 72, 270, 128, 144, 136,
  200, 88, 276, 138, 180, 96, 280, 92, 282, 140, 144, 120, 240, 96, 272, 112, 192, 144, 292, 84, 232, 144, 180, 148, 264,
  80, 252, 150, 200, 144, 240, 96, 306, 120, 204, 120, 310, 96, 312, 156, 144, 156, 316, 104, 280, 128, 212, 132, 288, 108,
  240, 162, 216, 160, 276, 80, 330, 164, 216, 166, 264, 96, 336, 156, 224, 128, 300, 108, 294, 168, 176, 172, 346, 112, 348,
  120, 216, 160, 352, 116, 280, 176, 192, 178, 358, 96, 342, 180, 220, 144, 288, 120, 366, 176, 240, 144, 312, 120, 372, 160,
  200, 184, 336, 108, 378, 144, 252, 190, 382, 128, 240, 192, 252, 192, 388, 96, 352, 168, 260, 196, 312, 120, 396, 198, 216,
  160
]

private def checkPhiFrom : ℕ → List ℕ → Bool
  | _, [] => true
  | n, v :: rest => decide (totientB n = v) && checkPhiFrom (n + 1) rest

private lemma checkPhiFrom_sound : ∀ (k : ℕ) (L : List ℕ),
    checkPhiFrom k L = true →
    ∀ n : ℕ, k ≤ n → n < k + L.length → L.getD (n - k) 0 = Nat.totient n := by
  intro k L
  induction L generalizing k with
  | nil => intro _ n h1 h2; simp at h2; omega
  | cons v tl ih =>
    intro h n h1 h2
    simp only [checkPhiFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hnk : n = k
    · subst hnk
      simp only [Nat.sub_self, List.getD_cons_zero]
      rw [← h.1, totientB_eq]
    · have hsub : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub, List.getD_cons_succ]
      simp only [List.length_cons] at h2
      exact ih (k + 1) h.2 n (by omega) (by omega)

private lemma phiTable_ok : checkPhiFrom 0 phiTable = true := by decide +kernel
private lemma phiTable_len : phiTable.length = 401 := by decide +kernel

private lemma phiTable_eq (q : ℕ) (hq : q ≤ 400) : phiTable.getD q 0 = Nat.totient q := by
  have h := checkPhiFrom_sound 0 phiTable phiTable_ok q (Nat.zero_le q)
  rw [phiTable_len, Nat.sub_zero] at h
  exact h (by omega)

private def witnesses : List (ℕ × ℕ × ℕ) := [
  (2, 1, 2), (2, 2, 2), (0, 0, 0), (3, 3, 3), (3, 4, 3), (3, 5, 5), (3, 6, 3), (5, 5, 5), (3, 8, 5), (7, 5, 5),
  (3, 10, 5), (7, 7, 5), (3, 12, 5), (7, 9, 11), (5, 12, 5), (3, 15, 3), (7, 12, 5), (5, 15, 5), (7, 14, 5), (5, 17, 7),
  (3, 20, 5), (13, 11, 13), (7, 18, 5), (13, 13, 13), (3, 24, 3), (11, 17, 7), (5, 24, 5), (11, 19, 17), (23, 8, 7), (5, 27, 5),
  (3, 30, 3), (13, 21, 13), (5, 30, 5), (3, 33, 3), (3, 34, 7), (11, 27, 17), (13, 26, 5), (19, 21, 7), (13, 28, 13), (17, 25, 23),
  (3, 40, 7), (13, 31, 11), (5, 40, 5), (7, 39, 13), (19, 28, 17), (13, 35, 23), (13, 36, 7), (17, 33, 5), (3, 48, 7), (7, 45, 19),
  (5, 48, 5), (19, 35, 19), (13, 42, 13), (11, 45, 23), (17, 40, 7), (13, 45, 19), (11, 48, 5), (23, 37, 29), (7, 54, 7), (29, 33, 5),
  (3, 60, 13), (19, 45, 19), (5, 60, 5), (17, 49, 11), (17, 50, 19), (37, 31, 5), (3, 66, 3), (19, 51, 29), (11, 60, 17), (23, 49, 17),
  (11, 62, 7), (23, 51, 23), (19, 56, 5), (19, 57, 19), (17, 60, 11), (23, 55, 3), (7, 72, 13), (17, 63, 47), (11, 70, 13), (19, 63, 19),
  (17, 66, 5), (43, 41, 29), (7, 78, 19), (23, 63, 11), (7, 80, 23), (37, 51, 19), (11, 78, 5), (79, 11, 13), (7, 84, 19), (41, 51, 17),
  (17, 76, 13), (19, 75, 17), (11, 84, 5), (41, 55, 11), (7, 90, 19), (23, 75, 23), (19, 80, 3), (37, 63, 31), (11, 90, 5), (47, 55, 37),
  (13, 90, 19), (41, 63, 29), (23, 82, 3), (73, 33, 13), (5, 102, 5), (53, 55, 43), (19, 90, 19), (5, 105, 41), (31, 80, 11), (43, 69, 37),
  (41, 72, 5), (37, 77, 29), (19, 96, 13), (41, 75, 17), (37, 80, 17), (43, 75, 13), (23, 96, 5), (61, 59, 43), (19, 102, 11), (17, 105, 17),
  (23, 100, 3), (31, 93, 31), (5, 120, 5), (59, 67, 67), (7, 120, 19), (53, 75, 23), (19, 110, 29), (43, 87, 31), (17, 114, 5), (37, 95, 37),
  (7, 126, 13), (29, 105, 59), (5, 130, 3), (37, 99, 37), (23, 114, 29), (71, 67, 61), (19, 120, 37), (53, 87, 5), (41, 100, 43), (67, 75, 37),
  (23, 120, 23), (83, 61, 59), (19, 126, 19), (59, 87, 61), (17, 130, 17), (13, 135, 43), (23, 126, 17), (73, 77, 73), (31, 120, 61), (71, 81, 47),
  (43, 110, 3), (37, 117, 37), (23, 132, 23), (61, 95, 71), (37, 120, 19), (71, 87, 53), (29, 130, 47), (83, 77, 61), (41, 120, 11), (47, 115, 37),
  (37, 126, 23), (17, 147, 47), (11, 154, 29), (73, 93, 19), (41, 126, 17), (73, 95, 73), (19, 150, 13), (17, 153, 53), (37, 134, 17), (37, 135, 7),
  (23, 150, 23), (101, 73, 83), (43, 132, 43), (71, 105, 11), (67, 110, 37), (61, 117, 13), (47, 132, 29), (89, 91, 47), (43, 138, 13), (83, 99, 17),
  (23, 160, 43), (73, 111, 19), (5, 180, 17), (61, 125, 61), (61, 126, 37), (47, 141, 53), (29, 160, 19), (73, 117, 73), (41, 150, 23), (101, 91, 67),
  (43, 150, 13), (89, 105, 53), (5, 190, 5), (61, 135, 97), (17, 180, 17), (79, 119, 83), (29, 170, 13), (71, 129, 5), (31, 170, 43), (73, 129, 13),
  (53, 150, 23), (89, 115, 29), (31, 174, 37), (89, 117, 41), (37, 170, 7), (73, 135, 73), (29, 180, 23), (67, 143, 89), (71, 140, 13), (17, 195, 47),
  (61, 152, 13), (67, 147, 43), (5, 210, 17), (83, 133, 61), (43, 174, 37), (53, 165, 53), (37, 182, 37), (73, 147, 61), (47, 174, 23), (97, 125, 79),
  (37, 186, 13), (89, 135, 107), (73, 152, 71), (97, 129, 31), (17, 210, 17), (83, 145, 53), (31, 198, 31), (89, 141, 101), (67, 164, 11), (67, 165, 67),
  (29, 204, 23), (97, 137, 59), (37, 198, 37), (41, 195, 47), (67, 170, 17), (79, 159, 7), (29, 210, 5), (97, 143, 53), (37, 204, 7), (53, 189, 107),
  (61, 182, 53), (97, 147, 79), (71, 174, 3), (101, 145, 71), (13, 234, 37), (59, 189, 23), (79, 170, 11), (61, 189, 43), (71, 180, 11), (97, 155, 107),
  (37, 216, 43), (59, 195, 59), (73, 182, 31), (61, 195, 31), (5, 252, 47), (3, 255, 97), (7, 252, 19), (89, 171, 29), (31, 230, 41), (37, 225, 31),
  (23, 240, 53), (89, 175, 179), (13, 252, 37), (11, 255, 89), (67, 200, 47), (103, 165, 43), (29, 240, 29), (191, 79, 127), (31, 240, 7), (107, 165, 17),
  (53, 220, 53), (79, 195, 43), (5, 270, 5), (139, 137, 151), (37, 240, 7), (89, 189, 53), (41, 238, 3), (97, 183, 71), (71, 210, 17), (137, 145, 107),
  (13, 270, 19), (89, 195, 89), (61, 224, 5), (103, 183, 61), (67, 220, 53), (113, 175, 101), (37, 252, 37), (131, 159, 59), (101, 190, 11), (67, 225, 61),
  (17, 276, 47), (109, 185, 89), (61, 234, 73), (131, 165, 101), (17, 280, 59), (67, 231, 43), (53, 246, 47), (139, 161, 97), (73, 228, 61), (137, 165, 47),
  (73, 230, 13), (97, 207, 79), (11, 294, 11), (149, 157, 101), (37, 270, 7), (23, 285, 89), (19, 290, 43), (151, 159, 79), (17, 294, 11), (137, 175, 67),
  (61, 252, 13), (89, 225, 29), (83, 232, 7), (43, 273, 127), (53, 264, 17), (149, 169, 103), (79, 240, 19), (89, 231, 101), (41, 280, 79), (97, 225, 67),
  (47, 276, 53), (167, 157, 89), (73, 252, 31), (71, 255, 11), (89, 238, 37), (97, 231, 73), (53, 276, 11), (167, 163, 167), (61, 270, 67), (17, 315, 107),
  (67, 266, 23), (79, 255, 139), (101, 234, 41), (127, 209, 61), (97, 240, 7), (83, 255, 107), (59, 280, 59), (109, 231, 127), (59, 282, 11), (107, 235, 97),
  (73, 270, 13), (113, 231, 29), (37, 308, 59), (139, 207, 109), (41, 306, 17), (163, 185, 103), (73, 276, 19), (83, 267, 101), (11, 340, 3), (163, 189, 97),
  (53, 300, 53), (79, 275, 179), (13, 342, 13), (89, 267, 179), (47, 310, 7), (43, 315, 103), (89, 270, 17), (179, 181, 151), (67, 294, 13), (137, 225, 89),
  (113, 250, 53), (109, 255, 19), (71, 294, 5), (181, 185, 3), (67, 300, 31), (137, 231, 113), (89, 280, 89), (139, 231, 139), (59, 312, 41), (107, 265, 97),
  (61, 312, 79), (173, 201, 89), (67, 308, 53), (181, 195, 151), (17, 360, 47), (191, 187, 3), (29, 350, 79), (107, 273, 137), (109, 272, 31), (109, 273, 151),
  (53, 330, 53), (149, 235, 179), (79, 306, 43), (149, 237, 101), (37, 350, 47), (157, 231, 13), (11, 378, 47), (181, 209, 137), (79, 312, 31), (107, 285, 137),
  (103, 290, 43), (109, 285, 19), (59, 336, 5), (181, 215, 191), (67, 330, 67), (107, 291, 23), (89, 310, 29), (181, 219, 43)
]

private def checkFrom : ℕ → List (ℕ × ℕ × ℕ) → List ℕ → List ℕ → Bool
  | _, [], _, _ => true
  | n, (p4, q4, p2) :: rest, P, C =>
    (decide (n = 5) ||
      (let v4 := p4 ^ 4 + (P.getD q4 0) ^ 4
       let v2 := p2 ^ 2 + (P.getD (n - p2) 0) ^ 2
       decide (0 < q4 ∧ p4 + q4 = n ∧ p4 < 100489 ∧ q4 ≤ 400 ∧
         p2 < n ∧ p2 < 100489 ∧ n - p2 ≤ 400 ∧ v2 < 100489) &&
         isPrimeB p4 && isPrimeB p2 && isPrimeB v2 &&
         ((decide (v4 < 100489) && isPrimeB v4) || C.contains v4))) &&
      checkFrom (n + 1) rest P C

private lemma checkFrom_sound : ∀ (k : ℕ) (L : List (ℕ × ℕ × ℕ)) (P C : List ℕ),
    (∀ q ≤ 400, P.getD q 0 = Nat.totient q) →
    (∀ x ∈ C, x.Prime) →
    checkFrom k L P C = true →
    ∀ n : ℕ, k ≤ n → n < k + L.length → n ≠ 5 →
      (∃ p q : ℕ, 0 < q ∧ p.Prime ∧ p + q = n ∧ (p ^ 4 + Nat.totient q ^ 4).Prime) ∧
      ∃ p : ℕ, p.Prime ∧ p < n ∧ (p ^ 2 + Nat.totient (n - p) ^ 2).Prime := by
  intro k L P C hP hC
  induction L generalizing k with
  | nil => intro _ n h1 h2 _; simp at h2; omega
  | cons hd tl ih =>
    rcases hd with ⟨p4, q4, p2⟩
    intro h n h1 h2 hne5
    simp only [checkFrom, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.contains_eq_mem] at h
    rcases h with ⟨hnow, hrest⟩
    by_cases hnk : n = k
    · subst hnk
      rcases hnow with rfl | ⟨⟨⟨⟨⟨hqpos, hsum, hp4b, hq4le, hp2lt, hp2b, hsuble, hv2b⟩,
        hp4p⟩, hp2p⟩, hv2p⟩, hv4⟩
      · exact absurd rfl hne5
      · have hphi4 : P.getD q4 0 = Nat.totient q4 := hP q4 hq4le
        have hphi2 : P.getD (n - p2) 0 = Nat.totient (n - p2) := hP (n - p2) hsuble
        have hv4_prime : (p4 ^ 4 + Nat.totient q4 ^ 4).Prime := by
          rw [← hphi4]
          rcases hv4 with ⟨hlt, hpb⟩ | hmem
          · exact isPrimeB_sound _ hlt hpb
          · exact hC _ hmem
        have hv2_prime : (p2 ^ 2 + Nat.totient (n - p2) ^ 2).Prime := by
          rw [← hphi2]
          exact isPrimeB_sound _ hv2b hv2p
        exact ⟨⟨p4, q4, hqpos, isPrimeB_sound p4 hp4b hp4p, hsum, hv4_prime⟩,
          ⟨p2, isPrimeB_sound p2 hp2b hp2p, hp2lt, hv2_prime⟩⟩
    · simp only [List.length_cons] at h2
      exact ih (k + 1) hrest n (by omega) (by omega) hne5

private lemma witnesses_ok : checkFrom 3 witnesses phiTable certPrimes = true := by decide +kernel
private lemma witnesses_len : witnesses.length = 398 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a233567_R1.H1 := by
  intro n hle hgt hne5
  have h := checkFrom_sound 3 witnesses phiTable certPrimes phiTable_eq certPrimes_prime witnesses_ok n (by omega)
  rw [witnesses_len] at h
  exact h (by omega) hne5
