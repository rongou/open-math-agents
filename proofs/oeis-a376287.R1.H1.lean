import OMAReductions.R_oeis_a376287_R1

namespace OMA_oeis_a376287_R1_H1

open OMA.S_oeis_a376287

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263]

private def M : ℕ := 4343825573072363215565699965702960859395702691913457985649917484000586881515424606782330843435957697765930

private lemma M_eq_prod : M = smallPrimes.prod := by decide +kernel

private lemma smallPrimes_bounds : ∀ p ∈ smallPrimes, 0 < p ∧ p < 269 := by decide +kernel

private lemma smallPrimes_spec : ∀ k : Fin 269, smallPrimes.contains k.val = true ↔ k.val.Prime := by
  decide +kernel

private lemma dvd_M_of_prime_lt (q : ℕ) (hq : q.Prime) (hlt : q < 269) : q ∣ M := by
  have h : ∀ k : Fin 269, k.val.Prime → M % k.val = 0 := by decide +kernel
  exact Nat.dvd_of_mod_eq_zero (h ⟨q, hlt⟩ hq)

private lemma dvd_mem_of_prime_dvd_prod {p : ℕ} (hp : p.Prime) :
    ∀ l : List ℕ, p ∣ l.prod → ∃ q ∈ l, p ∣ q
  | [], h => absurd (Nat.dvd_one.mp h) hp.ne_one
  | q :: qs, h => by
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with hq | hqs
    · exact ⟨q, List.mem_cons_self, hq⟩
    · obtain ⟨r, hr, hpr⟩ := dvd_mem_of_prime_dvd_prod hp qs hqs
      exact ⟨r, List.mem_cons_of_mem q hr, hpr⟩

private lemma prime_iff_gcd_M (n : ℕ) (h1 : 269 ≤ n) (h2 : n < 72361) :
    Nat.gcd n M = 1 ↔ n.Prime := by
  constructor
  · intro hg
    by_contra hn
    have hne1 : n ≠ 1 := by omega
    have hq : n.minFac.Prime := Nat.minFac_prime hne1
    have hqsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hn
    have hqlt : n.minFac < 269 := by nlinarith
    have hdvd : n.minFac ∣ Nat.gcd n M :=
      Nat.dvd_gcd (Nat.minFac_dvd n) (dvd_M_of_prime_lt _ hq hqlt)
    rw [hg] at hdvd
    exact hq.ne_one (Nat.dvd_one.mp hdvd)
  · intro hn
    by_contra hg
    have hnc : ¬ Nat.Coprime n M := hg
    have hdvd : n ∣ M := by
      by_contra hnd
      exact hnc (hn.coprime_iff_not_dvd.mpr hnd)
    rw [M_eq_prod] at hdvd
    obtain ⟨q, hq, hnq⟩ := dvd_mem_of_prime_dvd_prod hn smallPrimes hdvd
    have hqb := smallPrimes_bounds q hq
    have hle : n ≤ q := Nat.le_of_dvd hqb.1 hnq
    omega

private def gcdFast : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | _ + 1, 0, b => some b
  | f + 1, a, b => gcdFast f (b % a) a

private lemma gcdFast_eq : ∀ f a b g : ℕ, gcdFast f a b = some g → Nat.gcd a b = g
  | 0, _, _, _, h => by simp [gcdFast] at h
  | _ + 1, 0, b, g, h => by simp [gcdFast] at h; simpa using h
  | f + 1, a + 1, b, g, h => by
    have ih := gcdFast_eq f (b % (a + 1)) (a + 1) g h
    rwa [Nat.gcd_rec (a + 1) b]

private lemma not_prime_of_small_mod {a d : ℕ} (ha : d < a) (hd : 1 < d) (hm : a % d = 0) :
    ¬ a.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega

private def isPrimeFast (a : ℕ) : Option Bool :=
  if a < 269 then some (smallPrimes.contains a)
  else if a % 2 == 0 || a % 3 == 0 || a % 5 == 0 || a % 7 == 0 || a % 11 == 0 ||
          a % 13 == 0 || a % 17 == 0 || a % 19 == 0 then some false
  else match gcdFast 26 a M with
    | none => none
    | some g => some (g == 1)

private lemma isPrimeFast_spec (a : ℕ) (b : Bool) (h2 : a < 72361)
    (h : isPrimeFast a = some b) : b = true ↔ a.Prime := by
  unfold isPrimeFast at h
  split_ifs at h with hlt hs
  · simp only [Option.some.injEq] at h
    subst h
    exact smallPrimes_spec ⟨a, hlt⟩
  · have hb : b = false := by simpa using h.symm
    subst hb
    simp only [Bool.false_eq_true, false_iff]
    simp only [Bool.or_eq_true, beq_iff_eq] at hs
    rcases hs with ((((((hm | hm) | hm) | hm) | hm) | hm) | hm) | hm <;>
      exact not_prime_of_small_mod (by omega) (by omega) hm
  · cases hgf : gcdFast 26 a M with
    | none => simp [hgf] at h
    | some g =>
      simp only [hgf, Option.some.injEq] at h
      subst h
      rw [beq_iff_eq, ← gcdFast_eq 26 a M g hgf, prime_iff_gcd_M a (by omega) h2]

private def isTwinFast (p : ℕ) : Option Bool :=
  match isPrimeFast p with
  | some true =>
    match isPrimeFast (p - 2) with
    | some true => some true
    | some false => isPrimeFast (p + 2)
    | none => none
  | some false => some false
  | none => none

private lemma isTwinFast_spec (p : ℕ) (b : Bool) (h2 : p + 2 < 72361)
    (h : isTwinFast p = some b) : b = true ↔ IsTwin p := by
  unfold isTwinFast at h
  cases hp : isPrimeFast p with
  | none => simp [hp] at h
  | some bp =>
    have hps := isPrimeFast_spec p bp (by omega) hp
    cases bp
    · simp only [hp, Option.some.injEq] at h
      subst h
      simp only [Bool.false_eq_true, false_iff]
      intro ht
      have := hps.mpr ht.1; simp at this
    · simp only [hp] at h
      have hprime : p.Prime := hps.mp rfl
      cases hm : isPrimeFast (p - 2) with
      | none => simp [hm] at h
      | some bm =>
        have hms := isPrimeFast_spec (p - 2) bm (by omega) hm
        cases bm
        · simp only [hm] at h
          have hnp : ¬ (p - 2).Prime := fun hx => by have := hms.mpr hx; simp at this
          have hps2 := isPrimeFast_spec (p + 2) b h2 h
          constructor
          · intro hb; exact ⟨hprime, Or.inr (hps2.mp hb)⟩
          · intro ht; exact hps2.mpr (ht.2.resolve_left hnp)
        · simp only [hm, Option.some.injEq] at h
          subst h
          exact ⟨fun _ => ⟨hprime, Or.inl (hms.mp rfl)⟩, fun _ => rfl⟩

private def checkTwins : ℕ → ℕ → List ℕ → Bool
  | _, 0, [] => true
  | _, 0, _ :: _ => false
  | a, n + 1, L =>
    match isTwinFast a with
    | none => false
    | some true => match L with | x :: xs => (x == a) && checkTwins (a + 1) n xs | [] => false
    | some false => checkTwins (a + 1) n L

private lemma checkTwins_sound (n : ℕ) :
    ∀ a : ℕ, ∀ L : List ℕ, a + n + 2 < 72361 → checkTwins a n L = true →
      L.Nodup ∧ (∀ x, x ∈ L ↔ a ≤ x ∧ x < a + n ∧ IsTwin x) := by
  induction n with
  | zero =>
    intro a L _ h
    cases L with
    | nil => exact ⟨List.nodup_nil, fun x => by simp; omega⟩
    | cons _ _ => simp [checkTwins] at h
  | succ n ih =>
    intro a L hlt h
    simp only [checkTwins] at h
    cases ht : isTwinFast a with
    | none => simp [ht] at h
    | some b =>
      have hts := isTwinFast_spec a b (by omega) ht
      cases b
      · simp only [ht] at h
        have hnt : ¬ IsTwin a := fun hx => by have := hts.mpr hx; simp at this
        obtain ⟨hnod, hmem⟩ := ih (a + 1) L (by omega) h
        refine ⟨hnod, fun x => ?_⟩
        rw [hmem x]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, h3⟩
        · rintro ⟨h1, h2, h3⟩
          have hne : x ≠ a := by rintro rfl; exact hnt h3
          exact ⟨by omega, by omega, h3⟩
      · simp only [ht] at h
        have hta : IsTwin a := hts.mp rfl
        cases L with
        | nil => simp at h
        | cons x xs =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨hxa, hrest⟩
          subst x
          obtain ⟨hnod, hmem⟩ := ih (a + 1) xs (by omega) hrest
          have hnot : a ∉ xs := fun hm => by have := (hmem a).mp hm; omega
          refine ⟨List.nodup_cons.mpr ⟨hnot, hnod⟩, fun y => ?_⟩
          rw [List.mem_cons, hmem y]
          constructor
          · rintro (rfl | ⟨h1, h2, h3⟩)
            · exact ⟨le_rfl, by omega, hta⟩
            · exact ⟨by omega, by omega, h3⟩
          · rintro ⟨h1, h2, h3⟩
            by_cases heq : y = a
            · exact Or.inl heq
            · exact Or.inr ⟨by omega, by omega, h3⟩

private def twinChunk0 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 29, 31, 41, 43, 59, 61, 71, 73, 101, 103, 107, 109, 137, 139, 149, 151, 179, 181, 191, 193, 197, 199, 227, 229, 239, 241, 269, 271, 281, 283, 311, 313, 347, 349, 419, 421, 431, 433, 461, 463, 521, 523, 569, 571, 599, 601, 617, 619, 641, 643, 659, 661, 809, 811, 821, 823, 827, 829, 857, 859, 881, 883, 1019, 1021, 1031, 1033, 1049, 1051, 1061, 1063, 1091, 1093, 1151, 1153, 1229, 1231, 1277, 1279, 1289, 1291, 1301, 1303, 1319, 1321, 1427, 1429, 1451, 1453, 1481, 1483, 1487, 1489, 1607, 1609, 1619, 1621, 1667, 1669, 1697, 1699, 1721, 1723, 1787, 1789, 1871, 1873, 1877, 1879, 1931, 1933, 1949, 1951, 1997, 1999, 2027, 2029, 2081, 2083, 2087, 2089, 2111, 2113, 2129, 2131, 2141, 2143, 2237, 2239, 2267, 2269, 2309, 2311, 2339, 2341, 2381, 2383, 2549, 2551, 2591, 2593, 2657, 2659, 2687, 2689, 2711, 2713, 2729, 2731, 2789, 2791, 2801, 2803, 2969, 2971, 2999, 3001, 3119, 3121, 3167, 3169, 3251, 3253, 3257, 3259, 3299, 3301, 3329, 3331, 3359, 3361, 3371, 3373, 3389, 3391, 3461, 3463, 3467, 3469, 3527, 3529, 3539, 3541, 3557, 3559, 3581, 3583, 3671, 3673, 3767, 3769, 3821, 3823, 3851, 3853, 3917, 3919, 3929, 3931, 4001, 4003, 4019, 4021, 4049, 4051, 4091, 4093, 4127, 4129, 4157, 4159, 4217, 4219, 4229, 4231, 4241, 4243, 4259, 4261, 4271, 4273, 4337, 4339, 4421, 4423, 4481, 4483, 4517, 4519, 4547, 4549, 4637, 4639, 4649, 4651, 4721, 4723, 4787, 4789, 4799, 4801, 4931, 4933, 4967, 4969, 5009, 5011, 5021, 5023, 5099, 5101, 5231, 5233, 5279, 5281, 5417, 5419, 5441, 5443, 5477, 5479, 5501, 5503, 5519, 5521, 5639, 5641, 5651, 5653, 5657, 5659, 5741, 5743, 5849, 5851, 5867, 5869, 5879, 5881, 6089, 6091, 6131, 6133, 6197, 6199, 6269, 6271, 6299, 6301, 6359, 6361, 6449, 6451, 6551, 6553, 6569, 6571, 6659, 6661, 6689, 6691, 6701, 6703, 6761, 6763, 6779, 6781, 6791, 6793, 6827, 6829, 6869, 6871, 6947, 6949, 6959, 6961, 7127, 7129, 7211, 7213, 7307, 7309, 7331, 7333, 7349, 7351, 7457, 7459, 7487, 7489, 7547, 7549, 7559, 7561, 7589, 7591, 7757, 7759, 7877, 7879, 7949, 7951, 8009, 8011, 8087, 8089, 8219, 8221, 8231, 8233, 8291, 8293, 8387, 8389, 8429, 8431, 8537, 8539, 8597, 8599, 8627, 8629, 8819, 8821, 8837, 8839, 8861, 8863]
private lemma twinChunk0_ok : checkTwins 0 8925 twinChunk0 = true := by decide +kernel

private def twinChunk1 : List ℕ := [8969, 8971, 8999, 9001, 9011, 9013, 9041, 9043, 9239, 9241, 9281, 9283, 9341, 9343, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9629, 9631, 9677, 9679, 9719, 9721, 9767, 9769, 9857, 9859, 9929, 9931, 10007, 10009, 10037, 10039, 10067, 10069, 10091, 10093, 10139, 10141, 10271, 10273, 10301, 10303, 10331, 10333, 10427, 10429, 10457, 10459, 10499, 10501, 10529, 10531, 10709, 10711, 10859, 10861, 10889, 10891, 10937, 10939, 11057, 11059, 11069, 11071, 11117, 11119, 11159, 11161, 11171, 11173, 11351, 11353, 11489, 11491, 11549, 11551, 11699, 11701, 11717, 11719, 11777, 11779, 11831, 11833, 11939, 11941, 11969, 11971, 12041, 12043, 12071, 12073, 12107, 12109, 12161, 12163, 12239, 12241, 12251, 12253, 12377, 12379, 12539, 12541, 12611, 12613, 12821, 12823, 12917, 12919, 13001, 13003, 13007, 13009, 13217, 13219, 13337, 13339, 13397, 13399, 13679, 13681, 13691, 13693, 13709, 13711, 13721, 13723, 13757, 13759, 13829, 13831, 13877, 13879, 13901, 13903, 13931, 13933, 13997, 13999, 14009, 14011, 14081, 14083, 14249, 14251, 14321, 14323, 14387, 14389, 14447, 14449, 14549, 14551, 14561, 14563, 14591, 14593, 14627, 14629, 14867, 14869, 15137, 15139, 15269, 15271, 15287, 15289, 15329, 15331, 15359, 15361, 15581, 15583, 15641, 15643, 15647, 15649, 15731, 15733, 15737, 15739, 15887, 15889, 15971, 15973, 16061, 16063, 16067, 16069, 16139, 16141, 16187, 16189, 16229, 16231, 16361, 16363, 16451, 16453, 16631, 16633, 16649, 16651, 16691, 16693, 16829, 16831, 16901, 16903, 16979, 16981, 17027, 17029, 17189, 17191, 17207, 17209, 17291, 17293, 17387, 17389, 17417, 17419, 17489, 17491, 17579, 17581, 17597, 17599, 17657, 17659, 17681, 17683, 17747, 17749, 17789, 17791, 17837, 17839]
private lemma twinChunk1_ok : checkTwins 8925 8925 twinChunk1 = true := by decide +kernel

private def twinChunk2 : List ℕ := [17909, 17911, 17921, 17923, 17957, 17959, 17987, 17989, 18041, 18043, 18047, 18049, 18059, 18061, 18119, 18121, 18131, 18133, 18251, 18253, 18287, 18289, 18311, 18313, 18521, 18523, 18539, 18541, 18911, 18913, 18917, 18919, 19079, 19081, 19139, 19141, 19181, 19183, 19211, 19213, 19379, 19381, 19421, 19423, 19427, 19429, 19469, 19471, 19541, 19543, 19697, 19699, 19751, 19753, 19841, 19843, 19889, 19891, 19961, 19963, 19991, 19993, 20021, 20023, 20147, 20149, 20231, 20233, 20357, 20359, 20441, 20443, 20477, 20479, 20507, 20509, 20549, 20551, 20639, 20641, 20717, 20719, 20747, 20749, 20771, 20773, 20807, 20809, 20897, 20899, 20981, 20983, 21011, 21013, 21017, 21019, 21059, 21061, 21191, 21193, 21317, 21319, 21377, 21379, 21491, 21493, 21521, 21523, 21557, 21559, 21587, 21589, 21599, 21601, 21611, 21613, 21647, 21649, 21737, 21739, 21839, 21841, 22037, 22039, 22091, 22093, 22109, 22111, 22157, 22159, 22271, 22273, 22277, 22279, 22367, 22369, 22481, 22483, 22541, 22543, 22571, 22573, 22619, 22621, 22637, 22639, 22697, 22699, 22739, 22741, 22859, 22861, 22961, 22963, 23027, 23029, 23039, 23041, 23057, 23059, 23201, 23203, 23291, 23293, 23369, 23371, 23537, 23539, 23561, 23563, 23627, 23629, 23669, 23671, 23687, 23689, 23741, 23743, 23831, 23833, 23909, 23911, 24107, 24109, 24179, 24181, 24371, 24373, 24419, 24421, 24917, 24919, 24977, 24979, 25031, 25033, 25169, 25171, 25301, 25303, 25307, 25309, 25409, 25411, 25469, 25471, 25577, 25579, 25601, 25603, 25799, 25801, 25847, 25849, 25931, 25933, 25997, 25999, 26111, 26113, 26249, 26251, 26261, 26263, 26681, 26683, 26699, 26701, 26711, 26713, 26729, 26731]
private lemma twinChunk2_ok : checkTwins 17850 8925 twinChunk2 = true := by decide +kernel

private def twinChunk3 : List ℕ := [26861, 26863, 26879, 26881, 26891, 26893, 26951, 26953, 27059, 27061, 27107, 27109, 27239, 27241, 27281, 27283, 27407, 27409, 27479, 27481, 27527, 27529, 27539, 27541, 27581, 27583, 27689, 27691, 27737, 27739, 27749, 27751, 27791, 27793, 27917, 27919, 27941, 27943, 28097, 28099, 28109, 28111, 28181, 28183, 28277, 28279, 28307, 28309, 28349, 28351, 28409, 28411, 28547, 28549, 28571, 28573, 28619, 28621, 28661, 28663, 28751, 28753, 29021, 29023, 29129, 29131, 29207, 29209, 29387, 29389, 29399, 29401, 29567, 29569, 29669, 29671, 29759, 29761, 29879, 29881, 30011, 30013, 30089, 30091, 30137, 30139, 30269, 30271, 30389, 30391, 30467, 30469, 30491, 30493, 30557, 30559, 30839, 30841, 30851, 30853, 30869, 30871, 31079, 31081, 31121, 31123, 31151, 31153, 31181, 31183, 31247, 31249, 31319, 31321, 31391, 31393, 31511, 31513, 31541, 31543, 31721, 31723, 31727, 31729, 31769, 31771, 31847, 31849, 32027, 32029, 32057, 32059, 32117, 32119, 32141, 32143, 32189, 32191, 32297, 32299, 32321, 32323, 32369, 32371, 32411, 32413, 32441, 32443, 32531, 32533, 32561, 32563, 32609, 32611, 32717, 32719, 32801, 32803, 32831, 32833, 32909, 32911, 32939, 32941, 32969, 32971, 33071, 33073, 33149, 33151, 33179, 33181, 33287, 33289, 33329, 33331, 33347, 33349, 33587, 33589, 33599, 33601, 33617, 33619, 33749, 33751, 33767, 33769, 33809, 33811, 33827, 33829, 34031, 34033, 34127, 34129, 34157, 34159, 34211, 34213, 34259, 34261, 34301, 34303, 34367, 34369, 34469, 34471, 34499, 34501, 34511, 34513, 34589, 34591, 34649, 34651, 34757, 34759, 34841, 34843, 34847, 34849, 34961, 34963, 35051, 35053, 35081, 35083, 35279, 35281, 35447, 35449, 35507, 35509, 35531, 35533, 35591, 35593]
private lemma twinChunk3_ok : checkTwins 26775 8925 twinChunk3 = true := by decide +kernel

private def allTwins : List ℕ := twinChunk0 ++ twinChunk1 ++ twinChunk2 ++ twinChunk3

private lemma allTwins_spec : allTwins.Nodup ∧ ∀ x, x ∈ allTwins ↔ x < 35700 ∧ IsTwin x := by
  have ⟨hn0, hm0⟩ := checkTwins_sound 8925 0 twinChunk0 (by omega) twinChunk0_ok
  have ⟨hn1, hm1⟩ := checkTwins_sound 8925 8925 twinChunk1 (by omega) twinChunk1_ok
  have ⟨hn2, hm2⟩ := checkTwins_sound 8925 17850 twinChunk2 (by omega) twinChunk2_ok
  have ⟨hn3, hm3⟩ := checkTwins_sound 8925 26775 twinChunk3 (by omega) twinChunk3_ok
  have hdisj01 : List.Disjoint twinChunk0 twinChunk1 := fun x h0 h1 => by
    have := (hm0 x).mp h0; have := (hm1 x).mp h1; omega
  have hdisj01_2 : List.Disjoint (twinChunk0 ++ twinChunk1) twinChunk2 := fun x h01 h2 => by
    have h2' := (hm2 x).mp h2
    rcases List.mem_append.mp h01 with h0 | h1
    · have := (hm0 x).mp h0; omega
    · have := (hm1 x).mp h1; omega
  have hdisj012_3 : List.Disjoint (twinChunk0 ++ twinChunk1 ++ twinChunk2) twinChunk3 := fun x h012 h3 => by
    have h3' := (hm3 x).mp h3
    rcases List.mem_append.mp h012 with h01 | h2
    · rcases List.mem_append.mp h01 with h0 | h1
      · have := (hm0 x).mp h0; omega
      · have := (hm1 x).mp h1; omega
    · have := (hm2 x).mp h2; omega
  refine ⟨?_, fun x => ?_⟩
  · unfold allTwins
    exact ((hn0.append hn1 hdisj01).append hn2 hdisj01_2).append hn3 hdisj012_3
  · unfold allTwins
    simp only [List.mem_append, hm0, hm1, hm2, hm3]
    constructor
    · rintro (((⟨_, h2, h3⟩ | ⟨_, h2, h3⟩) | ⟨_, h2, h3⟩) | ⟨_, h2, h3⟩) <;> exact ⟨by omega, h3⟩
    · rintro ⟨hlt, ht⟩
      by_cases h0 : x < 8925
      · exact Or.inl (Or.inl (Or.inl ⟨by omega, h0, ht⟩))
      · by_cases h1 : x < 17850
        · exact Or.inl (Or.inl (Or.inr ⟨by omega, h1, ht⟩))
        · by_cases h2 : x < 26775
          · exact Or.inl (Or.inr ⟨by omega, h2, ht⟩)
          · exact Or.inr ⟨by omega, by omega, ht⟩

private def countPairs (k : ℕ) : List ℕ → ℕ → Option ℕ
  | [], acc => some acc
  | p :: ps, acc =>
    if p ≤ k then
      match isTwinFast (2 * k - p) with
      | none => none
      | some true => countPairs k ps (acc + 1)
      | some false => countPairs k ps acc
    else countPairs k ps acc

open Classical in
private lemma countPairs_spec (k : ℕ) (hk : 2 * k + 2 < 72361) :
    ∀ L : List ℕ, ∀ acc res : ℕ, L.Nodup → countPairs k L acc = some res →
      res = acc + (L.toFinset.filter (fun p => p ≤ k ∧ IsTwin (2 * k - p))).card := by
  intro L
  induction L with
  | nil =>
    intro acc res _ h
    simp only [countPairs, Option.some.injEq] at h
    subst h
    simp
  | cons p ps ih =>
    intro acc res hnod h
    rw [List.nodup_cons] at hnod
    rcases hnod with ⟨hpnot, hpsnod⟩
    have hpnotF : p ∉ ps.toFinset := by simpa using hpnot
    simp only [countPairs] at h
    rw [List.toFinset_cons, Finset.filter_insert]
    split_ifs at h with hpk
    · cases ht : isTwinFast (2 * k - p) with
      | none => simp [ht] at h
      | some b =>
        have hts := isTwinFast_spec (2 * k - p) b (by omega) ht
        cases b
        · simp only [ht] at h
          have hnt : ¬ IsTwin (2 * k - p) := fun hx => by have := hts.mpr hx; simp at this
          have hih := ih acc res hpsnod h
          have hcond : ¬ (p ≤ k ∧ IsTwin (2 * k - p)) := fun hc => hnt hc.2
          rw [if_neg hcond]
          exact hih
        · simp only [ht] at h
          have htp : IsTwin (2 * k - p) := hts.mp rfl
          have hih := ih (acc + 1) res hpsnod h
          have hcond : p ≤ k ∧ IsTwin (2 * k - p) := ⟨hpk, htp⟩
          rw [if_pos hcond, Finset.card_insert_of_notMem (by simp [hpnotF])]
          omega
    · have hih := ih acc res hpsnod h
      have hcond : ¬ (p ≤ k ∧ IsTwin (2 * k - p)) := fun hc => hpk hc.1
      rw [if_neg hcond]
      exact hih

open Classical in
private lemma c_eq_of_countPairs (k n : ℕ) (hk : k < 35700)
    (h : countPairs k allTwins 0 = some n) : c k = n := by
  have hspec := countPairs_spec k (by omega) allTwins 0 n allTwins_spec.1 h
  rw [Nat.zero_add] at hspec
  have hset : (Finset.range (k + 1)).filter (fun p => IsTwin p ∧ IsTwin (2 * k - p)) =
      allTwins.toFinset.filter (fun p => p ≤ k ∧ IsTwin (2 * k - p)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, allTwins_spec.2]
    constructor
    · rintro ⟨hlt, ht1, ht2⟩; exact ⟨⟨by omega, ht1⟩, by omega, ht2⟩
    · rintro ⟨⟨_, ht1⟩, hle, ht2⟩; exact ⟨by omega, ht1, ht2⟩
  rw [hspec]
  unfold c
  exact congrArg Finset.card hset

private def checkWits (L : List (ℕ × ℕ)) : Bool :=
  L.all (fun w => (1 ≤ w.2) && (w.2 < 35700) && (countPairs w.2 allTwins 0 == some w.1))

private def witChunk0 : List (ℕ × ℕ) := [(0, 1), (1, 3), (2, 5), (3, 11), (4, 24), (5, 60), (6, 57), (7, 149), (8, 120), (9, 270), (10, 144), (11, 810), (12, 105), (13, 150), (14, 351), (15, 420), (16, 330), (17, 1156), (18, 645), (19, 2142), (20, 666)]
private lemma witChunk0_ok : checkWits witChunk0 = true := by decide +kernel

private def witChunk1 : List (ℕ × ℕ) := [(21, 1290), (22, 1035), (23, 1050), (24, 945), (25, 2550), (26, 1170), (27, 2790), (28, 1860), (29, 3330), (30, 1806), (31, 3120), (32, 1155), (33, 5144), (34, 1770), (35, 2340), (36, 2394), (37, 2730), (38, 2205), (39, 2970), (40, 3060), (41, 5100)]
private lemma witChunk1_ok : checkWits witChunk1 = true := by decide +kernel

private def witChunk2 : List (ℕ × ℕ) := [(42, 2100), (43, 2310), (44, 1785), (45, 5280), (46, 2850), (47, 8294), (48, 2625), (49, 11234), (50, 3990), (51, 3360), (52, 2925), (53, 14279), (54, 3255), (55, 8970), (56, 4200), (57, 11940), (58, 5445), (59, 11339), (60, 4095), (61, 16904), (62, 3465)]
private lemma witChunk2_ok : checkWits witChunk2 = true := by decide +kernel

private def witChunk3 : List (ℕ × ℕ) := [(63, 5880), (64, 5475), (65, 13680), (66, 5145), (67, 10890), (68, 5985), (69, 8820), (70, 5460), (71, 17490), (72, 7140), (73, 19140), (74, 5775), (75, 17190), (76, 8190), (77, 11700), (78, 8625), (79, 19634), (80, 8610), (81, 16830), (82, 9030), (83, 29760)]
private lemma witChunk3_ok : checkWits witChunk3 = true := by decide +kernel

private def witChunk4 : List (ℕ × ℕ) := [(84, 8085), (85, 21944), (86, 11571), (87, 9240), (88, 6930), (89, 35699), (90, 10065), (91, 10710), (92, 8925), (93, 19890), (94, 8295), (95, 27929), (96, 12285), (97, 11550), (98, 11235), (99, 26730), (100, 14190)]
private lemma witChunk4_ok : checkWits witChunk4 = true := by decide +kernel

private def allWits : List (ℕ × ℕ) := witChunk0 ++ witChunk1 ++ witChunk2 ++ witChunk3 ++ witChunk4

private lemma allWits_covers : ∀ n : Fin 101, ∃ w ∈ allWits, w.1 = n.val := by decide +kernel

private lemma allWits_ok : ∀ w ∈ allWits, 1 ≤ w.2 ∧ w.2 < 35700 ∧ countPairs w.2 allTwins 0 = some w.1 := by
  have hok : checkWits allWits = true := by
    unfold allWits checkWits
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨witChunk0_ok, witChunk1_ok⟩, witChunk2_ok⟩, witChunk3_ok⟩, witChunk4_ok⟩
  intro w hw
  unfold checkWits at hok
  have h := List.all_eq_true.mp hok w hw
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

end OMA_oeis_a376287_R1_H1

theorem OMA.solution : OMA.R_oeis_a376287_R1.H1 := by
  intro n hn
  obtain ⟨⟨n', k⟩, hmem, hn'⟩ := OMA_oeis_a376287_R1_H1.allWits_covers ⟨n, by omega⟩
  dsimp only at hn'
  subst hn'
  obtain ⟨hk1, hklt, hcp⟩ := OMA_oeis_a376287_R1_H1.allWits_ok (n', k) hmem
  exact ⟨k, hk1, OMA_oeis_a376287_R1_H1.c_eq_of_countPairs k n' hklt hcp⟩
