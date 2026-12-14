import OMAReductions.R_oeis_a291056_R1

open OMA.S_oeis_a291056

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
private def fact31 : ℕ := 8222838654177922817725562880000000
private theorem fact31_eq : Nat.factorial 31 = fact31 := by decide +kernel

private def isSmallPrime (p : ℕ) : Bool :=
  if p ≤ 31 then decide (p ∈ smallPrimes)
  else decide (p < 1098 ∧ p.gcd fact31 = 1)

private theorem isSmallPrime_sound {p : ℕ} (h : isSmallPrime p = true) : p.Prime := by
  unfold isSmallPrime at h
  split at h
  · have hm : p ∈ smallPrimes := of_decide_eq_true h
    simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rename_i hgt
    have hc := of_decide_eq_true h
    rw [← fact31_eq] at hc
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro d hd hsq hdiv
    have hrt : p.sqrt < 34 := Nat.sqrt_lt.mpr (by omega)
    have hd31 : d ≤ 31 := by
      by_contra h32
      have h32' : d = 32 ∨ d = 33 := by omega
      rcases h32' with rfl | rfl
      · have h2 : 2 ∣ p := dvd_trans (by decide : 2 ∣ 32) hdiv
        have hf : 2 ∣ Nat.factorial 31 := Nat.dvd_factorial (by decide) (by decide)
        have hg := Nat.dvd_gcd h2 hf
        rw [hc.2, Nat.dvd_one] at hg
        omega
      · have h3 : 3 ∣ p := dvd_trans (by decide : 3 ∣ 33) hdiv
        have hf : 3 ∣ Nat.factorial 31 := Nat.dvd_factorial (by decide) (by decide)
        have hg := Nat.dvd_gcd h3 hf
        rw [hc.2, Nat.dvd_one] at hg
        omega
    have hf := Nat.dvd_factorial (by omega : 0 < d) hd31
    have hg := Nat.dvd_gcd hdiv hf
    rw [hc.2, Nat.dvd_one] at hg
    omega

private def primeChunks : List (ℕ × ℕ × List ℕ) := [
  (2, 30030, [2, 3, 5, 7, 11, 13]),
  (17, 247110827, [17, 19, 23, 29, 31, 37]),
  (41, 310692537866322378582047, [41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]),
  (101, 8274866405122821515015906055552793994408335174827004117, [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229]),
  (233, 366365170764632631662783860901353731495796508039445325796187797667035313193061, [233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419]),
  (421, 27953823192491485810956808236891253856933818501233778313927095367931275301139340734139496428708956264631789, [421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659]),
  (661, 200473093626565457420234784937553241513752397515972796799217432253884379241126709187036511000055161, [661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887]),
  (907, 1112377756092546909457107966081859612396591804301709148709308231003515577054750659411493811, [907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097])
]

private def nextLo : List (ℕ × ℕ × List ℕ) → ℕ
  | [] => 1098
  | c :: _ => c.1

private def checkChain : ℕ → List (ℕ × ℕ × List ℕ) → Bool
  | lo, [] => lo == 1098
  | lo, (minP, P, ps) :: rest =>
    let hi := nextLo rest
    (minP == lo) && (P == ps.prod) && ps.all isSmallPrime &&
    (List.range (hi - lo)).all (fun i =>
      let d := lo + i
      decide (d < 2) || decide (d ∈ ps) ||
      (List.range 34).any (fun t => decide (2 ≤ t ∧ t < d ∧ d % t = 0))) &&
    checkChain hi rest

private theorem chain_valid : checkChain 2 primeChunks = true := by decide +kernel

private def stripPrime (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, m => (0, m)
  | fuel + 1, m =>
    if m % p == 0 then
      let r := stripPrime p fuel (m / p)
      (r.1 + 1, r.2)
    else (0, m)

private theorem stripPrime_spec {p fuel m : ℕ} (hp : 2 ≤ p) (hm0 : 0 < m) (hmf : m < 2 ^ fuel) :
    let r := stripPrime p fuel m
    m = p ^ r.1 * r.2 ∧ ¬ (p ∣ r.2) ∧ 0 < r.2 ∧ r.2 ≤ m := by
  induction fuel generalizing m with
  | zero => simp at hmf; omega
  | succ fuel ih =>
    simp only [stripPrime]
    split
    · rename_i hmod
      have hmod0 : m % p = 0 := of_decide_eq_true hmod
      have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero hmod0
      have hpos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm0 hdvd) (by omega)
      have hmul : 2 * (m / p) ≤ m :=
        (Nat.mul_le_mul_right _ hp).trans (Nat.mul_div_cancel' hdvd).le
      have hlt : m / p < 2 ^ fuel := by rw [pow_succ'] at hmf; omega
      obtain ⟨heq, hnd, hrpos, hrle⟩ := ih hpos hlt
      refine ⟨?_, hnd, hrpos, le_trans hrle (Nat.div_le_self m p)⟩
      calc m = p * (m / p) := (Nat.mul_div_cancel' hdvd).symm
        _ = p * (p ^ (stripPrime p fuel (m / p)).1 * (stripPrime p fuel (m / p)).2) :=
            congrArg (p * ·) heq
        _ = p ^ ((stripPrime p fuel (m / p)).1 + 1) * (stripPrime p fuel (m / p)).2 := by
            rw [pow_succ', mul_assoc]
    · rename_i hmod
      have hmod0 : m % p ≠ 0 := fun h => hmod (decide_eq_true h)
      refine ⟨by simp, fun hd => hmod0 (Nat.mod_eq_zero_of_dvd hd), hm0, le_refl m⟩

private theorem squarefree_prime_pow_iff {p e : ℕ} (hp : p.Prime) :
    Squarefree (p ^ e) ↔ e ≤ 1 := by
  cases e with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simpa using hp.squarefree
    | succ j =>
      constructor
      · intro hsq
        have hdvd : p * p ∣ p ^ (j + 2) := ⟨p ^ j, by ring⟩
        exact (hp.ne_one (Nat.isUnit_iff.mp (hsq p hdvd))).elim
      · omega

private def stripList : List ℕ → ℕ → ℕ → Bool → ℕ × ℕ × Bool
  | [], m, cnt, sqf => (m, cnt, sqf)
  | p :: ps, m, cnt, sqf =>
    if m % p == 0 then
      let r := stripPrime p 22 m
      stripList ps r.2 (cnt + r.1) (sqf && decide (r.1 ≤ 1))
    else
      stripList ps m cnt sqf

private theorem stripList_spec {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) :
    ∀ {m cnt : ℕ} {sqf : Bool}, 0 < m → m < 2 ^ 22 →
      let r := stripList ps m cnt sqf
      0 < r.1 ∧ r.1 ≤ m ∧ r.1 ∣ m ∧
      cnt + m.primeFactorsList.length = r.2.1 + r.1.primeFactorsList.length ∧
      ((sqf = true ∧ Squarefree m) ↔ (r.2.2 = true ∧ Squarefree r.1)) ∧
      (∀ p ∈ ps, ¬ (p ∣ r.1)) := by
  induction ps with
  | nil =>
    intro m cnt sqf hm0 _
    exact ⟨hm0, le_refl m, dvd_refl m, rfl, Iff.rfl, fun _ h => nomatch h⟩
  | cons p ps ih =>
    intro m cnt sqf hm0 hmf
    have hp : p.Prime := hps p List.mem_cons_self
    have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (List.mem_cons_of_mem p hq)
    simp only [stripList]
    split
    · have hsp := stripPrime_spec hp.two_le hm0 hmf
      obtain ⟨heq, hnd, hm'0, hm'le⟩ := hsp
      set e := (stripPrime p 22 m).1
      set m' := (stripPrime p 22 m).2
      have hih := ih hps' hm'0 (lt_of_le_of_lt hm'le hmf) (cnt := cnt + e) (sqf := sqf && decide (e ≤ 1))
      obtain ⟨hr0, hrle, hrdvd, hlen, hsq, hno⟩ := hih
      have hlen1 : m.primeFactorsList.length = e + m'.primeFactorsList.length := by
        have hperm := Nat.perm_primeFactorsList_mul (pow_ne_zero e hp.ne_zero) hm'0.ne'
        rw [heq, hperm.length_eq, List.length_append, hp.primeFactorsList_pow, List.length_replicate]
      have hsq1 : Squarefree m ↔ e ≤ 1 ∧ Squarefree m' := by
        have hcop : (p ^ e).Coprime m' := (hp.coprime_iff_not_dvd.mpr hnd).pow_left e
        rw [heq, Nat.squarefree_mul_iff, and_iff_right hcop, squarefree_prime_pow_iff hp]
      refine ⟨hr0, le_trans hrle hm'le, dvd_trans hrdvd ⟨p ^ e, by rw [heq, mul_comm]⟩, ?_, ?_, ?_⟩
      · omega
      · rw [← hsq]; simp only [Bool.and_eq_true, decide_eq_true_eq, hsq1]; tauto
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact fun hd => hnd (dvd_trans hd hrdvd)
        · exact hno q hq'
    · rename_i hmod
      have hnd : ¬ (p ∣ m) := fun hd => hmod (decide_eq_true (Nat.mod_eq_zero_of_dvd hd))
      have hih := ih hps' hm0 hmf (cnt := cnt) (sqf := sqf)
      obtain ⟨hr0, hrle, hrdvd, hlen, hsq, hno⟩ := hih
      refine ⟨hr0, hrle, hrdvd, hlen, hsq, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact fun hd => hnd (dvd_trans hd hrdvd)
      · exact hno q hq'

private def stripChunks : List (ℕ × ℕ × List ℕ) → ℕ → ℕ → Bool → ℕ × ℕ × Bool
  | [], m, cnt, sqf => (m, cnt, sqf)
  | (minP, P, ps) :: cs, m, cnt, sqf =>
    if m < minP * minP then (m, cnt, sqf)
    else if m.gcd P == 1 then stripChunks cs m cnt sqf
    else
      let r := stripList ps m cnt sqf
      stripChunks cs r.1 r.2.1 r.2.2

private theorem prime_of_lt_sq_no_dvd {m lo : ℕ} (hm1 : 1 < m) (hsq : m < lo * lo)
    (hno : ∀ q, q.Prime → q < lo → ¬ q ∣ m) : m.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
  intro d hd hdsq hdiv
  have hq : d.minFac.Prime := Nat.minFac_prime (by omega)
  have hqle : d.minFac ≤ d := Nat.minFac_le (by omega)
  have hrt : m.sqrt < lo := Nat.sqrt_lt.mpr hsq
  exact hno d.minFac hq (by omega) (dvd_trans (Nat.minFac_dvd d) hdiv)

private theorem stripChunks_spec :
    ∀ (cs : List (ℕ × ℕ × List ℕ)) (lo : ℕ), checkChain lo cs = true →
      ∀ {m cnt : ℕ} {sqf : Bool}, 0 < m → m < 1098 * 1098 →
        (∀ q, q.Prime → q < lo → ¬ q ∣ m) →
        let r := stripChunks cs m cnt sqf
        (r.1 = 1 ∨ r.1.Prime) ∧
        cnt + m.primeFactorsList.length = r.2.1 + r.1.primeFactorsList.length ∧
        ((sqf = true ∧ Squarefree m) ↔ (r.2.2 = true ∧ Squarefree r.1)) := by
  intro cs
  induction cs with
  | nil =>
    intro lo hch m cnt sqf hm0 hhi hno
    simp only [checkChain, beq_iff_eq] at hch
    subst hch
    dsimp only [stripChunks]
    refine ⟨?_, rfl, Iff.rfl⟩
    by_cases hm1 : m = 1
    · left; exact hm1
    · right; exact prime_of_lt_sq_no_dvd (by omega) hhi hno
  | cons c cs ih =>
    intro lo hch m cnt sqf hm0 hhi hno
    rcases c with ⟨minP, P, ps⟩
    simp only [checkChain, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hch
    obtain ⟨⟨⟨⟨hmin, hP⟩, hps⟩, hcov⟩, hrest⟩ := hch
    subst hmin
    have hps' : ∀ p ∈ ps, p.Prime := fun p hp => isSmallPrime_sound (hps p hp)
    have hcov' : ∀ q, q.Prime → minP ≤ q → q < nextLo cs → q ∈ ps := by
      intro q hq h1 h2
      have hq' := hcov (q - minP) (List.mem_range.mpr (by omega))
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hq'
      have hdeq : minP + (q - minP) = q := by omega
      rw [hdeq] at hq'
      rcases hq' with (hlt | hmem) | ⟨t, _, ht2, htd, hmod⟩
      · have := hq.two_le; omega
      · exact hmem
      · rcases hq.eq_one_or_self_of_dvd t (Nat.dvd_of_mod_eq_zero hmod) with h1' | hself <;> omega
    simp only [stripChunks]
    split
    · rename_i hlt
      refine ⟨?_, rfl, Iff.rfl⟩
      by_cases hm1 : m = 1
      · left; exact hm1
      · right; exact prime_of_lt_sq_no_dvd (by omega) hlt hno
    · split
      · rename_i hgcd
        have hg1 : m.gcd P = 1 := of_decide_eq_true hgcd
        apply ih (nextLo cs) hrest hm0 hhi
        intro q hq hqlt
        by_cases h1 : q < minP
        · exact hno q hq h1
        · have hqm : q ∈ ps := hcov' q hq (by omega) hqlt
          intro hqm_dvd
          have hqP : q ∣ P := by rw [hP]; exact List.dvd_prod hqm
          have h1' : q ∣ 1 := hg1 ▸ Nat.dvd_gcd hqm_dvd hqP
          rw [Nat.dvd_one] at h1'
          have := hq.two_le; omega
      · have hmf : m < 2 ^ 22 := by omega
        have hsl := stripList_spec hps' hm0 hmf (cnt := cnt) (sqf := sqf)
        obtain ⟨hm'0, hm'le, hm'dvd, hlen1, hsq1, hno1⟩ := hsl
        set r1 := stripList ps m cnt sqf
        have hno_next : ∀ q, q.Prime → q < nextLo cs → ¬ q ∣ r1.1 := by
          intro q hq hqlt
          by_cases h1 : q < minP
          · exact fun hd => hno q hq h1 (dvd_trans hd hm'dvd)
          · exact hno1 q (hcov' q hq (by omega) hqlt)
        have hih := ih (nextLo cs) hrest hm'0 (lt_of_le_of_lt hm'le hhi) hno_next (cnt := r1.2.1) (sqf := r1.2.2)
        obtain ⟨hfin, hlen2, hsq2⟩ := hih
        exact ⟨hfin, by omega, hsq1.trans hsq2⟩

private def factorStats (m : ℕ) : ℕ × Bool :=
  let r := stripChunks primeChunks m 0 true
  if r.1 == 1 then (r.2.1, r.2.2) else (r.2.1 + 1, r.2.2)

private theorem factorStats_spec {m : ℕ} (hm0 : 0 < m) (hhi : m < 1098 * 1098) :
    (factorStats m).1 = m.primeFactorsList.length ∧ ((factorStats m).2 = true ↔ Squarefree m) := by
  have hsc := stripChunks_spec primeChunks 2 chain_valid hm0 hhi
    (fun q hq hlt => by have := hq.two_le; omega) (cnt := 0) (sqf := true)
  obtain ⟨hfin, hlen, hsq⟩ := hsc
  unfold factorStats
  set r := stripChunks primeChunks m 0 true
  dsimp only
  by_cases h1 : r.1 = 1
  · simp only [h1, beq_self_eq_true, ↓reduceIte]
    rw [h1] at hlen hsq
    simp only [Nat.primeFactorsList_one, List.length_nil, add_zero, zero_add, true_and,
      squarefree_one, and_true] at hlen hsq
    exact ⟨hlen.symm, hsq.symm⟩
  · have hbeq : (r.1 == 1) = false := beq_false_of_ne h1
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have hrprime : r.1.Prime := hfin.resolve_left h1
    rw [Nat.primeFactorsList_prime hrprime] at hlen
    simp only [List.length_singleton, zero_add] at hlen
    simp only [true_and, hrprime.squarefree, and_true] at hsq
    exact ⟨hlen.symm, hsq.symm⟩

private def scanIntervalAux (r : ℕ) : ℕ → ℕ → Bool → ℕ → Bool × ℕ
  | 0, _, ok, acc => (ok, acc)
  | len + 1, m, ok, acc =>
    let fs := factorStats m
    let ok' := ok && !(fs.1 == r && fs.2)
    let acc' := if fs.1 == r then acc + 1 else acc
    scanIntervalAux r len (m + 1) ok' acc'

private def scanInterval (r len m : ℕ) : Bool × ℕ :=
  scanIntervalAux r len m true 0

private theorem scanIntervalAux_spec (r : ℕ) :
    ∀ (len m : ℕ) (ok : Bool) (acc : ℕ), 0 < m → m + len ≤ 1098 * 1098 →
      ((scanIntervalAux r len m ok acc).1 = true ↔
        ok = true ∧ ∀ x, m ≤ x → x < m + len → x.primeFactorsList.length = r → ¬ Squarefree x) ∧
      (scanIntervalAux r len m ok acc).2 =
        acc + ((Finset.Ico m (m + len)).filter (fun x => x.primeFactorsList.length = r)).card := by
  intro len
  induction len with
  | zero =>
    intro m ok acc _ _
    refine ⟨?_, by simp [scanIntervalAux]⟩
    simp only [scanIntervalAux]
    exact ⟨fun h => ⟨h, fun x h1 h2 => by omega⟩, fun h => h.1⟩
  | succ len ih =>
    intro m ok acc hm0 hhi
    have hfs := factorStats_spec hm0 (by omega)
    set fs := factorStats m
    set ok' := ok && !(fs.1 == r && fs.2)
    set acc' := if fs.1 == r then acc + 1 else acc
    have hih := ih (m + 1) ok' acc' (by omega) (by omega)
    simp only [scanIntervalAux]
    constructor
    · rw [hih.1]
      simp only [ok', Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        beq_eq_false_iff_ne, hfs.1]
      constructor
      · intro ⟨⟨hok, hhere⟩, hrest⟩
        refine ⟨hok, fun x hx1 hx2 hxr hsq => ?_⟩
        rcases eq_or_lt_of_le hx1 with rfl | hlt
        · rcases hhere with hne | hnsq
          · exact hne hxr
          · have ht := hfs.2.mpr hsq
            rw [hnsq] at ht
            exact Bool.noConfusion ht
        · exact hrest x (by omega) (by omega) hxr hsq
      · intro ⟨hok, hall⟩
        refine ⟨⟨hok, ?_⟩, fun x hx1 hx2 hxr hsq => hall x (by omega) (by omega) hxr hsq⟩
        by_cases heq : m.primeFactorsList.length = r
        · right
          have hnsq := hall m (le_refl m) (by omega) heq
          cases h2 : (factorStats m).2
          · rfl
          · exact absurd (hfs.2.mp h2) hnsq
        · left; exact heq
    · rw [hih.2]
      have hico : Finset.Ico m (m + (len + 1)) = insert m (Finset.Ico (m + 1) (m + 1 + len)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.filter_insert]
      have hnm : m ∉ (Finset.Ico (m + 1) (m + 1 + len)).filter (fun x => x.primeFactorsList.length = r) := by
        simp only [Finset.mem_filter, Finset.mem_Ico]; omega
      simp only [acc', fs, hfs.1]
      by_cases heq : m.primeFactorsList.length = r
      · simp [heq, Finset.card_insert_of_notMem hnm]; omega
      · simp [heq]

private theorem scanInterval_spec (r len m : ℕ) (hm0 : 0 < m) (hhi : m + len ≤ 1098 * 1098) :
    ((scanInterval r len m).1 = true ↔
      ∀ x, m ≤ x → x < m + len → x.primeFactorsList.length = r → ¬ Squarefree x) ∧
    (scanInterval r len m).2 =
      ((Finset.Ico m (m + len)).filter (fun x => x.primeFactorsList.length = r)).card := by
  have h := scanIntervalAux_spec r len m true 0 hm0 hhi
  simpa [scanInterval] using h

private def checkEntry (e : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let n := e.1; let p := e.2.1; let k := e.2.2.1; let r := e.2.2.2
  decide (0 < p ∧ p < k ∧ k < 1098 * 1098) &&
  let fp := factorStats p
  let fk := factorStats k
  (fp.1 == r && fp.2) &&
  (fk.1 == r && fk.2) &&
  let sc := scanInterval r (k - p - 1) (p + 1)
  sc.1 && (sc.2 + 1 == n)

private theorem entry_gives_A077618 {n p k r : ℕ} (h : checkEntry (n, p, k, r) = true) :
    1 ≤ k ∧ A077618 k = n := by
  simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hp0, hpk, hkhi⟩, ⟨⟨hfp1, hfp2⟩, hfk1, hfk2⟩, hsc1, hsc2⟩ := h
  have hfp := factorStats_spec hp0 (by omega)
  have hfk := factorStats_spec (by omega : 0 < k) hkhi
  have hpr : p.primeFactorsList.length = r := hfp.1.symm.trans hfp1
  have hpsq : Squarefree p := hfp.2.mp hfp2
  have hkr : k.primeFactorsList.length = r := hfk.1.symm.trans hfk1
  have hksq : Squarefree k := hfk.2.mp hfk2
  have hsc := scanInterval_spec r (k - p - 1) (p + 1) (by omega) (by omega)
  have hno := hsc.1.mp hsc1
  have hset : {m : ℕ | 0 < m ∧ A076734 m = k} =
      ((insert k ((Finset.Ico (p + 1) (p + 1 + (k - p - 1))).filter
        (fun x => x.primeFactorsList.length = r)) : Finset ℕ) : Set ℕ) := by
    ext m
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · intro ⟨hm0, hA⟩
      unfold A076734 at hA
      set E := {s : ℕ | m ≤ s ∧ Squarefree s ∧ s.primeFactorsList.length = m.primeFactorsList.length}
      have hEne : E.Nonempty := by
        by_contra hEmp
        rw [Set.not_nonempty_iff_eq_empty.mp hEmp, Nat.sInf_empty] at hA
        omega
      have hkE : k ∈ E := hA ▸ Nat.sInf_mem hEne
      have hmk : m ≤ k := hkE.1
      have hmr : m.primeFactorsList.length = r := hkE.2.2.symm.trans hkr
      have hpm : p < m := by
        by_contra hmp
        have hpE : p ∈ E := ⟨by omega, hpsq, hpr.trans hmr.symm⟩
        have hle : sInf E ≤ p := Nat.sInf_le hpE
        rw [hA] at hle
        omega
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · left; rfl
      · right; exact ⟨⟨by omega, by omega⟩, hmr⟩
    · intro hm
      have ⟨hpm, hmk, hmr⟩ : p < m ∧ m ≤ k ∧ m.primeFactorsList.length = r := by
        rcases hm with rfl | ⟨⟨h1, h2⟩, h3⟩
        · exact ⟨hpk, le_rfl, hkr⟩
        · exact ⟨by omega, by omega, h3⟩
      refine ⟨by omega, ?_⟩
      unfold A076734
      set E := {s : ℕ | m ≤ s ∧ Squarefree s ∧ s.primeFactorsList.length = m.primeFactorsList.length}
      have hkE : k ∈ E := ⟨hmk, hksq, hkr.trans hmr.symm⟩
      apply le_antisymm (Nat.sInf_le hkE)
      apply le_csInf ⟨k, hkE⟩
      intro s hs
      have hms : m ≤ s := hs.1
      by_contra hsk
      exact hno s (by omega) (by omega) (hs.2.2.trans hmr) hs.2.1
  refine ⟨by omega, ?_⟩
  unfold A077618
  rw [hset, Set.ncard_coe_finset]
  have hknm : k ∉ (Finset.Ico (p + 1) (p + 1 + (k - p - 1))).filter
      (fun x => x.primeFactorsList.length = r) := by
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  rw [Finset.card_insert_of_notMem hknm, ← hsc.2, hsc2]

private def wBlock_0 : List (ℕ × ℕ × ℕ × ℕ) := [(1, 2, 3, 1), (2, 2035, 2037, 3), (3, 3355, 3358, 3), (4, 602, 606, 3)]
private theorem wBlockOK_0 : wBlock_0.all checkEntry = true := by decide +kernel
private def wBlock_1 : List (ℕ × ℕ × ℕ × ℕ) := [(5, 672423, 672429, 4), (6, 487203, 487210, 4), (7, 208662, 208677, 4), (8, 644442, 644457, 4)]
private theorem wBlockOK_1 : wBlock_1.all checkEntry = true := by decide +kernel
private def wBlock_2 : List (ℕ × ℕ × ℕ × ℕ) := [(9, 624110, 624130, 4), (10, 204315, 204334, 4), (11, 637510, 637545, 4), (12, 272910, 272958, 5)]
private theorem wBlockOK_2 : wBlock_2.all checkEntry = true := by decide +kernel
private def wBlock_3 : List (ℕ × ℕ × ℕ × ℕ) := [(13, 1168937, 1168986, 5), (14, 167118, 167178, 5), (15, 1021614, 1021670, 5), (16, 798006, 798070, 5)]
private theorem wBlockOK_3 : wBlock_3.all checkEntry = true := by decide +kernel
private def wBlock_4 : List (ℕ × ℕ × ℕ × ℕ) := [(17, 788730, 788810, 5), (18, 121394, 121485, 5), (19, 1056678, 1056770, 5), (20, 1071030, 1071130, 5)]
private theorem wBlockOK_4 : wBlock_4.all checkEntry = true := by decide +kernel
private def wBlock_5 : List (ℕ × ℕ × ℕ × ℕ) := [(21, 22310, 22407, 4), (22, 385530, 385662, 5), (23, 3542, 3666, 4), (24, 764830, 764970, 5)]
private theorem wBlockOK_5 : wBlock_5.all checkEntry = true := by decide +kernel
private def wBlock_6 : List (ℕ × ℕ × ℕ × ℕ) := [(25, 449130, 449274, 5), (26, 163618, 163770, 5), (27, 72870, 73038, 5), (28, 711930, 712110, 5)]
private theorem wBlockOK_6 : wBlock_6.all checkEntry = true := by decide +kernel
private def wBlock_7 : List (ℕ × ℕ × ℕ × ℕ) := [(29, 629790, 629958, 5), (30, 476130, 476322, 5), (31, 375410, 375630, 5), (32, 1093326, 1093542, 5)]
private theorem wBlockOK_7 : wBlock_7.all checkEntry = true := by decide +kernel
private def wBlock_8 : List (ℕ × ℕ × ℕ × ℕ) := [(33, 376390, 376618, 5), (34, 151305, 151554, 5), (35, 22610, 22890, 5), (36, 368830, 369070, 5)]
private theorem wBlockOK_8 : wBlock_8.all checkEntry = true := by decide +kernel
private def wBlock_9 : List (ℕ × ℕ × ℕ × ℕ) := [(37, 223905, 224130, 5), (38, 371130, 371382, 5), (39, 131970, 132258, 5), (40, 140658, 140970, 5)]
private theorem wBlockOK_9 : wBlock_9.all checkEntry = true := by decide +kernel
private def wBlock_10 : List (ℕ × ℕ × ℕ × ℕ) := [(41, 599830, 600270, 6), (42, 1019130, 1019590, 6), (43, 86086, 86430, 5), (44, 78870, 79230, 5)]
private theorem wBlockOK_10 : wBlock_10.all checkEntry = true := by decide +kernel
private def wBlock_11 : List (ℕ × ℕ × ℕ × ℕ) := [(45, 5610, 6006, 5), (46, 528666, 529023, 5), (47, 978054, 978670, 6), (48, 2310, 2730, 5)]
private theorem wBlockOK_11 : wBlock_11.all checkEntry = true := by decide +kernel
private def wBlock_12 : List (ℕ × ℕ × ℕ × ℕ) := [(49, 1190046, 1190595, 6), (50, 606970, 607530, 6), (51, 426426, 426930, 6), (52, 1035870, 1036490, 6)]
private theorem wBlockOK_12 : wBlock_12.all checkEntry = true := by decide +kernel
private def wBlock_13 : List (ℕ × ℕ × ℕ × ℕ) := [(53, 932190, 932790, 6), (54, 1080690, 1081290, 6), (55, 1068870, 1069530, 6), (56, 948822, 949494, 6)]
private theorem wBlockOK_13 : wBlock_13.all checkEntry = true := by decide +kernel
private def wBlock_14 : List (ℕ × ℕ × ℕ × ℕ) := [(57, 459030, 459690, 6), (58, 504735, 505362, 6), (59, 96222, 96690, 5), (60, 10626, 11130, 5)]
private theorem wBlockOK_14 : wBlock_14.all checkEntry = true := by decide +kernel
private def wBlock_15 : List (ℕ × ℕ × ℕ × ℕ) := [(61, 847770, 848470, 6), (62, 498498, 499290, 6), (63, 1096410, 1097070, 6), (64, 17710, 18330, 5)]
private theorem wBlockOK_15 : wBlock_15.all checkEntry = true := by decide +kernel
private def wBlock_16 : List (ℕ × ℕ × ℕ × ℕ) := [(65, 1156610, 1157442, 6), (66, 712470, 713310, 6), (67, 322770, 323610, 6), (68, 1118130, 1118910, 6)]
private theorem wBlockOK_16 : wBlock_16.all checkEntry = true := by decide +kernel
private def wBlock_17 : List (ℕ × ℕ × ℕ × ℕ) := [(69, 742170, 743070, 6), (70, 285285, 286230, 6), (71, 2730, 3570, 5), (72, 4830, 5610, 5)]
private theorem wBlockOK_17 : wBlock_17.all checkEntry = true := by decide +kernel
private def wBlock_18 : List (ℕ × ℕ × ℕ × ℕ) := [(73, 434010, 434910, 6), (74, 689010, 689910, 6), (75, 839454, 840378, 6), (76, 789222, 790230, 6)]
private theorem wBlockOK_18 : wBlock_18.all checkEntry = true := by decide +kernel
private def wBlock_19 : List (ℕ × ℕ × ℕ × ℕ) := [(77, 6630, 7410, 5), (78, 818090, 818958, 6), (79, 7854, 8610, 5), (80, 1093470, 1094478, 6)]
private theorem wBlockOK_19 : wBlock_19.all checkEntry = true := by decide +kernel
private def wBlock_20 : List (ℕ × ℕ × ℕ × ℕ) := [(81, 806610, 807690, 6), (82, 1135974, 1136982, 6), (83, 951762, 952770, 6), (84, 448630, 449790, 6)]
private theorem wBlockOK_20 : wBlock_20.all checkEntry = true := by decide +kernel
private def wBlock_21 : List (ℕ × ℕ × ℕ × ℕ) := [(85, 872610, 873642, 6), (86, 437190, 438438, 6), (87, 1126230, 1127346, 6), (88, 1025430, 1026410, 6)]
private theorem wBlockOK_21 : wBlock_21.all checkEntry = true := by decide +kernel
private def wBlock_22 : List (ℕ × ℕ × ℕ × ℕ) := [(89, 993174, 994290, 6), (90, 263670, 264810, 6), (91, 490854, 491946, 6), (92, 631470, 632730, 6)]
private theorem wBlockOK_22 : wBlock_22.all checkEntry = true := by decide +kernel
private def wBlock_23 : List (ℕ × ℕ × ℕ × ℕ) := [(93, 668382, 669630, 6), (94, 1184730, 1185954, 6), (95, 257070, 258258, 6), (96, 385770, 387030, 6)]
private theorem wBlockOK_23 : wBlock_23.all checkEntry = true := by decide +kernel
private def wBlock_24 : List (ℕ × ℕ × ℕ × ℕ) := [(97, 153510, 154770, 6), (98, 213486, 214890, 6), (99, 650370, 651630, 6), (100, 1112034, 1113330, 6)]
private theorem wBlockOK_24 : wBlock_24.all checkEntry = true := by decide +kernel

private def allBlocks : List (List (ℕ × ℕ × ℕ × ℕ)) := [
  wBlock_0, wBlock_1, wBlock_2, wBlock_3, wBlock_4,
  wBlock_5, wBlock_6, wBlock_7, wBlock_8, wBlock_9,
  wBlock_10, wBlock_11, wBlock_12, wBlock_13, wBlock_14,
  wBlock_15, wBlock_16, wBlock_17, wBlock_18, wBlock_19,
  wBlock_20, wBlock_21, wBlock_22, wBlock_23, wBlock_24
]

private def allWitnesses : List (ℕ × ℕ × ℕ × ℕ) := allBlocks.flatten

private theorem allBlocks_ok : ∀ b ∈ allBlocks, b.all checkEntry = true := by
  intro b hb
  simp only [allBlocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wBlockOK_0
  · exact wBlockOK_1
  · exact wBlockOK_2
  · exact wBlockOK_3
  · exact wBlockOK_4
  · exact wBlockOK_5
  · exact wBlockOK_6
  · exact wBlockOK_7
  · exact wBlockOK_8
  · exact wBlockOK_9
  · exact wBlockOK_10
  · exact wBlockOK_11
  · exact wBlockOK_12
  · exact wBlockOK_13
  · exact wBlockOK_14
  · exact wBlockOK_15
  · exact wBlockOK_16
  · exact wBlockOK_17
  · exact wBlockOK_18
  · exact wBlockOK_19
  · exact wBlockOK_20
  · exact wBlockOK_21
  · exact wBlockOK_22
  · exact wBlockOK_23
  · exact wBlockOK_24

private theorem allWitnesses_ok : ∀ e ∈ allWitnesses, checkEntry e = true := by
  intro e he
  obtain ⟨b, hb, heb⟩ := List.mem_flatten.mp he
  exact List.all_eq_true.mp (allBlocks_ok b hb) e heb

private theorem witness_exists_mem :
    (List.range 100).all (fun i => allWitnesses.any (fun e => e.1 == i + 1)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a291056_R1.H1 := by
  intro n hle h1
  have hmem := List.all_eq_true.mp witness_exists_mem (n - 1) (List.mem_range.mpr (by omega))
  obtain ⟨⟨m, p, k, r⟩, hm_in, hmeq⟩ := List.any_eq_true.mp hmem
  have hmn : m = n := by
    have := of_decide_eq_true hmeq
    omega
  subst hmn
  exact ⟨k, entry_gives_A077618 (allWitnesses_ok (m, p, k, r) hm_in)⟩
