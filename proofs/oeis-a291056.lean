import OMAStatements.S_oeis_a291056
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-!
# Reduction oeis-a291056.R1: the range n ≤ 100 and the tail n > 100

The statement is a claim about every natural number n. I split it at n = 100:

* H1: the claim for n ≤ 100, a finite range that can be settled case by case.
* H2: the claim for every n > 100.
-/

namespace OMA.R_oeis_a291056_R1

open OMA.S_oeis_a291056

/-- The finite range n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 100 → 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ A077618 k = n

/-- The tail n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ A077618 k = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a291056.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 100 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a291056_R1


namespace OMACombCase1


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

theorem oeis_a291056_case1Proof : OMA.R_oeis_a291056_R1.H1 := by
  intro n hle h1
  have hmem := List.all_eq_true.mp witness_exists_mem (n - 1) (List.mem_range.mpr (by omega))
  obtain ⟨⟨m, p, k, r⟩, hm_in, hmeq⟩ := List.any_eq_true.mp hmem
  have hmn : m = n := by
    have := of_decide_eq_true hmeq
    omega
  subst hmn
  exact ⟨k, entry_gives_A077618 (allWitnesses_ok (m, p, k, r) hm_in)⟩

end OMACombCase1


namespace OMACombCase2


/-!
# Prescribed fiber sizes of A076734

Write `Ω(m)` for the number of prime factors of `m`, counted with multiplicity.
Between consecutive squarefree integers of a given `Ω`, the value of A077618
at the right endpoint counts the integers of that same `Ω` in the half-open interval.

Chinese remaindering gives a progression of base points `x` for which positions
other than the prime offsets `x + p` have too many prime factors in every relevant
dilation. Averaging over the progression gives a base point where all the prime
offsets are squarefree and many have the same `Ω`. Multiplying by the product of the
interior prime offsets then makes exactly those interior candidates nonsquarefree.
-/

namespace OMA.P_oeis_a291056_R1_H2

open OMA.S_oeis_a291056
open Finset
open scoped ArithmeticFunction.Omega

/-- For any `m` and `r`, there exists a squarefree `s ≥ m` with `Ω(s) = r`
(for `r = 0` when `m ≤ 1`, and for all `m` when `r ≥ 1`). -/
private lemma exists_squarefree_ge_of_pos_omega (m : ℕ) :
    ∀ r : ℕ, 1 ≤ r → ∃ s : ℕ, m ≤ s ∧ Squarefree s ∧ (Nat.primeFactorsList s).length = r := by
  intro r hr
  induction r generalizing m with
  | zero => omega
  | succ r ih =>
    rcases eq_or_ne r 0 with rfl | hr0
    · obtain ⟨p, hmp, hp⟩ := Nat.exists_infinite_primes m
      refine ⟨p, hmp, hp.squarefree, ?_⟩
      simp [Nat.primeFactorsList_prime hp]
    · obtain ⟨s, hms, hsq, hlen⟩ := ih m (Nat.pos_of_ne_zero hr0)
      obtain ⟨p, hsp, hp⟩ := Nat.exists_infinite_primes (max s m + 1)
      have hlt : s < p := by omega
      have hndvd : ¬ p ∣ s := by
        intro hdvd
        have hspos : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; exact not_squarefree_zero hsq)
        exact absurd (Nat.le_of_dvd hspos hdvd) (not_le_of_gt hlt)
      have hcop : Nat.Coprime p s := hp.coprime_iff_not_dvd.mpr hndvd
      refine ⟨p * s, ?_, ?_, ?_⟩
      · have hspos : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; exact not_squarefree_zero hsq)
        have : m ≤ p := by omega
        exact le_trans this (Nat.le_mul_of_pos_right p hspos)
      · exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hsq⟩
      · have hs0 : s ≠ 0 := by rintro rfl; exact not_squarefree_zero hsq
        have hperm := Nat.perm_primeFactorsList_mul hp.ne_zero hs0
        rw [hperm.length_eq, List.length_append, Nat.primeFactorsList_prime hp,
          List.length_singleton, hlen]
        omega

/-- For any `m ≥ 1`, the defining set of `A076734 m` is nonempty. -/
private lemma A076734_set_nonempty {m : ℕ} (hm : 0 < m) :
    {s : ℕ | m ≤ s ∧ Squarefree s ∧
      (Nat.primeFactorsList s).length = (Nat.primeFactorsList m).length}.Nonempty := by
  rcases eq_or_ne (Nat.primeFactorsList m).length 0 with h0 | hne
  · have hm1 : m = 1 := by
      rcases eq_or_ne m 1 with rfl | h1
      · rfl
      · exfalso
        have hnil : Nat.primeFactorsList m = [] := List.eq_nil_of_length_eq_zero h0
        have := Nat.prod_primeFactorsList (Nat.ne_of_gt hm)
        rw [hnil, List.prod_nil] at this
        exact h1 this.symm
    subst hm1
    exact ⟨1, le_rfl, squarefree_one, rfl⟩
  · exact exists_squarefree_ge_of_pos_omega m _ (Nat.pos_of_ne_zero hne)

/-- `A076734 m` belongs to its defining set for `m ≥ 1`. -/
private lemma A076734_mem {m : ℕ} (hm : 0 < m) :
    m ≤ A076734 m ∧ Squarefree (A076734 m) ∧
      (Nat.primeFactorsList (A076734 m)).length = (Nat.primeFactorsList m).length :=
  Nat.sInf_mem (A076734_set_nonempty hm)

/-- `A076734 m` is the least element of its defining set. -/
private lemma A076734_le {m s : ℕ} (hms : m ≤ s) (hsq : Squarefree s)
    (hlen : (Nat.primeFactorsList s).length = (Nat.primeFactorsList m).length) :
    A076734 m ≤ s :=
  Nat.sInf_le ⟨hms, hsq, hlen⟩

/-- Characterization of `A076734 m = k` for `m ≥ 1`. -/
private lemma A076734_eq_iff {m k : ℕ} (hm : 0 < m) :
    A076734 m = k ↔
      m ≤ k ∧ Squarefree k ∧
      (Nat.primeFactorsList m).length = (Nat.primeFactorsList k).length ∧
      ∀ s, m ≤ s → s < k → Squarefree s →
        (Nat.primeFactorsList s).length ≠ (Nat.primeFactorsList k).length := by
  constructor
  · rintro rfl
    obtain ⟨h1, h2, h3⟩ := A076734_mem hm
    refine ⟨h1, h2, h3.symm, ?_⟩
    intro s hms hsk hsq hs_len
    have hle : A076734 m ≤ s := A076734_le hms hsq (hs_len.trans h3)
    omega
  · rintro ⟨hmk, hsq, hlen, hmin⟩
    apply le_antisymm
    · exact A076734_le hmk hsq hlen.symm
    · by_contra hlt
      push Not at hlt
      obtain ⟨h1, h2, h3⟩ := A076734_mem hm
      exact hmin (A076734 m) h1 hlt h2 (h3.trans hlen)

/-- If `k' < k` are consecutive squarefree integers with `Ω(k') = Ω(k) = r`,
then the fiber `{m > 0 | A076734 m = k}` is precisely the set of integers in
`(k', k]` with `Ω(m) = r`. -/
private lemma fiber_eq_Ioc {r k' k : ℕ} (hkk : k' < k)
    (hsq' : Squarefree k') (hlen' : (Nat.primeFactorsList k').length = r)
    (hsq : Squarefree k) (hlen : (Nat.primeFactorsList k).length = r)
    (hgap : ∀ s, k' < s → s < k → Squarefree s → (Nat.primeFactorsList s).length ≠ r) :
    {m : ℕ | 0 < m ∧ A076734 m = k} =
      ↑((Finset.Ioc k' k).filter (fun m => (Nat.primeFactorsList m).length = r)) := by
  ext m
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨hm, hA⟩
    rw [A076734_eq_iff hm] at hA
    obtain ⟨hmk, _, hmlen, hmin⟩ := hA
    refine ⟨⟨?_, hmk⟩, hmlen.trans hlen⟩
    by_contra hle
    push Not at hle
    exact hmin k' hle hkk hsq' (hlen'.trans hlen.symm)
  · rintro ⟨⟨hk'm, hmk⟩, hmlen⟩
    have hm : 0 < m := by omega
    refine ⟨hm, (A076734_eq_iff hm).mpr ⟨hmk, hsq, hmlen.trans hlen.symm, ?_⟩⟩
    intro s hms hsk hsqs hs_len
    exact hgap s (lt_of_lt_of_le hk'm hms) hsk hsqs (hs_len.trans hlen)

/-- Exact formula for `A077618 k` when `k' < k` are consecutive squarefree
`r`-almost-primes. -/
private lemma A077618_eq_card_Ioc {r k' k : ℕ} (hkk : k' < k)
    (hsq' : Squarefree k') (hlen' : (Nat.primeFactorsList k').length = r)
    (hsq : Squarefree k) (hlen : (Nat.primeFactorsList k).length = r)
    (hgap : ∀ s, k' < s → s < k → Squarefree s → (Nat.primeFactorsList s).length ≠ r) :
    A077618 k = ((Finset.Ioc k' k).filter (fun m => (Nat.primeFactorsList m).length = r)).card := by
  unfold A077618
  rw [fiber_eq_Ioc hkk hsq' hlen' hsq hlen hgap, Set.ncard_coe_finset]

/-- A logarithmic bound for the weighted prime reciprocal sum, by Legendre's formula.
The factorial identities follow the Mertens argument in
`proofs/Erdos448.erdos_448.variants.hall_tenenbaum_upper_bound.R1.H1.lean`. -/
private lemma sum_log_div_le (N : ℕ) (hN : 0 < N) :
    ∑ p ∈ Nat.primesLE N, Real.log p / (p : ℝ) ≤ 2 * Real.log N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hfact :
      Real.log (N.factorial : ℝ) =
        ∑ p ∈ Nat.primesLE N, (N.factorial.factorization p : ℝ) * Real.log p := by
    rw [Real.log_nat_eq_sum_factorization]
    apply Finsupp.sum_of_support_subset
    · intro p hp
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
      exact Nat.mem_primesLE.mpr ⟨(Nat.Prime.dvd_factorial hp.1).mp hp.2.1, hp.1⟩
    · intro p _
      simp
  have hupper : Real.log (N.factorial : ℝ) ≤ (N : ℝ) * Real.log N := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
    exact_mod_cast Nat.factorial_le_pow N
  have hmain : (N : ℝ) * (∑ p ∈ Nat.primesLE N, Real.log p / (p : ℝ)) ≤
      2 * Real.log (N.factorial : ℝ) := by
    rw [hfact, mul_sum, mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨hpn, hprime⟩ := Nat.mem_primesLE.mp hp
    have hdiv : N / p ≤ N.factorial.factorization p := by
      rw [Nat.factorization_factorial hprime (Nat.lt_add_one (Nat.log p N))]
      have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
        have := Nat.log_pos hprime.one_lt hpn
        exact mem_Ico.mpr ⟨le_rfl, by omega⟩
      simpa using single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
    have hdpos : 1 ≤ N / p := Nat.div_pos hpn hprime.pos
    have hfloor : N < (N / p) * p + p := Nat.lt_div_mul_add (a := N) hprime.pos
    have htwo : N ≤ 2 * N.factorial.factorization p * p := by
      calc
        N ≤ (N / p) * p + p := hfloor.le
        _ ≤ ((N / p) + (N / p)) * p := by
          rw [add_mul]
          exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_right p hdpos) _
        _ ≤ _ := Nat.mul_le_mul_right p (by omega)
    have hpr : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)
    have ht : (N : ℝ) / p ≤ 2 * (N.factorial.factorization p : ℝ) := by
      apply (div_le_iff₀ hpr).mpr
      exact_mod_cast htwo
    calc
      (N : ℝ) * (Real.log p / p) = (N : ℝ) / p * Real.log p := by ring
      _ ≤ (2 * (N.factorial.factorization p : ℝ)) * Real.log p :=
        mul_le_mul_of_nonneg_right ht hl
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ hNr
  linarith

private def tower (d : ℕ) : ℕ := 2 ^ (2 ^ d)

private lemma tower_ge_two (d : ℕ) : 2 ≤ tower d := by
  unfold tower
  exact le_self_pow₀ (by decide : 1 ≤ (2 : ℕ)) (by positivity)

private lemma log_tower (d : ℕ) : Real.log (tower d) = (2 : ℝ) ^ d * Real.log 2 := by
  simp [tower, Real.log_pow]

private lemma reciprocal_bound (d : ℕ) :
    ∑ p ∈ Nat.primesLE (tower d), (1 : ℝ) / p ≤ 4 * (d : ℝ) + 1 := by
  induction d with
  | zero =>
    have h : Nat.primesLE (tower 0) = {2} := by decide
    rw [h]
    norm_num
  | succ d ih =>
    let A := Nat.primesLE (tower d)
    let B := Nat.primesLE (tower (d + 1))
    have hAB : A ⊆ B := by
      apply Nat.primesLE_mono
      unfold tower
      gcongr <;> omega
    have htail : ∑ p ∈ B \ A, (1 : ℝ) / p ≤ 4 := by
      have hl : 0 < Real.log (tower d) := Real.log_pos (by exact_mod_cast tower_ge_two d)
      apply le_of_mul_le_mul_left _ hl
      calc
        Real.log (tower d) * (∑ p ∈ B \ A, (1 : ℝ) / p)
            ≤ ∑ p ∈ B \ A, Real.log p / (p : ℝ) := by
          rw [mul_sum]
          apply sum_le_sum
          intro p hp
          have hpB := (mem_sdiff.mp hp).1
          have hA : tower d < p := by
            by_contra! h
            exact (mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨h, (Nat.mem_primesLE.mp hpB).2⟩)
          rw [mul_one_div]
          have ht : (0 : ℝ) < tower d := by exact_mod_cast (show 0 < tower d by have := tower_ge_two d; omega)
          refine div_le_div_of_nonneg_right (Real.log_le_log ht ?_) (by positivity)
          exact_mod_cast hA.le
        _ ≤ ∑ p ∈ B, Real.log p / (p : ℝ) := by
          apply sum_le_sum_of_subset_of_nonneg sdiff_subset
          intro p hp _
          exact div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le))
            (by positivity)
        _ ≤ 2 * Real.log (tower (d + 1)) := sum_log_div_le _ (by have := tower_ge_two (d + 1); omega)
        _ = 4 * Real.log (tower d) := by rw [log_tower, log_tower, pow_succ]; ring
        _ = Real.log (tower d) * 4 := by ring
    change ∑ p ∈ B, (1 : ℝ) / p ≤ _
    rw [← sum_sdiff hAB]
    push_cast
    linarith

/-- The number of primes below `2^b` exceeds any fixed linear function of `b`. -/
private lemma many_primes (L : ℕ) : ∃ b : ℕ, 4 ≤ b ∧
    L * (b + 1) < (Nat.primesLE (2 ^ b)).card := by
  open Filter in
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 (show (1 : ℝ) < 2 by norm_num)
  open Filter in
  have hev : ∀ᶠ b : ℕ in atTop, (4 * (L : ℝ) + 4) * (b : ℝ) ^ 2 ≤ (2 : ℝ) ^ b := by
    have he := ht.eventually (eventually_le_nhds (show (0 : ℝ) < 1 / (4 * (L : ℝ) + 4) by positivity))
    filter_upwards [he] with b hb
    have h₁ : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
    have h₂ : (0 : ℝ) < 4 * (L : ℝ) + 4 := by positivity
    nlinarith [(div_le_div_iff₀ h₁ h₂).mp hb]
  obtain ⟨b, hb, hpow⟩ := ((Filter.eventually_ge_atTop (4 : ℕ)).and hev).exists
  refine ⟨b, hb, ?_⟩
  have hb' : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb : 0 < (b : ℝ) * Real.log 2 := by positivity
  have h := Chebyshev.pi_ge (2 ^ b)
  rw [← Nat.primesLE_card_eq_primeCounting] at h
  push_cast at h
  rw [Real.log_pow] at h
  have hlog : Real.log ((2 : ℝ) ^ b + 1) ≤ ((b : ℝ) + 1) * Real.log 2 := by
    calc
      _ ≤ Real.log ((2 : ℝ) ^ (b + 1)) := by
        apply Real.log_le_log (by positivity)
        rw [pow_succ]
        have : (1 : ℝ) ≤ (2 : ℝ) ^ b := one_le_pow₀ (by norm_num)
        linarith
      _ = _ := by rw [Real.log_pow, Nat.cast_succ]
  have hlarge : (L : ℝ) * (b + 1) * b + (b + 1) < (2 : ℝ) ^ b := by
    have h₁ : (L : ℝ) * (b + 1) * b ≤ 2 * (L : ℝ) * (b : ℝ) ^ 2 := by
      have hh := mul_le_mul_of_nonneg_left (show (b : ℝ) + 1 ≤ 2 * b by linarith)
        (show 0 ≤ (L : ℝ) * b by positivity)
      linarith
    have h₂ : (b : ℝ) + 1 < 4 * (b : ℝ) ^ 2 := by nlinarith
    have h₃ : 0 ≤ (L : ℝ) * (b : ℝ) ^ 2 := by positivity
    linarith
  have hle := (div_le_iff₀ hlogb).mp h
  have hlt : (L : ℝ) * (b + 1) < ((Nat.primesLE (2 ^ b)).card : ℝ) := by
    apply lt_of_mul_lt_mul_right _ hlogb.le
    calc
      _ = ((L : ℝ) * (b + 1) * b) * Real.log 2 := by ring
      _ < (2 : ℝ) ^ b * Real.log 2 - ((b : ℝ) + 1) * Real.log 2 := by
        linarith [mul_lt_mul_of_pos_right hlarge hlog2]
      _ ≤ _ := by linarith
  exact_mod_cast hlt

private lemma omega_dvd_le {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) :
    Ω a ≤ Ω b := by
  obtain ⟨c, rfl⟩ := hab
  rw [ArithmeticFunction.cardFactors_mul (left_ne_zero_of_mul hb) (right_ne_zero_of_mul hb)]
  exact Nat.le_add_right _ _

private lemma eq_of_dvd_add_of_lt {p a b c : ℕ} (hb : b < p) (hc : c < p)
    (hab : p ∣ a + b) (hac : p ∣ a + c) : b = c := by
  have h := (hab.modEq_zero_nat.trans hac.zero_modEq_nat).add_left_cancel' a
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc] using h

private lemma exists_dvd_mul_add {m c h : ℕ} (hm : m ≠ 0) (hcop : c.Coprime m) :
    ∃ a : ℕ, m ∣ c * a + h := by
  let : NeZero m := ⟨hm⟩
  let u := ZMod.unitOfCoprime c hcop
  let v : ZMod m := (↑u⁻¹ : ZMod m) * -(h : ZMod m)
  refine ⟨v.val, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime c hcop]
  dsimp only [v]
  rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, neg_add_cancel]

/-- A progression which excludes all unmarked positions in each of the dilated intervals. -/
private lemma progression (P n : ℕ) (hP : 16 ≤ P) (hn : 0 < n) :
    ∃ D x₀ : ℕ, x₀ < D ∧ D ≤ 2 ^ ((P ^ (2 * n + 2)) ^ 6) ∧
      (∀ z p, p ∈ Nat.primesLE P → p ∣ x₀ + D * z) ∧
      (∀ z p, p ∈ Nat.primesLE P → ∀ q, q.Prime → q ∣ D →
        q ∣ x₀ + D * z + p → q = p) ∧
      (∀ z p, p ∈ Nat.primesLE P → ∀ q ≤ 8 * P, q.Prime →
        ¬q ^ 2 ∣ x₀ + D * z + p) ∧
      (∀ z c h, 0 < c → c ≤ P ^ n → 0 < h → h ≤ P ^ (n + 1) →
        (¬∃ p ∈ Nat.primesLE P, h = c * p) → P ≤ Ω (c * (x₀ + D * z) + h)) := by
  classical
  let H := P ^ (2 * n + 2)
  let F := H.factorial
  let Q := F ^ 2
  let U := (Icc 1 (P ^ n) ×ˢ Icc 1 (P ^ (n + 1))).filter
    (fun u : ℕ × ℕ => ¬∃ p ∈ Nat.primesLE P, u.2 = u.1 * p)
  have hPH : P ≤ H := le_self_pow₀ (by omega) (by omega)
  have hH8 : 8 * P ≤ H := by
    have hh : P ^ 2 ≤ H := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have hHH : P ^ (n + 1) ≤ H := Nat.pow_le_pow_right (by omega) (by omega)
  have hHn : P ^ n ≤ H := (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)).trans hHH
  have hF : 0 < F := Nat.factorial_pos H
  have hU : U.card ≤ H := by
    calc
      U.card ≤ (Icc 1 (P ^ n) ×ˢ Icc 1 (P ^ (n + 1))).card := card_filter_le _ _
      _ = P ^ (2 * n + 1) := by
        rw [card_product, Nat.card_Icc, Nat.card_Icc]
        simp only [Nat.add_sub_cancel]
        rw [← pow_add]
        congr 1
        omega
      _ ≤ H := Nat.pow_le_pow_right (by omega) (by omega)
  let i (u : ℕ × ℕ) := if hu : u ∈ U then (U.equivFin ⟨u, hu⟩).val + 1 else 0
  let q (u : ℕ × ℕ) := F * i u + 1
  let M (u : ℕ × ℕ) := q u ^ P
  have hi {u} (hu : u ∈ U) : 0 < i u ∧ i u ≤ H := by
    have hi' := (U.equivFin ⟨u, hu⟩).isLt
    simp only [i, dif_pos hu]
    omega
  have hi_inj : Set.InjOn i (↑U : Set (ℕ × ℕ)) := by
    intro u hu v hv he
    change u ∈ U at hu
    change v ∈ U at hv
    simp only [i, dif_pos hu, dif_pos hv, Nat.add_right_cancel_iff] at he
    exact congrArg Subtype.val (U.equivFin.injective (Fin.ext he))
  have hq_one {u} (hu : u ∈ U) : 1 < q u :=
    Nat.lt_add_of_pos_left (Nat.mul_pos hF (hi hu).1)
  have hqF (u) : (q u).Coprime F := by
    simp [q, mul_comm F]
  have hq_large {u p} (hp : p.Prime) (hd : p ∣ q u) : H < p := by
    by_contra! h
    have hpf := hp.dvd_factorial.mpr h
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hpf _)).mpr hd)
  have hqpair {u v} (hu : u ∈ U) (hv : v ∈ U) (hne : u ≠ v) : (q u).Coprime (q v) := by
    apply Nat.coprime_of_dvd'
    intro p hp hpu hpv
    have hpl := hq_large hp hpu
    have hnF : ¬p ∣ F := fun hf => (not_le_of_gt hpl) (hp.dvd_factorial.mp hf)
    have hmod : i u ≡ i v [MOD p] := by
      have h := (hpu.modEq_zero_nat.trans hpv.zero_modEq_nat).add_right_cancel' 1
      exact Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr hnF) h
    have he : i u = i v := by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt ((hi hu).2.trans_lt hpl),
        Nat.mod_eq_of_lt ((hi hv).2.trans_lt hpl)] using hmod
    exact False.elim (hne (hi_inj hu hv he))
  have hM0 : ∀ u ∈ U, M u ≠ 0 := fun u _ => pow_ne_zero _ (by dsimp [q]; omega)
  have hpair : (↑U : Set (ℕ × ℕ)).Pairwise (Function.onFun Nat.Coprime M) := by
    intro u hu v hv huv
    exact ((hqpair hu hv huv).pow_left _).pow_right _
  have hcop {u} (hu : u ∈ U) : u.1.Coprime (M u) := by
    apply Nat.Coprime.pow_right
    apply Nat.coprime_of_dvd
    intro p hp hpdiv hqu
    have hm := mem_Icc.mp (mem_product.mp (mem_filter.mp hu).1).1
    exact (not_le_of_gt (hq_large hp hqu)) ((Nat.le_of_dvd (by omega) hpdiv).trans
      (hm.2.trans hHn))
  have hres : ∀ u ∈ U, ∃ a, M u ∣ u.1 * a + u.2 :=
    fun u hu => exists_dvd_mul_add (hM0 u hu) (hcop hu)
  let a (u : ℕ × ℕ) := if hu : u ∈ U then Classical.choose (hres u hu) else 0
  have ha (u) (hu : u ∈ U) : M u ∣ u.1 * a u + u.2 := by
    simpa only [a, dif_pos hu] using Classical.choose_spec (hres u hu)
  let T := ∏ u ∈ U, M u
  have hT : T ≠ 0 := prod_ne_zero_iff.mpr hM0
  have hQ : Q ≠ 0 := pow_ne_zero _ hF.ne'
  have hQT : Q.Coprime T := by
    apply Nat.coprime_prod_right_iff.mpr
    intro u _
    exact (((hqF u).symm.pow_left 2).pow_right P)
  let t₀ := Nat.chineseRemainderOfFinset a M U hM0 hpair
  let x₀ := Nat.chineseRemainder hQT 0 t₀
  let D := Q * T
  have hbase : (x₀ : ℕ) < D := Nat.chineseRemainder_lt_mul hQT 0 t₀ hQ hT
  have hdivQ (z : ℕ) : Q ∣ (x₀ : ℕ) + D * z :=
    dvd_add (Nat.modEq_zero_iff_dvd.mp x₀.property.1)
      (dvd_mul_of_dvd_left (Nat.dvd_mul_right _ _) _)
  have hdiv (z : ℕ) (u : ℕ × ℕ) (hu : u ∈ U) :
      M u ∣ u.1 * ((x₀ : ℕ) + D * z) + u.2 := by
    have hMT : M u ∣ T := dvd_prod_of_mem M hu
    have hmD : M u ∣ D := dvd_mul_of_dvd_right hMT _
    have hx : ((x₀ : ℕ) + D * z) ≡ a u [MOD M u] := by
      simpa only [Nat.add_zero] using
        (((x₀.property.2.of_dvd hMT).trans (t₀.property u hu)).add
          ((dvd_mul_of_dvd_left hmD z).modEq_zero_nat))
    exact Nat.modEq_zero_iff_dvd.mp
      (((hx.mul_left u.1).add_right u.2).trans (ha u hu).modEq_zero_nat)
  have hD : D ≤ 2 ^ (H ^ 6) := by
    have hH : 3 ≤ H := by omega
    have hFbound : F ≤ 2 ^ (H ^ 2) := calc
      F ≤ H ^ H := Nat.factorial_le_pow _
      _ ≤ (2 ^ H) ^ H := Nat.pow_le_pow_left (show H < 2 ^ H from Nat.lt_two_pow_self).le _
      _ = _ := by rw [← pow_mul, pow_two]
    have hqbound (u) (hu : u ∈ U) : q u ≤ 2 ^ (H ^ 3) := calc
      q u ≤ F * (H + 1) := by
        have hmul := Nat.mul_le_mul_left F (hi hu).2
        dsimp [q]
        rw [Nat.mul_add, Nat.mul_one]
        omega
      _ ≤ 2 ^ (H ^ 2) * 2 ^ (H + 1) :=
        Nat.mul_le_mul hFbound (show H + 1 < 2 ^ (H + 1) from Nat.lt_two_pow_self).le
      _ ≤ _ := by rw [← pow_add]; apply Nat.pow_le_pow_right (by decide); nlinarith
    have hQbound : Q ≤ 2 ^ (H ^ 3) := calc
      Q ≤ (2 ^ (H ^ 2)) ^ 2 := Nat.pow_le_pow_left hFbound _
      _ ≤ _ := by rw [← pow_mul]; apply Nat.pow_le_pow_right (by decide); nlinarith
    have hTbound : T ≤ 2 ^ (H ^ 5) := calc
      T ≤ ((2 ^ (H ^ 3)) ^ P) ^ U.card :=
        prod_le_pow_card _ _ _ fun u hu => Nat.pow_le_pow_left (hqbound u hu) _
      _ ≤ ((2 ^ (H ^ 3)) ^ H) ^ H := by
        exact (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by positivity) hPH) _).trans
          (Nat.pow_le_pow_right (by positivity) hU)
      _ = _ := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    calc
      D ≤ 2 ^ (H ^ 3) * 2 ^ (H ^ 5) := Nat.mul_le_mul hQbound hTbound
      _ ≤ _ := by
        rw [← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        have h35 : H ^ 3 ≤ H ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
        calc
          H ^ 3 + H ^ 5 ≤ 2 * H ^ 5 := by omega
          _ ≤ H * H ^ 5 := Nat.mul_le_mul_right _ (by omega)
          _ = H ^ 6 := by ring
  refine ⟨D, x₀, hbase, hD, ?_, ?_, ?_, ?_⟩
  · intro z p hp
    have hpf := (Nat.mem_primesLE.mp hp).2.dvd_factorial.mpr
      ((Nat.mem_primesLE.mp hp).1.trans hPH)
    exact (hpf.trans (by dsimp [Q]; rw [pow_two]; exact Nat.dvd_mul_right _ _)).trans (hdivQ z)
  · intro z p hp l hl hlD hlx
    have hpP := (Nat.mem_primesLE.mp hp).1
    rcases hl.dvd_mul.mp hlD with hlQ | hlT
    · have hlf := hl.dvd_of_dvd_pow hlQ
      have hlX : l ∣ (x₀ : ℕ) + D * z :=
        (hlf.trans (by dsimp [Q]; rw [pow_two]; exact Nat.dvd_mul_right _ _)).trans (hdivQ z)
      exact ((Nat.mem_primesLE.mp hp).2.dvd_iff_eq hl.ne_one).mp
        ((Nat.dvd_add_iff_right hlX).mpr hlx) |>.symm
    · obtain ⟨u, hu, hlu⟩ := (hl.prime.dvd_finsetProd_iff _).mp hlT
      have hlq := hl.dvd_of_dvd_pow hlu
      have hlarge := hq_large hl hlq
      have hUu := mem_filter.mp hu
      have hb := mem_product.mp hUu.1
      have hm : u.1 * p ≤ P ^ (n + 1) := by
        rw [pow_succ]
        exact Nat.mul_le_mul (mem_Icc.mp hb.1).2 hpP
      have ha' : l ∣ u.1 * ((x₀ : ℕ) + D * z) + u.2 := hlu.trans (hdiv z u hu)
      have hb' : l ∣ u.1 * ((x₀ : ℕ) + D * z) + u.1 * p := by
        rw [← mul_add]
        exact dvd_mul_of_dvd_right hlx _
      exact False.elim (hUu.2 ⟨p, hp, eq_of_dvd_add_of_lt
        (((mem_Icc.mp hb.2).2.trans hHH).trans_lt hlarge) ((hm.trans hHH).trans_lt hlarge) ha' hb'⟩)
  · intro z p hp l hlP hl hld
    have hlf := hl.dvd_factorial.mpr (hlP.trans hH8)
    have hlX : l ^ 2 ∣ (x₀ : ℕ) + D * z := (pow_dvd_pow_of_dvd hlf 2).trans (hdivQ z)
    exact Nat.squarefree_iff_prime_squarefree.mp (Nat.mem_primesLE.mp hp).2.squarefree
      l hl (by simpa only [pow_two] using (Nat.dvd_add_iff_right hlX).mpr hld)
  · intro z c h hc hcn hh hhn hgap
    let u : ℕ × ℕ := (c, h)
    have hu : u ∈ U := mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hc, hcn⟩, mem_Icc.mpr ⟨hh, hhn⟩⟩, hgap⟩
    have hd := omega_dvd_le (show c * ((x₀ : ℕ) + D * z) + h ≠ 0 by omega) (hdiv z u hu)
    have hqpos := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (hq_one hu)
    have hPq : P ≤ P * Ω (q u) := Nat.le_mul_of_pos_right _ hqpos
    exact le_trans (by simpa only [M, ArithmeticFunction.cardFactors_pow] using hPq) hd

private lemma primes_card_le (N : ℕ) : (Nat.primesLE N).card ≤ N := by
  have h : (Icc 1 N).card = N := by simp [Nat.card_Icc]
  calc
    (Nat.primesLE N).card ≤ (Icc 1 N).card := card_le_card fun p hp =>
      mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.one_lt.le, (Nat.mem_primesLE.mp hp).1⟩
    _ = N := h

/-- Count a residue class by injecting it into the possible quotients.
This is the quotient argument in `proofs/Erdos1141.erdos_1141.variants.pollack_1_3.R1.H1.lean`. -/
private lemma affine_dvd_count (N a b m : ℕ) (hm : 0 < m) (hcop : m.Coprime a) :
    (((range N).filter (fun x => m ∣ b + a * x)).card : ℝ) ≤ (N : ℝ) / m + 1 := by
  let s := (range N).filter (fun x => m ∣ b + a * x)
  have hc : s.card ≤ N / m + 1 := by
    rw [← card_range (N / m + 1)]
    apply card_le_card_of_injOn (fun x => x / m)
    · intro x hx
      change x ∈ s at hx
      change x / m ∈ range (N / m + 1)
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (mem_range.mp (mem_filter.mp hx).1).le))
    · intro x hx y hy he
      change x ∈ s at hx
      change y ∈ s at hy
      have hh := ((mem_filter.mp hx).2.modEq_zero_nat.trans
        (mem_filter.mp hy).2.zero_modEq_nat).add_left_cancel' b
      have hxy := Nat.ModEq.cancel_left_of_coprime hcop hh
      change x / m = y / m at he
      calc
        x = m * (x / m) + x % m := (Nat.div_add_mod _ _).symm
        _ = m * (y / m) + y % m := by rw [he, show x % m = y % m from hxy]
        _ = y := Nat.div_add_mod _ _
  have hdiv : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / m :=
    (le_div_iff₀ (by exact_mod_cast hm)).mpr (by exact_mod_cast Nat.div_mul_le_self N m)
  have hcr : (s.card : ℝ) ≤ ((N / m : ℕ) : ℝ) + 1 := by exact_mod_cast hc
  change (s.card : ℝ) ≤ _
  linarith

private lemma sum_inv_sq_Ioc {L M : ℕ} (hL : 0 < L) (hLM : L ≤ M) :
    ∑ q ∈ Ioc L M, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / (L : ℝ) := by
  have H (M : ℕ) (h : L ≤ M) :
      ∑ q ∈ Ioc L M, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / (L : ℝ) - 1 / (M : ℝ) := by
    induction M, h using Nat.le_induction with
    | base => simp
    | succ M h ih =>
      rw [sum_Ioc_succ_top h]
      have hMr : (0 : ℝ) < M := by exact_mod_cast hL.trans_le h
      push_cast
      have hs : (1 : ℝ) / ((M : ℝ) + 1) ^ 2 ≤ 1 / (M : ℝ) - 1 / ((M : ℝ) + 1) := by
        calc
          _ ≤ (1 : ℝ) / ((M : ℝ) * ((M : ℝ) + 1)) := by
            apply one_div_le_one_div_of_le (by positivity)
            nlinarith
          _ = _ := by field_simp; ring
      linarith
  exact (H M hLM).trans (sub_le_self _ (by positivity))

private lemma omega_eq_card_of_squarefree {m : ℕ} (hm : Squarefree m) :
    Ω m = m.primeFactors.card := by
  rw [ArithmeticFunction.cardFactors_apply, ← Nat.toFinset_factors]
  exact (List.toFinset_card_of_nodup hm.nodup_primeFactorsList).symm

private lemma card_large_factors {Y m : ℕ} (hY : 2 ≤ Y) (hm : 0 < m) (hbound : m ≤ Y ^ 6) :
    ((m.primeFactors).filter (Y < ·)).card ≤ 6 := by
  let s := m.primeFactors.filter (Y < ·)
  have hdvd : (∏ p ∈ s, p) ∣ m :=
    (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd m)
  apply (Nat.pow_le_pow_iff_right (by omega : 1 < Y)).mp
  calc
    Y ^ s.card ≤ ∏ p ∈ s, p := pow_card_le_prod _ _ _
      (fun p hp => (mem_filter.mp hp).2.le)
    _ ≤ m := Nat.le_of_dvd hm hdvd
    _ ≤ Y ^ 6 := hbound

set_option maxHeartbeats 1200000 in
/-- Average the prime-factor counts along the progression and remove the shifts
at which some candidate has a repeated prime factor. -/
private lemma equal_count_candidates (P d n D x₀ : ℕ)
    (hP : 16 ≤ P) (hY : 8 * P ≤ tower d) (hD : D ≤ tower d) (hbase : x₀ < D)
    (hsize : 2 * n * (4 * (4 * d + 9) + 1) < (Nat.primesLE P).card)
    (hfactor : ∀ z p, p ∈ Nat.primesLE P → ∀ q, q.Prime → q ∣ D →
      q ∣ x₀ + D * z + p → q = p)
    (hsquares : ∀ z p, p ∈ Nat.primesLE P → ∀ q ≤ 8 * P, q.Prime →
      ¬q ^ 2 ∣ x₀ + D * z + p) :
    ∃ z r : ℕ, r ≤ 4 * (4 * d + 9) ∧
      (∀ p ∈ Nat.primesLE P, Squarefree (x₀ + D * z + p)) ∧
      n < ((Nat.primesLE P).filter (fun p => Ω (x₀ + D * z + p) = r)).card := by
  classical
  let Y := tower d
  let N := Y ^ 4
  let A := range N
  let s := Nat.primesLE P
  let f (z p : ℕ) := x₀ + D * z + p
  let K := 4 * d + 9
  let R := 4 * K
  have hPY : P ≤ Y := by omega
  have h2Y : 2 ≤ Y := by omega
  have hN : 0 < N := by dsimp [N]; positivity
  have hpr : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hYleN : Y ≤ N := le_self_pow₀ (by omega) (by decide)
  have hY3 : Y ≤ Y ^ 3 := le_self_pow₀ (by omega) (by decide)
  have hbound {z p} (hz : z ∈ A) (hp : p ∈ s) : f z p ≤ Y ^ 6 := by
    have hz' : z + 1 ≤ N := mem_range.mp hz
    have hxp : x₀ + D * z ≤ Y ^ 5 := by
      calc
        x₀ + D * z ≤ D * (z + 1) := by rw [Nat.mul_succ]; omega
        _ ≤ Y * N := Nat.mul_le_mul hD hz'
        _ = Y ^ 5 := by dsimp [N]; ring
    have hle : p ≤ Y ^ 5 := ((Nat.mem_primesLE.mp hp).1.trans hPY).trans
      (le_self_pow₀ (by omega) (by decide))
    calc
      f z p ≤ 2 * Y ^ 5 := by dsimp [f]; omega
      _ ≤ Y * Y ^ 5 := Nat.mul_le_mul_right _ h2Y
      _ = Y ^ 6 := by ring
  have hpos {z p} (hp : p ∈ s) : 0 < f z p := by
    have := (Nat.mem_primesLE.mp hp).2.pos
    dsimp [f]; omega
  let bad (p : ℕ) := A.filter (fun z => ¬ Squarefree (f z p))
  let good := A.filter (fun z => ∀ p ∈ s, Squarefree (f z p))
  have hbad {p} (hp : p ∈ s) : ((bad p).card : ℝ) ≤ (N : ℝ) / (4 * P) := by
    let B := (Ioc (8 * P) (Y ^ 3)).filter (fun q => q.Prime ∧ ¬q ∣ D)
    let aq (q : ℕ) := A.filter (fun z => q ^ 2 ∣ f z p)
    have hsub : bad p ⊆ B.biUnion aq := by
      intro z hz
      have ⟨hzA, hns⟩ := mem_filter.mp hz
      rw [Nat.squarefree_iff_prime_squarefree] at hns
      push Not at hns
      obtain ⟨q, hq, hdiv⟩ := hns
      rw [← pow_two] at hdiv
      have hqP : 8 * P < q := by
        by_contra! h
        exact hsquares z p hp q h hq hdiv
      have hqD : ¬q ∣ D := by
        intro hqd
        have hqp := hfactor z p hp q hq hqd ((dvd_pow_self _ (by decide)).trans hdiv)
        have := (Nat.mem_primesLE.mp hp).1
        omega
      have hqY : q ≤ Y ^ 3 := by
        apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
        calc
          q ^ 2 ≤ f z p := Nat.le_of_dvd (hpos hp) hdiv
          _ ≤ Y ^ 6 := hbound hzA hp
          _ = (Y ^ 3) ^ 2 := by rw [← pow_mul]
      exact mem_biUnion.mpr
        ⟨q, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hqP, hqY⟩, hq, hqD⟩,
          mem_filter.mpr ⟨hzA, hdiv⟩⟩
    have hcard : (bad p).card ≤ ∑ q ∈ B, (aq q).card :=
      (card_le_card hsub).trans card_biUnion_le
    have hBcard : B.card ≤ Y ^ 3 := (card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
    have hsum : ∑ q ∈ B, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / (8 * (P : ℝ)) := by
      apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity))
      have hh := sum_inv_sq_Ioc (show 0 < 8 * P by omega) (hY.trans hY3)
      push_cast at hh
      exact hh
    have hsum' : ∑ q ∈ B, ((aq q).card : ℝ) ≤
        (N : ℝ) * (∑ q ∈ B, (1 : ℝ) / (q : ℝ) ^ 2) + (B.card : ℝ) := by
      have hcst : (∑ _ ∈ B, (1 : ℝ)) = B.card := by simp
      rw [mul_sum, ← hcst, ← sum_add_distrib]
      apply sum_le_sum
      intro q hq
      obtain ⟨hqprime, hqD⟩ := (mem_filter.mp hq).2
      have hcop := (hqprime.coprime_iff_not_dvd.mpr hqD).pow_left 2
      have hh := affine_dvd_count N D (x₀ + p) (q ^ 2) (pow_pos hqprime.pos _) hcop
      push_cast at hh
      simpa only [aq, A, f, add_right_comm, mul_one_div] using hh
    have herror : (Y : ℝ) ^ 3 ≤ (N : ℝ) / (8 * (P : ℝ)) := by
      apply (le_div_iff₀ (by positivity)).mpr
      have hh : (8 : ℝ) * P ≤ Y := by exact_mod_cast hY
      have hmul := mul_le_mul_of_nonneg_left hh (show 0 ≤ (Y : ℝ) ^ 3 by positivity)
      simpa only [N, Nat.cast_pow, pow_succ (↑Y : ℝ) 3] using hmul
    have hBc : (B.card : ℝ) ≤ (Y : ℝ) ^ 3 := by exact_mod_cast hBcard
    have hc : ((bad p).card : ℝ) ≤ ∑ q ∈ B, ((aq q).card : ℝ) := by exact_mod_cast hcard
    calc
      _ ≤ _ := hc.trans hsum'
      _ ≤ (N : ℝ) * (1 / (8 * (P : ℝ))) + (Y : ℝ) ^ 3 :=
        add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity)) hBc
      _ ≤ (N : ℝ) / (4 * (P : ℝ)) := by
        calc
          _ ≤ (N : ℝ) * (1 / (8 * (P : ℝ))) + (N : ℝ) / (8 * (P : ℝ)) :=
            add_le_add_right herror _
          _ = _ := by ring
  have hgcard : (N : ℝ) / 2 ≤ (good.card : ℝ) := by
    have hbi : A.filter (fun z => ¬ ∀ p ∈ s, Squarefree (f z p)) ⊆ s.biUnion bad := by
      intro z hz
      obtain ⟨hzA, hzbad⟩ := mem_filter.mp hz
      push Not at hzbad
      obtain ⟨p, hp, hn⟩ := hzbad
      exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hzA, hn⟩⟩
    have hcc : (((A.filter (fun z => ¬ ∀ p ∈ s, Squarefree (f z p))).card : ℕ) : ℝ) ≤
        ∑ p ∈ s, ((bad p).card : ℝ) := by
      exact_mod_cast ((card_le_card hbi).trans card_biUnion_le)
    have hsum : ∑ p ∈ s, ((bad p).card : ℝ) ≤ (N : ℝ) / 4 := by
      calc
        _ ≤ ∑ _ ∈ s, (N : ℝ) / (4 * P) := sum_le_sum fun p hp => hbad hp
        _ = (s.card : ℝ) * ((N : ℝ) / (4 * P)) := by simp
        _ ≤ (P : ℝ) * ((N : ℝ) / (4 * P)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast primes_card_le P) (by positivity)
        _ = _ := by field_simp
    have hall := card_filter_add_card_filter_not (s := A) (fun z => ∀ p ∈ s, Squarefree (f z p))
    have hallr : (good.card : ℝ) +
        (((A.filter (fun z => ¬ ∀ p ∈ s, Squarefree (f z p))).card : ℕ) : ℝ) = N := by
      exact_mod_cast (show good.card + _ = N from hall.trans (card_range _))
    linarith [hcc.trans hsum]
  have hsumP {p} (hp : p ∈ s) :
      ∑ z ∈ A, ((f z p).primeFactors.card : ℝ) ≤ (N : ℝ) * K := by
    let S := (Nat.primesLE Y).erase p
    have hone (z) (hz : z ∈ A) :
        (f z p).primeFactors.card ≤ (S.filter (fun q => q ∣ f z p)).card + 7 := by
      let F := (f z p).primeFactors
      have hc := card_filter_add_card_filter_not (s := F) (fun q => Y < q)
      have hsmall : (F.filter (fun q => ¬ Y < q)).card ≤
          (S.filter (fun q => q ∣ f z p)).card + 1 := by
        refine (card_le_card (t := insert p (S.filter (fun q => q ∣ f z p))) ?_).trans
          (card_insert_le _ _)
        intro q hq
        have ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hq).1
        by_cases he : q = p
        · exact mem_insert.mpr (Or.inl he)
        · exact mem_insert.mpr (Or.inr (mem_filter.mpr
            ⟨mem_erase.mpr ⟨he, Nat.mem_primesLE.mpr ⟨by have := (mem_filter.mp hq).2; omega,
              hprime⟩⟩, hdvd⟩))
      have hlarge := card_large_factors h2Y (hpos (z := z) hp) (hbound hz hp)
      change (F.filter (Y < ·)).card ≤ 6 at hlarge
      change F.card ≤ _
      omega
    have hswap :
        ∑ z ∈ A, ((S.filter (fun q => q ∣ f z p)).card : ℝ) =
          ∑ q ∈ S, ((A.filter (fun z => q ∣ f z p)).card : ℝ) := by
      simp only [← sum_boole]
      rw [sum_comm]
    have hnum {q} (hq : q ∈ S) :
        (((A.filter (fun z => q ∣ f z p)).card : ℕ) : ℝ) ≤ (N : ℝ) / q + 1 := by
      have hprime := (Nat.mem_primesLE.mp (mem_erase.mp hq).2).2
      by_cases hqd : q ∣ D
      · have he : A.filter (fun z => q ∣ f z p) = ∅ := by
          apply filter_eq_empty_iff.mpr
          intro z _ hdiv
          exact (mem_erase.mp hq).1 (hfactor z p hp q hprime hqd hdiv)
        rw [he]
        simp only [card_empty, Nat.cast_zero]
        positivity
      · have hh := affine_dvd_count N D (x₀ + p) q hprime.pos
          (hprime.coprime_iff_not_dvd.mpr hqd)
        simpa only [A, f, add_right_comm] using hh
    have hsS : ∑ q ∈ S, (1 : ℝ) / q ≤ 4 * (d : ℝ) + 1 :=
      (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)).trans
        (reciprocal_bound d)
    have hSc : (S.card : ℝ) ≤ N := by
      exact_mod_cast ((card_le_card (erase_subset p (Nat.primesLE Y))).trans
        ((primes_card_le Y).trans hYleN))
    calc
      _ ≤ ∑ z ∈ A, (((S.filter (fun q => q ∣ f z p)).card : ℕ) : ℝ) + (N : ℝ) * 7 := by
        rw [← card_range N, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
        apply sum_le_sum
        intro z hz
        exact_mod_cast (hone z hz)
      _ ≤ (∑ q ∈ S, ((N : ℝ) / q + 1)) + (N : ℝ) * 7 := by
        rw [hswap]
        exact add_le_add_left (sum_le_sum fun q hq => hnum hq) _
      _ = (N : ℝ) * (∑ q ∈ S, (1 : ℝ) / q) + S.card + (N : ℝ) * 7 := by
        rw [sum_add_distrib, mul_sum]
        simp only [mul_one_div, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hsS (show (0 : ℝ) ≤ N by positivity)
        dsimp only [K]
        push_cast
        linarith
  let weight (z : ℕ) : ℝ := ∑ p ∈ s, ((f z p).primeFactors.card : ℝ)
  have hweight : ∑ z ∈ good, weight z ≤ ∑ _ ∈ good, (s.card : ℝ) * (2 * K) := by
    calc
      _ ≤ ∑ z ∈ A, weight z :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _)
      _ = ∑ p ∈ s, ∑ z ∈ A, ((f z p).primeFactors.card : ℝ) := sum_comm
      _ ≤ (s.card : ℝ) * ((N : ℝ) * K) := by
        simpa using sum_le_sum (s := s) (fun p hp => hsumP hp)
      _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul]
        have hh := mul_le_mul_of_nonneg_right hgcard
          (show (0 : ℝ) ≤ (s.card : ℝ) * (2 * K) by positivity)
        linarith
  have hng : good.Nonempty := by
    apply card_pos.mp
    have hh : (0 : ℝ) < (good.card : ℝ) :=
      (by positivity : 0 < (N : ℝ) / 2).trans_le hgcard
    exact_mod_cast hh
  obtain ⟨z, hz, hzsum⟩ := exists_le_of_sum_le hng hweight
  have hzsf := (mem_filter.mp hz).2
  have hsumNat : (∑ p ∈ s, (f z p).primeFactors.card) ≤ s.card * (2 * K) := by
    dsimp only [weight] at hzsum
    exact_mod_cast hzsum
  let small := s.filter (fun p => Ω (f z p) ≤ R)
  let large := s.filter (fun p => ¬ Ω (f z p) ≤ R)
  have hsplit : small.card + large.card = s.card := card_filter_add_card_filter_not _
  have hlarge : large.card * R ≤ s.card * (2 * K) := by
    refine le_trans ?_ hsumNat
    calc
      _ = ∑ _ ∈ large, R := by simp
      _ ≤ ∑ p ∈ large, (f z p).primeFactors.card := by
        apply sum_le_sum
        intro p hp
        have ⟨hps, hl⟩ := mem_filter.mp hp
        have he := omega_eq_card_of_squarefree (hzsf p hps)
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have hK : 0 < 2 * K := by dsimp [K]; omega
  have hlarge' : 2 * large.card ≤ s.card := by
    apply Nat.le_of_mul_le_mul_right (c := 2 * K) _ hK
    calc
      (2 * large.card) * (2 * K) = large.card * R := by dsimp [R]; ring
      _ ≤ _ := hlarge
  have hsmall : n * (R + 1) < small.card := by
    change 2 * n * (R + 1) < s.card at hsize
    rw [mul_assoc] at hsize
    omega
  have hclass : small.card = ∑ r ∈ range (R + 1), (small.filter (fun p => Ω (f z p) = r)).card := by
    apply card_eq_sum_card_fiberwise
    intro p hp
    change p ∈ small at hp
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
  have hclasses :
      ∑ _ ∈ range (R + 1), n <
        ∑ r ∈ range (R + 1), (small.filter (fun p => Ω (f z p) = r)).card := by
    rw [← hclass]
    simpa [Nat.mul_comm] using hsmall
  obtain ⟨r, hr, hcard⟩ := exists_lt_of_sum_lt hclasses
  refine ⟨z, r, Nat.le_of_lt_succ (mem_range.mp hr), hzsf, hcard.trans_le ?_⟩
  apply card_le_card
  intro p hp
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩

/-- Cut out an interval containing exactly `n` members of a finite ordered set,
with both endpoints in the set. -/
private lemma ordered_interval (s : Finset ℕ) {n : ℕ} (hn : 0 < n) (hs : n < s.card) :
    ∃ a ∈ s, ∃ b ∈ s, a < b ∧ (s.filter (fun p => a < p ∧ p ≤ b)).card = n := by
  classical
  let e := s.orderEmbOfFin rfl
  let a := e ⟨0, by omega⟩
  let b := e ⟨n, hs⟩
  let g (j : Fin n) := e ⟨j.val + 1, by have := j.isLt; omega⟩
  have ha : a ∈ s := s.orderEmbOfFin_mem rfl _
  have hb : b ∈ s := s.orderEmbOfFin_mem rfl _
  have hab : a < b := e.lt_iff_lt.mpr hn
  refine ⟨a, ha, b, hb, hab, ?_⟩
  have hfilter : s.filter (fun p => a < p ∧ p ≤ b) = univ.image g := by
    ext p
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨hp, hap, hpb⟩
      have hmem : p ∈ Set.range e := by rw [range_orderEmbOfFin]; exact hp
      obtain ⟨i, rfl⟩ := hmem
      have hi : 0 < i.val := e.lt_iff_lt.mp hap
      have hle : i.val ≤ n := e.le_iff_le.mp hpb
      refine ⟨⟨i.val - 1, by omega⟩, mem_univ _, ?_⟩
      apply congrArg e
      apply Fin.ext
      change i.val - 1 + 1 = i.val
      omega
    · rintro ⟨i, _, rfl⟩
      refine ⟨s.orderEmbOfFin_mem rfl _, e.lt_iff_lt.mpr ?_, e.le_iff_le.mpr ?_⟩
      · change 0 < i.val + 1
        omega
      · exact i.isLt
  have hg : Function.Injective g := by
    intro i j hij
    have he := Fin.ext_iff.mp (e.injective hij)
    exact Fin.ext (Nat.add_right_cancel he)
  rw [hfilter, card_image_of_injective _ hg, card_univ, Fintype.card_fin]

end OMA.P_oeis_a291056_R1_H2

open OMA.P_oeis_a291056_R1_H2 Finset in
open scoped ArithmeticFunction.Omega in
set_option maxHeartbeats 900000 in
theorem oeis_a291056_case2Proof : OMA.R_oeis_a291056_R1.H2 := by
  intro n htail _
  have hn : 0 < n := by omega
  classical
  let e := 6 * (2 * n + 2)
  let L := 2 * n * (16 * e + 37)
  obtain ⟨b, hb, hmany⟩ := many_primes L
  let P := 2 ^ b
  let d := e * b
  let R := 4 * (4 * d + 9)
  have hP : 16 ≤ P := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hb
  have hY : 8 * P ≤ tower d := by
    have hbd : b + 3 ≤ d := by
      have he : 2 ≤ e := by dsimp [e]; omega
      have hmul := Nat.mul_le_mul_right b he
      omega
    calc
      8 * P = (2 : ℕ) ^ (b + 3) := by dsimp [P]; rw [pow_add]; ring
      _ ≤ tower d := Nat.pow_le_pow_right (by decide) (hbd.trans Nat.lt_two_pow_self.le)
  have hsize : 2 * n * (R + 1) < (Nat.primesLE P).card := by
    refine lt_of_le_of_lt ?_ hmany
    have hcoef : R + 1 ≤ (16 * e + 37) * (b + 1) := by
      dsimp [R, d]
      nlinarith
    calc
      2 * n * (R + 1) ≤ 2 * n * ((16 * e + 37) * (b + 1)) := Nat.mul_le_mul_left _ hcoef
      _ = L * (b + 1) := by dsimp [L]; ring
  have hRn : R + n < P := by
    have hmul := Nat.mul_le_mul_left R (show 1 ≤ n by omega)
    have hcoef : R + n ≤ 2 * n * (R + 1) := by nlinarith
    exact (hcoef.trans_lt hsize).trans_le (primes_card_le P)
  obtain ⟨D, x₀, hx, hD, hdiv, hfactor, hsquares, hexclude⟩ := progression P n hP hn
  have hDy : D ≤ tower d := by
    convert hD using 1
    dsimp [tower, d, P, e]
    rw [← pow_mul, ← pow_mul]
    congr 2
    ring
  obtain ⟨z, r, hr, hsf, hc⟩ :=
    equal_count_candidates P d n D x₀ hP hY hDy hx hsize hfactor hsquares
  let x := x₀ + D * z
  let s := (Nat.primesLE P).filter (fun p => Ω (x + p) = r)
  obtain ⟨a, ha, b', hb', hab, hcard⟩ := ordered_interval s hn hc
  let I := s.filter (fun p => a < p ∧ p < b')
  let J := s.filter (fun p => a < p ∧ p ≤ b')
  let C := ∏ p ∈ I, p
  let k (p : ℕ) := C * (x + p)
  let r' := Ω C + r
  have hI : I ⊆ J := by
    intro p hp
    obtain ⟨hps, hl, hh⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hps, hl, hh.le⟩
  have hprime {p} (hp : p ∈ s) : p.Prime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hpP {p} (hp : p ∈ s) : p ≤ P := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1
  have hCsf : Squarefree C := by
    apply squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
        (hprime (mem_filter.mp hp).1) (hprime (mem_filter.mp hq).1)).mpr hpq)
    · intro p hp
      exact (hprime (mem_filter.mp hp).1).squarefree
  have hCpos : 0 < C := Nat.pos_of_ne_zero hCsf.ne_zero
  have hCr : Ω C ≤ n := by
    rw [omega_eq_card_of_squarefree hCsf, Nat.primeFactors_prod
      (fun p hp => hprime (mem_filter.mp hp).1)]
    exact (card_le_card hI).trans hcard.le
  have hCP : C ≤ P ^ n :=
    (prod_le_pow_card _ _ _ (fun p hp => hpP (mem_filter.mp hp).1)).trans
      (Nat.pow_le_pow_right (by omega) ((card_le_card hI).trans hcard.le))
  have hr' : r' < P := by
    change r ≤ R at hr
    dsimp [r']
    omega
  have hkmono : StrictMono k := fun p q hpq =>
    Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left hpq x) hCpos
  have hkr {p} (hp : p ∈ s) : Ω (k p) = r' := by
    have hxp : x + p ≠ 0 := by have := (hprime hp).pos; omega
    change Ω (C * (x + p)) = Ω C + r
    rw [ArithmeticFunction.cardFactors_mul hCsf.ne_zero hxp, (mem_filter.mp hp).2]
  have hksf {p} (hp : p ∈ s) : Squarefree (k p) ↔ p ∉ I := by
    constructor
    · intro hsq hpi
      have hdvd : p ∣ x + p := dvd_add (hdiv z p (mem_filter.mp hp).1) dvd_rfl
      exact Nat.squarefree_iff_prime_squarefree.mp hsq p (hprime hp)
        (mul_dvd_mul (dvd_prod_of_mem id hpi) hdvd)
    · intro hpi
      apply (Nat.squarefree_mul ?_).mpr ⟨hCsf, hsf p (mem_filter.mp hp).1⟩
      apply Nat.coprime_prod_left_iff.mpr
      intro q hq
      have hqs := (mem_filter.mp hq).1
      apply (hprime hqs).coprime_iff_not_dvd.mpr
      intro hqdiv
      have hh := (Nat.dvd_add_iff_right (hdiv z q (mem_filter.mp hqs).1)).mpr hqdiv
      have he := (hprime hp).dvd_iff_eq (hprime hqs).ne_one |>.mp hh
      exact hpi (he.symm ▸ hq)
  have hsaf := (hksf ha).mpr (fun hh => (lt_irrefl a) (mem_filter.mp hh).2.1)
  have hsbf := (hksf hb').mpr (fun hh => (lt_irrefl b') (mem_filter.mp hh).2.2)
  have hclassified {m} (hmlo : k a < m) (hmhi : m ≤ k b') (hmr : Ω m = r') :
      ∃ p ∈ J, m = k p := by
    have hml : C * x < m := by
      have hle : C * x ≤ k a := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      exact hle.trans_lt hmlo
    let h := m - C * x
    have hm : C * x + h = m := Nat.add_sub_of_le hml.le
    have hh : 0 < h := Nat.sub_pos_of_lt hml
    have hbnd : h ≤ P ^ (n + 1) := by
      calc
        h ≤ C * b' := by
          change m ≤ C * (x + b') at hmhi
          rw [Nat.mul_add] at hmhi
          omega
        _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul hCP (hpP hb')
    have hmatch : ∃ p ∈ Nat.primesLE P, h = C * p := by
      by_contra hnone
      have hbig : P ≤ Ω (C * x + h) := hexclude z C h hCpos hCP hh hbnd hnone
      rw [hm, hmr] at hbig
      omega
    obtain ⟨p, hp, he⟩ := hmatch
    have hmk : m = k p := by
      calc
        m = C * x + h := hm.symm
        _ = k p := by
          change C * x + h = C * (x + p)
          rw [he]
          exact (Nat.mul_add _ _ _).symm
    have hxp : x + p ≠ 0 := by have := (Nat.mem_primesLE.mp hp).2.pos; omega
    have hlen : Ω (x + p) = r := by
      rw [hmk] at hmr
      change Ω (C * (x + p)) = r' at hmr
      rw [ArithmeticFunction.cardFactors_mul hCsf.ne_zero hxp] at hmr
      dsimp [r'] at hmr
      omega
    refine ⟨p, mem_filter.mpr ⟨mem_filter.mpr ⟨hp, hlen⟩, ?_, ?_⟩, hmk⟩
    · exact hkmono.lt_iff_lt.mp (hmk ▸ hmlo)
    · exact hkmono.le_iff_le.mp (hmk ▸ hmhi)
  have hgap (m : ℕ) (hmlo : k a < m) (hmhi : m < k b') (hsm : Squarefree m) :
      Ω m ≠ r' := by
    intro hmr
    obtain ⟨p, hp, rfl⟩ := hclassified hmlo hmhi.le hmr
    exact (hksf (mem_filter.mp hp).1).mp hsm
      (mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1, hkmono.lt_iff_lt.mp hmhi⟩)
  have hset : ((Ioc (k a) (k b')).filter (fun m => Ω m = r')) = J.image k := by
    ext m
    rw [mem_filter, mem_Ioc, mem_image]
    constructor
    · rintro ⟨⟨hmlo, hmhi⟩, hmr⟩
      obtain ⟨p, hp, he⟩ := hclassified hmlo hmhi hmr
      exact ⟨p, hp, he.symm⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨hps, hlo, hhi⟩ := mem_filter.mp hp
      exact ⟨⟨hkmono hlo, hkmono.monotone hhi⟩, hkr hps⟩
  refine ⟨k b', by have := hkmono hab; omega, ?_⟩
  rw [A077618_eq_card_Ioc (hkmono hab) hsaf (hkr ha) hsbf (hkr hb') hgap]
  change ((Ioc (k a) (k b')).filter (fun m => Ω m = r')).card = n
  rwa [hset, card_image_of_injective _ hkmono.injective]

end OMACombCase2


theorem OMA.solution : type_of% @OMA.S_oeis_a291056.main :=
  OMA.R_oeis_a291056_R1.main OMACombCase1.oeis_a291056_case1Proof OMACombCase2.oeis_a291056_case2Proof
