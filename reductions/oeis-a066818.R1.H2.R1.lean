import OMAReductions.R_oeis_a066818_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.Normed.Group.Tannery

/-!
A finite list of partial sums cannot cover the tail: a translate of a factorial
makes every one of the shifts composite. Infinitely many Sophie Germain primes
are therefore necessary. At each such prime cutoff the remaining condition has
a finite certificate, using ordinary primality and sums over finite intervals.
The progression results below use the Chinese remainder theorem and Dirichlet's
theorem on primes in arithmetic progressions to isolate a chosen translate.
-/

namespace OMA.R_oeis_a066818_R1_H2_R1

open OMA.S_oeis_a066818

private theorem sum_prefix (P : ℕ → Prop) [DecidablePred P] (t : ℕ) :
    (∑ i ∈ Finset.range (Nat.count P t), Nat.nth P i) =
      ∑ p ∈ (Finset.range t).filter P, p := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases h : P t
    · simp [Nat.count_succ, h, Finset.range_add_one,
        Finset.filter_insert, Finset.sum_insert, ih, Nat.nth_count h]
    · simp [Nat.count_succ, h, Finset.range_add_one, Finset.filter_insert, ih]

private theorem shifts_hit (bits start width n : ℕ) (hlo : start ≤ n) (hhi : n-start < width)
    (ss : List (ℕ × ℕ)) (h : ∀ v ∈ ss, bits.testBit (n+v.2) = true) :
    (ss.foldr (fun v acc => (bits >>> (start+v.2)) &&& acc) (2^width-1)).testBit (n-start) = true := by
  induction ss with
  | nil =>
    change ((2^width-1 : ℕ).testBit (n-start)) = true
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true hhi]
  | cons v vs ih =>
    simp only [List.foldr_cons, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight]
    rw [show start + v.2 + (n-start) = n + v.2 by omega]
    exact ⟨h v List.mem_cons_self, ih (fun a ha => h a (List.mem_cons_of_mem _ ha))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem checked_range {n : ℕ} (lo : 2000 < n) (hi : n ≤ 10000) :
    ∃ k : ℕ, 0 < k ∧ (n + ∑ i ∈ Finset.range k, sg i).Prime := by
  let P := fun p : ℕ => p.Prime ∧ (2*p+1).Prime
  -- Entries give an exclusive prime cutoff and its partial sum.
  let tab : List (ℕ × ℕ) := [
    (3,2), (4,5), (6,10), (12,21), (24,44), (30,73), (42,114),
    (54,167), (84,250), (90,339), (114,452), (132,583), (174,756), (180,935),
    (192,1126), (234,1359), (240,1598), (252,1849), (282,2130), (294,2423), (360,2782),
    (420,3201), (432,3632), (444,4075), (492,4566), (510,5075), (594,5668), (642,6309),
    (654,6962), (660,7621), (684,8304), (720,9023), (744,9766), (762,10527), (810,11336),
    (912,12247), (954,13200), (1014,14213), (1020,15232), (1032,16263), (1050,17312), (1104,18415),
    (1224,19638), (1230,20867), (1290,22156), (1410,23565), (1440,25004), (1452,26455), (1482,27936),
    (1500,29435), (1512,30946), (1560,32505), (1584,34088), (1602,35689), (1734,37422), (1812,39233),
    (1890,41122), (1902,43023), (1932,44954)]
  -- Fixed-width entries record the sum below each cutoff. The recurrence checks all entries.
  let tabSum (t : ℕ) : ℕ := (0xaf9aa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa80fa0a2a0a2a0a2a0a2a0a2a0a2a0a2a0a2a0a2a0a2a0a2a0a2994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941994199419941922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e922e8b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698b698528852885288528852885288528852885288528852885288528852885288528852885287ef97ef97ef97ef97ef97ef97ef97ef97ef97ef97ef97ef97ef97ef97ef97ef97ef97ef97ef97ef97ef97ef97ef97ef978e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e278e272fb72fb72fb72fb72fb72fb72fb72fb72fb72fb72fb72fb6d206d206d206d206d206d206d206d206d206d206d206d206d206d206d206d206d206d2067576757675767576757675767576757675767576757675767576757675767576757675767576757675767576757675767576757675767576757675761ac61ac61ac61ac61ac61ac61ac61ac61ac61ac61ac61ac5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c568c5183518351835183518351835183518351835183518351835183518351835183518351835183518351835183518351835183518351835183518351835183518351835183518351835183518351835183518351835183518351835183518351835183518351835183518351835183518351835183518351834cb64cb64cb64cb64cb64cb647ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef47ef43a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a043a03f873f873f873f873f873f873f873f873f873f873f873f873f873f873f873f873f873f873b803b803b803b803b803b803b803b803b803b803b803b803785378537853785378537853390339033903390339033903390339033903390339033903390339033903390339033903390339033903390339033903390339033903390339033903390339033903390339033903390339033903390339033903390339033903390339033903390339033903390339033903390339033903390339033902fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72fd72c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c482c48291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f291f262626262626262626262626262626262626262626262626262626262626262626262626233f233f233f233f233f233f233f233f233f233f233f233f233f233f233f233f233f233f233f233f233f233f233f233f2070207020702070207020702070207020702070207020702070207020702070207020702070207020702070207020702070207020702070207020702070207020702070207020701dc51dc51dc51dc51dc51dc51dc51dc51dc51dc51dc51dc51dc51dc51dc51dc51dc51dc51dc51dc51dc51dc51dc51dc51b321b321b321b321b321b3218a518a518a518a518a518a518a518a518a518a518a518a516241624162416241624162416241624162416241624162416241624162416241624162416241624162416241624162416241624162416241624162416241624162416241624162416241624162416241624162416241624162416241624162413d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d313d311d611d611d611d611d611d611d611d611d611d611d611d611d611d611d611d611d611d60feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0feb0e300e300e300e300e300e300e300e300e300e300e300e300c810c810c810c810c810c810c810c810c810c810c810c810ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade0ade097709770977097709770977097709770977097709770977097709770977097709770977097709770977097709770977097709770977097709770977097709770977097709770977097709770977097709770977097709770977097709770977097709770977097709770977097709770977097709770977097709770977097709770977085208520852085208520852085208520852085208520852073907390739073907390739073907390739073907390739073907390739073907390739073907390739073907390739073907390739073907390739063e063e063e063e063e063e063e063e063e063e063e063e054f054f054f054f054f054f04660466046604660466046604660466046604660466046604660466046604660466046604660466046604660466046604660466046604660466046604660466046604660466046604660466046604660466046603a703a703a703a703a703a703a703a703a703a703a703a702f402f402f402f402f402f402470247024702470247024702470247024702470247024702470247024702470247024702470247024702470247024702470247024702470247024702470247024702470247024702470247024702470247024701c401c401c401c401c401c401c401c401c401c401c401c401c401c401c401c401c401c401530153015301530153015301530153015301530153015301530153015301530153015301530153015301530153015300fa00fa00fa00fa00fa00fa00a700a700a700a700a700a700a700a700a700a700a700a700a700a700a700a700a700a700a700a700a700a700a700a700a700a700a700a700a700a7007200720072007200720072007200720072007200720072004900490049004900490049004900490049004900490049002c002c002c002c002c002c001500150015001500150015001500150015001500150015000a000a000a000a000a000a000500050002000000000000 >>> (16*t)) % 65536
  have seed : tabSum 0 = 0 := by decide +kernel
  -- Up to 3863 a composite has a prime divisor below 63.
  let shortDs : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
  let quick (x : ℕ) := decide (1 < x) && shortDs.all (fun d => decide (d=x ∨ ¬ d ∣ x))
  have smalls : ∀ d : Fin 63, d.val.Prime → d.val ∈ shortDs := by decide +kernel
  have nontrivial : ∀ d ∈ shortDs, 1 < d := by decide +kernel
  have quick_ok (x : ℕ) (hx : x ≤ 3863) : quick x = true ↔ x.Prime := by
    simp only [quick, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hx1, ha⟩
      by_contra hnp
      have hs := Nat.minFac_sq_le_self (by omega : 0 < x) hnp
      have hl : x.minFac < 63 := by nlinarith only [hs,hx]
      have hmp := Nat.minFac_prime (by omega : x ≠ 1)
      rcases ha x.minFac (smalls ⟨_,hl⟩ hmp) with eq | nd
      · exact hnp (eq ▸ hmp)
      · exact nd (Nat.minFac_dvd x)
    · intro hprime
      refine ⟨hprime.one_lt, fun d hd => ?_⟩
      by_cases hh : d ∣ x
      · exact Or.inl ((hprime.eq_one_or_self_of_dvd d hh).resolve_left (by have := nontrivial d hd; omega))
      · exact Or.inr hh
  have good (j : ℕ) (hj : j < 1932) : (quick j && quick (2*j+1)) = true ↔ P j := by
    rw [Bool.and_eq_true, quick_ok j (by omega), quick_ok _ (by omega)]
  have runStep : (List.range 1932).all (fun j => decide (tabSum (j+1) = tabSum j +
      (if quick j && quick (2*j+1) then j else 0))) = true := by decide +kernel
  have step (j : Fin 1932) : tabSum (j.val+1) = tabSum j + (if P j then j.val else 0) := by
    have hh := of_decide_eq_true (List.all_eq_true.mp runStep j.val (List.mem_range.mpr j.isLt))
    change tabSum (j.val+1) = tabSum j + (if (quick j && quick (2*j.val+1)) = true then j.val else 0) at hh
    by_cases hj : P j
    · simpa only [if_pos hj, if_pos ((good _ j.isLt).mpr hj)] using hh
    · simpa only [if_neg hj, if_neg (fun h => hj ((good _ j.isLt).mp h))] using hh
  have sum_correct (t : ℕ) (ht : t ≤ 1932) :
      (∑ p ∈ (Finset.range t).filter P, p) = tabSum t := by
    induction t with
    | zero => simp [seed]
    | succ t ih =>
      have hh := step ⟨t, by omega⟩
      change tabSum (t+1) = tabSum t + (if P t then t else 0) at hh
      rw [hh, ← ih (by omega)]
      by_cases h : P t <;>
        simp [Finset.range_add_one, Finset.filter_insert, h, Finset.sum_insert, add_comm]
  have tableOk : ∀ v ∈ tab, 2 < v.1 ∧ v.1 ≤ 1932 ∧ v.2 ≤ 44954 ∧ tabSum v.1 = v.2 := by
    decide +kernel
  have certified (v : ℕ × ℕ) (hv : v ∈ tab) : 2 < v.1 ∧ v.2 ≤ 44954 ∧
      (∑ p ∈ (Finset.range v.1).filter P, p) = v.2 := by
    obtain ⟨hl, hi, hs, he⟩ := tableOk v hv
    exact ⟨hl, hs, (sum_correct _ hi).trans he⟩
  -- Row (d,k) marks the multiples d*j for j < 2^k; each row reaches 55000.
  let pattern (d k : ℕ) := Nat.rec (motive := fun _ => ℕ) 1
    (fun j bits => bits ||| (bits <<< (d * 2^j))) k
  have multHit (d k j : ℕ) (hj : j < 2^k) : (pattern d k).testBit (d*j) = true := by
    induction k generalizing j with
    | zero =>
      have hz : j = 0 := by simpa using hj
      subst j
      simp [pattern]
    | succ k ih =>
      change ((_ ||| ((_ : ℕ) <<< (d * 2^k))) : ℕ).testBit (d*j) = true
      rw [Nat.testBit_or, Bool.or_eq_true]
      by_cases h : j < 2^k
      · exact Or.inl (ih j h)
      · right
        have hle : d * 2^k ≤ d*j := Nat.mul_le_mul_left d (by omega)
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hle, ?_⟩
        rw [← Nat.mul_sub]
        apply ih
        rw [pow_succ] at hj
        omega
  let divs : List (ℕ × ℕ) := [
    (2,15), (3,15), (5,14), (7,13), (11,13), (13,13), (17,12),
    (19,12), (23,12), (29,11), (31,11), (37,11), (41,11), (43,11),
    (47,11), (53,11), (59,10), (61,10), (67,10), (71,10), (73,10),
    (79,10), (83,10), (89,10), (97,10), (101,10), (103,10), (107,10),
    (109,9), (113,9), (127,9), (131,9), (137,9), (139,9), (149,9),
    (151,9), (157,9), (163,9), (167,9), (173,9), (179,9), (181,9),
    (191,9), (193,9), (197,9), (199,9), (211,9), (223,8), (227,8),
    (229,8), (233,8)]
  have factors : ∀ d : Fin 235, d.val.Prime →
      ∃ r ∈ divs, r.1 = d.val ∧ 55000 ≤ r.1 * 2^r.2 := by decide +kernel
  let sieve (ds : List (ℕ × ℕ)) := ds.foldr (fun r acc => pattern r.1 r.2 ||| acc) 0
  have inSieve (ds : List (ℕ × ℕ)) (r : ℕ × ℕ) (hm : r ∈ ds) (x : ℕ)
      (hit : (pattern r.1 r.2).testBit x = true) : (sieve ds).testBit x = true := by
    induction ds with
    | nil => simp at hm
    | cons v vs ih =>
      change (pattern v.1 v.2 ||| sieve vs).testBit x = true
      rw [Nat.testBit_or, Bool.or_eq_true]
      rcases List.mem_cons.mp hm with he | he
      · exact Or.inl (he ▸ hit)
      · exact Or.inr (ih he)
  have composite (x : ℕ) (hlo : 1 < x) (hhi : x < 55000) (hn : ¬ x.Prime) :
      (sieve divs).testBit x = true := by
    have hs := Nat.minFac_sq_le_self (by omega : 0 < x) hn
    have hd : x.minFac < 235 := by nlinarith only [hs,hhi]
    obtain ⟨r, hr, he, hlim⟩ := factors ⟨x.minFac, hd⟩ (Nat.minFac_prime (by omega))
    obtain ⟨j, hj⟩ := Nat.minFac_dvd x
    have hmul : r.1 * j = x := by simpa [he] using hj.symm
    apply inSieve divs r hr
    rw [← hmul]
    apply multHit
    apply Nat.lt_of_mul_lt_mul_left (a := r.1)
    omega
  let mask (ss : List (ℕ × ℕ)) := ss.foldr
    (fun v acc => (sieve divs >>> (2001+v.2)) &&& acc) (2^8000-1)
  have empty : mask tab = 0 := by decide +kernel
  by_contra! h
  have all (v : ℕ × ℕ) (hv : v ∈ tab) : (sieve divs).testBit (n+v.2) = true := by
    obtain ⟨hl, ht, hsum⟩ := certified v hv
    have h3 : Nat.count P 3 = 1 := by decide
    have countpos := Nat.count_monotone P (show 3 ≤ v.1 from hl)
    have hn := h (Nat.count P v.1) (by omega)
    change ¬ (n + ∑ k ∈ Finset.range (Nat.count P v.1), Nat.nth P k).Prime at hn
    rw [sum_prefix, hsum] at hn
    exact composite _ (by omega) (by omega) hn
  have hh : (mask tab).testBit (n-2001) = true :=
    shifts_hit (sieve divs) 2001 8000 n (by omega) (by omega) tab all
  simp [empty] at hh

private theorem prime_classes {p : ℕ} (hp : p.Prime) (h : 3 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := fun d => (by omega : 2 ≠ p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp d)
  have h3 : ¬ 3 ∣ p := fun d => (by omega : 3 ≠ p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp d)
  omega

private theorem prefix_mod_six (t : ℕ) (ht : 4 ≤ t) :
    ((∑ p ∈ (Finset.range t).filter (fun p : ℕ => p.Prime ∧ (2*p+1).Prime), p) +
      Nat.count (fun p : ℕ => p.Prime ∧ (2*p+1).Prime) t) % 6 = 1 := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    let P := fun p : ℕ => p.Prime ∧ (2*p+1).Prime
    change ((∑ p ∈ (Finset.range (t+1)).filter P, p) + Nat.count P (t+1)) % 6 = 1
    change ((∑ p ∈ (Finset.range t).filter P, p) + Nat.count P t) % 6 = 1 at ih
    by_cases h : P t
    · have ht5 : t % 6 = 5 := by
        have := prime_classes h.1 (by omega)
        have := prime_classes h.2 (by omega)
        omega
      simp [Nat.count_succ, h, Finset.range_add_one, Finset.filter_insert, Finset.sum_insert]
      omega
    · simpa [Nat.count_succ, h, Finset.range_add_one, Finset.filter_insert] using ih

/-- Arbitrarily far out, arbitrarily long intervals defeat every prescribed finite set
of initial Sophie Germain shifts. -/
theorem factorial_blocks (A L K : ℕ) : ∃ n > A, ∀ j ≤ L, ∀ k ≤ K,
    ¬ (n + j + ∑ i ∈ Finset.range k, sg i).Prime := by
  let S := fun k : ℕ => ∑ i ∈ Finset.range k, sg i
  have mono : Monotone S := by
    apply monotone_nat_of_le_succ
    intro k
    simp [S, Finset.sum_range_succ]
  let M := (2 + L + S K).factorial
  have hM : 0 < M := Nat.factorial_pos _
  have hlarge : A+1 ≤ (A+1)*M := Nat.le_mul_of_pos_right _ hM
  refine ⟨(A+1)*M+2, by omega, ?_⟩
  intro j hj k hk
  change ¬ ((A+1)*M+2+j+S k).Prime
  have hsum := mono hk
  have hd : 2+j+S k ∣ M := Nat.dvd_factorial (by omega) (by omega)
  have hc : 2+j+S k ∣ (A+1)*M + (2+j+S k) :=
    dvd_add (dvd_mul_of_dvd_right hd _) (dvd_refl _)
  rw [← Nat.add_assoc, ← Nat.add_assoc] at hc
  exact Nat.not_prime_of_dvd_of_lt hc (by omega) (by omega)

/-- Choose a progression on which each listed translate has many distinct large
prime divisors, leaving the translate by t coprime to the modulus. -/
private theorem force_shift_factors (S : Finset ℕ) (t R B : ℕ) (ht : t ∉ S)
    {a d : ℕ} (hd : 0 < d) (ha : (a+t).Coprime d) :
    ∃ D c : ℕ, 0 < D ∧ (c+t).Coprime D ∧ ∀ n > 0, n ≡ c [MOD D] →
      n ≡ a [MOD d] ∧ ∀ h ∈ S, R ≤ ((n+h).primeFactors.filter (B < ·)).card := by
  classical
  have extend (m b h bound : ℕ) (hm : 0 < m) (hb : (b+t).Coprime m) (hne : h ≠ t) :
      ∃ q u : ℕ, bound < q ∧ q.Prime ∧ (u+t).Coprime (m*q) ∧
        ∀ n, n ≡ u [MOD m*q] → n ≡ b [MOD m] ∧ q ∣ n+h := by
    obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (bound+m+h+t+1)
    have hm' : m.Coprime q := (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hm (by omega))).symm
    obtain ⟨u, hu, hv⟩ := Nat.chineseRemainder hm' b (q-h)
    have hz : u+h ≡ 0 [MOD q] := by
      have e := hv.add_right h
      rw [Nat.sub_add_cancel (by omega : h ≤ q)] at e
      exact e.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q))
    have hqt : (u+t).Coprime q := by
      apply Nat.Coprime.symm
      apply hp.coprime_iff_not_dvd.mpr
      intro dvt
      have he := (Nat.ModEq.rfl (n := q) (a := u)).add_left_cancel
        (hz.trans (Nat.modEq_zero_iff_dvd.mpr dvt).symm)
      exact hne (he.eq_of_lt_of_lt (by omega) (by omega))
    refine ⟨q, u, by omega, hp, (show (u+t).Coprime m from (hu.add_right t).gcd_eq.trans hb).mul_right hqt, ?_⟩
    intro n hn
    exact ⟨(hn.of_mul_right q).trans hu, Nat.modEq_zero_iff_dvd.mp
      (((hn.of_mul_left m).add_right h).trans hz)⟩
  have one (h : ℕ) (hne : h ≠ t) (m b : ℕ) (hm : 0 < m) (hb : (b+t).Coprime m) :
      ∃ D c : ℕ, 0 < D ∧ (c+t).Coprime D ∧ (∀ n, n ≡ c [MOD D] → n ≡ b [MOD m]) ∧
        ∃ Q : Finset ℕ, Q.card = R ∧ ∀ q ∈ Q, B < q ∧ q.Prime ∧
          ∀ n, n ≡ c [MOD D] → q ∣ n+h := by
    induction R with
    | zero => exact ⟨m,b,hm,hb,fun _ e => e,∅,rfl,by simp⟩
    | succ R ih =>
      obtain ⟨D,c,hD,hc,old,Q,hcard,hQ⟩ := ih
      obtain ⟨q,u,hq,hp,hunit,ext⟩ := extend D c h (max B (Q.sup id)) hD hc hne
      have fresh : q ∉ Q := by
        intro hmem
        have le : q ≤ Q.sup id := Finset.le_sup (f := id) hmem
        omega
      refine ⟨D*q,u,Nat.mul_pos hD hp.pos,hunit,fun n hn => old n (ext n hn).1,
        insert q Q,by simp [fresh,hcard],?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ⟨by omega,hp,fun n hn => (ext n hn).2⟩
      · obtain ⟨hzB,hzp,hzd⟩ := hQ z hz
        exact ⟨hzB,hzp,fun n hn => hzd n (ext n hn).1⟩
  induction S using Finset.induction_on with
  | empty => exact ⟨d,a,hd,ha,fun n _ hn => ⟨hn,by simp⟩⟩
  | @insert h S hnot ih =>
    obtain ⟨m,b,hm,hb,old⟩ := ih (fun e => ht (Finset.mem_insert_of_mem e))
    obtain ⟨D,c,hD,hc,ext,Q,hcard,hQ⟩ := one h
      (fun e => ht (e ▸ Finset.mem_insert_self h S)) m b hm hb
    refine ⟨D,c,hD,hc,?_⟩
    intro n hn he
    obtain ⟨hr,hprev⟩ := old n hn (ext n he)
    refine ⟨hr,?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · rw [← hcard]
      apply Finset.card_le_card
      intro q hq
      obtain ⟨hB,hp,hdiv⟩ := hQ q hq
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hdiv n he,by omega⟩,hB⟩
    · exact hprev z hz

/-- Dirichlet's theorem in the surviving class makes one chosen translate prime;
every other listed translate retains its prescribed number of large prime factors. -/
private theorem isolate_prime_shift (S : Finset ℕ) (t R B A : ℕ) (ht : t ∉ S)
    {a d : ℕ} (hd : 0 < d) (ha : (a+t).Coprime d) :
    ∃ n > A, n ≡ a [MOD d] ∧ (n+t).Prime ∧
      ∀ h ∈ S, R ≤ ((n+h).primeFactors.filter (B < ·)).card := by
  obtain ⟨D,c,hD,hc,all⟩ := force_shift_factors S t R B ht hd ha
  obtain ⟨p,hp,hprime,hres⟩ := Nat.forall_exists_prime_gt_and_modEq (A+t) hD.ne' hc
  have he : p-t+t = p := Nat.sub_add_cancel (by omega)
  rw [← he] at hres
  obtain ⟨hn,hf⟩ := all (p-t) (by omega) (hres.add_right_cancel' t)
  exact ⟨p-t,by omega,hn,by rwa [he],hf⟩

private theorem prefix_monotone : Monotone (fun k : ℕ => ∑ i ∈ Finset.range k, sg i) := by
  apply monotone_nat_of_le_succ
  intro k
  simp [Finset.sum_range_succ]

private theorem prefix_positive {k : ℕ} (hk : 0 < k) : 0 < ∑ i ∈ Finset.range k, sg i := by
  let P := fun p : ℕ => p.Prime ∧ (2*p+1).Prime
  have two : P 2 := by decide
  have h := Nat.nth_count two
  have hc : Nat.count P 2 = 0 := by decide
  rw [hc] at h
  have hm := prefix_monotone (show 1 ≤ k by omega)
  change (∑ i ∈ Finset.range 1, sg i) ≤ _ at hm
  have h0 : sg 0 = 2 := h
  rw [Finset.sum_range_one, h0] at hm
  exact lt_of_lt_of_le (by decide : 0 < 2) hm

private theorem composite_of_two_factors {x B : ℕ}
    (h : 2 ≤ (x.primeFactors.filter (B < ·)).card) : ¬ x.Prime := by
  intro hp
  have le := Finset.card_le_card (Finset.filter_subset (B < ·) x.primeFactors)
  have hc : x.primeFactors.card = 1 := by rw [hp.primeFactors, Finset.card_singleton]
  omega

open Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt in
/-- The reciprocals of primes in any reduced arithmetic progression have divergent sum. -/
private theorem prime_reciprocals_in_progression {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ (n : ZMod q) = a then (1:ℝ)/n else 0) := by
  classical
  intro hs
  let g (n : ℕ) : ℝ := if n.Prime ∧ (n : ZMod q) = a then 1/n else 0
  let h (n : ℕ) : ℝ := (if n.Prime then 0 else residueClass a n) / n
  let f (t : ℝ) (n : ℕ) : ℝ := t * (residueClass a n / (n:ℝ)^(t+1))
  have hg : Summable g := hs
  have hh : Summable h := summable_residueClass_non_primes_div a
  have small : Tendsto (fun t : ℝ => ∑' n, f t n) (𝓝[>] 0) (𝓝 0) := by
    have pointwise (n : ℕ) : Tendsto (fun t => f t n) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      rcases n.eq_zero_or_pos with rfl | hn
      · simp [f]
      have hnpos : 0 < (n:ℝ) := by exact_mod_cast hn
      have nonzero (x : ℝ) : (n:ℝ)^(x+1) ≠ 0 := (Real.rpow_pos_of_pos hnpos _).ne'
      have hc : Continuous (fun t : ℝ => f t n) := by dsimp [f]; fun_prop (disch := first | assumption | positivity)
      simpa [f] using hc.continuousAt.continuousWithinAt.tendsto (s := Set.Ioi 0) (x := (0:ℝ))
    have bound : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ n, ‖f t n‖ ≤ g n + h n := by
      filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with t ht ht1 n
      change 0 < t at ht
      have hr := residueClass_nonneg a n
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f t n by dsimp [f]; positivity)]
      rcases n.eq_zero_or_pos with rfl | hn
      · simp [f,g,h]
      have hp : 0 < (n:ℝ) := by exact_mod_cast hn
      have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
      by_cases prime : n.Prime
      · by_cases mem : (n:ZMod q) = a
        · have le := Real.log_le_rpow_div (Nat.cast_nonneg n) ht
          have val : residueClass a n = Real.log n := by
            simp [residueClass, mem, vonMangoldt_apply_prime prime]
          simp only [f,g,h,prime,mem,and_self,if_true,zero_div,add_zero,val]
          rw [Real.rpow_add_one hp.ne', mul_div_assoc', div_le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hp _) hp) hp]
          nlinarith [((le_div_iff₀ ht).mp le)]
        · simp [f,g,h,prime,mem,residueClass]
      · simp only [g,h,prime,false_and,if_false,zero_add]
        dsimp [f]
        calc
          _ ≤ residueClass a n / (n:ℝ)^(t+1) :=
            mul_le_of_le_one_left (by positivity) ht1.le
          _ ≤ _ := div_le_div_of_nonneg_left hr hp
            (Real.self_le_rpow_of_one_le one (by linarith))
    simpa using tendsto_tsum_of_dominated_convergence (hg.add hh) pointwise bound
  obtain ⟨C,hC⟩ := LSeries_residueClass_lower_bound ha
  have lower : ∀ᶠ t in 𝓝[>] (0:ℝ), (q.totient:ℝ)⁻¹ - t*C ≤ ∑' n, f t n := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with t ht ht1
    change 0 < t at ht
    have hbound := hC (x := t+1) ⟨by linarith, by linarith⟩
    have hscale := mul_le_mul_of_nonneg_left hbound ht.le
    simp only [add_sub_cancel_right, mul_sub, mul_div_cancel₀ _ ht.ne'] at hscale
    simpa [f,tsum_mul_left, mul_comm] using hscale
  have lowlim : Tendsto (fun t : ℝ => (q.totient:ℝ)⁻¹ - t*C) (𝓝[>] 0) (𝓝 (q.totient:ℝ)⁻¹) := by
    have hc : Continuous (fun t : ℝ => (q.totient:ℝ)⁻¹ - t*C) := by fun_prop
    simpa using hc.continuousAt.continuousWithinAt.tendsto (s := Set.Ioi 0) (x := (0:ℝ))
  have contradiction := le_of_tendsto_of_tendsto lowlim small lower
  exact (inv_pos.mpr (show (0:ℝ) < q.totient by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q))).not_ge contradiction

private theorem prime_outside_summable {d c : ℕ} (hd : 0 < d) (hc : c.Coprime d)
    (E : Set ℕ) (hE : Summable (E.indicator fun p : ℕ => (1 : ℝ) / p)) (A : ℕ) :
    ∃ p > A, p.Prime ∧ p ≡ c [MOD d] ∧ p ∉ E := by
  classical
  let _ : NeZero d := ⟨hd.ne'⟩
  let P : Set ℕ := {p | p.Prime ∧ p ≡ c [MOD d]}
  by_contra! h
  apply prime_reciprocals_in_progression (c : ZMod d) ((ZMod.isUnit_iff_coprime c d).mpr hc)
  apply (hE.indicator P).congr_cofinite
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_gt_atTop A] with p hp
  by_cases hprime : p.Prime
  · by_cases hr : p ≡ c [MOD d]
    · have e := h p hp hprime hr
      have hm : p ∈ P := ⟨hprime,hr⟩
      have hz := (ZMod.natCast_eq_natCast_iff p c d).mpr hr
      simp [Set.indicator_of_mem hm, Set.indicator_of_mem e, hprime, hz]
    · have hm : p ∉ P := fun hh => hr hh.2
      have hz := mt (ZMod.natCast_eq_natCast_iff p c d).mp hr
      simp [Set.indicator_of_notMem hm, hprime, hz]
  · have hm : p ∉ P := fun hh => hprime hh.1
    simp [Set.indicator_of_notMem hm, hprime]

/-- Arbitrarily far out in any reduced residue class, a prime begins a block on
which every positive prefix up to K has at least R prime divisors above B. The start can avoid any exceptional set with summable reciprocals. -/
theorem prime_start_blocks_outside {a d : ℕ} (hd : 0 < d) (ha : a.Coprime d) (A L K R B : ℕ)
    (E : Set ℕ) (hE : Summable (E.indicator fun p : ℕ => (1 : ℝ) / p)) :
    ∃ p > A, p ∉ E ∧ p.Prime ∧ p ≡ a [MOD d] ∧ ∀ j ≤ L, ∀ k, 0 < k → k ≤ K →
      R ≤ ((p+j+∑ i ∈ Finset.range k, sg i).primeFactors.filter (B < ·)).card := by
  classical
  let S := ((Finset.range (L+1)).product (Finset.Icc 1 K)).image
    (fun v : ℕ × ℕ => v.1 + ∑ i ∈ Finset.range v.2, sg i)
  have hz : 0 ∉ S := by
    intro h
    obtain ⟨⟨j,k⟩,hjk,he⟩ := Finset.mem_image.mp h
    have hk := (Finset.mem_Icc.mp (Finset.mem_product.mp hjk).2).1
    have hs := prefix_positive (show 0 < k by omega)
    change j + (∑ i ∈ Finset.range k, sg i) = 0 at he
    omega
  obtain ⟨D,c,hD,hc,all⟩ := force_shift_factors S 0 R B hz hd (by simpa using ha)
  obtain ⟨p,hp,hprime,hclass,hE'⟩ := prime_outside_summable hD (by simpa using hc) E hE A
  obtain ⟨hr,hf⟩ := all p hprime.pos hclass
  refine ⟨p,hp,hE',hprime,hr,?_⟩
  intro j hj k hk hk'
  have mem : j + (∑ i ∈ Finset.range k, sg i) ∈ S :=
    Finset.mem_image.mpr ⟨(j,k),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_Icc.mpr ⟨hk,hk'⟩⟩,rfl⟩
  simpa only [Nat.add_assoc] using hf _ mem

/-- Within a prescribed progression, the first successful index can recur
arbitrarily far out exactly when its sum is new and the target class is reduced.
All earlier competing translates can be forced to have R large prime factors. -/
theorem first_witness_in_progression {d : ℕ} (hd : 0 < d) (a k : ℕ) :
    (∀ A R B : ℕ, ∃ n > A, n ≡ a [MOD d] ∧
      (n + ∑ i ∈ Finset.range (k+1), sg i).Prime ∧
      ∀ j, 0 < j → j ≤ k → ¬ (n + ∑ i ∈ Finset.range j, sg i).Prime ∧
        R ≤ ((n + ∑ i ∈ Finset.range j, sg i).primeFactors.filter (B < ·)).card) ↔
    (k = 0 ∨ sg k ≠ 0) ∧ (a + ∑ i ∈ Finset.range (k+1), sg i).Coprime d := by
  classical
  let S := fun j : ℕ => ∑ i ∈ Finset.range j, sg i
  have step : S (k+1) = S k + sg k := Finset.sum_range_succ _ _
  constructor
  · intro h
    obtain ⟨n,hn,hr,hp,he⟩ := h d 0 0
    change (n + S (k+1)).Prime at hp
    have hcop : (n+S (k+1)).Coprime d := hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hd (by omega))
    refine ⟨?_,(hr.add_right (S (k+1))).gcd_eq.symm.trans hcop⟩
    by_cases hk : k = 0
    · exact Or.inl hk
    · refine Or.inr (fun hz => ?_)
      have hprev := (he k (by omega) le_rfl).1
      rw [step,hz,Nat.add_zero] at hp
      exact hprev hp
  · rintro ⟨hk,hd'⟩ A R B
    let earlier := (Finset.Icc 1 k).image S
    have fresh : S (k+1) ∉ earlier := by
      rintro h
      obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
      obtain ⟨hj1,hjk⟩ := Finset.mem_Icc.mp hj
      have hle : S j ≤ S k := prefix_monotone hjk
      rcases hk with hk | hk <;> omega
    obtain ⟨n,hn,hr,hp,hf⟩ := isolate_prime_shift earlier (S (k+1)) (max 2 R) B A fresh hd hd'
    refine ⟨n,hn,hr,hp,?_⟩
    intro j hj hj'
    have f := hf _ (Finset.mem_image.mpr ⟨j,Finset.mem_Icc.mpr ⟨hj,hj'⟩,rfl⟩)
    exact ⟨composite_of_two_factors ((le_max_left _ _).trans f),(le_max_right _ _).trans f⟩


/-- A translated prime progression supplies a divergent reciprocal sum of starts. -/
private theorem reciprocal_starts_of_progression (U : Set ℕ) (t c D : ℕ)
    (hD : 0 < D) (hc : (c+t).Coprime D)
    (hits : ∀ n > 0, n ≡ c [MOD D] → (n+t).Prime → n ∈ U) :
    ¬ Summable (U.indicator fun n : ℕ => (1:ℝ)/n) := by
  classical
  let _ : NeZero D := ⟨hD.ne'⟩
  let g := fun p : ℕ => if p.Prime ∧ (p : ZMod D) = ((c+t : ℕ) : ZMod D) then (1:ℝ)/p else 0
  intro hs
  apply prime_reciprocals_in_progression ((c+t : ℕ) : ZMod D)
    ((ZMod.isUnit_iff_coprime _ _).mpr hc)
  apply (summable_nat_add_iff (f := g) t).mp
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  dsimp only [g]
  split_ifs with h
  · have hr := ((ZMod.natCast_eq_natCast_iff _ _ D).mp h.2).add_right_cancel' t
    rw [Set.indicator_of_mem (hits n hn hr h.1), Real.norm_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by exact_mod_cast hn) (by exact_mod_cast Nat.le_add_right n t)
  · rw [norm_zero]
    exact Set.indicator_nonneg (fun _ _ => by positivity) _

/-- Exact classification by harmonic mass. Every compatible first-witness index
has a divergent sum of reciprocal starts, even with all the factor constraints.
In every other class there are only finitely many starts. -/
theorem witness_reciprocals_iff {d : ℕ} (hd : 0 < d) (a k R B : ℕ) :
    let S := fun j : ℕ => ∑ i ∈ Finset.range j, sg i
    let U : Set ℕ := {n | n ≡ a [MOD d] ∧ (n+S (k+1)).Prime ∧
      ∀ j, 0 < j → j ≤ k → ¬ (n+S j).Prime ∧
        R ≤ ((n+S j).primeFactors.filter (B < ·)).card}
    (¬ Summable (U.indicator fun n : ℕ => (1:ℝ)/n)) ↔
      (k = 0 ∨ sg k ≠ 0) ∧ (a+S (k+1)).Coprime d := by
  classical
  intro S U
  have step : S (k+1) = S k + sg k := Finset.sum_range_succ _ _
  constructor
  · intro h
    have exists_gt : ∃ n > d, n ∈ U := by
      by_contra! he
      apply h
      apply summable_of_hasFiniteSupport
      apply (Finset.range (d+1)).finite_toSet.subset
      intro n hn
      by_contra! hlarge
      have hnd : d < n := by simpa using hlarge
      exact hn (Set.indicator_of_notMem (he n hnd) _)
    obtain ⟨n,hn,hr,hp,hprev⟩ := exists_gt
    change (n + S (k+1)).Prime at hp
    have cop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd (by omega))
    refine ⟨?_,(hr.add_right (S (k+1))).gcd_eq.symm.trans cop⟩
    by_cases hk : k = 0
    · exact Or.inl hk
    · refine Or.inr (fun hz => (hprev k (by omega) le_rfl).1 ?_)
      simpa only [step,hz,Nat.add_zero] using hp
  · rintro ⟨hk,hc⟩
    let earlier := (Finset.Icc 1 k).image S
    have fresh : S (k+1) ∉ earlier := by
      rintro h
      obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
      obtain ⟨hj1,hjk⟩ := Finset.mem_Icc.mp hj
      have hle : S j ≤ S k := prefix_monotone hjk
      rcases hk with hk | hk <;> omega
    obtain ⟨D,c,hD,hunit,forced⟩ := force_shift_factors earlier (S (k+1)) (max 2 R) B fresh hd hc
    apply reciprocal_starts_of_progression _ (S (k+1)) c D hD hunit
    intro n hn hr hp
    obtain ⟨ha,hf⟩ := forced n hn hr
    refine ⟨ha,hp,?_⟩
    intro j hj hj'
    have h := hf _ (Finset.mem_image.mpr ⟨j,Finset.mem_Icc.mpr ⟨hj,hj'⟩,rfl⟩)
    exact ⟨composite_of_two_factors ((le_max_left _ _).trans h),(le_max_right _ _).trans h⟩

/-- Two distinct starts force divergence. In a nonreduced target class, every
prime shift must equal the same prime divisor of the modulus. -/
theorem witness_reciprocals_of_two {d a k R B n m : ℕ} (hd : 0 < d) (hne : n ≠ m) :
    let S := fun j : ℕ => ∑ i ∈ Finset.range j, sg i
    let U : Set ℕ := {n | n ≡ a [MOD d] ∧ (n+S (k+1)).Prime ∧
      ∀ j, 0 < j → j ≤ k → ¬ (n+S j).Prime ∧
        R ≤ ((n+S j).primeFactors.filter (B < ·)).card}
    n ∈ U → m ∈ U → ¬ Summable (U.indicator fun i : ℕ => (1:ℝ)/i) := by
  intro S U hn hm
  obtain ⟨rn,pn,prev⟩ := hn
  obtain ⟨rm,pm,_⟩ := hm
  change (n+S (k+1)).Prime at pn
  change (m+S (k+1)).Prime at pm
  apply (witness_reciprocals_iff hd a k R B).mpr
  constructor
  · by_cases hk : k = 0
    · exact Or.inl hk
    · apply Or.inr
      intro z
      apply (prev k (by omega) le_rfl).1
      have hstep : S (k+1) = S k + sg k := Finset.sum_range_succ _ _
      simpa only [hstep,z,Nat.add_zero] using pn
  · by_contra h
    obtain ⟨q,hq,hval,hmod⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have dn := ((rn.add_right (S (k+1))).dvd_iff hmod).mpr hval
    have dm := ((rm.add_right (S (k+1))).dvd_iff hmod).mpr hval
    have en := (Nat.prime_dvd_prime_iff_eq hq pn).mp dn
    have em := (Nat.prime_dvd_prime_iff_eq hq pm).mp dm
    exact hne (Nat.add_right_cancel (en.symm.trans em))

/-- A genuine first-witness index recurs in exactly φ(d) starting classes
modulo d. The classes are counted by their representatives from 0 through d−1. -/
theorem count_first_witness_classes {d : ℕ} (hd : 0 < d) (k : ℕ) (hk : k = 0 ∨ sg k ≠ 0) :
    ∃ C : Finset ℕ, C.card = d.totient ∧ ∀ a, a ∈ C ↔ a < d ∧
      ∀ A : ℕ, ∃ n > A, n ≡ a [MOD d] ∧ (n + ∑ i ∈ Finset.range (k+1), sg i).Prime ∧
        ∀ j, 0 < j → j ≤ k → ¬ (n + ∑ i ∈ Finset.range j, sg i).Prime := by
  classical
  let t := ∑ i ∈ Finset.range (k+1), sg i
  let T := (Finset.Ico t (t+d)).filter d.Coprime
  have info {x : ℕ} (hx : x ∈ T) : (t ≤ x ∧ x < t+d) ∧ d.Coprime x := by
    simpa [T] using hx
  have inj : Set.InjOn (fun x : ℕ => x-t) ↑T := by
    intro x hx y hy e
    have := (info hx).1
    have := (info hy).1
    dsimp at e
    omega
  refine ⟨T.image (·-t),
    (Finset.card_image_of_injOn inj).trans (Nat.filter_coprime_Ico_eq_totient d t),?_⟩
  intro a
  constructor
  · intro ha
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ha
    obtain ⟨⟨hlo,hhi⟩,hc⟩ := info hx
    have e : a+t = x := by omega
    refine ⟨by omega,fun A => ?_⟩
    have good := (first_witness_in_progression hd a k).mpr
      ⟨hk,show (a+t).Coprime d from e ▸ hc.symm⟩
    obtain ⟨n,hn,hr,hp,hm⟩ := good A 0 0
    exact ⟨n,hn,hr,hp,fun j hj hle => (hm j hj hle).1⟩
  · rintro ⟨ha,h⟩
    obtain ⟨n,hn,hr,hp,_⟩ := h d
    change (n+t).Prime at hp
    have cop : (n+t).Coprime d := hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hd (by omega))
    have hc : (a+t).Coprime d := (hr.add_right t).gcd_eq.symm.trans cop
    exact Finset.mem_image.mpr ⟨a+t,Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,hc.symm⟩,by omega⟩

/-- Covering the large prime starts of one reduced residue class implies infinitely
many Sophie Germain primes, even with exceptions of convergent reciprocal sum. -/
theorem infinite_of_summable_prime_exceptions {A a d : ℕ} (hd : 0 < d) (ha : a.Coprime d)
    (E : Set ℕ) (hE : Summable (E.indicator fun p : ℕ => (1 : ℝ) / p))
    (cover : ∀ p > A, p ∉ E → p.Prime → p ≡ a [MOD d] →
      ∃ k : ℕ, 0 < k ∧ (p + ∑ i ∈ Finset.range k, sg i).Prime) :
    {p : ℕ | p.Prime ∧ (2*p+1).Prime}.Infinite := by
  classical
  intro h
  let S := fun k : ℕ => ∑ i ∈ Finset.range k, sg i
  let K := h.toFinset.card + 1
  have hK : 0 < K := Nat.succ_pos _
  have stable (k : ℕ) (hk : K ≤ k) : S k = S K := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have hz : sg k = 0 := Nat.nth_of_card_le h (by dsimp [K] at hk; omega)
      simpa [S, Finset.sum_range_succ, hz] using ih
  obtain ⟨p,hp,hE',hprime,hr,obstruct⟩ := prime_start_blocks_outside hd ha A 0 K 2 0 E hE
  obtain ⟨k,hk,hit⟩ := cover p hp hE' hprime hr
  change (p+S k).Prime at hit
  have miss (j : ℕ) (hj : 0 < j) (hle : j ≤ K) : ¬ (p+S j).Prime := by
    apply composite_of_two_factors (B := 0)
    simpa [S] using obstruct 0 le_rfl j hj hle
  rcases le_total k K with le | le
  · exact miss k hk le hit
  · rw [stable k le] at hit
    exact miss K hK le_rfl hit

private theorem infinite_of_tail (cover : OMA.R_oeis_a066818_R1.H2) :
    {p : ℕ | p.Prime ∧ (2*p+1).Prime}.Infinite :=
  infinite_of_summable_prime_exceptions (a := 1) (d := 1) (by decide) (by decide)
    ∅ (by simp) (fun p hp _ _ _ => cover p hp)

/-- The infinitude required by the original covering assertion. -/
def H1 : Prop := {p : ℕ | p.Prime ∧ (2*p+1).Prime}.Infinite

/-- Each Sophie Germain prime cutoff admits one finite search bound for all its starts. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → (2*q+1).Prime → ∃ T : ℕ,
  ∀ n : ℕ, 10000 < n → n ≤ q → ¬ (n+2).Prime →
    ∃ t ≤ T, 3 < t ∧
      (let k := Nat.count (fun p : ℕ => p.Prime ∧ (2*p+1).Prime) t
       k % 6 = n % 6 ∨ k % 6 = (n+2) % 6) ∧ (n + ∑ p ∈ (Finset.range t).filter
      (fun p : ℕ => p.Prime ∧ (2*p+1).Prime), p).Prime

theorem main : H1 → H2 → OMA.R_oeis_a066818_R1.H2 := by
  intro hi hcert n hn
  by_cases hs : n ≤ 10000
  · exact checked_range hn hs
  let P := fun p : ℕ => p.Prime ∧ (2*p+1).Prime
  have two : P 2 := by decide
  by_cases h2 : (n+2).Prime
  · refine ⟨1, by decide, ?_⟩
    have h0 := Nat.nth_count two
    have hc : Nat.count P 2 = 0 := by decide
    rw [hc] at h0
    simpa [Finset.sum_range_one, sg, P] using (show (n+Nat.nth P 0).Prime by rwa [h0])
  obtain ⟨q,hq,hnq⟩ := Set.Infinite.exists_gt (s := {p : ℕ | P p}) hi n
  obtain ⟨T, all⟩ := hcert q hq.1 hq.2
  obtain ⟨t,_,ht,_,hp⟩ := all n (by omega) hnq.le h2
  have hpos := Nat.count_monotone P (by omega : 3 ≤ t)
  have h3 : Nat.count P 3 = 1 := by decide
  refine ⟨Nat.count P t, by omega, ?_⟩
  simpa only [sg, P, sum_prefix] using hp

/-- Both hypotheses follow from the tail conjecture, including the uniform finite bound. -/
theorem necessary (cover : OMA.R_oeis_a066818_R1.H2) : H1 ∧ H2 := by
  classical
  have hi := infinite_of_tail cover
  refine ⟨hi, ?_⟩
  intro q _ _
  let P := fun p : ℕ => p.Prime ∧ (2*p+1).Prime
  have witness (n : ℕ) (hn : 2000 < n) (h2 : ¬ (n+2).Prime) : ∃ t : ℕ, 3 < t ∧
      (Nat.count P t % 6 = n % 6 ∨ Nat.count P t % 6 = (n+2) % 6) ∧
      (n + ∑ p ∈ (Finset.range t).filter P, p).Prime := by
    obtain ⟨k,hk,hp⟩ := cover n hn
    let t := Nat.nth P k
    have hct : Nat.count P t = k := Nat.count_nth_of_infinite hi k
    have hsp : (n + ∑ p ∈ (Finset.range t).filter P, p).Prime := by
      rw [← sum_prefix, hct]
      exact hp
    have ht : 3 < t := by
      by_contra! hh
      have hz : Nat.count P 2 = 0 := by decide
      have hl : 2 < t := by
        by_contra! he
        have := Nat.count_monotone P he
        omega
      have he : t = 3 := by omega
      rw [he, show (∑ p ∈ (Finset.range 3).filter P, p) = 2 by decide] at hsp
      exact h2 hsp
    have hm := prefix_mod_six t (by omega)
    change ((∑ p ∈ (Finset.range t).filter P, p) + Nat.count P t) % 6 = 1 at hm
    have hc := prime_classes hsp (by omega)
    exact ⟨t,ht, by omega, hsp⟩
  let t (n : ℕ) := if h : 2000 < n ∧ ¬ (n+2).Prime then (witness n h.1 h.2).choose else 0
  refine ⟨(Finset.range (q+1)).sup t, ?_⟩
  intro n hn hnq h2
  refine ⟨t n, Finset.le_sup (f := t) (Finset.mem_range.mpr (by omega)), ?_⟩
  simpa only [t, dif_pos (And.intro (by omega : 2000 < n) h2)] using (witness n (by omega) h2).choose_spec

end OMA.R_oeis_a066818_R1_H2_R1
