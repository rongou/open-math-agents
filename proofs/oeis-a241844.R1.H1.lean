import OMAReductions.R_oeis_a241844_R1
import Mathlib
import Mathlib.NumberTheory.LucasPrimality

/-!
Finite Lucas-prime representation certificates.

Small primes are checked by balanced trial division.
Large primes are checked by explicit Lucas certificates.
The witness indices are packed into blocks of 25 entries.
-/

namespace A241844Finite

private theorem band {x y : Bool}
    (h : (x && y) = true) :
    x = true ∧ y = true := by
  cases x <;> cases y <;> simp_all

private theorem bor {x y : Bool}
    (h : (x || y) = true) :
    x = true ∨ y = true := by
  cases x <;> cases y <;> simp_all

private def lucPair : ℕ → ℕ × ℕ
  | 0 => (2, 1)
  | n + 1 =>
      let t := lucPair n
      (t.2, t.2 + t.1)

private def luc (n : ℕ) : ℕ :=
  (lucPair n).1

private theorem luc_step (n : ℕ) :
    luc (n + 2) = luc (n + 1) + luc n := by
  rfl

private theorem luc_unique
    (f : ℕ → ℕ)
    (h0 : f 0 = 2)
    (h1 : f 1 = 1)
    (hs : ∀ j, f (j + 2) = f (j + 1) + f j)
    (j : ℕ) :
    f j = luc j := by
  have h :
      ∀ i : ℕ,
        f i = luc i ∧
        f (i + 1) = luc (i + 1) := by
    intro i
    induction i with
    | zero =>
        exact ⟨h0, h1⟩
    | succ i ih =>
        refine ⟨ih.2, ?_⟩
        change f (i + 2) = luc (i + 2)
        rw [hs, luc_step, ih.1, ih.2]
  exact (h j).1

/-!
Balanced trial division.

The interval starting at lo has length 2^d.
An interval is discarded when its first element
already has square greater than p.
-/

private def trial (p : ℕ) : ℕ → ℕ → Bool
  | 0, lo =>
      if p < lo * lo then true
      else decide (p % lo ≠ 0)
  | d + 1, lo =>
      if p < lo * lo then true
      else
        trial p d lo &&
          trial p d (lo + 2 ^ d)

private theorem trial_sound
    (p d lo : ℕ)
    (h : trial p d lo = true) :
    ∀ q : ℕ,
      lo ≤ q →
      q < lo + 2 ^ d →
      q * q ≤ p →
      ¬ q ∣ p := by
  induction d generalizing lo with
  | zero =>
      intro q hqlo hqhi hsq
      simp only [pow_zero] at hqhi
      have he : q = lo := by omega
      subst q
      rw [trial, if_neg (not_lt_of_ge hsq)] at h
      have hn : p % lo ≠ 0 :=
        of_decide_eq_true h
      intro hd
      exact hn (Nat.mod_eq_zero_of_dvd hd)
  | succ d ih =>
      intro q hqlo hqhi hsq
      have hlosq : lo * lo ≤ p :=
        le_trans (Nat.mul_le_mul hqlo hqlo) hsq
      rw [trial, if_neg (not_lt_of_ge hlosq)] at h
      obtain ⟨hl, hr⟩ := band h
      rw [pow_succ] at hqhi
      by_cases hm : q < lo + 2 ^ d
      · exact ih lo hl q hqlo hm hsq
      · exact ih (lo + 2 ^ d) hr q
          (by omega) (by omega) hsq

private def smallPrime (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p < 5000000) &&
    trial p 12 2

private theorem smallPrime_sound
    (p : ℕ)
    (h : smallPrime p = true) :
    Nat.Prime p := by
  unfold smallPrime at h
  obtain ⟨hb, ht⟩ := band h
  have hp : 2 ≤ p ∧ p < 5000000 :=
    of_decide_eq_true hb
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hp.1, ?_⟩
  intro q hq2 hqsqrt
  have hsq : q * q ≤ p :=
    Nat.le_sqrt.mp hqsqrt
  have hlim : q < 4098 := by
    by_contra! hbad
    have hh : 4098 * 4098 ≤ q * q :=
      Nat.mul_le_mul hbad hbad
    omega
  have hlim' : q < 2 + 2 ^ (12 : ℕ) := by
    change q < 4098
    exact hlim
  exact trial_sound p 12 2 ht q hq2 hlim' hsq

/-!
Structurally recursive modular exponentiation.
The exponent bound is stored as a numeral to avoid
large-exponent normalization during certificate checks.
-/

private def pm (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | fuel + 1, b, e =>
      if e = 0 then 1 % m
      else
        let r := pm m fuel (b * b % m) (e / 2)
        if e % 2 = 0 then r else r * b % m

private theorem pm_lt
    (m fuel b e : ℕ)
    (hm : 0 < m) :
    pm m fuel b e < m := by
  induction fuel generalizing b e with
  | zero =>
      exact Nat.mod_lt _ hm
  | succ fuel ih =>
      rw [pm]
      split
      · exact Nat.mod_lt _ hm
      · split
        · exact ih _ _
        · exact Nat.mod_lt _ hm

private theorem pm_cast
    (m fuel b e : ℕ)
    (he : e < 2 ^ fuel) :
    (pm m fuel b e : ZMod m) =
      (b : ZMod m) ^ e := by
  induction fuel generalizing b e with
  | zero =>
      have he1 : e < 1 := by
        simpa using he
      have he0 : e = 0 := by omega
      subst e
      simp [pm, ZMod.natCast_mod]
  | succ fuel ih =>
      by_cases hz : e = 0
      · subst e
        simp [pm, ZMod.natCast_mod]
      · have hh : e / 2 < 2 ^ fuel := by
          rw [pow_succ] at he
          omega
        rw [pm, if_neg hz]
        by_cases hpar : e % 2 = 0
        · rw [if_pos hpar]
          rw [ih (b * b % m) (e / 2) hh]
          rw [ZMod.natCast_mod, Nat.cast_mul,
            ← pow_two, ← pow_mul]
          have h : 2 * (e / 2) = e := by omega
          rw [h]
        · rw [if_neg hpar]
          rw [ZMod.natCast_mod, Nat.cast_mul]
          rw [ih (b * b % m) (e / 2) hh]
          rw [ZMod.natCast_mod, Nat.cast_mul,
            ← pow_two, ← pow_mul, ← pow_succ]
          have h : 2 * (e / 2) + 1 = e := by omega
          rw [h]

private def expBound : ℕ :=
  2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936576

set_option maxRecDepth 10000 in
private theorem expBound_eq :
    (2 : ℕ) ^ (320 : ℕ) = expBound := by
  rw [show (320 : ℕ) = 256 + 64 by decide, pow_add]
  <;> rfl

private theorem pm_one_iff
    (p b e : ℕ)
    (hp : 1 < p)
    (he : e < expBound) :
    (b : ZMod p) ^ e = 1 ↔
      pm p 320 b e = 1 := by
  have he' : e < 2 ^ (320 : ℕ) := by
    rw [expBound_eq]
    exact he
  rw [← pm_cast p 320 b e he']
  have hone :
      ((1 : ℕ) : ZMod p) = (1 : ZMod p) :=
    Nat.cast_one
  rw [← hone, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (pm_lt p 320 b e (by omega)),
    Nat.mod_eq_of_lt hp]

private theorem prime_mem_of_dvd_prod
    (q : ℕ)
    (hq : Nat.Prime q)
    (fs : List ℕ)
    (hf : ∀ r ∈ fs, Nat.Prime r)
    (hd : q ∣ fs.prod) :
    q ∈ fs := by
  induction fs with
  | nil =>
      change q ∣ 1 at hd
      exact (hq.not_dvd_one hd).elim
  | cons r rs ih =>
      rw [List.prod_cons] at hd
      rcases hq.dvd_mul.mp hd with h | h
      · have hr : Nat.Prime r :=
          hf r (by simp)
        have he : q = r :=
          (Nat.prime_dvd_prime_iff_eq hq hr).mp h
        subst q
        simp
      · apply List.mem_cons_of_mem
        apply ih
        · intro s hs
          exact hf s (List.mem_cons_of_mem _ hs)
        · exact h

private abbrev Cert := ℕ × ℕ × List ℕ

private def factorCheck
    (known : List ℕ)
    (q : ℕ) : Bool :=
  smallPrime q || decide (q ∈ known)

private theorem factorCheck_sound
    (known : List ℕ)
    (hk : ∀ q ∈ known, Nat.Prime q)
    (q : ℕ)
    (h : factorCheck known q = true) :
    Nat.Prime q := by
  unfold factorCheck at h
  rcases bor h with hs | hm
  · exact smallPrime_sound q hs
  · exact hk q (of_decide_eq_true hm)

private def checkCert
    (known : List ℕ)
    (c : Cert) : Bool :=
  let p := c.1
  let b := c.2.1
  let fs := c.2.2
  decide
    (1 < p ∧ p < expBound ∧
      fs.prod = p - 1) &&
    (decide (pm p 320 b (p - 1) = 1) &&
      fs.all
        (fun q =>
          factorCheck known q &&
            decide
              (pm p 320 b ((p - 1) / q) ≠ 1)))

private theorem checkCert_sound
    (known : List ℕ)
    (hk : ∀ q ∈ known, Nat.Prime q)
    (c : Cert)
    (h : checkCert known c = true) :
    Nat.Prime c.1 := by
  rcases c with ⟨p, b, fs⟩
  change
    (decide
      (1 < p ∧ p < expBound ∧
        fs.prod = p - 1) &&
      (decide (pm p 320 b (p - 1) = 1) &&
        fs.all
          (fun q =>
            factorCheck known q &&
              decide
                (pm p 320 b ((p - 1) / q) ≠ 1))))
      = true at h
  obtain ⟨hd, ht⟩ := band h
  obtain ⟨hpow, hall⟩ := band ht
  have hdata :
      1 < p ∧ p < expBound ∧
        fs.prod = p - 1 :=
    of_decide_eq_true hd
  obtain ⟨hp, hpbound, hprod⟩ := hdata
  have hp1 : p - 1 < expBound :=
    lt_of_le_of_lt (Nat.sub_le _ _) hpbound
  have hfac : ∀ q ∈ fs, Nat.Prime q := by
    intro q hq
    have hh := List.all_eq_true.mp hall q hq
    exact factorCheck_sound known hk q
      (band hh).1
  change Nat.Prime p
  apply lucas_primality p (b : ZMod p)
  · exact (pm_one_iff p b (p - 1) hp hp1).2
      (of_decide_eq_true hpow)
  · intro q hq hqd
    have hmem : q ∈ fs := by
      apply prime_mem_of_dvd_prod q hq fs hfac
      rw [hprod]
      exact hqd
    have hh := List.all_eq_true.mp hall q hmem
    have hn :
        pm p 320 b ((p - 1) / q) ≠ 1 :=
      of_decide_eq_true (band hh).2
    have he :
        (p - 1) / q < expBound :=
      lt_of_le_of_lt (Nat.div_le_self _ _) hp1
    intro heq
    exact hn
      ((pm_one_iff p b ((p - 1) / q) hp he).1 heq)

private def checkChain :
    List ℕ → List Cert → Bool
  | _, [] => true
  | known, c :: cs =>
      checkCert known c &&
        checkChain (c.1 :: known) cs

private theorem checkChain_sound
    (cs : List Cert)
    (known : List ℕ)
    (hk : ∀ q ∈ known, Nat.Prime q)
    (h : checkChain known cs = true) :
    ∀ p ∈ cs.map Prod.fst, Nat.Prime p := by
  induction cs generalizing known with
  | nil =>
      simp
  | cons c cs ih =>
      change
        (checkCert known c &&
          checkChain (c.1 :: known) cs) = true at h
      obtain ⟨hc, hs⟩ := band h
      have hp : Nat.Prime c.1 :=
        checkCert_sound known hk c hc
      have hk' :
          ∀ q ∈ c.1 :: known, Nat.Prime q := by
        intro q hq
        rcases List.mem_cons.mp hq with he | hm
        · subst q
          exact hp
        · exact hk q hm
      intro q hq
      simp only [List.map_cons, List.mem_cons] at hq
      rcases hq with he | hm
      · subst q
        exact hp
      · exact ih (c.1 :: known) hk' hs q hm

private theorem extend_sound
    (cs : List Cert)
    (known : List ℕ)
    (hk : ∀ q ∈ known, Nat.Prime q)
    (h : checkChain known cs = true) :
    ∀ q ∈ known ++ cs.map Prod.fst,
      Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with hm | hm
  · exact hk q hm
  · exact checkChain_sound cs known hk h q hm

/-!
The four certificate batches are checked separately.
Each batch may use primes certified in earlier batches.
-/

private def certA : List Cert :=
  [
    (12752423, 5, [2, 757, 8423]),
    (33385753, 5, [2, 2, 2, 3, 3, 101, 4591]),
    (1528823, 5, [2, 29, 43, 613]),
    (505019159237, 2, [2, 2, 269, 307, 1528823]),
    (1409753, 3, [2, 2, 2, 313, 563]),
    (87404687, 5, [2, 31, 1409753]),
    (20634161, 3, [2, 2, 2, 2, 5, 37, 6971]),
    (1568398549, 2, [2, 2, 3, 19, 131, 52511]),
    (78259273, 5, [2, 2, 2, 3, 7, 7, 13, 5119]),
    (2139295486729, 19,
      [2, 2, 2, 3, 17, 67, 78259273]),
    (2782193, 3, [2, 2, 2, 2, 7, 24841]),
    (5564387, 2, [2, 2782193]),
    (33386323, 2, [2, 3, 5564387]),
    (3845033, 3, [2, 2, 2, 239, 2011]),
    (422953631, 7, [2, 5, 11, 3845033]),
    (2537721787, 2, [2, 3, 422953631]),
    (20634407, 5, [2, 13, 31, 25601]),
    (599075921, 6, [2, 2, 2, 2, 5, 17, 440497]),
    (7882841, 3, [2, 2, 2, 5, 7, 47, 599]),
    (12753751, 3, [2, 3, 5, 5, 5, 5, 19, 179])
  ]

private def certB : List Cert :=
  [
    (26139989, 2, [2, 2, 7, 479, 1949]),
    (1568399341, 10, [2, 2, 3, 5, 26139989]),
    (2175601, 11, [2, 2, 2, 2, 3, 5, 5, 7, 7, 37]),
    (413364191, 7, [2, 5, 19, 2175601]),
    (12022937, 3, [2, 2, 2, 29, 29, 1787]),
    (16022078442563, 2, [2, 269, 2477, 12022937]),
    (14656307, 5, [2, 7, 83, 12613]),
    (93247734088259, 2, [2, 1693, 1879, 14656307]),
    (14740301, 2, [2, 2, 5, 5, 223, 661]),
    (5266385260679, 7, [2, 178639, 14740301]),
    (12629534701079, 7, [2, 787, 72341, 110917]),
    (25259069402159, 13, [2, 12629534701079]),
    (148093601, 3, [2, 2, 2, 2, 2, 5, 5, 19, 9743]),
    (3534042310202773, 5,
      [2, 2, 3, 3, 3, 3, 3, 24551, 148093601]),
    (101544280938464301565515308865666728432848249, 7,
      [2, 2, 2, 3, 3, 3,
       5266385260679, 25259069402159, 3534042310202773]),
    (9114896353463369844862770257372937202979805876955908877, 2,
      [2, 2, 3, 11587, 645571,
       101544280938464301565515308865666728432848249]),
    (11258271636748349728588624586913621296990744651149882469258440090016198559206435140192948439, 7,
      [2, 413364191, 16022078442563, 93247734088259,
       9114896353463369844862770257372937202979805876955908877]),
    (90066173093986797828708996695308970375925957209199059754067520720129588473651481121543587513, 3,
      [2, 2, 2,
       11258271636748349728588624586913621296990744651149882469258440090016198559206435140192948439]),
    (33387181, 2, [2, 2, 3, 5, 19, 29287]),
    (3312761, 6, [2, 2, 2, 5, 11, 7529])
  ]

private def certC : List Cert :=
  [
    (1800975892129, 26,
      [2, 2, 2, 2, 2, 3, 7, 809, 3312761]),
    (32417566058323, 2, [2, 3, 3, 1800975892129]),
    (792070839848372255033, 3,
      [2, 2, 2, 229, 13337, 32417566058323]),
    (96932503, 5, [2, 3, 3, 199, 27061]),
    (969325031, 11, [2, 5, 96932503]),
    (135062124193, 5,
      [2, 2, 2, 2, 2, 3, 3, 3, 3, 277, 313, 601]),
    (24610209897703303, 3,
      [2, 3, 3, 53, 191, 135062124193]),
    (14213134522220588581591, 3,
      [2, 3, 3, 3, 3, 5, 23, 31, 24610209897703303]),
    (87405881, 3, [2, 2, 2, 5, 241, 9067]),
    (5564563, 5, [2, 3, 31, 29917]),
    (33387379, 2, [2, 3, 5564563]),
    (12754153, 7, [2, 2, 2, 3, 3, 3, 137, 431]),
    (54020761, 13, [2, 2, 2, 3, 5, 67, 6719]),
    (12754459, 2, [2, 3, 3, 167, 4243]),
    (2537723077, 2, [2, 2, 3, 7, 17, 47, 37811]),
    (148789288586761, 29,
      [2, 2, 2, 3, 5, 1801, 9059, 75997]),
    (16860207025497409477, 5,
      [2, 2, 3, 7, 19, 71, 148789288586761]),
    (141424951, 3, [2, 3, 5, 5, 569, 1657]),
    (228828781, 2, [2, 2, 3, 3, 3, 5, 19, 22303]),
    (5291393, 3, [2, 2, 2, 2, 2, 2, 2, 67, 617])
  ]

private def certD : List Cert :=
  [
    (4106120969, 3, [2, 2, 2, 97, 5291393]),
    (1800709, 10, [2, 2, 3, 7, 13, 17, 97]),
    (54021271, 3, [2, 3, 5, 1800709]),
    (2607403, 3, [2, 3, 7, 62081]),
    (370251227, 2, [2, 71, 2607403]),
    (2117041, 7, [2, 2, 2, 2, 3, 5, 8821]),
    (45537551911, 3, [2, 3, 3, 5, 239, 2117041]),
    (211476953, 3, [2, 2, 2, 2383, 11093]),
    (2537723437, 6, [2, 2, 3, 211476953]),
    (33388093, 5, [2, 2, 3, 3, 3, 19, 53, 307]),
    (5159023, 6, [2, 3, 11, 78167]),
    (20636093, 2, [2, 2, 5159023]),
    (54021397, 2, [2, 2, 3, 11, 13, 31481]),
    (228829033, 7, [2, 2, 2, 3, 3, 977, 3253]),
    (141425243, 5, [2, 7, 59, 131, 1307]),
    (4462867, 2, [2, 3, 3, 37, 6701]),
    (902016826573, 2, [2, 2, 3, 16843, 4462867]),
    (580696784543859649, 11,
      [2, 2, 2, 2, 2, 2, 3, 7, 479, 902016826573]),
    (1112941, 2, [2, 2, 3, 3, 3, 3, 3, 5, 229]),
    (33388231, 3, [2, 3, 5, 1112941])
  ]

private def knownA : List ℕ :=
  certA.map Prod.fst

private def knownB : List ℕ :=
  knownA ++ certB.map Prod.fst

private def knownC : List ℕ :=
  knownB ++ certC.map Prod.fst

private def knownD : List ℕ :=
  knownC ++ certD.map Prod.fst

set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem certA_ok :
    checkChain [] certA = true := by
  decide

private theorem knownA_ok :
    ∀ q ∈ knownA, Nat.Prime q := by
  exact checkChain_sound certA []
    (by simp) certA_ok

set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem certB_ok :
    checkChain knownA certB = true := by
  decide

private theorem knownB_ok :
    ∀ q ∈ knownB, Nat.Prime q := by
  exact extend_sound certB knownA
    knownA_ok certB_ok

set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem certC_ok :
    checkChain knownB certC = true := by
  decide

private theorem knownC_ok :
    ∀ q ∈ knownC, Nat.Prime q := by
  exact extend_sound certC knownB
    knownB_ok certC_ok

set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem certD_ok :
    checkChain knownC certD = true := by
  decide

private theorem knownD_ok :
    ∀ q ∈ knownD, Nat.Prime q := by
  exact extend_sound certD knownC
    knownC_ok certD_ok

/-!
Each word contains 25 witness indices.
The index for n occupies the nine bits starting
at position 9 * (n % 25) in word n / 25.
The first two entries are unused.
-/

private def witnessWords : List ℕ :=
  [
    0xa008080e04008080202038100202008080e04008080202008040000,
    0x60700404070200404010101c080101014080d040040401010300805,
    0x8008080202058100202028101608008080202038100a0a008080e04,
    0xc0200404050202c10050480404070201812010101c0801010140807,
    0x40583c0a0a030200e0a030240202060100202008080e04008080202,
    0x10103008050481410070400404010101c0805048040407020040405,
    0x9008080e04030280202058100202028100e08008080c04060200202,
    0x101004040b0200404010101c080508014100d0780404010101c0805,
    0x4008080a04038200a09030241608008081604038500a09098200e08,
    0x70201c12050402c100101004040c0201414010102c080101004040d,
    0x4058200202008081804028240202038100c0e008080e040603c0202,
    0x60403014060700404070201c14050481c140101004040b020040405,
    0xe088241608030280202038100202008080e04008080a04058580a09,
    0x1010040407020141205040602a0101018080b0a00404120201c1405,
    0xa008080c040587002020881018080283c0202038100c09008080e04,
    0x7020040405020441005048040407020181c010102c0801010140807,
    0x8060200202008080e04028880a09038200202030101608028380202,
    0x10103008060500404070200404050201c140101004040b020142005,
    0x9028381608038380202038100202008081604008080a04058200a0a,
    0x101014080b050141c010102c080101014080d0401412010101c0806,
    0x8008080202038100a1002870160f030240202120101a09008080e04,
    0x70400404060203028010102c08110a01412190402c1006050481207,
    0x4058500202008081804028240202068100c0f008080e04060240a09,
    0x10101c08050480404070201814010101c080d078141007040040406,
    0x9058200e08008080202068100202028100e08008080c04088200202,
    0x605004040d0200404010101c08050d014100b0a0040406020301405,
    0x4008080a040383c0a09030381a08008080202060100a0e008080e04,
    0xb0201814050402c2a010101808071c014120101030080607804040b,
    0x4058200a09008080e04030280a08038280202030100e08028240202,
    0x60201c140504804040b0200404050201c10010101808070a8040417,
    0xa008081a04008080a04038280a09008081604008080a04058500202,
    0x605004040b0203012050401c100101018080b040141c0b070302c06,
    0x4008080202060100a0902820180f008080202038100a0f028800e08,
    0x1f0401420060402c10060480404070201c14050801c1e0101004040b,
    0x4058200a09030202214030280202038100202008080e04008080a04,
    0x60401c1406070441c0c0401c1e010101c0801010040418020040405,
    0x902898160a008080c04038200a0e008081604008080a04058200a09,
    0x705004040702034120101030080101014081f040141201010300806,
    0x406024020203810020202810160f028380c08118280c09008081a04,
    0x70780404110202c1001010ec0807160141201010300806050040407,
    0x8068200202008080e0402854020203810020202810160a028240c08,
    0x10101c08050701412070500404060202c1e01010040407020141205,
    0xa090380e08008082204038200202008081a04028240a080c0200202,
    0xc0780404070200404010102c08010101408110a0141406040902806,
    0x8008083004058280202058101608028280202038100c09008080e04,
    0x702014120507030100608018200c05074120b0401c38010104c0811,
    0x80583c020203010220a028240202060100c0e028241a08008080202,
    0x12020445a050500404070201814010102c080c048040407020301405,
    0x9008081604030540202038100202028100e0a028280c1a1183c0202,
    0x101018080b040141e0b0402c10010102c080c0a00404010101c0805,
    0x40283c0a0e038200c10030201608038240202038100e09028201608,
    0x70200404050202c2a0101004040c020141c010101c0801010040407,
    0x4058200202008081804028240a0e058280c0e008080e04008080202,
    0x60803014070782c10180501c14130802c1013048643618040040417,
    0xa008081604030280202058101a09008080e04060240a1a060580e0e,
    0x101018080b04014120b040301006048a8100b07804040b0201c1405,
    0x4008080a04058280a09030201608030280202038100e09028400e08,
    0x7020040405020301005050040407020182a010101c0801010040407,
    0x1b060200202030100e0a028242e1a038200202088102208008080202,
    0x101044080d05004040c02004040101034080101004040b020141205,
    0xa008080e04030380a090c0201809008080e04098280a080683c0e09,
    0x10101408070400404060207c1e050802c120b0400404130201c2805,
    0x8028680202060100202028101808028240202038100c09008081804,
    0x7020040405020442805048181007050181401010340801010140807,
    0x40583c02020080822040283c02020c0100202008080e04028240202,
    0x130701c14060702c1207050301c010101c080d04814100d040040406,
    0x9058400e080080802020c0100202028101608008080c040683c0a0f,
    0x101004040d0200404050202c140504818100b04018120b1081c1407,
    0x14008080202038100a0902820160f030240202060101a14028200e0f,
    0x1104004040b0202c44010104808070a01412010101c0806070142007,
    0x4060200a0f088800e0a030241608038280202090100e0a008083c04,
    0x602044280504844100b0e00404010102c0801010140807160040406,
    0x14008081804030280a100583c2409008080e040e8240a09060800202,
    0x6070040407020301c050401c101d05018100c04004040b020337005,
    0x4008080202060100202028101a08008080c04038500a0e088680e08,
    0xb0203034050402c10070500404110201c12050482c140101004040b,
    0xe0583c0c0903080220a068280202038100e0f008083004060380202,
    0x101044080504814200b040181c06048901001010040407020141205,
    0xa008080e04068280a100382018090302018080382816080583c0202,
    0x10100404070200404050201c100101018080c078141e010101c0806,
    0x4028240a09058280202030101a0f008082204039900a0e008081804,
    0xb04014122b04034100605004040c020342a050481c100101004040b,
    0x8060200c09008080e04038240202038100e0e02868166a008080c04,
    0x10104408190481410070400404010102c080101004040b020141205,
    0xa028200e0f0303c0c26038200202008080e04028400a08088200c0a,
    0x608014120b1100404010101c08010101408240a0040401010300805,
    0x8028243009058200c100b820160f008081604038280a09008081604,
    0x70401414060702c1e060702c38110a01c120b0401c140101048080d,
    0x1a0583c0202098100e20028240202058100c0e008081604008080a04,
    0xb0201c2a0504804040c0200404010102c0805070141007040181206,
    0x9008080e04008080202038100a15028380e08030400c08058500202,
    0x605004040d0200404050201c1e0101018080c07804040b020941405,
    0xa060240c1c038200e09058242208008080202060100a09028203e08,
    0x70200404050202c100101004040c0201414010107c0806050141207,
    0x4060200202030100e1502828160e038200c0e008080e04060380202,
    0x10103008070a804040b02004040502044100101004040c020040405,
    0xe00808160403828020203810260f008081804090240a1a058200e09,
    0xd078040407020301c0101030080101014080b0a0141406040441406,
    0x4008080a04058800202030101a14028400202060100c09028400e22,
    0x707814140b0703010060482c200c1685c120b0401c140c05004040b,
    0x9059700202030100e14028382208058200c0a0c8801608008081604,
    0x101030080505004040b0200404050201c1405070040407020181205,
    0xa028700e080383c0c0905828320e058381a0a008083004058200202,
    0x70501812070400404010102c0805050141c1f04018120101030080d,
    0x8098240202088100202028101615028240202060100c0902840160a,
    0x70400404060203028050484c1007050181c010102c080c050141207,
    0x4058200202058100e27028240202038100202008080e04028240a08,
    0x10101c08061400404070200404010101c080101014080d050040406,
    0x902824160a008080c04058200202008080e04008080a04088200a09,
    0x1010140807050141c010102c08060481412110a00404010101c0805,
    0x4060b80a09038580202030101a08028403008060500c0e008081604,
    0xc020040405020342c010100404250201412050801c1006070040407,
    0x20058200c09008085204038280a080383c180e030681a08008080202,
    0x6020905a0505004041f0201866010101c0801010140807078141406,
    0x14028241808090380c1a038201a0e008081804008080a040583c0202,
    0xc050040407020301e050488c100101018080d078141c01010300806,
    0x40983c0a1b060200202030104a0f028280202060100c09008081604,
    0x70501450060483028060700404110201c12050401c101205004040d,
    0x92a8200202008082204028380202060100c27008081a04008080a04,
    0x10101c0805048141c0c078181e060d090100d0482c10070781c140b,
    0x2
  ]

private def witness (n : ℕ) : ℕ :=
  Nat.shiftRight
      (witnessWords.getD (n / 25) 0)
      (9 * (n % 25)) % 512

private def inputCheck (n : ℕ) : Bool :=
  if n < 2 ∨ 3000 < n then true
  else
    let k := witness n
    decide (0 < k ∧ k < n) &&
      factorCheck knownD (luc k + (n - k))

private theorem inputCheck_sound
    (n : ℕ)
    (hn : 1 < n)
    (hu : n ≤ 3000)
    (h : inputCheck n = true) :
    ∃ k : ℕ,
      0 < k ∧ k < n ∧
      Nat.Prime (luc k + (n - k)) := by
  have hnot : ¬ (n < 2 ∨ 3000 < n) := by
    omega
  rw [inputCheck, if_neg hnot] at h
  change
    (decide
      (0 < witness n ∧ witness n < n) &&
      factorCheck knownD
        (luc (witness n) + (n - witness n))) =
        true at h
  obtain ⟨hb, hp⟩ := band h
  have hk : 0 < witness n ∧ witness n < n :=
    of_decide_eq_true hb
  refine ⟨witness n, hk.1, hk.2, ?_⟩
  exact factorCheck_sound knownD knownD_ok _ hp

private def inputBlock (b : ℕ) : Bool :=
  (List.range 25).all
    (fun j => inputCheck (25 * b + j))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem blocksA
    (b : ℕ) (hb : b < 30) :
    inputBlock b = true := by
  interval_cases b <;> decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem blocksB
    (b : ℕ)
    (hl : 30 ≤ b)
    (hb : b < 60) :
    inputBlock b = true := by
  interval_cases b <;> decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem blocksC
    (b : ℕ)
    (hl : 60 ≤ b)
    (hb : b < 90) :
    inputBlock b = true := by
  interval_cases b <;> decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem blocksD
    (b : ℕ)
    (hl : 90 ≤ b)
    (hb : b ≤ 120) :
    inputBlock b = true := by
  interval_cases b <;> decide

private theorem blocks_ok
    (b : ℕ)
    (hb : b ≤ 120) :
    inputBlock b = true := by
  by_cases hA : b < 30
  · exact blocksA b hA
  · by_cases hB : b < 60
    · exact blocksB b (by omega) hB
    · by_cases hC : b < 90
      · exact blocksC b (by omega) hC
      · exact blocksD b (by omega) hb

private theorem finite_witness
    (n : ℕ)
    (hn : 1 < n)
    (hu : n ≤ 3000) :
    ∃ k : ℕ,
      0 < k ∧ k < n ∧
      Nat.Prime (luc k + (n - k)) := by
  have hb : n / 25 ≤ 120 := by omega
  have h := blocks_ok (n / 25) hb
  unfold inputBlock at h
  have hm : n % 25 ∈ List.range 25 :=
    List.mem_range.mpr (by omega)
  have hh :=
    List.all_eq_true.mp h (n % 25) hm
  have he : 25 * (n / 25) + n % 25 = n := by
    omega
  rw [he] at hh
  exact inputCheck_sound n hn hu hh

end A241844Finite

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a241844_R1.H1 := by
  intro n hn hu
  obtain ⟨k, hk, hkn, hp⟩ :=
    A241844Finite.finite_witness n hn hu
  have hL :
      OMA.S_oeis_a241844.L k =
        A241844Finite.luc k := by
    apply A241844Finite.luc_unique
      OMA.S_oeis_a241844.L
    · rfl
    · rfl
    · intro j
      first
      | rfl
      | exact Nat.add_comm _ _
      | simp [OMA.S_oeis_a241844.L, Nat.add_comm]
  have hpL :
      Nat.Prime
        (OMA.S_oeis_a241844.L k + (n - k)) := by
    rw [hL]
    exact hp
  classical
  unfold OMA.S_oeis_a241844.a
  have hf :
      {j : ℕ |
        0 < j ∧ j < n ∧
          Nat.Prime
            (OMA.S_oeis_a241844.L j + (n - j))}.Finite := by
    refine
      (Finset.finite_toSet (Finset.range n)).subset ?_
    intro j hj
    change
      0 < j ∧ j < n ∧
        Nat.Prime
          (OMA.S_oeis_a241844.L j + (n - j)) at hj
    exact Finset.mem_range.mpr hj.2.1
  apply (Set.ncard_pos hf).mpr
  exact ⟨k, hk, hkn, hpL⟩
