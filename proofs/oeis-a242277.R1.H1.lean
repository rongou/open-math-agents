import OMAReductions.R_oeis_a242277_R1

/-!
# Verification of OEIS A242277 for `1 < n ≤ 3000`

Proves `OMA.R_oeis_a242277_R1.H1`: for every `1 < n ≤ 3000`, there exist `k > 0` and
`g = ∑ i ∈ Finset.Icc 1 k, pr i < pr n` such that `orderOf ((g : ℕ) : ZMod (pr n)) = pr n - 1`.
We verify that the first 22 prime prefix sums suffice for all primes `pr 2 = 3` through
`pr 3000 = 27449` by scanning `[0, 27500)` in 55 blocks of 500 with a verified primality
checker and verified primitive-root order tester.
-/

namespace OEISA242277H1Proof

open OMA.S_oeis_a242277

private def noOddDivFrom (m d : ℕ) : ℕ → Bool
  | 0 => decide (m < d * d)
  | fuel + 1 =>
    if m < d * d then true
    else if m % d == 0 then false
    else noOddDivFrom m (d + 2) fuel

private def isPrimeBool (m : ℕ) : Bool :=
  if m < 2 then false
  else if m == 2 then true
  else if m % 2 == 0 then false
  else noOddDivFrom m 3 90

private lemma noOddDivFrom_true_imp {m d fuel : ℕ}
    (hodd : d % 2 = 1) (hd3 : 3 ≤ d)
    (hno : ∀ q, q.Prime → q < d → ¬ (q ∣ m))
    (hres : noOddDivFrom m d fuel = true) :
    ∀ q, q.Prime → q * q ≤ m → ¬ (q ∣ m) := by
  induction fuel generalizing d with
  | zero =>
    simp only [noOddDivFrom, decide_eq_true_eq] at hres
    intro q hq hqq hdvd
    by_cases hqd : q < d
    · exact hno q hq hqd hdvd
    · have hle : d ≤ q := Nat.le_of_not_lt hqd
      have : d * d ≤ q * q := Nat.mul_le_mul hle hle
      omega
  | succ fuel ih =>
    unfold noOddDivFrom at hres
    by_cases hlt : m < d * d
    · intro q hq hqq hdvd
      by_cases hqd : q < d
      · exact hno q hq hqd hdvd
      · have hle : d ≤ q := Nat.le_of_not_lt hqd
        have : d * d ≤ q * q := Nat.mul_le_mul hle hle
        omega
    · rw [if_neg hlt] at hres
      by_cases hdiv : m % d = 0
      · simp [hdiv] at hres
      · have hdivf : (m % d == 0) = false := by simp [hdiv]
        rw [hdivf] at hres
        simp only [Bool.false_eq_true, ↓reduceIte] at hres
        apply ih (by omega) (by omega) _ hres
        intro q hq hqlt hdvd
        by_cases hqd : q < d
        · exact hno q hq hqd hdvd
        · have hqge : d ≤ q := Nat.le_of_not_lt hqd
          have hqeq : q = d ∨ q = d + 1 := by omega
          rcases hqeq with rfl | rfl
          · exact hdiv (Nat.mod_eq_zero_of_dvd hdvd)
          · have h2dvd : 2 ∣ d + 1 := ⟨(d + 1) / 2, by omega⟩
            have hq2 : d + 1 = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2dvd).symm
            omega

private lemma noOddDivFrom_of_prime {m d fuel : ℕ}
    (hp : m.Prime) (hd3 : 3 ≤ d) (hbound : m < (d + 2 * fuel) * (d + 2 * fuel)) :
    noOddDivFrom m d fuel = true := by
  induction fuel generalizing d with
  | zero =>
    simp only [mul_zero, add_zero] at hbound
    simp [noOddDivFrom, hbound]
  | succ fuel ih =>
    unfold noOddDivFrom
    by_cases hlt : m < d * d
    · simp [hlt]
    · rw [if_neg hlt]
      have hndvd : ¬ (d ∣ m) := by
        intro hdvd
        rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
        · omega
        · subst hself
          have : d < d * d := by nlinarith
          omega
      have hmod : (m % d == 0) = false := by
        simp only [beq_eq_false_iff_ne]
        exact fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
      rw [hmod]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply ih (by omega)
      have heq : d + 2 + 2 * fuel = d + 2 * (fuel + 1) := by omega
      rw [heq]
      exact hbound

private lemma isPrimeBool_iff (m : ℕ) (hm : m ≤ 28000) :
    isPrimeBool m = true ↔ m.Prime := by
  unfold isPrimeBool
  constructor
  · intro h
    by_cases h1 : m < 2
    · simp [h1] at h
    · rw [if_neg h1] at h
      by_cases h2 : m = 2
      · subst h2; exact Nat.prime_two
      · have h2f : (m == 2) = false := by simp [h2]
        rw [h2f] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        by_cases h3 : m % 2 = 0
        · simp [h3] at h
        · have h3f : (m % 2 == 0) = false := by simp [h3]
          rw [h3f] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          have hno : ∀ q, q.Prime → q < 3 → ¬ (q ∣ m) := by
            intro q hq hq3 hdvd
            have hq2 : q = 2 := by have := hq.two_le; omega
            subst hq2
            exact h3 (Nat.mod_eq_zero_of_dvd hdvd)
          have hnodiv := noOddDivFrom_true_imp (by decide) le_rfl hno h
          have hm1 : m ≠ 1 := by omega
          by_contra hnp
          have hmf := Nat.minFac_prime hm1
          have hle : m.minFac * m.minFac ≤ m := by
            have := Nat.minFac_sq_le_self (by omega) hnp
            simpa [sq] using this
          exact hnodiv m.minFac hmf hle (Nat.minFac_dvd m)
  · intro hp
    have hm2 : 2 ≤ m := hp.two_le
    rw [if_neg (by omega)]
    by_cases heq2 : m = 2
    · simp [heq2]
    · rw [if_neg (by simpa using heq2)]
      have hodd : ¬ (m % 2 = 0) := by
        intro h0
        have h2d : 2 ∣ m := Nat.dvd_of_mod_eq_zero h0
        exact heq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2d).symm
      rw [if_neg (by simpa using hodd)]
      exact noOddDivFrom_of_prime hp le_rfl (by omega)

private def powModGo (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then (acc * b) % m else acc
      powModGo m fuel ((b * b) % m) (e / 2) acc'

private def powMod (a e m : ℕ) : ℕ :=
  powModGo m 20 (a % m) e (1 % m)

private lemma powModGo_spec (m : ℕ) :
    ∀ fuel b e acc, acc % m = acc → e < 2 ^ fuel →
      powModGo m fuel b e acc = (acc * b ^ e) % m
  | 0, b, e, acc, hacc, he => by
    have he0 : e = 0 := by simpa using he
    subst he0
    simp [powModGo, hacc]
  | fuel + 1, b, e, acc, hacc, he => by
    unfold powModGo
    by_cases he0 : e = 0
    · subst he0
      simp [hacc]
    · rw [if_neg (by simpa using he0)]
      have hdiv_lt : e / 2 < 2 ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by decide)]
        simpa [pow_succ] using he
      by_cases hodd : e % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte]
        rw [powModGo_spec m fuel ((b * b) % m) (e / 2) ((acc * b) % m) (Nat.mod_mod _ _) hdiv_lt]
        rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        have heq : acc * b * (b * b) ^ (e / 2) = acc * b ^ e := by
          have : b * b = b ^ 2 := by ring
          rw [this, ← pow_mul, mul_assoc, ← pow_succ']
          congr 2
          omega
        rw [heq]
      · have hev : e % 2 = 0 := by omega
        have hfalse : (e % 2 == 1) = false := by simp [hev]
        rw [hfalse]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [powModGo_spec m fuel ((b * b) % m) (e / 2) acc hacc hdiv_lt]
        rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        have heq : acc * (b * b) ^ (e / 2) = acc * b ^ e := by
          have : b * b = b ^ 2 := by ring
          rw [this, ← pow_mul]
          congr 2
          omega
        rw [heq]

private lemma powMod_spec (a e m : ℕ) (he : e < 2 ^ 20) :
    powMod a e m = a ^ e % m := by
  unfold powMod
  rw [powModGo_spec m 20 (a % m) e (1 % m) (Nat.mod_mod _ _) he]
  rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, one_mul]

private def divOut (n d : ℕ) : ℕ → ℕ
  | 0 => n
  | fuel + 1 => if n % d == 0 then divOut (n / d) d fuel else n

private lemma divOut_pos {n d fuel : ℕ} (hn : 0 < n) (hd : 2 ≤ d) :
    0 < divOut n d fuel := by
  induction fuel generalizing n with
  | zero => exact hn
  | succ fuel ih =>
    unfold divOut
    split_ifs with h
    · apply ih
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using h)
      exact Nat.div_pos (Nat.le_of_dvd hn hdvd) (by omega)
    · exact hn

private lemma divOut_dvd {n d fuel : ℕ} : divOut n d fuel ∣ n := by
  induction fuel generalizing n with
  | zero => exact dvd_refl n
  | succ fuel ih =>
    unfold divOut
    split_ifs with h
    · have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using h)
      exact dvd_trans ih (Nat.div_dvd_of_dvd hdvd)
    · exact dvd_refl n

private lemma divOut_not_dvd {n d fuel : ℕ} (hn : 0 < n) (hd : 2 ≤ d) (hbound : n < 2 ^ fuel) :
    ¬ (d ∣ divOut n d fuel) := by
  induction fuel generalizing n with
  | zero => simp at hbound; omega
  | succ fuel ih =>
    unfold divOut
    split_ifs with h
    · have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using h)
      have hpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdvd) (by omega)
      have hlt : n / d < 2 ^ fuel := by
        have h1 : n / d ≤ n / 2 := Nat.div_le_div_left hd (by decide)
        have h2 : n / 2 < 2 ^ fuel := by
          rw [Nat.div_lt_iff_lt_mul (by decide)]
          simpa [pow_succ] using hbound
        omega
      exact ih hpos hlt
    · intro hdvd
      have : n % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
      simp [this] at h

private lemma divOut_prime_dvd {n d q fuel : ℕ} (hd : d.Prime) (hq : q.Prime) (hne : q ≠ d)
    (hdiv : q ∣ n) : q ∣ divOut n d fuel := by
  induction fuel generalizing n with
  | zero => exact hdiv
  | succ fuel ih =>
    unfold divOut
    split_ifs with h
    · have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using h)
      have hmul : q ∣ d * (n / d) := by rwa [Nat.mul_div_cancel' hdvd]
      rcases hq.dvd_mul.mp hmul with hqd | hqnd
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hd).mp hqd) hne
      · exact ih hqnd
    · exact hdiv

private def checkPrimRootOdd (p g : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, rem, d =>
    if rem ≤ 1 then true
    else if rem < d * d then
      powMod g ((p - 1) / rem) p != 1
    else if rem % d == 0 then
      (powMod g ((p - 1) / d) p != 1) && checkPrimRootOdd p g fuel (divOut rem d 20) (d + 2)
    else
      checkPrimRootOdd p g fuel rem (d + 2)

private def checkPrimRoot (p g : ℕ) : Bool :=
  let rem0 := p - 1
  if rem0 % 2 == 0 then
    (powMod g (rem0 / 2) p != 1) && checkPrimRootOdd p g 90 (divOut rem0 2 20) 3
  else
    checkPrimRootOdd p g 90 rem0 3

private lemma checkPrimRootOdd_sound {p g fuel rem d : ℕ}
    (_hp : 2 ≤ p) (hrem_pos : 0 < rem) (hrem_lt : rem < 2 ^ 20)
    (hodd : d % 2 = 1) (hd3 : 3 ≤ d)
    (hmin : ∀ q, q.Prime → q ∣ rem → d ≤ q)
    (hchk : checkPrimRootOdd p g fuel rem d = true) :
    ∀ q, q.Prime → q ∣ rem → powMod g ((p - 1) / q) p ≠ 1 := by
  induction fuel generalizing rem d with
  | zero => simp [checkPrimRootOdd] at hchk
  | succ fuel ih =>
    unfold checkPrimRootOdd at hchk
    split_ifs at hchk with h1 h2 h3
    · intro q hq hdvd
      have := Nat.le_of_dvd hrem_pos hdvd
      have := hq.two_le
      omega
    · have hrem_prime : rem.Prime := by
        by_contra hnp
        have hmf := Nat.minFac_prime (by omega : rem ≠ 1)
        have hge : d ≤ rem.minFac := hmin _ hmf (Nat.minFac_dvd rem)
        have hsq : rem.minFac * rem.minFac ≤ rem := by
          have := Nat.minFac_sq_le_self (by omega) hnp
          simpa [sq] using this
        have : d * d ≤ rem.minFac * rem.minFac := Nat.mul_le_mul hge hge
        omega
      intro q hq hdvd
      have hqr : q = rem := (Nat.prime_dvd_prime_iff_eq hq hrem_prime).mp hdvd
      subst hqr
      simpa using hchk
    · simp only [Bool.and_eq_true, bne_iff_ne] at hchk
      rcases hchk with ⟨hd_ok, hrest⟩
      have hd_dvd : d ∣ rem := Nat.dvd_of_mod_eq_zero (by simpa using h3)
      have hd_prime : d.Prime := by
        have hmf := Nat.minFac_prime (by omega : d ≠ 1)
        have hge : d ≤ d.minFac := hmin _ hmf (dvd_trans (Nat.minFac_dvd d) hd_dvd)
        have hle : d.minFac ≤ d := Nat.minFac_le (by omega)
        have heq : d.minFac = d := le_antisymm hle hge
        rwa [← heq]
      have hpos' : 0 < divOut rem d 20 := divOut_pos hrem_pos (by omega)
      have hlt' : divOut rem d 20 < 2 ^ 20 :=
        lt_of_le_of_lt (Nat.le_of_dvd hrem_pos divOut_dvd) hrem_lt
      have hmin' : ∀ q, q.Prime → q ∣ divOut rem d 20 → d + 2 ≤ q := by
        intro q hq hqd
        have hqr : q ∣ rem := dvd_trans hqd divOut_dvd
        have hge : d ≤ q := hmin q hq hqr
        have hne : q ≠ d := by
          rintro rfl
          exact divOut_not_dvd hrem_pos (by omega) hrem_lt hqd
        have hne1 : q ≠ d + 1 := by
          rintro rfl
          have h2d : 2 ∣ d + 1 := ⟨(d + 1) / 2, by omega⟩
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2d
          omega
        omega
      intro q hq hqr
      by_cases hqd : q = d
      · subst hqd; exact hd_ok
      · exact ih hpos' hlt' (by omega) (by omega) hmin' hrest q hq
          (divOut_prime_dvd hd_prime hq hqd hqr)
    · have hmin' : ∀ q, q.Prime → q ∣ rem → d + 2 ≤ q := by
        intro q hq hqr
        have hge : d ≤ q := hmin q hq hqr
        have hne : q ≠ d := by
          rintro rfl
          have : rem % q = 0 := Nat.mod_eq_zero_of_dvd hqr
          simp [this] at h3
        have hne1 : q ≠ d + 1 := by
          rintro rfl
          have h2d : 2 ∣ d + 1 := ⟨(d + 1) / 2, by omega⟩
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2d
          omega
        omega
      exact ih hrem_pos hrem_lt (by omega) (by omega) hmin' hchk

private lemma checkPrimRoot_sound {p g : ℕ}
    (hp : 2 ≤ p) (hp_le : p ≤ 28000) (hchk : checkPrimRoot p g = true) :
    ∀ q, q.Prime → q ∣ p - 1 → powMod g ((p - 1) / q) p ≠ 1 := by
  unfold checkPrimRoot at hchk
  dsimp only at hchk
  by_cases h2 : (p - 1) % 2 = 0
  · simp only [h2, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at hchk
    rcases hchk with ⟨h2ok, hrest⟩
    have hpos' : 0 < divOut (p - 1) 2 20 := divOut_pos (by omega) le_rfl
    have hlt' : divOut (p - 1) 2 20 < 2 ^ 20 :=
      lt_of_le_of_lt (Nat.le_of_dvd (by omega) divOut_dvd) (by omega)
    have hmin' : ∀ q, q.Prime → q ∣ divOut (p - 1) 2 20 → 3 ≤ q := by
      intro q hq hqd
      have hne2 : q ≠ 2 := by
        rintro rfl
        exact divOut_not_dvd (by omega) le_rfl (by omega) hqd
      have := hq.two_le
      omega
    intro q hq hqp
    by_cases hq2 : q = 2
    · subst hq2; exact h2ok
    · exact checkPrimRootOdd_sound hp hpos' hlt' (by decide) le_rfl hmin' hrest q hq
        (divOut_prime_dvd Nat.prime_two hq hq2 hqp)
  · have h2f : ((p - 1) % 2 == 0) = false := by
      simp only [beq_eq_false_iff_ne]; exact h2
    rw [h2f] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hmin : ∀ q, q.Prime → q ∣ p - 1 → 3 ≤ q := by
      intro q hq hqp
      have hne2 : q ≠ 2 := by
        rintro rfl
        exact h2 (Nat.mod_eq_zero_of_dvd hqp)
      have := hq.two_le
      omega
    exact checkPrimRootOdd_sound hp (by omega) (by omega) (by decide) le_rfl hmin hchk

private lemma orderOf_eq_of_checkPrimRoot {p g : ℕ}
    (hp : p.Prime) (hp_le : p ≤ 28000) (hg_pos : 0 < g) (hg_lt : g < p)
    (hchk : checkPrimRoot p g = true) :
    orderOf ((g : ℕ) : ZMod p) = p - 1 := by
  have h2p : 2 ≤ p := hp.two_le
  have hall : ∀ q, q.Prime → q ∣ p - 1 → powMod g ((p - 1) / q) p ≠ 1 :=
    checkPrimRoot_sound h2p hp_le hchk
  have : Fact p.Prime := ⟨hp⟩
  have hg0 : ((g : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ g := (ZMod.natCast_eq_zero_iff g p).mp h0
    have := Nat.le_of_dvd hg_pos hdvd
    omega
  have hfermat : ((g : ℕ) : ZMod p) ^ (p - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one hg0
  have hdvd : orderOf ((g : ℕ) : ZMod p) ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one hfermat
  set d := orderOf ((g : ℕ) : ZMod p)
  have hd_le : d ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun h0 => by
    rw [h0] at hdvd; have := zero_dvd_iff.mp hdvd; omega)
  by_contra hne
  have hd_lt : d < p - 1 := lt_of_le_of_ne hd_le hne
  rcases hdvd with ⟨r, hr⟩
  have hr2 : 2 ≤ r := by nlinarith
  set q := r.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqr : q ∣ r := Nat.minFac_dvd r
  have hqp : q ∣ p - 1 := by rw [hr]; exact dvd_mul_of_dvd_right hqr d
  have hd_div : d ∣ (p - 1) / q := by
    rcases hqr with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hmul : (p - 1) = (d * t) * q := by rw [hr, ht]; ring
    rw [hmul, Nat.mul_div_cancel _ hq.pos]
  have hpow1 : ((g : ℕ) : ZMod p) ^ ((p - 1) / q) = 1 := by
    rcases hd_div with ⟨s, hs⟩
    rw [hs, pow_mul, pow_orderOf_eq_one, one_pow]
  have he_lt : (p - 1) / q < 2 ^ 20 := by
    have : (p - 1) / q ≤ p - 1 := Nat.div_le_self _ _
    omega
  have hmod1 : powMod g ((p - 1) / q) p = 1 := by
    rw [powMod_spec g ((p - 1) / q) p he_lt]
    have hcast : ((g ^ ((p - 1) / q) % p : ℕ) : ZMod p) = (1 : ZMod p) := by
      rw [ZMod.natCast_mod, Nat.cast_pow, hpow1]
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos), ZMod.val_one] at hval
    exact hval
  exact hall q hq hqp hmod1

private def primSums : List (ℕ × ℕ) :=
  [(1, 2), (2, 5), (3, 10), (4, 17), (5, 28), (6, 41), (7, 58), (8, 77), (9, 100), (10, 129),
   (11, 160), (12, 197), (13, 238), (14, 281), (15, 328), (16, 381), (17, 440), (18, 501),
   (19, 568), (20, 639), (21, 712), (22, 791)]

private def checkSumsGo : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, _, _, _, rem => rem.isEmpty
  | fuel + 1, m, cnt, sum, rem =>
    if isPrimeBool m then
      match rem with
      | [] => true
      | (k, g) :: rest =>
        (k == cnt + 1) && (g == sum + m) && checkSumsGo fuel (m + 1) (cnt + 1) (sum + m) rest
    else
      checkSumsGo fuel (m + 1) cnt sum rem

private lemma checkSumsGo_sound :
    ∀ fuel m cnt sum rem,
      m + fuel ≤ 28000 →
      cnt = Nat.count Nat.Prime m →
      sum = ∑ i ∈ Finset.Icc 1 cnt, pr i →
      checkSumsGo fuel m cnt sum rem = true →
      ∀ x ∈ rem, 0 < x.1 ∧ x.2 = ∑ i ∈ Finset.Icc 1 x.1, pr i
  | 0, _, _, _, rem, _, _, _, hchk => by
    cases rem with
    | nil => intro _ hx; exact False.elim (List.not_mem_nil hx)
    | cons _ _ => simp [checkSumsGo] at hchk
  | fuel + 1, m, cnt, sum, rem, hle, hcnt, hsum, hchk => by
    unfold checkSumsGo at hchk
    by_cases hp : isPrimeBool m = true
    · rw [if_pos hp] at hchk
      have hmp : m.Prime := (isPrimeBool_iff m (by omega)).mp hp
      have hcnt' : cnt + 1 = Nat.count Nat.Prime (m + 1) := by
        rw [Nat.count_succ, if_pos hmp, hcnt]
      have hpr : pr (cnt + 1) = m := by
        unfold pr
        simp only [Nat.add_sub_cancel]
        rw [hcnt]
        exact Nat.nth_count hmp
      have hsum' : sum + m = ∑ i ∈ Finset.Icc 1 (cnt + 1), pr i := by
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ cnt + 1), hsum, hpr]
      cases rem with
      | nil => intro _ hx; exact False.elim (List.not_mem_nil hx)
      | cons hd tl =>
        rcases hd with ⟨k, g⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hchk
        rcases hchk with ⟨⟨hk, hg⟩, hrest⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxtl
        · exact ⟨by omega, by rw [hk, hg, hsum']⟩
        · exact checkSumsGo_sound fuel (m + 1) (cnt + 1) (sum + m) tl
            (by omega) hcnt' hsum' hrest x hxtl
    · have hpf : isPrimeBool m = false := Bool.eq_false_iff.mpr hp
      rw [hpf] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      have hnp : ¬ m.Prime := fun h => hp ((isPrimeBool_iff m (by omega)).mpr h)
      have hcnt' : cnt = Nat.count Nat.Prime (m + 1) := by
        rw [Nat.count_succ, if_neg hnp, add_zero, hcnt]
      exact checkSumsGo_sound fuel (m + 1) cnt sum rem (by omega) hcnt' hsum hchk

private lemma checkSums_ok : checkSumsGo 85 0 0 0 primSums = true := by decide

private lemma primSums_spec :
    ∀ x ∈ primSums, 0 < x.1 ∧ x.2 = ∑ i ∈ Finset.Icc 1 x.1, pr i :=
  checkSumsGo_sound 85 0 0 0 primSums (by decide) (by simp) (by simp) checkSums_ok

private def hasPrimRootSum (m : ℕ) : Bool :=
  primSums.any (fun x => decide (x.2 < m) && checkPrimRoot m x.2)

private def runBlock (m : ℕ) : ℕ → ℕ → Bool × ℕ
  | 0, cnt => (true, cnt)
  | len + 1, cnt =>
    if isPrimeBool m then
      let ok := if cnt == 0 || 3000 ≤ cnt then true else hasPrimRootSum m
      let res := runBlock (m + 1) len (cnt + 1)
      (ok && res.1, res.2)
    else
      runBlock (m + 1) len cnt

private lemma runBlock_add (m len1 len2 cnt : ℕ) :
    let r1 := runBlock m len1 cnt
    let r2 := runBlock (m + len1) len2 r1.2
    runBlock m (len1 + len2) cnt = (r1.1 && r2.1, r2.2) := by
  induction len1 generalizing m cnt with
  | zero =>
    simp [runBlock]
  | succ len1 ih =>
    dsimp only
    have hadd : len1 + 1 + len2 = (len1 + len2) + 1 := by omega
    rw [hadd]
    have hstep1 : runBlock m ((len1 + len2) + 1) cnt =
        if isPrimeBool m then
          let ok := if cnt == 0 || 3000 ≤ cnt then true else hasPrimRootSum m
          let res := runBlock (m + 1) (len1 + len2) (cnt + 1)
          (ok && res.1, res.2)
        else runBlock (m + 1) (len1 + len2) cnt := rfl
    have hstep2 : runBlock m (len1 + 1) cnt =
        if isPrimeBool m then
          let ok := if cnt == 0 || 3000 ≤ cnt then true else hasPrimRootSum m
          let res := runBlock (m + 1) len1 (cnt + 1)
          (ok && res.1, res.2)
        else runBlock (m + 1) len1 cnt := rfl
    rw [hstep1, hstep2]
    have hpos : m + (len1 + 1) = m + 1 + len1 := by omega
    by_cases hp : isPrimeBool m = true
    · rw [if_pos hp, if_pos hp]
      have h1 := ih (m + 1) (cnt + 1)
      dsimp only at h1 ⊢
      rw [h1, hpos, Bool.and_assoc]
    · have hpf : isPrimeBool m = false := Bool.eq_false_iff.mpr hp
      rw [hpf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 := ih (m + 1) cnt
      dsimp only at h1 ⊢
      rw [h1, hpos]

private lemma runBlock_sound :
    ∀ len m cnt,
      m + len ≤ 28000 →
      cnt = Nat.count Nat.Prime m →
      (runBlock m len cnt).1 = true →
      (runBlock m len cnt).2 = Nat.count Nat.Prime (m + len) ∧
      ∀ p, m ≤ p → p < m + len → p.Prime →
        1 ≤ Nat.count Nat.Prime p → Nat.count Nat.Prime p < 3000 →
        hasPrimRootSum p = true
  | 0, m, cnt, _, hcnt, _ => by
    refine ⟨by simpa [runBlock] using hcnt, ?_⟩
    intro p h1 h2; omega
  | len + 1, m, cnt, hle, hcnt, hok => by
    unfold runBlock at hok ⊢
    by_cases hp : isPrimeBool m = true
    · rw [if_pos hp] at hok ⊢
      have hmp : m.Prime := (isPrimeBool_iff m (by omega)).mp hp
      have hcnt' : cnt + 1 = Nat.count Nat.Prime (m + 1) := by
        rw [Nat.count_succ, if_pos hmp, hcnt]
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hcur, hrest⟩
      have hih := runBlock_sound len (m + 1) (cnt + 1) (by omega) hcnt' hrest
      refine ⟨?_, ?_⟩
      · simpa [show m + 1 + len = m + (len + 1) by omega] using hih.1
      · intro p hp1 hp2 hpp hpc1 hpc2
        by_cases hpm : p = m
        · subst hpm
          rw [← hcnt] at hpc1 hpc2
          have hcond : (cnt == 0 || decide (3000 ≤ cnt)) = false := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
            exact ⟨by omega, by omega⟩
          rw [hcond] at hcur
          simpa using hcur
        · exact hih.2 p (by omega) (by omega) hpp hpc1 hpc2
    · have hpf : isPrimeBool m = false := Bool.eq_false_iff.mpr hp
      rw [hpf] at hok ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have hnp : ¬ m.Prime := fun h => hp ((isPrimeBool_iff m (by omega)).mpr h)
      have hcnt' : cnt = Nat.count Nat.Prime (m + 1) := by
        rw [Nat.count_succ, if_neg hnp, add_zero, hcnt]
      have hih := runBlock_sound len (m + 1) cnt (by omega) hcnt' hok
      refine ⟨?_, ?_⟩
      · simpa [show m + 1 + len = m + (len + 1) by omega] using hih.1
      · intro p hp1 hp2 hpp hpc1 hpc2
        have hne : p ≠ m := fun h => hnp (h ▸ hpp)
        exact hih.2 p (by omega) (by omega) hpp hpc1 hpc2

private def runPow2 : ℕ → ℕ → ℕ → Bool × ℕ
  | 0, m, cnt => runBlock m 1 cnt
  | k + 1, m, cnt =>
    let r1 := runPow2 k m cnt
    let r2 := runPow2 k (m + 2 ^ k) r1.2
    (r1.1 && r2.1, r2.2)

private lemma runPow2_eq : ∀ k m cnt, runPow2 k m cnt = runBlock m (2 ^ k) cnt
  | 0, m, cnt => rfl
  | k + 1, m, cnt => by
    change (let r1 := runPow2 k m cnt; let r2 := runPow2 k (m + 2 ^ k) r1.2;
      (r1.1 && r2.1, r2.2)) = runBlock m (2 ^ (k + 1)) cnt
    dsimp only
    rw [runPow2_eq k m cnt, runPow2_eq k (m + 2 ^ k)]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by omega
    rw [hpow]
    exact (runBlock_add m (2 ^ k) (2 ^ k) cnt).symm

private lemma runBlock_of_512 {m c0 c1 : ℕ} (h : runPow2 9 m c0 = (true, c1)) :
    runBlock m 512 c0 = (true, c1) := by
  simpa [runPow2_eq] using h

private lemma runBlock_chain {m len1 len2 c0 c1 c2 : ℕ}
    (h1 : runBlock m len1 c0 = (true, c1))
    (h2 : runBlock (m + len1) len2 c1 = (true, c2)) :
    runBlock m (len1 + len2) c0 = (true, c2) := by
  have h := runBlock_add m len1 len2 c0
  dsimp only at h
  rw [h, h1]
  simpa using h2

private lemma chunk_00 : runBlock 0 512 0 = (true, 97) := runBlock_of_512 (by decide)
private lemma chunk_01 : runBlock 512 512 97 = (true, 172) := runBlock_of_512 (by decide)
private lemma chunk_02 : runBlock 1024 512 172 = (true, 242) := runBlock_of_512 (by decide)
private lemma chunk_03 : runBlock 1536 512 242 = (true, 309) := runBlock_of_512 (by decide)
private lemma chunk_04 : runBlock 2048 512 309 = (true, 375) := runBlock_of_512 (by decide)
private lemma chunk_05 : runBlock 2560 512 375 = (true, 439) := runBlock_of_512 (by decide)
private lemma chunk_06 : runBlock 3072 512 439 = (true, 502) := runBlock_of_512 (by decide)
private lemma chunk_07 : runBlock 3584 512 502 = (true, 564) := runBlock_of_512 (by decide)
private lemma chunk_08 : runBlock 4096 512 564 = (true, 623) := runBlock_of_512 (by decide)
private lemma chunk_09 : runBlock 4608 512 623 = (true, 685) := runBlock_of_512 (by decide)
private lemma chunk_10 : runBlock 5120 512 685 = (true, 739) := runBlock_of_512 (by decide)
private lemma chunk_11 : runBlock 5632 512 739 = (true, 801) := runBlock_of_512 (by decide)
private lemma chunk_12 : runBlock 6144 512 801 = (true, 857) := runBlock_of_512 (by decide)
private lemma chunk_13 : runBlock 6656 512 857 = (true, 916) := runBlock_of_512 (by decide)
private lemma chunk_14 : runBlock 7168 512 916 = (true, 973) := runBlock_of_512 (by decide)
private lemma chunk_15 : runBlock 7680 512 973 = (true, 1028) := runBlock_of_512 (by decide)
private lemma chunk_16 : runBlock 8192 512 1028 = (true, 1084) := runBlock_of_512 (by decide)
private lemma chunk_17 : runBlock 8704 512 1084 = (true, 1142) := runBlock_of_512 (by decide)
private lemma chunk_18 : runBlock 9216 512 1142 = (true, 1199) := runBlock_of_512 (by decide)
private lemma chunk_19 : runBlock 9728 512 1199 = (true, 1254) := runBlock_of_512 (by decide)
private lemma chunk_20 : runBlock 10240 512 1254 = (true, 1310) := runBlock_of_512 (by decide)
private lemma chunk_21 : runBlock 10752 512 1310 = (true, 1362) := runBlock_of_512 (by decide)
private lemma chunk_22 : runBlock 11264 512 1362 = (true, 1409) := runBlock_of_512 (by decide)
private lemma chunk_23 : runBlock 11776 512 1409 = (true, 1469) := runBlock_of_512 (by decide)
private lemma chunk_24 : runBlock 12288 512 1469 = (true, 1526) := runBlock_of_512 (by decide)
private lemma chunk_25 : runBlock 12800 512 1526 = (true, 1580) := runBlock_of_512 (by decide)
private lemma chunk_26 : runBlock 13312 512 1580 = (true, 1633) := runBlock_of_512 (by decide)
private lemma chunk_27 : runBlock 13824 512 1633 = (true, 1681) := runBlock_of_512 (by decide)
private lemma chunk_28 : runBlock 14336 512 1681 = (true, 1739) := runBlock_of_512 (by decide)
private lemma chunk_29 : runBlock 14848 512 1739 = (true, 1794) := runBlock_of_512 (by decide)
private lemma chunk_30 : runBlock 15360 512 1794 = (true, 1848) := runBlock_of_512 (by decide)
private lemma chunk_31 : runBlock 15872 512 1848 = (true, 1900) := runBlock_of_512 (by decide)
private lemma chunk_32 : runBlock 16384 512 1900 = (true, 1948) := runBlock_of_512 (by decide)
private lemma chunk_33 : runBlock 16896 512 1948 = (true, 2002) := runBlock_of_512 (by decide)
private lemma chunk_34 : runBlock 17408 512 2002 = (true, 2053) := runBlock_of_512 (by decide)
private lemma chunk_35 : runBlock 17920 512 2053 = (true, 2110) := runBlock_of_512 (by decide)
private lemma chunk_36 : runBlock 18432 512 2110 = (true, 2154) := runBlock_of_512 (by decide)
private lemma chunk_37 : runBlock 18944 512 2154 = (true, 2205) := runBlock_of_512 (by decide)
private lemma chunk_38 : runBlock 19456 512 2205 = (true, 2257) := runBlock_of_512 (by decide)
private lemma chunk_39 : runBlock 19968 512 2257 = (true, 2312) := runBlock_of_512 (by decide)
private lemma chunk_40 : runBlock 20480 512 2312 = (true, 2360) := runBlock_of_512 (by decide)
private lemma chunk_41 : runBlock 20992 512 2360 = (true, 2413) := runBlock_of_512 (by decide)
private lemma chunk_42 : runBlock 21504 512 2413 = (true, 2466) := runBlock_of_512 (by decide)
private lemma chunk_43 : runBlock 22016 512 2466 = (true, 2517) := runBlock_of_512 (by decide)
private lemma chunk_44 : runBlock 22528 512 2517 = (true, 2571) := runBlock_of_512 (by decide)
private lemma chunk_45 : runBlock 23040 512 2571 = (true, 2618) := runBlock_of_512 (by decide)
private lemma chunk_46 : runBlock 23552 512 2618 = (true, 2676) := runBlock_of_512 (by decide)
private lemma chunk_47 : runBlock 24064 512 2676 = (true, 2725) := runBlock_of_512 (by decide)
private lemma chunk_48 : runBlock 24576 512 2725 = (true, 2769) := runBlock_of_512 (by decide)
private lemma chunk_49 : runBlock 25088 512 2769 = (true, 2818) := runBlock_of_512 (by decide)
private lemma chunk_50 : runBlock 25600 512 2818 = (true, 2870) := runBlock_of_512 (by decide)
private lemma chunk_51 : runBlock 26112 512 2870 = (true, 2918) := runBlock_of_512 (by decide)
private lemma chunk_52 : runBlock 26624 512 2918 = (true, 2975) := runBlock_of_512 (by decide)
private lemma chunk_53 : runBlock 27136 512 2975 = (true, 3016) := runBlock_of_512 (by decide)

private lemma runAll_27648 : runBlock 0 27648 0 = (true, 3016) := by
  have h := runBlock_chain chunk_00 chunk_01
  have h := runBlock_chain h chunk_02
  have h := runBlock_chain h chunk_03
  have h := runBlock_chain h chunk_04
  have h := runBlock_chain h chunk_05
  have h := runBlock_chain h chunk_06
  have h := runBlock_chain h chunk_07
  have h := runBlock_chain h chunk_08
  have h := runBlock_chain h chunk_09
  have h := runBlock_chain h chunk_10
  have h := runBlock_chain h chunk_11
  have h := runBlock_chain h chunk_12
  have h := runBlock_chain h chunk_13
  have h := runBlock_chain h chunk_14
  have h := runBlock_chain h chunk_15
  have h := runBlock_chain h chunk_16
  have h := runBlock_chain h chunk_17
  have h := runBlock_chain h chunk_18
  have h := runBlock_chain h chunk_19
  have h := runBlock_chain h chunk_20
  have h := runBlock_chain h chunk_21
  have h := runBlock_chain h chunk_22
  have h := runBlock_chain h chunk_23
  have h := runBlock_chain h chunk_24
  have h := runBlock_chain h chunk_25
  have h := runBlock_chain h chunk_26
  have h := runBlock_chain h chunk_27
  have h := runBlock_chain h chunk_28
  have h := runBlock_chain h chunk_29
  have h := runBlock_chain h chunk_30
  have h := runBlock_chain h chunk_31
  have h := runBlock_chain h chunk_32
  have h := runBlock_chain h chunk_33
  have h := runBlock_chain h chunk_34
  have h := runBlock_chain h chunk_35
  have h := runBlock_chain h chunk_36
  have h := runBlock_chain h chunk_37
  have h := runBlock_chain h chunk_38
  have h := runBlock_chain h chunk_39
  have h := runBlock_chain h chunk_40
  have h := runBlock_chain h chunk_41
  have h := runBlock_chain h chunk_42
  have h := runBlock_chain h chunk_43
  have h := runBlock_chain h chunk_44
  have h := runBlock_chain h chunk_45
  have h := runBlock_chain h chunk_46
  have h := runBlock_chain h chunk_47
  have h := runBlock_chain h chunk_48
  have h := runBlock_chain h chunk_49
  have h := runBlock_chain h chunk_50
  have h := runBlock_chain h chunk_51
  have h := runBlock_chain h chunk_52
  have h := runBlock_chain h chunk_53
  exact h

private lemma primSums_pos : ∀ x ∈ primSums, 0 < x.2 := by decide

end OEISA242277H1Proof

theorem OMA.solution : OMA.R_oeis_a242277_R1.H1 := by
  intro n hn1 hn2
  have hrun := OEISA242277H1Proof.runAll_27648
  have hsound := OEISA242277H1Proof.runBlock_sound 27648 0 0 (by decide) (by simp)
    (by simp [hrun])
  have hcnt27648 : Nat.count Nat.Prime 27648 = 3016 := by
    have h2 := hsound.1
    rw [hrun] at h2
    simpa using h2.symm
  set p := OMA.S_oeis_a242277.pr n
  have hp_prime : p.Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  have hp_cnt : Nat.count Nat.Prime p = n - 1 :=
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  have hp_lt : p < 27648 := by
    by_contra hge
    have hle : 27648 ≤ p := Nat.le_of_not_lt hge
    have hmono := Nat.count_monotone Nat.Prime hle
    rw [hcnt27648, hp_cnt] at hmono
    omega
  have hhas := hsound.2 p (Nat.zero_le p) (by simpa using hp_lt) hp_prime (by omega) (by omega)
  unfold OEISA242277H1Proof.hasPrimRootSum at hhas
  rw [List.any_eq_true] at hhas
  rcases hhas with ⟨⟨k, g⟩, hmem, hcond⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  rcases hcond with ⟨hg_lt, hpr_ok⟩
  have hspec := OEISA242277H1Proof.primSums_spec (k, g) hmem
  have hg_pos : 0 < g := OEISA242277H1Proof.primSums_pos (k, g) hmem
  refine ⟨g, k, hspec.1, hspec.2, hg_lt, ?_⟩
  exact OEISA242277H1Proof.orderOf_eq_of_checkPrimRoot hp_prime (by omega) hg_pos hg_lt hpr_ok
