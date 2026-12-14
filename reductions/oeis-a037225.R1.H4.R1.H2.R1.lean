import OMAReductions.R_oeis_a037225_R1_H4_R1

-- Reduction oeis-a037225.R1.H4.R1.H2.R1 of step oeis-a037225.R1.H4.R1.H2
-- Credit: @Eloitor

/-!
Suppose m = 2φ(m) + 1 is squarefree. Write S for its set of prime factors.
First exclude 3. Then enumerate possible initial segments of S in increasing
order. For a prefix with product a, put b = 2φ(a). If between one and k
primes remain, the least lies between (b - 1)/(b - a) and bk/(b - a).
The resulting finite checks prove that S has at least 14 elements and that
both 5 and 7 are necessary whenever S has at most 26 elements.

For the remaining cases let s omit the two largest primes p < q.
With a and b computed from s and d = b - a, one has
  (dp - b)(dq - b) = ab - d.
Both factors are positive. Each small divisor x of ab - d determines
at most one candidate pair. H1 includes a bound at every prefix so sizes
14 and 15 become a finite search. H2 and H3 divide the larger cases by
the presence of 5 and 7.

See also D. Bhattacharjee, Lehmer’s totient problem with fewer than
sixteen prime factors, https://zenodo.org/records/23530942 .
The search here is performed by the Lean kernel.
-/

namespace OMA.R_oeis_a037225_R1_H4_R1_H2_R1

/-- Fourteen or fifteen primes, necessarily including 5 and 7. -/
def H1 : Prop :=
  ∀ s : Finset ℕ, 12 ≤ s.card → s.card ≤ 13 → 5 ∈ s → 7 ∈ s →
    (∀ r ∈ s, r.Prime ∧ 5 ≤ r) →
    (∀ r ∈ s, let t := s.filter (· < r)
              let u := ∏ z ∈ t, z
              let v := 2 * ∏ z ∈ t, (z - 1)
              u < v ∧ r ≤ v * (s.card + 2 - t.card) / (v - u)) →
    let a := ∏ r ∈ s, r
    let b := 2 * ∏ r ∈ s, (r - 1)
    let d := b - a
    a.Coprime b → a < b →
    ∀ x y : ℕ, 0 < x → x < y → x * y + d = a * b →
      d ∣ b + x → d ∣ b + y → (∀ r ∈ s, r < (b + x) / d) →
      ¬ (((b + x) / d).Prime ∧ ((b + y) / d).Prime)

/-- At least sixteen primes including both 5 and 7. -/
def H2 : Prop :=
  ∀ s : Finset ℕ, 14 ≤ s.card → 5 ∈ s → 7 ∈ s →
    (∀ r ∈ s, r.Prime ∧ 5 ≤ r) →
    let a := ∏ r ∈ s, r
    let b := 2 * ∏ r ∈ s, (r - 1)
    let d := b - a
    a.Coprime b → a < b →
    ∀ x y : ℕ, 0 < x → x < y → x * y + d = a * b →
      d ∣ b + x → d ∣ b + y → (∀ r ∈ s, r < (b + x) / d) →
      ¬ (((b + x) / d).Prime ∧ ((b + y) / d).Prime)

/-- If 5 or 7 is absent, at least twenty-seven primes are needed. -/
def H3 : Prop :=
  ∀ s : Finset ℕ, 25 ≤ s.card → (5 ∉ s ∨ 7 ∉ s) →
    (∀ r ∈ s, r.Prime ∧ 5 ≤ r) →
    let a := ∏ r ∈ s, r
    let b := 2 * ∏ r ∈ s, (r - 1)
    let d := b - a
    a.Coprime b → a < b →
    ∀ x y : ℕ, 0 < x → x < y → x * y + d = a * b →
      d ∣ b + x → d ∣ b + y → (∀ r ∈ s, r < (b + x) / d) →
      ¬ (((b + x) / d).Prime ∧ ((b + y) / d).Prime)

/-- A union bound for the multiples of the remaining primes, with denominators cleared. -/
lemma tail_bound (s : Finset ℕ) (p : ℕ) (h : ∀ q ∈ s, p ≤ q) :
    p * (∏ q ∈ s, q) ≤ p * (∏ q ∈ s, (q - 1)) + s.card * (∏ q ∈ s, q) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    have hp := h q (Finset.mem_insert_self _ _)
    have ht := ih (fun r hr => h r (Finset.mem_insert_of_mem hr))
    have hprod : (∏ r ∈ s, (r - 1)) ≤ ∏ r ∈ s, r :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.sub_le _ _)
    rw [Finset.prod_insert hq, Finset.prod_insert hq, Finset.card_insert_of_notMem hq]
    have h1 := Nat.mul_le_mul_left q ht
    have h2 := Nat.mul_le_mul hp hprod
    have h3 := Nat.mul_le_mul_left (p * ∏ r ∈ s, (r - 1))
      (show q ≤ q - 1 + 1 by omega)
    linarith only [h1, h2, h3]

/-- The imbalance left by the selected primes bounds the smallest unused one. -/
lemma next_bound {s : Finset ℕ} {a b k p : ℕ} (hab : a < b)
    (hs : ∀ q ∈ s, q.Prime ∧ p ≤ q) (hk : s.card ≤ k)
    (he : a * (∏ q ∈ s, q) = b * (∏ q ∈ s, (q - 1)) + 1) :
    p ≤ b * k / (b - a) := by
  have ht := tail_bound s p (fun q hq => (hs q hq).2)
  have hpos : 0 < ∏ q ∈ s, q := Finset.prod_pos fun q hq => (hs q hq).1.pos
  apply (Nat.le_div_iff_mul_le (by omega : 0 < b - a)).mpr
  apply le_of_mul_le_mul_right _ hpos
  have h1 := Nat.mul_le_mul_left b ht
  have h2 := Nat.mul_le_mul_left (b * ∏ q ∈ s, q) hk
  have h3 := Nat.mul_le_mul_left p (show b * (∏ q ∈ s, (q - 1)) ≤ a * (∏ q ∈ s, q) by omega)
  have h4 := congrArg (fun x => p * x * ∏ q ∈ s, q) (Nat.sub_add_cancel hab.le)
  linarith only [h1, h2, h3, h4]

/-- Every unfinished prefix has numerator strictly below twice its totient. -/
lemma prefix_lt {s : Finset ℕ} {a b : ℕ} (hb : 2 ≤ b) (hs : s.Nonempty)
    (hpr : ∀ q ∈ s, q.Prime)
    (he : a * (∏ q ∈ s, q) = b * (∏ q ∈ s, (q - 1)) + 1) : a < b := by
  have hlt : (∏ q ∈ s, (q - 1)) < ∏ q ∈ s, q := by
    obtain ⟨p, hp⟩ := hs
    rw [← s.mul_prod_erase (fun q => q - 1) hp, ← s.mul_prod_erase (fun q => q) hp]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Finset.prod_le_prod
      (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.sub_le _ _)))
      (Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (hpr _ hp).pos one_pos)
        (Finset.prod_pos fun q hq => (hpr q (Finset.mem_of_mem_erase hq)).pos))
  by_contra! h
  have h1 := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hlt)
  have h2 := Nat.mul_le_mul_right (∏ q ∈ s, q) h
  rw [Nat.mul_succ] at h1
  omega

/-- If only one prime remains, it is uniquely determined by the prefix. -/
lemma last_dvd {a b p : ℕ} (hab : a < b) (hp : 0 < p)
    (he : a * p = b * (p - 1) + 1) : (b - a) ∣ b - 1 := by
  refine ⟨p, ?_⟩
  have h1 : b * (p - 1) + b = b * p := by
    simpa [Nat.mul_add] using congrArg (b * ·) (Nat.sub_add_cancel hp)
  rw [Nat.sub_mul]
  omega

/- Kernel-checked enumeration with three different starting prefixes.
The state consists of the product a of primes already chosen, twice their
totient b and a lower bound l for all subsequent primes. The factorial
sieve only discards numbers with a smaller factor. A genuine prime cannot
be discarded by either gcd test, since consecutive numbers are coprime. -/
set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma many_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 5 ≤ p)
    (heq : (∏ p ∈ S, p) = 2 * (∏ p ∈ S, (p - 1)) + 1) :
    14 ≤ S.card ∧ (5 ∉ S → 27 ≤ S.card) ∧ (7 ∉ S → 27 ≤ S.card) := by
  -- A true result excludes all tails of length at most i + 1.
  -- With at most one prime left, test the empty case and last_dvd.
  let base : ℕ → ℕ → ℕ → Bool := fun a b _ =>
    (a != b + 1) && (b ≤ a || (b - 1) % (b - a) != 0)
  -- Write odd candidates as 2j + 1. The endpoints below bound j.
  -- The factorial cutoff 23 limits the cost of screening composites.
  let step := fun (i : ℕ) (prev : ℕ → ℕ → ℕ → Bool) (a b l : ℕ) =>
    if b ≤ a then a != b + 1 else
      let lo := max l ((b - 1) / (b - a)) / 2
      let hi := b * (i + 2) / (b - a) / 2
      (List.range' (2 * lo + 1) (hi + 1 - lo) 2).all fun p =>
        Nat.gcd p (b * (min 23 (l - 1)).factorial) != 1 ||
        Nat.gcd (p - 1) a != 1 || prev (a * p) (b * (p - 1)) (p + 1)
  let sieve := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) base step
  have sound (i : ℕ) : ∀ (a b l : ℕ) (s : Finset ℕ), 2 ≤ b → 3 ≤ l →
      (∀ q ∈ s, q.Prime ∧ l ≤ q) → s.card ≤ i + 1 →
      a * (∏ q ∈ s, q) = b * (∏ q ∈ s, (q - 1)) + 1 →
      sieve i a b l = true → False := by
    induction i with
    | zero =>
      intro a b l s hb hl3 hs hk he hc
      change base a b l = true at hc
      rcases s.eq_empty_or_nonempty with h | h
      · subst s
        simp only [Finset.prod_empty, mul_one] at he
        simp [base, he] at hc
      have hab := prefix_lt hb h (fun q hq => (hs q hq).1) he
      have hcard := Finset.card_pos.mpr h
      obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
      simp only [Finset.prod_singleton] at he
      have hd := Nat.dvd_iff_mod_eq_zero.mp
        (last_dvd hab (hs p (by simp)).1.pos he)
      simp [base, not_le.mpr hab, hd] at hc
    | succ i ih =>
      intro a b l s hb hl3 hs hk he hc
      change step i (sieve i) a b l = true at hc
      rcases s.eq_empty_or_nonempty with h | h
      · subst s
        simp only [Finset.prod_empty, mul_one] at he
        simp [step, he] at hc
      have hab := prefix_lt hb h (fun q hq => (hs q hq).1) he
      let p := s.min' h
      have hp : p ∈ s := s.min'_mem h
      obtain ⟨hprime, hl⟩ := hs p hp
      have hmin : ∀ q ∈ s, p ≤ q := fun q hq => s.min'_le q hq
      have hup := next_bound (k := i + 2) hab (fun q hq => ⟨(hs q hq).1, hmin q hq⟩) hk he
      have ht : ∀ q ∈ s.erase p, q.Prime ∧ p + 1 ≤ q := by
        intro q hq
        obtain ⟨hne, hq⟩ := Finset.mem_erase.mp hq
        exact ⟨(hs q hq).1, lt_of_le_of_ne (hmin q hq) (Ne.symm hne)⟩
      have he' : (a * p) * (∏ q ∈ s.erase p, q) =
          b * (p - 1) * (∏ q ∈ s.erase p, (q - 1)) + 1 := by
        rw [mul_assoc, mul_assoc b, s.mul_prod_erase (fun q => q) hp,
          s.mul_prod_erase (fun q => q - 1) hp]
        exact he
      have hb' : 2 ≤ b * (p - 1) := hb.trans (Nat.le_mul_of_pos_right _ (by omega))
      have hlow : (b - 1) / (b - a) ≤ p := by
        have hle : a * p ≤ b * (p - 1) + 1 := by
          rcases (s.erase p).eq_empty_or_nonempty with h0 | hn
          · rw [h0, Finset.prod_empty, Finset.prod_empty, mul_one, mul_one] at he'
            exact he'.le
          · exact (prefix_lt hb' hn (fun q hq => (ht q hq).1) he').le.trans (Nat.le_succ _)
        have h1 : b * (p - 1) + b = b * p := by
          simpa [Nat.mul_add] using congrArg (b * ·) (Nat.sub_add_cancel hprime.pos)
        apply Nat.div_le_of_le_mul
        rw [Nat.sub_mul]
        omega
      let lo := max l ((b - 1) / (b - a)) / 2
      let hi := b * (i + 2) / (b - a) / 2
      have hr : p ∈ List.range' (2 * lo + 1) (hi + 1 - lo) 2 := by
        have hodd := hprime.eq_two_or_odd.resolve_left (by omega)
        unfold lo hi
        exact List.mem_range'.mpr ⟨p / 2 - max l ((b - 1) / (b - a)) / 2,
          by omega, by omega⟩
      have hcop : Nat.Coprime (a * ∏ q ∈ s, q) (b * ∏ q ∈ s, (q - 1)) := by
        rw [he, Nat.coprime_self_add_left]
        exact Nat.coprime_one_left _
      have hpa : p ∣ a * ∏ q ∈ s, q :=
        dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q => q) hp) _
      have hpb : p - 1 ∣ b * ∏ q ∈ s, (q - 1) :=
        dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q => q - 1) hp) _
      have hfac : Nat.Coprime p (min 23 (l - 1)).factorial := by
        rw [hprime.coprime_iff_not_dvd, hprime.dvd_factorial]
        have := hprime.two_le
        omega
      have hgc : Nat.gcd p (b * (min 23 (l - 1)).factorial) = 1 :=
        Nat.coprime_mul_iff_right.mpr
          ⟨(hcop.of_dvd_left hpa).of_dvd_right (dvd_mul_right _ _), hfac⟩
      have hgd : Nat.gcd (p - 1) a = 1 :=
        (hcop.symm.of_dvd_left hpb).of_dvd_right (dvd_mul_right _ _)
      simp only [step, if_neg (not_le.mpr hab)] at hc
      have hnext := List.all_eq_true.mp hc p hr
      simp only [hgc, hgd, bne_self_eq_false, Bool.false_or] at hnext
      apply ih (a * p) (b * (p - 1)) (p + 1) (s.erase p) hb' (by omega) ht _ he' hnext
      rw [Finset.card_erase_of_mem hp]
      omega
  have general : 14 ≤ S.card := by
    by_contra! hsmall
    apply sound 12 1 2 5 S (by decide) (by decide) hS (by omega) (by simpa using heq)
    unfold sieve step base
    decide +kernel
  have noFive (h5 : 5 ∉ S) : 27 ≤ S.card := by
    by_contra! hsmall
    have hs : ∀ p ∈ S, p.Prime ∧ 7 ≤ p := by
      intro p hp
      obtain ⟨hprime, hle⟩ := hS p hp
      have hn : p ≠ 5 := by rintro rfl; exact h5 hp
      have := hprime.eq_two_or_odd
      exact ⟨hprime, by omega⟩
    apply sound 25 1 2 7 S (by decide) (by decide) hs (by omega) (by simpa using heq)
    unfold sieve step base
    decide +kernel
  refine ⟨general, noFive, ?_⟩
  intro h7
  by_cases h5 : 5 ∈ S
  · by_contra! hsmall
    have hs : ∀ p ∈ S.erase 5, p.Prime ∧ 8 ≤ p := by
      intro p hp
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
      obtain ⟨hprime, hle⟩ := hS p hmem
      have hn : p ≠ 7 := by rintro rfl; exact h7 hmem
      have := hprime.eq_two_or_odd
      exact ⟨hprime, by omega⟩
    have he : 5 * (∏ p ∈ S.erase 5, p) = 8 * (∏ p ∈ S.erase 5, (p - 1)) + 1 := by
      rw [← S.mul_prod_erase (fun p => p) h5, ← S.mul_prod_erase (fun p => p - 1) h5,
        ← mul_assoc] at heq
      exact heq
    apply sound 24 5 8 8 (S.erase 5) (by decide) (by decide) hs _ he
    · unfold sieve step base
      decide +kernel
    · rw [Finset.card_erase_of_mem h5]
      omega
  · exact noFive h5

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a037225.R2.lean#L71-L74 (via LTS Wiki)
lemma totient_eq_prod_of_squarefree {m : ℕ} (hm : Squarefree m) :
    m.totient = ∏ p ∈ m.primeFactors, (p - 1) := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hm,
    Nat.div_self (Nat.pos_of_ne_zero hm.ne_zero), one_mul]

/-- Cross-divisibility of two factors cannot occur in a solution. -/
lemma incompatible {m p q : ℕ} (he : m = 2 * m.totient + 1) (hp : p.Prime)
    (hd : p ∣ m) (hq : q.Prime) (hq' : q ∣ m) : ¬ p ∣ q - 1 := by
  intro h
  have ht := Nat.totient_dvd_of_dvd hq'
  rw [Nat.totient_prime hq] at ht
  have h2 := dvd_mul_of_dvd_right (h.trans ht) 2
  have h1 := Nat.dvd_sub hd h2
  rw [show m - 2 * m.totient = 1 by omega] at h1
  exact hp.not_dvd_one h1

/-- All other factors would be 2 modulo 3. Their predecessors then
contribute only ones to the totient modulo 3. -/
lemma exclude_three {m : ℕ} (hs : Squarefree m) (he : m = 2 * m.totient + 1) : ¬ 3 ∣ m := by
  intro hd
  have hm := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, hd, hs.ne_zero⟩
  have hprod : (∏ q ∈ m.primeFactors.erase 3, (q - 1)) ≡
      (∏ _q ∈ m.primeFactors.erase 3, 1) [MOD 3] := by
    apply Nat.ModEq.prod
    intro q hq
    obtain ⟨hne, hq⟩ := Finset.mem_erase.mp hq
    obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hq
    have h1 := incompatible he Nat.prime_three hd hprime hdiv
    have h2 : ¬ 3 ∣ q := by
      intro h
      rcases (Nat.dvd_prime hprime).mp h with h | h <;> omega
    have := hprime.two_le
    change (q - 1) % 3 = 1 % 3
    omega
  rw [Finset.prod_const_one] at hprod
  have hmod := (Nat.ModEq.refl 2).mul hprod
  have ht : m.totient = 2 * (∏ q ∈ m.primeFactors.erase 3, (q - 1)) := by
    rw [totient_eq_prod_of_squarefree hs, ← m.primeFactors.mul_prod_erase (fun q => q - 1) hm]
  rw [← ht] at hmod
  change m.totient % 3 = 2 % 3 at hmod
  omega

/-- The two last primes p < q give complementary factors x < y of ab - d,
where d = b - a. Hence a single small divisor determines both primes. -/
lemma factor_pair {a b p q : ℕ} (hb : 2 ≤ b) (hp : 2 ≤ p) (hpq : p < q)
    (he : a * p * q = b * (p - 1) * (q - 1) + 1) :
    a < b ∧ ∃ x y : ℕ, 0 < x ∧ x < y ∧ x * y + (b - a) = a * b ∧
      b + x = (b - a) * p ∧ b + y = (b - a) * q := by
  have hb' : 2 ≤ b * (p - 1) := hb.trans (Nat.le_mul_of_pos_right _ (by omega))
  have h1 : b * (p - 1) * (q - 1) + b * (p - 1) = b * (p - 1) * q := by
    simpa [Nat.mul_add] using congrArg (b * (p - 1) * ·)
      (Nat.sub_add_cancel (show 1 ≤ q by omega))
  have h2 : b * (p - 1) + b = b * p := by
    simpa [Nat.mul_add] using congrArg (b * ·) (Nat.sub_add_cancel (show 1 ≤ p by omega))
  have h3 : a * p < b * (p - 1) := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le q)
    omega
  have hab : a < b := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le p)
    omega
  let d := b - a
  have hd : 0 < d := Nat.sub_pos_of_lt hab
  have hd1 : d + a = b := Nat.sub_add_cancel hab.le
  have hl : b < d * p := by
    unfold d
    rw [Nat.sub_mul]
    omega
  have hr : d * p < d * q := Nat.mul_lt_mul_of_pos_left hpq hd
  let x := d * p - b
  let y := d * q - b
  have hx : b + x = d * p := Nat.add_sub_of_le hl.le
  have hy : b + y = d * q := Nat.add_sub_of_le (hl.trans hr).le
  refine ⟨hab, x, y, by omega, by omega, ?_, hx, hy⟩
  have h4 : x * q + 1 = b * (p - 1) := by
    have hxp : x + a * p = b * (p - 1) := by
      rw [show d * p = b * p - a * p from Nat.sub_mul b a p] at hx
      omega
    have h5 := congrArg (· * q) hxp
    rw [add_mul] at h5
    omega
  change x * y + d = a * b
  have h6 := congrArg (x * ·) hy
  have h7 := congrArg (· * d) h4
  have h8 := congrArg (· * b) hx
  have h9 := congrArg (· * d) h2
  have h10 := congrArg (· * b) hd1
  linarith only [h6, h7, h8, h9, h10]

/-- In a bounded-size branch one can enumerate s itself, since the
upper bound on each r uses only the primes strictly smaller than r. -/
lemma prefix_bounds (S s : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 5 ≤ p)
    (he : (∏ p ∈ S, p) = 2 * (∏ p ∈ S, (p - 1)) + 1)
    (hc : S.card = s.card + 2) (hsub : s ⊆ S)
    (hinit : ∀ r ∈ s, ∀ q ∈ S, q < r → q ∈ s) :
    ∀ r ∈ s, let t := s.filter (· < r)
             let u := ∏ z ∈ t, z
             let v := 2 * ∏ z ∈ t, (z - 1)
             u < v ∧ r ≤ v * (s.card + 2 - t.card) / (v - u) := by
  intro r hr
  let t := s.filter (· < r)
  have ht : t ⊆ S := (Finset.filter_subset _ _).trans hsub
  have hn : (S \ t).Nonempty :=
    ⟨r, Finset.mem_sdiff.mpr ⟨hsub hr, by simp [t]⟩⟩
  have hmin : ∀ q ∈ S \ t, q.Prime ∧ r ≤ q := by
    intro q hq
    obtain ⟨hq, hnot⟩ := Finset.mem_sdiff.mp hq
    exact ⟨(hS q hq).1, le_of_not_gt fun h =>
      hnot (Finset.mem_filter.mpr ⟨hinit r hr q hq h, h⟩)⟩
  have hb : 2 ≤ 2 * ∏ z ∈ t, (z - 1) :=
    Nat.le_mul_of_pos_right _ (Finset.prod_pos fun q hq =>
      Nat.sub_pos_of_lt (hS q (ht hq)).1.one_lt)
  have he' : (∏ z ∈ t, z) * (∏ z ∈ S \ t, z) =
      (2 * ∏ z ∈ t, (z - 1)) * (∏ z ∈ S \ t, (z - 1)) + 1 := by
    rw [mul_comm, Finset.prod_sdiff ht, mul_assoc 2, mul_comm (∏ z ∈ t, (z - 1)),
      Finset.prod_sdiff ht]
    exact he
  have hlt := prefix_lt hb hn (fun q hq => (hmin q hq).1) he'
  exact ⟨hlt, next_bound hlt hmin (by rw [Finset.card_sdiff_of_subset ht, hc]) he'⟩

/-- Remove the two greatest primes and pass the smaller set to the
appropriate divisor problem. -/
lemma no_set (h1 : H1) (h2 : H2) (h3 : H3) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ 5 ≤ p)
    (heq : (∏ p ∈ S, p) = 2 * (∏ p ∈ S, (p - 1)) + 1) : False := by
  obtain ⟨hc, h5, h7⟩ := many_primes S hS heq
  have hn : S.Nonempty := Finset.card_pos.mp (by omega)
  let q := S.max' hn
  have hq : q ∈ S := S.max'_mem hn
  let T := S.erase q
  have hT : T.card = S.card - 1 := Finset.card_erase_of_mem hq
  have ht : T.Nonempty := Finset.card_pos.mp (by omega)
  let p := T.max' ht
  have hp : p ∈ T := T.max'_mem ht
  have hpS := Finset.mem_of_mem_erase hp
  have hpq : p < q := lt_of_le_of_ne (S.le_max' p hpS) (Finset.mem_erase.mp hp).1
  let s := T.erase p
  have hsc : s.card = T.card - 1 := Finset.card_erase_of_mem hp
  have hpr : ∀ r ∈ s, r.Prime ∧ 5 ≤ r := fun r hr =>
    hS r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))
  have hslt : ∀ r ∈ s, r < p := fun r hr =>
    lt_of_le_of_ne (T.le_max' r (Finset.mem_of_mem_erase hr)) (Finset.mem_erase.mp hr).1
  have h8 : 7 < p := by
    have hsub : s ⊆ Finset.range p := fun r hr => Finset.mem_range.mpr (hslt r hr)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range] at hle
    omega
  have hkeep (r : ℕ) (hr : r ≤ 7) : r ∈ s ↔ r ∈ S := by
    constructor
    · exact fun h => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)
    · exact fun h => Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, h⟩⟩
  let a := ∏ r ∈ s, r
  let b := 2 * ∏ r ∈ s, (r - 1)
  have hb : 2 ≤ b := by
    apply Nat.le_mul_of_pos_right
    exact Finset.prod_pos fun r hr => Nat.sub_pos_of_lt (hpr r hr).1.one_lt
  have he : a * p * q = b * (p - 1) * (q - 1) + 1 := by
    unfold a b s
    rw [T.prod_erase_mul (fun r => r) hp, mul_assoc 2 _ (p - 1),
      T.prod_erase_mul (fun r => r - 1) hp, mul_assoc 2]
    unfold T
    rw [S.prod_erase_mul (fun r => r) hq, S.prod_erase_mul (fun r => r - 1) hq]
    exact heq
  have hcop : a.Coprime b := by
    have h : (a * p * q).Coprime (b * (p - 1) * (q - 1)) := by
      rw [he, Nat.coprime_self_add_left]
      exact Nat.coprime_one_left _
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right] at h
    exact h.1.1.1.1
  obtain ⟨hab, x, y, hx, hxy, hprod, hxp, hyq⟩ :=
    factor_pair hb (hS p hpS).1.two_le hpq he
  have hd : 0 < b - a := Nat.sub_pos_of_lt hab
  have hpx : (b + x) / (b - a) = p := by rw [hxp, Nat.mul_div_cancel_left _ hd]
  have hqy : (b + y) / (b - a) = q := by rw [hyq, Nat.mul_div_cancel_left _ hd]
  have hdx : b - a ∣ b + x := ⟨p, hxp⟩
  have hdy : b - a ∣ b + y := ⟨q, hyq⟩
  have hlt : ∀ r ∈ s, r < (b + x) / (b - a) := hpx.symm ▸ hslt
  have hpp : ((b + x) / (b - a)).Prime ∧ ((b + y) / (b - a)).Prime := by
    rw [hpx, hqy]
    exact ⟨(hS p hpS).1, (hS q hq).1⟩
  have hpre := prefix_bounds S s hS heq (by omega)
    (fun _ h => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)) (by
      intro r hr z hz hzr
      have := hslt r hr
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hz⟩⟩)
  by_cases hh : 5 ∈ s ∧ 7 ∈ s
  · rcases le_or_gt s.card 13 with hsmall | hbig
    · exact h1 s (by omega) hsmall hh.1 hh.2 hpr hpre hcop hab x y hx hxy hprod hdx hdy hlt hpp
    · exact h2 s hbig hh.1 hh.2 hpr hcop hab x y hx hxy hprod hdx hdy hlt hpp
  · have hor : 5 ∉ s ∨ 7 ∉ s := not_and_or.mp hh
    have hlarge : 27 ≤ S.card := by
      rcases hor with h | h
      · exact h5 (mt (hkeep 5 (by decide)).mpr h)
      · exact h7 (mt (hkeep 7 (by decide)).mpr h)
    exact h3 s (by omega) hor hpr hcop hab x y hx hxy hprod hdx hdy hlt hpp

theorem main : H1 → H2 → H3 → OMA.R_oeis_a037225_R1_H4_R1.H2 := by
  intro h1 h2 h3 n hsq _ _ he
  let m := 2 * n + 1
  have hs : Squarefree m := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    exact hsq ⟨p, hp, by rw [pow_two]; exact hd⟩
  have hme : m = 2 * m.totient + 1 := congrArg (fun t => 2 * t + 1) he.symm
  have hnd := exclude_three hs hme
  apply no_set h1 h2 h3 m.primeFactors
  · intro p hp
    obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hne2 : p ≠ 2 := by
      rintro rfl
      unfold m at hd
      omega
    have hne3 : p ≠ 3 := by rintro rfl; exact hnd hd
    have := hprime.two_le
    have := hprime.eq_two_or_odd
    exact ⟨hprime, by omega⟩
  · rw [Nat.prod_primeFactors_of_squarefree hs, ← totient_eq_prod_of_squarefree hs]
    exact hme

end OMA.R_oeis_a037225_R1_H4_R1_H2_R1
