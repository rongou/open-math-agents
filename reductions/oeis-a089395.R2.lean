import OMAStatements.S_oeis_a089395

-- Credit: @Ethant35
-- A089395. The largest term with at most three nonzero digits is 65002.
-- All terms with at most four nonzero digits are below 10^1015.
-- On the remaining words we separate a simultaneous almost-prime problem
-- from a Liouville moment bound. We prove the converse as well.
-- With d digits and s negative signs, compare 2s to the odd number 2d-1.
-- Taking powers 2d-1 and then 4d makes one perfect score outweigh its
-- whole initial interval, while every miss scores at most one half.

namespace OMA.R_oeis_a089395_R2

open OMA.S_oeis_a089395 (IsPrimeProductive)

-- A block of r zeros supplies r+1 consecutive terms of a geometric
-- progression, each increased by one.
theorem block_prime (a b j r i : ℕ) (ha : 0 < a) (hj : 0 < j) (hb : b < 10^j)
    (hi : i ≤ r) (hm : IsPrimeProductive (a*10^(j+r)+b)) : Nat.Prime (a*b*10^i+1) := by
  let k := j + (r-i)
  have hjk : j ≤ k := Nat.le_add_right _ _
  have hb' := hb.trans_le (Nat.pow_le_pow_right (by decide : 0 < 10) hjk)
  have he : a*10^(j+r)+b = 10^k * (a*10^i)+b := by
    rw [show j+r = k+i by unfold k; omega, pow_add]
    ring
  rw [he] at hm
  have hpos : 0 < 10^k := by positivity
  have hv : 10^k ≤ 10^k * (a*10^i)+b :=
    (Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_add_right _ _)
  have hp := hm.2 k (by omega) ((Nat.lt_digits_length_iff (by decide) _).mpr hv)
  rw [Nat.mul_add_div hpos, Nat.mul_add_mod, Nat.div_eq_of_lt hb',
    Nat.mod_eq_of_lt hb'] at hp
  simp only [Nat.add_zero] at hp
  rwa [Nat.mul_right_comm] at hp

-- For two nonzero digits, small proper divisors from the first four
-- cuts leave only the pair 2,2. The full number or the fifth cut then fails.
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem first_four : ∀ a b : Fin 10, b.val % 2 = 0 → b.val ≠ 4 →
    Nat.Prime (a.val*b.val+1) → Nat.Prime (a.val*b.val*10+1) →
    Nat.Prime (a.val*b.val*100+1) → Nat.Prime (a.val*b.val*1000+1) →
    a.val = 2 ∧ b.val = 2 := by
  intro a b hb hb4 h0 h1 h2 h3
  have hv := h0.two_le
  have hb0 : b.val ≠ 0 := by intro h; simp [h] at hv
  have hfin : ∀ x y : Fin 10, y.val ≠ 0 → y.val % 2 = 0 → y.val ≠ 4 →
      ¬ (x.val*y.val+1 < 2) →
      ¬ (3 < x.val*y.val+1 ∧ 3 ∣ x.val*y.val+1) →
      ¬ (5 < x.val*y.val+1 ∧ 5 ∣ x.val*y.val+1) →
      ¬ (7 < x.val*y.val+1 ∧ 7 ∣ x.val*y.val+1) →
      ¬ (3 < x.val*y.val*10+1 ∧ 3 ∣ x.val*y.val*10+1) →
      ¬ (7 < x.val*y.val*10+1 ∧ 7 ∣ x.val*y.val*10+1) →
      ¬ (11 < x.val*y.val*10+1 ∧ 11 ∣ x.val*y.val*10+1) →
      ¬ (19 < x.val*y.val*10+1 ∧ 19 ∣ x.val*y.val*10+1) →
      ¬ (7 < x.val*y.val*100+1 ∧ 7 ∣ x.val*y.val*100+1) →
      ¬ (13 < x.val*y.val*1000+1 ∧ 13 ∣ x.val*y.val*1000+1) →
      ¬ (17 < x.val*y.val*1000+1 ∧ 17 ∣ x.val*y.val*1000+1) →
      ¬ (47 < x.val*y.val*1000+1 ∧ 47 ∣ x.val*y.val*1000+1) →
      ¬ (97 < x.val*y.val*1000+1 ∧ 97 ∣ x.val*y.val*1000+1) →
      x.val = 2 ∧ y.val = 2 := by decide
  have ex {n d : ℕ} (hp : n.Prime) (hd : 2 ≤ d) : ¬ (d < n ∧ d ∣ n) :=
    fun h => (Nat.prime_def_lt'.mp hp).2 d hd h.1 h.2
  apply hfin a b hb0 hb hb4 (by omega)
  all_goals first | exact ex h0 (by decide) | exact ex h1 (by decide) | exact ex h2 (by decide) | exact ex h3 (by decide)

theorem two_digit_bound (a b r : ℕ) (ha : 0 < a) (ha' : a < 10) (hb : b < 10)
    (hm : IsPrimeProductive (a*10^(1+r)+b)) : r ≤ 2 := by
  by_contra! h
  have hg : 3 ≤ r := by omega
  have hl : 0 < a * 10^r := by positivity
  have hp := hm.1
  rw [pow_add, pow_one, mul_comm 10, ← mul_assoc] at hp
  have he := hp.odd_of_ne_two (by omega)
  obtain ⟨n, hn⟩ := he
  have hb2 : b%2=0 := by omega
  have hb4 : b ≠ 4 := by
    rintro rfl
    have hd : 5 ∣ a * 10^r * 10 + 4 + 1 := ⟨a * 10^r * 2 + 1, by ring⟩
    have := (Nat.dvd_prime hp).mp hd
    omega
  have hs := fun i hi => block_prime a b 1 r i ha (by decide) hb hi hm
  have hh := first_four ⟨a, ha'⟩ ⟨b, hb⟩ hb2 hb4 (by simpa using hs 0 (by omega))
    (hs 1 (by omega)) (hs 2 (by omega)) (hs 3 hg)
  change a = 2 ∧ b = 2 at hh
  obtain ⟨rfl,rfl⟩ := hh
  by_cases h4 : 4 ≤ r
  · exact (by norm_num : ¬Nat.Prime 40001) (hs 4 h4)
  · have hr : r = 3 := by omega
    subst r
    exact (by norm_num : ¬Nat.Prime 20003) hp

-- If a long run gives only primes, every residue covered by powers of
-- ten forces the coefficient to vanish modulo the corresponding modulus.
theorem force_modulus {p c r : ℕ} (hp : 1 < p) (hmax : p ≤ 29)
    (hcover : ∀ a : Fin p, a.val ≠ 0 → ∃ i : Fin 28, p ∣ a.val * 10^(i.val+2) + 1)
    (hr : 29 ≤ r) (h : ∀ i ≤ r, Nat.Prime (c*10^i+1)) : p ∣ c := by
  by_contra hnd
  have hc := (h 0 (by omega)).two_le
  norm_num at hc
  obtain ⟨i, hi⟩ := hcover ⟨c % p, Nat.mod_lt _ (by omega)⟩
    (fun hz => hnd (Nat.dvd_of_mod_eq_zero hz))
  have he : c ≡ c % p [MOD p] := (Nat.mod_modEq _ _).symm
  have hd : p ∣ c * 10^(i.val+2)+1 :=
    Nat.modEq_zero_iff_dvd.mp (((he.mul_right _).add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr hi))
  have hp' := h (i.val+2) (by omega)
  have heq := (Nat.dvd_prime hp').mp hd |>.resolve_left (by omega)
  have hlt : 100 ≤ c * 10^(i.val+2) := calc
    100 = 10^2 := by decide
    _ ≤ 10^(i.val+2) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem long_run_dvd {c r : ℕ} (hr : 29 ≤ r)
    (h : ∀ i ≤ r, Nat.Prime (c*10^i+1)) : 19 ∣ c ∧ 29 ∣ c := by
  exact ⟨force_modulus (by decide) (by decide) (by decide) hr h,
    force_modulus (by decide) (by decide) (by decide) hr h⟩

-- The signs of the quadratic characters at 19 and 29 agree on digits 1..9.
theorem digit_sign : ∀ a : Fin 10, a.val ≠ 0 →
    ((a.val : ZMod 19)^9 = 1 ∧ (a.val : ZMod 29)^14 = 1) ∨
    ((a.val : ZMod 19)^9 = -1 ∧ (a.val : ZMod 29)^14 = -1) := by
  decide

theorem no_double_divisor (a b k : ℕ) (ha : 0 < a) (ha' : a < 10)
    (hb : 0 < b) (hb' : b < 10) :
    ¬(19 ∣ a*10^k+b ∧ 29 ∣ a*10^k+b) := by
  rintro ⟨h₁,h₂⟩
  have h19 : (a : ZMod 19) * 10^k = -(b : ZMod 19) := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff (a*10^k+b) 19).mpr h₁
  have h29 : (a : ZMod 29) * 10^k = -(b : ZMod 29) := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff (a*10^k+b) 29).mpr h₂
  replace h19 := congrArg (fun z : ZMod 19 => z^9) h19
  replace h29 := congrArg (fun z : ZMod 29 => z^14) h29
  rw [mul_pow, pow_right_comm, show (10 : ZMod 19)^9 = -1 by decide,
    show (-(b : ZMod 19))^9 = -(b : ZMod 19)^9 by ring] at h19
  rw [mul_pow, pow_right_comm, show (10 : ZMod 29)^14 = -1 by decide,
    show (-(b : ZMod 29))^14 = (b : ZMod 29)^14 by ring] at h29
  have sa := digit_sign ⟨a, ha'⟩ (by exact ha.ne')
  have sb := digit_sign ⟨b, hb'⟩ (by exact hb.ne')
  dsimp only at sa sb
  rcases sa with ⟨sa,ta⟩ | ⟨sa,ta⟩ <;> rcases sb with ⟨sb,tb⟩ | ⟨sb,tb⟩ <;>
    rw [sa,sb] at h19 <;> rw [ta,tb] at h29 <;>
    rcases Nat.even_or_odd k with he|ho <;>
    first | (rw [he.neg_one_pow] at h19 h29; revert h19 h29; decide)
          | (rw [ho.neg_one_pow] at h19 h29; revert h19 h29; decide)

theorem sparse_run (a b c t r : ℕ) (ha : 0 < a) (ha' : a < 10) (hb : 0 < b)
    (hb' : b < 10) (hc : 0 < c) (hc' : c < 10)
    (h : ∀ i ≤ r, Nat.Prime (a*(b*10^t+c)*10^i+1)) : r < 29 := by
  by_contra! hr
  obtain ⟨h₁,h₂⟩ := long_run_dvd hr h
  have p : Nat.Prime 19 := by norm_num
  have q : Nat.Prime 29 := by norm_num
  exact no_double_divisor b c t hb hb' hc hc' ⟨
    (p.dvd_mul.mp h₁).resolve_left (Nat.not_dvd_of_pos_of_lt ha (by omega)),
    (q.dvd_mul.mp h₂).resolve_left (Nat.not_dvd_of_pos_of_lt ha (by omega))⟩

-- For a decimal word consisting of three nonzero digits separated by zero
-- strings, the length of each zero string is bounded independently of the other.
theorem three_gaps (a b c x y : ℕ) (ha : 0 < a) (ha' : a < 10) (hb : 0 < b)
    (hb' : b < 10) (hc : 0 < c) (hc' : c < 10)
    (hm : IsPrimeProductive ((a*10^(1+x)+b)*10^(1+y)+c)) : x < 29 ∧ y < 29 := by
  have h10 : 10 ≤ 10^(1+y) := Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ 1+y by omega)
  have htail : b * 10^(1+y) + c < 10^((1+y+1)) := by
    rw [pow_succ]
    have hl := Nat.mul_le_mul_right (10^(1+y)) (show b ≤ 9 by omega)
    omega
  constructor
  · have he : (a*10^(1+x)+b)*10^(1+y)+c =
        a*10^(1+y+1+x)+(b*10^(1+y)+c) := by
      rw [show 1+y+1+x = 1+x+(1+y) by omega, pow_add 10 (1+x)]
      ring
    rw [he] at hm
    exact sparse_run a b c (1+y) x ha ha' hb hb' hc hc'
      (fun i hi => block_prime a _ (1+y+1) x i ha (by omega) htail hi hm)
  · apply sparse_run c a b (1+x) y hc hc' ha ha' hb hb'
    intro i hi
    rw [mul_comm c]
    exact block_prime _ _ 1 y i (by positivity) (by decide) hc' hi hm

-- K below is the product of the primes up to 151 and the primes 197,
-- 283 and 547. Its divisibility into 547 factorial is checked independently.
-- Each sieve test is necessary, including for the small prime exceptions.
-- The three digit choices leave at most 29 by 29 possible gap lengths.
set_option synthInstance.maxSize 5000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem finite_sieve :
    let K : ℕ := 6871298799245280242092838879321385587814220552810262610248436702270
    let valid := fun n : ℕ => (n ≤ 547 ∧ n.gcd 210 = 1) ∨ n.gcd K = 1
    let run := fun z k : ℕ => ∀ i < min (k+1) 8, valid (z*10^i+1)
    let cert := fun a b c : ℕ => ∀ x : ℕ, x < 29 →
      valid ((a*10^(1+x)+b)*c+1) → ∀ y : ℕ, y < 29 →
      valid (a*(b*10^(1+y)+c)+1) →
      valid ((a*10^(1+x)+b)*10^(1+y)+c+1) →
      run ((a*10^(1+x)+b)*c) y →
      run (a*(b*10^(1+y)+c)) x →
      (a*10^(1+x)+b)*10^(1+y)+c ≤ 65002
    ∀ a < 9, ∀ b < 9, ∀ c < 10, (c = 2 ∨ c = 6 ∨ c = 8) → cert (1+a) (1+b) c := by
  dsimp only
  intro a ha b hb c hc h
  rcases h with rfl | rfl | rfl <;> revert hb b <;> interval_cases a <;> decide +kernel

set_option maxRecDepth 4096 in
theorem prime_sieve {n : ℕ} (hp : n.Prime) (hn : 7 < n) :
    (n ≤ 547 ∧ n.gcd 210 = 1) ∨
    n.gcd 6871298799245280242092838879321385587814220552810262610248436702270 = 1 := by
  have h (k t : ℕ) (hk : k ∣ t.factorial) (ht : t < n) : n.gcd k = 1 :=
    (hp.coprime_iff_not_dvd.mpr fun hnk => ht.not_ge (hp.dvd_factorial.mp (hnk.trans hk))).gcd_eq_one
  by_cases hc : n ≤ 547
  · exact Or.inl ⟨hc, h 210 7 (by decide) hn⟩
  · exact Or.inr (h _ 547 (by decide +kernel) (by omega))

theorem three_digit_bound (a b c x y : ℕ) (ha : 0 < a) (ha' : a < 10) (hb : 0 < b)
    (hb' : b < 10) (hc : 0 < c) (hc' : c < 10)
    (hm : IsPrimeProductive ((a*10^(1+x)+b)*10^(1+y)+c)) :
    (a*10^(1+x)+b)*10^(1+y)+c ≤ 65002 := by
  have hc₀ : c = 2 ∨ c = 6 ∨ c = 8 := by
    have hp := hm.1
    rw [show 1+y = y+1 by omega, pow_succ, ← mul_assoc] at hp
    have hpos : 0 < (a * 10^(1+x) + b) * 10^y := by positivity
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    have hne : c ≠ 4 := by
      intro h
      have hd : 5 ∣ (a*10^(1+x)+b)*10^y*10+c+1 :=
        ⟨(a*10^(1+x)+b)*10^y*2+1, by omega⟩
      have := (Nat.dvd_prime hp).mp hd
      omega
    omega
  obtain ⟨hx,hy⟩ := three_gaps a b c x y ha ha' hb hb' hc hc' hm
  have hy10 : 10 ≤ 10^(1+y) := Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ 1+y by omega)
  have hx10 : 10 ≤ 10^(1+x) := Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ 1+x by omega)
  have htail : b * 10^(1+y) + c < 10^((1+y+1)) := by
    rw [pow_succ]
    have hl := Nat.mul_le_mul_right (10^(1+y)) (show b ≤ 9 by omega)
    omega
  have he : (a*10^(1+x)+b)*10^(1+y)+c =
        a*10^(1+y+1+x)+(b*10^(1+y)+c) := by
    rw [show 1+y+1+x = 1+x+(1+y) by omega, pow_add 10 (1+x)]
    ring
  have hL : 10 ≤ a*(b*10^(1+y)+c) := le_trans
    ((hy10.trans (Nat.le_mul_of_pos_left _ hb)).trans (Nat.le_add_right _ _))
    (Nat.le_mul_of_pos_left _ ha)
  have hR : 10 ≤ (a*10^(1+x)+b)*c := le_trans
    ((hx10.trans (Nat.le_mul_of_pos_left _ ha)).trans (Nat.le_add_right _ _))
    (Nat.le_mul_of_pos_right _ hc)
  have hM : 10 ≤ (a*10^(1+x)+b)*10^(1+y)+c :=
    (hy10.trans (Nat.le_mul_of_pos_left _ (by positivity))).trans (Nat.le_add_right _ _)
  have right := fun i hi => block_prime _ _ 1 y i (by positivity) (by decide) hc' hi hm
  have left := fun i hi => block_prime a _ (1+y+1) x i ha (by omega) htail hi (he ▸ hm)
  have hs := finite_sieve (a-1) (by omega) (b-1) (by omega) c hc' hc₀
  rw [show 1+(a-1) = a by omega, show 1+(b-1) = b by omega] at hs
  refine hs x hx ?_ y hy ?_ (prime_sieve hm.1 (by omega)) ?_ ?_
  · exact prime_sieve (by simpa using right 0 (by omega)) (by omega)
  · exact prime_sieve (by simpa using left 0 (by omega)) (by omega)
  · intro i hi
    refine prime_sieve (right i (by omega)) ?_
    have := Nat.le_mul_of_pos_right ((a*10^(1+x)+b)*c) (show 0 < 10^i by positivity)
    omega
  · intro i hi
    refine prime_sieve (left i (by omega)) ?_
    have := Nat.le_mul_of_pos_right (a*(b*10^(1+y)+c)) (show 0 < 10^i by positivity)
    omega

theorem three_digit_max_attained : IsPrimeProductive 65002 := by
  constructor
  · norm_num
  intro i hi hlen
  have hpow := (Nat.lt_digits_length_iff (by decide : 1 < 10) 65002).mp hlen
  have hi5 : i < 5 := by
    by_contra! hg
    have ht : (10:ℕ)^5 ≤ 65002 := (Nat.pow_le_pow_right (by decide) hg).trans hpow
    norm_num at ht
  interval_cases i <;> norm_num

-- Strip trailing zeros, then the rightmost remaining nonzero digit.
theorem strip_digit (n : ℕ) (hn : 0 < n) :
    ∃ y a b : ℕ, 0 < b ∧ b < 10 ∧ n = 10^y * (10*a + b) ∧
      ((Nat.digits 10 n).filter (· != 0)).length =
        ((Nat.digits 10 a).filter (· != 0)).length + 1 := by
  obtain ⟨y,u,hnd,hu⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 10 (by decide)
  have hpos : 0 < u := Nat.pos_of_ne_zero (by intro h; simp [h] at hnd)
  have hrem : u % 10 ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  refine ⟨y,u/10,u%10,by omega,by omega,by rw [Nat.div_add_mod,hu],?_⟩
  have hz : (List.replicate y (0 : ℕ)).filter (· != 0) = [] := by simp
  rw [hu, Nat.digits_base_pow_mul (by decide) hpos, List.filter_append, hz,
    Nat.digits_def' (by decide) hpos]
  simp [hrem]

theorem many_digits {m : ℕ} (hm : IsPrimeProductive m) (hbig : 65002 < m) :
    4 ≤ ((Nat.digits 10 m).filter (· != 0)).length := by
  by_contra! hsmall
  have h1 : (m / 10 * (m % 10) + 1).Prime := by
    have h := hm.2 1 (by decide)
      ((Nat.lt_digits_length_iff (by decide : 1 < 10) m).mpr (by norm_num; omega))
    simpa using h
  have hc0 : m % 10 ≠ 0 := by intro h; exact h1.ne_one (by simp [h])
  rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < m)] at hsmall
  simp [hc0] at hsmall
  obtain ⟨y,p,b,hb,hb',he,hcount⟩ := strip_digit (m/10) (by omega)
  let c := m % 10
  have hc : 0 < c := Nat.pos_of_ne_zero hc0
  have hc' : c < 10 := Nat.mod_lt _ (by decide)
  have hm' : m = (10*p+b)*10^(1+y)+c := by
    calc
      m = 10*(m/10) + c := (Nat.div_add_mod m 10).symm
      _ = _ := by rw [he, pow_add, pow_one]; ring
  by_cases hp : p = 0
  · rw [hp, mul_zero, zero_add] at hm'
    have hy := two_digit_bound b c y hb hb' hc' (hm' ▸ hm)
    have hle : 10^(1+y) ≤ 1000 := Nat.pow_le_pow_right (by decide : 0 < 10) (show 1+y ≤ 3 by omega)
    have ht := Nat.mul_le_mul (show b ≤ 9 by omega) hle
    omega
  obtain ⟨x,u,a,ha,ha',hep,hcount'⟩ := strip_digit p (by omega)
  have hu : u = 0 := by
    by_contra hu
    obtain ⟨_,_,_,_,_,_,hne⟩ := strip_digit u (by omega)
    omega
  rw [hu, mul_zero, zero_add] at hep
  rw [hep, show 10 * (10^x * a) = a * 10^(1+x) by rw [pow_add, pow_one]; ring] at hm'
  exact hbig.not_ge (hm' ▸ three_digit_bound a b c x y ha ha' hb hb' hc hc' (hm' ▸ hm))

-- Four nonzero digits. A very long gap would force both products in
-- wide_products to divide the coefficient. The next two tables preclude
-- this, using different moduli for 2+2 digits and for 1+3 digits.
-- For 2+2, the common period is 1344, and 65041 squared is smaller than
-- 20674517629. For 1+3, reduce the two exponents in stages mod 16, 112,
-- then 336. Each divisibility test prunes the next pair of residues.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem two_gcd_table : ∀ a < 9, ∀ b < 9, ∀ i < 1344,
    Nat.gcd 20674517629 ((1+a)*10^i+(1+b)) ≤ 65041 := by
  intro a ha
  interval_cases a <;> decide +kernel

set_option synthInstance.maxSize 5000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem three_sieve_table : ∀ a < 9, ∀ b < 9, ∀ c < 9, ∀ u < 16, ∀ v < 16,
    17 ∣ (1+a)*10^u + (1+b)*10^v + (1+c) →
    ∀ s < 7, ∀ t < 7,
    3277 ∣ (1+a)*10^(u+16*s) + (1+b)*10^(v+16*t) + (1+c) →
    ∀ i < 3, ∀ j < 3,
    ¬337 ∣ (1+a)*10^(u+16*s+112*i) + (1+b)*10^(v+16*t+112*j) + (1+c) := by
  intro a ha
  interval_cases a <;> decide +kernel

theorem reduced_power {p k : ℕ} (h : 10^k ≡ 1 [MOD p]) (x : ℕ) :
    10^x ≡ 10^(x%k) [MOD p] := by
  have hh := (h.pow (x/k)).mul_left (10^(x%k))
  rw [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at hh
  exact hh

theorem double_gcd (a b i : ℕ) (ha : 0 < a) (ha' : a < 10)
    (hb : 0 < b) (hb' : b < 10) :
    Nat.gcd 20674517629 (a*10^i+b) ≤ 65041 := by
  have hper : 10^1344 ≡ 1 [MOD 20674517629] := by decide +kernel
  have hred := ((reduced_power hper i).mul_left a).add_right b
  rw [Nat.gcd_comm, hred.gcd_eq, Nat.gcd_comm]
  have hh := two_gcd_table (a-1) (by omega) (b-1) (by omega) (i%1344) (by omega)
  rwa [show 1+(a-1) = a by omega, show 1+(b-1) = b by omega] at hh

theorem two_by_two (a b c d i j : ℕ) (ha : 0 < a) (ha' : a < 10)
    (hb : 0 < b) (hb' : b < 10) (hc : 0 < c) (hc' : c < 10)
    (hd : 0 < d) (hd' : d < 10) :
    ¬20674517629 ∣ (a*10^i+b)*(c*10^j+d) := by
  intro h
  have hbound := Nat.mul_le_mul (double_gcd a b i ha ha' hb hb')
    (double_gcd c d j hc hc' hd hd')
  have hdvd : 20674517629 ∣ Nat.gcd 20674517629 (a*10^i+b) * Nat.gcd 20674517629 (c*10^j+d) :=
    dvd_mul_gcd_of_dvd_mul (dvd_gcd_mul_of_dvd_mul h)
  have hpositive := Nat.gcd_pos_of_pos_left (a*10^i+b) (by decide : 0 < 20674517629)
  have hpositive' := Nat.gcd_pos_of_pos_left (c*10^j+d) (by decide : 0 < 20674517629)
  have := Nat.le_of_dvd (Nat.mul_pos hpositive hpositive') hdvd
  omega

-- 18773933 = 17 * (29 * 113) * 337. The subgroup periods needed at
-- these three stages divide 16, 112, 336 respectively.
theorem triple_missing (a b c x y : ℕ) (ha : 0 < a) (ha' : a < 10)
    (hb : 0 < b) (hb' : b < 10) (hc : 0 < c) (hc' : c < 10) :
    ¬18773933 ∣ a*10^x + b*10^y + c := by
  intro h
  have hmod (p k : ℕ) (hd : p ∣ 18773933) (hper : 10^k ≡ 1 [MOD p]) :
      p ∣ a*10^(x%k) + b*10^(y%k) + c := by
    have he := (((reduced_power hper x).mul_left a).add ((reduced_power hper y).mul_left b)).add_right c
    exact (he.dvd_iff dvd_rfl).mp (hd.trans h)
  have h17 := hmod 17 16 (by decide) (by decide)
  have h29 := hmod 3277 112 (by decide) (by decide +kernel)
  have h337 := hmod 337 336 (by decide) (by decide +kernel)
  have hs := three_sieve_table (a-1) (by omega) (b-1) (by omega) (c-1) (by omega)
  rw [show 1+(a-1) = a by omega, show 1+(b-1) = b by omega, show 1+(c-1) = c by omega] at hs
  specialize hs (x%16) (by omega) (y%16) (by omega) h17
  have hde (n : ℕ) : n % 16 + 16*(n/16%7) = n % 112 := by omega
  have hde' (n : ℕ) : n % 112 + 112*(n/112%3) = n % 336 := by omega
  specialize hs (x/16%7) (by omega) (y/16%7) (by omega)
  rw [hde, hde] at hs
  specialize hs h29 (x/112%3) (by omega) (y/112%3) (by omega)
  rw [hde', hde'] at hs
  exact hs h337

-- 20674517629 = 29 * 97 * 113 * 193 * 337.
-- To handle four nonzero digits use six primes for which 10 generates
-- the nonzero residues, and start at exponent 3 to skip small equalities.
theorem force_wide {p c r : ℕ} (hp : 1 < p) (hmax : p ≤ 337)
    (hcover : ∀ a < p, a ≠ 0 → ∃ i < p-1, p ∣ a * 10^(i+3) + 1)
    (hr : 338 ≤ r) (h : ∀ i ≤ r, Nat.Prime (c*10^i+1)) : p ∣ c := by
  by_contra hnd
  have hc := (h 0 (by omega)).two_le
  norm_num at hc
  obtain ⟨i,hlt,hi⟩ := hcover (c%p) (Nat.mod_lt _ (by omega))
    (fun hz => hnd (Nat.dvd_of_mod_eq_zero hz))
  have he : c ≡ c % p [MOD p] := (Nat.mod_modEq _ _).symm
  have hd : p ∣ c * 10^(i+3)+1 :=
    Nat.modEq_zero_iff_dvd.mp (((he.mul_right _).add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr hi))
  have hp' := h (i+3) (by omega)
  have heq := (Nat.dvd_prime hp').mp hd |>.resolve_left (by omega)
  have hg : 1000 ≤ c * 10^(i+3) := calc
    1000 = 10^3 := by decide
    _ ≤ 10^(i+3) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem wide_products {c r : ℕ} (hr : 338 ≤ r)
    (h : ∀ i ≤ r, Nat.Prime (c*10^i+1)) : 18773933 ∣ c ∧ 20674517629 ∣ c := by
  have h17 : 17 ∣ c := force_wide (by decide) (by decide) (by decide +kernel) hr h
  have h29 : 29 ∣ c := force_wide (by decide) (by decide) (by decide +kernel) hr h
  have h97 : 97 ∣ c := force_wide (by decide) (by decide) (by decide +kernel) hr h
  have h113 : 113 ∣ c := force_wide (by decide) (by decide) (by decide +kernel) hr h
  have h193 : 193 ∣ c := force_wide (by decide) (by decide) (by decide +kernel) hr h
  have h337 : 337 ∣ c := force_wide (by decide) (by decide) (by decide +kernel) hr h
  have h₁ : 17*29 ∣ c := (by decide : Nat.Coprime 17 29).mul_dvd_of_dvd_of_dvd h17 h29
  have h₂ : 113*337 ∣ c := (by decide : Nat.Coprime 113 337).mul_dvd_of_dvd_of_dvd h113 h337
  have h₃ : 97*193 ∣ c := (by decide : Nat.Coprime 97 193).mul_dvd_of_dvd_of_dvd h97 h193
  have h₄ : 29*(97*193) ∣ c := (by decide : Nat.Coprime 29 (97*193)).mul_dvd_of_dvd_of_dvd h29 h₃
  exact ⟨(by decide : Nat.Coprime (17*29) (113*337)).mul_dvd_of_dvd_of_dvd h₁ h₂,
    (by decide : Nat.Coprime (29*(97*193)) (113*337)).mul_dvd_of_dvd_of_dvd h₄ h₂⟩

theorem outer_gap (a b c d i j r : ℕ) (ha : 0 < a) (ha' : a < 10)
    (hb : 0 < b) (hb' : b < 10) (hc : 0 < c) (hc' : c < 10)
    (hd : 0 < d) (hd' : d < 10)
    (h : ∀ t ≤ r, Nat.Prime (a*((b*10^i+c)*10^j+d)*10^t+1)) : r < 338 := by
  by_contra! hr
  have hv := (wide_products hr h).1
  have had : ∀ n < 9, Nat.Coprime 18773933 (1+n) := by decide
  have ha0 := had (a-1) (by omega)
  rw [show 1+(a-1)=a by omega] at ha0
  have hdvd := ha0.dvd_of_dvd_mul_left hv
  rw [add_mul, mul_assoc, ← pow_add] at hdvd
  exact triple_missing b c d (i+j) j hb hb' hc hc' hd hd' hdvd

theorem middle_gap (a b c d i j r : ℕ) (ha : 0 < a) (ha' : a < 10)
    (hb : 0 < b) (hb' : b < 10) (hc : 0 < c) (hc' : c < 10)
    (hd : 0 < d) (hd' : d < 10)
    (h : ∀ t ≤ r, Nat.Prime ((a*10^i+b)*(c*10^j+d)*10^t+1)) : r < 338 := by
  by_contra! hr
  exact two_by_two a b c d i j ha ha' hb hb' hc hc' hd hd' (wide_products hr h).2

theorem merge_block (a b c k y : ℕ) :
    (a*10^(1+y)+b)*10^k+c = a*10^(k+1+y)+(b*10^k+c) := by
  rw [show k+1+y = 1+y+k by omega, pow_add 10 (1+y)]
  ring

theorem grow_block (a b k : ℕ) (ha : a < 10) (hb : b < 10^k) : a*10^k+b < 10^(k+1) := by
  rw [pow_succ]
  have := Nat.mul_le_mul_right (10^k) (show a ≤ 9 by omega)
  omega

theorem four_gaps (a b c d x y z : ℕ) (ha : 0 < a) (ha' : a < 10)
    (hb : 0 < b) (hb' : b < 10) (hc : 0 < c) (hc' : c < 10)
    (hd : 0 < d) (hd' : d < 10)
    (hm : IsPrimeProductive (((a*10^(1+x)+b)*10^(1+y)+c)*10^(1+z)+d)) :
    x < 338 ∧ y < 338 ∧ z < 338 := by
  have hdz : d < 10^(1+z) := hd'.trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ 1+z by omega))
  have hcd := grow_block c d (1+z) hc' hdz
  have hbc : (b*10^(1+y)+c)*10^(1+z)+d < 10^(1+z+1+y+1) := by
    rw [merge_block]
    exact grow_block _ _ _ hb' (hcd.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have hm' := hm
  rw [merge_block _ c d (1+z) y] at hm'
  refine ⟨?_,?_,?_⟩
  · rw [merge_block a b _ _ x, ← merge_block b c d (1+z) y] at hm'
    apply outer_gap a b c d (1+y) (1+z) x ha ha' hb hb' hc hc' hd hd'
    exact fun i hi => block_prime a _ (1+z+1+y+1) x i ha (by omega) hbc hi hm'
  · apply middle_gap a b c d (1+x) (1+z) y ha ha' hb hb' hc hc' hd hd'
    exact fun i hi => block_prime _ _ (1+z+1) y i (by positivity) (by omega) hcd hi hm'
  · apply outer_gap d a b c (1+x) (1+y) z hd hd' ha ha' hb hb' hc hc'
    intro i hi
    rw [mul_comm d]
    exact block_prime _ _ 1 z i (by positivity) (by decide) hd' hi hm

theorem append_limited {m n k d : ℕ} (hm : m < 10^n) (hk : k < 338) (hd : d < 10) :
    m*10^(1+k)+d < 10^(n+338) := by
  have hi : 10 ≤ 10^338 := Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ 338 by decide)
  calc
    _ ≤ m*10^338+d := Nat.add_le_add_right
      (Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by decide) (by omega))) d
    _ < (m+1)*10^338 := by rw [add_mul,one_mul]; exact Nat.add_lt_add_left (hd.trans_le hi) _
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ hm

-- Combining the sparse exclusions, any exception to five nonzero digits is
-- bounded by a single explicit (large) search interval.
theorem at_least_five {m : ℕ} (hm : IsPrimeProductive m) (hbig : 10^1015 ≤ m) :
    5 ≤ ((Nat.digits 10 m).filter (· != 0)).length := by
  have hlarge : 65002 < m := (show 65002 < (10:ℕ)^5 by decide).trans_le
    ((Nat.pow_le_pow_right (by decide) (by decide : 5 ≤ 1015)).trans hbig)
  have hmin := many_digits hm hlarge
  by_contra! hsmall
  have h1 : (m / 10 * (m % 10) + 1).Prime := by
    have h := hm.2 1 (by decide)
      ((Nat.lt_digits_length_iff (by decide : 1 < 10) m).mpr (by norm_num; omega))
    simpa using h
  have hd0 : m % 10 ≠ 0 := by intro h; exact h1.ne_one (by simp [h])
  rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < m)] at hsmall hmin
  simp [hd0] at hsmall hmin
  obtain ⟨z,p,c,hc,hc',hep,hlen⟩ := strip_digit (m/10) (by omega)
  have hp : 0 < p := by
    by_contra! h
    rw [show p = 0 by omega, Nat.digits_zero] at hlen
    simp at hlen
    omega
  obtain ⟨y,q,b,hb,hb',heq,hlen'⟩ := strip_digit p hp
  have hq : 0 < q := by
    by_contra! h
    rw [show q = 0 by omega, Nat.digits_zero] at hlen'
    simp at hlen'
    omega
  obtain ⟨x,u,a,ha,ha',heu,hlen''⟩ := strip_digit q hq
  have hu : u = 0 := by
    by_contra hu
    obtain ⟨_,_,_,_,_,_,hne⟩ := strip_digit u (by omega)
    omega
  let d := m % 10
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  have hd' : d < 10 := Nat.mod_lt _ (by decide)
  have hm' : m = ((a*10^(1+x)+b)*10^(1+y)+c)*10^(1+z)+d := by
    calc
      m = 10*(m/10)+d := (Nat.div_add_mod m 10).symm
      _ = _ := by rw [hep,heq,heu,hu]; simp only [pow_add,pow_one]; ring
  obtain ⟨hx,hy,hz⟩ := four_gaps a b c d x y z ha ha' hb hb' hc hc' hd hd' (hm' ▸ hm)
  have hupp := append_limited (append_limited (append_limited (n := 1) ha' hx hb') hy hc') hz hd'
  exact hbig.not_gt (hm' ▸ hupp)

-- The remaining two questions concern numbers with at least five
-- nonzero digits. The parity argument below is a general counting lemma.
open Finset ArithmeticFunction

-- Bernoulli separates the perfect and imperfect parity scores by a factor of four.
theorem amplify {n : ℕ} (hn : 0 < n) : 2 ≤ (((n : ℚ) + 1) / n) ^ n := by
  have hp : (0 : ℚ) < n := by exact_mod_cast hn
  have hb := one_add_mul_le_pow (a := 1 / (n : ℚ)) (by linarith [show 0 < 1 / (n : ℚ) by positivity]) n
  rw [show (n : ℚ) * (1 / n) = 1 by field_simp, show 1 + 1 / (n : ℚ) = (n + 1) / n by field_simp] at hb
  norm_num at hb
  exact hb

theorem attenuate {n : ℕ} (hn : 0 < n) {x : ℚ} (hx : 0 ≤ x) (h : x ≤ (n : ℚ) - 1) :
    (x / n) ^ n ≤ 1/2 := by
  have hp : (0 : ℚ) < n := by exact_mod_cast hn
  have hmul : ((n : ℚ) + 1) / n * (x / n) ≤ 1 := by
    rw [div_mul_div_comm, div_le_iff₀ (by positivity : (0:ℚ) < n * (n : ℚ))]
    nlinarith [mul_le_mul_of_nonneg_left h (show (0:ℚ) ≤ n + 1 by positivity)]
  have hpow := pow_le_pow_left₀ (by positivity) hmul n
  rw [one_pow, mul_pow] at hpow
  have hprod := (mul_le_mul_of_nonneg_right (amplify hn) (show 0 ≤ (x / n) ^ n by positivity)).trans hpow
  linarith

theorem full_moment {d : ℕ} (hd : 0 < d) :
    (10 : ℚ)^d ≤ ((2 * (d : ℚ) / ↑(2*d-1)) ^ (2*d-1)) ^ (4*d) := by
  have hr := amplify (n := 2*d-1) (by omega)
  rw [show ((↑(2*d-1) : ℚ)+1) = 2 * d by
        rw [Nat.cast_sub (by omega : 1 ≤ 2*d)]; push_cast; ring] at hr
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hr (4*d))
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) d

theorem deficient_moment {d s : ℕ} (hs : s < d) :
    ((2 * (s : ℚ) / ↑(2*d-1)) ^ (2*d-1)) ^ (4*d) ≤ 1/2 := by
  have hbound : 2 * (s : ℚ) ≤ (↑(2*d-1) : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*d)]
    push_cast
    have hs' : (s : ℚ) + 1 ≤ d := by exact_mod_cast hs
    linarith
  have hr := attenuate (n := 2*d-1) (by omega) (by positivity) hbound
  have hpow := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 1/2) (by norm_num)
    (by omega : 1 ≤ 4*d)
  rw [pow_one] at hpow
  exact (pow_le_pow_left₀ (by positivity) hr (4*d)).trans hpow

-- A cumulative lower bound plus arbitrarily many candidates rules out a finite
-- exceptional set. This works without any density or growth rate assumption.
theorem mean_forces_infinitude (P Q : ℕ → Prop) [DecidablePred P] (w : ℕ → ℚ)
    (hw : ∀ m, 0 ≤ w m)
    (hs : ∀ m, P m → ¬Q m → w m ≤ 1/2)
    (hinf : {m | P m}.Infinite)
    (havg : ∀ B : ℕ, ∃ N > B,
        (((range N).filter P).card : ℚ) ≤ ∑ m ∈ (range N).filter P, w m) :
    {m | Q m}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  by_contra! hbad
  obtain ⟨L, hL⟩ := exists_nat_gt (2 * ∑ m ∈ range (B+1), w m)
  obtain ⟨t, ht, htL⟩ := hinf.exists_subset_card_eq L
  obtain ⟨b, hb⟩ := t.exists_nat_subset_range
  obtain ⟨N, hN, hsum⟩ := havg b
  let S := (range N).filter P
  have htS : t ⊆ S := by
    intro m hm
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp (hb hm)).trans hN), ht hm⟩
  have hsize : (L : ℚ) ≤ S.card := by exact_mod_cast (htL ▸ card_le_card htS : L ≤ S.card)
  have hsmall : ∑ m ∈ S with m ≤ B, w m ≤ ∑ m ∈ range (B+1), w m := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro m hm
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hm).2)
    · exact fun m _ _ => hw m
  have hlarge : ∑ m ∈ S with ¬ m ≤ B, w m ≤ (S.card : ℚ) * (1/2) := by
    calc
      _ ≤ ∑ _m ∈ S with ¬ _m ≤ B, (1/2 : ℚ) := by
        apply sum_le_sum
        intro m hm
        obtain ⟨hmS, hmB⟩ := mem_filter.mp hm
        exact hs m (mem_filter.mp hmS).2 (fun hq => hmB (hbad m hq))
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le S _) (by norm_num)
  change (S.card : ℚ) ≤ ∑ m ∈ S, w m at hsum
  rw [← sum_filter_add_sum_filter_not S (fun m => m ≤ B)] at hsum
  linarith

theorem mean_of_infinitude (P Q : ℕ → Prop) [DecidablePred P] (w : ℕ → ℚ)
    (hw : ∀ m, 0 ≤ w m)
    (hq : ∀ m, Q m → P m ∧ (m : ℚ) + 1 ≤ w m)
    (hinf : {m | Q m}.Infinite) :
    {m | P m}.Infinite ∧ ∀ B : ℕ, ∃ N > B,
        (((range N).filter P).card : ℚ) ≤ ∑ m ∈ (range N).filter P, w m := by
  refine ⟨hinf.mono (fun m hm => (hq m hm).1), ?_⟩
  intro B
  obtain ⟨m, hm, hB⟩ := hinf.exists_gt B
  obtain ⟨hp, hmom⟩ := hq m hm
  refine ⟨m+1, by omega, ?_⟩
  have hc := card_filter_le (range (m+1)) P
  rw [card_range] at hc
  refine le_trans (by exact_mod_cast hc : (((range (m+1)).filter P).card : ℚ) ≤ m + 1) ?_
  exact hmom.trans (single_le_sum (f := w) (fun i _ => hw i)
    (mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩))

-- At or above 10^1015 there must be five or more nonzero digits. On this smaller
-- search space the simultaneous almost-prime problem allows each test to give
-- either a prime or a product of two primes, including a square.
def H1 : Prop :=
  let q := fun m i : ℕ => if i = 0 then m+1 else (m / 10^i) * (m % 10^i) + 1
  {m : ℕ | 0 < m ∧ 5 ≤ ((Nat.digits 10 m).filter (· != 0)).length ∧ ∀ i < (Nat.digits 10 m).length,
    cardFactors (q m i) = 1 ∨ cardFactors (q m i) = 2}.Infinite

-- A separate parity problem. For d digits, s counts the negative Liouville
-- signs. Ask that a normalized high moment have mean at least one along a
-- cofinal sequence of initial intervals, without requiring a positive density.
def H2 : Prop :=
  let q := fun m i : ℕ => if i = 0 then m+1 else (m / 10^i) * (m % 10^i) + 1
  let d := fun m : ℕ => (Nat.digits 10 m).length
  let P := fun m : ℕ => 0 < m ∧ 5 ≤ ((Nat.digits 10 m).filter (· != 0)).length ∧ ∀ i < d m,
    cardFactors (q m i) = 1 ∨ cardFactors (q m i) = 2
  let s := fun m : ℕ => ((range (d m)).filter fun i => liouville (q m i) = -1).card
  let w := fun m : ℕ => ((2 * (s m : ℚ) / ↑(2*d m-1)) ^ (2*d m-1)) ^ (4*d m)
  ∀ B : ℕ, ∃ N > B, (((range N).filter P).card : ℚ) ≤ ∑ m ∈ (range N).filter P, w m

theorem parity_criterion : {m : ℕ | IsPrimeProductive m}.Infinite ↔ H1 ∧ H2 := by
  let q := fun m i : ℕ => if i = 0 then m+1 else (m / 10^i) * (m % 10^i) + 1
  let d := fun m : ℕ => (Nat.digits 10 m).length
  let P := fun m : ℕ => 0 < m ∧ 5 ≤ ((Nat.digits 10 m).filter (· != 0)).length ∧ ∀ i < d m,
    cardFactors (q m i) = 1 ∨ cardFactors (q m i) = 2
  let s := fun m : ℕ => ((range (d m)).filter fun i => liouville (q m i) = -1).card
  let w := fun m : ℕ => ((2 * (s m : ℚ) / ↑(2*d m-1)) ^ (2*d m-1)) ^ (4*d m)
  have hd : ∀ m, 0 < m → 0 < d m := by
    intro m hm
    exact (Nat.lt_digits_length_iff (by decide : 1 < 10) m).mpr (by rw [pow_zero]; omega)
  let Q := fun m : ℕ => IsPrimeProductive m ∧ 5 ≤ ((Nat.digits 10 m).filter (· != 0)).length
  have hQI : {m : ℕ | IsPrimeProductive m}.Infinite ↔ {m | Q m}.Infinite := by
    constructor
    · intro h
      apply Set.infinite_of_forall_exists_gt
      intro B
      obtain ⟨m, hm, hgt⟩ := h.exists_gt (max B (10^1015))
      exact ⟨m, ⟨hm, at_least_five hm (by omega)⟩, by omega⟩
    · exact fun h => h.mono (fun _ hm => hm.1)
  rw [hQI]
  have hchar : ∀ m, Q m ↔ P m ∧ s m = d m := by
    intro m
    have hcard : s m = d m ↔ ∀ i < d m, liouville (q m i) = -1 := by
      simpa only [card_range, mem_range] using
        (card_filter_eq_iff (s := range (d m)) (p := fun i => liouville (q m i) = -1))
    rw [hcard]
    constructor
    · rintro ⟨hm, hfive⟩
      have h1 := hm.1.two_le
      have hc : ∀ i < d m, (q m i).Prime := by
        intro i hi
        by_cases hiz : i = 0
        · simpa [q,hiz] using hm.1
        · simpa [q,hiz] using hm.2 i (by omega) hi
      refine ⟨⟨by omega, hfive, fun i hi => Or.inl (cardFactors_apply_prime (hc i hi))⟩, ?_⟩
      intro i hi
      rw [liouville_apply (hc i hi).ne_zero, cardFactors_apply_prime (hc i hi), pow_one]
    · rintro ⟨⟨hm, hfive, hf⟩, hl⟩
      refine ⟨?_, hfive⟩
      have hc : ∀ i < d m, (q m i).Prime := by
        intro i hi
        rcases hf i hi with h | h
        · exact cardFactors_eq_one_iff_prime.mp h
        · have hq : q m i ≠ 0 := by unfold q; split <;> omega
          have he := hl i hi
          rw [liouville_apply hq, h] at he
          norm_num at he
      refine ⟨by simpa [q] using hc 0 (hd m hm), ?_⟩
      intro i hi hi'
      simpa [q,show i ≠ 0 by omega] using hc i hi'
  have hw : ∀ m, 0 ≤ w m := by intro m; unfold w; positivity
  constructor
  · apply mean_of_infinitude P Q w hw
    intro m hm
    obtain ⟨hp, he⟩ := (hchar m).mp hm
    refine ⟨hp, ?_⟩
    unfold w
    rw [he]
    refine le_trans ?_ (full_moment (hd m hp.1))
    exact_mod_cast (Nat.lt_base_pow_length_digits (m := m) (by decide : 1 < 10))
  · rintro ⟨h1, h2⟩
    refine mean_forces_infinitude P Q w hw ?_ h1 h2
    intro m hp hnp
    have hne : s m ≠ d m := fun he => hnp ((hchar m).mpr ⟨hp,he⟩)
    have hle : s m ≤ d m := by
      unfold s
      exact (card_filter_le _ _).trans_eq (card_range _)
    exact deficient_moment (lt_of_le_of_ne hle hne)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a089395.main := by
  exact fun h₁ h₂ => parity_criterion.mpr ⟨h₁, h₂⟩

end OMA.R_oeis_a089395_R2
