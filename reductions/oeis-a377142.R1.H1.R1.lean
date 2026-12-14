import OMAReductions.R_oeis_a377142_R1
import Mathlib.NumberTheory.Fermat
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @The-Little-Bee
namespace OMA.R_oeis_a377142_R1_H1_R1

open OMA.S_oeis_a377142

/-- The totient equation forces the odd neighbour of twice a term to be
a power of a prime congruent to three modulo four. -/
def H1 : Prop :=
  ∀ m : ℕ, T m → ∃ r e : ℕ, r.Prime ∧ r % 4 = 3 ∧ 0 < e ∧ 2 * m - 1 = r ^ e

/-- Exclude the remaining even exponents. Any such m would refute the
prime-power conjecture, since m is squarefree with at least four prime
factors. Conversely, the reduction below puts every counterexample here. -/
def H2 : Prop :=
  ¬ ∃ m r e : ℕ, r.Prime ∧ r % 48 = 43 ∧ 8 ≤ e ∧ Even e ∧ ¬ 3 ∣ e ∧
    2 * m = r ^ e + 1 ∧
    r ^ (e - 1) * (r - 1) + 2 = 2 * (2 * m).totient ∧
    4 * e ∣ r ^ (e - 1) * (r - 1) + 2 ∧
    Squarefree m ∧
    (∀ p : ℕ, p.Prime → p ∣ m → r < p ∧ p % 3 = 2) ∧
    ∃ p q t u : ℕ, p.Prime ∧ q.Prime ∧ t.Prime ∧ u.Prime ∧ p*q*t*u ∣ m

/-- When the neighbour is prime, the odd part of m must be one. -/
theorem prime_neighbour {m : ℕ} (hm : T m) (hp : (2 * m - 1).Prime) :
    ∃ q : ℕ, q.Prime ∧ m = 2 ^ (q - 1) := by
  obtain ⟨hmpos, heq⟩ := hm
  rw [Nat.totient_prime hp] at heq
  have hphi : (2 * m).totient = m := by omega
  obtain ⟨k, b, hodd, hmb⟩ := Nat.exists_eq_two_pow_mul_odd hmpos.ne'
  have hcop : (2 ^ (k + 1)).Coprime b :=
    (Nat.coprime_two_left.mpr hodd).pow_left _
  have hdouble : 2 * m = 2 ^ (k + 1) * b := by rw [hmb, pow_succ', mul_assoc]
  rw [hdouble, Nat.totient_mul hcop, Nat.totient_prime_pow_succ Nat.prime_two,
    hmb] at hphi
  have hbphi : b.totient = b := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) k)
    simpa using hphi
  have hb : b = 1 := by
    have hbpos : 0 < b := by obtain ⟨u, hu⟩ := hodd; omega
    by_contra h
    exact (Nat.totient_lt b (by omega)).ne hbphi
  have hm2 : m = 2 ^ k := by simpa [hb] using hmb
  have hmersenne : (2 ^ (k + 1) - 1).Prime := by
    simpa only [hm2, pow_succ'] using hp
  have hnotone : k + 1 ≠ 1 := by
    rintro h
    rw [h] at hmersenne
    exact Nat.not_prime_one (by simpa only [pow_one] using hmersenne)
  exact ⟨k + 1, (Nat.prime_of_pow_sub_one_prime hnotone hmersenne).2, by simpa using hm2⟩

/-- The divisors of a proper divisor b already account for b in the sum of
the totients of the divisors of m. The term at m is additional. -/
private theorem totient_add_divisor_le {m b : ℕ} (hm : 0 < m) (hd : b ∣ m) (hlt : b < m) :
    m.totient + b ≤ m := by
  have hbpos : 0 < b := Nat.pos_of_dvd_of_pos hd hm
  have hnot : m ∉ b.divisors := fun h =>
    hlt.not_ge (Nat.le_of_dvd hbpos (Nat.dvd_of_mem_divisors h))
  have sub : insert m b.divisors ⊆ m.divisors := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hib
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hm.ne'⟩
    · exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hib).trans hd, hm.ne'⟩
  have bound : (insert m b.divisors).sum Nat.totient ≤ m.divisors.sum Nat.totient :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  simpa only [Finset.sum_insert hnot, Nat.sum_totient] using bound

/-- A square neighbour forces m to be prime: otherwise its largest proper
divisor would already exceed the whole deficit m - φ(m). -/
theorem square_neighbour {m r : ℕ} (hm : T m) (hr : r.Prime) (hmod : r % 4 = 3)
    (hsquare : 2 * m - 1 = r ^ 2) : m = 5 := by
  obtain ⟨hmpos, heq⟩ := hm
  have doubled : 2 * m = r ^ 2 + 1 := by omega
  have modd : Odd m := by
    obtain ⟨u, hru⟩ : ∃ u : ℕ, r = 4 * u + 3 := ⟨r / 4, by omega⟩
    rw [hru] at doubled
    exact ⟨4 * u ^ 2 + 6 * u + 2, by nlinarith⟩
  rw [hsquare, Nat.totient_prime_pow_succ hr 1, pow_one, Nat.totient_two_mul_of_odd modd] at heq
  have rid : r * (r - 1) + r = r ^ 2 := by
    calc
      r * (r - 1) + r = r * ((r - 1) + 1) := by ring
      _ = r ^ 2 := by rw [Nat.sub_add_cancel hr.one_le, pow_two]
  have deficit : 2 * m + 1 = 2 * m.totient + r := by omega
  have hm2 : 1 < m := by nlinarith [Nat.pow_le_pow_left (by omega : 3 ≤ r) 2]
  have mprime : m.Prime := by
    by_contra h
    let a := m.minFac
    let b := m / a
    have ha : 1 < a := (Nat.minFac_prime hm2.ne').one_lt
    have hab : a * b = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
    have hbd : b ∣ m := ⟨a, hab.symm.trans (Nat.mul_comm a b)⟩
    have hblt : b < m := Nat.div_lt_self hmpos ha
    have hbound := totient_add_divisor_le hmpos hbd hblt
    have hsmall : 2 * b < r := by omega
    have habLe : a ≤ b := by
      have hs : a * a ≤ a * b := by
        calc
          a * a = a ^ 2 := (pow_two a).symm
          _ ≤ m := Nat.minFac_sq_le_self hmpos h
          _ = a * b := hab.symm
      exact Nat.le_of_mul_le_mul_left hs (by omega)
    have mLe : m ≤ b ^ 2 := by
      calc
        m = a * b := hab.symm
        _ ≤ b * b := Nat.mul_le_mul_right b habLe
        _ = b ^ 2 := (pow_two b).symm
    nlinarith [Nat.pow_le_pow_left hsmall.le 2]
  rw [Nat.totient_prime mprime] at deficit
  have : r = 3 := by omega
  subst r
  norm_num at doubled
  omega

private theorem totient_mult_bound (k n : ℕ) : (k * n).totient ≤ k * n.totient := by
  induction k using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    rw [mul_assoc, mul_assoc]
    by_cases hd : p ∣ a * n
    · rw [Nat.totient_mul_of_prime_of_dvd hp hd]
      exact Nat.mul_le_mul_left _ ih
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp hd]
      exact Nat.mul_le_mul (Nat.sub_le _ _) ih

/-- An odd prime factor of twice a candidate exceeds the base of its
    neighbouring prime power. -/
theorem odd_factor_gt_base {m r e p : ℕ} (hr : r.Prime) (he : 0 < e)
    (hm : 2 * m = r ^ e + 1)
    (hφ : r ^ (e - 1) * (r - 1) + 2 = 2 * (2 * m).totient)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2 * m) : r < p := by
  have hpm : p ∣ m := (hp.dvd_mul.mp hd).resolve_left
    (fun h => hp2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one))
  obtain ⟨k, hk⟩ := hpm
  have hn : 2 * m = k * (2 * p) := by rw [hk]; ac_rfl
  have hbound := totient_mult_bound k (2 * p)
  rw [← hn, Nat.totient_two_mul_of_odd (hp.odd_of_ne_two hp2), Nat.totient_prime hp] at hbound
  set u := r ^ (e - 1) with hu
  have hpow : r ^ e = u * r := by
    rw [hu, ← pow_succ, Nat.sub_add_cancel he]
  rw [hpow] at hm
  have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr.one_le
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  have hur : u * (r - 1) + u = u * r := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, hr1]
  have hkp : k * (p - 1) + k = k * p := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, hp1]
  have hm' : m = k * p := hk.trans (Nat.mul_comm p k)
  have hdef : 2 * k < u := by omega
  by_contra! hle
  have hlow := Nat.mul_le_mul_left (2 * k) hle
  have hhigh := Nat.mul_le_mul_right r hdef.le
  nlinarith

/-- Multiplication by r modulo r^e+1 has exact order 2e. -/
theorem twice_exp_dvd_totient {r e : ℕ} (hr : 1 < r) (he : 0 < e) :
    2 * e ∣ (r ^ e + 1).totient := by
  let n := r ^ e + 1
  let x : ZMod n := r
  have hn : 1 < n := by dsimp [n]; have := pow_pos (by omega : 0 < r) e; omega
  have : NeZero n := ⟨by omega⟩
  have hx : x ^ e = -1 := by
    apply eq_neg_of_add_eq_zero_left
    change (r : ZMod n) ^ e + 1 = 0
    rw [← Nat.cast_pow, ← Nat.cast_one, ← Nat.cast_add]
    exact ZMod.natCast_self n
  have hperiod : orderOf x ∣ 2 * e := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hx]
    simp
  have hpos := Nat.pos_of_dvd_of_pos hperiod (by omega)
  have hexact : orderOf x = 2 * e := by
    by_contra h
    obtain ⟨k, hk⟩ := hperiod
    have hk2 : 2 ≤ k := by
      rcases k with _ | k
      · simp at hk; omega
      · rcases k with _ | k
        · simp at hk; omega
        · omega
    have hhalf : orderOf x ≤ e := by
      have := Nat.mul_le_mul_left (orderOf x) hk2
      omega
    have hlt : r ^ orderOf x < n :=
      Nat.lt_succ_of_le (Nat.pow_le_pow_right (by omega) hhalf)
    have heq : r ^ orderOf x ≡ 1 [MOD n] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa only [Nat.cast_pow, Nat.cast_one, x] using pow_orderOf_eq_one x
    change r ^ orderOf x % n = 1 % n at heq
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hn] at heq
    exact (Nat.one_lt_pow (by omega) hr).ne' heq
  have hc : r.Coprime n := (Nat.coprime_pow_left_iff he _ _).mp (by
    dsimp [n]
    simp)
  let u := ZMod.unitOfCoprime r hc
  have hu : u ^ n.totient = 1 := by
    rw [← ZMod.card_units_eq_totient n]
    exact pow_card_eq_one
  rw [← hexact]
  apply orderOf_dvd_of_pow_eq_one
  simpa only [Units.val_pow_eq_pow_val, Units.val_one, u, ZMod.coe_unitOfCoprime, x]
    using congrArg (fun a : (ZMod n)ˣ => (a : ZMod n)) hu

theorem mersenne_of_odd_exponent (r e : ℕ) (hr : r.Prime) (hmod : r % 4 = 3)
    (he : Odd e) (large : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ r ^ e + 1 → r < p) :
    ∃ a : ℕ, a.Prime ∧ r + 1 = 2 ^ a := by
  have hd : r + 1 ∣ r ^ e + 1 := by
    simpa only [one_pow] using he.nat_add_dvd_pow_add_pow r 1
  have hpowers := Nat.eq_prime_pow_of_unique_prime_dvd (p := 2)
    (Nat.succ_ne_zero r) (by
      intro p hp hpd
      by_contra hne
      have hbig := large p hp hne (hpd.trans hd)
      have hsmall := Nat.le_of_dvd (Nat.succ_pos r) hpd
      have hodd := hp.eq_two_or_odd.resolve_left hne
      omega)
  let a := (r + 1).primeFactorsList.length
  change r + 1 = 2 ^ a at hpowers
  have ha : a ≠ 1 := by
    intro hh
    rw [hh, pow_one] at hpowers
    omega
  have hr' : 2 ^ a - 1 = r := by omega
  exact ⟨a, (Nat.prime_of_pow_sub_one_prime ha (hr' ▸ hr)).2, hpowers⟩

/-- Every proper power-of-two divisor of a positive integer divides its totient.
For an even cofactor use the next power of two. For an odd cofactor greater
than one, the missing factor of two comes from its even totient. -/
private theorem proper_two_pow_dvd_totient {a n : ℕ} (ha : 0 < a)
    (hd : 2 ^ a ∣ n) (hlt : 2 ^ a < n) : 2 ^ a ∣ n.totient := by
  obtain ⟨b, rfl⟩ := hd
  have hb : 1 < b := by
    by_contra h
    exact hlt.not_ge (by simpa using Nat.mul_le_mul_left (2 ^ a) (Nat.le_of_not_gt h))
  rcases Nat.even_or_odd b with he | ho
  · have hd : 2 ^ (a + 1) ∣ 2 ^ a * b := by
      rw [pow_succ]
      exact Nat.mul_dvd_mul_left _ (even_iff_two_dvd.mp he)
    have h := Nat.totient_dvd_of_dvd hd
    rw [Nat.totient_prime_pow_succ Nat.prime_two] at h
    simpa using h
  · have hc := (Nat.coprime_two_left.mpr ho).pow_left a
    have hb' : 2 < b := by obtain ⟨k, hk⟩ := ho; omega
    have hdiv := even_iff_two_dvd.mp (Nat.totient_even hb')
    cases a with
    | zero => omega
    | succ k =>
      rw [Nat.totient_mul hc, Nat.totient_prime_pow_succ Nat.prime_two, pow_succ]
      simpa using Nat.mul_dvd_mul_left (2 ^ k) hdiv

/-- For odd e > 1, the Mersenne condition makes r+1 a proper power-of-two
divisor of N = r^e+1. The identity r·2φ(N) = (r−1)N + (r+1)
then forces 2(r+1) to divide r+1. -/
theorem no_odd_exponent (r e : ℕ) (hr : r.Prime) (hmod : r % 4 = 3)
    (he : 2 ≤ e) (odd : Odd e) (hmers : ∃ a : ℕ, a.Prime ∧ r + 1 = 2 ^ a)
    (eqn : r ^ (e - 1) * (r - 1) + 2 = 2 * (r ^ e + 1).totient) : False := by
  obtain ⟨a, ha, hpow⟩ := hmers
  have hd : r + 1 ∣ r ^ e + 1 := by
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow r 1
  have hlt : r + 1 < r ^ e + 1 := by
    have h := Nat.pow_lt_pow_right hr.one_lt (show 1 < e by omega)
    rw [pow_one] at h
    omega
  have ht : r + 1 ∣ (r ^ e + 1).totient := by
    rw [hpow] at hd hlt ⊢
    exact proper_two_pow_dvd_totient ha.pos hd hlt
  have ident : r * (2 * (r ^ e + 1).totient) = (r - 1) * (r ^ e + 1) + (r + 1) := by
    have hp : r * r ^ (e - 1) = r ^ e := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [← eqn]
    nlinarith [Nat.sub_add_cancel hr.one_le, congrArg (fun x => x * (r - 1)) hp]
  have left : 2 * (r + 1) ∣ r * (2 * (r ^ e + 1).totient) :=
    dvd_mul_of_dvd_right (Nat.mul_dvd_mul_left _ ht) _
  have right : 2 * (r + 1) ∣ (r - 1) * (r ^ e + 1) :=
    Nat.mul_dvd_mul (by omega) hd
  rw [ident] at left
  have := Nat.le_of_dvd (Nat.succ_pos r) ((Nat.dvd_add_right right).mp left)
  omega

/-- For a squarefree number prime to three, each prime contributes either
zero or one modulo three to the product giving its totient. -/
private theorem totient_mod_three (n : ℕ) (sq : Squarefree n) (h3 : ¬ 3 ∣ n) :
    n.totient % 3 ≠ 2 := by
  induction n using induction_on_primes with
  | zero => simp at h3
  | one => decide
  | prime_mul p k hp ih =>
    have hpk : ¬ p ∣ k := fun h =>
      Nat.squarefree_iff_prime_squarefree.mp sq p hp (mul_dvd_mul dvd_rfl h)
    have hp3 : ¬ 3 ∣ p := fun h => h3 (dvd_mul_of_dvd_left h k)
    have hk3 : ¬ 3 ∣ k := fun h => h3 (dvd_mul_of_dvd_right h p)
    have sqk : Squarefree k := fun a ha => sq a (ha.trans (dvd_mul_left k p))
    have ht := ih sqk hk3
    have := hp.two_le
    rw [Nat.totient_mul_of_prime_of_not_dvd hp hpk, Nat.mul_mod]
    rcases (show (p - 1) % 3 = 0 ∨ (p - 1) % 3 = 1 by omega) with h | h <;>
      simp [h, ht]

private theorem even_power_mod {r e k : ℕ} (ev : Even e) (h : r * r ≡ 1 [MOD k]) :
    r ^ e ≡ 1 [MOD k] := by
  obtain ⟨t, rfl⟩ := ev
  rw [← two_mul, pow_mul, pow_two]
  simpa only [one_pow] using h.pow t

/-- For an even exponent the entire even neighbour is squarefree. A repeated
prime would divide both that neighbour and its totient, hence also r+1. -/
theorem even_neighbour_squarefree (m r e : ℕ) (hr : r.Prime) (he : 4 ≤ e)
    (ev : Even e) (hm : 2 * m = r ^ e + 1)
    (eqn : r ^ (e - 1) * (r - 1) + 2 = 2 * (2 * m).totient)
    (large : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 2 * m → r < p) :
    Squarefree (2 * m) := by
  have odd : Odd r := hr.odd_of_ne_two (by
    rintro rfl
    have : 2 ∣ 2 ^ e := dvd_pow_self _ (by omega)
    omega)
  have rmod : r * r ≡ 1 [MOD 4] := by
    obtain ⟨k, hk⟩ := odd
    change r * r % 4 = 1
    rw [Nat.mul_mod]
    rcases (show r % 4 = 1 ∨ r % 4 = 3 by omega) with h | h <;> rw [h]
  have emod := even_power_mod ev rmod
  change r ^ e % 4 = 1 at emod
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hsq
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have hd : p ∣ 2 * m := (dvd_mul_right p p).trans hsq
  have ht : p ∣ (2 * m).totient := by
    apply dvd_trans _ (Nat.totient_dvd_of_dvd hsq)
    rw [Nat.totient_mul_of_prime_of_dvd hp dvd_rfl]
    exact dvd_mul_right _ _
  have hpow : r * r ^ (e - 1) = r ^ e := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ e)]
  have hid : (2 * m) * (r - 1) + (r + 1) = r * (2 * (2 * m).totient) := by
    rw [← eqn, hm, ← hpow]
    have h₁ := Nat.sub_add_cancel hr.one_le
    generalize r - 1 = u at h₁ ⊢
    rw [← h₁]
    ring
  have hdiv : p ∣ r + 1 := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left hd (r - 1))).mp
    rw [hid]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ht 2) r
  have lt := large p hp hp2 hd
  have le := Nat.le_of_dvd (Nat.succ_pos r) hdiv
  obtain ⟨a, ha⟩ := odd
  obtain ⟨b, hb⟩ := hp.odd_of_ne_two hp2
  omega

theorem squarefree_and_mod (m r e : ℕ) (hr : r.Prime) (he : 4 ≤ e) (ev : Even e)
    (hm : 2 * m = r ^ e + 1)
    (eqn : r ^ (e - 1) * (r - 1) + 2 = 2 * (2 * m).totient)
    (large : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 2 * m → r < p) :
    Squarefree m ∧ r % 3 ≠ 2 := by
  have sq := even_neighbour_squarefree m r e hr he ev hm eqn large
  refine ⟨fun a ha => sq a (ha.trans (dvd_mul_left m 2)), ?_⟩
  intro bad
  have hmod : r * r ≡ 1 [MOD 3] := by
    change r * r % 3 = 1
    rw [Nat.mul_mod, bad]
  have powmod := even_power_mod ev hmod
  change r ^ e % 3 = 1 at powmod
  have ht := totient_mod_three _ sq (by omega)
  have hpow : r * r ^ (e - 1) = r ^ e := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ e)]
  rw [← hpow, Nat.mul_mod, bad] at powmod
  have hmod' : (r ^ (e - 1) * (r - 1)) % 3 = 2 := by
    rw [Nat.mul_mod, show (r - 1) % 3 = 1 by omega, mul_one, Nat.mod_mod]
    omega
  omega

/-- With two distinct prime factors, the totient equation determines their sum.
Both factors are at least r+2, so their product is too large for that sum. -/
theorem not_semiprime (m r e : ℕ) (hr : r.Prime) (hmod : r % 4 = 3) (he : 4 ≤ e)
    (hm : 2 * m = r ^ e + 1) (odd : Odd m) (sf : Squarefree m)
    (eqn : r ^ (e - 1) * (r - 1) + 2 = 2 * (2 * m).totient)
    (large : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 2 * m → r < p) :
    ¬m.Prime ∧ ¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p * q := by
  let u := r ^ (e - 1)
  have hu : r ^ 3 ≤ u := Nat.pow_le_pow_right hr.pos (by omega)
  have hr3 : 3 ≤ r := by omega
  have hu3 : 3 < u := lt_of_lt_of_le (by
    exact lt_of_lt_of_le (by decide : 3 < 3 ^ 3) (Nat.pow_le_pow_left hr3 3)) hu
  have prod : 2 * m = u * r + 1 := by
    rw [hm, show u * r = r ^ e by
      unfold u
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
  have split : u * (r - 1) + u = u * r := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hr.one_le]
  rw [Nat.totient_two_mul_of_odd odd] at eqn
  have deficit : 2 * m + 1 = 2 * m.totient + u := by
    change u * (r - 1) + 2 = _ at eqn
    omega
  constructor
  · intro hp
    rw [Nat.totient_prime hp] at deficit
    omega
  · rintro ⟨p, q, hp, hq, hpq⟩
    have gap (a : ℕ) (ha : a.Prime) (hd : a ∣ m) : r + 2 ≤ a := by
      have ne : a ≠ 2 := by
        intro h
        subst a
        obtain ⟨k, hk⟩ := odd
        omega
      have gt := large a ha ne (hd.trans (dvd_mul_left m 2))
      obtain ⟨k, hk⟩ := ha.odd_of_ne_two ne
      omega
    have gp := gap p hp ⟨q, hpq⟩
    have gq := gap q hq ⟨p, hpq.trans (mul_comm p q)⟩
    have ne : p ≠ q := by
      rintro rfl
      exact hp.not_isUnit (sf p (hpq ▸ dvd_rfl))
    rw [hpq, Nat.totient_mul ((Nat.coprime_primes hp hq).mpr ne),
      Nat.totient_prime hp, Nat.totient_prime hq] at deficit
    have sum : 2 * (p + q) = u + 1 := by
      have mul : p * q = (p - 1 + 1) * (q - 1 + 1) := by
        rw [Nat.sub_add_cancel hp.one_le, Nat.sub_add_cancel hq.one_le]
      nlinarith [Nat.sub_add_cancel hp.one_le, Nat.sub_add_cancel hq.one_le]
    have bound : (r + 2) * (p + q) ≤ p * q + (r + 2)^2 := by
      obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le gp
      obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le gq
      rw [ha, hb]
      nlinarith [Nat.zero_le (a * b)]
    have upper : 2 * u ≤ 2 * r^2 + 7 * r + 7 := by
      nlinarith [congrArg (fun x => (r + 2) * x) sum]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hr3
    rw [hk] at hu upper
    nlinarith [Nat.zero_le (k ^ 3)]

theorem odd_half_of_even_exponent {m r e : ℕ} (hmod : r % 4 = 3)
    (ev : Even e) (hm : 2 * m = r ^ e + 1) : Odd m := by
  obtain ⟨k, hk⟩ := ev
  have hr : r ≡ 3 [MOD 4] := hmod
  have sq : r ^ 2 ≡ 1 [MOD 4] := (hr.pow 2).trans (by decide)
  have h := sq.pow k
  rw [← pow_mul, one_pow, two_mul, ← hk] at h
  change r ^ e % 4 = 1 at h
  rw [Nat.odd_iff]
  omega

/-- Three nontrivial odd coprime factors force eight to divide the totient.
For even e, reducing the defining equation modulo sixteen now fixes r mod 16. -/
private theorem base_residue {r e : ℕ} (hmod : r % 4 = 3) (he : 4 ≤ e)
    (ev : Even e) (hd : 16 ∣ r ^ (e - 1) * (r - 1) + 2) : r % 16 = 11 := by
  obtain ⟨k, hk⟩ : ∃ k, e - 1 = 2 * k + 1 := ⟨(e - 2) / 2, by rw [Nat.even_iff] at ev; omega⟩
  have sq : r ^ 2 ≡ 1 [MOD 8] := by
    have t : r % 8 = 3 ∨ r % 8 = 7 := by omega
    rcases t with h|h
    · exact ((show r ≡ 3 [MOD 8] from h).pow 2).trans (by decide)
    · exact ((show r ≡ 7 [MOD 8] from h).pow 2).trans (by decide)
  have h := (sq.pow k).mul_right r
  rw [← pow_mul, ← pow_succ, ← hk, one_pow, one_mul] at h
  change r ^ (e - 1) % 8 = r % 8 at h
  have z := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mod, Nat.mul_mod] at z
  have vals : ∀ a b c : Fin 16, a.val % 4 = 3 → b.val % 8 = a.val % 8 →
      c.val + 1 = a.val → (b.val * c.val % 16 + 2 % 16) % 16 = 0 → a.val = 11 := by
    decide
  exact vals ⟨r % 16, by omega⟩ ⟨r ^ (e - 1) % 16, by omega⟩
    ⟨(r - 1) % 16, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) z

/-- Extract three prime divisors. Reduction modulo three forces another
nontrivial factor, so the fourth power is already too small. -/
theorem four_factors (m r e : ℕ) (hr : r.Prime) (hmod : r % 4 = 3)
    (he : 4 ≤ e) (ev : Even e) (hm : 2 * m = r ^ e + 1) (odd : Odd m)
    (sf : Squarefree m) (hthree : r % 3 ≠ 2)
    (eqn : r ^ (e - 1) * (r - 1) + 2 = 2 * (2 * m).totient)
    (large : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 2 * m → r < p)
    (four : 4 * e ∣ r ^ (e - 1) * (r - 1) + 2)
    (np : ¬m.Prime) (ns : ¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p * q) :
    r % 48 = 43 ∧ 8 ≤ e ∧ ¬3 ∣ e ∧
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 2) ∧
    ∃ p q t u : ℕ, p.Prime ∧ q.Prime ∧ t.Prime ∧ u.Prime ∧ p*q*t*u ∣ m := by
  have mp : 1 < m := by have := Nat.one_lt_pow (by omega : e ≠ 0) hr.one_lt; omega
  have big (p : ℕ) (hp : p.Prime) (d : p ∣ m) : r < p := by
    have ne : p ≠ 2 := by
      intro h
      subst p
      rw [Nat.odd_iff] at odd
      omega
    exact large p hp ne (dvd_mul_of_dvd_right d 2)
  obtain ⟨p, hp, a, ha⟩ := Nat.exists_prime_and_dvd mp.ne'
  have da : a ∣ m := ⟨p, by rw [ha, mul_comm]⟩
  have ap := Nat.pos_of_dvd_of_pos da (by omega : 0 < m)
  obtain ⟨q, hq, b, hb⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 from by
    intro h; rw [h, mul_one] at ha; exact np (ha.symm ▸ hp))
  have db : b ∣ m := (show b ∣ a from ⟨q, by rw [hb, mul_comm]⟩).trans da
  have bp := Nat.pos_of_dvd_of_pos db (by omega : 0 < m)
  have bn : b ≠ 1 := by
    intro h; rw [h, mul_one] at hb; exact ns ⟨p,q,hp,hq,by rw [ha,hb]⟩
  obtain ⟨t, ht, c, hc⟩ := Nat.exists_prime_and_dvd bn
  have dp : p ∣ m := ⟨a,ha⟩
  have dq : q ∣ m := (show q ∣ a from ⟨b,hb⟩).trans da
  have dt : t ∣ m := (show t ∣ b from ⟨c,hc⟩).trans db
  have lp := big p hp dp
  have lq := big q hq dq
  have lt' := big t ht dt
  have tb := Nat.le_of_dvd bp (show t ∣ b from ⟨c,hc⟩)
  have div8 : 8 ∣ m.totient := by
    have ca := Nat.coprime_of_squarefree_mul (show Squarefree (p*a) by rwa [← ha])
    have cb := Nat.coprime_of_squarefree_mul (show Squarefree (q*b) by
      rw [← hb]
      exact fun x hx => sf x (hx.trans da))
    rw [ha, Nat.totient_mul ca, hb, Nat.totient_mul cb]
    exact mul_dvd_mul (Nat.totient_even (by omega : 2 < p)).two_dvd
      (mul_dvd_mul (Nat.totient_even (by omega : 2 < q)).two_dvd
        (Nat.totient_even (by omega : 2 < b)).two_dvd)
  rw [Nat.totient_two_mul_of_odd odd] at eqn
  have mod16 := base_residue hmod he ev (by rw [eqn]; exact mul_dvd_mul_left 2 div8)
  have r3 : r % 3 = 1 := by
    have nd : ¬3 ∣ r := fun h => ((Nat.dvd_prime hr).mp h).elim (by omega) (by omega)
    omega
  have m3 : m % 3 = 1 := by
    have h := (show r ≡ 1 [MOD 3] from r3).pow e
    rw [one_pow] at h
    change r ^ e % 3 = 1 at h
    omega
  have nd : ¬3 ∣ r ^ (e - 1) * (r - 1) + 2 := by
    have h := dvd_mul_of_dvd_right (by omega : 3 ∣ r - 1) (r ^ (e - 1))
    omega
  have ne3 : ¬3 ∣ e := fun h => nd ((dvd_mul_of_dvd_right h 4).trans four)
  have residue (v : ℕ) (hv : v.Prime) (dv : v ∣ m) : v % 3 = 2 := by
    have h0 : ¬3 ∣ v := fun h => (by have := h.trans dv; omega)
    have h1 : ¬3 ∣ v - 1 := by
      intro h
      have d := Nat.totient_dvd_of_dvd dv
      rw [Nat.totient_prime hv] at d
      exact nd (eqn.symm ▸ dvd_mul_of_dvd_right (h.trans d) 2)
    omega
  have cn : c ≠ 1 := by
    intro h
    have mm : m = p * (q * t) := by rw [ha,hb,hc,h,mul_one]
    have x : m ≡ 2 * (2 * 2) [MOD 3] := by
      rw [mm]
      exact (show p ≡ 2 [MOD 3] from residue p hp dp).mul
        ((show q ≡ 2 [MOD 3] from residue q hq dq).mul (residue t ht dt))
    change m % 3 = 2 at x
    omega
  obtain ⟨u, hu, du⟩ := Nat.exists_prime_and_dvd cn
  have prod : p*q*t*u ∣ m := by
    rw [ha,hb,hc,mul_assoc p q t,mul_assoc p (q*t) u,mul_assoc q t u]
    exact mul_dvd_mul_left p (mul_dvd_mul_left q (mul_dvd_mul_left t du))
  have lu := big u hu ((dvd_mul_left u (p*q*t)).trans prod)
  have low : r^4 ≤ m := by
    calc
      _ = r*r*r*r := by ring
      _ ≤ p*q*t*u := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul lp.le lq.le) lt'.le) lu.le
      _ ≤ m := Nat.le_of_dvd (by omega) prod
  have e4 : e ≠ 4 := by intro h; subst e; omega
  rw [Nat.even_iff] at ev
  exact ⟨by omega, by omega, ne3, residue, p,q,t,u,hp,hq,ht,hu,prod⟩

theorem main : H1 → H2 → OMA.R_oeis_a377142_R1.H1 := by
  intro structureBound proper m hm
  obtain ⟨r, e, hr, hmod, he, hn⟩ := structureBound m hm
  by_cases h : e = 1
  · have hnprime : (2 * m - 1).Prime := by simpa [hn, h] using hr
    obtain ⟨q, hq, hm2⟩ := prime_neighbour hm hnprime
    exact ⟨2, q, Nat.prime_two, hq, hm2⟩
  · by_cases hs : e = 2
    · have hm5 := square_neighbour hm hr hmod (by simpa [hs] using hn)
      exact ⟨5, 2, by decide, by decide, by simpa using hm5⟩
    · have hpos := hm.1
      have doubled : 2 * m = r ^ e + 1 := by omega
      have eqn : r ^ (e - 1) * (r - 1) + 2 = 2 * (2 * m).totient := by
        rw [← Nat.totient_prime_pow hr he, ← hn]
        exact hm.2
      have large (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2 * m) : r < p :=
        odd_factor_gt_base hr he doubled eqn hp hp2 hd
      have orderBound := twice_exp_dvd_totient hr.one_lt he
      rw [← doubled] at orderBound
      have four : 4 * e ∣ r ^ (e - 1) * (r - 1) + 2 := by
        rw [eqn]
        simpa [← mul_assoc] using Nat.mul_dvd_mul_left 2 orderBound
      have ev : Even e := by
        apply Nat.not_odd_iff_even.mp
        intro odd
        have mers := mersenne_of_odd_exponent r e hr hmod odd (by rwa [← doubled])
        exact no_odd_exponent r e hr hmod (by omega) odd mers (by rwa [← doubled])
      have ge : 4 ≤ e := by rw [Nat.even_iff] at ev; omega
      have odd := odd_half_of_even_exponent hmod ev doubled
      obtain ⟨sf, mod3⟩ := squarefree_and_mod m r e hr ge ev doubled eqn large
      obtain ⟨np, ns⟩ := not_semiprime m r e hr hmod ge doubled odd sf eqn large
      obtain ⟨mod48, bound, nd, residues, factors⟩ :=
        four_factors m r e hr hmod ge ev doubled odd sf mod3 eqn large four np ns
      exfalso
      refine proper ⟨m, r, e, hr, mod48, bound, ev, nd, doubled, eqn, four, sf, ?_, factors⟩
      intro p hp dp
      have ne : p ≠ 2 := by
        intro h
        subst p
        rw [Nat.odd_iff] at odd
        omega
      exact ⟨large p hp ne (dvd_mul_of_dvd_right dp 2), residues p hp dp⟩

/-- The remaining exclusion is necessary as well as sufficient once H1 is
available. A squarefree prime power must itself be prime. -/
theorem necessary (conjecture : OMA.R_oeis_a377142_R1.H1) : H2 := by
  rintro ⟨m, r, e, hr, _, he, _, _, hm, eqn, _, sf, _, p, q, t, u, hp, hq, ht, hu, hd⟩
  have pos : 0 < m := by omega
  have member : T m := by
    refine ⟨pos, ?_⟩
    rw [show 2 * m - 1 = r ^ e by omega, Nat.totient_prime_pow hr (by omega)]
    exact eqn
  obtain ⟨v, w, hv, hw, hpow⟩ := conjecture m member
  have hw2 := hw.two_le
  have exp : w - 1 = 1 := by
    by_contra h
    have dv : v * v ∣ m := by
      rw [hpow, ← pow_two]
      exact pow_dvd_pow v (by omega)
    exact Nat.squarefree_iff_prime_squarefree.mp sf v hv dv
  rw [exp, pow_one] at hpow
  have prime : m.Prime := hpow.symm ▸ hv
  have pd : p ∣ m := ((dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_right p q) t) u)).trans hd
  have pm := ((Nat.dvd_prime prime).mp pd).resolve_left hp.ne_one
  have le := Nat.le_of_dvd pos hd
  have gt : p < p*q*t*u := by
    calc
      _ < p*q := (by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos)
      _ ≤ p*q*t := Nat.le_mul_of_pos_right _ ht.pos
      _ ≤ p*q*t*u := Nat.le_mul_of_pos_right _ hu.pos
  omega

end OMA.R_oeis_a377142_R1_H1_R1
