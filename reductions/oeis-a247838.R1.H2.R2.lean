import OMAReductions.R_oeis_a247838_R1
import Mathlib

/-!
# A247838: multiplicative-order restrictions in the odd prime-power case

If the geometric sum of length (d>1) in base (x>1) is a divisor of
a power of an odd prime (q), its length is exactly the multiplicative
order of (x modulo q) and is prime. In the residue-one case the lifting
the exponent lemma makes the valuation of the sum equal to that of
(d), which contradicts the fact that the sum is strictly larger.
Any extra factor in the length above the multiplicative order would
give another geometric sum in a base congruent to one.

Apply this to every prime-power factor of (k) using multiplicativity.
A candidate also requires that the outer repunit length be prime and
coprime to (q-1). If (k) is even, the component at 2 forces (q)
to be Mersenne. Its prime exponent is odd and therefore (q is 1 modulo 3).
This eliminates the entire (e=2) case for even (k) as well as
every case in which (q-1) is a power of two.

The prerequisite reduction is by @loopstudioapp. @anywheredoor's
#168858 addresses the same step through conditional repunit
classifications. Here the restrictions on each order and the
exclusion of even inputs with exponent two are unconditional.
-/

namespace OMA.R_oeis_a247838_R1_H2_R2
open Finset ArithmeticFunction

private def repunit (x d : ℕ) : ℕ := ∑ i ∈ range d, x ^ i

private lemma length_lt_repunit {x d : ℕ} (hx : 1 < x) (hd : 1 < d) :
    d < repunit x d := by
  have hmem : 1 ∈ range d := mem_range.mpr hd
  calc
    d = ∑ i ∈ range d, (1 : ℕ) := by simp
    _ < repunit x d := by
      unfold repunit
      apply sum_lt_sum (fun i _ => Nat.one_le_pow i x hx.le)
      exact ⟨1, hmem, by simpa⟩

private lemma repunit_pos {x : ℕ} (hx : 1 < x) {d : ℕ} (hd : 0 < d) :
    0 < repunit x d := by
  rcases eq_or_lt_of_le (show 1 ≤ d by omega) with he | he
  · simp [← he, repunit]
  · exact hd.trans (length_lt_repunit hx he)

private lemma repunit_mul_length {x : ℕ} (hx : 1 < x) (a b : ℕ) :
    repunit x (a * b) = repunit x a * repunit (x ^ a) b := by
  have h (y d : ℕ) (hy : 1 ≤ y) : repunit y d * (y - 1) = y ^ d - 1 := by
    exact geom_sum_mul_of_one_le hy d
  apply Nat.eq_of_mul_eq_mul_right (show 0 < x - 1 by omega)
  calc
    repunit x (a * b) * (x - 1) = x ^ (a * b) - 1 := h x (a * b) hx.le
    _ = repunit (x ^ a) b * (x ^ a - 1) := by
      rw [pow_mul, h (x ^ a) b (Nat.one_le_pow a x hx.le)]
    _ = (repunit x a * repunit (x ^ a) b) * (x - 1) := by
      rw [← h x a hx.le]
      ac_rfl

private lemma repunit_dvd {x a d : ℕ} (hx : 1 < x) (h : a ∣ d) :
    repunit x a ∣ repunit x d := by
  obtain ⟨b, rfl⟩ := h
  exact ⟨repunit (x ^ a) b, repunit_mul_length hx a b⟩

private lemma q_dvd_of_repunit_dvd {q x d E : ℕ} (hq : q.Prime) (hx : 1 < x)
    (hd : 1 < d) (h : repunit x d ∣ q ^ E) :
    q ∣ repunit x d := by
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hq).mp h
  have hb0 : b ≠ 0 := by
    intro he
    rw [he, pow_zero] at hb
    have := length_lt_repunit hx hd
    omega
  exact hb ▸ dvd_pow_self _ hb0

private lemma repunit_dvd_not_one_mod {q x d E : ℕ} (hq : q.Prime) (ho : Odd q)
    (hx : 1 < x) (hd : 1 < d) (h : repunit x d ∣ q ^ E) :
    (x : ZMod q) ≠ 1 := by
  let : Fact q.Prime := ⟨hq⟩
  intro h1
  have hx0 : ¬ q ∣ x := by
    rw [← ZMod.natCast_eq_zero_iff, h1]
    exact one_ne_zero
  have hxsub : q ∣ x - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hx.le, h1, Nat.cast_one, sub_self]
  have hmm := padicValNat.pow_sub_pow ho (y := 1) (x := x) hx hxsub hx0 (n := d) (by omega)
  rw [one_pow, ← show repunit x d * (x - 1) = x ^ d - 1 from geom_sum_mul_of_one_le hx.le d,
    padicValNat.mul (repunit_pos hx (by omega)).ne' (by omega)] at hmm
  have heq : padicValNat q (repunit x d) = padicValNat q d := by omega
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hq).mp h
  rw [hb, padicValNat.pow, padicValNat_self, mul_one] at heq
  have hbdiv : q ^ b ∣ d := by
    rw [heq]
    exact pow_padicValNat_dvd
  exact (not_le_of_gt (length_lt_repunit hx hd))
    (hb ▸ Nat.le_of_dvd (by omega) hbdiv)

private lemma repunit_dvd_pow_order {q x d E : ℕ} (hq : q.Prime) (ho : Odd q)
    (hx : 1 < x) (hd : 1 < d) (h : repunit x d ∣ q ^ E) :
    d.Prime ∧ d = orderOf (x : ZMod q) ∧ d ∣ q - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hf (i : ℕ) : ((repunit x i : ℕ) : ZMod q) = ∑ j ∈ range i, (x : ZMod q) ^ j := by
    simp [repunit]
  have hr0 (i : ℕ) (hi : 1 < i) (hid : i ∣ d) : (x : ZMod q) ^ i = 1 := by
    have hzi := (ZMod.natCast_eq_zero_iff _ _).2
      (q_dvd_of_repunit_dvd hq hx hi ((repunit_dvd hx hid).trans h))
    rw [hf] at hzi
    have hg := geom_sum_mul (x : ZMod q) i
    rw [hzi, zero_mul] at hg
    exact sub_eq_zero.mp hg.symm
  let s := orderOf (x : ZMod q)
  have hsd : s ∣ d := orderOf_dvd_iff_pow_eq_one.mpr (hr0 d hd dvd_rfl)
  have hs0 : 0 < s := Nat.pos_of_ne_zero (fun hz => by simp [hz, Nat.ne_of_gt (show 0 < d by omega)] at hsd)
  have hs1 : 1 < s := by
    by_contra! hle
    have hs : s = 1 := by omega
    exact repunit_dvd_not_one_mod hq ho hx hd h (orderOf_eq_one_iff.mp hs)
  obtain ⟨b, hb⟩ := hsd
  have hb1 : b = 1 := by
    by_contra hne
    have hb2 : 1 < b := by
      have hb0 : b ≠ 0 := by
        intro hz
        simp [hz] at hb
        omega
      omega
    have hh : repunit (x ^ s) b ∣ q ^ E := by
      apply dvd_trans _ h
      rw [hb, repunit_mul_length hx]
      exact dvd_mul_left _ _
    have hxx : 1 < x ^ s := one_lt_pow₀ hx hs0.ne'
    exact repunit_dvd_not_one_mod hq ho hxx hb2 hh (by
      rw [Nat.cast_pow]
      exact pow_orderOf_eq_one _)
  have hds : d = s := by simp [hb1] at hb; exact hb
  have hp : d.Prime := Nat.prime_def_lt.mpr ⟨by omega, fun r hr hdv => by
    by_contra hr1
    have hr2 : 1 < r := by
      have hr0' : r ≠ 0 := by
        intro h0
        subst r
        simp at hdv
        omega
      omega
    have hsr : s ∣ r := orderOf_dvd_iff_pow_eq_one.mpr (hr0 r hr2 hdv)
    have := Nat.le_of_dvd (show 0 < r by omega) hsr
    omega⟩
  have hne : (x : ZMod q) ≠ 0 := by
    intro hn
    have := hr0 d hd dvd_rfl
    rw [hn, zero_pow (show d ≠ 0 by omega)] at this
    exact zero_ne_one this
  refine ⟨hp, hds, ?_⟩
  rw [hds]
  apply orderOf_dvd_iff_pow_eq_one.mpr
  simpa using FiniteField.pow_card_sub_one_eq_one (x : ZMod q) hne


private lemma factor_data {k q e r : ℕ} (hk : 0 < k) (hq : q.Prime) (ho : Odd q)
    (hs : sigma 1 k = q ^ e) (hr : r ∈ k.primeFactors) :
    let d := k.factorization r + 1
    repunit r d ∣ q ^ e ∧ d.Prime ∧ d = orderOf (r : ZMod q) ∧ d ∣ q - 1 := by
  have hrd : 0 < k.factorization r := Nat.pos_of_ne_zero
    (Finsupp.mem_support_iff.mp (Nat.support_factorization k ▸ hr))
  let d := k.factorization r + 1
  change repunit r d ∣ q ^ e ∧ d.Prime ∧ d = orderOf (r : ZMod q) ∧ d ∣ q - 1
  have hdv : repunit r d ∣ q ^ e := by
    rw [← hs, sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hk.ne']
    simp only [mul_one]
    exact dvd_prod_of_mem (fun s => repunit s (k.factorization s + 1)) hr
  exact ⟨hdv, repunit_dvd_pow_order hq ho (Nat.prime_of_mem_primeFactors hr).one_lt
    (by dsimp [d]; omega) hdv⟩

private lemma odd_factor_length {k q e r : ℕ} (hk : 0 < k) (hq : q.Prime) (ho : Odd q)
    (hs : sigma 1 k = q ^ e) (hr : r ∈ k.primeFactors) (hr2 : r ≠ 2) :
    Odd (k.factorization r + 1) := by
  have hor : Odd r := ((Nat.prime_of_mem_primeFactors hr).eq_two_or_odd').resolve_left hr2
  obtain ⟨hdv, hp, _, _⟩ := factor_data hk hq ho hs hr
  apply hp.eq_two_or_odd'.resolve_left
  intro he
  rw [he, repunit, geom_sum_two] at hdv
  have htwo : 2 ∣ r + 1 := (hor.add_odd odd_one).two_dvd
  exact (ho.pow.not_two_dvd_nat) (htwo.trans hdv)

private lemma odd_pow_add_one_factor {q : ℕ} (hq : Odd q) (b : ℕ) :
    ∃ r : ℕ, Odd r ∧ q ^ (2 * b + 1) + 1 = (q + 1) * r := by
  induction b with
  | zero => exact ⟨1, odd_one, by simp⟩
  | succ b ih =>
    obtain ⟨r, hr, he⟩ := ih
    have hminus : Even (q - 1) := by
      obtain ⟨a, ha⟩ := hq
      refine ⟨a, ?_⟩
      omega
    refine ⟨q ^ (2 * b + 1) * (q - 1) + r, (hminus.mul_left _).add_odd hr, ?_⟩
    obtain ⟨a, ha⟩ : ∃ a, q = a + 1 := ⟨q-1, by have := hq.pos; omega⟩
    calc
      q ^ (2 * (b+1) + 1) + 1 =
          q ^ (2 * b + 1) * ((q + 1) * (q - 1)) + (q ^ (2 * b + 1) + 1) := by
        rw [show 2 * (b+1) + 1 = (2*b+1) + 2 by omega, pow_add]
        simp [ha]
        ring
      _ = _ := by rw [he]; ring

private lemma mersenne_power_exponent_one {q b d : ℕ} (hq : 1 < q) (ho : Odd q)
    (hd : 2 ≤ d) (h : q ^ b + 1 = 2 ^ d) : b = 1 := by
  rcases Nat.even_or_odd b with he | ho'
  · exfalso
    obtain ⟨u, hu⟩ := he
    have hmod : (q : ZMod 4)^2 = 1 := by
      obtain ⟨i, hi⟩ := ho
      have hqeq : (q : ZMod 4) = 2 * (i : ZMod 4) + 1 := by
        simpa using congrArg (fun z : ℕ => (z : ZMod 4)) hi
      rw [hqeq]
      calc
        ((2 : ZMod 4) * i + 1) ^ 2 = 1 + 4 * ((i : ZMod 4) ^ 2 + i) := by ring
        _ = 1 := by rw [show (4 : ZMod 4) = 0 by decide, zero_mul, add_zero]
    have hh := congrArg (fun n : ℕ => (n : ZMod 4)) h
    push_cast at hh
    have hright : (2 : ZMod 4)^d = 0 := by
      rw [show d = 2 + (d - 2) by omega, pow_add, show (2 : ZMod 4)^2 = 0 by decide, zero_mul]
    rw [hright, show b = 2*u by omega, pow_mul, hmod, one_pow] at hh
    exact (show (1 : ZMod 4) + 1 ≠ 0 by decide) hh
  · obtain ⟨u, hu⟩ := ho'
    obtain ⟨r, hr, hre⟩ := odd_pow_add_one_factor ho u
    rw [hu, hre] at h
    obtain ⟨v, hv, hrv⟩ :=
      (Nat.dvd_prime_pow Nat.prime_two).mp (h ▸ dvd_mul_left r (q+1))
    have : v = 0 := by
      by_contra hv0
      exact hr.not_two_dvd_nat (hrv ▸ dvd_pow_self 2 hv0)
    rw [this, pow_zero] at hrv
    have hqp : q ^ b = q := by
      rw [← hu, hrv, mul_one] at hre
      omega
    exact Nat.pow_right_injective hq (by simpa using hqp)

private lemma two_component {k q e : ℕ} (hk : 0 < k) (hq : q.Prime) (ho : Odd q)
    (hs : sigma 1 k = q ^ e) (ht : 2 ∣ k) :
    ∃ d : ℕ, d.Prime ∧ q + 1 = 2 ^ d := by
  have hmem : 2 ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ht, hk.ne'⟩
  obtain ⟨hdv, hd, _, _⟩ := factor_data hk hq ho hs hmem
  let d := k.factorization 2 + 1
  change d.Prime at hd
  change repunit 2 d ∣ q ^ e at hdv
  obtain ⟨b, -, hrep⟩ := (Nat.dvd_prime_pow hq).mp hdv
  have hh : q ^ b + 1 = 2 ^ d := by
    simpa [← hrep, repunit] using geom_sum_mul_add (1 : ℕ) d
  have hb := mersenne_power_exponent_one hq.one_lt ho hd.two_le hh
  exact ⟨d, hd, by simpa [hb] using hh⟩

private lemma output_length {q e : ℕ} (hq : q.Prime) (he : 2 ≤ e)
    (h : (sigma 1 (q ^ e)).Prime) :
    (e+1).Prime ∧ Nat.Coprime (e+1) (q-1) := by
  rw [sigma_one_apply_prime_pow hq, ← repunit] at h
  have hgt := length_lt_repunit hq.one_lt (d := e+1) (by omega)
  have hodd := h.eq_two_or_odd'.resolve_left (by omega)
  have hdv : repunit q (e+1) ∣ repunit q (e+1) ^ 1 := by simp
  obtain ⟨hp, -, -⟩ := repunit_dvd_pow_order h hodd hq.one_lt (by omega) hdv
  refine ⟨hp, hp.coprime_iff_not_dvd.mpr ?_⟩
  intro hdv
  let : Fact (e+1).Prime := ⟨hp⟩
  have h1 : (q : ZMod (e+1)) = 1 := by
    have h0 := (ZMod.natCast_eq_zero_iff _ _).2 hdv
    rw [Nat.cast_sub (show 1 ≤ q from hq.one_lt.le), Nat.cast_one, sub_eq_zero] at h0
    exact h0
  have hzero : (repunit q (e+1) : ZMod (e+1)) = 0 := by
    simp [repunit, h1]
  have hdd := (ZMod.natCast_eq_zero_iff _ _).1 hzero
  rcases h.eq_one_or_self_of_dvd _ hdd with heq | heq <;> omega


/-- Each prime-power component has prime geometric-sum length, equal to
the order of its base modulo the odd prime (q). The length is odd
for every odd prime-power component. -/
private def FactorOrders (k q : ℕ) : Prop :=
  ∀ r ∈ k.primeFactors,
    let d := k.factorization r + 1
    d.Prime ∧ d = orderOf (r : ZMod q) ∧ d ∣ q - 1 ∧ (r ≠ 2 → Odd d)

theorem factor_orders {k q e : ℕ} (hk : 0 < k) (hq : q.Prime) (ho : Odd q)
    (hs : sigma 1 k = q ^ e) : FactorOrders k q := by
  intro r hr
  obtain ⟨_, hp, hd, hdv⟩ := factor_data hk hq ho hs hr
  exact ⟨hp, hd, hdv, odd_factor_length hk hq ho hs hr⟩

private lemma odd_prime_component {k q e : ℕ} (hk : 0 < k) (hq : q.Prime) (ho : Odd q)
    (he : 2 ≤ e) (hs : sigma 1 k = q ^ e) : ∃ r ∈ k.primeFactors, r ≠ 2 := by
  have hk1 : 1 < k := by
    by_contra! hle
    have hke : k = 1 := by omega
    rw [hke, ArithmeticFunction.sigma_one] at hs
    have hh : 1 < q ^ e := one_lt_pow₀ hq.one_lt (by omega)
    omega
  by_contra! hnone
  obtain ⟨r, hr⟩ := (Nat.nonempty_primeFactors.mpr (by omega : 2 ≤ k))
  have hset : k.primeFactors = {2} := by
    ext v
    simp only [mem_singleton]
    exact ⟨fun hv => hnone v hv, fun hv => hv.symm ▸ hnone r hr ▸ hr⟩
  have hmem : 2 ∈ k.primeFactors := by rw [hset]; simp
  obtain ⟨_, hd, _, _⟩ := factor_data hk hq ho hs hmem
  let d := k.factorization 2 + 1
  have hrep : repunit 2 d = q ^ e := by
    rw [← hs, sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hk.ne',
      hset, prod_singleton]
    simp [repunit, d]
  have hh : q ^ e + 1 = 2 ^ d := by
    simpa [← hrep, repunit] using geom_sum_mul_add (1 : ℕ) d
  have := mersenne_power_exponent_one hq.one_lt ho hd.two_le hh
  omega

/-- In the even input case the base (q) must be a Mersenne prime
with odd prime exponent, and the exponent of (q) is at least four. -/
theorem even_input {k q e : ℕ} (hk : 0 < k) (hq : q.Prime) (ho : Odd q)
    (he : 2 ≤ e) (hs : sigma 1 k = q ^ e) (ht : 2 ∣ k)
    (hprime : (sigma 1 (q ^ e)).Prime) :
    (∃ d : ℕ, d.Prime ∧ Odd d ∧ q + 1 = 2 ^ d) ∧ 4 ≤ e := by
  obtain ⟨r, hr, hr2⟩ := odd_prime_component hk hq ho he hs
  obtain ⟨hp, _, hdv, hod⟩ := factor_orders hk hq ho hs r hr
  have hl := hod hr2
  obtain ⟨d, hd, hm⟩ := two_component hk hq ho hs ht
  have hodd : Odd d := hd.eq_two_or_odd'.resolve_left (by
    intro heq
    subst d
    have hq3 : q = 3 := by norm_num at hm; omega
    rw [hq3, show 3 - 1 = 2 by decide] at hdv
    exact hl.not_two_dvd_nat (Nat.dvd_prime Nat.prime_two |>.mp hdv |>.resolve_left hp.ne_one ▸ dvd_rfl))
  obtain ⟨hep, hcop⟩ := output_length hq he hprime
  refine ⟨⟨d, hd, hodd, hm⟩, ?_⟩
  have hne3 : e ≠ 3 := fun he3 => by rw [he3] at hep; exact (by decide : ¬ (3+1 : ℕ).Prime) hep
  have hne2 : e ≠ 2 := by
    intro he2
    have hm3 : (q : ZMod 3) = 1 := by
      have hh := congrArg (fun m : ℕ => (m : ZMod 3)) hm
      push_cast at hh
      have hpow : (2 : ZMod 3) ^ d = 2 := by
        obtain ⟨u, hu⟩ := hodd
        rw [hu, pow_add, pow_mul, show (2 : ZMod 3)^2 = 1 by decide, one_pow, one_mul, pow_one]
      rw [hpow] at hh
      exact add_right_cancel (show (q : ZMod 3) + 1 = 1+1 from hh)
    have hdiv : 3 ∣ q - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hq.one_lt.le, hm3, Nat.cast_one, sub_self]
    rw [he2] at hcop
    exact (Nat.Prime.coprime_iff_not_dvd (by decide : (3 : ℕ).Prime)).mp hcop hdiv
  omega


/-- Every candidate for which the second divisor sum is prime has a prime
outer repunit length coprime to (q-1). Its input has an odd prime
component, whose repunit length is an odd prime divisor of (q-1). -/
theorem necessary_conditions {k q e : ℕ} (hk : 0 < k) (hq : q.Prime) (ho : Odd q)
    (he : 2 ≤ e) (hs : sigma 1 k = q ^ e) (hr : (sigma 1 (q ^ e)).Prime) :
    (e+1).Prime ∧ Nat.Coprime (e+1) (q-1) ∧ FactorOrders k q ∧
      (∃ l : ℕ, l.Prime ∧ Odd l ∧ l ∣ q-1) ∧ ¬ q ∣ k := by
  obtain ⟨heprime, hcop⟩ := output_length hq he hr
  have hm := factor_orders hk hq ho hs
  obtain ⟨r, hrs, hr2⟩ := odd_prime_component hk hq ho he hs
  obtain ⟨p, _, dv, odd⟩ := hm r hrs
  refine ⟨heprime, hcop, hm, ⟨k.factorization r+1, p, odd hr2, dv⟩, ?_⟩
  intro hqdk
  obtain ⟨_, heq, _, _⟩ := hm q (Nat.mem_primeFactors.mpr ⟨hq, hqdk, hk.ne'⟩)
  let : Fact q.Prime := ⟨hq⟩
  rw [ZMod.natCast_self, orderOf_zero] at heq
  omega


/-- Remaining odd inputs, with the component orders fixed by their exponents. -/
def H1 : Prop :=
  ∀ k q e : ℕ, 0 < k → Odd k → q.Prime → Odd q → 2 ≤ e → sigma 1 k = q ^ e →
    (e+1).Prime → Nat.Coprime (e+1) (q-1) → (∀ r ∈ k.primeFactors,
      let d := k.factorization r + 1
      d.Prime ∧ d = orderOf (r : ZMod q) ∧ d ∣ q - 1 ∧ (r ≠ 2 → Odd d)) →
    (∃ l : ℕ, l.Prime ∧ Odd l ∧ l ∣ q-1) → ¬ q ∣ k →
    ¬ (sigma 1 (q ^ e)).Prime

/-- Remaining even inputs, with an odd Mersenne base and exponent at least four. -/
def H2 : Prop :=
  ∀ k q e : ℕ, 0 < k → Even k → q.Prime → Odd q → 4 ≤ e → sigma 1 k = q ^ e →
    (e+1).Prime → Nat.Coprime (e+1) (q-1) → (∀ r ∈ k.primeFactors,
      let d := k.factorization r + 1
      d.Prime ∧ d = orderOf (r : ZMod q) ∧ d ∣ q - 1 ∧ (r ≠ 2 → Odd d)) → ¬ q ∣ k →
    (∃ d : ℕ, d.Prime ∧ Odd d ∧ q+1 = 2^d) →
    ¬ (sigma 1 (q ^ e)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a247838_R1.H2 := by
  intro h1 h2 k q e hk hq hq2 he hs hp
  have ho := hq.eq_two_or_odd'.resolve_left hq2
  obtain ⟨ht, hc, horders, hodd, hnd⟩ := necessary_conditions hk hq ho he hs hp
  rcases Nat.even_or_odd k with hke | hko
  · obtain ⟨hm, he4⟩ := even_input hk hq ho he hs hke.two_dvd hp
    exact h2 k q e hk hke hq ho he4 hs ht hc horders hnd hm hp
  · exact h1 k q e hk hko hq ho he hs ht hc horders hodd hnd hp

end OMA.R_oeis_a247838_R1_H2_R2
