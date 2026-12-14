import OMAReductions.R_oeis_a193072_R2

/-!
For a prime reduced numerator, the outside-prime condition holds for
support of size at most two and for three supported primes all congruent
to 3 modulo 4. In any remaining counterexample, every nontrivial divisor
of a local geometric length is an exact order at a supported prime.
In particular, each local length has at most as many divisors as there
are supported primes.

The odd-length case of Bang–Zsigmondy used here is proved below from
Mathlib's cyclotomic evaluation and lifting-the-exponent lemmas.
-/

namespace OMA.R_oeis_a193072_R2_H2_R1

open OMA.S_oeis_a193072 ArithmeticFunction Finset
open scoped BigOperators

/-- The three-prime case after the quadratic-reciprocity exclusion. -/
def H1 : Prop :=
  ∀ N : ℕ, IsTerm N → N.primeFactors.card = 3 →
    (∃ p ∈ N.primeFactors, p % 4 ≠ 3) →
    (∀ p ∈ N.primeFactors, (2*N.factorization p+1).divisors.card ≤ 3) →
    (∀ p ∈ N.primeFactors, ∃ q ∈ N.primeFactors,
      orderOf (p : ZMod q) = 2*N.factorization p+1) →
    ∃ r : ℕ, r.Prime ∧ r ∣ sigma 1 (N^2) ∧ ¬ r ∣ N^2

/-- The case of four or more prime factors with the necessary order
and divisor-count restrictions. -/
def H2 : Prop :=
  ∀ N : ℕ, IsTerm N → 4 ≤ N.primeFactors.card →
    (∀ p ∈ N.primeFactors, (2*N.factorization p+1).divisors.card ≤ N.primeFactors.card) →
    (∀ p ∈ N.primeFactors, ∃ q ∈ N.primeFactors,
      orderOf (p : ZMod q) = 2*N.factorization p+1) →
    ∃ r : ℕ, r.Prime ∧ r ∣ sigma 1 (N^2) ∧ ¬ r ∣ N^2

namespace PrimitiveDivisors

/-- A nontrivial exact order dividing the length supplies a divisor of
the geometric sum. -/
theorem prime_dvd_geometric_sum_of_exact_order {p d k q : ℕ}
    (hd : 1 < d) (hq : q.Prime) (ho : orderOf (p : ZMod q) = d) (hdk : d ∣ k) :
    q ∣ ∑ i ∈ range k, p^i := by
  let _ : Fact q.Prime := ⟨hq⟩
  let x : ZMod q := p
  have hx : x ≠ 1 := by
    intro h
    have hh := orderOf_eq_one_iff.mpr h
    change orderOf x = d at ho
    omega
  have hpow : x^k = 1 := orderOf_dvd_iff_pow_eq_one.mp (ho.symm ▸ hdk)
  have hgeom := geom_sum_mul x k
  rw [hpow, sub_self] at hgeom
  have hz := (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hx)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  exact hz

open Polynomial
open scoped Nat


private theorem order_of_cyclo_dvd {p n q : ℕ} (hn : n ≠ 0) (hq : q.Prime)
    (hd : q ∣ ((cyclotomic n ℤ).eval (p : ℤ)).natAbs) :
    orderOf (p : ZMod q) = ordCompl[q] n := by
  let _ : Fact q.Prime := ⟨hq⟩
  let m := ordCompl[q] n
  let k := n.factorization q
  have hm : ¬ q ∣ m := Nat.not_dvd_ordCompl hq hn
  let _ : NeZero (m : ZMod q) := ⟨fun h => hm ((ZMod.natCast_eq_zero_iff m q).mp h)⟩
  have hm' : q^k * m = n := Nat.ordProj_mul_ordCompl_eq_self n q
  have hroot : (cyclotomic n (ZMod q)).IsRoot (p : ZMod q) := by
    have hz : (q : ℤ) ∣ (cyclotomic n ℤ).eval ↑p := Int.natCast_dvd.mpr hd
    have hz' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hz
    rw [IsRoot.def]
    simpa using (cyclotomic.eval_apply (p : ℤ) n (Int.castRingHom (ZMod q))).trans hz'
  rw [← hm'] at hroot
  exact ((isRoot_cyclotomic_prime_pow_mul_iff_of_charP).mp hroot).eq_orderOf.symm

private theorem cyclo_dvd_prime_is_largest_or_exact {p n q : ℕ} (hn : n ≠ 0) (hq : q.Prime)
    (hd : q ∣ ((cyclotomic n ℤ).eval (p : ℤ)).natAbs) :
    orderOf (p : ZMod q) = n ∨ (q ∣ n ∧ ∀ r : ℕ, r.Prime → r ∣ n → r ≤ q) := by
  have ho := order_of_cyclo_dvd hn hq hd
  by_cases hqn : q ∣ n
  · right
    refine ⟨hqn, ?_⟩
    let _ : Fact q.Prime := ⟨hq⟩
    have hxp : (p : ZMod q) ≠ 0 := by
      intro hx
      rw [hx, orderOf_zero] at ho
      exact (Nat.not_dvd_ordCompl hq hn) (ho ▸ dvd_zero q)
    have hmod := ZMod.orderOf_dvd_card_sub_one hxp
    rw [ho] at hmod
    intro r hr hrn
    have he := Nat.ordProj_mul_ordCompl_eq_self n q
    rw [← he] at hrn
    rcases hr.dvd_mul.mp hrn with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hr hq |>.mp (hr.dvd_of_dvd_pow h)).le
    · have hq1 := hq.one_lt
      have hh := Nat.le_of_dvd (by omega : 0 < q-1) (h.trans hmod)
      omega
  · left
    exact ho.trans ((Nat.ordCompl_eq_self_iff_zero_or_not_dvd n hq).mpr (Or.inr hqn))

private theorem cyclo_factorization_le_one_of_dvd_index {p n q : ℕ} (hp : 1 < p)
    (hn : 1 < n) (hq : q.Prime) (hq2 : q ≠ 2) (hqn : q ∣ n)
    (hqC : q ∣ ((cyclotomic n ℤ).eval (p : ℤ)).natAbs) : (((cyclotomic n ℤ).eval (p : ℤ)).natAbs).factorization q ≤ 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  let m := ordCompl[q] n
  let a := n.factorization q
  have ha : 0 < a := hq.factorization_pos_of_dvd hn.ne_zero hqn
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  let d := q^j*m
  have hnd : n = d*q := by
    have hh := Nat.ordProj_mul_ordCompl_eq_self n q
    change q^a * m = n at hh
    rw [hj, pow_succ] at hh
    dsimp [d]
    nlinarith only [hh]
  have hd0 : d ≠ 0 := by
    intro hz
    simp [hnd, hz] at hn
  have hlt : d < n := by
    rw [hnd]
    simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt (Nat.pos_of_ne_zero hd0)
  have hdivide : d ∣ n := ⟨q, hnd⟩
  have horder := order_of_cyclo_dvd hn.ne_zero hq hqC
  change orderOf (p : ZMod q) = m at horder
  have hqd : q ∣ p^d-1 := by
    have ho : orderOf (p : ZMod q) ∣ d := by
      rw [horder]
      exact dvd_mul_left _ _
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (one_le_pow₀ hp.le), Nat.cast_pow, Nat.cast_one, sub_eq_zero]
    exact orderOf_dvd_iff_pow_eq_one.mp ho
  have hqpd : ¬ q ∣ p^d := by
    intro hh
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hh
    have hz' := (ZMod.natCast_eq_zero_iff _ _).mpr hqd
    rw [Nat.cast_sub (one_le_pow₀ hp.le), Nat.cast_one, hz, zero_sub, neg_eq_zero] at hz'
    exact one_ne_zero hz'
  have hval := padicValNat.pow_sub_pow (hq.odd_of_ne_two hq2)
    (one_lt_pow₀ hp hd0) hqd hqpd hq.ne_zero
  rw [one_pow, ← pow_mul, ← hnd, show padicValNat q q = 1 by simpa only [pow_one] using padicValNat.prime_pow (p := q) 1] at hval
  have hpoly := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
    (Nat.mem_properDivisors.mpr ⟨hdivide, hlt⟩)
  have heval := map_dvd (evalRingHom (p : ℤ)) hpoly
  change ((X^d-1)*cyclotomic n ℤ).eval (p : ℤ) ∣
    (X^n-1 : ℤ[X]).eval (p : ℤ) at heval
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at heval
  have hnat := Int.natAbs_dvd_natAbs.mpr heval
  have habs (i : ℕ) : ((p : ℤ)^i-1).natAbs = p^i-1 := by
    rw [← Int.natCast_pow, ← Int.natCast_one,
      ← Int.natCast_sub (one_le_pow₀ hp.le), Int.natAbs_natCast]
  rw [Int.natAbs_mul, habs, habs] at hnat
  change (p^d-1)*((cyclotomic n ℤ).eval (p : ℤ)).natAbs ∣ p^n-1 at hnat
  have hA := (Nat.sub_pos_of_lt (one_lt_pow₀ hp hd0)).ne'
  have hB := (Nat.sub_pos_of_lt (one_lt_pow₀ hp hn.ne_zero)).ne'
  have hC : ((cyclotomic n ℤ).eval (p : ℤ)).natAbs ≠ 0 := by
    have hc := sub_one_pow_totient_lt_natAbs_cyclotomic_eval hn hp.ne'
    change (p-1)^n.totient < ((cyclotomic n ℤ).eval (p : ℤ)).natAbs at hc
    omega
  have hle := (Nat.factorization_le_iff_dvd (mul_ne_zero hA hC) hB).mpr hnat q
  rw [Nat.factorization_mul hA hC, Finsupp.add_apply, Nat.factorization_def _ hq,
    Nat.factorization_def (p^n-1) hq] at hle
  omega

/-- Any odd order greater than one is realized modulo a prime for a base at least three. -/
theorem exists_prime_of_exact_odd_order {p n : ℕ} (hp : 3 ≤ p) (hn : 1 < n) (hodd : Odd n) :
    ∃ q : ℕ, q.Prime ∧ orderOf (p : ZMod q) = n := by
  let C := ((cyclotomic n ℤ).eval (p : ℤ)).natAbs
  have hp1 : 1 < p := by omega
  have hlow : (p-1)^n.totient < C := sub_one_pow_totient_lt_natAbs_cyclotomic_eval hn hp1.ne'
  have hpos := Nat.totient_pos.mpr (by omega : 0 < n)
  have hc : 1 < C := by
    have hh := Nat.le_self_pow hpos.ne' (p-1)
    omega
  by_contra! hnone
  let q := C.minFac
  have hq : q.Prime := Nat.minFac_prime hc.ne'
  have hqd : q ∣ C := Nat.minFac_dvd _
  obtain ⟨hqn, hmax⟩ :=
    (cyclo_dvd_prime_is_largest_or_exact hn.ne_zero hq hqd).resolve_left (hnone q hq)
  have hq2 := hodd.ne_two_of_dvd_nat hqn
  have hval := cyclo_factorization_le_one_of_dvd_index hp1 hn hq hq2 hqn hqd
  change C.factorization q ≤ 1 at hval
  have hf : C.factorization = Finsupp.single q (C.factorization q) := by
    ext r
    rw [Finsupp.single_apply]
    split
    · rename_i h
      rw [h]
    · rename_i hne
      by_cases hr : r.Prime
      · apply Nat.factorization_eq_zero_of_not_dvd
        intro hd
        obtain ⟨hrn, hmax'⟩ :=
          (cyclo_dvd_prime_is_largest_or_exact hn.ne_zero hr hd).resolve_left (hnone r hr)
        exact hne (le_antisymm (hmax' q hq hqn) (hmax r hr hrn))
      · exact Nat.factorization_eq_zero_of_not_prime _ hr
  have hCeq := Nat.eq_pow_of_factorization_eq_single hc.ne_zero hf
  have hcle : C ≤ q := by
    rw [hCeq]
    simpa only [pow_one] using Nat.pow_le_pow_right hq.pos hval
  have htot := Nat.le_of_dvd hpos (Nat.totient_dvd_of_dvd hqn)
  rw [Nat.totient_prime hq] at htot
  have hlarge : q ≤ (p-1)^n.totient := by
    have htwo : 2 ≤ p-1 := by omega
    calc
      q ≤ 2^(q-1) := by
        have := (q-1).lt_two_pow_self
        omega
      _ ≤ 2^n.totient := Nat.pow_le_pow_right (by decide) htot
      _ ≤ (p-1)^n.totient := Nat.pow_le_pow_left htwo _
  omega

/-- An odd-length geometric sum has distinct prime divisors for all
nontrivial divisors of its length. None can equal the base. -/
theorem card_divisors_erase_one_le_of_prime_support {p k : ℕ} (T : Finset ℕ)
    (hp : 3 ≤ p) (hk : Odd k)
    (hs : ∀ q : ℕ, q.Prime → q ∣ (∑ i ∈ range k, p^i) → q ∈ T) :
    (k.divisors.erase 1).card ≤ (T.erase p).card := by
  let f := fun q : ℕ => orderOf (p : ZMod q)
  calc
    _ ≤ ((T.erase p).image f).card := by
      apply Finset.card_le_card
      intro d hd
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hd
      obtain ⟨hdk, hk0⟩ := Nat.mem_divisors.mp hm
      have hd0 := Nat.pos_of_dvd_of_pos hdk (Nat.pos_of_ne_zero hk0)
      have hd1 : 1 < d := by omega
      obtain ⟨q, hq, ho⟩ := exists_prime_of_exact_odd_order hp hd1 (hk.of_dvd_nat hdk)
      have hqp : q ≠ p := by
        intro heq
        subst q
        let _ : Fact p.Prime := ⟨hq⟩
        rw [ZMod.natCast_self, orderOf_zero] at ho
        omega
      have hqT := hs q hq (prime_dvd_geometric_sum_of_exact_order hd1 hq ho hdk)
      exact Finset.mem_image.mpr ⟨q, Finset.mem_erase.mpr ⟨hqp, hqT⟩, ho⟩
    _ ≤ _ := Finset.card_image_le

end PrimitiveDivisors

private theorem cast_eq_one_iff {p q : ℕ} (hq : q.Prime) :
    (p : ZMod q) = 1 ↔ p % q = 1 := by
  simpa only [Nat.cast_one, Nat.ModEq, Nat.mod_eq_of_lt hq.one_lt] using
    (ZMod.natCast_eq_natCast_iff p 1 q)

/-- Exact divisibility criterion for a prime and a local geometric sum. -/
theorem prime_dvd_geometric_sum_iff {p q k : ℕ} (hq : q.Prime) :
    q ∣ (∑ i ∈ range k, p^i) ↔
      (p % q = 1 ∧ q ∣ k) ∨ (p % q ≠ 1 ∧ orderOf (p : ZMod q) ∣ k) := by
  let _ : Fact q.Prime := ⟨hq⟩
  let x : ZMod q := p
  have hx : x = 1 ↔ p % q = 1 := cast_eq_one_iff hq
  rw [← (ZMod.natCast_eq_zero_iff _ q)]
  push_cast
  change (∑ i ∈ range k, x^i) = 0 ↔ _
  by_cases h : x = 1
  · have hr := hx.mp h
    simp [h, hr, ZMod.natCast_eq_zero_iff]
  · have hr := mt hx.mpr h
    simp only [hr, false_and, false_or, and_iff_right hr]
    rw [orderOf_dvd_iff_pow_eq_one]
    have hg := geom_sum_mul x k
    constructor
    · intro hz
      rw [hz, zero_mul] at hg
      exact sub_eq_zero.mp hg.symm
    · intro hk
      change x^k = 1 at hk
      rw [hk, sub_self] at hg
      exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr h)

/-- The reduced numerator retains exactly the valuation that exceeds
the corresponding exponent of the original denominator. -/
theorem reduced_numerator_factorization {N : ℕ} (hn : N ≠ 0) (q : ℕ) :
    (sigma 1 (N^2) / (sigma 1 (N^2)).gcd (N^2)).factorization q =
      (sigma 1 (N^2)).factorization q - 2*N.factorization q := by
  have hn2 : N^2 ≠ 0 := pow_ne_zero _ hn
  have hs := (sigma_pos 1 _ hn2).ne'
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _), Nat.factorization_gcd hs hn2,
    Finsupp.tsub_apply, Finsupp.inf_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  omega

/-- Every nontrivial divisor of a local length occurs as an exact
order modulo a supported prime when the support is closed. -/
theorem closed_has_exact_order_for_length_divisor {N p d : ℕ}
    (hn : N ≠ 0) (hodd : Odd N)
    (hclosed : ∀ r : ℕ, r.Prime → r ∣ sigma 1 (N^2) → r ∣ N^2)
    (hp : p ∈ N.primeFactors) (hd : 1 < d) (hlen : d ∣ 2*N.factorization p+1) :
    ∃ r ∈ N.primeFactors, orderOf (p : ZMod r) = d := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpodd := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have hp2 := hpp.two_le
  have hp3 : 3 ≤ p := by
    obtain ⟨j, hj⟩ := hpodd
    omega
  have hk : Odd (2*N.factorization p+1) := ⟨N.factorization p, by omega⟩
  obtain ⟨r, hr, ho⟩ := PrimitiveDivisors.exists_prime_of_exact_odd_order
    hp3 hd (hk.of_dvd_nat hlen)
  have hdvd := PrimitiveDivisors.prime_dvd_geometric_sum_of_exact_order hd hr ho hlen
  have hrSig : r ∣ sigma 1 (N^2) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hn),
      Nat.primeFactors_pow _ (by decide : (2:ℕ) ≠ 0)]
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_one]
    exact hdvd.trans (dvd_prod_of_mem _ hp)
  exact ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hr.dvd_of_dvd_pow (hclosed r hr hrSig), hn⟩, ho⟩

/-- Under closed support a local length has at most as many divisors
as the input has supported primes. -/
theorem closed_local_length_divisor_count_le {N p : ℕ} (hn : N ≠ 0) (hodd : Odd N)
    (hclosed : ∀ r : ℕ, r.Prime → r ∣ sigma 1 (N^2) → r ∣ N^2)
    (hp : p ∈ N.primeFactors) :
    (2*N.factorization p+1).divisors.card ≤ N.primeFactors.card := by
  let k := 2*N.factorization p+1
  have hk0 : k ≠ 0 := by dsimp [k]; omega
  have hk : Odd k := ⟨N.factorization p, rfl⟩
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  have hp3 : 3 ≤ p := by
    obtain ⟨j, hj⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    omega
  have hle := PrimitiveDivisors.card_divisors_erase_one_le_of_prime_support
    N.primeFactors hp3 hk (fun r hr hd => by
      have hrSig : r ∣ sigma 1 (N^2) := by
        rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hn),
          Nat.primeFactors_pow _ (by decide : (2:ℕ) ≠ 0)]
        simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_one]
        exact hd.trans (dvd_prod_of_mem _ hp)
      exact Nat.mem_primeFactors.mpr ⟨hr, hr.dvd_of_dvd_pow (hclosed r hr hrSig), hn⟩)
  have h1 : 1 ∈ k.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hk0⟩
  change k.divisors.card ≤ N.primeFactors.card
  calc
    _ = (k.divisors.erase 1).card + 1 := (Finset.card_erase_add_one h1).symm
    _ ≤ (N.primeFactors.erase p).card + 1 := Nat.add_le_add_right hle 1
    _ = _ := Finset.card_erase_add_one hp

private theorem closed_has_nontrivial_order {N p : ℕ} (hn : N ≠ 0) (hodd : Odd N)
    (hclosed : ∀ r : ℕ, r.Prime → r ∣ sigma 1 (N^2) → r ∣ N^2)
    (hp : p ∈ N.primeFactors) :
    ∃ r ∈ N.primeFactors, p % r ≠ 1 ∧ orderOf (p : ZMod r) ∣ (2*N.factorization p+1) := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have he := hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  have hk : 1 < 2*N.factorization p+1 := by omega
  obtain ⟨r, hr, ho⟩ :=
    closed_has_exact_order_for_length_divisor hn hodd hclosed hp hk (dvd_refl _)
  refine ⟨r, hr, ?_, ho.symm ▸ dvd_refl _⟩
  intro hres
  have hone := orderOf_eq_one_iff.mpr ((cast_eq_one_iff (Nat.prime_of_mem_primeFactors hr)).mpr hres)
  omega

private theorem closed_two_prime_order_eq_length {N p q : ℕ} (hn : N ≠ 0)
    (hodd : Odd N) (hclosed : ∀ r : ℕ, r.Prime → r ∣ sigma 1 (N^2) → r ∣ N^2)
    (hp : p ∈ N.primeFactors) (hs : ∀ r ∈ N.primeFactors, r = p ∨ r = q) :
    orderOf (p : ZMod q) = 2*N.factorization p+1 := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have he := hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  have hk : 1 < 2*N.factorization p+1 := by omega
  obtain ⟨r, hr, ho⟩ :=
    closed_has_exact_order_for_length_divisor hn hodd hclosed hp hk (dvd_refl _)
  rcases hs r hr with hh | hh
  · rw [hh, ZMod.natCast_self] at ho
    let _ : Fact p.Prime := ⟨hpp⟩
    rw [orderOf_zero] at ho
    omega
  · rwa [hh] at ho

private theorem closed_two_prime_excess {N p q : ℕ} (hn : N ≠ 0)
    (hodd : Odd N) (hclosed : ∀ r : ℕ, r.Prime → r ∣ sigma 1 (N^2) → r ∣ N^2)
    (hp : p ∈ N.primeFactors) (hq : q ∈ N.primeFactors)
    (hs : ∀ r ∈ N.primeFactors, r = p ∨ r = q) :
    2*N.factorization q < (sigma 1 (N^2)).factorization q := by
  let k := 2*N.factorization p+1
  let S := ∑ i ∈ range k, p^i
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hqp := Nat.prime_of_mem_primeFactors hq
  let _ : Fact p.Prime := ⟨hpp⟩
  let _ : Fact q.Prime := ⟨hqp⟩
  have he := hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  have hk : 1 < k := by dsimp [k]; omega
  have hsize : 1 < S := by
    have hsub : range 2 ⊆ range k := by
      intro i hi
      have := mem_range.mp hi
      exact mem_range.mpr (by omega)
    have hh : ∑ i ∈ range 2, p^i ≤ S :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    rw [geom_sum_two] at hh
    have := hpp.one_lt
    omega
  have hSsig : S ∣ sigma 1 (N^2) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hn),
      Nat.primeFactors_pow _ (by decide : (2:ℕ) ≠ 0)]
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_one]
    exact dvd_prod_of_mem _ hp
  have hcast : (S : ZMod p) = 1 := by
    change ((∑ i ∈ range k, p^i : ℕ) : ZMod p) = 1
    push_cast
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne_zero
    rw [hm, Finset.sum_range_succ']
    simp
  have hf : S.factorization = Finsupp.single q (S.factorization q) := by
    ext r
    rw [Finsupp.single_apply]
    split
    · rename_i h
      rw [h]
    · rename_i h
      by_cases hr : r.Prime
      · apply Nat.factorization_eq_zero_of_not_dvd
        intro hd
        have hmem := Nat.mem_primeFactors.mpr
          ⟨hr, hr.dvd_of_dvd_pow (hclosed r hr (hd.trans hSsig)), hn⟩
        rcases hs r hmem with heq | heq
        · rw [heq] at hd
          have hz := (ZMod.natCast_eq_zero_iff S p).mpr hd
          rw [hcast] at hz
          exact one_ne_zero hz
        · exact h heq.symm
      · exact Nat.factorization_eq_zero_of_not_prime S hr
  have hpow : S = q^(S.factorization q) :=
    Nat.eq_pow_of_factorization_eq_single hsize.ne_zero hf
  have hSpos : 0 < S.factorization q := by
    by_contra! hz
    have hh : S.factorization q = 0 := by omega
    rw [hh, pow_zero] at hpow
    omega
  rw [hpow, Nat.cast_pow] at hcast
  have hdiv := orderOf_dvd_iff_pow_eq_one.mpr hcast
  have hord := closed_two_prime_order_eq_length hn hodd hclosed hq
    (fun r hr => (hs r hr).symm)
  rw [hord] at hdiv
  have hle := Nat.le_of_dvd hSpos hdiv
  have hsig := (sigma_pos 1 _ (pow_ne_zero 2 hn)).ne'
  have hmon := (Nat.factorization_le_iff_dvd hsize.ne_zero hsig).mpr hSsig q
  omega

/-- An odd input supported on two primes has an outside prime
whenever the reduced numerator is prime. -/
theorem outside_prime_of_two_prime_support {N p q : ℕ} (hn : N ≠ 0)
    (hodd : Odd N) (hp : p ∈ N.primeFactors) (hq : q ∈ N.primeFactors)
    (hne : p ≠ q) (hs : ∀ r ∈ N.primeFactors, r = p ∨ r = q)
    (hprime : (sigma 1 (N^2) / (sigma 1 (N^2)).gcd (N^2)).Prime) :
    ∃ r : ℕ, r.Prime ∧ r ∣ sigma 1 (N^2) ∧ ¬ r ∣ N^2 := by
  by_contra! hclosed
  have hqv := closed_two_prime_excess hn hodd hclosed hp hq hs
  have hpv := closed_two_prime_excess hn hodd hclosed hq hp (fun r hr => (hs r hr).symm)
  have htarget {r : ℕ} (hv : 2*N.factorization r < (sigma 1 (N^2)).factorization r) :
      sigma 1 (N^2) / (sigma 1 (N^2)).gcd (N^2) = r := by
    have he := reduced_numerator_factorization hn r
    rw [hprime.factorization, Finsupp.single_apply] at he
    split at he
    · assumption
    · omega
  exact hne ((htarget hpv).symm.trans (htarget hqv))

private theorem legendre_one_of_order_dvd_odd {p q e : ℕ} (hq : q.Prime)
    (hd : orderOf (p : ZMod q) ∣ 2*e+1) :
    let _ : Fact q.Prime := ⟨hq⟩
    legendreSym q p = 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  let x : ZMod q := p
  have hx : x^(2*e+1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
  have hx0 : x ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega : 2*e+1 ≠ 0)] at hx
    exact zero_ne_one hx
  apply (legendreSym.eq_one_iff' q hx0).mpr
  refine ⟨x^(e+1), ?_⟩
  rw [← pow_add, show e+1+(e+1) = (2*e+1)+1 by omega, pow_succ, hx, one_mul]

private theorem legendre_one_of_dvd_odd_geom_sum {p q e : ℕ} (hq : q.Prime)
    (hd : q ∣ (∑ i ∈ range (2*e+1), p^i)) :
    let _ : Fact q.Prime := ⟨hq⟩
    legendreSym q p = 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  rcases (prime_dvd_geometric_sum_iff hq).mp hd with ⟨he, _⟩ | ⟨_, ho⟩
  · have hx := (cast_eq_one_iff hq).mpr he
    exact (legendreSym.eq_one_iff' q (hx.symm ▸ one_ne_zero)).mpr (by rw [hx]; exact ⟨1, by simp⟩)
  · exact legendre_one_of_order_dvd_odd hq ho

/-- For at most three supported primes all congruent to three modulo
four, closed support would make the reduced numerator a square. -/
theorem outside_prime_of_at_most_three_primes_three_mod_four {N : ℕ}
    (hn : N ≠ 0) (hodd : Odd N) (hcard : N.primeFactors.card ≤ 3)
    (hfour : ∀ p ∈ N.primeFactors, p % 4 = 3)
    (hprime : (sigma 1 (N^2) / (sigma 1 (N^2)).gcd (N^2)).Prime) :
    ∃ r : ℕ, r.Prime ∧ r ∣ sigma 1 (N^2) ∧ ¬ r ∣ N^2 := by
  by_contra! hclosed
  let A := N.primeFactors
  let S := fun p : ℕ => ∑ i ∈ range (2*N.factorization p+1), p^i
  have hsig : sigma 1 (N^2) = ∏ p ∈ A, S p := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hn),
      Nat.primeFactors_pow _ (by decide : (2:ℕ) ≠ 0)]
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_one]
    rfl
  have hsupport {p r : ℕ} (hp : p ∈ A) (hrp : r.Prime) (hd : r ∣ S p) : r ∈ A := by
    have hh := hd.trans (dvd_prod_of_mem S hp)
    rw [← hsig] at hh
    exact Nat.mem_primeFactors.mpr ⟨hrp, hrp.dvd_of_dvd_pow (hclosed r hrp hh), hn⟩
  have hnoself {p : ℕ} (hp : p ∈ A) : ¬ p ∣ S p := by
    intro hd
    have hpp := Nat.prime_of_mem_primeFactors hp
    let _ : Fact p.Prime := ⟨hpp⟩
    have h := legendre_one_of_dvd_odd_geom_sum hpp hd
    have hz := (legendreSym.eq_zero_iff p (p : ℤ)).mpr (by simp)
    omega
  have hanti {p q : ℕ} (hp : p ∈ A) (hq : q ∈ A) (hd : q ∣ S p) : ¬ p ∣ S q := by
    intro hrev
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hqp := Nat.prime_of_mem_primeFactors hq
    let _ : Fact p.Prime := ⟨hpp⟩
    let _ : Fact q.Prime := ⟨hqp⟩
    have h1 := legendre_one_of_dvd_odd_geom_sum hqp hd
    have h2 := legendre_one_of_dvd_odd_geom_sum hpp hrev
    have hqr := legendreSym.quadratic_reciprocity_three_mod_four (hfour p hp) (hfour q hq)
    rw [h1, h2] at hqr
    norm_num at hqr
  have hout {p : ℕ} (hp : p ∈ A) : ∃ q ∈ A, q ∣ S p := by
    obtain ⟨r, hr, hres, hd⟩ := closed_has_nontrivial_order hn hodd hclosed hp
    exact ⟨r, hr, (prime_dvd_geometric_sum_iff (Nat.prime_of_mem_primeFactors hr)).mpr
      (Or.inr ⟨hres, hd⟩)⟩
  have hsquares : ∀ p ∈ A, IsSquare (S p) := by
    intro p hp
    obtain ⟨q, hq, hpq⟩ := hout hp
    obtain ⟨r, hr, hqr⟩ := hout hq
    have hpqne : p ≠ q := by intro h; exact hnoself hp (h ▸ hpq)
    have hprne : p ≠ r := by intro h; exact hanti hp hq hpq (h ▸ hqr)
    have hqrne : q ≠ r := by intro h; exact hnoself hq (h ▸ hqr)
    have hthree : ∀ t ∈ A, t = p ∨ t = q ∨ t = r := by
      intro t ht
      by_contra! h
      have hh := Finset.three_lt_card.mpr
        ⟨p, hp, q, hq, r, hr, t, ht, hpqne, hprne, h.1.symm, hqrne, h.2.1.symm, h.2.2.symm⟩
      exact (not_lt_of_ge hcard) hh
    obtain ⟨t, ht, hrt⟩ := hout hr
    have hrp : p ∣ S r := by
      rcases hthree t ht with h | h | h
      · simpa only [h] using hrt
      · exact (hanti hq hr hqr (h ▸ hrt)).elim
      · exact (hnoself hr (h ▸ hrt)).elim
    have hS : S p ≠ 0 := by
      intro hz
      have hd := dvd_prod_of_mem S hp
      rw [← hsig, hz] at hd
      exact (sigma_pos 1 _ (pow_ne_zero 2 hn)).ne' (Nat.zero_dvd.mp hd)
    have hf : (S p).factorization = Finsupp.single q ((S p).factorization q) := by
      ext u
      rw [Finsupp.single_apply]
      split
      · rename_i h
        rw [h]
      · rename_i h
        by_cases hup : u.Prime
        · apply Nat.factorization_eq_zero_of_not_dvd
          intro hd
          rcases hthree u (hsupport hp hup hd) with heq | heq | heq
          · exact hnoself hp (heq ▸ hd)
          · exact h heq.symm
          · exact hanti hr hp hrp (heq ▸ hd)
        · exact Nat.factorization_eq_zero_of_not_prime _ hup
    have heq : S p = q^((S p).factorization q) := Nat.eq_pow_of_factorization_eq_single hS hf
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hqp := Nat.prime_of_mem_primeFactors hq
    let _ : Fact p.Prime := ⟨hpp⟩
    let _ : Fact q.Prime := ⟨hqp⟩
    have hcast : ((S p : ℕ) : ZMod p) = 1 := by
      change ((∑ i ∈ range (2*N.factorization p+1), p^i : ℕ) : ZMod p) = 1
      push_cast
      rw [Finset.sum_range_succ']
      simp
    rw [heq, Nat.cast_pow] at hcast
    have hev : Even ((S p).factorization q) := by
      by_contra h
      obtain ⟨e, he⟩ := Nat.not_even_iff_odd.mp h
      rw [show (S p).factorization q = 2*e+1 by omega] at hcast
      have hrev := legendre_one_of_order_dvd_odd hpp (orderOf_dvd_iff_pow_eq_one.mpr hcast)
      have hforward := legendre_one_of_dvd_odd_geom_sum hqp hpq
      have hqr' := legendreSym.quadratic_reciprocity_three_mod_four (hfour p hp) (hfour q hq)
      rw [hforward, hrev] at hqr'
      norm_num at hqr'
    obtain ⟨e, he⟩ := hev
    exact ⟨q^e, by rw [heq, he, pow_add]⟩
  have hsq : IsSquare (sigma 1 (N^2)) := hsig ▸ Finset.isSquare_prod S hsquares
  obtain ⟨b, hb⟩ := hsq
  let P := sigma 1 (N^2) / (sigma 1 (N^2)).gcd (N^2)
  have he := reduced_numerator_factorization hn P
  change P.Prime at hprime
  change P.factorization P = (sigma 1 (N^2)).factorization P - 2*N.factorization P at he
  rw [hprime.factorization, Finsupp.single_eq_same, hb, ← pow_two, Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul] at he
  omega

theorem main : H1 → H2 → OMA.R_oeis_a193072_R2.H2 := by
  intro hthree hlarge N hN
  have hn : N ≠ 0 := by
    obtain ⟨k, hk⟩ := hN.1
    omega
  have hN1 : 1 < N := by
    by_contra! hsmall
    have h1 : N = 1 := by omega
    simpa [h1] using hN.2.2.1
  by_contra! hclosed
  have hords : ∀ p ∈ N.primeFactors, ∃ q ∈ N.primeFactors,
      orderOf (p : ZMod q) = 2*N.factorization p+1 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have he := hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    exact closed_has_exact_order_for_length_divisor hn hN.1 hclosed hp (by omega) (dvd_refl _)
  have hcounts : ∀ p ∈ N.primeFactors,
      (2*N.factorization p+1).divisors.card ≤ N.primeFactors.card :=
    fun p hp => closed_local_length_divisor_count_le hn hN.1 hclosed hp
  have hsupport : 3 ≤ N.primeFactors.card := by
    by_contra! hcard
    have hnonempty : N.primeFactors.Nonempty := by
      by_contra! he
      have := Nat.primeFactors_eq_empty.mp he
      omega
    obtain ⟨p, hp⟩ := hnonempty
    obtain ⟨q, hq, heq⟩ := hords p hp
    have hpq : p ≠ q := by
      intro hh
      rw [← hh, ZMod.natCast_self] at heq
      let _ : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      rw [orderOf_zero] at heq
      omega
    have hs : ∀ r ∈ N.primeFactors, r = p ∨ r = q := by
      intro r hr
      by_contra! hh
      exact (not_lt_of_ge (show N.primeFactors.card ≤ 2 by omega))
        (Finset.two_lt_card.mpr ⟨p, hp, q, hq, r, hr, hpq, hh.1.symm, hh.2.symm⟩)
    obtain ⟨r, hr, hrs, hrn⟩ := outside_prime_of_two_prime_support hn hN.1 hp hq hpq hs hN.2.1
    exact hrn (hclosed r hr hrs)
  by_cases hc : N.primeFactors.card = 3
  · have hmixed : ∃ p ∈ N.primeFactors, p % 4 ≠ 3 := by
      by_contra! hf
      obtain ⟨r, hr, hrs, hrn⟩ :=
        outside_prime_of_at_most_three_primes_three_mod_four hn hN.1 hc.le hf hN.2.1
      exact hrn (hclosed r hr hrs)
    obtain ⟨r, hr, hrs, hrn⟩ := hthree N hN hc hmixed
      (fun p hp => (hcounts p hp).trans hc.le) hords
    exact hrn (hclosed r hr hrs)
  · obtain ⟨r, hr, hrs, hrn⟩ := hlarge N hN (by omega) hcounts hords
    exact hrn (hclosed r hr hrs)

end OMA.R_oeis_a193072_R2_H2_R1
