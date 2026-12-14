import OMAReductions.R_oeis_a051451_R1

/-!
Verify the shifted twin-prime conjecture for indices 14 through 49.
The witnesses were selected by searching for pairs admitting short
recursive Brillhart–Lehmer–Selfridge certificates. The verifier below
is adapted from oeis-a033919.R1.H1.R1. The kernel also computes the
prime-power index and the least common multiple for each case.
-/

namespace OMA.R_oeis_a051451_R1_H2_R1
open OMA.S_oeis_a051451

/-! ## Primality certificates for the larger witnesses -/

/- The certificate base has multiplicative order divisible by `f` modulo each prime divisor. -/
private theorem factor_dvd_prime_sub_one {n f a : ℕ} (hn : 2 ≤ n) (hf : f ∣ n - 1)
    (ha : a ^ (n - 1) ≡ 1 [MOD n])
    (hcheck : ∀ q : ℕ, q.Prime → q ∣ f → (a ^ ((n - 1) / q) % n - 1).Coprime n)
    {p : ℕ} (hp : p.Prime) (hpn : p ∣ n) : f ∣ p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have ha' : (a : ZMod p) ^ (n - 1) = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (ha.of_dvd hpn)
  let d := orderOf (a : ZMod p)
  obtain ⟨s, hs⟩ : d ∣ n - 1 := orderOf_dvd_of_pow_eq_one ha'
  have hcoprime : f.Coprime s := by
    by_contra hnot
    obtain ⟨q, hq, hqf, t, rfl⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    have hd : d ∣ (n - 1) / q := by
      refine ⟨t, ?_⟩
      rw [hs, show d * (q * t) = (d * t) * q by ac_rfl, Nat.mul_div_cancel _ hq.pos]
    have he : (a : ZMod p) ^ ((n - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    have hmod : a ^ ((n - 1) / q) ≡ 1 [MOD p] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa only [Nat.cast_pow, Nat.cast_one] using he
    let r := a ^ ((n - 1) / q) % n
    have hrmod : r ≡ 1 [MOD p] := ((Nat.mod_modEq _ _).of_dvd hpn).trans hmod
    have hr : 1 ≤ r := by
      by_contra! h
      have hrzero : r = 0 := by omega
      simp [Nat.ModEq, hrzero, Nat.mod_eq_of_lt hp.one_lt] at hrmod
    have hdr : p ∣ r - 1 := (Nat.modEq_iff_dvd' hr).mp hrmod.symm
    have hg := Nat.dvd_gcd hdr hpn
    rw [(hcheck q hq hqf).gcd_eq_one] at hg
    exact hp.not_dvd_one hg
  have hfd : f ∣ d := hcoprime.dvd_of_dvd_mul_right (hs ▸ hf)
  have hanz : (a : ZMod p) ≠ 0 := by
    intro haz
    rw [haz, zero_pow (by omega : n - 1 ≠ 0)] at ha'
    exact zero_ne_one ha'
  exact hfd.trans (ZMod.orderOf_dvd_card_sub_one hanz)

/- With `n < f^3`, a composite `n` has exactly two prime factors `fa+1` and `fb+1`,
   counted with multiplicity. The certificate rules out the resulting quadratic. -/
private theorem prime_of_factor_bound {n f : ℕ} (hn : 2 ≤ n) (hfpos : 0 < f)
    (hsize : n < f ^ 3) (hfactor : ∀ p : ℕ, p.Prime → p ∣ n → f ∣ p - 1)
    (hdisc : let r := (n - 1) / f
      let d := (r % f) ^ 2 - 4 * (r / f)
      r / f = 0 ∨ (r % f) ^ 2 < 4 * (r / f) ∨ d.sqrt ^ 2 ≠ d) : n.Prime := by
  have lower {m : ℕ} (hm : 2 ≤ m) (hmn : m ∣ n) : f + 1 ≤ m := by
    have hpm : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hpf := hfactor _ hpm ((Nat.minFac_dvd m).trans hmn)
    have hfl := Nat.le_of_dvd (by have := hpm.two_le; omega : 0 < m.minFac - 1) hpf
    exact (by omega : f + 1 ≤ m.minFac).trans (Nat.minFac_le (by omega))
  have split {m : ℕ} (hm : 2 ≤ m) (hnp : ¬ m.Prime) :
      ∃ p q : ℕ, p.Prime ∧ 2 ≤ q ∧ m = p * q := by
    have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
    obtain ⟨q, he⟩ := Nat.minFac_dvd m
    refine ⟨m.minFac, q, hp, ?_, he⟩
    by_contra! hq
    have h01 : q = 0 ∨ q = 1 := by omega
    rcases h01 with rfl | rfl
    · simp at he
      omega
    · rw [mul_one] at he
      exact hnp (he ▸ hp)
  by_contra hnprime
  obtain ⟨p, q, hp, hq, hnpq⟩ := split hn hnprime
  have hpn : p ∣ n := ⟨q, hnpq⟩
  have hqn : q ∣ n := ⟨p, hnpq.trans (Nat.mul_comm p q)⟩
  have hqprime : q.Prime := by
    by_contra hqnot
    obtain ⟨u, v, hu, hv, hquv⟩ := split hq hqnot
    have hun : u ∣ n := (show u ∣ q from ⟨v, hquv⟩).trans hqn
    have hvn : v ∣ n := (show v ∣ q from ⟨u, hquv.trans (Nat.mul_comm u v)⟩).trans hqn
    have hprod := Nat.mul_le_mul (lower hp.two_le hpn)
      (Nat.mul_le_mul (lower hu.two_le hun) (lower hv hvn))
    rw [← hquv, ← hnpq] at hprod
    have hpow : f ^ 3 ≤ (f + 1) * ((f + 1) * (f + 1)) := by
      have hle : f ≤ f + 1 := Nat.le_succ f
      simpa only [pow_succ', pow_zero, mul_one] using Nat.mul_le_mul hle (Nat.mul_le_mul hle hle)
    exact (not_le_of_gt hsize) (hpow.trans hprod)
  obtain ⟨a, ha⟩ := hfactor p hp hpn
  obtain ⟨b, hb⟩ := hfactor q hqprime hqn
  have hpa : p = f * a + 1 := by have := hp.two_le; omega
  have hqb : q = f * b + 1 := by omega
  have hapos : 0 < a := by
    by_contra! h
    have ha0 : a = 0 := by omega
    simp [ha0] at hpa
    exact hp.ne_one hpa
  have hbpos : 0 < b := by
    by_contra! h
    have hb0 : b = 0 := by omega
    simp [hb0] at hqb
    exact hqprime.ne_one hqb
  have hnform : n = f * ((a + b) + f * (a * b)) + 1 := by
    rw [hnpq, hpa, hqb]
    ring
  have hsum : a + b < f := by
    by_contra! hsum
    have hab : a + b ≤ a * b + 1 := by
      obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hapos.ne'
      obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hbpos.ne'
      nlinarith [Nat.zero_le (a' * b')]
    have h1 := Nat.mul_le_mul_left f (hsum.trans hab)
    rw [Nat.mul_add, Nat.mul_one] at h1
    have h2 : f * f ≤ (a + b) + f * (a * b) := by omega
    have h3 := Nat.mul_le_mul_left f h2
    have h4 : f ^ 3 ≤ f * ((a + b) + f * (a * b)) := by
      simpa only [pow_succ', pow_zero, mul_one] using h3
    omega
  have hr : (n - 1) / f = (a + b) + f * (a * b) := by
    rw [show n - 1 = f * ((a + b) + f * (a * b)) by omega, Nat.mul_div_cancel_left _ hfpos]
  have hrem : ((n - 1) / f) % f = a + b := by
    simp only [hr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsum]
  have hquo : ((n - 1) / f) / f = a * b := by
    rw [hr, Nat.add_mul_div_left _ _ hfpos, Nat.div_eq_of_lt hsum, zero_add]
  have hsquare : (a + b) ^ 2 = 4 * (a * b) + (max a b - min a b) ^ 2 := by
    rcases le_total a b with h | h
    · rw [max_eq_right h, min_eq_left h]
      nlinarith [Nat.sub_add_cancel h]
    · rw [max_eq_left h, min_eq_right h]
      nlinarith [Nat.sub_add_cancel h]
  dsimp only at hdisc
  rw [hrem, hquo] at hdisc
  rcases hdisc with hzero | hnegative | hnot_square
  · exact (Nat.mul_pos hapos hbpos).ne' hzero
  · omega
  · rw [hsquare, Nat.add_sub_cancel_left, Nat.sqrt_eq'] at hnot_square
    exact hnot_square rfl

/- The structurally recursive modular powering strategy is also used in `proofs/oeis-a380475.lean`. -/
private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, n, _ => 1 % n
  | fuel + 1, a, n, e =>
    if e = 0 then 1 % n else
      let half := powModAux fuel a n (e / 2)
      let square := half * half % n
      if e % 2 = 0 then square else square * a % n

private theorem powModAux_eq (a n : ℕ) : ∀ fuel e, e < 2 ^ fuel →
    powModAux fuel a n e = a ^ e % n := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have : e = 0 := by simpa using he
    subst e
    rfl
  | succ fuel ih =>
    intro e he
    by_cases hz : e = 0
    · simp [hz, powModAux]
    have hhalf : e / 2 < 2 ^ fuel := by
      rw [pow_succ'] at he
      omega
    simp only [powModAux, if_neg hz, ih _ hhalf]
    have hsq : (a ^ (e / 2) % n * (a ^ (e / 2) % n)) % n = a ^ (2 * (e / 2)) % n := by
      rw [← Nat.mul_mod, ← pow_add, two_mul]
    rw [hsq]
    split_ifs with hparity
    · rw [show 2 * (e / 2) = e by omega]
    · rw [Nat.mod_mul_mod, ← pow_succ, show 2 * (e / 2) + 1 = e by omega]

private def powMod (a n e : ℕ) : ℕ := powModAux 512 a n e

private theorem powMod_eq (a n e : ℕ) (he : e < 2 ^ 512) : powMod a n e = a ^ e % n :=
  powModAux_eq a n 512 e he

private def factorProduct (factors : List (ℕ × ℕ)) : ℕ :=
  (factors.map fun qe => qe.1 ^ qe.2).prod

private def PrimeFactors (factors : List (ℕ × ℕ)) : Prop :=
  ∀ qe ∈ factors, (qe : ℕ × ℕ).1.Prime

private theorem noFactors : PrimeFactors [] := by simp [PrimeFactors]

private theorem factor (e : ℕ) {q : ℕ} {fs : List (ℕ × ℕ)}
    (hq : q.Prime) (hf : PrimeFactors fs) : PrimeFactors ((q, e) :: fs) := by
  intro qe hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact hq
  · exact hf _ hm

private theorem factor_mem_of_prime_dvd {q : ℕ} (hq : q.Prime) {fs : List (ℕ × ℕ)}
    (hfs : PrimeFactors fs) (hd : q ∣ factorProduct fs) : ∃ qe ∈ fs, (qe : ℕ × ℕ).1 = q := by
  induction fs with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons qe fs ih =>
    change q ∣ qe.1 ^ qe.2 * factorProduct fs at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · have hd' := hq.dvd_of_dvd_pow hd
      have heq := (Nat.dvd_prime (hfs qe (List.mem_cons_self ..))).mp hd'
      exact ⟨qe, List.mem_cons_self .., (heq.resolve_left hq.ne_one).symm⟩
    · obtain ⟨qe', hm, heq⟩ := ih (fun qe' h => hfs qe' (List.mem_cons_of_mem _ h)) hd
      exact ⟨qe', List.mem_cons_of_mem _ hm, heq⟩

private def checkCertificate (n a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  let f := factorProduct fs
  let r := (n - 1) / f
  let d := (r % f) ^ 2 - 4 * (r / f)
  decide (2 ≤ n ∧ n < 2 ^ 512 ∧ 0 < f ∧ (n - 1) % f = 0 ∧ n < f ^ 3 ∧
    (r / f = 0 ∨ (r % f) ^ 2 < 4 * (r / f) ∨ d.sqrt ^ 2 ≠ d) ∧
    powMod a n (n - 1) = 1) &&
    fs.all (fun qe => decide ((powMod a n ((n - 1) / qe.1) - 1).Coprime n))

private theorem certify (a : ℕ) {n : ℕ} {fs : List (ℕ × ℕ)}
    (hfactors : PrimeFactors fs) (h : checkCertificate n a fs = true) : n.Prime := by
  simp only [checkCertificate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hn, hbound, hfpos, hfd, hs, hd, ha⟩, hcoprime⟩ := h
  have he : n - 1 < 2 ^ 512 := (Nat.sub_le n 1).trans_lt hbound
  apply prime_of_factor_bound hn hfpos hs _ hd
  intro p hp hpn
  refine factor_dvd_prime_sub_one (a := a) hn (Nat.dvd_of_mod_eq_zero hfd) ?_ ?_ hp hpn
  · rw [powMod_eq _ _ _ he] at ha
    exact ha.trans (Nat.mod_eq_of_lt (by omega : 1 < n)).symm
  · intro q hq hqf
    obtain ⟨qe, hm, heq⟩ := factor_mem_of_prime_dvd hq hfactors hqf
    have hquotient := (Nat.div_le_self (n - 1) qe.1).trans_lt he
    have hc := hcoprime qe hm
    rw [powMod_eq _ _ _ hquotient, heq] at hc
    exact hc

private lemma z0 : Nat.Prime 101 :=
  by norm_num

private lemma z1 : Nat.Prime 103 :=
  by norm_num

private lemma z2 : Nat.Prime 2797 :=
  by norm_num

private lemma z3 : Nat.Prime 67129 :=
  certify 2 (factor 1 z2 noFactors) (by decide +kernel)

private lemma z4 : Nat.Prime 268517 :=
  certify 2 (factor 1 z3 noFactors) (by decide +kernel)

private lemma z5 : Nat.Prime 5354228981 :=
  certify 2 (factor 1 z4 noFactors) (by decide +kernel)

private lemma z6 : Nat.Prime 23 :=
  by norm_num

private lemma z7 : Nat.Prime 19 :=
  by norm_num

private lemma z8 : Nat.Prime 52492441 :=
  certify 2 (factor 1 z7 (factor 1 z6 noFactors)) (by decide +kernel)

private lemma z9 : Nat.Prime 5354228983 :=
  certify 2 (factor 1 z8 noFactors) (by decide +kernel)

private lemma z10 : Nat.Prime 59 :=
  by norm_num

private lemma z11 : Nat.Prime 61 :=
  by norm_num

private lemma z12 : Nat.Prime 5 :=
  by norm_num

private lemma z13 : Nat.Prime 478056151 :=
  certify 2 (factor 1 z7 (factor 1 z6 (factor 2 z12 noFactors))) (by decide +kernel)

private lemma z14 : Nat.Prime 13385572229 :=
  certify 2 (factor 1 z13 noFactors) (by decide +kernel)

private lemma z15 : Nat.Prime 26771144459 :=
  certify 2 (factor 1 z14 noFactors) (by decide +kernel)

private lemma z16 : Nat.Prime 43 :=
  by norm_num

private lemma z17 : Nat.Prime 12041 :=
  certify 2 (factor 1 z16 noFactors) (by decide +kernel)

private lemma z18 : Nat.Prime 24083 :=
  certify 2 (factor 1 z17 noFactors) (by decide +kernel)

private lemma z19 : Nat.Prime 26771144461 :=
  certify 2 (factor 1 z18 noFactors) (by decide +kernel)

private lemma z20 : Nat.Prime 821 :=
  by norm_num

private lemma z21 : Nat.Prime 823 :=
  by norm_num

private lemma z22 : Nat.Prime 227 :=
  by norm_num

private lemma z23 : Nat.Prime 253787 :=
  certify 2 (factor 1 z22 noFactors) (by decide +kernel)

private lemma z24 : Nat.Prime 80313434021 :=
  certify 2 (factor 1 z23 noFactors) (by decide +kernel)

private lemma z25 : Nat.Prime 2111 :=
  by norm_num

private lemma z26 : Nat.Prime 1587473 :=
  certify 2 (factor 1 z25 noFactors) (by decide +kernel)

private lemma z27 : Nat.Prime 13385572337 :=
  certify 2 (factor 1 z26 noFactors) (by decide +kernel)

private lemma z28 : Nat.Prime 80313434023 :=
  certify 2 (factor 1 z27 noFactors) (by decide +kernel)

private lemma z29 : Nat.Prime 107 :=
  by norm_num

private lemma z30 : Nat.Prime 109 :=
  by norm_num

private lemma z31 : Nat.Prime 29 :=
  by norm_num

private lemma z32 : Nat.Prime 60611 :=
  certify 2 (factor 1 z7 (factor 1 z31 noFactors)) (by decide +kernel)

private lemma z33 : Nat.Prime 2329089562907 :=
  certify 2 (factor 1 z32 noFactors) (by decide +kernel)

private lemma z34 : Nat.Prime 479 :=
  by norm_num

private lemma z35 : Nat.Prime 124541 :=
  certify 2 (factor 1 z34 noFactors) (by decide +kernel)

private lemma z36 : Nat.Prime 2329089562909 :=
  certify 2 (factor 1 z35 noFactors) (by decide +kernel)

private lemma z37 : Nat.Prime 521 :=
  by norm_num

private lemma z38 : Nat.Prime 523 :=
  by norm_num

private lemma z39 : Nat.Prime 31 :=
  by norm_num

private lemma z40 : Nat.Prime 3 :=
  by norm_num

private lemma z41 : Nat.Prime 138849570091 :=
  certify 3 (factor 3 z40 (factor 1 z31 (factor 1 z39 noFactors))) (by decide +kernel)

private lemma z42 : Nat.Prime 72201776447321 :=
  certify 2 (factor 1 z41 noFactors) (by decide +kernel)

private lemma z43 : Nat.Prime 138317579401 :=
  certify 2 (factor 1 z6 (factor 2 z12 (factor 1 z39 noFactors))) (by decide +kernel)

private lemma z44 : Nat.Prime 72201776447323 :=
  certify 2 (factor 1 z43 noFactors) (by decide +kernel)

private lemma z45 : Nat.Prime 41 :=
  by norm_num

private lemma z46 : Nat.Prime 4733 :=
  by norm_num

private lemma z47 : Nat.Prime 974999 :=
  certify 2 (factor 1 z46 noFactors) (by decide +kernel)

private lemma z48 : Nat.Prime 144403552893641 :=
  certify 2 (factor 1 z47 noFactors) (by decide +kernel)

private lemma z49 : Nat.Prime 1447 :=
  by norm_num

private lemma z50 : Nat.Prime 231823871 :=
  certify 2 (factor 1 z49 noFactors) (by decide +kernel)

private lemma z51 : Nat.Prime 144403552893643 :=
  certify 2 (factor 1 z50 noFactors) (by decide +kernel)

private lemma z52 : Nat.Prime 71 :=
  by norm_num

private lemma z53 : Nat.Prime 2 :=
  by norm_num

private lemma z54 : Nat.Prime 2385601 :=
  certify 19 (factor 6 z53 (factor 1 z52 noFactors)) (by decide +kernel)

private lemma z55 : Nat.Prime 5342931457063259 :=
  certify 2 (factor 1 z54 noFactors) (by decide +kernel)

private lemma z56 : Nat.Prime 389 :=
  by norm_num

private lemma z57 : Nat.Prime 14783 :=
  certify 2 (factor 1 z56 noFactors) (by decide +kernel)

private lemma z58 : Nat.Prime 29567 :=
  certify 2 (factor 1 z57 noFactors) (by decide +kernel)

private lemma z59 : Nat.Prime 14747 :=
  certify 2 (factor 1 z0 noFactors) (by decide +kernel)

private lemma z60 : Nat.Prime 5342931457063261 :=
  certify 2 (factor 1 z59 (factor 1 z58 noFactors)) (by decide +kernel)

private lemma z61 : Nat.Prime 281 :=
  by norm_num

private lemma z62 : Nat.Prime 283 :=
  by norm_num

private lemma z63 : Nat.Prime 881 :=
  by norm_num

private lemma z64 : Nat.Prime 7428593 :=
  certify 2 (factor 1 z63 noFactors) (by decide +kernel)

private lemma z65 : Nat.Prime 14857187 :=
  certify 2 (factor 1 z64 noFactors) (by decide +kernel)

private lemma z66 : Nat.Prime 219060189739591481 :=
  certify 2 (factor 1 z65 noFactors) (by decide +kernel)

private lemma z67 : Nat.Prime 1889 :=
  by norm_num

private lemma z68 : Nat.Prime 45337 :=
  certify 2 (factor 1 z67 noFactors) (by decide +kernel)

private lemma z69 : Nat.Prime 202928413 :=
  certify 2 (factor 1 z68 noFactors) (by decide +kernel)

private lemma z70 : Nat.Prime 219060189739591483 :=
  certify 2 (factor 1 z69 noFactors) (by decide +kernel)

private lemma z71 : Nat.Prime 809 :=
  by norm_num

private lemma z72 : Nat.Prime 811 :=
  by norm_num

private lemma z73 : Nat.Prime 937 :=
  by norm_num

private lemma z74 : Nat.Prime 475413187 :=
  certify 2 (factor 1 z73 noFactors) (by decide +kernel)

private lemma z75 : Nat.Prime 59902061563 :=
  certify 2 (factor 1 z74 noFactors) (by decide +kernel)

private lemma z76 : Nat.Prime 9419588158802422409 :=
  certify 2 (factor 1 z75 noFactors) (by decide +kernel)

private lemma z77 : Nat.Prime 1579 :=
  by norm_num

private lemma z78 : Nat.Prime 34739 :=
  certify 2 (factor 1 z77 noFactors) (by decide +kernel)

private lemma z79 : Nat.Prime 8823707 :=
  certify 2 (factor 1 z78 noFactors) (by decide +kernel)

private lemma z80 : Nat.Prime 758838803 :=
  certify 2 (factor 1 z79 noFactors) (by decide +kernel)

private lemma z81 : Nat.Prime 477909089741371 :=
  certify 2 (factor 1 z80 noFactors) (by decide +kernel)

private lemma z82 : Nat.Prime 9419588158802422411 :=
  certify 2 (factor 1 z81 noFactors) (by decide +kernel)

private lemma z83 : Nat.Prime 1997 :=
  by norm_num

private lemma z84 : Nat.Prime 1999 :=
  by norm_num

private lemma z85 : Nat.Prime 1229 :=
  by norm_num

private lemma z86 : Nat.Prime 1696021 :=
  certify 2 (factor 1 z85 noFactors) (by decide +kernel)

private lemma z87 : Nat.Prime 15357313842920557 :=
  certify 2 (factor 1 z86 noFactors) (by decide +kernel)

private lemma z88 : Nat.Prime 442720643463713817197 :=
  certify 2 (factor 1 z87 noFactors) (by decide +kernel)

private lemma z89 : Nat.Prime 152821 :=
  certify 2 (factor 1 z62 noFactors) (by decide +kernel)

private lemma z90 : Nat.Prime 683 :=
  by norm_num

private lemma z91 : Nat.Prime 99719 :=
  certify 2 (factor 1 z90 noFactors) (by decide +kernel)

private lemma z92 : Nat.Prime 442720643463713817199 :=
  certify 2 (factor 1 z91 (factor 1 z89 noFactors)) (by decide +kernel)

private lemma z93 : Nat.Prime 4271 :=
  by norm_num

private lemma z94 : Nat.Prime 4273 :=
  by norm_num

private lemma z95 : Nat.Prime 1033 :=
  by norm_num

private lemma z96 : Nat.Prime 22727 :=
  certify 2 (factor 1 z95 noFactors) (by decide +kernel)

private lemma z97 : Nat.Prime 1090897 :=
  certify 2 (factor 1 z96 noFactors) (by decide +kernel)

private lemma z98 : Nat.Prime 6257385193 :=
  certify 2 (factor 1 z97 noFactors) (by decide +kernel)

private lemma z99 : Nat.Prime 57273045726224297 :=
  certify 2 (factor 1 z98 noFactors) (by decide +kernel)

private lemma z100 : Nat.Prime 3099044504245996710671 :=
  certify 2 (factor 1 z99 noFactors) (by decide +kernel)

private lemma z101 : Nat.Prime 211 :=
  by norm_num

private lemma z102 : Nat.Prime 84401 :=
  certify 2 (factor 1 z101 noFactors) (by decide +kernel)

private lemma z103 : Nat.Prime 4726457 :=
  certify 2 (factor 1 z102 noFactors) (by decide +kernel)

private lemma z104 : Nat.Prime 1290956106239 :=
  certify 2 (factor 1 z103 noFactors) (by decide +kernel)

private lemma z105 : Nat.Prime 3099044504245996710673 :=
  certify 2 (factor 1 z104 noFactors) (by decide +kernel)

private lemma z106 : Nat.Prime 461 :=
  by norm_num

private lemma z107 : Nat.Prime 463 :=
  by norm_num

private lemma z108 : Nat.Prime 191 :=
  by norm_num

private lemma z109 : Nat.Prime 74873 :=
  certify 2 (factor 1 z108 noFactors) (by decide +kernel)

private lemma z110 : Nat.Prime 18418759 :=
  certify 2 (factor 1 z109 noFactors) (by decide +kernel)

private lemma z111 : Nat.Prime 382295314042076681 :=
  certify 2 (factor 1 z110 noFactors) (by decide +kernel)

private lemma z112 : Nat.Prime 764590628084153363 :=
  certify 2 (factor 1 z111 noFactors) (by decide +kernel)

private lemma z113 : Nat.Prime 164249358725037825439661 :=
  certify 2 (factor 1 z112 noFactors) (by decide +kernel)

private lemma z114 : Nat.Prime 599 :=
  by norm_num

private lemma z115 : Nat.Prime 17585443 :=
  certify 2 (factor 1 z114 noFactors) (by decide +kernel)

private lemma z116 : Nat.Prime 25457 :=
  certify 2 (factor 1 z16 noFactors) (by decide +kernel)

private lemma z117 : Nat.Prime 2189303 :=
  certify 2 (factor 1 z116 noFactors) (by decide +kernel)

private lemma z118 : Nat.Prime 164249358725037825439663 :=
  certify 2 (factor 1 z117 (factor 1 z115 noFactors)) (by decide +kernel)

private lemma z119 : Nat.Prime 2087 :=
  by norm_num

private lemma z120 : Nat.Prime 2089 :=
  by norm_num

private lemma z121 : Nat.Prime 887 :=
  by norm_num

private lemma z122 : Nat.Prime 124181 :=
  certify 2 (factor 1 z121 noFactors) (by decide +kernel)

private lemma z123 : Nat.Prime 674302831 :=
  certify 2 (factor 1 z122 noFactors) (by decide +kernel)

private lemma z124 : Nat.Prime 372215162713 :=
  certify 2 (factor 1 z123 noFactors) (by decide +kernel)

private lemma z125 : Nat.Prime 554198339516026060901 :=
  certify 2 (factor 1 z124 noFactors) (by decide +kernel)

private lemma z126 : Nat.Prime 9690712164777231700914887 :=
  certify 2 (factor 1 z125 noFactors) (by decide +kernel)

private lemma z127 : Nat.Prime 6143 :=
  by norm_num

private lemma z128 : Nat.Prime 122861 :=
  certify 2 (factor 1 z127 noFactors) (by decide +kernel)

private lemma z129 : Nat.Prime 245723 :=
  certify 2 (factor 1 z128 noFactors) (by decide +kernel)

private lemma z130 : Nat.Prime 3868662913 :=
  certify 2 (factor 1 z129 noFactors) (by decide +kernel)

private lemma z131 : Nat.Prime 201170471477 :=
  certify 2 (factor 1 z130 noFactors) (by decide +kernel)

private lemma z132 : Nat.Prime 206208987105612943 :=
  certify 2 (factor 1 z131 noFactors) (by decide +kernel)

private lemma z133 : Nat.Prime 9690712164777231700914889 :=
  certify 2 (factor 1 z132 noFactors) (by decide +kernel)

private lemma z134 : Nat.Prime 1289 :=
  by norm_num

private lemma z135 : Nat.Prime 1291 :=
  by norm_num

private lemma z136 : Nat.Prime 313 :=
  by norm_num

private lemma z137 : Nat.Prime 173 :=
  by norm_num

private lemma z138 : Nat.Prime 106890127 :=
  certify 2 (factor 1 z137 (factor 1 z136 noFactors)) (by decide +kernel)

private lemma z139 : Nat.Prime 9011 :=
  by norm_num

private lemma z140 : Nat.Prime 72089 :=
  certify 2 (factor 1 z139 noFactors) (by decide +kernel)

private lemma z141 : Nat.Prime 591133442051411133755682089 :=
  certify 2 (factor 1 z140 (factor 1 z138 noFactors)) (by decide +kernel)

private lemma z142 : Nat.Prime 3539 :=
  by norm_num

private lemma z143 : Nat.Prime 8812923971 :=
  certify 2 (factor 1 z142 noFactors) (by decide +kernel)

private lemma z144 : Nat.Prime 122013610439899351 :=
  certify 2 (factor 1 z143 noFactors) (by decide +kernel)

private lemma z145 : Nat.Prime 591133442051411133755682091 :=
  certify 2 (factor 1 z144 noFactors) (by decide +kernel)

private lemma z146 : Nat.Prime 569 :=
  by norm_num

private lemma z147 : Nat.Prime 571 :=
  by norm_num

private lemma z148 : Nat.Prime 4657 :=
  by norm_num

private lemma z149 : Nat.Prime 41014469107 :=
  certify 2 (factor 1 z148 noFactors) (by decide +kernel)

private lemma z150 : Nat.Prime 1394491949639 :=
  certify 2 (factor 1 z149 noFactors) (by decide +kernel)

private lemma z151 : Nat.Prime 1182266884102822267511362169 :=
  certify 2 (factor 1 z150 noFactors) (by decide +kernel)

private lemma z152 : Nat.Prime 1902737 :=
  certify 2 (factor 1 z146 noFactors) (by decide +kernel)

private lemma z153 : Nat.Prime 91822282147 :=
  certify 2 (factor 1 z152 noFactors) (by decide +kernel)

private lemma z154 : Nat.Prime 22249841004178944461 :=
  certify 2 (factor 1 z153 noFactors) (by decide +kernel)

private lemma z155 : Nat.Prime 1182266884102822267511362171 :=
  certify 2 (factor 1 z154 noFactors) (by decide +kernel)

private lemma z156 : Nat.Prime 8969 :=
  by norm_num

private lemma z157 : Nat.Prime 8971 :=
  by norm_num

private lemma z158 : Nat.Prime 13417 :=
  certify 2 (factor 1 z16 noFactors) (by decide +kernel)

private lemma z159 : Nat.Prime 4320112997 :=
  certify 2 (factor 1 z158 noFactors) (by decide +kernel)

private lemma z160 : Nat.Prime 1985195604833429 :=
  certify 2 (factor 1 z159 noFactors) (by decide +kernel)

private lemma z161 : Nat.Prime 79211881234889091923261236169 :=
  certify 2 (factor 1 z160 noFactors) (by decide +kernel)

private lemma z162 : Nat.Prime 981199 :=
  certify 2 (factor 2 z7 noFactors) (by decide +kernel)

private lemma z163 : Nat.Prime 3924797 :=
  certify 2 (factor 1 z162 noFactors) (by decide +kernel)

private lemma z164 : Nat.Prime 6114173080620179 :=
  certify 2 (factor 1 z163 noFactors) (by decide +kernel)

private lemma z165 : Nat.Prime 440220461804652889 :=
  certify 2 (factor 1 z164 noFactors) (by decide +kernel)

private lemma z166 : Nat.Prime 79211881234889091923261236171 :=
  certify 2 (factor 1 z165 noFactors) (by decide +kernel)

private lemma z167 : Nat.Prime 2857 :=
  by norm_num

private lemma z168 : Nat.Prime 28571 :=
  certify 2 (factor 1 z167 noFactors) (by decide +kernel)

private lemma z169 : Nat.Prime 2381 :=
  by norm_num

private lemma z170 : Nat.Prime 28573 :=
  certify 2 (factor 1 z169 noFactors) (by decide +kernel)

private lemma z171 : Nat.Prime 2939 :=
  by norm_num

private lemma z172 : Nat.Prime 339830693 :=
  certify 2 (factor 1 z171 noFactors) (by decide +kernel)

private lemma z173 : Nat.Prime 26847696573005723 :=
  certify 2 (factor 1 z172 noFactors) (by decide +kernel)

private lemma z174 : Nat.Prime 118826189893875460100391869 :=
  certify 2 (factor 1 z173 noFactors) (by decide +kernel)

private lemma z175 : Nat.Prime 5624043567677125526551547159771 :=
  certify 2 (factor 1 z174 noFactors) (by decide +kernel)

private lemma z176 : Nat.Prime 4877 :=
  by norm_num

private lemma z177 : Nat.Prime 614503 :=
  certify 2 (factor 1 z176 noFactors) (by decide +kernel)

private lemma z178 : Nat.Prime 13519067 :=
  certify 2 (factor 1 z177 noFactors) (by decide +kernel)

private lemma z179 : Nat.Prime 50642424983 :=
  certify 2 (factor 1 z178 noFactors) (by decide +kernel)

private lemma z180 : Nat.Prime 242619046311605959 :=
  certify 2 (factor 1 z179 noFactors) (by decide +kernel)

private lemma z181 : Nat.Prime 5624043567677125526551547159773 :=
  certify 2 (factor 1 z180 noFactors) (by decide +kernel)

private lemma z182 : Nat.Prime 2609 :=
  by norm_num

private lemma z183 : Nat.Prime 52181 :=
  certify 2 (factor 1 z182 noFactors) (by decide +kernel)

private lemma z184 : Nat.Prime 223 :=
  by norm_num

private lemma z185 : Nat.Prime 52183 :=
  certify 2 (factor 1 z184 noFactors) (by decide +kernel)

private lemma z186 : Nat.Prime 2711 :=
  by norm_num

private lemma z187 : Nat.Prime 259930681 :=
  certify 2 (factor 1 z186 noFactors) (by decide +kernel)

private lemma z188 : Nat.Prime 134074561762029073 :=
  certify 2 (factor 1 z187 noFactors) (by decide +kernel)

private lemma z189 : Nat.Prime 1340745617620290731 :=
  certify 2 (factor 1 z188 noFactors) (by decide +kernel)

private lemma z190 : Nat.Prime 410555180440430163438262940629781 :=
  certify 2 (factor 1 z189 noFactors) (by decide +kernel)

private lemma z191 : Nat.Prime 1103 :=
  by norm_num

private lemma z192 : Nat.Prime 5439997 :=
  certify 2 (factor 1 z191 noFactors) (by decide +kernel)

private lemma z193 : Nat.Prime 152319917 :=
  certify 2 (factor 1 z192 noFactors) (by decide +kernel)

private lemma z194 : Nat.Prime 8429 :=
  by norm_num

private lemma z195 : Nat.Prime 15087911 :=
  certify 2 (factor 1 z194 noFactors) (by decide +kernel)

private lemma z196 : Nat.Prime 134962255240115109611526278971 :=
  certify 2 (factor 1 z195 (factor 1 z193 noFactors)) (by decide +kernel)

private lemma z197 : Nat.Prime 410555180440430163438262940629783 :=
  certify 2 (factor 1 z196 noFactors) (by decide +kernel)

private lemma z198 : Nat.Prime 7 :=
  by norm_num

private lemma z199 : Nat.Prime 13721 :=
  certify 2 (factor 3 z198 noFactors) (by decide +kernel)

private lemma z200 : Nat.Prime 2287 :=
  by norm_num

private lemma z201 : Nat.Prime 13723 :=
  certify 2 (factor 1 z200 noFactors) (by decide +kernel)

private lemma z202 : Nat.Prime 13 :=
  by norm_num

private lemma z203 : Nat.Prime 62869 :=
  certify 2 (factor 2 z202 noFactors) (by decide +kernel)

private lemma z204 : Nat.Prime 377465477 :=
  certify 2 (factor 1 z203 noFactors) (by decide +kernel)

private lemma z205 : Nat.Prime 115038167306885428607 :=
  certify 2 (factor 1 z204 noFactors) (by decide +kernel)

private lemma z206 : Nat.Prime 32433859254793982911622772305644121 :=
  certify 2 (factor 1 z205 noFactors) (by decide +kernel)

private lemma z207 : Nat.Prime 5839 :=
  by norm_num

private lemma z208 : Nat.Prime 23075729 :=
  certify 2 (factor 1 z207 noFactors) (by decide +kernel)

private lemma z209 : Nat.Prime 10105726883685547589 :=
  certify 2 (factor 1 z208 noFactors) (by decide +kernel)

private lemma z210 : Nat.Prime 833130514846118911456926737 :=
  certify 2 (factor 1 z209 noFactors) (by decide +kernel)

private lemma z211 : Nat.Prime 32433859254793982911622772305644123 :=
  certify 2 (factor 1 z210 noFactors) (by decide +kernel)

private lemma z212 : Nat.Prime 379 :=
  by norm_num

private lemma z213 : Nat.Prime 58367 :=
  certify 2 (factor 1 z212 noFactors) (by decide +kernel)

private lemma z214 : Nat.Prime 58369 :=
  certify 7 (factor 10 z53 noFactors) (by decide +kernel)

private lemma z215 : Nat.Prime 557 :=
  by norm_num

private lemma z216 : Nat.Prime 7517273 :=
  certify 2 (factor 1 z215 noFactors) (by decide +kernel)

private lemma z217 : Nat.Prime 766761847 :=
  certify 2 (factor 1 z216 noFactors) (by decide +kernel)

private lemma z218 : Nat.Prime 17117 :=
  certify 2 (factor 1 z56 noFactors) (by decide +kernel)

private lemma z219 : Nat.Prime 97301577764381948734868316916949567 :=
  certify 2 (factor 1 z218 (factor 1 z217 noFactors)) (by decide +kernel)

private lemma z220 : Nat.Prime 641 :=
  by norm_num

private lemma z221 : Nat.Prime 62819 :=
  certify 2 (factor 1 z220 noFactors) (by decide +kernel)

private lemma z222 : Nat.Prime 67033526711 :=
  certify 2 (factor 1 z221 noFactors) (by decide +kernel)

private lemma z223 : Nat.Prime 45651976763045753 :=
  certify 2 (factor 1 z222 noFactors) (by decide +kernel)

private lemma z224 : Nat.Prime 13093534759362678509437 :=
  certify 2 (factor 1 z223 noFactors) (by decide +kernel)

private lemma z225 : Nat.Prime 97301577764381948734868316916949569 :=
  certify 2 (factor 1 z224 noFactors) (by decide +kernel)

private lemma z226 : Nat.Prime 7877 :=
  by norm_num

private lemma z227 : Nat.Prime 7879 :=
  by norm_num

private lemma z228 : Nat.Prime 2551 :=
  by norm_num

private lemma z229 : Nat.Prime 162105847 :=
  certify 2 (factor 1 z228 noFactors) (by decide +kernel)

private lemma z230 : Nat.Prime 6130869070475521 :=
  certify 2 (factor 1 z229 noFactors) (by decide +kernel)

private lemma z231 : Nat.Prime 1334624814173244907620561131 :=
  certify 2 (factor 1 z230 noFactors) (by decide +kernel)

private lemma z232 : Nat.Prime 8076030954443701744994070304101977477 :=
  certify 2 (factor 1 z231 noFactors) (by decide +kernel)

private lemma z233 : Nat.Prime 1873 :=
  by norm_num

private lemma z234 : Nat.Prime 1243673 :=
  certify 2 (factor 1 z233 noFactors) (by decide +kernel)

private lemma z235 : Nat.Prime 2969 :=
  by norm_num

private lemma z236 : Nat.Prime 531306341346344619889 :=
  certify 2 (factor 1 z235 (factor 1 z234 noFactors)) (by decide +kernel)

private lemma z237 : Nat.Prime 8076030954443701744994070304101977479 :=
  certify 2 (factor 1 z236 noFactors) (by decide +kernel)

private lemma z238 : Nat.Prime 233 :=
  by norm_num

private lemma z239 : Nat.Prime 10253 :=
  certify 2 (factor 1 z238 noFactors) (by decide +kernel)

private lemma z240 : Nat.Prime 20507 :=
  certify 2 (factor 1 z239 noFactors) (by decide +kernel)

private lemma z241 : Nat.Prime 1709 :=
  by norm_num

private lemma z242 : Nat.Prime 20509 :=
  certify 2 (factor 1 z241 noFactors) (by decide +kernel)

private lemma z243 : Nat.Prime 1031 :=
  by norm_num

private lemma z244 : Nat.Prime 37 :=
  by norm_num

private lemma z245 : Nat.Prime 5278071089046789147551338721 :=
  certify 3 (factor 5 z53 (factor 1 z244 (factor 1 z11 (factor 3 z198 (factor 1 z243 noFactors))))) (by decide +kernel)

private lemma z246 : Nat.Prime 718766754945489455304472257065075314907 :=
  certify 2 (factor 1 z245 noFactors) (by decide +kernel)

private lemma z247 : Nat.Prime 1621 :=
  by norm_num

private lemma z248 : Nat.Prime 175069 :=
  certify 2 (factor 1 z247 noFactors) (by decide +kernel)

private lemma z249 : Nat.Prime 360992279 :=
  certify 2 (factor 1 z248 noFactors) (by decide +kernel)

private lemma z250 : Nat.Prime 2820071683549 :=
  certify 2 (factor 1 z249 noFactors) (by decide +kernel)

private lemma z251 : Nat.Prime 14566187699107604424438089 :=
  certify 2 (factor 1 z250 noFactors) (by decide +kernel)

private lemma z252 : Nat.Prime 18432520032457134082025539839449 :=
  certify 2 (factor 1 z251 noFactors) (by decide +kernel)

private lemma z253 : Nat.Prime 718766754945489455304472257065075314909 :=
  certify 2 (factor 1 z252 noFactors) (by decide +kernel)

private lemma z254 : Nat.Prime 113 :=
  by norm_num

private lemma z255 : Nat.Prime 91079 :=
  certify 2 (factor 1 z254 noFactors) (by decide +kernel)

private lemma z256 : Nat.Prime 11 :=
  by norm_num

private lemma z257 : Nat.Prime 91081 :=
  certify 2 (factor 1 z256 (factor 1 z6 noFactors)) (by decide +kernel)

private lemma z258 : Nat.Prime 2671 :=
  by norm_num

private lemma z259 : Nat.Prime 287137843 :=
  certify 2 (factor 1 z258 noFactors) (by decide +kernel)

private lemma z260 : Nat.Prime 1722827059 :=
  certify 2 (factor 1 z259 noFactors) (by decide +kernel)

private lemma z261 : Nat.Prime 398779333692613 :=
  certify 2 (factor 1 z260 noFactors) (by decide +kernel)

private lemma z262 : Nat.Prime 54233989382195369 :=
  certify 2 (factor 1 z261 noFactors) (by decide +kernel)

private lemma z263 : Nat.Prime 1084679787643907381 :=
  certify 2 (factor 1 z262 noFactors) (by decide +kernel)

private lemma z264 : Nat.Prime 5154925472292885347850245061887 :=
  certify 2 (factor 1 z263 noFactors) (by decide +kernel)

private lemma z265 : Nat.Prime 69720375229712477164533808935312303647879 :=
  certify 2 (factor 1 z264 noFactors) (by decide +kernel)

private lemma z266 : Nat.Prime 569773 :=
  certify 2 (factor 1 z7 (factor 2 z198 noFactors)) (by decide +kernel)

private lemma z267 : Nat.Prime 1146999770387 :=
  certify 2 (factor 1 z266 noFactors) (by decide +kernel)

private lemma z268 : Nat.Prime 251089719735418171 :=
  certify 2 (factor 1 z267 noFactors) (by decide +kernel)

private lemma z269 : Nat.Prime 6536367584152405827473 :=
  certify 2 (factor 1 z268 noFactors) (by decide +kernel)

private lemma z270 : Nat.Prime 69589546881575115946554286875985451 :=
  certify 2 (factor 1 z269 noFactors) (by decide +kernel)

private lemma z271 : Nat.Prime 69720375229712477164533808935312303647881 :=
  certify 2 (factor 1 z270 noFactors) (by decide +kernel)

private lemma z272 : Nat.Prime 863 :=
  by norm_num

private lemma z273 : Nat.Prime 79397 :=
  certify 2 (factor 1 z272 noFactors) (by decide +kernel)

private lemma z274 : Nat.Prime 401 :=
  by norm_num

private lemma z275 : Nat.Prime 79399 :=
  certify 2 (factor 1 z274 noFactors) (by decide +kernel)

private lemma z276 : Nat.Prime 2971 :=
  by norm_num

private lemma z277 : Nat.Prime 17827 :=
  certify 2 (factor 1 z276 noFactors) (by decide +kernel)

private lemma z278 : Nat.Prime 564331513 :=
  certify 2 (factor 1 z277 noFactors) (by decide +kernel)

private lemma z279 : Nat.Prime 72111215270897506157 :=
  certify 2 (factor 1 z278 noFactors) (by decide +kernel)

private lemma z280 : Nat.Prime 60535778773182496673666047 :=
  certify 2 (factor 1 z279 noFactors) (by decide +kernel)

private lemma z281 : Nat.Prime 7041757898200960193617914702466542659316197 :=
  certify 2 (factor 1 z280 noFactors) (by decide +kernel)

private lemma z282 : Nat.Prime 89 :=
  by norm_num

private lemma z283 : Nat.Prime 19937 :=
  certify 2 (factor 1 z282 noFactors) (by decide +kernel)

private lemma z284 : Nat.Prime 358867 :=
  certify 2 (factor 1 z283 noFactors) (by decide +kernel)

private lemma z285 : Nat.Prime 5741873 :=
  certify 2 (factor 1 z284 noFactors) (by decide +kernel)

private lemma z286 : Nat.Prime 9803 :=
  by norm_num

private lemma z287 : Nat.Prime 5644252313806979646983976170582625701 :=
  certify 2 (factor 1 z10 (factor 1 z286 (factor 1 z285 noFactors))) (by decide +kernel)

private lemma z288 : Nat.Prime 7041757898200960193617914702466542659316199 :=
  certify 2 (factor 1 z287 noFactors) (by decide +kernel)

private lemma z289 : Nat.Prime 42017 :=
  certify 2 (factor 1 z0 noFactors) (by decide +kernel)

private lemma z290 : Nat.Prime 149 :=
  by norm_num

private lemma z291 : Nat.Prime 42019 :=
  certify 2 (factor 1 z290 noFactors) (by decide +kernel)

private lemma z292 : Nat.Prime 647 :=
  by norm_num

private lemma z293 : Nat.Prime 469723 :=
  certify 2 (factor 1 z292 noFactors) (by decide +kernel)

private lemma z294 : Nat.Prime 5636677 :=
  certify 2 (factor 1 z293 noFactors) (by decide +kernel)

private lemma z295 : Nat.Prime 608761117 :=
  certify 2 (factor 1 z294 noFactors) (by decide +kernel)

private lemma z296 : Nat.Prime 1091368536545809464373 :=
  certify 2 (factor 1 z295 noFactors) (by decide +kernel)

private lemma z297 : Nat.Prime 1194433854270633008750521052213201 :=
  certify 2 (factor 1 z296 noFactors) (by decide +kernel)

private lemma z298 : Nat.Prime 725301063514698899942645214354053893901432417 :=
  certify 2 (factor 1 z297 noFactors) (by decide +kernel)

private lemma z299 : Nat.Prime 1097 :=
  by norm_num

private lemma z300 : Nat.Prime 351041 :=
  certify 2 (factor 1 z299 noFactors) (by decide +kernel)

private lemma z301 : Nat.Prime 835181879209487 :=
  certify 2 (factor 1 z300 noFactors) (by decide +kernel)

private lemma z302 : Nat.Prime 45099821477312299 :=
  certify 2 (factor 1 z301 noFactors) (by decide +kernel)

private lemma z303 : Nat.Prime 10828557336345637614499 :=
  certify 2 (factor 1 z302 noFactors) (by decide +kernel)

private lemma z304 : Nat.Prime 450294728274596994561326417 :=
  certify 2 (factor 1 z303 noFactors) (by decide +kernel)

private lemma z305 : Nat.Prime 725301063514698899942645214354053893901432419 :=
  certify 2 (factor 1 z304 noFactors) (by decide +kernel)

private lemma z306 : Nat.Prime 52859 :=
  certify 2 (factor 1 z29 noFactors) (by decide +kernel)

private lemma z307 : Nat.Prime 52861 :=
  certify 2 (factor 1 z63 noFactors) (by decide +kernel)

private lemma z308 : Nat.Prime 122741 :=
  certify 2 (factor 2 z7 noFactors) (by decide +kernel)

private lemma z309 : Nat.Prime 2161 :=
  by norm_num

private lemma z310 : Nat.Prime 24120843250192008159057542129189 :=
  certify 2 (factor 1 z71 (factor 1 z309 (factor 1 z308 noFactors))) (by decide +kernel)

private lemma z311 : Nat.Prime 77607213796072782293863037935883766647448825659 :=
  certify 2 (factor 1 z310 noFactors) (by decide +kernel)

private lemma z312 : Nat.Prime 210157 :=
  certify 2 (factor 1 z101 noFactors) (by decide +kernel)

private lemma z313 : Nat.Prime 13842200963 :=
  certify 2 (factor 1 z312 noFactors) (by decide +kernel)

private lemma z314 : Nat.Prime 1091839949192133741701 :=
  certify 2 (factor 1 z313 noFactors) (by decide +kernel)

private lemma z315 : Nat.Prime 13029032022184803576690977997001 :=
  certify 2 (factor 1 z314 noFactors) (by decide +kernel)

private lemma z316 : Nat.Prime 673053736202022583164702541369077659 :=
  certify 2 (factor 1 z315 noFactors) (by decide +kernel)

private lemma z317 : Nat.Prime 1293453563267879704897717298931396110790813761 :=
  certify 2 (factor 1 z316 noFactors) (by decide +kernel)

private lemma z318 : Nat.Prime 77607213796072782293863037935883766647448825661 :=
  certify 2 (factor 1 z317 noFactors) (by decide +kernel)

private lemma z319 : Nat.Prime 6823 :=
  by norm_num

private lemma z320 : Nat.Prime 109169 :=
  certify 2 (factor 1 z319 noFactors) (by decide +kernel)

private lemma z321 : Nat.Prime 1213 :=
  by norm_num

private lemma z322 : Nat.Prime 109171 :=
  certify 2 (factor 1 z321 noFactors) (by decide +kernel)

private lemma z323 : Nat.Prime 4391 :=
  by norm_num

private lemma z324 : Nat.Prime 26347 :=
  certify 2 (factor 1 z323 noFactors) (by decide +kernel)

private lemma z325 : Nat.Prime 1861 :=
  by norm_num

private lemma z326 : Nat.Prime 83 :=
  by norm_num

private lemma z327 : Nat.Prime 1406269699377260026985867 :=
  certify 2 (factor 1 z326 (factor 1 z325 (factor 1 z324 noFactors))) (by decide +kernel)

private lemma z328 : Nat.Prime 390656432100393778244452331768347 :=
  certify 2 (factor 1 z327 noFactors) (by decide +kernel)

private lemma z329 : Nat.Prime 10889938701230576962342353200374440973 :=
  certify 2 (factor 1 z328 noFactors) (by decide +kernel)

private lemma z330 : Nat.Prime 528699143985745829376941945938208160285744771523 :=
  certify 2 (factor 1 z329 noFactors) (by decide +kernel)

private lemma z331 : Nat.Prime 8459186303771933270031071135011330564571916344369 :=
  certify 2 (factor 1 z330 noFactors) (by decide +kernel)

private lemma z332 : Nat.Prime 1907 :=
  by norm_num

private lemma z333 : Nat.Prime 34327 :=
  certify 2 (factor 1 z332 noFactors) (by decide +kernel)

private lemma z334 : Nat.Prime 2213 :=
  by norm_num

private lemma z335 : Nat.Prime 1223 :=
  by norm_num

private lemma z336 : Nat.Prime 311 :=
  by norm_num

private lemma z337 : Nat.Prime 293 :=
  by norm_num

private lemma z338 : Nat.Prime 8459186303771933270031071135011330564571916344371 :=
  certify 2 (factor 2 z40 (factor 1 z337 (factor 1 z336 (factor 1 z335 (factor 1 z334 (factor 1 z333 noFactors)))))) (by decide +kernel)

private lemma z339 : Nat.Prime 131 :=
  by norm_num

private lemma z340 : Nat.Prime 54497 :=
  certify 2 (factor 1 z339 noFactors) (by decide +kernel)

private lemma z341 : Nat.Prime 1089941 :=
  certify 2 (factor 1 z340 noFactors) (by decide +kernel)

private lemma z342 : Nat.Prime 25951 :=
  certify 2 (factor 1 z137 noFactors) (by decide +kernel)

private lemma z343 : Nat.Prime 1089943 :=
  certify 2 (factor 1 z342 noFactors) (by decide +kernel)

private lemma z344 : Nat.Prime 73 :=
  by norm_num

private lemma z345 : Nat.Prime 63803 :=
  certify 2 (factor 1 z344 noFactors) (by decide +kernel)

private lemma z346 : Nat.Prime 128371637 :=
  certify 2 (factor 1 z345 noFactors) (by decide +kernel)

private lemma z347 : Nat.Prime 977 :=
  by norm_num

private lemma z348 : Nat.Prime 1221251 :=
  certify 2 (factor 1 z347 noFactors) (by decide +kernel)

private lemma z349 : Nat.Prime 5717 :=
  by norm_num

private lemma z350 : Nat.Prime 955888052326228459513511038256280353796626535667541 :=
  certify 2 (factor 1 z349 (factor 1 z348 (factor 1 z346 noFactors))) (by decide +kernel)

private lemma z351 : Nat.Prime 331 :=
  by norm_num

private lemma z352 : Nat.Prime 15889 :=
  certify 2 (factor 1 z351 noFactors) (by decide +kernel)

private lemma z353 : Nat.Prime 2131 :=
  by norm_num

private lemma z354 : Nat.Prime 28008205890211 :=
  certify 2 (factor 1 z353 (factor 1 z352 noFactors)) (by decide +kernel)

private lemma z355 : Nat.Prime 25317144922744282694819 :=
  certify 2 (factor 1 z354 noFactors) (by decide +kernel)

private lemma z356 : Nat.Prime 3244240218980143361644885937 :=
  certify 2 (factor 1 z355 noFactors) (by decide +kernel)

private lemma z357 : Nat.Prime 25953921751841146893159087497 :=
  certify 2 (factor 1 z356 noFactors) (by decide +kernel)

private lemma z358 : Nat.Prime 4740899070721814938385797876727003 :=
  certify 2 (factor 1 z357 noFactors) (by decide +kernel)

private lemma z359 : Nat.Prime 1082896671318488728527599016506230051632382103 :=
  certify 2 (factor 1 z358 noFactors) (by decide +kernel)

private lemma z360 : Nat.Prime 955888052326228459513511038256280353796626535667543 :=
  certify 2 (factor 1 z359 noFactors) (by decide +kernel)

private lemma z361 : Nat.Prime 547 :=
  by norm_num

private lemma z362 : Nat.Prime 25163 :=
  certify 2 (factor 1 z361 noFactors) (by decide +kernel)

private lemma z363 : Nat.Prime 150979 :=
  certify 2 (factor 1 z362 noFactors) (by decide +kernel)

private lemma z364 : Nat.Prime 603917 :=
  certify 2 (factor 1 z363 noFactors) (by decide +kernel)

private lemma z365 : Nat.Prime 4793 :=
  by norm_num

private lemma z366 : Nat.Prime 603919 :=
  certify 2 (factor 1 z365 noFactors) (by decide +kernel)

private lemma z367 : Nat.Prime 6857 :=
  by norm_num

private lemma z368 : Nat.Prime 57118811 :=
  certify 2 (factor 1 z367 noFactors) (by decide +kernel)

private lemma z369 : Nat.Prime 607319 :=
  certify 2 (factor 1 z62 noFactors) (by decide +kernel)

private lemma z370 : Nat.Prime 5477 :=
  by norm_num

private lemma z371 : Nat.Prime 239 :=
  by norm_num

private lemma z372 : Nat.Prime 10514768575588513054648621420819083891762891880957517 :=
  certify 2 (factor 1 z371 (factor 1 z370 (factor 1 z369 (factor 1 z368 noFactors)))) (by decide +kernel)

private lemma z373 : Nat.Prime 10337 :=
  certify 3 (factor 5 z53 noFactors) (by decide +kernel)

private lemma z374 : Nat.Prime 475543349 :=
  certify 2 (factor 1 z373 noFactors) (by decide +kernel)

private lemma z375 : Nat.Prime 2027 :=
  by norm_num

private lemma z376 : Nat.Prime 2108081 :=
  certify 2 (factor 1 z375 noFactors) (by decide +kernel)

private lemma z377 : Nat.Prime 593143 :=
  certify 2 (factor 2 z256 noFactors) (by decide +kernel)

private lemma z378 : Nat.Prime 10514768575588513054648621420819083891762891880957519 :=
  certify 2 (factor 1 z377 (factor 1 z376 (factor 1 z374 noFactors))) (by decide +kernel)

private lemma z379 : Nat.Prime 917687 :=
  certify 2 (factor 1 z0 noFactors) (by decide +kernel)

private lemma z380 : Nat.Prime 38237 :=
  certify 2 (factor 2 z256 noFactors) (by decide +kernel)

private lemma z381 : Nat.Prime 917689 :=
  certify 2 (factor 1 z380 noFactors) (by decide +kernel)

private lemma z382 : Nat.Prime 97 :=
  by norm_num

private lemma z383 : Nat.Prime 57289577129805364006035950318622512993348988001 :=
  certify 2 (factor 1 z326 (factor 1 z282 (factor 1 z382 (factor 1 z1 (factor 1 z29 (factor 1 z30 (factor 1 z254 (factor 3 z12 noFactors)))))))) (by decide +kernel)

private lemma z384 : Nat.Prime 52573842877942565273243107104095419458814459402685687 :=
  certify 2 (factor 1 z383 noFactors) (by decide +kernel)

private lemma z385 : Nat.Prime 9173 :=
  by norm_num

private lemma z386 : Nat.Prime 458651 :=
  certify 2 (factor 1 z385 noFactors) (by decide +kernel)

private lemma z387 : Nat.Prime 196771 :=
  certify 2 (factor 1 z73 noFactors) (by decide +kernel)

private lemma z388 : Nat.Prime 353 :=
  by norm_num

private lemma z389 : Nat.Prime 63541 :=
  certify 2 (factor 1 z388 noFactors) (by decide +kernel)

private lemma z390 : Nat.Prime 109542926549401263988472057306768440960704337 :=
  certify 2 (factor 1 z389 (factor 1 z387 (factor 1 z386 noFactors))) (by decide +kernel)

private lemma z391 : Nat.Prime 2190576786580940219718462796003975810783935808445237 :=
  certify 2 (factor 1 z390 noFactors) (by decide +kernel)

private lemma z392 : Nat.Prime 52573842877942565273243107104095419458814459402685689 :=
  certify 2 (factor 1 z391 noFactors) (by decide +kernel)

private lemma z393 : Nat.Prime 4231 :=
  by norm_num

private lemma z394 : Nat.Prime 93083 :=
  certify 2 (factor 1 z393 noFactors) (by decide +kernel)

private lemma z395 : Nat.Prime 1861661 :=
  certify 2 (factor 1 z394 noFactors) (by decide +kernel)

private lemma z396 : Nat.Prime 421 :=
  by norm_num

private lemma z397 : Nat.Prime 1861663 :=
  certify 2 (factor 1 z396 noFactors) (by decide +kernel)

private lemma z398 : Nat.Prime 2729 :=
  by norm_num

private lemma z399 : Nat.Prime 9791653 :=
  certify 2 (factor 1 z398 noFactors) (by decide +kernel)

private lemma z400 : Nat.Prime 562753 :=
  certify 2 (factor 1 z347 noFactors) (by decide +kernel)

private lemma z401 : Nat.Prime 739 :=
  by norm_num

private lemma z402 : Nat.Prime 65033 :=
  certify 2 (factor 1 z401 noFactors) (by decide +kernel)

private lemma z403 : Nat.Prime 54499544017750622105433014408164183893433 :=
  certify 2 (factor 1 z402 (factor 1 z400 (factor 1 z399 noFactors))) (by decide +kernel)

private lemma z404 : Nat.Prime 165460615637890888712094631743186462300462589 :=
  certify 2 (factor 1 z403 noFactors) (by decide +kernel)

private lemma z405 : Nat.Prime 6676878045498705789701874602220118271269436344026397661 :=
  certify 2 (factor 1 z404 noFactors) (by decide +kernel)

private lemma z406 : Nat.Prime 295973 :=
  certify 2 (factor 1 z321 noFactors) (by decide +kernel)

private lemma z407 : Nat.Prime 870752567 :=
  certify 2 (factor 1 z406 noFactors) (by decide +kernel)

private lemma z408 : Nat.Prime 27271804955452271 :=
  certify 2 (factor 1 z407 noFactors) (by decide +kernel)

private lemma z409 : Nat.Prime 2715855333101376435421831 :=
  certify 2 (factor 1 z408 noFactors) (by decide +kernel)

private lemma z410 : Nat.Prime 79658857873366152584423023015016039 :=
  certify 2 (factor 1 z409 noFactors) (by decide +kernel)

private lemma z411 : Nat.Prime 964567678888103922708551682856409348395931597 :=
  certify 2 (factor 1 z410 noFactors) (by decide +kernel)

private lemma z412 : Nat.Prime 63661466806614858898764411068523016994131485403 :=
  certify 2 (factor 1 z411 noFactors) (by decide +kernel)

private lemma z413 : Nat.Prime 22536159249541660050162601518257148015922545832663 :=
  certify 2 (factor 1 z412 noFactors) (by decide +kernel)

private lemma z414 : Nat.Prime 6676878045498705789701874602220118271269436344026397663 :=
  certify 2 (factor 1 z413 noFactors) (by decide +kernel)

private lemma z415 : Nat.Prime 84349 :=
  certify 2 (factor 1 z52 noFactors) (by decide +kernel)

private lemma z416 : Nat.Prime 2867867 :=
  certify 2 (factor 1 z415 noFactors) (by decide +kernel)

private lemma z417 : Nat.Prime 67 :=
  by norm_num

private lemma z418 : Nat.Prime 2867869 :=
  certify 2 (factor 1 z45 (factor 1 z417 noFactors)) (by decide +kernel)

private lemma z419 : Nat.Prime 431 :=
  by norm_num

private lemma z420 : Nat.Prime 1844681 :=
  certify 2 (factor 1 z419 noFactors) (by decide +kernel)

private lemma z421 : Nat.Prime 22136173 :=
  certify 2 (factor 1 z420 noFactors) (by decide +kernel)

private lemma z422 : Nat.Prime 3359011 :=
  certify 2 (factor 1 z52 (factor 1 z326 noFactors)) (by decide +kernel)

private lemma z423 : Nat.Prime 7079 :=
  by norm_num

private lemma z424 : Nat.Prime 17 :=
  by norm_num

private lemma z425 : Nat.Prime 13353756090997411579403749204440236542538872688051939867 :=
  certify 2 (factor 1 z424 (factor 1 z423 (factor 1 z422 (factor 1 z421 noFactors)))) (by decide +kernel)

private lemma z426 : Nat.Prime 701 :=
  by norm_num

private lemma z427 : Nat.Prime 147211 :=
  certify 2 (factor 1 z426 noFactors) (by decide +kernel)

private lemma z428 : Nat.Prime 12954569 :=
  certify 2 (factor 1 z427 noFactors) (by decide +kernel)

private lemma z429 : Nat.Prime 769 :=
  by norm_num

private lemma z430 : Nat.Prime 13353756090997411579403749204440236542538872688051939869 :=
  certify 2 (factor 2 z53 (factor 2 z40 (factor 1 z31 (factor 1 z45 (factor 1 z417 (factor 1 z290 (factor 1 z429 (factor 1 z428 noFactors)))))))) (by decide +kernel)

private lemma z431 : Nat.Prime 328919 :=
  certify 2 (factor 1 z29 noFactors) (by decide +kernel)

private lemma z432 : Nat.Prime 2741 :=
  by norm_num

private lemma z433 : Nat.Prime 328921 :=
  certify 2 (factor 1 z432 noFactors) (by decide +kernel)

private lemma z434 : Nat.Prime 251 :=
  by norm_num

private lemma z435 : Nat.Prime 140735701 :=
  certify 2 (factor 1 z282 (factor 1 z434 noFactors)) (by decide +kernel)

private lemma z436 : Nat.Prime 28211 :=
  certify 2 (factor 1 z39 noFactors) (by decide +kernel)

private lemma z437 : Nat.Prime 225689 :=
  certify 2 (factor 1 z436 noFactors) (by decide +kernel)

private lemma z438 : Nat.Prime 4513781 :=
  certify 2 (factor 1 z437 noFactors) (by decide +kernel)

private lemma z439 : Nat.Prime 53 :=
  by norm_num

private lemma z440 : Nat.Prime 1749342047920660916901891145781670987072592322134428760919 :=
  certify 2 (factor 1 z31 (factor 1 z439 (factor 1 z29 (factor 1 z438 (factor 1 z435 noFactors))))) (by decide +kernel)

private lemma z441 : Nat.Prime 229 :=
  by norm_num

private lemma z442 : Nat.Prime 144271 :=
  certify 2 (factor 1 z441 noFactors) (by decide +kernel)

private lemma z443 : Nat.Prime 5770841 :=
  certify 2 (factor 1 z442 noFactors) (by decide +kernel)

private lemma z444 : Nat.Prime 59370433675366936453 :=
  certify 2 (factor 1 z443 noFactors) (by decide +kernel)

private lemma z445 : Nat.Prime 13036322344702370438603929 :=
  certify 2 (factor 1 z444 noFactors) (by decide +kernel)

private lemma z446 : Nat.Prime 260725377915615143177702614477823 :=
  certify 2 (factor 1 z445 noFactors) (by decide +kernel)

private lemma z447 : Nat.Prime 4984026324234899076984963178358064469 :=
  certify 2 (factor 1 z446 noFactors) (by decide +kernel)

private lemma z448 : Nat.Prime 5658130375614302732170836387549523985434545230687 :=
  certify 2 (factor 1 z447 noFactors) (by decide +kernel)

private lemma z449 : Nat.Prime 1749342047920660916901891145781670987072592322134428760921 :=
  certify 2 (factor 1 z448 noFactors) (by decide +kernel)

private lemma z450 : Nat.Prime 11904257 :=
  certify 3 (factor 8 z53 noFactors) (by decide +kernel)

private lemma z451 : Nat.Prime 257 :=
  by norm_num

private lemma z452 : Nat.Prime 992021 :=
  certify 2 (factor 1 z451 noFactors) (by decide +kernel)

private lemma z453 : Nat.Prime 1984043 :=
  certify 2 (factor 1 z452 noFactors) (by decide +kernel)

private lemma z454 : Nat.Prime 11904259 :=
  certify 2 (factor 1 z453 noFactors) (by decide +kernel)

private lemma z455 : Nat.Prime 15361627 :=
  certify 2 (factor 1 z417 (factor 1 z1 noFactors)) (by decide +kernel)

private lemma z456 : Nat.Prime 10473403672331 :=
  certify 2 (factor 1 z455 noFactors) (by decide +kernel)

private lemma z457 : Nat.Prime 2468791092317516831816485877784869 :=
  certify 2 (factor 1 z456 noFactors) (by decide +kernel)

private lemma z458 : Nat.Prime 202851230010867866525642643498712182652726897 :=
  certify 2 (factor 1 z457 noFactors) (by decide +kernel)

private lemma z459 : Nat.Prime 239659860565130545615559086972088925228945148132416707088257 :=
  certify 2 (factor 1 z458 noFactors) (by decide +kernel)

private lemma z460 : Nat.Prime 151 :=
  by norm_num

private lemma z461 : Nat.Prime 105097 :=
  certify 2 (factor 1 z460 noFactors) (by decide +kernel)

private lemma z462 : Nat.Prime 15331 :=
  certify 2 (factor 1 z344 noFactors) (by decide +kernel)

private lemma z463 : Nat.Prime 6829771712962169 :=
  certify 2 (factor 1 z462 (factor 1 z461 noFactors)) (by decide +kernel)

private lemma z464 : Nat.Prime 2396832053135409145349257 :=
  certify 2 (factor 1 z463 noFactors) (by decide +kernel)

private lemma z465 : Nat.Prime 533229251777646597441161098760053437151 :=
  certify 2 (factor 1 z464 noFactors) (by decide +kernel)

private lemma z466 : Nat.Prime 1292902713967245670203313234646101987916197867144187 :=
  certify 2 (factor 1 z465 noFactors) (by decide +kernel)

private lemma z467 : Nat.Prime 239659860565130545615559086972088925228945148132416707088259 :=
  certify 2 (factor 1 z466 noFactors) (by decide +kernel)

private lemma z468 : Nat.Prime 761 :=
  by norm_num

private lemma z469 : Nat.Prime 1480907 :=
  certify 2 (factor 1 z468 noFactors) (by decide +kernel)

private lemma z470 : Nat.Prime 1480909 :=
  certify 2 (factor 1 z272 noFactors) (by decide +kernel)

private lemma z471 : Nat.Prime 967 :=
  by norm_num

private lemma z472 : Nat.Prime 27077 :=
  certify 2 (factor 1 z471 noFactors) (by decide +kernel)

private lemma z473 : Nat.Prime 2274469 :=
  certify 2 (factor 1 z472 noFactors) (by decide +kernel)

private lemma z474 : Nat.Prime 1811 :=
  by norm_num

private lemma z475 : Nat.Prime 1542973 :=
  certify 2 (factor 1 z474 noFactors) (by decide +kernel)

private lemma z476 : Nat.Prime 467 :=
  by norm_num

private lemma z477 : Nat.Prime 40163 :=
  certify 2 (factor 1 z476 noFactors) (by decide +kernel)

private lemma z478 : Nat.Prime 17118561468937896115397077640863494659210367723744049656761 :=
  certify 2 (factor 1 z72 (factor 1 z477 (factor 1 z475 (factor 1 z473 noFactors)))) (by decide +kernel)

private lemma z479 : Nat.Prime 33312720618553145840562713089120360606823375590405920632056907 :=
  certify 2 (factor 1 z478 noFactors) (by decide +kernel)

private lemma z480 : Nat.Prime 6091 :=
  by norm_num

private lemma z481 : Nat.Prime 18151181 :=
  certify 2 (factor 1 z480 noFactors) (by decide +kernel)

private lemma z482 : Nat.Prime 27045259691 :=
  certify 2 (factor 1 z481 noFactors) (by decide +kernel)

private lemma z483 : Nat.Prime 54090519383 :=
  certify 2 (factor 1 z482 noFactors) (by decide +kernel)

private lemma z484 : Nat.Prime 108181038767 :=
  certify 2 (factor 1 z483 noFactors) (by decide +kernel)

private lemma z485 : Nat.Prime 1590334832981261561 :=
  certify 2 (factor 1 z484 noFactors) (by decide +kernel)

private lemma z486 : Nat.Prime 3180669665962523123 :=
  certify 2 (factor 1 z485 noFactors) (by decide +kernel)

private lemma z487 : Nat.Prime 637416885518330909018413971455239 :=
  certify 2 (factor 1 z486 noFactors) (by decide +kernel)

private lemma z488 : Nat.Prime 171979666494672461633167442511329242258488336299 :=
  certify 2 (factor 1 z487 noFactors) (by decide +kernel)

private lemma z489 : Nat.Prime 33312720618553145840562713089120360606823375590405920632056909 :=
  certify 2 (factor 1 z488 noFactors) (by decide +kernel)

private lemma z490 : Nat.Prime 47 :=
  by norm_num

private lemma z491 : Nat.Prime 2246789 :=
  certify 2 (factor 1 z244 (factor 1 z490 noFactors)) (by decide +kernel)

private lemma z492 : Nat.Prime 2246791 :=
  certify 2 (factor 1 z21 noFactors) (by decide +kernel)

private lemma z493 : Nat.Prime 139 :=
  by norm_num

private lemma z494 : Nat.Prime 137 :=
  by norm_num

private lemma z495 : Nat.Prime 127 :=
  by norm_num

private lemma z496 : Nat.Prime 2209196137848528089986168810888670284164185923625407548001 :=
  certify 2 (factor 1 z29 (factor 1 z30 (factor 1 z254 (factor 2 z256 (factor 3 z12 (factor 1 z495 (factor 1 z339 (factor 1 z494 (factor 1 z493 (factor 1 z290 noFactors)))))))))) (by decide +kernel)

private lemma z497 : Nat.Prime 4963595372164418730243844250278933730416682962970482173958070789 :=
  certify 2 (factor 1 z496 noFactors) (by decide +kernel)

private lemma z498 : Nat.Prime 14771 :=
  certify 2 (factor 1 z101 noFactors) (by decide +kernel)

private lemma z499 : Nat.Prime 445463819 :=
  certify 2 (factor 1 z498 noFactors) (by decide +kernel)

private lemma z500 : Nat.Prime 174827621332379 :=
  certify 2 (factor 1 z499 noFactors) (by decide +kernel)

private lemma z501 : Nat.Prime 117115275254347368311 :=
  certify 2 (factor 1 z500 noFactors) (by decide +kernel)

private lemma z502 : Nat.Prime 69194489568534997920869949801353738521447 :=
  certify 2 (factor 1 z501 noFactors) (by decide +kernel)

private lemma z503 : Nat.Prime 3563590119275471566019011700121360460179927780497807 :=
  certify 2 (factor 1 z502 noFactors) (by decide +kernel)

private lemma z504 : Nat.Prime 4963595372164418730243844250278933730416682962970482173958070791 :=
  certify 2 (factor 1 z503 noFactors) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value14 : a 14 = 5354228880 := by
  have hx : x 14 = 23 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 23 = 12 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case14 : ∃ p : ℕ, p < a 14 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 14 + p).Prime ∧ (a 14 + p + 2).Prime := by
  rw [value14]
  exact ⟨101, by decide, z0, z1, z5, z9⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value15 : a 15 = 26771144400 := by
  have hx : x 15 = 25 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 25 = 13 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case15 : ∃ p : ℕ, p < a 15 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 15 + p).Prime ∧ (a 15 + p + 2).Prime := by
  rw [value15]
  exact ⟨59, by decide, z10, z11, z15, z19⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value16 : a 16 = 80313433200 := by
  have hx : x 16 = 27 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 27 = 14 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case16 : ∃ p : ℕ, p < a 16 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 16 + p).Prime ∧ (a 16 + p + 2).Prime := by
  rw [value16]
  exact ⟨821, by decide, z20, z21, z24, z28⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value17 : a 17 = 2329089562800 := by
  have hx : x 17 = 29 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 29 = 15 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case17 : ∃ p : ℕ, p < a 17 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 17 + p).Prime ∧ (a 17 + p + 2).Prime := by
  rw [value17]
  exact ⟨107, by decide, z29, z30, z33, z36⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value18 : a 18 = 72201776446800 := by
  have hx : x 18 = 31 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 31 = 16 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case18 : ∃ p : ℕ, p < a 18 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 18 + p).Prime ∧ (a 18 + p + 2).Prime := by
  rw [value18]
  exact ⟨521, by decide, z37, z38, z42, z44⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value19 : a 19 = 144403552893600 := by
  have hx : x 19 = 32 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 32 = 17 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case19 : ∃ p : ℕ, p < a 19 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 19 + p).Prime ∧ (a 19 + p + 2).Prime := by
  rw [value19]
  exact ⟨41, by decide, z45, z16, z48, z51⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value20 : a 20 = 5342931457063200 := by
  have hx : x 20 = 37 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 37 = 18 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case20 : ∃ p : ℕ, p < a 20 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 20 + p).Prime ∧ (a 20 + p + 2).Prime := by
  rw [value20]
  exact ⟨59, by decide, z10, z11, z55, z60⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value21 : a 21 = 219060189739591200 := by
  have hx : x 21 = 41 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 41 = 19 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case21 : ∃ p : ℕ, p < a 21 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 21 + p).Prime ∧ (a 21 + p + 2).Prime := by
  rw [value21]
  exact ⟨281, by decide, z61, z62, z66, z70⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value22 : a 22 = 9419588158802421600 := by
  have hx : x 22 = 43 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 43 = 20 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case22 : ∃ p : ℕ, p < a 22 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 22 + p).Prime ∧ (a 22 + p + 2).Prime := by
  rw [value22]
  exact ⟨809, by decide, z71, z72, z76, z82⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value23 : a 23 = 442720643463713815200 := by
  have hx : x 23 = 47 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 47 = 21 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case23 : ∃ p : ℕ, p < a 23 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 23 + p).Prime ∧ (a 23 + p + 2).Prime := by
  rw [value23]
  exact ⟨1997, by decide, z83, z84, z88, z92⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value24 : a 24 = 3099044504245996706400 := by
  have hx : x 24 = 49 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 49 = 22 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case24 : ∃ p : ℕ, p < a 24 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 24 + p).Prime ∧ (a 24 + p + 2).Prime := by
  rw [value24]
  exact ⟨4271, by decide, z93, z94, z100, z105⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value25 : a 25 = 164249358725037825439200 := by
  have hx : x 25 = 53 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 53 = 23 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case25 : ∃ p : ℕ, p < a 25 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 25 + p).Prime ∧ (a 25 + p + 2).Prime := by
  rw [value25]
  exact ⟨461, by decide, z106, z107, z113, z118⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value26 : a 26 = 9690712164777231700912800 := by
  have hx : x 26 = 59 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 59 = 24 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case26 : ∃ p : ℕ, p < a 26 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 26 + p).Prime ∧ (a 26 + p + 2).Prime := by
  rw [value26]
  exact ⟨2087, by decide, z119, z120, z126, z133⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value27 : a 27 = 591133442051411133755680800 := by
  have hx : x 27 = 61 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 61 = 25 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case27 : ∃ p : ℕ, p < a 27 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 27 + p).Prime ∧ (a 27 + p + 2).Prime := by
  rw [value27]
  exact ⟨1289, by decide, z134, z135, z141, z145⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value28 : a 28 = 1182266884102822267511361600 := by
  have hx : x 28 = 64 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 64 = 26 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case28 : ∃ p : ℕ, p < a 28 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 28 + p).Prime ∧ (a 28 + p + 2).Prime := by
  rw [value28]
  exact ⟨569, by decide, z146, z147, z151, z155⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value29 : a 29 = 79211881234889091923261227200 := by
  have hx : x 29 = 67 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 67 = 27 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case29 : ∃ p : ℕ, p < a 29 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 29 + p).Prime ∧ (a 29 + p + 2).Prime := by
  rw [value29]
  exact ⟨8969, by decide, z156, z157, z161, z166⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value30 : a 30 = 5624043567677125526551547131200 := by
  have hx : x 30 = 71 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 71 = 28 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case30 : ∃ p : ℕ, p < a 30 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 30 + p).Prime ∧ (a 30 + p + 2).Prime := by
  rw [value30]
  exact ⟨28571, by decide, z168, z170, z175, z181⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value31 : a 31 = 410555180440430163438262940577600 := by
  have hx : x 31 = 73 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 73 = 29 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case31 : ∃ p : ℕ, p < a 31 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 31 + p).Prime ∧ (a 31 + p + 2).Prime := by
  rw [value31]
  exact ⟨52181, by decide, z183, z185, z190, z197⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value32 : a 32 = 32433859254793982911622772305630400 := by
  have hx : x 32 = 79 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 79 = 30 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case32 : ∃ p : ℕ, p < a 32 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 32 + p).Prime ∧ (a 32 + p + 2).Prime := by
  rw [value32]
  exact ⟨13721, by decide, z199, z201, z206, z211⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value33 : a 33 = 97301577764381948734868316916891200 := by
  have hx : x 33 = 81 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 81 = 31 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case33 : ∃ p : ℕ, p < a 33 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 33 + p).Prime ∧ (a 33 + p + 2).Prime := by
  rw [value33]
  exact ⟨58367, by decide, z213, z214, z219, z225⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value34 : a 34 = 8076030954443701744994070304101969600 := by
  have hx : x 34 = 83 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 83 = 32 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case34 : ∃ p : ℕ, p < a 34 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 34 + p).Prime ∧ (a 34 + p + 2).Prime := by
  rw [value34]
  exact ⟨7877, by decide, z226, z227, z232, z237⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value35 : a 35 = 718766754945489455304472257065075294400 := by
  have hx : x 35 = 89 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 89 = 33 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case35 : ∃ p : ℕ, p < a 35 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 35 + p).Prime ∧ (a 35 + p + 2).Prime := by
  rw [value35]
  exact ⟨20507, by decide, z240, z242, z246, z253⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value36 : a 36 = 69720375229712477164533808935312303556800 := by
  have hx : x 36 = 97 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 97 = 34 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case36 : ∃ p : ℕ, p < a 36 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 36 + p).Prime ∧ (a 36 + p + 2).Prime := by
  rw [value36]
  exact ⟨91079, by decide, z255, z257, z265, z271⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value37 : a 37 = 7041757898200960193617914702466542659236800 := by
  have hx : x 37 = 101 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 101 = 35 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case37 : ∃ p : ℕ, p < a 37 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 37 + p).Prime ∧ (a 37 + p + 2).Prime := by
  rw [value37]
  exact ⟨79397, by decide, z273, z275, z281, z288⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value38 : a 38 = 725301063514698899942645214354053893901390400 := by
  have hx : x 38 = 103 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 103 = 36 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case38 : ∃ p : ℕ, p < a 38 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 38 + p).Prime ∧ (a 38 + p + 2).Prime := by
  rw [value38]
  exact ⟨42017, by decide, z289, z291, z298, z305⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value39 : a 39 = 77607213796072782293863037935883766647448772800 := by
  have hx : x 39 = 107 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 107 = 37 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case39 : ∃ p : ℕ, p < a 39 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 39 + p).Prime ∧ (a 39 + p + 2).Prime := by
  rw [value39]
  exact ⟨52859, by decide, z306, z307, z311, z318⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value40 : a 40 = 8459186303771933270031071135011330564571916235200 := by
  have hx : x 40 = 109 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 109 = 38 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case40 : ∃ p : ℕ, p < a 40 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 40 + p).Prime ∧ (a 40 + p + 2).Prime := by
  rw [value40]
  exact ⟨109169, by decide, z320, z322, z331, z338⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value41 : a 41 = 955888052326228459513511038256280353796626534577600 := by
  have hx : x 41 = 113 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 113 = 39 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case41 : ∃ p : ℕ, p < a 41 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 41 + p).Prime ∧ (a 41 + p + 2).Prime := by
  rw [value41]
  exact ⟨1089941, by decide, z341, z343, z350, z360⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value42 : a 42 = 10514768575588513054648621420819083891762891880353600 := by
  have hx : x 42 = 121 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 121 = 40 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case42 : ∃ p : ℕ, p < a 42 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 42 + p).Prime ∧ (a 42 + p + 2).Prime := by
  rw [value42]
  exact ⟨603917, by decide, z364, z366, z372, z378⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value43 : a 43 = 52573842877942565273243107104095419458814459401768000 := by
  have hx : x 43 = 125 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 125 = 41 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case43 : ∃ p : ℕ, p < a 43 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 43 + p).Prime ∧ (a 43 + p + 2).Prime := by
  rw [value43]
  exact ⟨917687, by decide, z379, z381, z384, z392⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value44 : a 44 = 6676878045498705789701874602220118271269436344024536000 := by
  have hx : x 44 = 127 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 127 = 42 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case44 : ∃ p : ℕ, p < a 44 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 44 + p).Prime ∧ (a 44 + p + 2).Prime := by
  rw [value44]
  exact ⟨1861661, by decide, z395, z397, z405, z414⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value45 : a 45 = 13353756090997411579403749204440236542538872688049072000 := by
  have hx : x 45 = 128 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 128 = 43 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case45 : ∃ p : ℕ, p < a 45 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 45 + p).Prime ∧ (a 45 + p + 2).Prime := by
  rw [value45]
  exact ⟨2867867, by decide, z416, z418, z425, z430⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value46 : a 46 = 1749342047920660916901891145781670987072592322134428432000 := by
  have hx : x 46 = 131 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 131 = 44 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case46 : ∃ p : ℕ, p < a 46 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 46 + p).Prime ∧ (a 46 + p + 2).Prime := by
  rw [value46]
  exact ⟨328919, by decide, z431, z433, z440, z449⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value47 : a 47 = 239659860565130545615559086972088925228945148132416695184000 := by
  have hx : x 47 = 137 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 137 = 45 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case47 : ∃ p : ℕ, p < a 47 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 47 + p).Prime ∧ (a 47 + p + 2).Prime := by
  rw [value47]
  exact ⟨11904257, by decide, z450, z454, z459, z467⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value48 : a 48 = 33312720618553145840562713089120360606823375590405920630576000 := by
  have hx : x 48 = 139 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 139 = 46 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case48 : ∃ p : ℕ, p < a 48 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 48 + p).Prime ∧ (a 48 + p + 2).Prime := by
  rw [value48]
  exact ⟨1480907, by decide, z469, z470, z479, z489⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma value49 : a 49 = 4963595372164418730243844250278933730416682962970482173955824000 := by
  have hx : x 49 = 149 := by
    unfold x
    norm_num
    rw [← show Nat.count IsPrimePow 149 = 47 from by decide +kernel]
    exact Nat.nth_count (by decide +kernel)
  unfold a
  rw [hx]
  decide +kernel

private lemma case49 : ∃ p : ℕ, p < a 49 ∧ p.Prime ∧ (p + 2).Prime ∧
      (a 49 + p).Prime ∧ (a 49 + p + 2).Prime := by
  rw [value49]
  exact ⟨2246789, by decide, z491, z492, z497, z504⟩

def H1 : Prop := ∀ n : ℕ, 49 < n → (x n).Prime →
    ∃ p : ℕ, p < a n ∧ p.Prime ∧ (p + 2).Prime ∧
      (a n + p).Prime ∧ (a n + p + 2).Prime

def H2 : Prop := ∀ n : ℕ, 49 < n → ¬ (x n).Prime →
    ∃ p : ℕ, p < a n ∧ p.Prime ∧ (p + 2).Prime ∧
      (a n + p).Prime ∧ (a n + p + 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a051451_R1.H2 := by
  intro primeStep powerStep n hn
  by_cases h : 49 < n
  · by_cases hp : (x n).Prime
    · exact primeStep n h hp
    · exact powerStep n h hp
  interval_cases n
  · exact case14
  · exact case15
  · exact case16
  · exact case17
  · exact case18
  · exact case19
  · exact case20
  · exact case21
  · exact case22
  · exact case23
  · exact case24
  · exact case25
  · exact case26
  · exact case27
  · exact case28
  · exact case29
  · exact case30
  · exact case31
  · exact case32
  · exact case33
  · exact case34
  · exact case35
  · exact case36
  · exact case37
  · exact case38
  · exact case39
  · exact case40
  · exact case41
  · exact case42
  · exact case43
  · exact case44
  · exact case45
  · exact case46
  · exact case47
  · exact case48
  · exact case49

end OMA.R_oeis_a051451_R1_H2_R1
