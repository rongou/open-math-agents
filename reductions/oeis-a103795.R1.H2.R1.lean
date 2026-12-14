import OMAReductions.R_oeis_a103795_R1

/-!
Kernel certificates for 24 of the 28 indices from 12 through 39. The bases need not be minimal. To factor the quotient minus
one, use divisors of b^(p-1)-1 coming from proper divisors of p-1.
The recursive BLS verifier is adapted from oeis-a033919.R1.H1.R1.
-/

namespace OMA.R_oeis_a103795_R1_H2_R1
open OMA.S_oeis_a103795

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

private def powMod (a n e : ℕ) : ℕ := powModAux 1152 a n e

private theorem powMod_eq (a n e : ℕ) (he : e < 2 ^ 1152) : powMod a n e = a ^ e % n :=
  powModAux_eq a n 1152 e he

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
  decide (2 ≤ n ∧ n < 2 ^ 1152 ∧ 0 < f ∧ (n - 1) % f = 0 ∧ n < f ^ 3 ∧
    (r / f = 0 ∨ (r % f) ^ 2 < 4 * (r / f) ∨ d.sqrt ^ 2 ≠ d) ∧
    powMod a n (n - 1) = 1) &&
    fs.all (fun qe => decide ((powMod a n ((n - 1) / qe.1) - 1).Coprime n))

private theorem certify (a : ℕ) {n : ℕ} {fs : List (ℕ × ℕ)}
    (hfactors : PrimeFactors fs) (h : checkCertificate n a fs = true) : n.Prime := by
  simp only [checkCertificate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hn, hbound, hfpos, hfd, hs, hd, ha⟩, hcoprime⟩ := h
  have he : n - 1 < 2 ^ 1152 := (Nat.sub_le n 1).trans_lt hbound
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

private lemma z0 : Nat.Prime 5 :=
  by norm_num

private lemma z1 : Nat.Prime 28751 :=
  certify 2 (factor 4 z0 noFactors) (by decide +kernel)

private lemma z2 : Nat.Prime 487824887233 :=
  certify 3 (factor 1 z1 noFactors) (by decide +kernel)

private lemma z3 : Nat.Prime 269 :=
  by norm_num

private lemma z4 : Nat.Prime 38737 :=
  certify 3 (factor 1 z3 noFactors) (by decide +kernel)

private lemma z5 : Nat.Prime 20988936657440586486151264256610222593863921 :=
  certify 3 (factor 1 z4 (factor 1 z2 noFactors)) (by decide +kernel)

private lemma z6 : Nat.Prime 280837 :=
  certify 2 (factor 1 z3 noFactors) (by decide +kernel)

private lemma z7 : Nat.Prime 4674531865001 :=
  certify 2 (factor 1 z6 noFactors) (by decide +kernel)

private lemma z8 : Nat.Prime 1231 :=
  by norm_num

private lemma z9 : Nat.Prime 4106617 :=
  certify 2 (factor 1 z8 noFactors) (by decide +kernel)

private lemma z10 : Nat.Prime 80350068223 :=
  certify 2 (factor 1 z9 noFactors) (by decide +kernel)

private lemma z11 : Nat.Prime 3214002728921 :=
  certify 2 (factor 1 z10 noFactors) (by decide +kernel)

private lemma z12 : Nat.Prime 254760179343040585394724919772965278539769280548173566545431025735121201 :=
  certify 2 (factor 1 z11 (factor 1 z7 noFactors)) (by decide +kernel)

private lemma z13 : Nat.Prime 5419 :=
  by norm_num

private lemma z14 : Nat.Prime 337 :=
  by norm_num

private lemma z15 : Nat.Prime 2932031007403 :=
  certify 3 (factor 1 z14 (factor 1 z13 noFactors)) (by decide +kernel)

private lemma z16 : Nat.Prime 1109 :=
  by norm_num

private lemma z17 : Nat.Prime 577 :=
  by norm_num

private lemma z18 : Nat.Prime 7505944891 :=
  certify 2 (factor 1 z17 (factor 1 z16 noFactors)) (by decide +kernel)

private lemma z19 : Nat.Prime 2579 :=
  by norm_num

private lemma z20 : Nat.Prime 990000731 :=
  certify 2 (factor 1 z19 noFactors) (by decide +kernel)

private lemma z21 : Nat.Prime 534577564460822791430647883899825591 :=
  certify 2 (factor 1 z20 (factor 1 z18 noFactors)) (by decide +kernel)

private lemma z22 : Nat.Prime 563 :=
  by norm_num

private lemma z23 : Nat.Prime 11261 :=
  certify 2 (factor 1 z22 noFactors) (by decide +kernel)

private lemma z24 : Nat.Prime 563051 :=
  certify 2 (factor 1 z23 noFactors) (by decide +kernel)

private lemma z25 : Nat.Prime 213907579309 :=
  certify 2 (factor 1 z24 noFactors) (by decide +kernel)

private lemma z26 : Nat.Prime 1900381976777332243781 :=
  certify 2 (factor 1 z25 noFactors) (by decide +kernel)

private lemma z27 : Nat.Prime 9090909090909090909090909090909090909090909090909091 :=
  certify 2 (factor 1 z26 noFactors) (by decide +kernel)

private lemma z28 : Nat.Prime 113 :=
  by norm_num

private lemma z29 : Nat.Prime 53 :=
  by norm_num

private lemma z30 : Nat.Prime 5030761 :=
  certify 2 (factor 1 z29 (factor 1 z28 noFactors)) (by decide +kernel)

private lemma z31 : Nat.Prime 43 :=
  by norm_num

private lemma z32 : Nat.Prime 55987 :=
  certify 2 (factor 1 z31 noFactors) (by decide +kernel)

private lemma z33 : Nat.Prime 7369130657357778596659 :=
  certify 2 (factor 1 z32 (factor 1 z30 noFactors)) (by decide +kernel)

private lemma z34 : Nat.Prime 1163658999540220416412446482708919139658591671 :=
  certify 2 (factor 1 z33 noFactors) (by decide +kernel)

private lemma z35 : Nat.Prime 1321 :=
  by norm_num

private lemma z36 : Nat.Prime 331 :=
  by norm_num

private lemma z37 : Nat.Prime 151 :=
  by norm_num

private lemma z38 : Nat.Prime 768614336404564651 :=
  certify 3 (factor 1 z37 (factor 1 z36 (factor 1 z35 noFactors))) (by decide +kernel)

private lemma z39 : Nat.Prime 2437 :=
  by norm_num

private lemma z40 : Nat.Prime 38993 :=
  certify 2 (factor 1 z39 noFactors) (by decide +kernel)

private lemma z41 : Nat.Prime 5855734783 :=
  certify 2 (factor 1 z40 noFactors) (by decide +kernel)

private lemma z42 : Nat.Prime 386478495679 :=
  certify 2 (factor 1 z41 noFactors) (by decide +kernel)

private lemma z43 : Nat.Prime 3701 :=
  by norm_num

private lemma z44 : Nat.Prime 190771747 :=
  certify 2 (factor 1 z43 noFactors) (by decide +kernel)

private lemma z45 : Nat.Prime 11293772630057337854244300009061892827351888021 :=
  certify 2 (factor 1 z44 (factor 1 z42 noFactors)) (by decide +kernel)

private lemma z46 : Nat.Prime 32423 :=
  certify 2 (factor 1 z31 noFactors) (by decide +kernel)

private lemma z47 : Nat.Prime 907 :=
  by norm_num

private lemma z48 : Nat.Prime 1044824081885137 :=
  certify 2 (factor 1 z47 (factor 1 z46 noFactors)) (by decide +kernel)

private lemma z49 : Nat.Prime 15847742140298988107796995089 :=
  certify 2 (factor 1 z48 noFactors) (by decide +kernel)

private lemma z50 : Nat.Prime 215705995432930571983441069705642351 :=
  certify 2 (factor 1 z49 noFactors) (by decide +kernel)

private lemma z51 : Nat.Prime 109 :=
  by norm_num

private lemma z52 : Nat.Prime 103 :=
  by norm_num

private lemma z53 : Nat.Prime 9684836827 :=
  certify 2 (factor 1 z52 (factor 1 z51 noFactors)) (by decide +kernel)

private lemma z54 : Nat.Prime 241940286980392294866346515691753986238881230748539706614984397841871913292929505912794912772247507120137169830495951 :=
  certify 2 (factor 1 z53 (factor 1 z50 noFactors)) (by decide +kernel)

private lemma z55 : Nat.Prime 3 :=
  by norm_num

private lemma z56 : Nat.Prime 1338258845052393545608356556801 :=
  certify 5 (factor 24 z55 noFactors) (by decide +kernel)

private lemma z57 : Nat.Prime 2270592879503055132796830122631138446536900405466355275206194664966635063857148212298893851 :=
  certify 2 (factor 1 z56 noFactors) (by decide +kernel)

private lemma z58 : Nat.Prime 2731 :=
  by norm_num

private lemma z59 : Nat.Prime 22366891 :=
  certify 3 (factor 1 z58 noFactors) (by decide +kernel)

private lemma z60 : Nat.Prime 389 :=
  by norm_num

private lemma z61 : Nat.Prime 121369 :=
  certify 3 (factor 1 z60 noFactors) (by decide +kernel)

private lemma z62 : Nat.Prime 201487636602438195784363 :=
  certify 3 (factor 1 z61 (factor 1 z59 noFactors)) (by decide +kernel)

private lemma z63 : Nat.Prime 3257 :=
  by norm_num

private lemma z64 : Nat.Prime 2410181 :=
  certify 2 (factor 1 z63 noFactors) (by decide +kernel)

private lemma z65 : Nat.Prime 2293 :=
  by norm_num

private lemma z66 : Nat.Prime 366881 :=
  certify 2 (factor 1 z65 noFactors) (by decide +kernel)

private lemma z67 : Nat.Prime 2 :=
  by norm_num

private lemma z68 : Nat.Prime 23201 :=
  certify 3 (factor 5 z67 noFactors) (by decide +kernel)

private lemma z69 : Nat.Prime 73 :=
  by norm_num

private lemma z70 : Nat.Prime 20441 :=
  certify 2 (factor 1 z69 noFactors) (by decide +kernel)

private lemma z71 : Nat.Prime 11 :=
  by norm_num

private lemma z72 : Nat.Prime 6317 :=
  by norm_num

private lemma z73 : Nat.Prime 5821 :=
  by norm_num

private lemma z74 : Nat.Prime 491 :=
  by norm_num

private lemma z75 : Nat.Prime 421 :=
  by norm_num

private lemma z76 : Nat.Prime 101 :=
  by norm_num

private lemma z77 : Nat.Prime 71 :=
  by norm_num

private lemma z78 : Nat.Prime 61 :=
  by norm_num

private lemma z79 : Nat.Prime 521234652470418569425096812597450815380519696805863221839186464317852349173050307818962437211479901189910177073298342998733688016401 :=
  certify 2 (factor 1 z78 (factor 1 z77 (factor 1 z76 (factor 1 z37 (factor 1 z75 (factor 1 z74 (factor 1 z73 (factor 1 z72 (factor 4 z71 (factor 1 z70 (factor 1 z68 (factor 1 z66 (factor 1 z64 noFactors))))))))))))) (by decide +kernel)

private lemma z80 : Nat.Prime 1045305855873760432287571867480346008006256856822753106371701188056143273323891368200326181599978563771583499564159805044978526287976008582078570203913669055037355261957382611729016662050793147223127024325856612984041121900346651397477714577338377680331330811545489707007 :=
  certify 2 (factor 1 z79 noFactors) (by decide +kernel)

private lemma z81 : Nat.Prime 8707 :=
  by norm_num

private lemma z82 : Nat.Prime 2931542417 :=
  certify 3 (factor 1 z81 noFactors) (by decide +kernel)

private lemma z83 : Nat.Prime 137 :=
  by norm_num

private lemma z84 : Nat.Prime 5304641 :=
  certify 3 (factor 2 z71 (factor 1 z83 noFactors)) (by decide +kernel)

private lemma z85 : Nat.Prime 31 :=
  by norm_num

private lemma z86 : Nat.Prime 229153 :=
  certify 5 (factor 1 z85 (factor 5 z67 noFactors)) (by decide +kernel)

private lemma z87 : Nat.Prime 65537 :=
  certify 3 (factor 16 z67 noFactors) (by decide +kernel)

private lemma z88 : Nat.Prime 2113 :=
  by norm_num

private lemma z89 : Nat.Prime 683 :=
  by norm_num

private lemma z90 : Nat.Prime 397 :=
  by norm_num

private lemma z91 : Nat.Prime 353 :=
  by norm_num

private lemma z92 : Nat.Prime 8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 :=
  certify 3 (factor 1 z91 (factor 1 z90 (factor 1 z89 (factor 1 z88 (factor 1 z87 (factor 1 z86 (factor 1 z84 (factor 1 z82 noFactors)))))))) (by decide +kernel)

private lemma z93 : Nat.Prime 7 :=
  by norm_num

private lemma z94 : Nat.Prime 332329305696009423519900000001 :=
  certify 3 (factor 8 z0 (factor 8 z93 noFactors)) (by decide +kernel)

private lemma z95 : Nat.Prime 41 :=
  by norm_num

private lemma z96 : Nat.Prime 309021101 :=
  certify 2 (factor 1 z95 (factor 1 z28 noFactors)) (by decide +kernel)

private lemma z97 : Nat.Prime 5943093814433 :=
  certify 2 (factor 1 z96 noFactors) (by decide +kernel)

private lemma z98 : Nat.Prime 1901 :=
  by norm_num

private lemma z99 : Nat.Prime 171091 :=
  certify 2 (factor 1 z98 noFactors) (by decide +kernel)

private lemma z100 : Nat.Prime 221733937 :=
  certify 2 (factor 1 z99 noFactors) (by decide +kernel)

private lemma z101 : Nat.Prime 1201 :=
  by norm_num

private lemma z102 : Nat.Prime 1383553 :=
  certify 2 (factor 1 z101 noFactors) (by decide +kernel)

private lemma z103 : Nat.Prime 409 :=
  by norm_num

private lemma z104 : Nat.Prime 328837 :=
  certify 2 (factor 1 z103 noFactors) (by decide +kernel)

private lemma z105 : Nat.Prime 1328163474571821948566767038599029610666941731575011456877549103351411103205735662957746478873239436619718309859154929577464788732394366197183098591549295774647887323943661971831 :=
  certify 2 (factor 1 z104 (factor 1 z102 (factor 1 z100 (factor 1 z97 (factor 1 z94 noFactors))))) (by decide +kernel)

private lemma z106 : Nat.Prime 179 :=
  by norm_num

private lemma z107 : Nat.Prime 268501 :=
  certify 3 (factor 1 z106 noFactors) (by decide +kernel)

private lemma z108 : Nat.Prime 8101 :=
  by norm_num

private lemma z109 : Nat.Prime 4051 :=
  by norm_num

private lemma z110 : Nat.Prime 845100400152152934331135470251 :=
  certify 3 (factor 1 z109 (factor 1 z108 (factor 1 z107 noFactors))) (by decide +kernel)

private lemma z111 : Nat.Prime 211 :=
  by norm_num

private lemma z112 : Nat.Prime 12239 :=
  certify 2 (factor 1 z111 noFactors) (by decide +kernel)

private lemma z113 : Nat.Prime 244781 :=
  certify 2 (factor 1 z112 noFactors) (by decide +kernel)

private lemma z114 : Nat.Prime 9301679 :=
  certify 2 (factor 1 z113 noFactors) (by decide +kernel)

private lemma z115 : Nat.Prime 654652168021 :=
  certify 2 (factor 1 z114 noFactors) (by decide +kernel)

private lemma z116 : Nat.Prime 2333 :=
  by norm_num

private lemma z117 : Nat.Prime 17 :=
  by norm_num

private lemma z118 : Nat.Prime 60119016343 :=
  certify 2 (factor 2 z117 (factor 1 z116 noFactors)) (by decide +kernel)

private lemma z119 : Nat.Prime 1229 :=
  by norm_num

private lemma z120 : Nat.Prime 36871 :=
  certify 2 (factor 1 z119 noFactors) (by decide +kernel)

private lemma z121 : Nat.Prime 466344409 :=
  certify 2 (factor 1 z120 noFactors) (by decide +kernel)

private lemma z122 : Nat.Prime 164346021921044126127443451100580464515251340647713125993808110555013021 :=
  certify 2 (factor 1 z121 (factor 1 z118 (factor 1 z115 noFactors))) (by decide +kernel)

private lemma z123 : Nat.Prime 83 :=
  by norm_num

private lemma z124 : Nat.Prime 26561 :=
  certify 2 (factor 1 z123 noFactors) (by decide +kernel)

private lemma z125 : Nat.Prime 1646783 :=
  certify 2 (factor 1 z124 noFactors) (by decide +kernel)

private lemma z126 : Nat.Prime 267806438593 :=
  certify 2 (factor 1 z125 noFactors) (by decide +kernel)

private lemma z127 : Nat.Prime 86769286104133 :=
  certify 2 (factor 1 z126 noFactors) (by decide +kernel)

private lemma z128 : Nat.Prime 5113 :=
  by norm_num

private lemma z129 : Nat.Prime 122138321401 :=
  certify 2 (factor 1 z128 noFactors) (by decide +kernel)

private lemma z130 : Nat.Prime 10193 :=
  certify 2 (factor 2 z93 noFactors) (by decide +kernel)

private lemma z131 : Nat.Prime 47336293 :=
  certify 2 (factor 1 z130 noFactors) (by decide +kernel)

private lemma z132 : Nat.Prime 157 :=
  by norm_num

private lemma z133 : Nat.Prime 98911 :=
  certify 2 (factor 1 z132 noFactors) (by decide +kernel)

private lemma z134 : Nat.Prime 42729553 :=
  certify 2 (factor 1 z133 noFactors) (by decide +kernel)

private lemma z135 : Nat.Prime 328709659793174821447271005277366298899026266447901323291563136750903756308223422185268989357277060904562816749162181 :=
  certify 2 (factor 1 z134 (factor 1 z131 (factor 1 z129 (factor 1 z127 noFactors)))) (by decide +kernel)

private lemma z136 : Nat.Prime 23 :=
  by norm_num

private lemma z137 : Nat.Prime 131101 :=
  certify 3 (factor 1 z136 (factor 2 z0 noFactors)) (by decide +kernel)

private lemma z138 : Nat.Prime 4447 :=
  by norm_num

private lemma z139 : Nat.Prime 5935585931105174195145841 :=
  certify 2 (factor 1 z138 (factor 1 z137 noFactors)) (by decide +kernel)

private lemma z140 : Nat.Prime 2243 :=
  by norm_num

private lemma z141 : Nat.Prime 37 :=
  by norm_num

private lemma z142 : Nat.Prime 1928479348224241 :=
  certify 2 (factor 2 z141 (factor 1 z140 noFactors)) (by decide +kernel)

private lemma z143 : Nat.Prime 1187 :=
  by norm_num

private lemma z144 : Nat.Prime 6597347 :=
  certify 2 (factor 1 z143 noFactors) (by decide +kernel)

private lemma z145 : Nat.Prime 82903 :=
  certify 2 (factor 1 z14 noFactors) (by decide +kernel)

private lemma z146 : Nat.Prime 3481927 :=
  certify 2 (factor 1 z145 noFactors) (by decide +kernel)

private lemma z147 : Nat.Prime 512929 :=
  certify 2 (factor 1 z83 noFactors) (by decide +kernel)

private lemma z148 : Nat.Prime 29 :=
  by norm_num

private lemma z149 : Nat.Prime 13457 :=
  certify 2 (factor 2 z148 noFactors) (by decide +kernel)

private lemma z150 : Nat.Prime 9941 :=
  by norm_num

private lemma z151 : Nat.Prime 4817 :=
  by norm_num

private lemma z152 : Nat.Prime 2969 :=
  by norm_num

private lemma z153 : Nat.Prime 2801 :=
  by norm_num

private lemma z154 : Nat.Prime 1642732770601537049995947712101027090921163397926690165725709916426820574427611540858715535112834841458692584754244847547523885159276443578215162050281620907327560297959416253532718210085364474810364991172578431325737869623674392541 :=
  certify 2 (factor 1 z153 (factor 1 z152 (factor 1 z151 (factor 1 z150 (factor 1 z149 (factor 1 z147 (factor 1 z146 (factor 1 z144 (factor 1 z142 (factor 1 z139 noFactors)))))))))) (by decide +kernel)

private lemma z155 : Nat.Prime 174763 :=
  certify 3 (factor 1 z69 noFactors) (by decide +kernel)

private lemma z156 : Nat.Prime 699053 :=
  certify 2 (factor 1 z155 noFactors) (by decide +kernel)

private lemma z157 : Nat.Prime 77158673929 :=
  certify 3 (factor 1 z156 noFactors) (by decide +kernel)

private lemma z158 : Nat.Prime 1289 :=
  by norm_num

private lemma z159 : Nat.Prime 649657 :=
  certify 3 (factor 1 z158 noFactors) (by decide +kernel)

private lemma z160 : Nat.Prime 56713727820156410577229101238628035243 :=
  certify 3 (factor 1 z159 (factor 1 z157 noFactors)) (by decide +kernel)

private lemma z161 : Nat.Prime 79 :=
  by norm_num

private lemma z162 : Nat.Prime 116131 :=
  certify 2 (factor 1 z161 noFactors) (by decide +kernel)

private lemma z163 : Nat.Prime 25781083 :=
  certify 3 (factor 1 z162 noFactors) (by decide +kernel)

private lemma z164 : Nat.Prime 80513 :=
  certify 3 (factor 7 z67 noFactors) (by decide +kernel)

private lemma z165 : Nat.Prime 1777 :=
  by norm_num

private lemma z166 : Nat.Prime 593 :=
  by norm_num

private lemma z167 : Nat.Prime 15255571944415415288648558322393974819898699383244253308807563712097988277253338773528334738776116890765433406659194077876452761306660938631937039831301337084783756630152608542961 :=
  certify 3 (factor 1 z166 (factor 1 z165 (factor 1 z164 (factor 1 z163 (factor 1 z5 noFactors))))) (by decide +kernel)

private lemma z168 : Nat.Prime 44389 :=
  certify 2 (factor 1 z83 noFactors) (by decide +kernel)

private lemma z169 : Nat.Prime 62499713 :=
  certify 2 (factor 1 z168 noFactors) (by decide +kernel)

private lemma z170 : Nat.Prime 12365101344193891 :=
  certify 2 (factor 1 z169 noFactors) (by decide +kernel)

private lemma z171 : Nat.Prime 2823859963285899574633799 :=
  certify 2 (factor 1 z170 noFactors) (by decide +kernel)

private lemma z172 : Nat.Prime 64262888256253765260740023735375788151 :=
  certify 2 (factor 1 z171 noFactors) (by decide +kernel)

private lemma z173 : Nat.Prime 227 :=
  by norm_num

private lemma z174 : Nat.Prime 23609 :=
  certify 2 (factor 1 z173 noFactors) (by decide +kernel)

private lemma z175 : Nat.Prime 1605413 :=
  certify 2 (factor 1 z174 noFactors) (by decide +kernel)

private lemma z176 : Nat.Prime 3210827 :=
  certify 2 (factor 1 z175 noFactors) (by decide +kernel)

private lemma z177 : Nat.Prime 192649621 :=
  certify 2 (factor 1 z176 noFactors) (by decide +kernel)

private lemma z178 : Nat.Prime 1567 :=
  by norm_num

private lemma z179 : Nat.Prime 18427921 :=
  certify 2 (factor 1 z178 noFactors) (by decide +kernel)

private lemma z180 : Nat.Prime 3347 :=
  by norm_num

private lemma z181 : Nat.Prime 14961091 :=
  certify 2 (factor 1 z180 noFactors) (by decide +kernel)

private lemma z182 : Nat.Prime 127 :=
  by norm_num

private lemma z183 : Nat.Prime 601981 :=
  certify 2 (factor 1 z182 noFactors) (by decide +kernel)

private lemma z184 : Nat.Prime 455701 :=
  certify 2 (factor 1 z85 (factor 2 z93 noFactors)) (by decide +kernel)

private lemma z185 : Nat.Prime 47 :=
  by norm_num

private lemma z186 : Nat.Prime 345451 :=
  certify 2 (factor 1 z185 (factor 2 z93 noFactors)) (by decide +kernel)

private lemma z187 : Nat.Prime 853 :=
  by norm_num

private lemma z188 : Nat.Prime 127951 :=
  certify 2 (factor 1 z187 noFactors) (by decide +kernel)

private lemma z189 : Nat.Prime 13 :=
  by norm_num

private lemma z190 : Nat.Prime 81901 :=
  certify 2 (factor 1 z189 (factor 2 z0 noFactors)) (by decide +kernel)

private lemma z191 : Nat.Prime 43201 :=
  certify 13 (factor 6 z67 noFactors) (by decide +kernel)

private lemma z192 : Nat.Prime 21757 :=
  certify 3 (factor 2 z93 noFactors) (by decide +kernel)

private lemma z193 : Nat.Prime 139 :=
  by norm_num

private lemma z194 : Nat.Prime 12511 :=
  certify 2 (factor 1 z193 noFactors) (by decide +kernel)

private lemma z195 : Nat.Prime 11161 :=
  certify 2 (factor 1 z85 noFactors) (by decide +kernel)

private lemma z196 : Nat.Prime 2551 :=
  by norm_num

private lemma z197 : Nat.Prime 12435287531597994283199665992861647332020919277893017465227498303046109171475225191397489847314798278163350542450760222862176780424110370440738153189327565803966222442528186030697349633532087482268854914788513530587015185097173656671028441325504922963317624189043393834322064384965629702553667971710560474633282621561629577923 :=
  certify 2 (factor 1 z101 (factor 1 z196 (factor 1 z195 (factor 1 z194 (factor 1 z192 (factor 1 z191 (factor 1 z190 (factor 1 z188 (factor 1 z186 (factor 1 z184 (factor 1 z183 (factor 1 z181 (factor 1 z179 (factor 1 z177 (factor 1 z172 noFactors))))))))))))))) (by decide +kernel)

private lemma z198 : Nat.Prime 503 :=
  by norm_num

private lemma z199 : Nat.Prime 1008013 :=
  certify 2 (factor 1 z198 noFactors) (by decide +kernel)

private lemma z200 : Nat.Prime 659728380293 :=
  certify 2 (factor 1 z199 noFactors) (by decide +kernel)

private lemma z201 : Nat.Prime 92174159182574048847888178637 :=
  certify 2 (factor 1 z200 noFactors) (by decide +kernel)

private lemma z202 : Nat.Prime 3049 :=
  by norm_num

private lemma z203 : Nat.Prime 133338869 :=
  certify 2 (factor 1 z202 noFactors) (by decide +kernel)

private lemma z204 : Nat.Prime 291331 :=
  certify 2 (factor 1 z123 noFactors) (by decide +kernel)

private lemma z205 : Nat.Prime 677 :=
  by norm_num

private lemma z206 : Nat.Prime 176021 :=
  certify 2 (factor 1 z205 noFactors) (by decide +kernel)

private lemma z207 : Nat.Prime 29251 :=
  certify 2 (factor 3 z0 noFactors) (by decide +kernel)

private lemma z208 : Nat.Prime 2341 :=
  by norm_num

private lemma z209 : Nat.Prime 769 :=
  by norm_num

private lemma z210 : Nat.Prime 599 :=
  by norm_num

private lemma z211 : Nat.Prime 29059313744985348641571069570882053615035042185330868802011245817533100300549797118946303662679178408098212556379020891183986992599895865460499680454424087955434294502140603056558857746970232291919237 :=
  certify 2 (factor 3 z93 (factor 1 z210 (factor 1 z209 (factor 3 z189 (factor 1 z208 (factor 1 z207 (factor 1 z206 (factor 1 z204 (factor 1 z203 (factor 1 z201 noFactors)))))))))) (by decide +kernel)

private lemma z212 : Nat.Prime 9587 :=
  by norm_num

private lemma z213 : Nat.Prime 14572241 :=
  certify 2 (factor 1 z212 noFactors) (by decide +kernel)

private lemma z214 : Nat.Prime 1001724990823 :=
  certify 2 (factor 1 z213 noFactors) (by decide +kernel)

private lemma z215 : Nat.Prime 401 :=
  by norm_num

private lemma z216 : Nat.Prime 44111 :=
  certify 2 (factor 1 z215 noFactors) (by decide +kernel)

private lemma z217 : Nat.Prime 362063089 :=
  certify 2 (factor 1 z216 noFactors) (by decide +kernel)

private lemma z218 : Nat.Prime 2522827 :=
  certify 2 (factor 5 z55 noFactors) (by decide +kernel)

private lemma z219 : Nat.Prime 3361 :=
  by norm_num

private lemma z220 : Nat.Prime 907471 :=
  certify 2 (factor 1 z219 noFactors) (by decide +kernel)

private lemma z221 : Nat.Prime 67 :=
  by norm_num

private lemma z222 : Nat.Prime 236377 :=
  certify 2 (factor 1 z221 noFactors) (by decide +kernel)

private lemma z223 : Nat.Prime 216919 :=
  certify 2 (factor 1 z52 noFactors) (by decide +kernel)

private lemma z224 : Nat.Prime 41203 :=
  certify 2 (factor 1 z51 noFactors) (by decide +kernel)

private lemma z225 : Nat.Prime 29989 :=
  certify 2 (factor 2 z93 noFactors) (by decide +kernel)

private lemma z226 : Nat.Prime 3727 :=
  by norm_num

private lemma z227 : Nat.Prime 523 :=
  by norm_num

private lemma z228 : Nat.Prime 487 :=
  by norm_num

private lemma z229 : Nat.Prime 199 :=
  by norm_num

private lemma z230 : Nat.Prime 1367121016388245058934864192074438159408558405481055999286033631393409950300729989832090647504268768565157944240113207743155801159402581498846678167196861565484895122466661056667104291059889658947989683160503 :=
  certify 3 (factor 1 z229 (factor 3 z93 (factor 1 z228 (factor 1 z227 (factor 6 z55 (factor 1 z226 (factor 1 z225 (factor 1 z224 (factor 1 z223 (factor 1 z222 (factor 1 z220 (factor 1 z218 (factor 1 z217 (factor 1 z214 noFactors)))))))))))))) (by decide +kernel)

private lemma z231 : Nat.Prime 8963 :=
  by norm_num

private lemma z232 : Nat.Prime 19628971 :=
  certify 2 (factor 1 z231 noFactors) (by decide +kernel)

private lemma z233 : Nat.Prime 2812085643403 :=
  certify 2 (factor 1 z232 noFactors) (by decide +kernel)

private lemma z234 : Nat.Prime 11248342573613 :=
  certify 2 (factor 1 z233 noFactors) (by decide +kernel)

private lemma z235 : Nat.Prime 57912614113275649087721 :=
  certify 3 (factor 1 z234 noFactors) (by decide +kernel)

private lemma z236 : Nat.Prime 62357403192785191176690552862561408838653121833643 :=
  certify 3 (factor 1 z235 noFactors) (by decide +kernel)

set_option maxRecDepth 8192 in
private lemma case12 : ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime 12 + 1) ∧
      Nat.Prime ((b ^ nthPrime 12 + 1) / (b + 1)) := by
  have hx : nthPrime 12 = 37 := by
    unfold nthPrime
    rw [show 12 - 1 = Nat.count Nat.Prime 37 by decide +kernel]
    exact Nat.nth_count (by norm_num)
  rw [hx]
  exact ⟨16, by decide, by decide +kernel, z5⟩

set_option maxRecDepth 8192 in
private lemma case13 : ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime 13 + 1) ∧
      Nat.Prime ((b ^ nthPrime 13 + 1) / (b + 1)) := by
  have hx : nthPrime 13 = 41 := by
    unfold nthPrime
    rw [show 13 - 1 = Nat.count Nat.Prime 41 by decide +kernel]
    exact Nat.nth_count (by norm_num)
  rw [hx]
  exact ⟨61, by decide, by decide +kernel, z12⟩

set_option maxRecDepth 8192 in
private lemma case14 : ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime 14 + 1) ∧
      Nat.Prime ((b ^ nthPrime 14 + 1) / (b + 1)) := by
  have hx : nthPrime 14 = 43 := by
    unfold nthPrime
    rw [show 14 - 1 = Nat.count Nat.Prime 43 by decide +kernel]
    exact Nat.nth_count (by norm_num)
  rw [hx]
  exact ⟨2, by decide, by decide +kernel, z15⟩

set_option maxRecDepth 8192 in
private lemma case15 : ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime 15 + 1) ∧
      Nat.Prime ((b ^ nthPrime 15 + 1) / (b + 1)) := by
  have hx : nthPrime 15 = 47 := by
    unfold nthPrime
    rw [show 15 - 1 = Nat.count Nat.Prime 47 by decide +kernel]
    exact Nat.nth_count (by norm_num)
  rw [hx]
  exact ⟨6, by decide, by decide +kernel, z21⟩

set_option maxRecDepth 8192 in
private lemma case16 : ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime 16 + 1) ∧
      Nat.Prime ((b ^ nthPrime 16 + 1) / (b + 1)) := by
  have hx : nthPrime 16 = 53 := by
    unfold nthPrime
    rw [show 16 - 1 = Nat.count Nat.Prime 53 by decide +kernel]
    exact Nat.nth_count (by norm_num)
  rw [hx]
  exact ⟨10, by decide, by decide +kernel, z27⟩

set_option maxRecDepth 8192 in
private lemma case17 : ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime 17 + 1) ∧
      Nat.Prime ((b ^ nthPrime 17 + 1) / (b + 1)) := by
  have hx : nthPrime 17 = 59 := by
    unfold nthPrime
    rw [show 17 - 1 = Nat.count Nat.Prime 59 by decide +kernel]
    exact Nat.nth_count (by norm_num)
  rw [hx]
  exact ⟨6, by decide, by decide +kernel, z34⟩

set_option maxRecDepth 8192 in
private lemma case18 : ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime 18 + 1) ∧
      Nat.Prime ((b ^ nthPrime 18 + 1) / (b + 1)) := by
  have hx : nthPrime 18 = 61 := by
    unfold nthPrime
    rw [show 18 - 1 = Nat.count Nat.Prime 61 by decide +kernel]
    exact Nat.nth_count (by norm_num)
  rw [hx]
  exact ⟨2, by decide, by decide +kernel, z38⟩

set_option maxRecDepth 8192 in
private lemma case19 : ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime 19 + 1) ∧
      Nat.Prime ((b ^ nthPrime 19 + 1) / (b + 1)) := by
  have hx : nthPrime 19 = 67 := by
    unfold nthPrime
    rw [show 19 - 1 = Nat.count Nat.Prime 67 by decide +kernel]
    exact Nat.nth_count (by norm_num)
  rw [hx]
  exact ⟨5, by decide, by decide +kernel, z45⟩

set_option maxRecDepth 8192 in
private lemma case20 : ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime 20 + 1) ∧
      Nat.Prime ((b ^ nthPrime 20 + 1) / (b + 1)) := by
  have hx : nthPrime 20 = 71 := by
    unfold nthPrime
    rw [show 20 - 1 = Nat.count Nat.Prime 71 by decide +kernel]
    exact Nat.nth_count (by norm_num)
  rw [hx]
  exact ⟨46, by decide, by decide +kernel, z54⟩

set_option maxRecDepth 8192 in
private lemma case21 : ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime 21 + 1) ∧
      Nat.Prime ((b ^ nthPrime 21 + 1) / (b + 1)) := by
  have hx : nthPrime 21 = 73 := by
    unfold nthPrime
    rw [show 21 - 1 = Nat.count Nat.Prime 73 by decide +kernel]
    exact Nat.nth_count (by norm_num)
  rw [hx]
  exact ⟨18, by decide, by decide +kernel, z57⟩

set_option maxRecDepth 8192 in
private lemma case22 : ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime 22 + 1) ∧
      Nat.Prime ((b ^ nthPrime 22 + 1) / (b + 1)) := by
  have hx : nthPrime 22 = 79 := by
    unfold nthPrime
    rw [show 22 - 1 = Nat.count Nat.Prime 79 by decide +kernel]
    exact Nat.nth_count (by norm_num)
  rw [hx]
  exact ⟨2, by decide, by decide +kernel, z62⟩

set_option maxRecDepth 8192 in
private lemma case23 : ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime 23 + 1) ∧
      Nat.Prime ((b ^ nthPrime 23 + 1) / (b + 1)) := by
  have hx : nthPrime 23 = 83 := by
    unfold nthPrime
    rw [show 23 - 1 = Nat.count Nat.Prime 83 by decide +kernel]
    exact Nat.nth_count (by norm_num)
  rw [hx]
  exact ⟨1963, by decide, by decide +kernel, z80⟩

set_option maxRecDepth 8192 in
private lemma case24 : ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime 24 + 1) ∧
      Nat.Prime ((b ^ nthPrime 24 + 1) / (b + 1)) := by
  have hx : nthPrime 24 = 89 := by
    unfold nthPrime
    rw [show 24 - 1 = Nat.count Nat.Prime 89 by decide +kernel]
    exact Nat.nth_count (by norm_num)
  rw [hx]
  exact ⟨16, by decide, by decide +kernel, z92⟩

set_option maxRecDepth 8192 in
private lemma case25 : ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime 25 + 1) ∧
      Nat.Prime ((b ^ nthPrime 25 + 1) / (b + 1)) := by
  have hx : nthPrime 25 = 97 := by
    unfold nthPrime
    rw [show 25 - 1 = Nat.count Nat.Prime 97 by decide +kernel]
    exact Nat.nth_count (by norm_num)
  rw [hx]
  exact ⟨70, by decide, by decide +kernel, z105⟩

set_option maxRecDepth 8192 in
private lemma case26 : ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime 26 + 1) ∧
      Nat.Prime ((b ^ nthPrime 26 + 1) / (b + 1)) := by
  have hx : nthPrime 26 = 101 := by
    unfold nthPrime
    rw [show 26 - 1 = Nat.count Nat.Prime 101 by decide +kernel]
    exact Nat.nth_count (by norm_num)
  rw [hx]
  exact ⟨2, by decide, by decide +kernel, z110⟩

set_option maxRecDepth 8192 in
private lemma case27 : ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime 27 + 1) ∧
      Nat.Prime ((b ^ nthPrime 27 + 1) / (b + 1)) := by
  have hx : nthPrime 27 = 103 := by
    unfold nthPrime
    rw [show 27 - 1 = Nat.count Nat.Prime 103 by decide +kernel]
    exact Nat.nth_count (by norm_num)
  rw [hx]
  exact ⟨5, by decide, by decide +kernel, z122⟩

set_option maxRecDepth 8192 in
private lemma case29 : ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime 29 + 1) ∧
      Nat.Prime ((b ^ nthPrime 29 + 1) / (b + 1)) := by
  have hx : nthPrime 29 = 109 := by
    unfold nthPrime
    rw [show 29 - 1 = Nat.count Nat.Prime 109 by decide +kernel]
    exact Nat.nth_count (by norm_num)
  rw [hx]
  exact ⟨12, by decide, by decide +kernel, z135⟩

set_option maxRecDepth 8192 in
private lemma case30 : ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime 30 + 1) ∧
      Nat.Prime ((b ^ nthPrime 30 + 1) / (b + 1)) := by
  have hx : nthPrime 30 = 113 := by
    unfold nthPrime
    rw [show 30 - 1 = Nat.count Nat.Prime 113 by decide +kernel]
    exact Nat.nth_count (by norm_num)
  rw [hx]
  exact ⟨116, by decide, by decide +kernel, z154⟩

set_option maxRecDepth 8192 in
private lemma case31 : ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime 31 + 1) ∧
      Nat.Prime ((b ^ nthPrime 31 + 1) / (b + 1)) := by
  have hx : nthPrime 31 = 127 := by
    unfold nthPrime
    rw [show 31 - 1 = Nat.count Nat.Prime 127 by decide +kernel]
    exact Nat.nth_count (by norm_num)
  rw [hx]
  exact ⟨2, by decide, by decide +kernel, z160⟩

set_option maxRecDepth 8192 in
private lemma case35 : ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime 35 + 1) ∧
      Nat.Prime ((b ^ nthPrime 35 + 1) / (b + 1)) := by
  have hx : nthPrime 35 = 149 := by
    unfold nthPrime
    rw [show 35 - 1 = Nat.count Nat.Prime 149 by decide +kernel]
    exact Nat.nth_count (by norm_num)
  rw [hx]
  exact ⟨16, by decide, by decide +kernel, z167⟩

set_option maxRecDepth 8192 in
private lemma case36 : ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime 36 + 1) ∧
      Nat.Prime ((b ^ nthPrime 36 + 1) / (b + 1)) := by
  have hx : nthPrime 36 = 151 := by
    unfold nthPrime
    rw [show 36 - 1 = Nat.count Nat.Prime 151 by decide +kernel]
    exact Nat.nth_count (by norm_num)
  rw [hx]
  exact ⟨147, by decide, by decide +kernel, z197⟩

set_option maxRecDepth 8192 in
private lemma case37 : ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime 37 + 1) ∧
      Nat.Prime ((b ^ nthPrime 37 + 1) / (b + 1)) := by
  have hx : nthPrime 37 = 157 := by
    unfold nthPrime
    rw [show 37 - 1 = Nat.count Nat.Prime 157 by decide +kernel]
    exact Nat.nth_count (by norm_num)
  rw [hx]
  exact ⟨19, by decide, by decide +kernel, z211⟩

set_option maxRecDepth 8192 in
private lemma case38 : ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime 38 + 1) ∧
      Nat.Prime ((b ^ nthPrime 38 + 1) / (b + 1)) := by
  have hx : nthPrime 38 = 163 := by
    unfold nthPrime
    rw [show 38 - 1 = Nat.count Nat.Prime 163 by decide +kernel]
    exact Nat.nth_count (by norm_num)
  rw [hx]
  exact ⟨19, by decide, by decide +kernel, z230⟩

set_option maxRecDepth 8192 in
private lemma case39 : ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime 39 + 1) ∧
      Nat.Prime ((b ^ nthPrime 39 + 1) / (b + 1)) := by
  have hx : nthPrime 39 = 167 := by
    unfold nthPrime
    rw [show 39 - 1 = Nat.count Nat.Prime 167 by decide +kernel]
    exact Nat.nth_count (by norm_num)
  rw [hx]
  exact ⟨2, by decide, by decide +kernel, z236⟩

def H1 : Prop := ∀ n : ℕ, n ∈ [28, 32, 33, 34] →
    ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime n + 1) ∧
      Nat.Prime ((b ^ nthPrime n + 1) / (b + 1))

def H2 : Prop := ∀ n : ℕ, 39 < n →
    ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime n + 1) ∧
      Nat.Prime ((b ^ nthPrime n + 1) / (b + 1))

theorem main : H1 → H2 → OMA.R_oeis_a103795_R1.H2 := by
  intro small large n hn
  by_cases h : 39 < n
  · exact large n h
  interval_cases n
  · exact case12
  · exact case13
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
  · exact small 28 (by decide)
  · exact case29
  · exact case30
  · exact case31
  · exact small 32 (by decide)
  · exact small 33 (by decide)
  · exact small 34 (by decide)
  · exact case35
  · exact case36
  · exact case37
  · exact case38
  · exact case39

end OMA.R_oeis_a103795_R1_H2_R1
