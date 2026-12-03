import OMAStatements.S_oeis_a348059
import Mathlib

/-!
OEIS A348059. Grau, Oller-Marcén and Sadornil, On μ-Sondow numbers,
arXiv 2111.14211, Theorem 2 gives the prime-power and reciprocal-sum
criteria. Desk notes 612522 and 669984 describe decomposing witnesses by
their squarefree support. We prove the resulting exact equivalence, close
two numerical gaps with new witnesses, and lift them to infinite families.
Paper Conjecture 1(ii) specifically records the negative parameter -145
as beyond its search bound. Other prior numerical results are in note 672813.
-/

namespace OMA.R_oeis_a348059_R2

theorem countMultiples {p k : ℕ} (hp : 0 < p) :
    ((Finset.Icc 1 k).filter (p ∣ ·)).card = k / p := by
  have he : (Finset.Icc 1 k).filter (p ∣ ·) =
      (Finset.Icc 1 (k / p)).image (p * ·) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hx,hk⟩,m,rfl⟩
      exact ⟨m, ⟨by by_contra! h; simp [show m = 0 by omega] at hx,
        (Nat.le_div_iff_mul_le hp).2 (by simpa [Nat.mul_comm] using hk)⟩,rfl⟩
    · rintro ⟨m,⟨hm,hk⟩,rfl⟩
      exact ⟨⟨Nat.mul_pos hp hm,by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp).1 hk⟩,
        dvd_mul_right _ _⟩
  rw [he,Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hp h)]
  simp

theorem term {p e k i : ℕ} (hp : p.Prime) (hk : p ^ e ∣ k) (he : e ≤ k.totient) :
    i^k.totient ≡ (if p ∣ i then 0 else 1) [MOD p^e] := by
  split_ifs with hi
  · exact Nat.modEq_zero_iff_dvd.mpr (dvd_trans (pow_dvd_pow_of_dvd hi _) (Nat.pow_dvd_pow i he))
  · obtain ⟨d,hd⟩ := Nat.totient_dvd_of_dvd hk
    have hu := Nat.ModEq.pow_totient ((hp.coprime_iff_not_dvd.mpr hi).symm.pow_right e)
    rw [hd,pow_mul]
    simpa using hu.pow d

theorem localTest {p e k n : ℕ} (hp : p.Prime) (hk : p^e ∣ k) (he : e ≤ k.totient)
    (hn : n ≡ k / p [MOD p^e]) :
    p^e ∣ (∑ i ∈ Finset.Icc 1 k, i ^ k.totient) + n := by
  have hs : (∑ i ∈ Finset.Icc 1 k, i^k.totient) ≡
      ∑ i ∈ Finset.Icc 1 k, (if p ∣ i then 0 else 1) [MOD p^e] :=
    Nat.ModEq.sum (fun _ _ => term hp hk he)
  have hc : (∑ i ∈ Finset.Icc 1 k, if p ∣ i then 0 else 1) + k/p = k := by
    rw [← countMultiples hp.pos]
    have eq (i : ℕ) : (if p ∣ i then 0 else 1 : ℕ) = (if ¬p ∣ i then 1 else 0) := by by_cases h : p ∣ i <;> simp [h]
    simp_rw [eq,Finset.sum_boole]
    simpa [add_comm] using (Finset.card_filter_add_card_filter_not (s:=Finset.Icc 1 k) (p ∣ ·))
  exact Nat.modEq_zero_iff_dvd.mp ((hs.add hn).trans (hc.symm ▸ Nat.modEq_zero_iff_dvd.mpr hk))


theorem localTotal {p e k n : ℕ} (hp : p.Prime) (hk : p^e ∣ k) (he : e ≤ k.totient)
    (hn : n ≡ k / p [MOD p^e]) : p^e ∣ OMA.S_oeis_a348059.A235137 k + n := localTest hp hk he hn

theorem atLeastTwo {k q : ℕ} (hk : 0 < k) (hq : q.Prime) (hq3 : 3 ≤ q) (hd : q ∣ k) :
    2 ≤ k.totient := by
  have h := Nat.le_of_dvd (Nat.totient_pos.mpr hk) (Nat.totient_dvd_of_dvd hd)
  rw [Nat.totient_prime hq] at h
  omega
private theorem largePrime : Nat.Prime 2214502417 := by
  apply lucas_primality 2214502417 5
  · change (5 : ZMod 2214502417)^2214502416 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 2214502417 - 1 = 2 * (2 * (2 * (2 * (3 * (3 * (3 * (3 * (7 * (17 * (83 * 173)))))))))) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 7), Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 17), Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 83), Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 173)] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide


theorem witness145 : 207420198471850 ∣ OMA.S_oeis_a348059.A235137 207420198471850 + 145 := by
  have lower : 2 ≤ Nat.totient 207420198471850 := atLeastTwo (k := 207420198471850) (q := 5) (by decide) (by norm_num1) (by decide) (by decide)
  have d2 : 2 ∣ OMA.S_oeis_a348059.A235137 207420198471850 + 145 := localTotal (k := 207420198471850) (n := 145) (p := 2) (e := 1) (by norm_num1) (by decide) (le_trans (by decide : 1 ≤ 2) lower) (by decide)
  have d5 : 25 ∣ OMA.S_oeis_a348059.A235137 207420198471850 + 145 := localTotal (k := 207420198471850) (n := 145) (p := 5) (e := 2) (by norm_num1) (by decide) (le_trans (by decide : 2 ≤ 2) lower) (by decide)
  have d7 : 7 ∣ OMA.S_oeis_a348059.A235137 207420198471850 + 145 := localTotal (k := 207420198471850) (n := 145) (p := 7) (e := 1) (by norm_num1) (by decide) (le_trans (by decide : 1 ≤ 2) lower) (by decide)
  have d13 : 13 ∣ OMA.S_oeis_a348059.A235137 207420198471850 + 145 := localTotal (k := 207420198471850) (n := 145) (p := 13) (e := 1) (by norm_num1) (by decide) (le_trans (by decide : 1 ≤ 2) lower) (by decide)
  have d19 : 19 ∣ OMA.S_oeis_a348059.A235137 207420198471850 + 145 := localTotal (k := 207420198471850) (n := 145) (p := 19) (e := 1) (by norm_num1) (by decide) (le_trans (by decide : 1 ≤ 2) lower) (by decide)
  have d37 : 37 ∣ OMA.S_oeis_a348059.A235137 207420198471850 + 145 := localTotal (k := 207420198471850) (n := 145) (p := 37) (e := 1) (by norm_num1) (by decide) (le_trans (by decide : 1 ≤ 2) lower) (by decide)
  have d1879 : 1879 ∣ OMA.S_oeis_a348059.A235137 207420198471850 + 145 := localTotal (k := 207420198471850) (n := 145) (p := 1879) (e := 1) (by norm_num1) (by decide) (le_trans (by decide : 1 ≤ 2) lower) (by decide)
  have d34511 : 34511 ∣ OMA.S_oeis_a348059.A235137 207420198471850 + 145 := localTotal (k := 207420198471850) (n := 145) (p := 34511) (e := 1) (by norm_num1) (by decide) (le_trans (by decide : 1 ≤ 2) lower) (by decide)
  have t5 : 50 ∣ OMA.S_oeis_a348059.A235137 207420198471850 + 145 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 2) (n := 25) (a := OMA.S_oeis_a348059.A235137 207420198471850 + 145) (by decide) d2 d5
  have t7 : 350 ∣ OMA.S_oeis_a348059.A235137 207420198471850 + 145 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 50) (n := 7) (a := OMA.S_oeis_a348059.A235137 207420198471850 + 145) (by decide) t5 d7
  have t13 : 4550 ∣ OMA.S_oeis_a348059.A235137 207420198471850 + 145 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 350) (n := 13) (a := OMA.S_oeis_a348059.A235137 207420198471850 + 145) (by decide) t7 d13
  have t19 : 86450 ∣ OMA.S_oeis_a348059.A235137 207420198471850 + 145 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 4550) (n := 19) (a := OMA.S_oeis_a348059.A235137 207420198471850 + 145) (by decide) t13 d19
  have t37 : 3198650 ∣ OMA.S_oeis_a348059.A235137 207420198471850 + 145 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 86450) (n := 37) (a := OMA.S_oeis_a348059.A235137 207420198471850 + 145) (by decide) t19 d37
  have t1879 : 6010263350 ∣ OMA.S_oeis_a348059.A235137 207420198471850 + 145 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 3198650) (n := 1879) (a := OMA.S_oeis_a348059.A235137 207420198471850 + 145) (by decide) t37 d1879
  have t34511 : 207420198471850 ∣ OMA.S_oeis_a348059.A235137 207420198471850 + 145 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 6010263350) (n := 34511) (a := OMA.S_oeis_a348059.A235137 207420198471850 + 145) (by decide) t1879 d34511
  exact t34511

theorem witness155 : 152024649945111973194 ∣ OMA.S_oeis_a348059.A235137 152024649945111973194 + 155 := by
  have lower : 2 ≤ Nat.totient 152024649945111973194 := atLeastTwo (k := 152024649945111973194) (q := 3) (by decide) (by norm_num1) (by decide) (by decide)
  have d2 : 2 ∣ OMA.S_oeis_a348059.A235137 152024649945111973194 + 155 := localTotal (k := 152024649945111973194) (n := 155) (p := 2) (e := 1) (by norm_num1) (by decide) (le_trans (by decide : 1 ≤ 2) lower) (by decide)
  have d3 : 3 ∣ OMA.S_oeis_a348059.A235137 152024649945111973194 + 155 := localTotal (k := 152024649945111973194) (n := 155) (p := 3) (e := 1) (by norm_num1) (by decide) (le_trans (by decide : 1 ≤ 2) lower) (by decide)
  have d11 : 11 ∣ OMA.S_oeis_a348059.A235137 152024649945111973194 + 155 := localTotal (k := 152024649945111973194) (n := 155) (p := 11) (e := 1) (by norm_num1) (by decide) (le_trans (by decide : 1 ≤ 2) lower) (by decide)
  have d23 : 23 ∣ OMA.S_oeis_a348059.A235137 152024649945111973194 + 155 := localTotal (k := 152024649945111973194) (n := 155) (p := 23) (e := 1) (by norm_num1) (by decide) (le_trans (by decide : 1 ≤ 2) lower) (by decide)
  have d31 : 961 ∣ OMA.S_oeis_a348059.A235137 152024649945111973194 + 155 := localTotal (k := 152024649945111973194) (n := 155) (p := 31) (e := 2) (by norm_num1) (by decide) (le_trans (by decide : 2 ≤ 2) lower) (by decide)
  have d47059 : 47059 ∣ OMA.S_oeis_a348059.A235137 152024649945111973194 + 155 := localTotal (k := 152024649945111973194) (n := 155) (p := 47059) (e := 1) (by norm_num1) (by decide) (le_trans (by decide : 1 ≤ 2) lower) (by decide)
  have d2214502417 : 2214502417 ∣ OMA.S_oeis_a348059.A235137 152024649945111973194 + 155 := localTotal (k := 152024649945111973194) (n := 155) (p := 2214502417) (e := 1) largePrime (by decide) (le_trans (by decide : 1 ≤ 2) lower) (by decide)
  have t3 : 6 ∣ OMA.S_oeis_a348059.A235137 152024649945111973194 + 155 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 2) (n := 3) (a := OMA.S_oeis_a348059.A235137 152024649945111973194 + 155) (by decide) d2 d3
  have t11 : 66 ∣ OMA.S_oeis_a348059.A235137 152024649945111973194 + 155 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 6) (n := 11) (a := OMA.S_oeis_a348059.A235137 152024649945111973194 + 155) (by decide) t3 d11
  have t23 : 1518 ∣ OMA.S_oeis_a348059.A235137 152024649945111973194 + 155 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 66) (n := 23) (a := OMA.S_oeis_a348059.A235137 152024649945111973194 + 155) (by decide) t11 d23
  have t31 : 1458798 ∣ OMA.S_oeis_a348059.A235137 152024649945111973194 + 155 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 1518) (n := 961) (a := OMA.S_oeis_a348059.A235137 152024649945111973194 + 155) (by decide) t23 d31
  have t47059 : 68649575082 ∣ OMA.S_oeis_a348059.A235137 152024649945111973194 + 155 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 1458798) (n := 47059) (a := OMA.S_oeis_a348059.A235137 152024649945111973194 + 155) (by decide) t31 d47059
  have t2214502417 : 152024649945111973194 ∣ OMA.S_oeis_a348059.A235137 152024649945111973194 + 155 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 68649575082) (n := 2214502417) (a := OMA.S_oeis_a348059.A235137 152024649945111973194 + 155) (by decide) t47059 d2214502417
  exact t2214502417

/-- Euler's totient of a positive multiple of a prime power is at least the exponent. -/
theorem bound {k p e : ℕ} (hk : 0 < k) (hp : p.Prime) (hpk : p^e ∣ k) :
    e ≤ k.totient := by
  cases e with
  | zero => omega
  | succ d =>
    calc
      d+1 ≤ 2^d := Nat.lt_two_pow_self
      _ ≤ p^d := Nat.pow_le_pow_left hp.two_le _
      _ ≤ p^d * (p-1) := Nat.le_mul_of_pos_right _ (by have := hp.two_le; omega)
      _ = (p^(d+1)).totient := (Nat.totient_prime_pow_succ hp d).symm
      _ ≤ k.totient := Nat.le_of_dvd (Nat.totient_pos.mpr hk) (Nat.totient_dvd_of_dvd hpk)

theorem fromLocal {k n : ℕ} (hk : 0 < k)
    (cond : ∀ p : ℕ, p.Prime → p ∣ k → n ≡ k/p [MOD p^(k.factorization p)]) :
    k ∣ OMA.S_oeis_a348059.A235137 k + n := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e hp hd
  rcases eq_or_ne e 0 with rfl | he
  · simp
  have hpk := (dvd_pow_self p he).trans hd
  exact localTotal hp hd (bound hk hp hd) ((cond p hp hpk).of_dvd
    (Nat.pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hk.ne').mp hd)))

theorem toLocal {k n p : ℕ} (hk : 0 < k) (hp : p.Prime) (h : k ∣ OMA.S_oeis_a348059.A235137 k + n) :
    n ≡ k/p [MOD p^(k.factorization p)] := by
  have hd := Nat.ordProj_dvd k p
  have h0 := Nat.modEq_zero_iff_dvd.mpr (hd.trans h)
  have h1 := Nat.modEq_zero_iff_dvd.mpr (localTotal (k:=k) (p:=p) hp hd (bound hk hp hd) (Nat.ModEq.refl (k/p)))
  exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) (h0.trans h1.symm)

theorem lift {k n t : ℕ} (hk : 0 < k) (ht : 0 < t) (known : k ∣ OMA.S_oeis_a348059.A235137 k + n)
    (support : ∀ p : ℕ, p.Prime → p ∣ t → p ∣ k) :
    t*k ∣ OMA.S_oeis_a348059.A235137 (t*k) + t*n := by
  apply fromLocal (Nat.mul_pos ht hk)
  intro p hp hd
  have hpk : p ∣ k := (hp.dvd_mul.mp hd).elim (support p hp) id
  rw [Nat.mul_div_assoc t hpk]
  apply ((toLocal hk hp known).mul_left' t).of_dvd
  rw [Nat.factorization_mul ht.ne' hk.ne', Finsupp.add_apply, pow_add]
  exact mul_dvd_mul (Nat.ordProj_dvd t p) (dvd_refl _)

theorem partialLocal {k p : ℕ} (hk : 0 < k) (hp : p.Prime) (hp' : p ∣ k) :
    (∑ r ∈ k.primeFactors, k/r) ≡ k/p [MOD p^(k.factorization p)] := by
  apply Nat.sum_modEq_single (a:=p)
  · exact fun h => False.elim (h (Nat.mem_primeFactors.mpr ⟨hp,hp',hk.ne'⟩))
  · intro q hq hn
    have ⟨hq',hd,_⟩ := Nat.mem_primeFactors.mp hq
    apply Nat.modEq_zero_iff_dvd.mpr
    apply (Nat.dvd_div_iff_mul_dvd hd).mpr
    have cop := ((Nat.coprime_primes hp hq').mpr hn.symm).pow_left (k.factorization p)
    exact cop.symm.mul_dvd_of_dvd_of_dvd hd (Nat.ordProj_dvd k p)

theorem remainder {k n : ℕ} (hk : 0 < k) :
    k ∣ OMA.S_oeis_a348059.A235137 k+n ↔ n ≡ (∑ r ∈ k.primeFactors, k/r) [MOD k] := by
  have hbase := fromLocal hk (n:=(∑ r ∈ k.primeFactors, k/r)) (fun _ hp hd => partialLocal hk hp hd)
  have h0 := Nat.modEq_zero_iff_dvd.mpr hbase
  constructor
  · intro h
    exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl (OMA.S_oeis_a348059.A235137 k))
      ((Nat.modEq_zero_iff_dvd.mpr h).trans h0.symm)
  · intro h
    exact Nat.modEq_zero_iff_dvd.mp (((Nat.ModEq.refl (OMA.S_oeis_a348059.A235137 k)).add h).trans h0)

theorem partialMul {t c : ℕ} (ht : 0 < t) (hc : 0 < c) (supp : t.primeFactors ⊆ c.primeFactors) :
    (∑ r ∈ (t*c).primeFactors, (t*c)/r) = t * (∑ r ∈ c.primeFactors, c/r) := by
  simp only [Nat.primeFactors_mul ht.ne' hc.ne', Finset.union_eq_right.mpr supp,
    Finset.mul_sum]
  exact Finset.sum_congr rfl (fun p hp => Nat.mul_div_assoc t (Nat.dvd_of_mem_primeFactors hp))

theorem coverIff {n : ℕ} : (∃ c t : ℕ, Squarefree c ∧ 0 < t ∧ t.primeFactors ⊆ c.primeFactors ∧ n = t * ((∑ p ∈ c.primeFactors, c/p) % c)) ↔ ∃ k : ℕ, n < k ∧ k ∣ OMA.S_oeis_a348059.A235137 k+n := by
  constructor
  · rintro ⟨c,t,hc,ht,hp,rfl⟩
    have hc0 : 0 < c := Nat.pos_of_ne_zero hc.ne_zero
    refine ⟨t*c, Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hc0) ht, ?_⟩
    apply (remainder (Nat.mul_pos ht hc0)).mpr
    rw [partialMul ht hc0 hp]
    exact (Nat.mod_modEq ((∑ r ∈ c.primeFactors, c/r)) c).mul_left' t
  · rintro ⟨k,hk,h⟩
    let c := UniqueFactorizationMonoid.radical k
    have hc0 : 0 < c := Nat.radical_pos k
    obtain ⟨t,htk⟩ : c ∣ k := UniqueFactorizationMonoid.radical_dvd_self
    have he : t*c = k := by rw [htk,Nat.mul_comm]
    have ht : 0 < t := by
      by_contra! h
      have hz : t = 0 := by omega
      rw [hz, zero_mul] at he
      omega
    have hp : t.primeFactors ⊆ c.primeFactors := by
      dsimp [c]
      rw [Nat.primeFactors_radical]
      exact Nat.primeFactors_mono (he ▸ dvd_mul_right t c) (by omega)
    refine ⟨c,t,UniqueFactorizationMonoid.squarefree_radical,ht,hp,?_⟩
    have hr := (remainder (by omega : 0 < k)).mp h
    change n % k = (∑ r ∈ k.primeFactors, k/r) % k at hr
    rw [Nat.mod_eq_of_lt hk] at hr
    rw [hr,← he,partialMul ht hc0 hp,Nat.mul_mod_mul_left]

theorem seedFamily_covers {n : ℕ} (h : (∃ t : ℕ, 0 < t ∧ ((n = t*145 ∧ t.primeFactors ⊆ (207420198471850 : ℕ).primeFactors) ∨ (n = t*155 ∧ t.primeFactors ⊆ (152024649945111973194 : ℕ).primeFactors)))) : (∃ c t : ℕ, Squarefree c ∧ 0 < t ∧ t.primeFactors ⊆ c.primeFactors ∧ n = t * ((∑ p ∈ c.primeFactors, c/p) % c)) := by
  obtain ⟨t,ht,h⟩ := h
  apply coverIff.mpr
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · refine ⟨t*207420198471850,Nat.mul_lt_mul_of_pos_left (by decide) ht,?_⟩
    exact lift (by decide) ht witness145 (fun p hp hd =>
      Nat.dvd_of_mem_primeFactors (h (Nat.mem_primeFactors.mpr ⟨hp,hd,ht.ne'⟩)))
  · refine ⟨t*152024649945111973194,Nat.mul_lt_mul_of_pos_left (by decide) ht,?_⟩
    exact lift (by decide) ht witness155 (fun p hp hd =>
      Nat.dvd_of_mem_primeFactors (h (Nat.mem_primeFactors.mpr ⟨hp,hd,ht.ne'⟩)))

/-- The product of two distinct primes certifies their sum. -/
theorem primeSum {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (∃ c t : ℕ, Squarefree c ∧ 0 < t ∧ t.primeFactors ⊆ c.primeFactors ∧ (p+q) = t * ((∑ p ∈ c.primeFactors, c/p) % c)) := by
  have hsmall : p+q < p*q := by
    have a := hp.two_le
    have b := hq.two_le
    rcases lt_or_gt_of_ne hne with h | h <;> nlinarith [Nat.zero_le ((p-2)*(q-2))]
  have hs : (∑ r ∈ (p*q).primeFactors, (p*q)/r) = p+q := by
    simp [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors,
      hq.primeFactors,hne,Nat.add_comm,hp.pos,hq.pos]
  apply coverIff.mpr
  refine ⟨p*q,hsmall,(remainder (Nat.mul_pos hp.pos hq.pos)).mpr ?_⟩
  rw [hs]

/-- Finite squarefree-support coverage, including the two formerly missing parameters. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 256 → (∃ c t : ℕ, Squarefree c ∧ 0 < t ∧ t.primeFactors ⊆ c.primeFactors ∧ n = t * ((∑ p ∈ c.primeFactors, c/p) % c))

/-- Beyond the finite range it suffices to cover parameters outside the proved families. -/
def H2 : Prop := ∀ n : ℕ, 256 < n → ¬(∃ t : ℕ, 0 < t ∧ ((n = t*145 ∧ t.primeFactors ⊆ (207420198471850 : ℕ).primeFactors) ∨ (n = t*155 ∧ t.primeFactors ⊆ (152024649945111973194 : ℕ).primeFactors))) →
    (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → n ≠ p+q) → (∃ c t : ℕ, Squarefree c ∧ 0 < t ∧ t.primeFactors ⊆ c.primeFactors ∧ n = t * ((∑ p ∈ c.primeFactors, c/p) % c))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a348059.main := by
  intro h1 h2 n hn
  have h : (∃ c t : ℕ, Squarefree c ∧ 0 < t ∧ t.primeFactors ⊆ c.primeFactors ∧ n = t * ((∑ p ∈ c.primeFactors, c/p) % c)) := by
    by_cases finite : n ≤ 256
    · exact h1 n hn finite
    by_cases seed : (∃ t : ℕ, 0 < t ∧ ((n = t*145 ∧ t.primeFactors ⊆ (207420198471850 : ℕ).primeFactors) ∨ (n = t*155 ∧ t.primeFactors ⊆ (152024649945111973194 : ℕ).primeFactors)))
    · exact seedFamily_covers seed
    by_cases pair : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p+q
    · obtain ⟨p,q,hp,hq,hne,rfl⟩ := pair
      exact primeSum hp hq hne
    · exact h2 n (by omega) seed (fun p q hp hq hne he => pair ⟨p,q,hp,hq,hne,he⟩)
  have w : ∃ k, n < k ∧ k ∣ OMA.S_oeis_a348059.A235137 k + n := coverIff.mp h
  rw [OMA.S_oeis_a348059.a, dif_pos w]
  exact_mod_cast Nat.zero_lt_of_lt (Nat.find_spec w).1

end OMA.R_oeis_a348059_R2
