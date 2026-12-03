import OMAStatements.S_oeis_a375745
import Mathlib

/-!
The nonzero-coefficient support exceeds the largest prime divisor exactly
when there are two distinct odd prime divisors. This follows by reducing
to squarefree indices, passing to characteristic p, and counting residues
in the support of a polynomial with a root of multiplicity p-1.

The proposed Smith factors have one two-valued factor per prime divisor.
After normalizing each factor by its mean, Chebyshev's sum inequality
gives the lower bound. The endpoint terms make it strict whenever two
prime factors give nonconstant columns.
-/

open Polynomial Finset

namespace OMA.R_oeis_a375745_R1

open OMA.S_oeis_a375745

private noncomputable def residueRepresentative {K : Type*} [Field K] (p : ℕ) (b : K) (F : K[X]) : K[X] :=
  ∑ j ∈ F.support, monomial (j % p) (F.coeff j * b ^ (j / p))

private theorem residue_eq {K : Type*} [Field K] (p : ℕ) (hp : 0 < p) (b : K) (F : K[X]) :
    F %ₘ (X^p-C b) = residueRepresentative p b F := by
  classical
  let Q : K[X] := X^p-C b
  have hmon : Q.Monic := monic_X_pow_sub_C b hp.ne'
  have hdiv : Q ∣ F - residueRepresentative p b F := by
    unfold residueRepresentative
    nth_rw 1 [← sum_monomial_eq F]
    rw [Polynomial.sum_def, ← sum_sub_distrib]
    apply Finset.dvd_sum
    intro j hj
    rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_mul, C_pow]
    have hpow : (X : K[X]) ^ j = (X ^ p) ^ (j/p) * X ^ (j%p) := by
      rw [← pow_mul, ← pow_add, Nat.add_comm, Nat.mod_add_div]
    rw [hpow]
    have H := sub_dvd_pow_sub_pow ((X : K[X])^p) (C b) (j/p)
    convert dvd_mul_of_dvd_right (dvd_mul_of_dvd_left H ((X : K[X])^(j%p))) (C (F.coeff j)) using 1
    ring
  have hdeg : (residueRepresentative p b F).degree < Q.degree := by
    rw [show Q.degree = p from degree_X_pow_sub_C hp b]
    apply (degree_lt_iff_coeff_zero _ _).2
    intro k hk
    unfold residueRepresentative
    simp only [finsetSum_coeff]
    apply sum_eq_zero
    intro j hj
    rw [coeff_monomial, if_neg (by have := Nat.mod_lt j hp; omega)]
  calc
    F %ₘ Q = residueRepresentative p b F %ₘ Q := modByMonic_eq_of_dvd_sub hmon hdiv
    _ = residueRepresentative p b F := (modByMonic_eq_self_iff hmon).2 hdeg

private theorem rootRemainder {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (a : K) (G : K[X]) :
    ((X-C a)^(p-1)*G) %ₘ (X^p-C (a^p)) = C (G.eval a) * (X-C a)^(p-1) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hq : (X-C a : K[X])^p = X^p-C (a^p) := by
    have := sub_pow_char (R := K[X]) (X : K[X]) (C a) (p := p)
    simpa [map_pow] using this
  have H : (X-C a) ∣ G-C (G.eval a) := by
    rw [dvd_iff_isRoot]
    simp [IsRoot]
  have hh : X^p-C (a^p) ∣ (X-C a)^(p-1)*G - C (G.eval a)*(X-C a)^(p-1) := by
    have hq' := hq.symm.trans (show (X-C a : K[X])^p = (X-C a)^(p-1)*(X-C a) from by rw [← pow_succ, Nat.sub_add_cancel hp])
    rw [hq']
    convert mul_dvd_mul_left ((X-C a)^(p-1)) H using 1
    ring
  refine (modByMonic_eq_of_dvd_sub (monic_X_pow_sub_C _ hp.ne') hh).trans ?_
  apply (modByMonic_eq_self_iff (monic_X_pow_sub_C _ hp.ne')).mpr
  by_cases hg : G.eval a = 0
  · rw [hg, C_0, zero_mul, degree_zero, degree_X_pow_sub_C hp]
    exact WithBot.bot_lt_coe _
  rw [degree_C_mul hg, degree_X_pow_sub_C hp, degree_pow, degree_X_sub_C, nsmul_eq_mul, mul_one]
  exact_mod_cast (show p-1 < p by omega)

private theorem geom_coeff {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (a : K) {i : ℕ} (hi : i < p) :
    (((X-C a)^(p-1) : K[X]).coeff i) = a^(p-1-i) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hq : (X-C a : K[X])^p = X^p-C (a^p) := by
    simpa [map_pow] using sub_pow_char (R := K[X]) (X : K[X]) (C a) (p := p)
  have hxp : (X-C a : K[X]) ≠ 0 := X_sub_C_ne_zero a
  have E : (X-C a : K[X])^(p-1) = ∑ i ∈ range p, X^i * (C a)^(p-1-i) := by
    apply mul_right_cancel₀ hxp
    rw [← pow_succ, Nat.sub_add_cancel hp]
    have H := geom_sum₂_mul (X : K[X]) (C a) p
    rw [← C_pow] at H
    exact hq.trans H.symm
  rw [E, finsetSum_coeff, sum_eq_single i]
  · simp only [← C_pow, coeff_mul_C, coeff_X_pow_self, one_mul]
  · intro j hj hji
    rw [← C_pow, coeff_mul_C, coeff_X_pow, if_neg hji.symm, zero_mul]
  · intro hn
    exact (hn (mem_range.mpr hi)).elim

/-- If a polynomial has a root of multiplicity exactly p−1 away from zero in
characteristic p, its support meets every exponent class modulo p. When it has
exactly p terms, its linear and constant coefficients determine the root. -/
theorem support_of_multiplicity {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (a : K) (ha : a ≠ 0) (G : K[X]) (hG : G.eval a ≠ 0)
    (F : K[X]) (hF : F = (X-C a)^(p-1)*G) :
    p ≤ F.support.card ∧
      (F.support.card = p → F.coeff 0 ≠ 0 → F.coeff 1 ≠ 0 →
        F.coeff 1 * a = F.coeff 0) := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp : 0 < p := by omega
  have rem : residueRepresentative p (a^p) F = C (G.eval a) * (X-C a)^(p-1) := by
    rw [← residue_eq p hp, hF, rootRemainder]
  have hcoeff (i : ℕ) (hi : i < p) :
      (residueRepresentative p (a^p) F).coeff i =
      G.eval a * a^(p-1-i) := by
    rw [rem, coeff_C_mul, geom_coeff p a hi]
  let hmod := fun i : ℕ => i%p
  have himage : F.support.image hmod = range p := by
    ext i
    constructor
    · rintro hi
      obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (Nat.mod_lt _ hp)
    · intro hi
      by_contra hn
      have hv : (residueRepresentative p (a^p) F).coeff i = 0 := by
        unfold residueRepresentative
        rw [finsetSum_coeff]
        apply sum_eq_zero
        intro j hj
        rw [coeff_monomial, if_neg]
        exact fun he => hn (mem_image.mpr ⟨j,hj,he⟩)
      rw [hcoeff i (mem_range.mp hi)] at hv
      exact mul_ne_zero hG (pow_ne_zero _ ha) hv
  refine ⟨?_,?_⟩
  · simpa [himage] using (card_image_le (s := F.support) (f := hmod))
  · intro hsize h0 h1
    have ht : (F.support.image hmod).card = F.support.card := by rw [himage, card_range, hsize]
    have hi : Set.InjOn hmod F.support := card_image_iff.mp ht
    have value (i : ℕ) (hip : i<p) (hv : F.coeff i ≠ 0) :
        (residueRepresentative p (a^p) F).coeff i = F.coeff i := by
      have hs : i ∈ F.support := mem_support_iff.mpr hv
      unfold residueRepresentative
      rw [finsetSum_coeff, sum_eq_single i]
      · rw [coeff_monomial, Nat.mod_eq_of_lt hip, if_pos rfl, Nat.div_eq_of_lt hip, pow_zero, mul_one]
      · intro j hj hj'
        rw [coeff_monomial, if_neg]
        intro he
        apply hj'
        exact hi hj hs (by simpa [hmod, Nat.mod_eq_of_lt hip] using he)
      · exact fun hn => False.elim (hn hs)
    rw [← value 0 hp h0, ← value 1 (by omega) h1, hcoeff 0 hp, hcoeff 1 (by omega)]
    rw [mul_assoc, ← pow_succ, show p-1-1+1=p-1 by omega, Nat.sub_zero]


private theorem coeff_one_prod_of_constant_one {K I : Type*} [CommRing K]
    (S : Finset I) (f : I → K[X]) (hf : ∀ i ∈ S, (f i).coeff 0 = 1) :
    (∏ i ∈ S, f i).coeff 1 = ∑ i ∈ S, (f i).coeff 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [coeff_one]
  | insert i S hn ih =>
    rw [prod_insert hn, sum_insert hn, mul_coeff_one,
      coeff_zero_prod, hf i (mem_insert_self ..), ih]
    · rw [prod_congr rfl (fun j hj => hf j (mem_insert_of_mem hj)), prod_const_one]
      ring
    · exact fun j hj => hf j (mem_insert_of_mem hj)

open ArithmeticFunction in
private theorem cyclotomic_coeff_one_int (n : ℕ) (hn : 1 < n) :
    (cyclotomic n ℤ).coeff 1 = -moebius n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hsum : ∑ i ∈ n.divisors.erase 1, (cyclotomic i ℤ).coeff 1 = 1 := by
      rw [← coeff_one_prod_of_constant_one, prod_cyclotomic_eq_geom_sum (by omega : 0<n) ℤ,
        finsetSum_coeff, sum_eq_single 1]
      · exact coeff_X_pow_self 1
      · intro i hi hne
        simp [coeff_X_pow, Ne.symm hne]
      · exact fun h => (h (mem_range.mpr hn)).elim
      · intro i hi
        have hp := Nat.pos_of_mem_divisors (mem_erase.mp hi).2
        exact cyclotomic_coeff_zero ℤ (by have := (mem_erase.mp hi).1; omega)
    have hsum' : ∑ i ∈ n.divisors.erase 1, -moebius i = 1 := by
      have h := congrArg (fun F : ArithmeticFunction ℤ => F n) moebius_mul_coe_zeta
      rw [coe_mul_zeta_apply, one_apply_ne (by omega : n ≠ 1)] at h
      rw [← sum_erase_add _ _ (Nat.one_mem_divisors.mpr (by omega : n ≠ 0)),
        moebius_apply_one] at h
      rw [sum_neg_distrib]
      linarith
    let S := n.divisors.erase 1
    have hm : n ∈ S := mem_erase.mpr ⟨by omega, Nat.mem_divisors_self n (by omega)⟩
    change ∑ i ∈ S, (cyclotomic i ℤ).coeff 1 = 1 at hsum
    change ∑ i ∈ S, -moebius i = 1 at hsum'
    rw [← sum_erase_add _ _ hm] at hsum hsum'
    have H : ∑ i ∈ S.erase n, (cyclotomic i ℤ).coeff 1 =
        ∑ i ∈ S.erase n, -moebius i := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_erase.mp hi
      have hi1 := mem_erase.mp hi'.2
      have hn' := Nat.le_of_dvd (by omega : 0 < n) (Nat.dvd_of_mem_divisors hi1.2)
      have hp := Nat.pos_of_mem_divisors hi1.2
      exact ih i (by omega) (by omega)
    rw [H] at hsum
    linarith


/-- For a squarefree index with cofactor m greater than two, the cyclotomic
polynomial has strictly more terms than any prime factor p with index m*p. -/
theorem squarefree_cyclotomic_support_gt {m p : ℕ} (hm : 2 < m) (hp : p.Prime)
    (hcop : ¬ p ∣ m) (hsf : Squarefree (m*p)) :
    p < (cyclotomic (m*p) ℤ).support.card := by
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  let : NeZero (m : K) := ⟨(CharP.cast_eq_zero_iff K p m).not.mpr hcop⟩
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root (cyclotomic m K)
    (degree_cyclotomic_pos m K (by omega)).ne'
  have hap := (isRoot_cyclotomic_iff (R:=K)).mp ha
  have hane : a ≠ 0 := hap.ne_zero (by omega)
  have ha1 : a ≠ 1 := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hm) (hap.dvd_of_pow_eq_one 2 (by rw [h]; simp))
  have haN : a ≠ -1 := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hm) (hap.dvd_of_pow_eq_one 2 (by rw [h]; norm_num))
  obtain ⟨Q,hQ⟩ := (dvd_iff_isRoot.mpr ha)
  have hg : Q.eval a ≠ 0 := by
    have H := (separable_cyclotomic m K).eval₂_derivative_ne_zero (RingHom.id K)
      (by simpa using ha : (cyclotomic m K).eval₂ (RingHom.id K) a = 0)
    rw [eval₂_id, hQ, derivative_mul] at H
    simpa using H
  let F := cyclotomic (m*p) K
  have hF : F = (X-C a)^(p-1)*Q^(p-1) := by
    dsimp [F]
    rw [cyclotomic_mul_prime_eq_pow_of_not_dvd K hcop, hQ, mul_pow]
  have H := support_of_multiplicity p a hane (Q^(p-1))
    (by rw [eval_pow]; exact pow_ne_zero _ hg) F hF
  have h0 : F.coeff 0 = 1 := cyclotomic_coeff_zero K (by have := hp.two_le; nlinarith)
  have h1 : F.coeff 1 = 1 ∨ F.coeff 1 = -1 := by
    have h1Z := cyclotomic_coeff_one_int (m*p) (by have := hp.two_le; nlinarith)
    have hsq := ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf
    have hd := sq_eq_one_iff.mp hsq
    change (cyclotomic (m*p) K).coeff 1 = 1 ∨ (cyclotomic (m*p) K).coeff 1 = -1
    rw [← map_cyclotomic_int (m*p) K, coeff_map, h1Z]
    rcases hd with hh | hh
    · right
      simp [hh]
    · left
      simp [hh]
  have hlt : p < F.support.card := by
    refine lt_of_le_of_ne H.1 ?_
    intro he
    have h := H.2 he.symm (h0 ▸ one_ne_zero)
      (by rcases h1 with e|e <;> rw [e] <;> simp)
    rw [h0] at h
    rcases h1 with e|e
    · rw [e, one_mul] at h
      exact ha1 h
    · rw [e, neg_one_mul, neg_eq_iff_eq_neg] at h
      exact haN h
  have hsubset := support_map_subset (Int.castRingHom K) (cyclotomic (m*p) ℤ)
  rw [map_cyclotomic_int] at hsubset
  exact hlt.trans_le (card_le_card hsubset)


private theorem expand_support_card (r : ℕ) (hr : 0 < r) (F : ℤ[X]) :
    (expand ℤ r F).support.card = F.support.card := by
  have he : (expand ℤ r F).support = F.support.image (fun i => i*r) := by
    ext i
    rw [mem_support_iff, coeff_expand hr]
    by_cases hi : r ∣ i
    · obtain ⟨j,rfl⟩ := hi
      rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hr]
      constructor
      · intro h
        exact mem_image.mpr ⟨j,mem_support_iff.mpr h,Nat.mul_comm _ _⟩
      · rintro h
        obtain ⟨k,hk,hek⟩ := mem_image.mp h
        have e : k = j := Nat.eq_of_mul_eq_mul_right hr (by simpa [Nat.mul_comm] using hek)
        simpa [e,mem_support_iff] using hk
    · rw [if_neg hi]
      constructor
      · simp
      · intro h
        obtain ⟨j,_,rfl⟩ := mem_image.mp h
        exact (hi (dvd_mul_left _ _)).elim
  rw [he, card_image_of_injective]
  exact fun _ _ h => Nat.eq_of_mul_eq_mul_right hr h

private theorem keep_dvd {p r m : ℕ} (hp : p.Prime) (h : p ∣ m*r) (hr : r.Prime)
    (hrm : r ∣ m) : p ∣ m := by
  rcases hp.dvd_mul.mp h with H | H
  · exact H
  · have e := (Nat.prime_dvd_prime_iff_eq hp hr).mp H
    simpa [e] using hrm

theorem cyclotomic_support_gt_of_odd_divisor {n p q : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hq : q.Prime) (h2q : 2 < q) (hpq : p ≠ q)
    (hpn : p ∣ n) (hqn : q ∣ n) :
    p < (cyclotomic n ℤ).support.card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : Squarefree n
    · obtain ⟨m,hm⟩ := hpn
      have he : n = m*p := by simpa [Nat.mul_comm] using hm
      rw [he] at hn hs hqn ⊢
      have hnd : ¬p ∣ m := by
        intro h
        exact (Nat.squarefree_iff_prime_squarefree.mp hs p hp) (mul_dvd_mul h (dvd_refl p))
      have hqm := (hq.dvd_mul.mp hqn).resolve_right (by
        intro h
        exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm)
      have hl := Nat.le_of_dvd (Nat.pos_of_ne_zero (by rintro rfl; simp at hn)) hqm
      exact squarefree_cyclotomic_support_gt (by omega) hp hnd hs
    · have h := Nat.squarefree_iff_prime_squarefree.not.mp hs
      push Not at h
      obtain ⟨r,hr,hr2⟩ := h
      obtain ⟨u,hu⟩ := hr2
      let m := r*u
      have he : n = m*r := by dsimp [m]; rw [hu]; ring
      have hm : 0 < m := by by_contra! h; simp [show m=0 by omega] at he; omega
      have hlt : m < n := by rw [he]; nlinarith [hr.two_le]
      have hrm : r ∣ m := dvd_mul_right _ _
      have hv : p < (cyclotomic m ℤ).support.card :=
        ih m hlt hm (keep_dvd hp (he ▸ hpn) hr hrm) (keep_dvd hq (he ▸ hqn) hr hrm)
      rw [he, ← cyclotomic_expand_eq_cyclotomic hr hrm, expand_support_card _ hr.pos]
      exact hv

private theorem cyclotomic_support_le_of_two {n p : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hpn : p ∣ n)
    (honly : ∀ q, q.Prime → q ∣ n → q = 2 ∨ q = p) :
    (cyclotomic n ℤ).support.card ≤ p := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : Squarefree n
    · let t := n.primeFactors
      have hpMem : p ∈ t := Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.ne'⟩
      have hsub : t ⊆ {2,p} := by
        intro q hq
        obtain ⟨hprime,hdvd,_⟩ := Nat.mem_primeFactors.mp hq
        simpa [or_comm] using honly q hprime hdvd
      have ht : t = {p} ∨ (p ≠ 2 ∧ t = {2,p}) := by
        by_cases h2 : 2 ∈ t
        · by_cases e : p = 2
          · left
            simpa [e] using (Finset.Subset.antisymm hsub (by simpa [e] using hpMem))
          · right
            exact ⟨e, Finset.Subset.antisymm hsub (by
              intro k hk
              simp only [mem_insert, mem_singleton] at hk
              rcases hk with rfl | rfl <;> assumption)⟩
        · left
          apply Finset.Subset.antisymm _ (by simpa using hpMem)
          intro k hk
          have h := hsub hk
          simp only [mem_insert,mem_singleton] at h ⊢
          exact h.resolve_left (by rintro rfl; exact h2 hk)
      have hdegree : (cyclotomic n ℤ).natDegree + 1 = p := by
        rw [natDegree_cyclotomic]
        have hnprod : ∏ q ∈ t, q = n := Nat.prod_primeFactors_of_squarefree hs
        rcases ht with ht | ⟨hne,ht⟩
        · rw [ht,prod_singleton] at hnprod
          rw [← hnprod,Nat.totient_prime hp]
          omega
        · rw [ht,prod_insert (by simpa using Ne.symm hne),prod_singleton] at hnprod
          have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hne)
          rw [← hnprod,Nat.totient_mul hc,Nat.totient_prime hp]
          norm_num
          omega
      simpa [hdegree] using card_le_card (supp_subset_range_natDegree_succ (p:=cyclotomic n ℤ))
    · have h := Nat.squarefree_iff_prime_squarefree.not.mp hs
      push Not at h
      obtain ⟨r,hr,hr2⟩ := h
      obtain ⟨u,hu⟩ := hr2
      let m := r*u
      have he : n = m*r := by dsimp [m]; rw [hu]; ring
      have hm : 0 < m := by by_contra! hz; simp [show m=0 by omega] at he; omega
      have hlt : m < n := by rw [he]; nlinarith [hr.two_le]
      have hrm : r ∣ m := dvd_mul_right _ _
      have hv := ih m hlt hm (keep_dvd hp (he ▸ hpn) hr hrm)
        (fun q hq hd => honly q hq (he ▸ dvd_mul_of_dvd_left hd r))
      rw [he, ← cyclotomic_expand_eq_cyclotomic hr hrm, expand_support_card _ hr.pos]
      exact hv

theorem largestPrime_lt_cyclotomic_support {n : ℕ} (hn : 2 ≤ n) :
    n.primeFactors.sup id < (cyclotomic n ℤ).support.card ↔
      ∃ p q, p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ 2 < p ∧ 2 < q ∧ p ≠ q := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  have hnon : n.primeFactors.Nonempty :=
    ⟨n.minFac,Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hn1,Nat.minFac_dvd n,hn0⟩⟩
  obtain ⟨p,hpm,hpmax⟩ := exists_mem_eq_sup n.primeFactors hnon id
  change _ = p at hpmax
  rw [hpmax]
  obtain ⟨hp,hpn,_⟩ := Nat.mem_primeFactors.mp hpm
  constructor
  · intro hs
    by_contra! h
    have honly : ∀ q, q.Prime → q ∣ n → q = 2 ∨ q = p := by
      intro q hq hqn
      by_contra! hd
      have hqm := Nat.mem_primeFactors.mpr ⟨hq,hqn,hn0⟩
      have hqp : q ≤ p := by rw [← hpmax]; exact Finset.le_sup (f:=id) hqm
      exact hd.2 ((h q p hqm hpm (by have := hq.two_le; omega) (by have := hq.two_le; omega)))
    exact (not_lt_of_ge (cyclotomic_support_le_of_two (by omega) hp hpn honly)) hs
  · rintro ⟨r,q,hrm,hqm,hr2,hq2,hrq⟩
    by_cases e : p = q
    · have ⟨hr,hrn,_⟩ := Nat.mem_primeFactors.mp hrm
      exact cyclotomic_support_gt_of_odd_divisor (by omega) hp hr hr2 (e ▸ hrq.symm) hpn hrn
    · have ⟨hq,hqn,_⟩ := Nat.mem_primeFactors.mp hqm
      exact cyclotomic_support_gt_of_odd_divisor (by omega) hp hq hq2 e hpn hqn

private theorem cov_strict {d : ℕ} {f g : Fin d → ℝ}
    (hf : Monotone f) (hg : Monotone g)
    (i j : Fin d) (hfi : f i < f j) (hgi : g i < g j) :
    (∑ k, f k) * (∑ k, g k) < d * (∑ k, f k * g k) := by
  have hnon (u v : Fin d) : 0 ≤ (f u - f v) * (g u - g v) := by
    rcases le_total u v with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf h)) (sub_nonpos.mpr (hg h))
    · exact mul_nonneg (sub_nonneg.mpr (hf h)) (sub_nonneg.mpr (hg h))
  have ht : 0 < ∑ u, ∑ v, (f u - f v) * (g u - g v) := by
    apply sum_pos' (fun u _ => sum_nonneg (fun v _ => hnon u v))
    exact ⟨j, mem_univ _, sum_pos' (fun v _ => hnon j v)
      ⟨i, mem_univ _, mul_pos (sub_pos.mpr hfi) (sub_pos.mpr hgi)⟩⟩
  have he : (∑ u, ∑ v, (f u - f v) * (g u - g v)) =
      2 * (d * (∑ i, f i * g i) - (∑ i, f i) * (∑ i, g i)) := by
    simp only [sub_mul, mul_sub, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_sum, ← sum_mul]
    simp only [← mul_assoc]

    ring
  rw [he] at ht
  linarith



private theorem monotone_product {d : ℕ} {t : Finset ℕ} {f : ℕ → Fin d → ℝ}
    (hm : ∀ p ∈ t, Monotone (f p)) (hp : ∀ p ∈ t, ∀ i, 0 < f p i) :
    Monotone (fun i => ∏ p ∈ t, f p i) := by
  intro i j hij
  exact prod_le_prod (fun p hp' => (hp p hp' i).le) (fun p hp' => hm p hp' hij)

private theorem product_strict {d : ℕ} {t : Finset ℕ} {f : ℕ → Fin d → ℝ}
    (hm : ∀ p ∈ t, Monotone (f p)) (hp : ∀ p ∈ t, ∀ i, 0 < f p i)
    {p : ℕ} (hpt : p ∈ t) {i j : Fin d} (hij : i ≤ j) (h : f p i < f p j) :
    (∏ q ∈ t, f q i) < ∏ q ∈ t, f q j := by
  classical
  rw [← insert_erase hpt, prod_insert (notMem_erase p t), prod_insert (notMem_erase p t)]
  have hpos : 0 < ∏ q ∈ t.erase p, f q j :=
    prod_pos (fun q hq => hp q (mem_of_mem_erase hq) j)
  have hle : (∏ q ∈ t.erase p, f q i) ≤ ∏ q ∈ t.erase p, f q j :=
    monotone_product (fun q hq => hm q (mem_of_mem_erase hq))
      (fun q hq => hp q (mem_of_mem_erase hq)) hij
  exact (mul_le_mul_of_nonneg_left hle (hp p hpt i).le).trans_lt
    (mul_lt_mul_of_pos_right h hpos)

private theorem sum_product_lower {d : ℕ} (hd : 0 < d) (t : Finset ℕ)
    (f : ℕ → Fin d → ℝ) (hm : ∀ p ∈ t, Monotone (f p))
    (hp : ∀ p ∈ t, ∀ i, 0 < f p i) (ha : ∀ p ∈ t, ∑ i, f p i = d) :
    (d : ℝ) ≤ ∑ i, ∏ p ∈ t, f p i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have hsub : t ⊆ insert a t := subset_insert _ _
    have hmt := fun p hp' => hm p (hsub hp')
    have hpt := fun p hp' => hp p (hsub hp')
    have aMem : a ∈ insert a t := mem_insert_self _ _
    have hv := (hm a aMem).monovary (monotone_product hmt hpt)
    have hcheb := hv.sum_mul_sum_le_card_mul_sum
    simp only [Fintype.card_fin, ha a aMem] at hcheb
    simpa only [prod_insert hat] using
      (ih hmt hpt (fun p hp' => ha p (hsub hp'))).trans
        (le_of_mul_le_mul_left hcheb (by exact_mod_cast hd))

private theorem sum_product_gt_of_pair {d : ℕ} (hd : 0 < d)
    {t : Finset ℕ} (f : ℕ → Fin d → ℝ) (hm : ∀ p ∈ t, Monotone (f p))
    (hp : ∀ p ∈ t, ∀ i, 0 < f p i) (ha : ∀ p ∈ t, ∑ i, f p i = d)
    {p q : ℕ} (hpt : p ∈ t) (hqt : q ∈ t) (hpq : p ≠ q)
    {i j : Fin d} (hij : i ≤ j) (hpi : f p i < f p j) (hqi : f q i < f q j) :
    (d : ℝ) < ∑ k, ∏ r ∈ t, f r k := by
  classical
  let u := t.erase p
  have hu : u ⊆ t := erase_subset _ _
  have hmt := fun r hr => hm r (hu hr)
  have hpt' := fun r hr => hp r (hu hr)
  have hq' : q ∈ u := mem_erase.mpr ⟨hpq.symm,hqt⟩
  have h := cov_strict (hm p hpt) (monotone_product hmt hpt') i j hpi
    (product_strict hmt hpt' hq' hij hqi)
  rw [ha p hpt] at h
  have he (k : Fin d) : (∏ r ∈ t, f r k) = f p k * ∏ r ∈ u, f r k := by
    conv_lhs => rw [← insert_erase hpt]
    exact prod_insert (notMem_erase p t)
  simp_rw [he]
  exact (sum_product_lower hd u f hmt hpt' (fun r hr => ha r (hu hr))).trans_lt
    (lt_of_mul_lt_mul_left h (by positivity))



private noncomputable def component (n p : ℕ) (i : Fin n.totient) : ℝ :=
  (if i.val < n.totient / (p - 1) then 1 else (p : ℝ)) / (p - 1 : ℕ)

private lemma component_pos {n p} (hp : p.Prime) (i : Fin n.totient) :
    0 < component n p i := by
  have hq : 0 < p - 1 := by have := hp.two_le; omega
  unfold component
  apply div_pos _ (by exact_mod_cast hq)
  split
  · norm_num
  · exact_mod_cast hp.pos

private lemma component_mono {n p} (hp : p.Prime) : Monotone (component n p) := by
  have hq : 0 < p - 1 := by have := hp.two_le; omega
  intro i j hij
  have he : i.val ≤ j.val := hij
  unfold component
  apply div_le_div_of_nonneg_right _ (by exact_mod_cast hq.le)
  split <;> split
  · rfl
  · exact_mod_cast hp.one_lt.le
  · omega
  · rfl

private lemma component_sum {n p} (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n) :
    ∑ i, component n p i = n.totient := by
  have hq : 0 < p-1 := by have := hp.two_le; omega
  have hd : 0 < n.totient := Nat.totient_pos.mpr (by omega)
  have hdiv : p-1 ∣ n.totient := by
    simpa [Nat.totient_prime hp] using Nat.totient_dvd_of_dvd hpn
  let d := n.totient
  let k := d / (p-1)
  have hk : k * (p-1) = d := Nat.div_mul_cancel hdiv
  have hkd : k ≤ d := Nat.div_le_self _ _
  have count : #{i : Fin d | i.val < k} = k := by
    rw [Fin.card_filter_val_lt, min_eq_right hkd]
  have count' : #{i : Fin d | ¬i.val < k} = d-k := by
    have h := card_filter_add_card_filter_not (s := univ) (fun i : Fin d => i.val < k)
    rw [count, card_univ, Fintype.card_fin] at h
    omega
  change (∑ i : Fin d, (if i.val < k then (1:ℝ) else p) / ((p-1:ℕ):ℝ)) = d
  rw [← sum_div, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, count, count']
  have hqR : (0:ℝ) < ((p-1:ℕ):ℝ) := by exact_mod_cast hq
  have hsub : ((p-1:ℕ):ℝ) = (p:ℝ)-1 := by exact_mod_cast Nat.cast_sub (R:=ℝ) (show 1 ≤ p by omega)
  have hex : (k:ℝ) * ((p-1:ℕ):ℝ) = d := by exact_mod_cast hk
  apply (div_eq_iff hqR.ne').2
  rw [Nat.cast_sub hkd]
  rw [hsub] at hex ⊢
  nlinarith



private lemma component_two {n : ℕ} (i : Fin n.totient) :
    component n 2 i = 1 := by
  simp [component, i.isLt]

private lemma component_endpoints {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hpn : p ∣ n) (hp2 : 2 < p) (i j : Fin n.totient)
    (hi : i.val = 0) (hj : j.val = n.totient - 1) :
    component n p i < component n p j := by
  have hd := Nat.totient_pos.mpr hn
  have hq : 1 < p-1 := by omega
  have hdiv : p-1 ∣ n.totient := by
    simpa [Nat.totient_prime hp] using Nat.totient_dvd_of_dvd hpn
  have hpos : 0 < n.totient/(p-1) := Nat.div_pos (Nat.le_of_dvd hd hdiv) (by omega)
  have hlt := Nat.div_lt_self hd hq
  have hni : i.val < n.totient/(p-1) := by omega
  have hnj : ¬ j.val < n.totient/(p-1) := by omega
  rw [component,component,if_pos hni,if_neg hnj]
  exact div_lt_div_of_pos_right (by exact_mod_cast hp.one_lt)
    (by exact_mod_cast (show 0 < p-1 by omega))

private lemma component_sum_product {n : ℕ} (hn : 0 < n) :
    (n.totient : ℝ) ≤ ∑ i, ∏ p ∈ n.primeFactors, component n p i := by
  exact sum_product_lower (Nat.totient_pos.mpr hn) _ _
    (fun p h => component_mono (Nat.mem_primeFactors.mp h).1)
    (fun p h => component_pos (Nat.mem_primeFactors.mp h).1)
    (fun p h => component_sum hn (Nat.mem_primeFactors.mp h).1 (Nat.mem_primeFactors.mp h).2.1)

private lemma component_sum_product_strict {n : ℕ} (hn : 0 < n) :
    (n.totient : ℝ) < ∑ i, ∏ p ∈ n.primeFactors, component n p i ↔
      ∃ p q, p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ 2 < p ∧ 2 < q ∧ p ≠ q := by
  classical
  have hd := Nat.totient_pos.mpr hn
  constructor
  · intro h
    by_contra! hno
    have hconst (p : ℕ) (hp : p ∈ n.primeFactors) (h2 : ¬ 2 < p)
        (i : Fin n.totient) : component n p i = 1 := by
      have hprim := (Nat.mem_primeFactors.mp hp).1.two_le
      rw [show p=2 by omega, component_two]
    by_cases hex : ∃ p ∈ n.primeFactors, 2 < p
    · obtain ⟨p,hp,h2⟩ := hex
      have he (i : Fin n.totient) :
          (∏ q ∈ n.primeFactors, component n q i) = component n p i :=
        prod_eq_single_of_mem p hp (fun q hq hne =>
          hconst q hq (fun hq2 => hne (hno q p hq hp hq2 h2)) i)
      simp_rw [he, component_sum hn (Nat.mem_primeFactors.mp hp).1
        (Nat.mem_primeFactors.mp hp).2.1] at h
      exact (lt_irrefl _ h)
    · have he (i : Fin n.totient) :
          (∏ q ∈ n.primeFactors, component n q i) = 1 :=
        prod_eq_one (fun q hq => hconst q hq (fun hq2 => hex ⟨q,hq,hq2⟩) i)
      simp [he] at h
  · rintro ⟨p,q,hp,hq,hp2,hq2,hne⟩
    let i : Fin n.totient := ⟨0,hd⟩
    let j : Fin n.totient := ⟨n.totient-1,by omega⟩
    obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨hqp,hqd,_⟩ := Nat.mem_primeFactors.mp hq
    exact sum_product_gt_of_pair hd _
      (fun r h => component_mono (Nat.mem_primeFactors.mp h).1)
      (fun r h => component_pos (Nat.mem_primeFactors.mp h).1)
      (fun r h => component_sum hn (Nat.mem_primeFactors.mp h).1 (Nat.mem_primeFactors.mp h).2.1)
      hp hq hne (show i ≤ j from Nat.zero_le _)
      (component_endpoints hn hpp hpd hp2 i j rfl rfl)
      (component_endpoints hn hqp hqd hq2 i j rfl rfl)

/-- The explicit proposed Smith factors, indexed in increasing order.
For each prime divisor p, the smaller p-power occurs in the first φ(n)/(p-1) entries. -/
private def candidate (n : ℕ) (i : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) *
    (if i < n.totient / (p - 1) then 1 else p)

private lemma candidate_eq {n : ℕ} (hn : 0 < n) (i : Fin n.totient) :
    (candidate n i : ℝ) = n.totient * ∏ p ∈ n.primeFactors, component n p i := by
  have ht : (n.totient : ℝ) = ∏ p ∈ n.primeFactors, (p:ℝ)^(n.factorization p-1)*((p-1:ℕ):ℝ) := by
    exact_mod_cast Nat.totient_eq_prod_factorization hn.ne'
  rw [candidate, Nat.cast_prod, ht, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp'
  have hp := (Nat.mem_primeFactors.mp hp').1
  have hq : 0 < p-1 := by have := hp.two_le; omega
  have hqR : (0:ℝ) < ((p-1:ℕ):ℝ) := by exact_mod_cast hq
  simp only [Nat.cast_mul, Nat.cast_pow, component]
  split <;> push_cast <;> field_simp

theorem candidate_sum {n : ℕ} (hn : 0 < n) :
    n.totient^2 ≤ ∑ i : Fin n.totient, candidate n i ∧
    (n.totient^2 < ∑ i : Fin n.totient, candidate n i ↔
      ∃ p q, p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ 2 < p ∧ 2 < q ∧ p ≠ q) := by
  have hd := Nat.totient_pos.mpr hn
  have hdR : (0:ℝ) < n.totient := by exact_mod_cast hd
  have he : ((∑ i : Fin n.totient, candidate n i : ℕ) : ℝ) =
      n.totient * ∑ i, ∏ p ∈ n.primeFactors, component n p i := by
    simp only [Nat.cast_sum, candidate_eq hn, mul_sum]
  constructor
  · have h := mul_le_mul_of_nonneg_left (component_sum_product hn) hdR.le
    rw [← he, ← pow_two] at h
    exact_mod_cast h
  · rw [← component_sum_product_strict hn]
    constructor
    · intro h
      have hr : (n.totient : ℝ)^2 <
          ((∑ i : Fin n.totient, candidate n i : ℕ) : ℝ) := by exact_mod_cast h
      rw [he,pow_two] at hr
      exact lt_of_mul_lt_mul_left hr hdR.le
    · intro h
      have hr := mul_lt_mul_of_pos_left h hdR
      rw [← he,← pow_two] at hr
      exact_mod_cast hr



private theorem candidate_pos (n i : ℕ) : 0 < candidate n i := by
  apply prod_pos
  intro p hp
  have h := (Nat.mem_primeFactors.mp hp).1.pos
  split <;> positivity

private theorem candidate_dvd (n : ℕ) {i j : ℕ} (hij : i ≤ j) :
    candidate n i ∣ candidate n j := by
  unfold candidate
  apply prod_dvd_prod_of_dvd
  intro p hp
  apply mul_dvd_mul_left
  split <;> split
  · exact dvd_rfl
  · exact one_dvd _
  · omega
  · exact dvd_rfl

private def Diagonalizes (n : ℕ) : Prop :=
  let f := cyclotomic n ℤ
  ∃ U V : Matrix (Fin f.natDegree) (Fin f.natDegree) ℤ,
    IsUnit U.det ∧ IsUnit V.det ∧
      U * derivativeMatrix f * V = Matrix.diagonal (fun i => (candidate n i.val : ℤ))

/-- At a squarefree index n, the proposed diagonal has only one power of
each prime p dividing n. The remaining computation is the integral
diagonalization with these specified factors. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Squarefree n → Diagonalizes n

/-- At an index with repeated prime factors, the proposed diagonal
includes the common factor n / rad(n). -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → ¬ Squarefree n → Diagonalizes n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a375745.main := by
  intro h₁ h₂ n hn
  have hdiag : Diagonalizes n :=
    if hs : Squarefree n then h₁ n hn hs else h₂ n hn hs
  have h : isSmithVector (derivativeMatrix (cyclotomic n ℤ)) (fun i => candidate n i.val) :=
    ⟨fun i => candidate_pos n i.val, fun _ _ hij => candidate_dvd n hij, hdiag⟩
  have hs := candidate_sum (show 0 < n by omega)
  have he : (cyclotomic n ℤ).natDegree = n.totient := natDegree_cyclotomic _ _
  refine ⟨fun i => candidate n i.val, h, ?_, fun hn₂ => ?_⟩
  · simpa only [Fin.sum_univ_eq_sum_range, he] using hs.1
  · rw [largestPrime_lt_cyclotomic_support hn₂]
    simpa only [Fin.sum_univ_eq_sum_range, he] using hs.2

end OMA.R_oeis_a375745_R1
