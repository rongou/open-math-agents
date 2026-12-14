import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R3
import Mathlib

/-!
# A squarefree quotient test for the distinct-order branch of Erdős 1052

For an odd prime p expand p into p times the expansion of p+1. Stop
at 2 and extend multiplicatively to obtain W. The prime factors of p+1
are smaller than p. If J replaces every odd prime by its successor and
sends 2 to 1, the identity W(n) = n J(W(n)) decodes the expansion.

For fixed odd powerful c, set C = W(σ*(c)), using the unitary divisor
sum. The finite-set balance at a ≥ 5 is equivalent to one test on
N = C W(2^a+1) and M = 2^(a+1) W(c). Namely M divides N and the
quotient is squarefree and coprime to 2c. Its prime factors are the
unique possible set S. No size or interval constraints need to be tested.

For m distinct prime divisors of odd a, expanding the seed produces at
least 2^m factors of 3, counted with multiplicity. Hence a core can be
discarded before testing any exponents if the 3-adic valuation of W(c)
plus the possible simple 3 cannot pay for both C and the seed. For
example, this excludes 23² times any odd cofactor coprime to 23 whose
expansion has at most two factors of 3, including every 7^i 13^j.

Prime exponents have smaller prime at most 3 in the distinct-order case.
Conversely, if c ≤ 2^k and a is odd composite with a > (k+2B)^2, then
the balance forces two primes of S above B with different orders. Split
off the layer 2^d+1 for d = a / minFac(a) and use the primorial bound
on both sides of the split. This gives an equivalence with finiteness of
the passing composite exponents. The two remaining cases are prime powers
and exponents with at least two prime factors.

The successor expansion is related to the visit counts in Q5Descent,
with 2 as the only terminal here. The squarefree divisor bound is due
to @Mapika in the ancestor reduction. The order and mod-3 arguments
adapt the credited sources below.
-/

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H1.R1.H2.R3.H4.R1 of step Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H1.R1.H2.R3.H4
-- Credit: @Eloitor

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R3_H4_R1

open Finset

/-- Extend values on primes by complete multiplicativity. -/
lemma extend_primes (g : ℕ → ℕ) :
    ∃ F : ℕ →* ℕ, ∀ n : ℕ, n ≠ 0 → F n = (n.primeFactorsList.map g).prod := by
  let f := fun n : ℕ => if n = 0 then 0 else (n.primeFactorsList.map g).prod
  have mul : ∀ a b, f (a*b) = f a * f b := by
    intro a b
    by_cases ha : a = 0
    · simp [ha, f]
    by_cases hb : b = 0
    · simp [hb, f]
    simpa [f, ha, hb] using ((Nat.perm_primeFactorsList_mul ha hb).map g).prod_eq
  exact ⟨⟨⟨f, by simp [f]⟩, mul⟩, fun n hn => if_neg hn⟩

/-- In a successor expansion an odd prime contributes itself and the entire
expansion of its successor. At 2 the expansion stops. -/
theorem exists_expansion :
    ∃ W : ℕ →* ℕ, W 2 = 2 ∧ ∀ p : ℕ, p.Prime → 2 < p → W p = p * W (1+p) := by
  let g := fun p : ℕ => Nat.strongRecOn (motive := fun _ => ℕ) p (fun n rec =>
    if 2 < n then n * ((1+n).primeFactorsList.map
      (fun q => if h : q < n then rec q h else 1)).prod else n)
  have step (p : ℕ) : g p = if 2 < p then p * ((1+p).primeFactorsList.map
      (fun q => if _h : q < p then g q else 1)).prod else p :=
    WellFounded.fix_eq Nat.lt_wfRel.wf _ p
  obtain ⟨W, hw⟩ := extend_primes g
  have prime (p : ℕ) (hp : p.Prime) : W p = g p := by
    simp [hw p hp.ne_zero, Nat.primeFactorsList_prime hp]
  refine ⟨W, by rw [prime _ Nat.prime_two, step, if_neg (by decide)], ?_⟩
  intro p hp h2
  rw [prime p hp, step, if_pos h2, hw _ (by omega : 1+p ≠ 0)]
  congr 2
  apply List.map_congr_left
  intro q hq
  have hdiv := Nat.dvd_of_mem_primeFactorsList hq
  have hpr := Nat.prime_of_mem_primeFactorsList hq
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two h2.ne'
  rw [show 1+p = 2*(k+1) by omega] at hdiv
  have lt : q < p := by
    rcases hpr.dvd_mul.mp hdiv with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    · have := Nat.le_of_dvd (by omega : 0 < k+1) h
      omega
  simp [lt]

/-- The inverse formula uses the multiplicative function J which sends
2 to 1 and every odd prime p to p+1. In particular W is injective on
positive inputs, without having to sort the primes in an expansion. -/
theorem inverse_formula (W : ℕ →* ℕ) (two : W 2 = 2)
    (step : ∀ p : ℕ, p.Prime → 2 < p → W p = p * W (1+p)) :
    ∃ J : ℕ →* ℕ, (∀ p : ℕ, p.Prime → 2 < p → J p = 1+p) ∧
      ∀ n : ℕ, n ≠ 0 → W n ≠ 0 ∧ W n = n * J (W n) := by
  obtain ⟨J, hj⟩ := extend_primes (fun p => if p = 2 then 1 else 1+p)
  have jt : J 2 = 1 := by simp [hj 2 (by decide), Nat.primeFactorsList_prime Nat.prime_two]
  have jp (p : ℕ) (hp : p.Prime) (lt : 2 < p) : J p = 1+p := by
    simp [hj p hp.ne_zero, Nat.primeFactorsList_prime hp, lt.ne']
  let P := fun n : ℕ => W n ≠ 0 ∧ W n = n * J (W n)
  have mul {m n} (hm : P m) (hn : P n) : P (m*n) := by
    refine ⟨by rw [map_mul]; exact mul_ne_zero hm.1 hn.1, ?_⟩
    rw [map_mul, map_mul]
    exact (congrArg₂ (· * ·) hm.2 hn.2).trans (by ring)
  have pt : P 2 := by simp [P, two, jt]
  refine ⟨J, jp, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases one : n = 1
    · simp [one]
    have pr := Nat.minFac_prime one
    have eq := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    by_cases prime : n.Prime
    · rcases prime.eq_two_or_odd with e | odd
      · exact e.symm ▸ pt
      obtain ⟨k,hk⟩ := Nat.odd_iff.mpr odd
      have gt : 2 < n := by have := prime.two_le; omega
      have child : P (1+n) := by
        rw [show 1+n = 2*(k+1) by omega]
        exact mul pt (ih (k+1) (by omega) (by omega))
      rw [step n prime gt, map_mul, jp n prime gt]
      exact ⟨mul_ne_zero hn child.1, congrArg (n * ·) child.2⟩
    · have hlt : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega))
        (fun e => prime (e ▸ pr))
      have hdiv : n / n.minFac < n := Nat.div_lt_self (by omega) pr.one_lt
      have nz : n / n.minFac ≠ 0 := right_ne_zero_of_mul (eq.symm ▸ hn)
      exact eq ▸ mul (ih _ hlt pr.ne_zero) (ih _ hdiv nz)

/-- The transformation carries a balance to ordinary divisibility with a
specified quotient. This works for any finite set of odd primes. -/
theorem balance_iff (W : ℕ →* ℕ) (two : W 2 = 2)
    (step : ∀ p : ℕ, p.Prime → 2 < p → W p = p * W (1+p))
    {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) {S : Finset ℕ}
    (hs : ∀ p ∈ S, p.Prime ∧ 2 < p) :
    u * (∏ p ∈ S, (1+p)) = v * (∏ p ∈ S, p) ↔
      W u = W v * (∏ p ∈ S, p) := by
  obtain ⟨J, jp, inv⟩ := inverse_formula W two step
  constructor
  · intro h
    have e := congrArg W h
    simp only [map_mul, map_prod] at e
    have ep : (∏ p ∈ S, W p) = (∏ p ∈ S, p) * ∏ p ∈ S, W (1+p) := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun p hp => step p (hs p hp).1 (hs p hp).2
    rw [ep, ← mul_assoc] at e
    exact mul_right_cancel₀ (prod_ne_zero_iff.mpr fun p _ => (inv (1+p) (by omega)).1) e
  · intro h
    have t : J (W u) = J (W v) * ∏ p ∈ S, (1+p) := by
      rw [h, map_mul, map_prod]
      exact congrArg (J (W v) * ·) (prod_congr rfl fun p hp => jp p (hs p hp).1 (hs p hp).2)
    have nz : J (W v) ≠ 0 := right_ne_zero_of_mul
      (show v * J (W v) ≠ 0 by rw [← (inv v hv).2]; exact (inv v hv).1)
    apply mul_right_cancel₀ nz
    calc
      _ = u * J (W u) := by rw [t]; ring
      _ = W v * ∏ p ∈ S, p := (inv u hu).2.symm.trans h
      _ = v * J (W v) * ∏ p ∈ S, p := congrArg (· * ∏ p ∈ S, p) (inv v hv).2
      _ = _ := by ring

/-- A squarefree quotient recovers the set uniquely. -/
theorem quotient_test (W : ℕ →* ℕ) (two : W 2 = 2)
    (step : ∀ p : ℕ, p.Prime → 2 < p → W p = p * W (1+p))
    {u b m : ℕ} (hu : 0 < u) (hb : 0 < b) (even : 2 ∣ b) :
    (∃ S : Finset ℕ, m ≤ S.card ∧ S ⊆ Icc 3 u ∧
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
      u * (∏ p ∈ S, (1+p)) = 2*b * (∏ p ∈ S, p)) ↔
    (let Q := W u / W (2*b)
     W (2*b) ∣ W u ∧ Squarefree Q ∧ Q.Coprime b ∧ m ≤ Q.primeFactors.card) := by
  obtain ⟨J, _, inv⟩ := inverse_formula W two step
  have hv : 2*b ≠ 0 := by positivity
  have lift {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) :
      ∀ p ∈ S, p.Prime ∧ 2 < p := by
    intro p h
    obtain ⟨pr, nd⟩ := hp p h
    have ne : p ≠ 2 := fun e => nd (e.symm ▸ even)
    exact ⟨pr, by have := pr.two_le; omega⟩
  constructor
  · rintro ⟨S, size, _, hp, eq⟩
    have e := (balance_iff W two step hu.ne' hv (lift hp)).mp eq
    dsimp only
    refine ⟨⟨_,e⟩, ?_⟩
    rw [e, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (inv _ hv).1)]
    refine ⟨?_, Nat.coprime_prod_left_iff.mpr fun p h =>
      (hp p h).1.coprime_iff_not_dvd.mpr (hp p h).2, ?_⟩
    · apply Finset.squarefree_prod_of_pairwise_isCoprime
      · intro p h q k ne
        exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp p h).1 (hp q k).1).mpr ne)
      · exact fun p h => (hp p h).1.squarefree
    · rwa [Nat.primeFactors_prod (fun p h => (hp p h).1)]
  · intro t
    let Q := W u / W (2*b)
    obtain ⟨dvd, sq, cop, sz⟩ := t
    have hp : ∀ p ∈ Q.primeFactors, p.Prime ∧ ¬ p ∣ b := by
      intro p h
      obtain ⟨pr, d, _⟩ := Nat.mem_primeFactors.mp h
      exact ⟨pr, pr.coprime_iff_not_dvd.mp (cop.of_dvd_left d)⟩
    have bal := (balance_iff W two step hu.ne' hv (lift hp)).mpr
      (by rw [Nat.prod_primeFactors_of_squarefree sq]; exact (Nat.mul_div_cancel' dvd).symm)
    exact ⟨Q.primeFactors, sz,
      OMA.R_Erdos1052_erdos_1052_R2.support_bound hu
        (fun p h => ⟨(hp p h).1, (lift hp p h).2.ne'⟩) bal, hp, bal⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e835e266fc82ada5bcbdbb93bc94d1196a792aba/reductions/Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H1.R1.H2.R1.lean#L206-L226 (via LTS Wiki)
-- Odd index argument by @sarrazola.
theorem odd_index {a p : ℕ} (odd : Odd a) (prime : p.Prime) (p2 : p ≠ 2)
    (hit : p ∣ 2^a+1) :
    let d := orderOf (-2 : ZMod p)
    d ∣ a ∧ Odd d ∧ orderOf (2 : ZMod p) = 2*d ∧ p ∣ 2^d+1 := by
  let inst : Fact p.Prime := ⟨prime⟩
  have zero := (ZMod.natCast_eq_zero_iff _ p).mpr hit
  push_cast at zero
  have power : (-2 : ZMod p)^a=1 := by rw [odd.neg_pow]; linear_combination -zero
  have div := orderOf_dvd_of_pow_eq_one power
  have od := Odd.of_dvd_nat odd div
  have sign : orderOf (-1 : ZMod p)=2 := by simp [orderOf_neg_one,ZMod.ringChar_zmod_n,p2]
  have cop : (orderOf (-1 : ZMod p)).Coprime (orderOf (-2 : ZMod p)) := by
    rw [sign]
    exact (Nat.coprime_two_right.mpr od).symm
  have ord := (Commute.all (-1 : ZMod p) (-2)).orderOf_mul_eq_mul_orderOf_of_coprime cop
  rw [sign,neg_mul_neg,one_mul] at ord
  refine ⟨div,od,ord,(ZMod.natCast_eq_zero_iff _ p).mp ?_⟩
  push_cast
  have full := pow_orderOf_eq_one (-2 : ZMod p)
  rw [od.neg_pow] at full
  linear_combination -full

/-- For a prime exponent, the only smaller odd index is one. -/
lemma prime_case {p r a : ℕ} (ha : Odd a) (qa : a.Prime)
    (hp : p.Prime) (hr : r.Prime) (p2 : p ≠ 2) (r2 : r ≠ 2)
    (hd : p*r ∣ 2^a+1) (hne : orderOf (2 : ZMod p) ≠ orderOf (2 : ZMod r)) :
    min p r ≤ 3 := by
  obtain ⟨dp, _, op, sp⟩ := odd_index ha hp p2 ((dvd_mul_right p r).trans hd)
  obtain ⟨dr, _, orr, sr⟩ := odd_index ha hr r2 ((dvd_mul_left r p).trans hd)
  rcases (Nat.dvd_prime qa).mp dp with e | e
  · rw [e] at sp
    exact (min_le_left _ _).trans (Nat.le_of_dvd (by decide : 0 < 2^1+1) sp)
  rcases (Nat.dvd_prime qa).mp dr with f | f
  · rw [f] at sr
    exact (min_le_right _ _).trans (Nat.le_of_dvd (by decide : 0 < 2^1+1) sr)
  exact (hne (by rw [op, orr, e, f])).elim

/-- Distinct primes in a set contribute only once. -/
lemma strip_support {n c : ℕ} {S : Finset ℕ}
    (hs : ∀ p ∈ S, p.Prime) (h : n ∣ c * ∏ p ∈ S, p) :
    n ∣ c * ∏ p ∈ S with p ∣ n, p := by
  rw [← prod_filter_mul_prod_filter_not S (fun p => p ∣ n) (fun x => x), ← mul_assoc] at h
  apply Nat.Coprime.dvd_of_dvd_mul_right _ h
  rw [Nat.coprime_prod_right_iff]
  intro p hp
  obtain ⟨mem, nd⟩ := mem_filter.mp hp
  exact ((hs p mem).coprime_iff_not_dvd.mpr nd).symm

lemma support_product_dvd {n : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hs : ∀ p ∈ S, p.Prime ∧ p ∣ n) : (∏ p ∈ S, p) ∣ n := by
  have sub : S ⊆ n.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(hs p hp).1, (hs p hp).2, hn⟩
  exact (prod_dvd_prod_of_subset S n.primeFactors id sub).trans (Nat.prod_primeFactors_dvd n)

lemma small_product {B : ℕ} {S : Finset ℕ}
    (hs : ∀ p ∈ S, p.Prime ∧ p ≤ B) :
    (∏ p ∈ S, p) ≤ 2^(2*B) := by
  let T := (range (B+1)).filter Nat.Prime
  have sub : S ⊆ T := fun p hp =>
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hs p hp).2), (hs p hp).1⟩
  have h : (∏ p ∈ S, p) ≤ primorial B :=
    prod_le_prod_of_subset_of_one_le (f := id) sub (by intros; exact Nat.zero_le _)
      (fun p hp _ => (mem_filter.mp hp).2.pos)
  rw [pow_mul]
  exact h.trans (primorial_le_four_pow B)

lemma find_large {c B x n : ℕ} {S : Finset ℕ}
    (hc : 0 < c) (hs : ∀ p ∈ S, p.Prime)
    (div : n ∣ c * x * ∏ p ∈ S, p)
    (large : c * x * 2^(2*B) < n) (hx : 0 < x) :
    ∃ p ∈ S, B < p ∧ p ∣ n := by
  by_contra! no
  let T := S.filter (fun p => p ∣ n)
  have ht : ∀ p ∈ T, p.Prime ∧ p ≤ B := by
    intro p hp
    obtain ⟨mem, d⟩ := mem_filter.mp hp
    exact ⟨hs p mem, le_of_not_gt fun h => no p mem h d⟩
  have pos : 0 < ∏ p ∈ T, p := prod_pos fun p hp => (ht p hp).1.pos
  exact large.not_ge ((Nat.le_of_dvd (by exact Nat.mul_pos (Nat.mul_pos hc hx) pos)
    (strip_support hs div)).trans (Nat.mul_le_mul_left _ (small_product ht)))

lemma different_order {a d p r : ℕ} (od : Odd d) (oa : Odd a)
    (hp : p.Prime) (hr : r.Prime) (p2 : p ≠ 2) (r2 : r ≠ 2)
    (pd : p ∣ 2^d+1) (ra : r ∣ 2^a+1) (rd : ¬r ∣ 2^d+1) :
    orderOf (2 : ZMod p) ≠ orderOf (2 : ZMod r) := by
  obtain ⟨div, _, op, _⟩ := odd_index od hp p2 pd
  obtain ⟨_, _, ori, dr⟩ := odd_index oa hr r2 ra
  intro eq
  have e : orderOf (-2 : ZMod p) = orderOf (-2 : ZMod r) := by omega
  rw [e] at div
  obtain ⟨t, ht⟩ := div
  have ot := (Nat.odd_mul.mp (ht ▸ od : Odd (orderOf (-2 : ZMod r)*t))).2
  apply rd
  refine dr.trans ?_
  rw [ht, pow_mul]
  simpa only [one_pow] using ot.nat_add_dvd_pow_add_pow (2^orderOf (-2 : ZMod r)) 1

/-- In a composite odd exponent a = d*q with q the least prime factor,
both layers give a large prime. The first prime divides 2^d+1 and the
second does not, which separates the orders without a primitive divisor
theorem. The only required information about the balance is divisibility. -/
theorem two_large_primes {a c k B : ℕ} {S : Finset ℕ}
    (hc : 0 < c) (ck : c ≤ 2^k) (ha : 5 ≤ a) (oa : Odd a) (comp : ¬ a.Prime)
    (hs : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (seed : 2^a+1 ∣ c * ∏ p ∈ S, p)
    (big : (k + 2*B)^2 < a) :
    ∃ p ∈ S, ∃ r ∈ S, B < min p r ∧ p*r ∣ 2^a+1 ∧ p ≠ r ∧
      orderOf (2 : ZMod p) ≠ orderOf (2 : ZMod r) := by
  let d := a / a.minFac
  let D := 2^d + 1
  have fact : d * a.minFac = a := Nat.div_mul_cancel (Nat.minFac_dvd a)
  have le : a.minFac ≤ d := Nat.minFac_le_div (by omega) comp
  have sq : a ≤ d^2 := by rw [pow_two]; exact fact.ge.trans (Nat.mul_le_mul_left d le)
  have dl : k + 2*B < d := by
    by_contra! h
    exact big.not_ge (sq.trans (Nat.pow_le_pow_left h 2))
  have odd := Nat.odd_mul.mp (show Odd (d*a.minFac) by rwa [fact])
  have q3 : 3 ≤ a.minFac := by
    have := (Nat.minFac_prime (by omega : a ≠ 1)).two_le
    obtain ⟨j,hj⟩ := odd.2
    omega
  have triple : d + d + d ≤ a := by
    have t := Nat.mul_le_mul_left d q3
    omega
  have dvd : D ∣ 2^a+1 := by
    have h := odd.2.nat_add_dvd_pow_add_pow (2^d) 1
    rwa [one_pow, ← pow_mul, fact] at h
  have room : c * 2^(2*B) ≤ 2^d := by
    apply (Nat.mul_le_mul_right _ ck).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) dl.le
  have pr : ∀ p ∈ S, p.Prime := fun p hp => (hs p hp).1
  obtain ⟨p, ps, pb, pd⟩ := find_large (x:=1) (B:=B) hc pr
    (by simpa using dvd.trans seed : D ∣ c*1*(∏ p ∈ S, p))
    (by rw [mul_one]; exact Nat.lt_succ_of_le room) (by decide)
  let T := S.filter (fun t => ¬ t ∣ D)
  have rest : 2^a+1 ∣ c * D * ∏ t ∈ T, t := by
    refine seed.trans ?_
    have part : (∏ t ∈ S with t ∣ D, t) ∣ D := support_product_dvd
      (by unfold D; omega) (fun t ht =>
        ⟨pr t (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩)
    rw [← prod_filter_mul_prod_filter_not S (fun t => t ∣ D) (fun x => x), ← mul_assoc]
    exact mul_dvd_mul_right (mul_dvd_mul_left c part) _
  have gap : c * D * 2^(2*B) < 2^a + 1 := by
    apply Nat.lt_succ_of_le
    have d2 : 2 ≤ 2^d := Nat.le_self_pow (by omega) _
    calc
      _ = c * 2^(2*B) * D := by ring
      _ ≤ 2^d * D := Nat.mul_le_mul_right _ room
      _ ≤ 2^d * (2^d * 2^d) := Nat.mul_le_mul_left _ (by unfold D; nlinarith)
      _ = 2^(d+d+d) := by rw [pow_add, pow_add, mul_assoc]
      _ ≤ 2^a := Nat.pow_le_pow_right (by decide) triple
  obtain ⟨r, rt, rb, ra⟩ := find_large hc
    (fun t ht => pr t (mem_filter.mp ht).1) rest gap (by unfold D; omega)
  obtain ⟨rs, rd⟩ := mem_filter.mp rt
  have ne : p ≠ r := fun e => rd (e ▸ pd)
  refine ⟨p, ps, r, rs, lt_min pb rb, ?_, ne, ?_⟩
  · exact ((Nat.coprime_primes (pr p ps) (pr r rs)).mpr ne).mul_dvd_of_dvd_of_dvd
      (pd.trans dvd) ra
  · exact different_order odd.1 oa (pr p ps) (pr r rs)
      (hs p ps).2 (hs r rs).2 pd ra rd

lemma sigma_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (co : x.Coprime y) :
    (∏ p ∈ (x*y).primeFactors, (1 + p^(x*y).factorization p)) =
      (∏ p ∈ x.primeFactors, (1+p^x.factorization p)) *
      (∏ p ∈ y.primeFactors, (1+p^y.factorization p)) := by
  rw [Nat.primeFactors_mul hx hy, prod_union co.disjoint_primeFactors]
  congr 1
  · refine prod_congr rfl fun p hp => ?_
    have nd : ¬p ∣ y := fun d => disjoint_left.mp co.disjoint_primeFactors hp
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,d,hy⟩)
    rw [Nat.factorization_mul hx hy, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd nd, add_zero]
  · refine prod_congr rfl fun p hp => ?_
    have nd : ¬p ∣ x := fun d => disjoint_left.mp co.symm.disjoint_primeFactors hp
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,d,hx⟩)
    rw [Nat.factorization_mul hx hy, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd nd, zero_add]

lemma sigma_core {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) =
      (2^a+1) * (∏ p ∈ c.primeFactors, (1+p^c.factorization p)) := by
  have cop : Nat.Coprime 2 c := (Nat.coprime_two_right.mpr hc).symm
  rw [sigma_mul (by positivity) hc.pos.ne' (cop.pow_left a),
    Nat.primeFactors_prime_pow ha.ne' Nat.prime_two, prod_singleton,
    Nat.factorization_pow_self Nat.prime_two, add_comm 1]

/-- At the specified cutoff the cardinality condition on the quotient
is automatic. Reconstruct the unitary perfect integer and identify its
simple odd prime divisors. -/
lemma quotient_size {a c Q : ℕ} (ha : 5 ≤ a) (hc : Odd c)
    (power : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (sq : Squarefree Q) (cop : Q.Coprime (2^a*c))
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ Q.primeFactors, (1+p)) = 2*(2^a*c) * ∏ p ∈ Q.primeFactors, p) :
    4 ≤ Q.primeFactors.card := by
  let b := 2^a*c
  have cn := hc.pos.ne'
  have bn : b ≠ 0 := by unfold b; positivity
  have qn := sq.ne_zero
  have nn := mul_ne_zero bn qn
  have h2 : 2 ∣ b := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a≠0)) c
  have q2 : ¬2 ∣ Q := fun d =>
    (Nat.prime_two.coprime_iff_not_dvd.mp (cop.of_dvd_left d)) h2
  have c2 : ¬2 ∣ c := Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_two_right.mpr hc).symm
  have n2 : (b*Q).factorization 2 = a := by
    rw [Nat.factorization_mul bn qn, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd q2]
    unfold b
    rw [Nat.factorization_mul (by positivity) cn, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd c2, Nat.factorization_pow_self Nat.prime_two]
    omega
  have perf : Erdos1052.IsUnitaryPerfect (b*Q) := by
    have eq := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_sum_proper_add nn
    rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod nn, sigma_mul bn qn cop.symm] at eq
    have e : (∏ p ∈ Q.primeFactors, (1+p^Q.factorization p)) =
        ∏ p ∈ Q.primeFactors, (1+p) := by
      refine prod_congr rfl fun p hp => ?_
      obtain ⟨pr, d, _⟩ := Nat.mem_primeFactors.mp hp
      rw [Nat.factorization_eq_one_of_squarefree sq pr d, pow_one]
    rw [e] at eq
    rw [Nat.prod_primeFactors_of_squarefree sq, mul_assoc] at bal
    change (∏ p ∈ b.primeFactors, (1+p^b.factorization p)) *
      (∏ p ∈ Q.primeFactors, (1+p)) = 2*(b*Q) at bal
    rw [bal] at eq
    exact ⟨by omega, Nat.pos_of_ne_zero nn⟩
  apply (OMA.R_Erdos1052_erdos_1052_R2.many_simple_primes perf (by omega)).trans
  apply card_le_card
  intro p hp
  obtain ⟨mem, ne, val⟩ := mem_filter.mp hp
  rw [Nat.primeFactors_mul bn qn] at mem
  rcases mem_union.mp mem with h | h
  · unfold b at h
    rw [Nat.primeFactors_mul (by positivity) cn,
      Nat.primeFactors_prime_pow (by omega : a≠0) Nat.prime_two] at h
    have pc := (mem_union.mp h).resolve_left (by simpa using ne)
    have := power p pc
    rw [Nat.factorization_mul bn qn, Finsupp.add_apply] at val
    unfold b at val
    rw [Nat.factorization_mul (by positivity) cn, Finsupp.add_apply] at val
    omega
  · exact h

theorem seed_test (W : ℕ →* ℕ) (two : W 2 = 2)
    (step : ∀ p : ℕ, p.Prime → 2 < p → W p = p * W (1+p))
    {a c : ℕ} (ha : 5 ≤ a) (hc : Odd c)
    (power : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) :
    let b := 2^a*c
    let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
    let N := W (2^a+1) * W (∏ p ∈ c.primeFactors, (1+p^c.factorization p))
    let M := 2^(a+1) * W c
    (∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Icc 3 u ∧
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
      u * (∏ p ∈ S, (1+p)) = 2*b * (∏ p ∈ S, p)) ↔
      M ∣ N ∧ Squarefree (N/M) ∧ (N/M).Coprime (2*c) := by
  intro b u N M
  have up : 0 < u := prod_pos (fun _ _ => by omega)
  have bp : 0 < b := Nat.mul_pos (by positivity) hc.pos
  have ev : 2 ∣ b := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a≠0)) c
  have numer : W u = N := by
    unfold u b N
    rw [sigma_core (by omega) hc, map_mul]
  have denom : W (2*b) = M := by
    unfold b M
    rw [map_mul, map_mul, map_pow, two, pow_succ]
    ring
  rw [quotient_test W two step (m:=4) up bp ev, numer, denom]
  let Q := N/M
  have cop : Q.Coprime b ↔ Q.Coprime (2*c) := by
    unfold b
    rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
    exact and_congr_left' (Nat.coprime_pow_right_iff (by omega : 0 < a) Q 2)
  constructor
  · rintro ⟨d,s,t,_⟩
    exact ⟨d,s,cop.mp t⟩
  rintro ⟨d,s,t⟩
  have qb := cop.mpr t
  refine ⟨d,s,qb, quotient_size ha hc power s qb ?_⟩
  have pr : ∀ p ∈ Q.primeFactors, p.Prime ∧ 2 < p := by
    intro p hp
    obtain ⟨pp, dv, _⟩ := Nat.mem_primeFactors.mp hp
    have nd := pp.coprime_iff_not_dvd.mp (qb.of_dvd_left dv)
    have ne : p ≠ 2 := fun e => nd (e.symm ▸ ev)
    exact ⟨pp, by have := pp.two_le; omega⟩
  apply (balance_iff W two step up.ne' (by positivity : 2*b ≠ 0) pr).mpr
  rw [numer, denom, Nat.prod_primeFactors_of_squarefree s]
  exact (Nat.mul_div_cancel' d).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e835e266fc82ada5bcbdbb93bc94d1196a792aba/proofs/Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H1.R1.H2.R3.H1.lean (via LTS Wiki)
-- Credit: @TnzGit
lemma input1 : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R3.H1 := by
  intro p e
  constructor
  · intro h
    obtain ⟨h2, hm⟩ := h
    obtain ⟨m, rfl⟩ := (odd_iff_exists_bit1 (α := ℕ)).2 hm
    rw [Nat.pow_add, Nat.pow_mul, Nat.pow_one]
    have hsq : p ^ 2 % 3 = 1 := by
      rw [Nat.pow_mod, h2]
    have hpow : (p ^ 2) ^ m % 3 = 1 := by
      rw [Nat.pow_mod, hsq, Nat.one_pow]
    have hsum : (1 + (p ^ 2) ^ m * p) % 3 = 0 := by
      rw [Nat.add_mod, Nat.mul_mod, hpow, h2]
    exact Nat.dvd_of_mod_eq_zero hsum
  · intro h
    rcases h with (h1 | ⟨h2, he⟩)
    · have hmod : (1 + p ^ e) % 3 = 2 := by
        rw [Nat.add_mod, Nat.pow_mod, h1, Nat.one_pow]
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
    · obtain ⟨m, rfl⟩ := (even_iff_exists_two_mul (α := ℕ)).1 he
      rw [Nat.pow_mul]
      have hsq : p ^ 2 % 3 = 1 := by
        rw [Nat.pow_mod, h2]
      have hmod : (1 + (p ^ 2) ^ m) % 3 = 2 := by
        rw [Nat.add_mod, Nat.pow_mod, hsq, Nat.one_pow]
      rw [Nat.dvd_iff_mod_eq_zero]
      omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e835e266fc82ada5bcbdbb93bc94d1196a792aba/proofs/Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H1.R1.H2.R3.H2.lean (via LTS Wiki)
lemma input2 : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R3.H2 := by
  intro P e
  have hne : ∀ p ∈ P, 1 + p ^ e p ≠ 0 := fun p _ => by omega
  have hfact : (∏ p ∈ P, (1 + p ^ e p)).factorization 3 =
      ∑ p ∈ P, (1 + p ^ e p).factorization 3 := by
    rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  rw [hfact]
  calc (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card
      = ∑ _p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 1 := by simp
    _ ≤ ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p).factorization 3 := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨_, hp3, hodd⟩ := Finset.mem_filter.mp hp
        obtain ⟨k, hk⟩ := hodd
        have hsq : p ^ 2 % 3 = 1 := by rw [sq, Nat.mul_mod, hp3]
        have hpow_mod : p ^ e p % 3 = 2 := by
          rw [hk, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, pow_one, hp3]
          decide
        have hdvd3 : 3 ∣ 1 + p ^ e p := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
        have hpos : 0 < (1 + p ^ e p).factorization 3 :=
          (by decide : Nat.Prime 3).factorization_pos_of_dvd (by omega) hdvd3
        omega
    _ ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 3 :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

lemma input3 : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R3.H3 := by
  intro n hn
  let a := n.factorization 2
  have ha : 1 ≤ a := by
    by_contra! h
    have d : 2 ∣ n := by
      rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn
        (show a < 5 by omega) with rfl | rfl | rfl <;> decide
    exact h.not_ge (Nat.prime_two.factorization_pos_of_dvd hn.2.ne' d)
  refine ⟨ha, ?_⟩
  have mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact Nat.ne_of_gt ha
  have dv : 2^a+1 ∣ 2*n := by
    rw [← (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2,
      OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne', add_comm (2^a)]
    exact dvd_prod_of_mem (fun p => 1+p^n.factorization p) mem
  have odd : Odd (2^a+1) := (even_two.pow_of_ne_zero (by omega : a≠0)).add_one
  have eq : 2^(a+1) * (n / 2^a) = 2*n := by
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)]
  rw [← eq] at dv
  exact ((Nat.coprime_two_right.mpr odd).pow_right _).dvd_of_dvd_mul_left dv

/-- Every odd factor missed by the 3-coordinate of the expansion is 1 mod 3. -/
lemma missing_three (W : ℕ →* ℕ)
    (step : ∀ p : ℕ, p.Prime → 2 < p → W p = p * W (1+p))
    (n : ℕ) (odd : Odd n) (no : ¬3 ∣ W n) : n % 3 = 1 := by
  induction n using induction_on_primes with
  | zero => exact (by have := odd.pos; omega)
  | one => decide
  | prime_mul p a pp ih =>
    obtain ⟨op,oa⟩ := Nat.odd_mul.mp odd
    have low : 2 < p := by have := pp.two_le; obtain ⟨k,hk⟩ := op; omega
    rw [map_mul, step p pp low] at no
    have np : ¬3 ∣ p := fun d => no (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _)
    have ns : ¬3 ∣ 1+p := fun d =>
      no (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        ((show 3 ∣ W 3 by rw [step 3 Nat.prime_three (by decide)]; exact dvd_mul_right _ _).trans
          (map_dvd W d)) _) _)
    have na : ¬3 ∣ W a := fun d => no (dvd_mul_of_dvd_right d _)
    rw [Nat.mul_mod, ih oa na, show p%3=1 by omega]

/-- Every marked odd prime in the ancestor's squarefree-divisor argument
contributes a factor 3 to the expansion, including those marked via mod 8. -/
lemma marked_three (W : ℕ →* ℕ)
    (step : ∀ p : ℕ, p.Prime → 2 < p → W p = p * W (1+p))
    {p : ℕ} (pr : p.Prime) (ne : p ≠ 2) (mark : p%3 ≠ 1 ∨ p%8 = 3) :
    3 ∣ W p := by
  by_contra no
  have one := missing_three W step p (pr.odd_of_ne_two ne) no
  have eight := mark.resolve_left (not_not.mpr one)
  let t := (1+p)/4
  have odd : Odd t := by rw [Nat.odd_iff]; unfold t; omega
  have dvd : t ∣ 1+p := ⟨4, by unfold t; omega⟩
  have nt : ¬3 ∣ W t := by
    intro h
    apply no
    rw [step p pr (by have := pr.two_le; omega)]
    exact dvd_mul_of_dvd_right (h.trans (map_dvd W dvd)) _
  have := missing_three W step t odd nt
  unfold t at this
  omega

/-- Count marked prime factors with multiplicity. -/
theorem marks_le_three (W : ℕ →* ℕ) (two : W 2 = 2)
    (step : ∀ p : ℕ, p.Prime → 2 < p → W p = p * W (1+p))
    {n : ℕ} (hn : n ≠ 0) :
    (n.primeFactorsList.filter
      (fun p => decide (p ≠ 2 ∧ (p%3 ≠ 1 ∨ p%8 = 3)))).length ≤ (W n).factorization 3 := by
  obtain ⟨J,_,inv⟩ := inverse_formula W two step
  let mark := fun p : ℕ => decide (p ≠ 2 ∧ (p%3 ≠ 1 ∨ p%8 = 3))
  change (n.primeFactorsList.filter mark).length ≤ _
  induction n using Nat.recOnMul with
  | zero => contradiction
  | one => simp
  | prime p pp =>
    rw [Nat.primeFactorsList_prime pp]
    by_cases h : mark p = true
    · obtain ⟨ne, m⟩ := of_decide_eq_true h
      rw [List.filter_cons_of_pos h, List.filter_nil, List.length_cons, List.length_nil]
      exact Nat.prime_three.factorization_pos_of_dvd (inv p hn).1 (marked_three W step pp ne m)
    · simp [h]
  | mul x y ih jh =>
    have hx := left_ne_zero_of_mul hn
    have hy := right_ne_zero_of_mul hn
    rw [map_mul, Nat.factorization_mul (inv x hx).1 (inv y hy).1, Finsupp.add_apply,
      ((Nat.perm_primeFactorsList_mul hx hy).filter mark).length_eq,
      List.filter_append, List.length_append]
    exact Nat.add_le_add (ih hx) (jh hy)

/-- Specialize the ancestor's budget to the auxiliary balance S = {3},
c = (2^a+1)/3. This isolates the seed itself, independently of any
perfectness equation. -/
theorem threes_in_seed (W : ℕ →* ℕ) (two : W 2 = 2)
    (step : ∀ p : ℕ, p.Prime → 2 < p → W p = p * W (1+p))
    {a : ℕ} (oa : Odd a) : 2^a.primeFactors.card ≤ (W (2^a+1)).factorization 3 := by
  have hd : 3 ∣ 2^a+1 := by
    rw [add_comm]
    exact (input1 2 a).1 ⟨by decide,oa⟩
  obtain ⟨z,hz⟩ := hd
  have odd : Odd (2^a+1) := (even_two.pow_of_ne_zero oa.pos.ne').add_one
  have oz := (Nat.odd_mul.mp (hz ▸ odd : Odd (3*z))).2
  have bal : ((2^a+1)*2^(a-1))*(∏ p ∈ ({3} : Finset ℕ), (1+p)) =
      (2*(2^a*z))*(∏ p ∈ ({3} : Finset ℕ), p) := by
    rw [prod_singleton,prod_singleton,hz]
    have e : 2^a = 2^(a-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel oa.pos]
    rw [e]
    ring
  have bound := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1.squarefree_divisor_budget
    oa oz (by simp [Nat.prime_three]) (dvd_mul_right _ _) bal
  apply bound.trans
  rw [hz, map_mul, Nat.factorization_mul]
  · rw [Finsupp.add_apply]
    have h3 : 3 ∣ W 3 := by
      rw [step 3 Nat.prime_three (by decide)]
      exact dvd_mul_right _ _
    obtain ⟨J,_,inv⟩ := inverse_formula W two step
    exact Nat.add_le_add (Nat.prime_three.factorization_pos_of_dvd (inv 3 (by decide)).1 h3)
      (marks_le_three W two step oz.pos.ne')
  · obtain ⟨J,_,inv⟩ := inverse_formula W two step
    exact (inv 3 (by decide)).1
  · obtain ⟨J,_,inv⟩ := inverse_formula W two step
    exact (inv z oz.pos.ne').1

/-- A necessary condition on the core alone. Every factor of 3 spent
in expanding the core divisor sum is unavailable to the exponent.
The simple part can supply at most one extra 3, and none when 3 divides c. -/
theorem core_capacity (W : ℕ →* ℕ) (two : W 2 = 2)
    (step : ∀ p : ℕ, p.Prime → 2 < p → W p = p * W (1+p))
    {a c : ℕ} (oa : Odd a) (hc : Odd c) :
    let C := W (∏ p ∈ c.primeFactors, (1+p^c.factorization p))
    let N := W (2^a+1) * C
    let M := 2^(a+1) * W c
    M ∣ N ∧ Squarefree (N/M) ∧ (N/M).Coprime (2*c) →
    2^a.primeFactors.card + C.factorization 3 ≤
      (W c).factorization 3 + if 3 ∣ c then 0 else 1 := by
  intro C N M test
  obtain ⟨div,sq,cop⟩ := test
  obtain ⟨J,_,inv⟩ := inverse_formula W two step
  have cn := (inv c hc.pos.ne').1
  have mn : M ≠ 0 := mul_ne_zero (by positivity) cn
  have yn : C ≠ 0 := (inv _ (prod_ne_zero_iff.mpr (fun _ _ => by omega))).1
  have lim : (N/M).factorization 3 ≤ if 3 ∣ c then 0 else 1 := by
    split_ifs with d
    · have nd : ¬3 ∣ N/M := fun h =>
        Nat.prime_three.coprime_iff_not_dvd.mp (cop.of_dvd_left h) (dvd_mul_of_dvd_right d 2)
      exact (Nat.factorization_eq_zero_of_not_dvd nd).le
    · exact sq.natFactorization_le_one 3
  have zero : (2^(a+1) : ℕ).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h =>
      (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h))
  have eq := congrArg (fun x : ℕ => x.factorization 3) (Nat.mul_div_cancel' div)
  rw [Nat.factorization_mul mn sq.ne_zero, Finsupp.add_apply] at eq
  have left : M.factorization 3 = (W c).factorization 3 := by
    unfold M
    rw [Nat.factorization_mul (by positivity) cn, Finsupp.add_apply, zero, zero_add]
  have right : N.factorization 3 = (W (2^a+1)).factorization 3 + C.factorization 3 := by
    unfold N
    rw [Nat.factorization_mul (inv _ (by positivity)).1 yn, Finsupp.add_apply]
  rw [left,right] at eq
  exact (Nat.add_le_add_right (threes_in_seed W two step oa) _).trans
    (eq.ge.trans (Nat.add_le_add le_rfl lim))

/-- The factor 23² in a core supplies two threes but spends four.
A cofactor whose expansion has at most two threes cannot repair the
deficit, even allowing a simple 3. -/
theorem exclude_23_square (W : ℕ →* ℕ) (two : W 2 = 2)
    (step : ∀ p : ℕ, p.Prime → 2 < p → W p = p * W (1+p))
    {a d : ℕ} (oa : Odd a) (ha : 1 < a) (hd : Odd d)
    (nd : ¬23 ∣ d) (low : (W d).factorization 3 ≤ 2) :
    let c := 23^2*d
    let C := W (∏ p ∈ c.primeFactors, (1+p^c.factorization p))
    let N := W (2^a+1) * C
    let M := 2^(a+1) * W c
    ¬ (M ∣ N ∧ Squarefree (N/M) ∧ (N/M).Coprime (2*c)) := by
  intro c C N M test
  obtain ⟨J,_,inv⟩ := inverse_formula W two step
  have p23 : Nat.Prime 23 := by decide
  have w3 : W 3 = 12 := by
    rw [step 3 Nat.prime_three (by decide), show 1+3 = 2*2 by decide, map_mul, two]
  have w23 : W 23 = 2208 := by
    rw [step 23 p23 (by decide), show 1+23 = 2^3*3 by decide,
      map_mul, map_pow, two, w3]
    norm_num
  have w5 : W 5 = 120 := by
    rw [step 5 (by decide) (by decide), show 1+5 = 2*3 by decide, map_mul, two, w3]
  have w53 : W 53 = 183168 := by
    rw [step 53 (by decide) (by decide), show 1+53 = 2*3^3 by decide,
      map_mul, map_pow, two, w3]
    norm_num
  have w530 : W (1+23^2) = 43960320 := by
    rw [show 1+23^2 = 2*5*53 by decide, map_mul, map_mul, two, w5, w53]
  have high : 4 ≤ C.factorization 3 := by
    have nz : C ≠ 0 := (inv _ (prod_ne_zero_iff.mpr (fun _ _ => by omega))).1
    apply (Nat.prime_three.pow_dvd_iff_le_factorization nz).mp
    unfold C c
    rw [sigma_mul (by decide) hd.pos.ne' ((p23.coprime_iff_not_dvd.mpr nd).pow_left 2),
      Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) p23, prod_singleton,
      Nat.factorization_pow_self p23, map_mul, w530]
    exact dvd_mul_of_dvd_left (by decide : 3^4 ∣ 43960320) _
  have small : (W c).factorization 3 ≤ 4 := by
    have lim : (2208^2 : ℕ).factorization 3 ≤ 2 := by
      by_contra! h
      exact (by decide : ¬3^3 ∣ 2208^2)
        ((Nat.prime_three.pow_dvd_iff_le_factorization (by decide : (2208:ℕ)^2≠0)).mpr h)
    unfold c
    rw [map_mul, map_pow, w23, Nat.factorization_mul (by decide) (inv _ hd.pos.ne').1,
      Finsupp.add_apply]
    exact Nat.add_le_add lim low
  have cap : 2^a.primeFactors.card + C.factorization 3 ≤
      (W c).factorization 3 + if 3 ∣ c then 0 else 1 :=
    core_capacity W two step oa (show Odd c from (by decide : Odd (23^2:ℕ)).mul hd) test
  have lo : 2 ≤ 2^a.primeFactors.card :=
    Nat.le_self_pow (card_pos.mpr (Nat.nonempty_primeFactors.mpr ha)).ne' _
  split_ifs at cap <;> omega

/-- In particular, arbitrarily many powers of 7 and 13 are allowed
beside 23² in this exclusion. -/
theorem no_23_7_13 {a i j : ℕ} (oa : Odd a) (ha : 5 ≤ a) :
    let c := 23^2*(7^i*13^j)
    let b := 2^a*c
    let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
    ¬ ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
      u * (∏ p ∈ S, (1+p)) = 2*b * (∏ p ∈ S, p) := by
  intro c b u
  rintro ⟨S,pr,bal⟩
  obtain ⟨W,two,step⟩ := exists_expansion
  have w7 : W 7 = 56 := by
    rw [step 7 (by decide) (by decide), show 1+7 = 2^3 by decide, map_pow, two]
    norm_num
  have w13 : W 13 = 1456 := by
    rw [step 13 (by decide) (by decide), show 1+13 = 2*7 by decide, map_mul, two,w7]
  have nd : ¬23 ∣ 7^i*13^j := by
    have pp : Nat.Prime 23 := by decide
    rw [pp.dvd_mul]
    exact not_or.mpr ⟨fun h => (by decide : ¬23 ∣ 7) (pp.dvd_of_dvd_pow h),
      fun h => (by decide : ¬23 ∣ 13) (pp.dvd_of_dvd_pow h)⟩
  have small : (W (7^i*13^j)).factorization 3 ≤ 2 := by
    rw [map_mul,map_pow,map_pow,w7,w13,Nat.factorization_eq_zero_of_not_dvd]
    · decide
    · rw [Nat.prime_three.dvd_mul]
      exact not_or.mpr ⟨fun h => (by decide : ¬3 ∣ 56) (Nat.prime_three.dvd_of_dvd_pow h),
        fun h => (by decide : ¬3 ∣ 1456) (Nat.prime_three.dvd_of_dvd_pow h)⟩
  have hd : Odd (7^i*13^j) := ((by decide : Odd (7:ℕ)).pow).mul
    ((by decide : Odd (13:ℕ)).pow)
  have hc : Odd c := (by decide : Odd (23^2:ℕ)).mul hd
  have hp : ∀ p ∈ S, p.Prime ∧ 2 < p := by
    intro p h
    obtain ⟨pp,off⟩ := pr p h
    have ne : p ≠ 2 := fun e => off (e.symm ▸
      (show 2 ∣ b from dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a≠0)) c))
    exact ⟨pp,by have := pp.two_le; omega⟩
  have up : 0 < u := prod_pos fun _ _ => by omega
  have bp : 0 < b := Nat.mul_pos (by positivity) hc.pos
  have ev : 2 ∣ b := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a≠0)) c
  have sub := OMA.R_Erdos1052_erdos_1052_R2.support_bound up
    (fun p h => ⟨(hp p h).1,(hp p h).2.ne'⟩) bal
  have got := (quotient_test W two step (m:=0) up bp ev).mp
    ⟨S, Nat.zero_le _, sub, pr, bal⟩
  apply exclude_23_square W two step oa (by omega) hd nd small
  have num : W u = W (2^a+1)*W (∏ p ∈ c.primeFactors, (1+p^c.factorization p)) := by
    unfold u b
    rw [sigma_core (by omega) hc,map_mul]
  have den : W (2*b) = 2^(a+1)*W c := by
    unfold b
    rw [map_mul,map_mul,map_pow,two,pow_succ]
    ring
  rw [← num, ← den]
  exact ⟨got.1, got.2.1, got.2.2.1.of_dvd_right
    (mul_dvd_mul_right (dvd_pow_self 2 (by omega : a≠0)) c)⟩

/-- The nonprime powers of a single odd prime. -/
def H1 : Prop :=
  ∀ W : ℕ →* ℕ, W 2 = 2 →
    (∀ p : ℕ, p.Prime → 2 < p → W p = p * W (1+p)) →
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    let C := W (∏ p ∈ c.primeFactors, (1+p^c.factorization p))
    {a : ℕ | 5 ≤ a ∧ Odd a ∧ ¬a.Prime ∧ a.primeFactors.card = 1 ∧
      2^a.primeFactors.card + C.factorization 3 ≤
        (W c).factorization 3 + (if 3 ∣ c then 0 else 1) ∧
      let N := W (2^a+1) * C
      let M := 2^(a+1) * W c
      M ∣ N ∧ Squarefree (N/M) ∧ (N/M).Coprime (2*c)}.Finite

/-- Odd exponents with at least two distinct prime factors. -/
def H2 : Prop :=
  ∀ W : ℕ →* ℕ, W 2 = 2 →
    (∀ p : ℕ, p.Prime → 2 < p → W p = p * W (1+p)) →
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    let C := W (∏ p ∈ c.primeFactors, (1+p^c.factorization p))
    {a : ℕ | 5 ≤ a ∧ Odd a ∧ 2 ≤ a.primeFactors.card ∧
      2^a.primeFactors.card + C.factorization 3 ≤
        (W c).factorization 3 + (if 3 ∣ c then 0 else 1) ∧
      let N := W (2^a+1) * C
      let M := 2^(a+1) * W c
      M ∣ N ∧ Squarefree (N/M) ∧ (N/M).Coprime (2*c)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R3.H4 := by
  intro single mixed _ _ _ c hc power _
  obtain ⟨W,two,step⟩ := exists_expansion
  obtain ⟨L,hl⟩ := ((single W two step c hc power).union (mixed W two step c hc power)).bddAbove
  refine ⟨max 3 (2^L+1), ?_⟩
  intro a S b u ha size range pr bal am _ p r hp hr dvd ps rs _ diff
  have oa := Nat.odd_iff.mpr am
  by_cases qa : a.Prime
  · exact (prime_case oa qa hp hr (by have := (mem_Icc.mp (range ps)).1; omega)
      (by have := (mem_Icc.mp (range rs)).1; omega) dvd diff).trans (le_max_left _ _)
  have test := (seed_test W two step ha hc power).mp ⟨S, size, range, pr, bal⟩
  have cap := core_capacity W two step oa hc test
  have bound : a ≤ L := by
    apply hl
    have pos := card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega : 1 < a))
    by_cases h : a.primeFactors.card = 1
    · exact Or.inl ⟨ha, oa, qa, h, cap, test⟩
    · exact Or.inr ⟨ha, oa, by omega, cap, test⟩
  have lim := Nat.le_of_dvd (by positivity : 0 < 2^a+1) ((dvd_mul_right p r).trans dvd)
  exact (min_le_left p r).trans (lim.trans
    ((Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0 < 2) bound) 1).trans
      (le_max_right _ _)))

/-- The order bound at fixed core implies finiteness of *all* the odd
composite exponents that pass the arithmetic test. The core bound on
the number of threes makes the parameter m uniform. -/
theorem finite_composites
    (old : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R3.H4)
    (W : ℕ →* ℕ) (two : W 2 = 2)
    (step : ∀ p : ℕ, p.Prime → 2 < p → W p = p * W (1+p))
    (c : ℕ) (hc : Odd c) (power : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) :
    let C := W (∏ p ∈ c.primeFactors, (1+p^c.factorization p))
    {a : ℕ | 5 ≤ a ∧ Odd a ∧ ¬a.Prime ∧
      let N := W (2^a+1) * C
      let M := 2^(a+1) * W c
      M ∣ N ∧ Squarefree (N/M) ∧ (N/M).Coprime (2*c)}.Finite := by
  intro C
  choose B hB using old input1 input2 input3 c hc power
  let K := (W c).factorization 3 + if 3 ∣ c then 0 else 1
  let L := (range (K+1)).sup B
  apply (Set.finite_Iic ((c + 2*L)^2)).subset
  intro a ha
  obtain ⟨low, oa, comp, test⟩ := ha
  obtain ⟨S, sz, domain, pp, eq⟩ := (seed_test W two step low hc power).mpr test
  let b := 2^a*c
  let u := ∏ t ∈ b.primeFactors, (1+t^b.factorization t)
  have dvd : 2^a+1 ∣ u := by
    unfold u b
    rw [sigma_core (by omega) hc]
    exact dvd_mul_right _ _
  have ps : ∀ p ∈ S, p.Prime ∧ 3 ≤ p :=
    fun p h => ⟨(pp p h).1,(mem_Icc.mp (domain h)).1⟩
  have cap : 2^a.primeFactors.card ≤ K :=
    (Nat.le_add_right _ _).trans (core_capacity W two step oa hc test)
  have mem : a.primeFactors.card ∈ range (K+1) :=
    mem_range.mpr (by have := Nat.lt_two_pow_self (n:=a.primeFactors.card); omega)
  have bound : B a.primeFactors.card ≤ L := Finset.le_sup mem
  have seed : 2^a+1 ∣ c * ∏ p ∈ S, p := by
    have d := dvd_mul_of_dvd_left dvd (∏ p ∈ S, (1+p))
    change u * (∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S, p) at eq
    rw [eq, show 2*(2^a*c)*(∏ p ∈ S, p) = 2^(a+1)*(c*∏ p ∈ S, p) by ring] at d
    have odd : Odd (2^a+1) := (even_two.pow_of_ne_zero (by omega : a≠0)).add_one
    exact ((Nat.coprime_two_right.mpr odd).pow_right _).dvd_of_dvd_mul_left d
  change a ≤ (c + 2*L)^2
  by_contra! big
  obtain ⟨p,hp,r,hr,large,hit,ne,diff⟩ := two_large_primes hc.pos
    (Nat.lt_two_pow_self (n:=c)).le low oa comp
    (fun p h => ⟨(ps p h).1, by have := (ps p h).2; omega⟩) seed big
  exact large.not_ge ((hB _ a S low sz domain pp eq (Nat.odd_iff.mp oa) rfl
    p r (ps p hp).1 (ps r hr).1 hit hp hr ne diff).trans bound)

theorem converse
    (old : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R3.H4) :
    H1 ∧ H2 := by
  constructor
  · intro W two step c hc power
    apply (finite_composites old W two step c hc power).subset
    rintro a ⟨lo,oa,comp,_,_,test⟩
    exact ⟨lo,oa,comp,test⟩
  · intro W two step c hc power
    apply (finite_composites old W two step c hc power).subset
    rintro a ⟨lo,oa,many,_,test⟩
    refine ⟨lo,oa,?_,test⟩
    intro pr
    rw [pr.primeFactors,card_singleton] at many
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R3_H4_R1
