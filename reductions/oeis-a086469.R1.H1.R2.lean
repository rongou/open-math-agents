import OMAReductions.R_oeis_a086469_R1

/-!
# Murthy's signature sum with a singly occurring least prime

Adjoining a smaller prime p raises every old signature by one copy of the
exponent 1. The minimum of a signature containing 1 must use p, and removing
p recovers its cofactor's minimum. Signatures without 1 retain their old
minima. Thus the cofactor determines p through an exact divisibility test.

Exactly three primes are excluded by the two-prime cofactor formula.
The ordinary geometric bounds leave a short list of prime choices.
A congruence handles the least primes 2 and 3. For 2 and 5, a finite divisibility
test handles the small exponents, and a few of the largest signature minima
already exceed twice the integer for the remaining exponents.

If the cofactor's least prime has maximal exponent, it divides every
nontrivial signature minimum. The perfect equation then forces the first
two primes to be 2 and 3. The hypotheses retain this case and the case
where some cofactor exponent exceeds its least prime's exponent.
-/

namespace OMA.R_oeis_a086469_R1_H1_R2
open OMA.S_oeis_a086469 Finset
open scoped Classical

set_option maxHeartbeats 1500000 in
private theorem supportingFacts :
    (∀ {n : ℕ}, 1 < n → n.factorization n.minFac = 1 →
      (∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u ≠ v ∧ u*u ∣ n ∧ v*v ∣ n) →
      n.primeFactors.card = 3 → psigma n ≠ 2*n) ∧
    (∀ {p m : ℕ}, m ≠ 0 → p.Prime → (∀ q ∈ m.primeFactors, p < q) →
      psigma (p*m) = 2*(p*m) → psigma m < 2*m ∧
      p*(2*m-psigma m) =
        ∑ s ∈ (m.divisors.image primeSignature).filter (fun s => 1 ∉ s),
          sInf {d : ℕ | d ∈ m.divisors ∧ primeSignature d = s}) ∧
    (∀ {p m : ℕ}, 1 < m → p.Prime → (∀ q ∈ m.primeFactors, p < q) →
      (∀ q : ℕ, q.Prime → q ∣ m → m.factorization q ≤ m.factorization m.minFac) →
      psigma (p*m) = 2*(p*m) → p = 2 ∧ m.minFac = 3) := by
  -- Signature minima after adjoining a smaller prime
  let signatures (n : ℕ) := n.divisors.image primeSignature

  let rep (n : ℕ) (s : Multiset ℕ) :=
    sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}

  let noOneSum (n : ℕ) : ℕ :=
    ∑ s ∈ (signatures n).filter (fun s => 1 ∉ s), rep n s

  have splitDivisor {p m z : ℕ} (hm : m ≠ 0) (hp : p.Prime)
      (hz : z ∈ (p*m).divisors) : z ∈ m.divisors ∨ ∃ r ∈ m.divisors, z = p*r := by
    obtain ⟨u,r,hu,hr,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hz).1
    have hr' := Nat.mem_divisors.mpr ⟨hr,hm⟩
    rcases (Nat.dvd_prime hp).mp hu with rfl | rfl
    · simpa only [one_mul] using Or.inl hr'
    · exact Or.inr ⟨r,hr',rfl⟩

  have liftDivisor {p m r : ℕ} (hm : m ≠ 0) (hp : p.Prime)
      (hr : r ∈ m.divisors) : p*r ∈ (p*m).divisors :=
    Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left p (Nat.mem_divisors.mp hr).1,
      mul_ne_zero hp.ne_zero hm⟩

  have includeDivisor {p m r : ℕ} (hm : m ≠ 0) (hp : p.Prime)
      (hr : r ∈ m.divisors) : r ∈ (p*m).divisors :=
    Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hr).1.trans (dvd_mul_left m p),
      mul_ne_zero hp.ne_zero hm⟩

  have liftSignature {p m r : ℕ} (hm : m ≠ 0) (hp : p.Prime)
      (hl : ∀ q ∈ m.primeFactors, p < q) (hr : r ∈ m.divisors) :
      primeSignature (p*r) = 1 ::ₘ primeSignature r := by
    have hpr : ¬ p ∣ r := by
      intro h
      exact (lt_irrefl p) (hl _ (Nat.mem_primeFactors.mpr
        ⟨hp,h.trans (Nat.mem_divisors.mp hr).1,hm⟩))
    simpa only [pow_one] using
      Murthy.sig_primeLayer (e := 1) hp (Nat.pos_of_mem_divisors hr).ne' one_ne_zero hpr

  have swapOne {p m z : ℕ} (hm : m ≠ 0) (hp : p.Prime)
      (hl : ∀ q ∈ m.primeFactors, p < q) (hz : z ∈ m.divisors)
      (hone : 1 ∈ primeSignature z) :
      ∃ d ∈ (p*m).divisors, primeSignature d = primeSignature z ∧ d < z := by
    unfold primeSignature at hone
    obtain ⟨q,hq,hval⟩ := Multiset.mem_map.mp hone
    have hqz : q ∈ z.primeFactors := by simpa only [Nat.support_factorization,mem_val] using hq
    have hqp := Nat.prime_of_mem_primeFactors hqz
    have hqm := (Nat.dvd_of_mem_primeFactors hqz).trans (Nat.mem_divisors.mp hz).1
    obtain ⟨e,r,hqr,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      (Nat.pos_of_mem_divisors hz).ne' q hqp.ne_one
    have hr0 : r ≠ 0 := by
      intro h
      exact (Nat.pos_of_mem_divisors hz).ne' (by simp [he,h])
    have he1 : e = 1 := by
      rw [he,Nat.factorization_mul (pow_ne_zero e hqp.ne_zero) hr0,hqp.factorization_pow,
        Finsupp.add_apply,Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd hqr,
        add_zero] at hval
      exact hval
    rw [he1,pow_one] at he
    have hr := Nat.mem_divisors.mpr
      ⟨(show r ∣ z by rw [he]; exact dvd_mul_left _ _).trans (Nat.mem_divisors.mp hz).1,hm⟩
    refine ⟨p*r,liftDivisor hm hp hr,?_,?_⟩
    · rw [liftSignature hm hp hl hr,he]
      simpa only [pow_one] using (Murthy.sig_primeLayer (e := 1) hqp hr0 one_ne_zero hqr).symm
    · rw [he]
      exact Nat.mul_lt_mul_of_pos_right (hl _ (Nat.mem_primeFactors.mpr ⟨hqp,hqm,hm⟩))
        (Nat.pos_of_ne_zero hr0)

  have oneRepresentative {p m : ℕ} (hm : m ≠ 0) (hp : p.Prime)
      (hl : ∀ q ∈ m.primeFactors, p < q) {s : Multiset ℕ}
      (hs : s ∈ signatures (p*m)) (hone : 1 ∈ s) :
      ∃ r ∈ m.divisors, rep (p*m) s = p*r := by
    obtain ⟨hz,hsg⟩ := Murthy.rep_mem hs
    rcases splitDivisor hm hp hz with hz' | h
    · have hone' : 1 ∈ primeSignature (rep (p*m) s) := by
        rw [show primeSignature (rep (p*m) s) = s from hsg]
        exact hone
      obtain ⟨d,hd,hds,hlt⟩ := swapOne hm hp hl hz' hone'
      have hmin := Murthy.rep_le hd
      change rep (p*m) (primeSignature d) ≤ d at hmin
      rw [hds,show primeSignature (rep (p*m) s) = s from hsg] at hmin
      exact (not_lt_of_ge hmin hlt).elim
    · exact h

  have signatureSplit {p m : ℕ} (hm : m ≠ 0) (hp : p.Prime)
      (hl : ∀ q ∈ m.primeFactors, p < q) :
      signatures (p*m) =
        (signatures m).filter (fun s => 1 ∉ s) ∪ (signatures m).image (Multiset.cons 1) := by
    ext s
    constructor
    · intro hs
      obtain ⟨hz,hsg⟩ := Murthy.rep_mem hs
      by_cases hone : 1 ∈ s
      · obtain ⟨r,hr,he⟩ := oneRepresentative hm hp hl hs hone
        change primeSignature (rep (p*m) s) = s at hsg
        rw [he,liftSignature hm hp hl hr] at hsg
        exact mem_union_right _ (mem_image.mpr ⟨_,mem_image_of_mem _ hr,hsg⟩)
      · rcases splitDivisor hm hp hz with hz' | ⟨r,hr,he⟩
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_image.mpr ⟨_,hz',hsg⟩,hone⟩)
        · rw [he,liftSignature hm hp hl hr] at hsg
          exact (hone (hsg ▸ Multiset.mem_cons_self _ _)).elim
    · intro hs
      rcases mem_union.mp hs with hs | hs
      · obtain ⟨r,hr,rfl⟩ := mem_image.mp (mem_filter.mp hs).1
        exact mem_image_of_mem _ (includeDivisor hm hp hr)
      · obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
        obtain ⟨r,hr,rfl⟩ := mem_image.mp ht
        exact mem_image.mpr ⟨_,liftDivisor hm hp hr,liftSignature hm hp hl hr⟩

  have repWithoutOne {p m : ℕ} (hm : m ≠ 0) (hp : p.Prime)
      (hl : ∀ q ∈ m.primeFactors, p < q) {s : Multiset ℕ}
      (hs : s ∈ signatures m) (hone : 1 ∉ s) : rep (p*m) s = rep m s := by
    obtain ⟨hd,hds⟩ := Murthy.rep_mem hs
    have hd' := includeDivisor hm hp hd
    have hs' : s ∈ signatures (p*m) := mem_image.mpr ⟨_,hd',hds⟩
    obtain ⟨hz,hzs⟩ := Murthy.rep_mem hs'
    apply le_antisymm
    · simpa only [hds] using Murthy.rep_le hd'
    · rcases splitDivisor hm hp hz with hz' | ⟨r,hr,he⟩
      · simpa only [hzs] using Murthy.rep_le hz'
      · rw [he,liftSignature hm hp hl hr] at hzs
        exact (hone (hzs ▸ Multiset.mem_cons_self _ _)).elim

  have repWithOne {p m : ℕ} (hm : m ≠ 0) (hp : p.Prime)
      (hl : ∀ q ∈ m.primeFactors, p < q) {s : Multiset ℕ}
      (hs : s ∈ signatures m) : rep (p*m) (1 ::ₘ s) = p * rep m s := by
    obtain ⟨hd,hds⟩ := Murthy.rep_mem hs
    have hd' := liftDivisor hm hp hd
    have hds' : primeSignature (p*rep m s) = 1 ::ₘ s := by
      rw [liftSignature hm hp hl hd,hds]
    have hs' : (1 ::ₘ s) ∈ signatures (p*m) := mem_image.mpr ⟨_,hd',hds'⟩
    apply le_antisymm
    · have h := Murthy.rep_le hd'
      change rep (p*m) (primeSignature (p*rep m s)) ≤ p*rep m s at h
      rwa [hds'] at h
    · obtain ⟨r,hr,he⟩ := oneRepresentative hm hp hl hs' (Multiset.mem_cons_self _ _)
      have hsg := (Murthy.rep_mem hs').2
      change primeSignature (rep (p*m) (1 ::ₘ s)) = 1 ::ₘ s at hsg
      rw [he,liftSignature hm hp hl hr,Multiset.cons_inj_right] at hsg
      rw [he]
      apply Nat.mul_le_mul_left
      simpa only [hsg] using Murthy.rep_le hr

  /- Adding a new least prime with exponent one partitions the signature sum. -/
  have adjoinLeastPrime {p m : ℕ} (hm : m ≠ 0) (hp : p.Prime)
      (hl : ∀ q ∈ m.primeFactors, p < q) :
      psigma (p*m) = noOneSum m + p * psigma m := by
    have hdis : Disjoint ((signatures m).filter (fun s => 1 ∉ s))
        ((signatures m).image (Multiset.cons 1)) := by
      apply disjoint_left.mpr
      intro s hs hs'
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hs'
      exact (mem_filter.mp hs).2 (Multiset.mem_cons_self _ _)
    change ∑ s ∈ signatures (p*m), rep (p*m) s = _
    rw [signatureSplit hm hp hl,sum_union hdis,
      sum_image (fun _ _ _ _ h => (Multiset.cons_inj_right _).mp h)]
    unfold noOneSum psigma
    rw [mul_sum]
    congr 1
    · exact sum_congr rfl (fun s hs => repWithoutOne hm hp hl (mem_filter.mp hs).1 (mem_filter.mp hs).2)
    · exact sum_congr rfl (fun s hs => repWithOne hm hp hl hs)

  have sigOneMem {m : ℕ} (hm : m ≠ 0) : primeSignature 1 ∈ signatures m :=
    mem_image_of_mem _ (Nat.one_mem_divisors.mpr hm)

  have noOneMem {m : ℕ} (hm : m ≠ 0) :
      primeSignature 1 ∈ (signatures m).filter (fun s => 1 ∉ s) :=
    mem_filter.mpr ⟨sigOneMem hm, by simp [primeSignature]⟩

  have noOnePositive {m : ℕ} (hm : m ≠ 0) : 0 < noOneSum m := by
    exact (Nat.pos_of_mem_divisors (Murthy.rep_mem (sigOneMem hm)).1).trans_le
      (single_le_sum (f := rep m) (fun _ _ => Nat.zero_le _) (noOneMem hm))

  /- The cofactor determines the sole possible singly-occurring least prime. -/
  have leastPrimeCandidate {p m : ℕ} (hm : m ≠ 0) (hp : p.Prime)
      (hl : ∀ q ∈ m.primeFactors, p < q) (h : psigma (p*m) = 2*(p*m)) :
      psigma m < 2*m ∧ p * (2*m - psigma m) = noOneSum m ∧
        p = noOneSum m / (2*m - psigma m) := by
    rw [adjoinLeastPrime hm hp hl] at h
    have hmul : p * (2*m - psigma m) = noOneSum m := by
      rw [Nat.mul_sub_left_distrib,show p*(2*m) = 2*(p*m) by ring]
      omega
    have hpos : 0 < 2*m - psigma m := by
      by_contra! hz
      have hpositive := noOnePositive hm
      rw [Nat.le_zero.mp hz, Nat.mul_zero] at hmul
      omega
    exact ⟨by omega, hmul, (Nat.div_eq_of_eq_mul_left hpos hmul.symm).symm⟩

  have residueAtCofactorLeast {m : ℕ} (hm : 1 < m)
      (hmax : ∀ q : ℕ, q.Prime → q ∣ m → m.factorization q ≤ m.factorization m.minFac)
      {F : Finset (Multiset ℕ)} (hF : F ⊆ signatures m) (h1 : primeSignature 1 ∈ F) :
      ∃ k, (∑ s ∈ F, rep m s) = 1 + m.minFac * k := by
    have hn0 : m ≠ 0 := by omega
    have hrep : rep m (primeSignature 1) = 1 := by
      have hu := Murthy.rep_le (Nat.one_mem_divisors.mpr hn0)
      have hl := Nat.pos_of_mem_divisors (Murthy.rep_mem (hF h1)).1
      change rep m (primeSignature 1) ≤ 1 at hu
      change 0 < rep m (primeSignature 1) at hl
      omega
    have hd : m.minFac ∣ ∑ s ∈ F.erase (primeSignature 1), rep m s := by
      apply Finset.dvd_sum
      intro s hs
      exact Murthy.minFac_dvd_rep hm hmax (hF (mem_erase.mp hs).2) (mem_erase.mp hs).1
    obtain ⟨k,hk⟩ := hd
    refine ⟨k,?_⟩
    have hsum := Finset.sum_erase_add F (rep m) h1
    rw [hrep,hk] at hsum
    rw [←hsum,Nat.add_comm]

  /- If the cofactor's least prime has maximal exponent, a solution must begin
  with the two least primes 2 and 3. -/
  have twoThreeOfCofactorMax {p m : ℕ} (hm : 1 < m) (hp : p.Prime)
      (hl : ∀ q ∈ m.primeFactors, p < q)
      (hmax : ∀ q : ℕ, q.Prime → q ∣ m → m.factorization q ≤ m.factorization m.minFac)
      (h : psigma (p*m) = 2*(p*m)) : p = 2 ∧ m.minFac = 3 := by
    have hm0 : m ≠ 0 := by omega
    obtain ⟨a,ha⟩ := residueAtCofactorLeast hm hmax
      (F := (signatures m).filter (fun s => 1 ∉ s)) (filter_subset _ _) (noOneMem hm0)
    obtain ⟨b,hb⟩ := residueAtCofactorLeast hm hmax (F := signatures m)
      Subset.rfl (sigOneMem hm0)
    change noOneSum m = _ at ha
    change psigma m = _ at hb
    let q := m.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqm : q ∣ m := Nat.minFac_dvd m
    have hpq : p < q := hl _ (Nat.mem_primeFactors.mpr ⟨hq,hqm,hm0⟩)
    rw [adjoinLeastPrime hm0 hp hl,ha,hb] at h
    change 1 + q*a + p*(1 + q*b) = 2*(p*m) at h
    have hd : q ∣ (p+1) + q*(a+p*b) := by
      rw [show (p+1)+q*(a+p*b) = 1+q*a+p*(1+q*b) by ring,h]
      exact hqm.trans ((dvd_mul_left m p).trans (dvd_mul_left _ _))
    have hd' := Nat.dvd_sub hd (dvd_mul_right q (a+p*b))
    rw [Nat.add_sub_cancel] at hd'
    have hnext : q = p+1 := by have := Nat.le_of_dvd (by omega : 0 < p+1) hd'; omega
    rcases hp.eq_two_or_odd' with he | ⟨t,ht⟩
    · exact ⟨he,by omega⟩
    · have htwo : 2 ∣ q := ⟨t+1,by omega⟩
      have he := (Nat.dvd_prime hq).mp htwo
      have hp2 := hp.two_le
      omega

  have orderedPairRep {q r a b i j : ℕ} (hq : q.Prime) (hr : r.Prime)
      (hqr : q < r) (hi : i ≤ a) (hj : j ≤ b) (hji : j ≤ i) :
      rep (q^a*r^b) (primeSignature (q^i*r^j)) = q^i*r^j := by
    rw [Murthy.sig_pair hq hr hqr.ne]
    exact Murthy.pairRep hq hr hqr (by simpa using And.intro (And.intro hi hj) (Or.inl hji))

  have pairRepOrderedExponents {q r a b : ℕ} (hq : q.Prime) (hr : r.Prime)
      (hqr : q < r) (hba : b ≤ a) {s : Multiset ℕ} (hs : s ∈ signatures (q^a*r^b)) :
      ∃ i j : ℕ, j ≤ i ∧ primeSignature (q^i*r^j) = s ∧ rep (q^a*r^b) s = q^i*r^j := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hs
    obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hd).1
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hq).mp hu
    obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hr).mp hv
    by_cases h : j ≤ i
    · exact ⟨i,j,h,rfl,orderedPairRep hq hr hqr hi hj h⟩
    · have hswap : primeSignature (q^j*r^i) = primeSignature (q^i*r^j) := by
        rw [Murthy.sig_pair hq hr hqr.ne,Murthy.sig_pair hq hr hqr.ne,add_comm]
      refine ⟨j,i,by omega,hswap,?_⟩
      rw [←hswap]
      exact orderedPairRep hq hr hqr (hj.trans hba) (by omega) (by omega)

  have pairSumModNine {r a b : ℕ} (hr : r.Prime) (h3r : 3 < r)
      (hb : 1 ≤ b) (hba : b ≤ a) :
      ∃ u v : ℕ, noOneSum (3^a*r^b) = 1+9*u ∧
        psigma (3^a*r^b) = 1+3+3*r+9*v := by
    let m := (3:ℕ)^a*r^b
    let e0 : Multiset ℕ := 0
    let e1 : Multiset ℕ := 1 ::ₘ 0
    let e2 : Multiset ℕ := 1 ::ₘ e1
    let T : Finset (Multiset ℕ) := {e0,e1,e2}
    have hp : Nat.Prime 3 := by decide
    have hm : m ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hr.ne_zero)
    have ha : 1 ≤ a := hb.trans hba
    have hs0 : primeSignature ((3:ℕ)^0*r^0) = e0 := by simp [primeSignature,e0]
    have hs1 : primeSignature ((3:ℕ)^1*r^0) = e1 := by
      rw [Murthy.sig_pair hp hr h3r.ne]
      simp [e1]
    have hs2 : primeSignature ((3:ℕ)^1*r^1) = e2 := by
      rw [Murthy.sig_pair hp hr h3r.ne]
      simp [e1,e2]
    have hrep0 : rep m e0 = 1 := by
      rw [←hs0]
      simpa using orderedPairRep hp hr h3r (i := 0) (j := 0) (Nat.zero_le a) (Nat.zero_le b) (by omega)
    have hrep1 : rep m e1 = 3 := by
      rw [←hs1]
      simpa using orderedPairRep hp hr h3r (i := 1) (j := 0) ha (Nat.zero_le b) (by omega)
    have hrep2 : rep m e2 = 3*r := by
      rw [←hs2]
      simpa using orderedPairRep hp hr h3r (i := 1) (j := 1) ha hb (by omega)
    have hs {i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) :
        primeSignature (3^i*r^j) ∈ signatures m :=
      mem_image_of_mem _ (Nat.mem_divisors.mpr ⟨mul_dvd_mul (pow_dvd_pow 3 hi) (pow_dvd_pow r hj),hm⟩)
    have hT : T ⊆ signatures m := by
      intro s h
      have ht : s = e0 ∨ s = e1 ∨ s = e2 := by simpa [T] using h
      rcases ht with rfl | rfl | rfl
      · rw [←hs0]; exact hs (Nat.zero_le _) (Nat.zero_le _)
      · rw [←hs1]; exact hs ha (Nat.zero_le _)
      · rw [←hs2]; exact hs ha hb
    have hlarge {s : Multiset ℕ} (hs : s ∈ signatures m) (ht : s ∉ T) : 9 ∣ rep m s := by
      obtain ⟨i,j,hji,hsig,hrep⟩ := pairRepOrderedExponents hp hr h3r hba hs
      have hi : 2 ≤ i := by
        by_contra! h
        interval_cases i
        · have hj : j = 0 := by omega
          subst j
          rw [hs0] at hsig
          exact ht (by simp [T,←hsig])
        · have hj : j = 0 ∨ j = 1 := by omega
          rcases hj with rfl | rfl
          · rw [hs1] at hsig
            exact ht (by simp [T,←hsig])
          · rw [hs2] at hsig
            exact ht (by simp [T,←hsig])
      rw [hrep]
      exact (show 9 ∣ (3:ℕ)^i from pow_dvd_pow 3 hi).trans (dvd_mul_right _ _)
    have he0 : e0 ∈ (signatures m).filter (fun s => 1 ∉ s) :=
      mem_filter.mpr ⟨hT (by simp [T]), by simp [e0]⟩
    have hno : 9 ∣ ∑ s ∈ ((signatures m).filter (fun s => 1 ∉ s)).erase e0, rep m s := by
      apply Finset.dvd_sum
      intro s hs
      obtain ⟨hne,hs,hone⟩ := show s ≠ e0 ∧ s ∈ signatures m ∧ 1 ∉ s by
        simpa only [mem_erase,mem_filter] using hs
      apply hlarge hs
      intro h
      have ht : s = e0 ∨ s = e1 ∨ s = e2 := by simpa [T] using h
      rcases ht with he | rfl | rfl
      · exact hne he
      · exact hone (by simp [e1])
      · exact hone (by simp [e2])
    have hrest : 9 ∣ ∑ s ∈ signatures m \ T, rep m s := by
      apply Finset.dvd_sum
      intro s hs
      exact hlarge (mem_sdiff.mp hs).1 (mem_sdiff.mp hs).2
    have hne0 : e0 ∉ ({e1,e2} : Finset (Multiset ℕ)) := by simp [e0,e1,e2]
    have hne1 : e1 ∉ ({e2} : Finset (Multiset ℕ)) := by
      simp [e2,e1]
    have hsumT : (∑ s ∈ T, rep m s) = 1+3+3*r := by
      dsimp only [T]
      rw [sum_insert hne0,sum_insert hne1,sum_singleton,hrep0,hrep1,hrep2,add_assoc]
    obtain ⟨u,hu⟩ := hno
    obtain ⟨v,hv⟩ := hrest
    refine ⟨u,v,?_,?_⟩
    · have h := sum_erase_add _ (rep m) he0
      rw [hu,hrep0] at h
      change (∑ s ∈ (signatures m).filter (fun s => 1 ∉ s), rep m s) = _
      exact h.symm.trans (Nat.add_comm _ _)
    · have h := sum_sdiff hT (f := rep m)
      rw [hv,hsumT] at h
      unfold psigma
      change (∑ s ∈ signatures m, rep m s) = _
      omega

  have twoThreePairModNine {r a b : ℕ} (hr : r.Prime) (h3r : 3 < r)
      (hb : 1 ≤ b) (hba : b ≤ a) :
      ∃ w, psigma (2*(3^a*r^b)) = 6*r + 9*w := by
    let m := (3:ℕ)^a*r^b
    have hp : Nat.Prime 3 := by decide
    have hm : m ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hr.ne_zero)
    have hl : ∀ q ∈ m.primeFactors, 2 < q := by
      intro q hq
      obtain ⟨hqp,hqm,_⟩ := Nat.mem_primeFactors.mp hq
      rcases hqp.dvd_mul.mp hqm with h3 | hq'
      · exact (Nat.dvd_prime hp).mp (hqp.dvd_of_dvd_pow h3) |>.resolve_left hqp.ne_one ▸ (by decide : 2 < 3)
      · have he := (Nat.dvd_prime hr).mp (hqp.dvd_of_dvd_pow hq') |>.resolve_left hqp.ne_one
        omega
    obtain ⟨u,v,hu,hv⟩ := pairSumModNine hr h3r hb hba
    refine ⟨1+u+2*v,?_⟩
    change psigma (2*m) = _
    rw [adjoinLeastPrime hm (by decide) hl,hu,hv]
    omega

  /- The arithmetically exceptional least-prime pair 2, 3 is excluded for
  a two-prime cofactor when the exponent of 3 is at least the other exponent. -/
  have noPerfectTwoThreePair {r a b : ℕ} (hr : r.Prime) (h3r : 3 < r)
      (hb : 2 ≤ b) (hba : b ≤ a) :
      psigma (2*(3^a*r^b)) ≠ 2*(2*(3^a*r^b)) := by
    intro h
    let m := (3:ℕ)^a*r^b
    obtain ⟨v,hv⟩ := twoThreePairModNine hr h3r (by omega : 1 ≤ b) hba
    have hd : 9 ∣ 2*(2*m) :=
      ((show 9 ∣ (3:ℕ)^a from pow_dvd_pow 3 (hb.trans hba)).trans
        (dvd_mul_right _ _)).trans ((dvd_mul_left m 2).trans (dvd_mul_left _ _))
    obtain ⟨w,hw⟩ := hd
    change psigma (2*m) = 2*(2*m) at h
    rw [hw] at h
    change psigma (2*m) = _ at hv
    have h3 : 3 ∣ r := Nat.dvd_of_mod_eq_zero (by omega)
    have he := (Nat.dvd_prime hr).mp h3
    omega

  -- The weighted two-prime cofactor sum
  let indices (a b : ℕ) : Finset (ℕ × ℕ) :=
    (range (a+1) ×ˢ range (b+1)).filter (fun z => z.2 ≤ z.1 ∨ a < z.2)

  let slot (i : ℕ) : Multiset ℕ := if i = 0 then 0 else i ::ₘ 0

  let pairSignature (z : ℕ × ℕ) : Multiset ℕ := slot z.1 + slot z.2

  have memIndices {a b i j : ℕ} :
      (i,j) ∈ indices a b ↔ (i ≤ a ∧ j ≤ b) ∧ (j ≤ i ∨ a < j) := by
    simp [indices]

  have pairSignature_eq {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
      (hqr : q < r) (i j : ℕ) :
      primeSignature (q^i*r^j) = pairSignature (i,j) :=
    Murthy.sig_pair hq hr hqr.ne i j

  have image_pairSignature {q r a b : ℕ} (hq : q.Prime) (hr : r.Prime)
      (hqr : q < r) :
      (q^a*r^b).divisors.image primeSignature = (indices a b).image pairSignature := by
    ext s
    constructor
    · intro hs
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hs
      obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hd).1
      obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hq).mp hu
      obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hr).mp hv
      rw [pairSignature_eq hq hr hqr]
      apply mem_image.mpr
      by_cases ho : j ≤ i ∨ a < j
      · exact ⟨(i,j),memIndices.mpr ⟨⟨hi,hj⟩,ho⟩,rfl⟩
      · refine ⟨(j,i), memIndices.mpr ⟨⟨by omega,by omega⟩,Or.inl (by omega)⟩,?_⟩
        exact add_comm _ _
    · intro hs
      obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hs
      obtain ⟨⟨hi,hj⟩,_⟩ := memIndices.mp hij
      refine mem_image.mpr ⟨q^i*r^j,Nat.mem_divisors.mpr ⟨?_,?_⟩,pairSignature_eq hq hr hqr i j⟩
      · exact mul_dvd_mul (pow_dvd_pow _ hi) (pow_dvd_pow _ hj)
      · exact mul_ne_zero (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hr.ne_zero)

  have pairSignature_injOn (a b : ℕ) :
      Set.InjOn pairSignature (↑(indices a b) : Set (ℕ × ℕ)) := by
    intro ⟨i,j⟩ hi ⟨k,l⟩ hk h
    obtain ⟨⟨hia,hjb⟩,hij⟩ := memIndices.mp (mem_coe.mp hi)
    obtain ⟨⟨hka,hlb⟩,hkl⟩ := memIndices.mp (mem_coe.mp hk)
    rcases Murthy.pair_sig_unique h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · congr 1 <;> omega

  have mem_one_pairSignature (i j : ℕ) :
      1 ∈ pairSignature (i,j) ↔ i = 1 ∨ j = 1 := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp [pairSignature,slot,hi,hj,eq_comm]

  /- The weighted divisor sum for a singly occurring least prime and a
  cofactor supported on two larger primes. -/
  have sum_weighted_pairs {p q r a b : ℕ} (hp : p.Prime) (hq : q.Prime)
      (hr : r.Prime) (hpq : p < q) (hqr : q < r) :
      psigma (p*(q^a*r^b)) = ∑ z ∈ indices a b,
        (if z.1 = 1 ∨ z.2 = 1 then p else p+1) * (q^z.1*r^z.2) := by
    let m := q^a*r^b
    let M := m.divisors.image primeSignature
    let rep (s : Multiset ℕ) := sInf {d : ℕ | d ∈ m.divisors ∧ primeSignature d = s}
    have hm : m ≠ 0 := mul_ne_zero (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hr.ne_zero)
    have hl : ∀ t ∈ m.primeFactors, p < t := by
      intro t ht
      obtain ⟨htp,htm,_⟩ := Nat.mem_primeFactors.mp ht
      rcases htp.dvd_mul.mp htm with hd | hd
      · have htq := (Nat.dvd_prime hq).mp (htp.dvd_of_dvd_pow hd) |>.resolve_left htp.ne_one
        simpa only [htq] using hpq
      · have htr := (Nat.dvd_prime hr).mp (htp.dvd_of_dvd_pow hd) |>.resolve_left htp.ne_one
        simpa only [htr] using hpq.trans hqr
    rw [adjoinLeastPrime hm hp hl]
    change (∑ s ∈ M.filter (fun s => 1 ∉ s), rep s) + p * (∑ s ∈ M, rep s) = _
    rw [sum_filter, mul_sum, ←sum_add_distrib]
    have hM : M = (indices a b).image pairSignature := image_pairSignature (a := a) (b := b) hq hr hqr
    rw [hM, sum_image (fun _ h1 _ h2 h => pairSignature_injOn a b h1 h2 h)]
    apply sum_congr rfl
    rintro ⟨i,j⟩ hij
    have hrep : rep (pairSignature (i,j)) = q^i*r^j := Murthy.pairRep hq hr hqr hij
    by_cases h : i = 1 ∨ j = 1
    · simp [hrep,mem_one_pairSignature,h]
    · simp [hrep,mem_one_pairSignature,h,Nat.add_mul,Nat.add_comm]

  let tailCoefficient (p q a : ℕ) : ℕ :=
    ∑ i ∈ range (a+1), (if i = 1 then p else p+1)*q^i

  /- An exponent on the larger prime beyond the other prime's capacity
  adds a full geometric layer with a fixed coefficient. -/
  have sum_split_at_diagonal {p q r a b : ℕ} (hp : p.Prime) (hq : q.Prime)
      (hr : r.Prime) (hpq : p < q) (hqr : q < r) (ha : 1 ≤ a) (hab : a ≤ b) :
      psigma (p*(q^a*r^b)) =
        psigma (p*(q^a*r^a)) + tailCoefficient p q a * ∑ j ∈ Ioc a b, r^j := by
    let T := range (a+1) ×ˢ Ioc a b
    let f (z : ℕ × ℕ) := (if z.1 = 1 ∨ z.2 = 1 then p else p+1)*(q^z.1*r^z.2)
    have hsplit : indices a b = indices a a ∪ T := by
      ext ⟨i,j⟩
      simp only [T,mem_union,mem_product,mem_range,Nat.lt_succ_iff,mem_Ioc,memIndices]
      omega
    have hdis : Disjoint (indices a a) T := by
      apply disjoint_left.mpr
      rintro ⟨i,j⟩ hi hj
      obtain ⟨⟨_,hi⟩,_⟩ := memIndices.mp hi
      have hj := (mem_Ioc.mp (mem_product.mp hj).2).1
      omega
    rw [sum_weighted_pairs hp hq hr hpq hqr, sum_weighted_pairs hp hq hr hpq hqr (b:=a)]
    change (∑ z ∈ indices a b, f z) = (∑ z ∈ indices a a, f z) + _
    rw [hsplit,sum_union hdis]
    congr 1
    unfold tailCoefficient
    rw [show T = range (a+1) ×ˢ Ioc a b from rfl,sum_product,Finset.sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j hj
    have hja := (mem_Ioc.mp hj).1
    have hj1 : j ≠ 1 := by omega
    simp [f,hj1,mul_assoc]

  have tailCoefficient_three_dvd_nine {a : ℕ} (ha : 1 ≤ a) :
      9 ∣ tailCoefficient 2 3 a := by
    let T : Finset ℕ := {0,1}
    let f (i : ℕ) := (if i = 1 then 2 else 3)*(3:ℕ)^i
    have hsub : T ⊆ range (a+1) := by
      intro i hi
      have he : i = 0 ∨ i = 1 := by simpa [T] using hi
      apply mem_range.mpr
      omega
    have hrest : 9 ∣ ∑ i ∈ range (a+1) \ T, f i := by
      apply Finset.dvd_sum
      intro i hi
      have hn := (mem_sdiff.mp hi).2
      have hle : 2 ≤ i := by
        by_contra! he
        interval_cases i <;> simp [T] at hn
      exact (show 9 ∣ (3:ℕ)^i from pow_dvd_pow 3 hle).trans (dvd_mul_left _ _)
    have hsmall : ∑ i ∈ T, f i = 9 := by decide
    change 9 ∣ ∑ i ∈ range (a+1), f i
    rw [←sum_sdiff hsub (f := f),hsmall]
    exact dvd_add hrest dvd_rfl

  /- No integer with the three prime factors 2, 3 and r > 3 is signature
  perfect when 2 occurs once and 3 and r each occur at least twice. -/
  have noPerfectTwoThree {r a b : ℕ} (hr : r.Prime) (h3r : 3 < r)
      (ha : 2 ≤ a) (hb : 2 ≤ b) :
      psigma (2*(3^a*r^b)) ≠ 2*(2*(3^a*r^b)) := by
    by_cases hab : a ≤ b
    · intro h
      have heq := sum_split_at_diagonal (p := 2) (q := 3)
        (by decide) (by decide) hr (by decide) h3r (by omega) hab
      obtain ⟨v,hv⟩ := twoThreePairModNine hr h3r (by omega : 1 ≤ a) (le_refl a)
      obtain ⟨u,hu⟩ := tailCoefficient_three_dvd_nine (by omega : 1 ≤ a)
      rw [heq,hv,hu] at h
      have hd : 9 ∣ 2*(2*((3:ℕ)^a*r^b)) :=
        (show 9 ∣ (3:ℕ)^a from pow_dvd_pow 3 ha).trans
          ((dvd_mul_right _ _).trans ((dvd_mul_left _ _).trans (dvd_mul_left _ _)))
      obtain ⟨w,hw⟩ := hd
      rw [hw, mul_assoc] at h
      have h3 : 3 ∣ r := Nat.dvd_of_mod_eq_zero (by omega)
      have he := (Nat.dvd_prime hr).mp h3
      omega
    · exact noPerfectTwoThreePair hr h3r hb (by omega)

  -- The explicit divisibility test for small exponents of 5
  let diagonal (r a : ℕ) : ℕ := ∑ z ∈ indices a a,
    (if z.1 = 1 ∨ z.2 = 1 then 2 else 3) * ((5:ℕ)^z.1*r^z.2)

  let exponentCoefficient (r a : ℕ) : ℤ :=
    (tailCoefficient 2 5 a : ℤ)*r - 4*(5:ℤ)^a*((r:ℤ)-1)

  let exponentRightHandSide (r a : ℕ) : ℤ :=
    (tailCoefficient 2 5 a : ℤ)*(r:ℤ)^(a+1) - ((r:ℤ)-1)*(diagonal r a : ℤ)

  have tailGeometric (r : ℤ) {a b : ℕ} (hab : a ≤ b) :
      (∑ i ∈ Ioc a b, r^i)*(r-1) = r^(b+1)-r^(a+1) := by
    have he : Ioc a b = Ico (a+1) (b+1) := by
      ext i
      simp only [mem_Ioc,mem_Ico]
      omega
    rw [he]
    exact geom_sum_Ico_mul r (by omega)

  /- A fixed exponent on 5 gives one integer divisibility condition
  independent of the larger prime's exponent. -/
  have necessary_dvd {r a b : ℕ} (hr : r.Prime) (h5r : 5 < r)
      (ha : 1 ≤ a) (hab : a ≤ b)
      (h : psigma (2*(5^a*r^b)) = 2*(2*(5^a*r^b))) :
      exponentCoefficient r a ∣ exponentRightHandSide r a := by
    have heq := sum_split_at_diagonal (p:=2) (q:=5)
      (by decide) (by decide) hr (by decide) h5r ha hab
    have hc : psigma (2*(5^a*r^a)) = diagonal r a :=
      sum_weighted_pairs (by decide) (by decide) hr (by decide) h5r
    rw [heq,hc] at h
    have hn : diagonal r a + tailCoefficient 2 5 a * ∑ j ∈ Ioc a b, r^j =
        4*(5:ℕ)^a*r^b := h.trans (by ring)
    have hz : (diagonal r a : ℤ) + (tailCoefficient 2 5 a : ℤ) *
        ∑ j ∈ Ioc a b, (r:ℤ)^j = 4*(5:ℤ)^a*(r:ℤ)^b := by
      exact_mod_cast hn
    have ht := tailGeometric (r:ℤ) hab
    rw [pow_succ (r:ℤ) b] at ht
    refine ⟨(r:ℤ)^b,?_⟩
    unfold exponentCoefficient exponentRightHandSide
    linear_combination (tailCoefficient 2 5 a : ℤ)*ht - ((r:ℤ)-1)*hz

  have noPerfectFiveSmall {r a b : ℕ} (hr : r.Prime) (h5r : 5 < r)
      (hrange : r = 7 ∨ r = 11 ∨ r = 13) (ha : 2 ≤ a) (ha' : a ≤ 5) (hab : a ≤ b) :
      psigma (2*(5^a*r^b)) ≠ 2*(2*(5^a*r^b)) := by
    intro h
    have hdvd := necessary_dvd hr h5r (by omega) hab h
    have hn : ¬ exponentCoefficient r a ∣ exponentRightHandSide r a := by
      rcases hrange with rfl | rfl | rfl <;> interval_cases a <;> decide
    exact hn hdvd

  -- Lower bounds from finite sets of large signature minima
  let offset (x y : ℕ) : (ℕ × ℕ) ↪ (ℕ × ℕ) :=
    { toFun := fun z => (x+z.1,y+z.2)
      inj' := by
        rintro ⟨i,j⟩ ⟨k,l⟩ h
        obtain ⟨hi,hj⟩ := Prod.mk.inj h
        congr 1 <;> omega }

  have offset_lower {r a b x y : ℕ} (hr : r.Prime) (h5r : 5 < r)
      (hx : 2 ≤ x) (hy : 2 ≤ y) (S : Finset (ℕ × ℕ))
      (hs : S.map (offset x y) ⊆ indices a b) :
      (5:ℕ)^x*r^y * (∑ z ∈ S, 3*((5:ℕ)^z.1*r^z.2)) ≤ psigma (2*(5^a*r^b)) := by
    rw [sum_weighted_pairs (by decide : Nat.Prime 2) (by decide : Nat.Prime 5) hr (by decide) h5r]
    let f (z : ℕ × ℕ) := (if z.1 = 1 ∨ z.2 = 1 then 2 else 3)*((5:ℕ)^z.1*r^z.2)
    change _ ≤ ∑ z ∈ indices a b, f z
    refine (le_of_eq ?_).trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _))
    rw [mul_sum,sum_map]
    apply sum_congr rfl
    rintro ⟨i,j⟩ _
    have hi : x+i ≠ 1 := by omega
    have hj : y+j ≠ 1 := by omega
    change (5:ℕ)^x*r^y*(3*(5^i*r^j)) = f (x+i,y+j)
    simp only [f,hi,hj,or_self,if_false,pow_add]
    ring

  let offsetsGapOne : Finset (ℕ × ℕ) :=
    {(0,3),(1,3),(2,3),(3,3),(4,3),(4,2),(4,1),(4,0),(3,1)}

  let offsetsGapTwo : Finset (ℕ × ℕ) := range 3 ×ˢ range 2

  have large_gap_one {r a : ℕ} (hr : r.Prime) (h5r : 5 < r)
      (hrange : r = 7 ∨ r = 11 ∨ r = 13) (ha : 6 ≤ a) :
      2*(2*(5^a*r^(a+1))) < psigma (2*(5^a*r^(a+1))) := by
    let x := a-4
    let y := a-2
    have hx' : x+4 = a := by dsimp [x]; omega
    have hy' : y+3 = a+1 := by dsimp [y]; omega
    have hxy : y = x+2 := by dsimp [x,y]; omega
    have hsub : offsetsGapOne.map (offset x y) ⊆ indices a (a+1) := by
      intro z hz
      obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_map.mp hz
      have hij' : (i,j) = (0,3) ∨ (i,j) = (1,3) ∨ (i,j) = (2,3) ∨
          (i,j) = (3,3) ∨ (i,j) = (4,3) ∨ (i,j) = (4,2) ∨
          (i,j) = (4,1) ∨ (i,j) = (4,0) ∨ (i,j) = (3,1) := by
        simpa only [offsetsGapOne,mem_insert,mem_singleton] using hij
      simp only [Prod.mk.injEq] at hij'
      change (x+i,y+j) ∈ indices a (a+1)
      simp only [indices,mem_filter,mem_product,mem_range,Nat.lt_succ_iff]
      omega
    have hsum := offset_lower hr h5r (by omega : 2 ≤ x) (by omega : 2 ≤ y) offsetsGapOne hsub
    have hcoef : 4*(5:ℕ)^4*r^3 < ∑ z ∈ offsetsGapOne, 3*((5:ℕ)^z.1*r^z.2) := by
      rcases hrange with rfl | rfl | rfl <;> decide
    have hpos : 0 < (5:ℕ)^x*r^y := by have := hr.pos; positivity
    have hl := Nat.mul_lt_mul_of_pos_left hcoef hpos
    have he : (5:ℕ)^x*r^y*(4*5^4*r^3) = 2*(2*(5^a*r^(a+1))) := by
      rw [←hy',←hx',pow_add,pow_add]
      ring
    exact (he ▸ hl).trans_le hsum

  have large_gap_two {r a b : ℕ} (hr : r.Prime) (h5r : 5 < r)
      (hrange : r = 7 ∨ r = 11 ∨ r = 13) (ha : 6 ≤ a) (hab : a+2 ≤ b) :
      2*(2*(5^a*r^b)) < psigma (2*(5^a*r^b)) := by
    let x := a-2
    let y := b-1
    have hx' : x+2 = a := by dsimp [x]; omega
    have hy' : y+1 = b := by dsimp [y]; omega
    have hsub : offsetsGapTwo.map (offset x y) ⊆ indices a b := by
      intro z hz
      obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_map.mp hz
      have hij' : i < 3 ∧ j < 2 := by simpa [offsetsGapTwo] using hij
      change (x+i,y+j) ∈ indices a b
      simp only [indices,mem_filter,mem_product,mem_range,Nat.lt_succ_iff]
      omega
    have hsum := offset_lower hr h5r (by omega : 2 ≤ x) (by omega : 2 ≤ y) offsetsGapTwo hsub
    have hcoef : 4*(5:ℕ)^2*r < ∑ z ∈ offsetsGapTwo, 3*((5:ℕ)^z.1*r^z.2) := by
      rcases hrange with rfl | rfl | rfl <;> decide
    have hpos : 0 < (5:ℕ)^x*r^y := by have := hr.pos; positivity
    have hl := Nat.mul_lt_mul_of_pos_left hcoef hpos
    have he : (5:ℕ)^x*r^y*(4*5^2*r) = 2*(2*(5^a*r^b)) := by
      rw [←hx',←hy',pow_add,pow_add,pow_one]
      ring
    exact (he ▸ hl).trans_le hsum

  have abovePerfectFiveLarge {r a b : ℕ} (hr : r.Prime) (h5r : 5 < r)
      (hrange : r = 7 ∨ r = 11 ∨ r = 13) (ha : 6 ≤ a) (hab : a < b) :
      2*(2*(5^a*r^b)) < psigma (2*(5^a*r^b)) := by
    by_cases h : b = a+1
    · subst b
      exact large_gap_one hr h5r hrange ha
    · exact large_gap_two hr h5r hrange ha (by omega)

  -- Bounds that restrict the prime choices
  have geom_bound {q Q : ℕ} (hQ : 1 ≤ Q) (hQq : Q ≤ q) (a : ℕ) :
      (∑ i ∈ range (a+1), q^i)*(Q-1)+1 ≤ Q*q^a := by
    induction a with
    | zero =>
      simp only [zero_add, sum_range_one, pow_zero, one_mul, mul_one]
      omega
    | succ a ih =>
      let S := ∑ i ∈ range (a+1), q^i
      have he : (∑ i ∈ range (a+1+1), q^i) = q*S+1 := by
        rw [sum_range_succ']
        simp only [pow_succ',pow_zero]
        rw [mul_sum]
      change (∑ i ∈ range (a+1+1), q^i)*(Q-1)+1 ≤ Q*q^(a+1)
      rw [he, add_mul, one_mul, pow_succ']
      calc
        _ = q*(S*(Q-1))+Q := by rw [mul_assoc,add_assoc]; congr 1; omega
        _ ≤ q*(S*(Q-1))+q := Nat.add_le_add_left hQq _
        _ = q*(S*(Q-1)+1) := by ring
        _ ≤ q*(Q*q^a) := Nat.mul_le_mul_left q ih
        _ = _ := by ring

  have rectangle_bound {p q r a b : ℕ} (hp : p.Prime) (hq : q.Prime)
      (hr : r.Prime) (hpq : p < q) (hqr : q < r) :
      psigma (p*(q^a*r^b)) ≤
        (p+1)*((∑ i ∈ range (a+1), q^i)*(∑ j ∈ range (b+1), r^j)) := by
    rw [sum_weighted_pairs hp hq hr hpq hqr]
    let g (z : ℕ × ℕ) := (p+1)*(q^z.1*r^z.2)
    calc
      _ ≤ ∑ z ∈ indices a b, g z := by
        apply sum_le_sum
        intro z _
        apply Nat.mul_le_mul_right
        split <;> omega
      _ ≤ ∑ z ∈ range (a+1) ×ˢ range (b+1), g z :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ = ∑ i ∈ range (a+1), (p+1)*(q^i*∑ j ∈ range (b+1), r^j) := by
        rw [sum_product]
        apply sum_congr rfl
        intro i _
        simp only [mul_sum,g]
      _ = _ := by rw [Finset.sum_mul, Finset.mul_sum]

  /- Uniform abundance bound from lower bounds on the primes. -/
  have psigma_below_of_thresholds {p q r a b P Q R : ℕ}
      (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
      (hQ : 2 ≤ Q) (hR : 2 ≤ R)
      (hpp : P ≤ p) (hqq : Q ≤ q) (hrr : R ≤ r)
      (hcoef : (P+1)*Q*R < 2*P*(Q-1)*(R-1)) :
      psigma (p*(q^a*r^b)) < 2*(p*(q^a*r^b)) := by
    let Sq := ∑ i ∈ range (a+1), q^i
    let Sr := ∑ j ∈ range (b+1), r^j
    let den := P*(Q-1)*(R-1)
    have hprod : 0 < p*(q^a*r^b) := by
      have := hp.pos
      have := hq.pos
      have := hr.pos
      positivity
    have hpc : (p+1)*P ≤ (P+1)*p := by rw [add_mul,add_mul,one_mul,one_mul,mul_comm p P]; omega
    have hqc : Sq*(Q-1) ≤ Q*q^a := (Nat.le_succ _).trans (geom_bound (by omega) hqq a)
    have hrc : Sr*(R-1) ≤ R*r^b := (Nat.le_succ _).trans (geom_bound (by omega) hrr b)
    have hscaled : psigma (p*(q^a*r^b))*den < 2*(p*(q^a*r^b))*den := calc
      _ ≤ ((p+1)*(Sq*Sr))*den := Nat.mul_le_mul_right den (rectangle_bound hp hq hr hpq hqr)
      _ = ((p+1)*P)*((Sq*(Q-1))*(Sr*(R-1))) := by dsimp [den]; ring
      _ ≤ ((P+1)*p)*((Q*q^a)*(R*r^b)) := Nat.mul_le_mul hpc (Nat.mul_le_mul hqc hrc)
      _ = ((P+1)*Q*R)*(p*(q^a*r^b)) := by ring
      _ < (2*P*(Q-1)*(R-1))*(p*(q^a*r^b)) :=
        Nat.mul_lt_mul_of_pos_right hcoef hprod
      _ = _ := by dsimp [den]; ring
    exact lt_of_not_ge (fun h => (not_lt_of_ge (Nat.mul_le_mul_right den h)) hscaled)

  have five_le_of_prime_above_three {q : ℕ} (hq : q.Prime) (h : 3 < q) :
      5 ≤ q := by
    by_contra! hn
    interval_cases q
    norm_num at hq

  have seven_le_of_prime_above_five {q : ℕ} (hq : q.Prime) (h : 5 < q) :
      7 ≤ q := by
    by_contra! hn
    interval_cases q
    norm_num at hq

  have eleven_le_of_prime_above_seven {r : ℕ} (hr : r.Prime) (h : 7 < r) :
      11 ≤ r := by
    by_contra! hn
    interval_cases r <;> norm_num at hr

  have primes_under_seventeen {r : ℕ} (hr : r.Prime) (hl : 5 < r) (hu : r < 17) :
      r = 7 ∨ r = 11 ∨ r = 13 := by
    interval_cases r <;> first | decide | norm_num at hr

  have remaining_prime_choices {p q r a b : ℕ}
      (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
      (hperfect : psigma (p*(q^a*r^b)) = 2*(p*(q^a*r^b))) :
      p = 2 ∧ (q = 3 ∨ q = 5 ∧ (r = 7 ∨ r = 11 ∨ r = 13)) := by
    have hp2 := hp.two_le
    have hp' : p = 2 := by
      by_contra hne
      have hp3 : 3 ≤ p := by omega
      have hq5 := five_le_of_prime_above_three hq (by omega)
      have hr7 := seven_le_of_prime_above_five hr (by omega)
      exact (psigma_below_of_thresholds hp hq hr hpq hqr
        (by decide) (by decide) hp3 hq5 hr7 (by decide)).ne hperfect
    subst p
    refine ⟨rfl,?_⟩
    by_cases hq3 : q = 3
    · exact Or.inl hq3
    have hq5 := five_le_of_prime_above_three hq (by omega)
    have hq' : q = 5 := by
      by_contra hne
      have hq7 := seven_le_of_prime_above_five hq (by omega)
      have hr11 := eleven_le_of_prime_above_seven hr (by omega)
      exact (psigma_below_of_thresholds hp hq hr hpq hqr
        (by decide) (by decide) (show 2 ≤ 2 by decide) hq7 hr11 (by decide)).ne hperfect
    subst q
    have hr17 : r < 17 := by
      by_contra! hl
      exact (psigma_below_of_thresholds hp hq hr hpq hqr
        (by decide) (by decide) (show 2 ≤ 2 by decide)
        (show 5 ≤ 5 by decide) hl (by decide)).ne hperfect
    exact Or.inr ⟨rfl,primes_under_seventeen hr hqr hr17⟩

  -- Exclusion of exactly three prime factors
  have noPerfectFiveDescending {r a b : ℕ} (hr : r.Prime) (h5r : 5 < r)
      (ha : 2 ≤ a) (hba : b ≤ a) :
      psigma (2*(5^a*r^b)) ≠ 2*(2*(5^a*r^b)) := by
    intro h
    rw [sum_weighted_pairs (by decide : Nat.Prime 2) (by decide : Nat.Prime 5) hr (by decide) h5r] at h
    let f (z : ℕ × ℕ) := (if z.1 = 1 ∨ z.2 = 1 then 2 else 3)*((5:ℕ)^z.1*r^z.2)
    let I := indices a b
    change (∑ z ∈ I, f z) = _ at h
    have hzero : (0,0) ∈ I := by simp [I,indices]
    have hd : 5 ∣ ∑ z ∈ I.erase (0,0), f z := by
      apply Finset.dvd_sum
      rintro ⟨i,j⟩ hj
      obtain ⟨hn,hij⟩ := mem_erase.mp hj
      have hbound : (i ≤ a ∧ j ≤ b) ∧ (j ≤ i ∨ a < j) := by
        simpa [I,indices] using hij
      have hi : 1 ≤ i := by by_contra! hv; apply hn; congr 1 <;> omega
      exact (show 5 ∣ (5:ℕ)^i by simpa only [pow_one] using pow_dvd_pow 5 hi).trans
        ((dvd_mul_right _ _).trans (dvd_mul_left _ _))
    have hmultiple : 5 ∣ 2*(2*((5:ℕ)^a*r^b)) :=
      (show 5 ∣ (5:ℕ)^a by simpa only [pow_one] using pow_dvd_pow 5 (show 1 ≤ a by omega)).trans
        ((dvd_mul_right _ _).trans ((dvd_mul_left _ _).trans (dvd_mul_left _ _)))
    obtain ⟨t,ht⟩ := hd
    obtain ⟨w,hw⟩ := hmultiple
    have hsum := sum_erase_add I f hzero
    have he : f (0,0) = 3 := by simp [f]
    rw [ht,he,h,hw] at hsum
    omega

  /- No signature-perfect number with a singly occurring least prime and
  exactly two further primes, each occurring at least twice. -/
  have noThreePrimeProduct {p q r a b : ℕ} (hp : p.Prime) (hq : q.Prime)
      (hr : r.Prime) (hpq : p < q) (hqr : q < r) (ha : 2 ≤ a) (hb : 2 ≤ b) :
      psigma (p*(q^a*r^b)) ≠ 2*(p*(q^a*r^b)) := by
    intro h
    obtain ⟨rfl,hrest⟩ := remaining_prime_choices hp hq hr hpq hqr h
    rcases hrest with rfl | ⟨rfl,hrange⟩
    · exact noPerfectTwoThree hr hqr ha hb h
    · by_cases hba : b ≤ a
      · exact noPerfectFiveDescending hr hqr ha hba h
      · by_cases hasmall : a ≤ 5
        · exact noPerfectFiveSmall hr hqr hrange ha hasmall (by omega) h
        · exact (abovePerfectFiveLarge hr hqr hrange (by omega) (by omega)).ne' h

  have noThreePrimeSupport {n : ℕ} (hn : 1 < n)
      (hmin : n.factorization n.minFac = 1)
      (hrep : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u ≠ v ∧ u*u ∣ n ∧ v*v ∣ n)
      (hs : n.primeFactors.card = 3) : psigma n ≠ 2*n := by
    let p := n.minFac
    have hn0 : n ≠ 0 := by omega
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,Nat.minFac_dvd n,hn0⟩
    have hcard : (n.primeFactors.erase p).card = 2 := by rw [card_erase_of_mem hpmem,hs]
    obtain ⟨q,r,hqr,hS⟩ : ∃ q r : ℕ, q < r ∧ n.primeFactors.erase p = {q,r} := by
      obtain ⟨u,v,huv,he⟩ := card_eq_two.mp hcard
      rcases lt_or_gt_of_ne huv with huv | huv
      · exact ⟨u,v,huv,he⟩
      · exact ⟨v,u,huv,he.trans (pair_comm _ _)⟩
    have hqmem : q ∈ n.primeFactors.erase p := by rw [hS]; simp
    have hrmem : r ∈ n.primeFactors.erase p := by rw [hS]; simp
    have hqne := (mem_erase.mp hqmem).1
    have hrne := (mem_erase.mp hrmem).1
    obtain ⟨hq,hqd,_⟩ := Nat.mem_primeFactors.mp (mem_erase.mp hqmem).2
    have hr := Nat.prime_of_mem_primeFactors (mem_erase.mp hrmem).2
    have hpq : p < q := lt_of_le_of_ne (Nat.minFac_le_of_dvd hq.two_le hqd) hqne.symm
    obtain ⟨u,v,hu,hv,huv,huu,hvv⟩ := hrep
    have huExp : 2 ≤ n.factorization u := (hu.pow_dvd_iff_le_factorization hn0).mp (by simpa [pow_two] using huu)
    have hvExp : 2 ≤ n.factorization v := (hv.pow_dvd_iff_le_factorization hn0).mp (by simpa [pow_two] using hvv)
    have repeated_mem {z : ℕ} (hz : z.Prime) (hzd : z*z ∣ n) (hzExp : 2 ≤ n.factorization z) :
        z ∈ n.primeFactors.erase p := by
      apply mem_erase.mpr
      refine ⟨?_,Nat.mem_primeFactors.mpr ⟨hz,(dvd_mul_right _ _).trans hzd,hn0⟩⟩
      intro he
      rw [he,show n.factorization p = 1 from hmin] at hzExp
      exact (by omega : False)
    have hup : u = q ∨ u = r := by simpa [hS] using repeated_mem hu huu huExp
    have hvp : v = q ∨ v = r := by simpa [hS] using repeated_mem hv hvv hvExp
    have hexp : 2 ≤ n.factorization q ∧ 2 ≤ n.factorization r := by
      rcases hup with rfl | rfl <;> rcases hvp with rfl | rfl
      · exact (huv rfl).elim
      · exact ⟨huExp,hvExp⟩
      · exact ⟨hvExp,huExp⟩
      · exact (huv rfl).elim
    have hfac : n.primeFactors = insert p {q,r} := by rw [←hS,insert_erase hpmem]
    have hprod := Nat.prod_primeFactors_pow_factorization hn0
    rw [hfac,prod_insert (by simp [hqne.symm,hrne.symm]),prod_insert (by simp [hqr.ne]),prod_singleton] at hprod
    rw [show n.factorization p = 1 from hmin,pow_one] at hprod
    have hno := noThreePrimeProduct hp hq hr hpq hqr hexp.1 hexp.2
    intro h
    exact hno ((congrArg psigma hprod).symm.trans (h.trans (congrArg (2*·) hprod)))

  refine ⟨@noThreePrimeSupport, ?_, @twoThreeOfCofactorMax⟩
  intro p m hm hp hl h
  exact ⟨(leastPrimeCandidate hm hp hl h).1, (leastPrimeCandidate hm hp hl h).2.1⟩

/-- The cofactor has a prime whose exponent exceeds that of its least prime. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime → 1 < m → (∀ q ∈ m.primeFactors, p < q) →
    3 ≤ m.primeFactors.card →
    (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q*q ∣ m ∧ r*r ∣ m) →
    (∀ (q k : ℕ), q.Prime → 0 < k → (∀ t ∈ k.primeFactors, t < q) → q*k = p*m →
      let full := (k.divisors.image primeSignature).filter (fun s => s.card = k.primeFactors.card)
      let B := ∑ s ∈ full, sInf {d : ℕ | d ∈ k.divisors ∧ primeSignature d = s}
      k * (psigma k / (2*k-B)) = p*m) →
    (∃ q : ℕ, q.Prime ∧ q ∣ m ∧ m.factorization m.minFac < m.factorization q) →
    psigma m < 2*m →
    let A := ∑ s ∈ (m.divisors.image primeSignature).filter (fun s => 1 ∉ s),
      sInf {d : ℕ | d ∈ m.divisors ∧ primeSignature d = s}
    p * (2*m-psigma m) ≠ A

/-- If the cofactor's least prime has maximal exponent, the first two
primes must be 2 and 3. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 < m → 3 ≤ m.primeFactors.card → m.minFac = 3 →
    (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q*q ∣ m ∧ r*r ∣ m) →
    (∀ (q k : ℕ), q.Prime → 0 < k → (∀ t ∈ k.primeFactors, t < q) → q*k = 2*m →
      let full := (k.divisors.image primeSignature).filter (fun s => s.card = k.primeFactors.card)
      let B := ∑ s ∈ full, sInf {d : ℕ | d ∈ k.divisors ∧ primeSignature d = s}
      k * (psigma k / (2*k-B)) = 2*m) →
    (∀ q : ℕ, q.Prime → q ∣ m → m.factorization q ≤ m.factorization m.minFac) →
    psigma m < 2*m →
    let A := ∑ s ∈ (m.divisors.image primeSignature).filter (fun s => 1 ∉ s),
      sInf {d : ℕ | d ∈ m.divisors ∧ primeSignature d = s}
    2 * (2*m-psigma m) ≠ A

theorem main : H1 → H2 → OMA.R_oeis_a086469_R1.H1 := by
  obtain ⟨noThreePrimeSupport, leastPrimeCandidate, twoThreeOfCofactorMax⟩ := supportingFacts
  intro larger maximal n eligible hn hmin hsq hperfect
  have hn4 : 4 ≤ n.primeFactors.card := by
    have hn3 := Murthy.single_three hn hmin hsq
    by_contra! h
    exact noThreePrimeSupport hn hmin hsq (by omega) hperfect
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hn0 : n ≠ 0 := by omega
  obtain ⟨e,m,hpm,hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 p hp.ne_one
  have hm0 : m ≠ 0 := by intro h; exact hn0 (by simp [hnm,h])
  have he : e = 1 := by
    change n.factorization p = 1 at hmin
    rw [hnm,Nat.factorization_mul (pow_ne_zero e hp.ne_zero) hm0,hp.factorization_pow,
      Finsupp.add_apply,Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd hpm,
      add_zero] at hmin
    exact hmin
  rw [he,pow_one] at hnm
  have hpmem : p ∉ m.primeFactors := by
    intro h
    exact hpm (Nat.dvd_of_mem_primeFactors h)
  have hmcard : 3 ≤ m.primeFactors.card := by
    rw [hnm,Nat.primeFactors_mul hp.ne_zero hm0,hp.primeFactors,
      singleton_union,card_insert_of_notMem hpmem] at hn4
    omega
  have hm : 1 < m := by
    by_contra! hm
    have he : m = 1 := by omega
    simp [he] at hmcard
  have hleast : ∀ q ∈ m.primeFactors, p < q := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd : q ∣ n := (Nat.dvd_of_mem_primeFactors hq).trans (by rw [hnm]; exact dvd_mul_left _ _)
    exact lt_of_le_of_ne (Nat.minFac_le_of_dvd hqp.two_le hqd) (fun h => hpmem (h.symm ▸ hq))
  have hsquare {q : ℕ} (hq : q.Prime) (hqd : q*q ∣ n) : q*q ∣ m := by
    have hqpow : q^2 ∣ n := by simpa only [pow_two] using hqd
    have hqexp := (hq.pow_dvd_iff_le_factorization hn0).mp hqpow
    have hne : p ≠ q := by
      intro h
      rw [←h,show n.factorization p = 1 from hmin] at hqexp
      omega
    rw [hnm,Nat.factorization_mul hp.ne_zero hm0,hp.factorization,Finsupp.add_apply,
      Finsupp.single_eq_of_ne hne.symm,zero_add] at hqexp
    simpa only [pow_two] using (hq.pow_dvd_iff_le_factorization hm0).mpr hqexp
  have hsq' : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q*q ∣ m ∧ r*r ∣ m := by
    obtain ⟨q,r,hq,hr,hne,hqd,hrd⟩ := hsq
    exact ⟨q,r,hq,hr,hne,hsquare hq hqd,hsquare hr hrd⟩
  have hperfect' := (congrArg psigma hnm).symm.trans (hperfect.trans (congrArg (2*·) hnm))
  have htest : ∀ (q k : ℕ), q.Prime → 0 < k → (∀ t ∈ k.primeFactors, t < q) →
      q*k = p*m →
      let full := (k.divisors.image primeSignature).filter (fun s => s.card = k.primeFactors.card)
      let B := ∑ s ∈ full, sInf {d : ℕ | d ∈ k.divisors ∧ primeSignature d = s}
      k * (psigma k / (2*k-B)) = p*m := by
    intro q k hq hk hl he
    exact (eligible q k hq hk hl (he.trans hnm.symm)).trans hnm
  obtain ⟨hbelow,harith⟩ := leastPrimeCandidate hm0 hp hleast hperfect'
  by_cases hmax : ∀ q : ℕ, q.Prime → q ∣ m → m.factorization q ≤ m.factorization m.minFac
  · obtain ⟨hp2,hm3⟩ := twoThreeOfCofactorMax hm hp hleast hmax hperfect'
    exact maximal m hm hmcard hm3 hsq' (by simpa only [hp2] using htest) hmax hbelow
      (by simpa only [hp2] using harith)
  · push Not at hmax
    exact larger p m hp hm hleast hmcard hsq' htest hmax hbelow harith

end OMA.R_oeis_a086469_R1_H1_R2
