import OMAReductions.R_oeis_a086469_R1_H2_R1

-- Reduction oeis-a086469.R1.H2.R1.H2.R1 of step oeis-a086469.R1.H2.R1.H2
-- Credit: @Eloitor

/-!
# Removing one copy of each prime in Murthy's signature sum

Write m = R*t with R the product of the distinct primes of m. The full-support
sum is exactly R * psigma t. Multiplication by R increments all exponents
and fills the unused positions with ones, so it preserves the ordering of
representatives within corresponding signatures. In particular any solution
requires psigma t < 2*t and R ∣ psigma m.

There are at least two primes left in t. When there are just two, write
t = p^x * q^y with p the least prime of m and x < y. Geometric bounds
exclude odd p except for (3,5), where congruences at 3 and 5 conflict.
For p = 2 a pair of rows of the two-prime sum bounds q from below.
If q is the second smallest prime of m, then q divides 2^(x+2)-1.
Factoring this number leaves a Mersenne case and one small exception,
both excluded by bounds on the signature sums. When x = 1, all primes
above q that occur once can be stripped from the divisibility test.
The remaining squarefree factor divides 15. Five small kernel computations
and the recurrence exclude all those cases.

The surviving two-prime test is finite for each fixed x. The bounds on q
and P bound all primes of the squarefree factor w. A geometric recurrence
above the second largest exponent bounds y and removes it from the two
signature sums in the final equation. The same recurrence gives necessary
conditions in the case of at least three surviving primes.
-/

namespace OMA.R_oeis_a086469_R1_H2_R1_H2_R1

open OMA.S_oeis_a086469 Finset

lemma sig_card (x : ℕ) : (primeSignature x).card = x.primeFactors.card := by
  simp [primeSignature]

lemma sig_pos {x i : ℕ} (hi : i ∈ primeSignature x) : 0 < i := by
  obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hi
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)

lemma radical_sqfree (m : ℕ) : Squarefree (∏ p ∈ m.primeFactors, p) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun _ hp _ hq hpq ↦ ?_)
    fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).squarefree
  simp only [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq)).mpr hpq

-- Multiplication by the radical shifts the nonzero exponents and fills empty slots.
lemma sig_shift {R x : ℕ} (hsq : Squarefree R) (hx : x ≠ 0)
    (hsub : x.primeFactors ⊆ R.primeFactors) :
    primeSignature (R*x) =
      Multiset.replicate (R.primeFactors.card - (primeSignature x).card) 1 +
        (primeSignature x).map Nat.succ := by
  have split : R.primeFactors.val = (R.primeFactors \ x.primeFactors).val +
      x.primeFactors.val := by
    have hu : (R.primeFactors \ x.primeFactors).disjUnion x.primeFactors
        sdiff_disjoint = R.primeFactors := by
      rw [disjUnion_eq_union, sdiff_union_of_subset hsub]
    exact congrArg Finset.val hu.symm
  have h1 (p : ℕ) (hp : p ∈ R.primeFactors) : R.factorization p = 1 :=
    Nat.factorization_eq_one_of_squarefree hsq (Nat.prime_of_mem_primeFactors hp)
      (Nat.mem_primeFactors.mp hp).2.1
  rw [sig_card, ← card_sdiff_of_subset hsub]
  unfold primeSignature
  rw [Nat.support_factorization, Nat.primeFactors_mul hsq.ne_zero hx,
    union_eq_left.mpr hsub, split, Multiset.map_add, Multiset.map_map]
  congr 1
  · refine Eq.trans ?_ (Multiset.map_const (R.primeFactors \ x.primeFactors).val 1)
    apply Multiset.map_congr rfl
    intro p hp
    change p ∈ R.primeFactors \ x.primeFactors at hp
    obtain ⟨hpR,hpx⟩ := mem_sdiff.mp hp
    rw [Nat.factorization_mul hsq.ne_zero hx, Finsupp.add_apply, h1 p hpR,
      Finsupp.notMem_support_iff.mp (show p ∉ x.factorization.support from hpx)]
    rfl
  · apply Multiset.map_congr rfl
    intro p hp
    rw [Nat.factorization_mul hsq.ne_zero hx, Finsupp.add_apply, h1 p (hsub hp)]
    exact Nat.add_comm _ _

set_option maxHeartbeats 1200000 in
lemma full_shift {m R t : ℕ} (hm : m ≠ 0) (hR : R = ∏ p ∈ m.primeFactors, p)
    (ht : R*t = m) :
    (∑ s ∈ ((m.divisors.image primeSignature).filter (fun s => s.card = m.primeFactors.card)),
      sInf {d : ℕ | d ∈ m.divisors ∧ primeSignature d = s}) = R * psigma t := by
  classical
  have hsq : Squarefree R := hR.symm ▸ radical_sqfree m
  have hpf : R.primeFactors = m.primeFactors := by
    rw [hR, Nat.primeFactors_prod_primeFactors]
  have hpos : 0 < R := Nat.pos_of_ne_zero hsq.ne_zero
  have ht0 : t ≠ 0 := by intro h; rw [h,mul_zero] at ht; exact hm ht.symm
  let lift (s : Multiset ℕ) :=
    Multiset.replicate (R.primeFactors.card - s.card) 1 + s.map Nat.succ
  let rep (n : ℕ) (s : Multiset ℕ) := sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}
  have up {x : ℕ} (hx : x ∈ t.divisors) :
      R*x ∈ m.divisors ∧ primeSignature (R*x) = lift (primeSignature x) ∧
        (primeSignature (R*x)).card = m.primeFactors.card := by
    have hx0 := (Nat.pos_of_mem_divisors hx).ne'
    have hxm : R*x ∣ m := ht ▸ Nat.mul_dvd_mul_left R (Nat.mem_divisors.mp hx).1
    have hsub : x.primeFactors ⊆ R.primeFactors := by
      rw [hpf]
      exact Nat.primeFactors_mono ((dvd_mul_left x R).trans hxm) hm
    refine ⟨Nat.mem_divisors.mpr ⟨hxm, hm⟩, sig_shift hsq hx0 hsub, ?_⟩
    rw [sig_card, Nat.primeFactors_mul hsq.ne_zero hx0, union_eq_left.mpr hsub, hpf]
  have down {y : ℕ} (hy : y ∈ m.divisors)
      (hc : (primeSignature y).card = m.primeFactors.card) :
      ∃ x ∈ t.divisors, y = R*x := by
    rw [sig_card] at hc
    have hyd := (Nat.mem_divisors.mp hy).1
    have he := eq_of_subset_of_card_le (Nat.primeFactors_mono hyd hm) hc.ge
    have hRy : R ∣ y := by
      rw [hR, Nat.prod_primeFactors_dvd_iff (Nat.pos_of_mem_divisors hy).ne', he]
    obtain ⟨x,hx⟩ := hRy
    rw [hx, ← ht] at hyd
    exact ⟨x, Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left hpos hyd, ht0⟩, hx⟩
  have inj {s u : Multiset ℕ} (hs : s ∈ t.divisors.image primeSignature)
      (hu : u ∈ t.divisors.image primeSignature) (h : lift s = lift u) : s = u := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hs
    obtain ⟨y,_,rfl⟩ := mem_image.mp hu
    apply Multiset.ext.mpr
    intro i
    by_cases hi : i = 0
    · subst i
      have hz (a : ℕ) : 0 ∉ primeSignature a := fun e => (lt_irrefl 0) (sig_pos e)
      simp [Multiset.count_eq_zero_of_notMem, hz]
    have he := congrArg (Multiset.count (Nat.succ i)) h
    simpa [lift, Multiset.count_replicate, Multiset.count_map_eq_count' Nat.succ _
      Nat.succ_injective, hi] using he
  unfold psigma
  rw [Finset.mul_sum]
  symm
  refine sum_bij (fun s _ => lift s) ?_ (fun _ hs _ hu h => inj hs hu h) ?_ ?_
  · intro s hs
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    obtain ⟨hd,he,hc⟩ := up hx
    exact mem_filter.mpr ⟨mem_image.mpr ⟨_,hd,he⟩, he ▸ hc⟩
  · intro s hs
    obtain ⟨hs,hc⟩ := mem_filter.mp hs
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
    obtain ⟨x,hx,rfl⟩ := down hy hc
    exact ⟨_,mem_image_of_mem _ hx,(up hx).2.1.symm⟩
  · intro s hs
    change R * rep t s = rep m (lift s)
    obtain ⟨hx,hxs⟩ : rep t s ∈ t.divisors ∧ primeSignature (rep t s) = s :=
      Murthy.rep_mem hs
    obtain ⟨hd,he,hc⟩ := up hx
    rw [hxs] at he
    rw [he] at hc
    have hm' : lift s ∈ m.divisors.image primeSignature := mem_image.mpr ⟨_, hd, he⟩
    obtain ⟨hy,hys⟩ : rep m (lift s) ∈ m.divisors ∧ primeSignature (rep m (lift s)) = lift s :=
      Murthy.rep_mem hm'
    obtain ⟨z,hz,hzy⟩ := down hy (by rw [hys]; exact hc)
    rw [hzy, (up hz).2.1] at hys
    apply le_antisymm
    · rw [hzy]
      exact Nat.mul_le_mul_left R (Nat.sInf_le ⟨hz,inj (mem_image_of_mem _ hz) hs hys⟩)
    · exact Nat.sInf_le ⟨hd,he⟩

lemma sig_sum_pow {p : ℕ} (hp : p.Prime) (i : ℕ) :
    (primeSignature (p^i)).sum = i := by
  rw [Murthy.sig_pp hp]
  by_cases h : i = 0 <;> simp [h]

-- Pure powers of the least prime are always the cheapest in their signature.
lemma least_pow {m p i : ℕ} (hp : p.Prime) (hp0 : p = m.minFac)
    (hi : p^i ∈ m.divisors) :
    sInf {d : ℕ | d ∈ m.divisors ∧ primeSignature d = primeSignature (p^i)} = p^i := by
  let d := sInf {d : ℕ | d ∈ m.divisors ∧ primeSignature d = primeSignature (p^i)}
  obtain ⟨hd,hs⟩ : d ∈ m.divisors ∧ primeSignature d = primeSignature (p^i) :=
    Murthy.rep_mem (mem_image_of_mem _ hi)
  have he : ∑ r ∈ d.primeFactors, d.factorization r = i := by
    change (primeSignature d).sum = i
    rw [hs, sig_sum_pow hp]
  refine le_antisymm (Murthy.rep_le hi) ?_
  calc
    p^i = ∏ r ∈ d.primeFactors, p ^ d.factorization r := by
      rw [prod_pow_eq_pow_sum, he]
    _ ≤ ∏ r ∈ d.primeFactors, r ^ d.factorization r := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro r hr
      have hrm := (Nat.dvd_of_mem_primeFactors hr).trans (Nat.mem_divisors.mp hd).1
      rw [hp0]
      exact Nat.pow_le_pow_left (Nat.minFac_le_of_dvd
        (Nat.prime_of_mem_primeFactors hr).two_le hrm) _
    _ = d := (Nat.prod_primeFactors_pow_factorization (Nat.pos_of_mem_divisors hd).ne').symm

-- A representative omitting q cannot contain a larger prime whose exponent fits on q.
lemma no_skip {m d q r : ℕ} (hd : d ∈ m.divisors)
    (hmin : d ≤ sInf {x : ℕ | x ∈ m.divisors ∧ primeSignature x = primeSignature d})
    (hq : q.Prime) (hqd : ¬ q ∣ d) (hr : r ∈ d.primeFactors)
    (hqr : q < r) (hcap : m.factorization r ≤ m.factorization q) : False := by
  obtain ⟨hdm,hm⟩ := Nat.mem_divisors.mp hd
  obtain ⟨hrp,hrd,hd0⟩ := Nat.mem_primeFactors.mp hr
  obtain ⟨e,z,hrz,hez⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd0 r hrp.ne_one
  have hz : z ≠ 0 := by intro h; rw [h,mul_zero] at hez; exact hd0 hez
  have he : e ≠ 0 := by intro h; rw [h,pow_zero,one_mul] at hez; exact hrz (hez ▸ hrd)
  have hzd : z ∣ d := hez ▸ dvd_mul_left _ _
  have hpow : r^e ∣ m := (show r^e ∣ d from hez ▸ dvd_mul_right _ _).trans hdm
  have hqe : q^e ∣ m := (hq.pow_dvd_iff_le_factorization hm).mpr
    (((hrp.pow_dvd_iff_le_factorization hm).mp hpow).trans hcap)
  have hqz : ¬q ∣ z := fun h => hqd (h.trans hzd)
  have hnew : q^e*z ∣ m := ((hq.coprime_iff_not_dvd.mpr hqz).pow_left e).mul_dvd_of_dvd_of_dvd
    hqe (hzd.trans hdm)
  have hs : primeSignature (q^e*z) = primeSignature d := by
    rw [Murthy.sig_primeLayer hq hz he hqz, hez, Murthy.sig_primeLayer hrp hz he hrz]
  have hle : d ≤ q^e*z := hmin.trans (Nat.sInf_le ⟨Nat.mem_divisors.mpr ⟨hnew,hm⟩,hs⟩)
  rw [hez] at hle
  exact (not_lt_of_ge hle) (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hqr he)
    (Nat.pos_of_ne_zero hz))

set_option maxHeartbeats 900000 in
lemma second_obstruction {m p q : ℕ} (hp : p.Prime) (hp0 : p = m.minFac)
    (hq : q ∈ m.primeFactors) (hl : ∀ r ∈ m.primeFactors, r = p ∨ q ≤ r)
    (hmax : ∀ r ∈ m.primeFactors, q < r → m.factorization r ≤ m.factorization q)
    (hd : q ∣ psigma m) : q ∣ ∑ i ∈ range (m.factorization p + 1), p ^ i := by
  classical
  have hq0 := Nat.prime_of_mem_primeFactors hq
  have hm := (Nat.mem_primeFactors.mp hq).2.2
  let A := range (m.factorization p + 1)
  let f (i : ℕ) := primeSignature (p^i)
  let B := m.divisors.image primeSignature
  let rep (s : Multiset ℕ) := sInf {x : ℕ | x ∈ m.divisors ∧ primeSignature x = s}
  have powmem {i : ℕ} (hi : i ∈ A) : p^i ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨(hp.pow_dvd_iff_le_factorization hm).mpr
      (Nat.le_of_lt_succ (mem_range.mp hi)),hm⟩
  have hsub : A.image f ⊆ B := by
    intro s hs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    exact mem_image_of_mem _ (powmem hi)
  have hrest : q ∣ ∑ s ∈ B \ A.image f, rep s := by
    apply Finset.dvd_sum
    intro s hs
    obtain ⟨hsB,hsA⟩ := mem_sdiff.mp hs
    obtain ⟨hx,hxs⟩ : rep s ∈ m.divisors ∧ primeSignature (rep s) = s := Murthy.rep_mem hsB
    by_contra hqmiss
    have hsingle (r : ℕ) (hr : r ∈ (rep s).primeFactors) : r = p := by
      have hrm := Nat.primeFactors_mono (Nat.mem_divisors.mp hx).1 hm hr
      rcases hl r hrm with h|h
      · exact h
      have hqr : q < r := lt_of_le_of_ne h (by
        intro he; exact hqmiss (he.symm ▸ Nat.dvd_of_mem_primeFactors hr))
      exact (no_skip hx (by rw [hxs]) hq0 hqmiss hr hqr (hmax r hrm hqr)).elim
    have he : rep s = p ^ (rep s).factorization p := by
      refine (Nat.prod_primeFactors_pow_factorization (Nat.pos_of_mem_divisors hx).ne').trans ?_
      apply prod_eq_single p
      · exact fun r hr hne => (hne (hsingle r hr)).elim
      · intro h
        rw [Finsupp.notMem_support_iff.mp (show p ∉ (rep s).factorization.support from h),pow_zero]
    have hpow : p ^ (rep s).factorization p ∣ m := he ▸ (Nat.mem_divisors.mp hx).1
    apply hsA
    exact mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le
      ((hp.pow_dvd_iff_le_factorization hm).mp hpow)),(congrArg primeSignature he.symm).trans hxs⟩
  have hinj : Set.InjOn f A := by
    intro i _ j _ he
    exact (sig_sum_pow hp i).symm.trans ((congrArg Multiset.sum he).trans (sig_sum_pow hp j))
  have hsum : (∑ s ∈ A.image f, rep s) = ∑ i ∈ A, p^i := by
    rw [sum_image hinj]
    exact sum_congr rfl fun _ hi => least_pow hp hp0 (powmem hi)
  have hsplit := sum_sdiff hsub (f := rep)
  change q ∣ ∑ s ∈ B, rep s at hd
  rw [hsum] at hsplit
  rw [← hsplit] at hd
  exact (Nat.dvd_add_right hrest).mp hd

lemma geom_nat (q n : ℕ) (hq : 1 ≤ q) :
    (q-1)*(∑ i ∈ range n, q^i) + 1 = q^n := by
  simpa only [Nat.sub_add_cancel hq, mul_comm (q-1)] using geom_sum_mul_add (q-1) n

-- For a two-prime reduced cofactor, take its top row and its next corner.
lemma pair_lower {q x y : ℕ} (hq : q.Prime) (hq2 : 2 < q) (hxy : x < y)
    (hdef : psigma (2^x*q^y) < 2*(2^x*q^y)) : 2^x < q := by
  rw [Murthy.psigma_pair_sum Nat.prime_two hq hq2 hxy.le] at hdef
  let row := (range (x+1)).image (fun i => (i,y))
  let corner := (x,y-1)
  have hy : 0 < y := by omega
  have hn : corner ∉ row := by simp [row,corner]; omega
  have sub : insert corner row ⊆
      ((range (x+1)) ×ˢ (range (y+1))).filter (fun z => z.2 ≤ z.1 ∨ x < z.2) := by
    intro z hz
    rcases mem_insert.mp hz with he|hr
    · subst z; simp [corner]; omega
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
      simp [hi,hxy]
  have hl := lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => Nat.zero_le _)) hdef
  rw [sum_insert hn, show row = (range (x+1)).image (fun i => (i,y)) from rfl, sum_image (by
    intro i _ j _ he; exact (Prod.mk.inj he).1)] at hl
  change 2^x*q^(y-1) + (∑ i ∈ range (x+1), 2^i*q^y) < _ at hl
  rw [← sum_mul] at hl
  have hg := geom_nat 2 (x+1) (by decide)
  rw [pow_succ] at hg
  norm_num at hg
  have hpow : q^y = q^(y-1)*q := by rw [← pow_succ, Nat.sub_add_cancel hy]
  by_contra! h
  have hh := Nat.mul_le_mul_right (q^(y-1)) h
  nlinarith only [hl, hh, congrArg (fun z => z * q^y) hg, hpow]

lemma mersenne_factor {q x : ℕ} (hq : q.Prime) (hx : 0 < x)
    (hlt : 2^x < q) (hd : q ∣ ∑ i ∈ range (x+2), 2^i) :
    q+1 = 2^(x+2) ∨ (x=2 ∧ q=5) := by
  have hg := geom_nat 2 (x+2) (by decide)
  norm_num at hg
  obtain ⟨k,hk⟩ := hd
  rw [hk] at hg
  have h4 : 2^(x+2) = 4*2^x := by rw [pow_add]; ring
  have hk4 : k < 4 := by
    by_contra! h
    have := Nat.mul_le_mul_left q h
    omega
  interval_cases k
  · simp at hg; have : 0 < 2^x := by positivity
    omega
  · exact Or.inl (by simpa using hg)
  · omega
  · right
    obtain ⟨n,hn|hn⟩ := Nat.even_or_odd' (x+2)
    · have hfac : (2^n-1)*(2^n+1) = q*3 := by
        have hn0 : 1 ≤ 2^n := Nat.succ_le_of_lt (by positivity)
        rw [hn,mul_comm 2 n,pow_mul] at hg
        nlinarith [Nat.sub_add_cancel hn0]
      have hdiv : q ∣ (2^n-1)*(2^n+1) := hfac ▸ dvd_mul_right _ _
      have hqle : q ≤ 2^n+1 := by
        have hn2 : 2 ≤ n := by omega
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hn2
        rcases hq.dvd_mul.mp hdiv with h|h
        · exact le_trans (Nat.le_of_dvd (by omega) h) (by omega)
        · exact Nat.le_of_dvd (by omega) h
      have hnle : n ≤ 2 := by
        by_contra! h
        have h8 : 8 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) h
        have hs : 2^n - 1 + 1 = 2^n := by omega
        nlinarith
      have : x = 2 := by omega
      subst x
      norm_num at hg
      omega
    · have hm : 4^n ≡ 1 [MOD 3] := by
        simpa using (show 4 ≡ 1 [MOD 3] by decide).pow n
      change 4^n % 3 = 1 % 3 at hm
      rw [hn, pow_succ, pow_mul] at hg
      change q*3 + 1 = 4^n*2 at hg
      omega

lemma squarefree_bound (q w : ℕ) (hw : Squarefree w)
    (hbig : ∀ r ∈ w.primeFactors, q+2 ≤ r) :
    (q+1) * psigma w ≤ (q+2)*w := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    have hw0 := hw.ne_zero
    by_cases h : w = 1
    · subst w
      have := Murthy.psigma_le_divisors 1
      simp at this
      nlinarith
    have hr : w.minFac ∈ w.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime h, Nat.minFac_dvd w, hw0⟩
    have hrq := hbig _ hr
    obtain ⟨v,hv⟩ := Nat.minFac_dvd w
    have hvw : v ∣ w := hv ▸ dvd_mul_left _ _
    have hv0 := (hw.squarefree_of_dvd hvw).ne_zero
    have hlt : v < w := by nlinarith [Nat.pos_of_ne_zero hv0, Nat.mul_le_mul_right v hrq]
    have hrec := ih v hlt (hw.squarefree_of_dvd hvw)
      (fun r hr' => hbig r (Nat.primeFactors_mono hvw hw0 hr'))
    have hw' : Squarefree (w.minFac*v) := by rwa [← hv]
    have hsum := Murthy.square_add_prime (Nat.minFac_prime h) hw'
    rw [← hv] at hsum
    nlinarith [Nat.mul_le_mul_right v hrq]

lemma geom_bound (q b : ℕ) (hq : 1 ≤ q) :
    (q-1)*(∑ j ∈ range (b+1), q^j) ≤ q*q^b := by
  have he := geom_nat q (b+1) hq
  rw [pow_succ, mul_comm (q^b)] at he
  omega

lemma pow_upper {q w : ℕ} (b : ℕ) (hw : w ≠ 0) (hq : q.Prime) (hc : ¬q ∣ w) :
    (q-1) * psigma (q^b*w) ≤ q*q^b * psigma w := by
  refine (Nat.mul_le_mul_left _ (Murthy.psigma_mul_upper b hw hq hc)).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (geom_bound q b hq.one_le)

lemma two_upper {w : ℕ} (b : ℕ) (hw : w ≠ 0) (hc : ¬2 ∣ w) :
    psigma (2^b*w) ≤ (2^(b+1)-1)*psigma w := by
  have he := geom_nat 2 (b+1) (by decide)
  norm_num at he
  rw [← he, Nat.add_sub_cancel]
  exact Murthy.psigma_mul_upper b hw Nat.prime_two hc

-- In the Mersenne case the required prime would be too small to follow w.
set_option maxHeartbeats 1000000 in
lemma mersenne_bound {q x y w P : ℕ} (hq : q.Prime) (h2 : 2 < q) (he : q+1 = 2^(x+2))
    (hw : Squarefree w) (hbig : ∀ r ∈ w.primeFactors, q+2 ≤ r)
    (hP : q+3 ≤ P) :
    psigma (2^(x+1)*(q^(y+1)*w)) + P * (2*q*w) * psigma (2^x*q^y) <
      P * (2 * (2^(x+1)*(q^(y+1)*w))) := by
  have hw0 := hw.ne_zero
  have hc : ¬ q ∣ w := by
    intro h
    have := hbig q (Nat.mem_primeFactors.mpr ⟨hq,h,hw0⟩)
    omega
  have hcw : ¬ 2 ∣ w := by
    intro h
    have := hbig 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h,hw0⟩)
    omega
  have hcq (n : ℕ) : ¬ 2 ∣ q^n := fun h =>
    h2.ne ((Nat.dvd_prime hq).mp (Nat.prime_two.dvd_of_dvd_pow h) |>.resolve_left (by decide))
  have hcwq : ¬2 ∣ q^(y+1)*w := fun h =>
    (Nat.prime_two.dvd_mul.mp h).elim (hcq _) hcw
  have hscale : 2*2^(x+1) = q+1 := by rw [he, pow_succ 2 (x+1),mul_comm]
  have hq1 : 0 < q-1 := by omega
  have ht : (q+1) * psigma (2^x*q^y) ≤ 2*q*(2^x*q^y) := by
    have hsmall := two_upper x (pow_ne_zero y hq.ne_zero) (hcq y)
    have hgeom := pow_upper y one_ne_zero hq hq.not_dvd_one
    rw [mul_one] at hgeom
    have hunit := Murthy.psigma_le_divisors 1
    simp at hunit
    have hle : (q-1)*psigma (q^y) ≤ q*q^y := hgeom.trans (by simpa using Nat.mul_le_mul_left (q*q^y) hunit)
    have hs : 2*(2^(x+1)-1) = q-1 := by omega
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    calc
      _ ≤ 2*((q+1)*((2^(x+1)-1)*psigma (q^y))) := by gcongr
      _ = (q+1)*((q-1)*psigma (q^y)) := by rw [← hs]; ring
      _ ≤ (q+1)*(q*q^y) := by gcongr
      _ = _ := by rw [← hscale, pow_succ]; ring
  have hm : (q-1)*(q+1)*psigma (2^(x+1)*(q^(y+1)*w)) <
      (q-1)*2*P*(2^(x+1)*(q^(y+1)*w)) := by
    have hu := two_upper (x+1) (mul_ne_zero (pow_ne_zero (y+1) hq.ne_zero) hw0) hcwq
    rw [← he, Nat.add_sub_cancel] at hu
    have hpoly : q*q*(q+2) < (q-1)*P*(q+1) := by
      have hp := Nat.mul_le_mul_right (q+1) (Nat.mul_le_mul_left (q-1) hP)
      have hq3 : q = q-1+1 := by omega
      apply lt_of_lt_of_le _ hp
      nlinarith only [congrArg (fun z => z*(q+3)*(q+1)) hq3,
        show 3 ≤ q by omega, Nat.mul_le_mul_right q (show 3 ≤ q by omega)]
    calc
      _ ≤ (q-1)*(q+1)*(q*psigma (q^(y+1)*w)) := by gcongr
      _ = q*(q+1)*((q-1)*psigma (q^(y+1)*w)) := by ring
      _ ≤ q*(q+1)*(q*q^(y+1)*psigma w) := by
        exact Nat.mul_le_mul_left _ (pow_upper _ hw0 hq hc)
      _ = q*q*q^(y+1)*((q+1)*psigma w) := by ring
      _ ≤ q*q*q^(y+1)*((q+2)*w) :=
        Nat.mul_le_mul_left _ (squarefree_bound q w hw hbig)
      _ = q*q*(q+2)*(q^(y+1)*w) := by ring
      _ < (q-1)*P*(q+1)*(q^(y+1)*w) :=
        Nat.mul_lt_mul_of_pos_right hpoly (Nat.mul_pos (pow_pos hq.pos _) (Nat.pos_of_ne_zero hw0))
      _ = _ := by rw [← hscale]; ring
  rw [mul_assoc (q-1) (q+1), mul_assoc (q-1) 2, mul_assoc (q-1)] at hm
  have hh := Nat.lt_of_mul_lt_mul_left hm
  apply Nat.lt_of_mul_lt_mul_left (a := q+1)
  have ht' := Nat.mul_le_mul_left (P*(2*q*w)) ht
  rw [pow_succ 2 x, pow_succ q y] at hh ⊢
  nlinarith only [hh,ht']

lemma five_abundant {y : ℕ} (hy : 2 < y) : 2*(2^2*5^y) ≤ psigma (2^2*5^y) := by
  rw [Murthy.psigma_pair_sum Nat.prime_two (by decide : Nat.Prime 5) (by decide) hy.le]
  by_cases h : y = 3
  · subst y; decide
  let A := range 3 ×ˢ ({y-1,y} : Finset ℕ)
  have hsub : A ⊆ ((range (2+1)) ×ˢ (range (y+1))).filter
      (fun z => z.2 ≤ z.1 ∨ 2 < z.2) := by
    rintro ⟨i,j⟩ hij
    simp [A] at hij
    simp
    omega
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))
  have hne : y-1 ≠ y := by omega
  unfold A
  rw [sum_product]
  simp only [sum_insert (show y-1 ∉ ({y} : Finset ℕ) by simp [hne]), sum_singleton,
    sum_range_succ, sum_range_zero]
  have hpow : 5^y = 5^(y-1)*5 := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ y)]
  norm_num
  nlinarith [Nat.zero_le (5^(y-1))]

lemma odd_product {p q w : ℕ} (a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3 ≤ p) (hq7 : 7 ≤ q) (hpq : p < q)
    (hw : w ≠ 0) (hpw : ¬p ∣ w) (hqw : ¬q ∣ w) :
    4*psigma (p^a*(q^b*w)) ≤ 7*(p^a*q^b)*psigma w := by
  have hc : ¬p ∣ q^b*w := by
    intro hd
    have := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hd).resolve_right hpw)
    exact hpq.ne (((Nat.dvd_prime hq).mp this).resolve_left hp.ne_one)
  have f := pow_upper a (mul_ne_zero (pow_ne_zero b hq.ne_zero) hw) hp hc
  have g := pow_upper b hw hq hqw
  have u : 2*psigma (p^a*(q^b*w)) ≤ 3*p^a*psigma (q^b*w) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < p-1 by omega)
    have h : 2*p ≤ 3*(p-1) := by omega
    nlinarith only [Nat.mul_le_mul_left 2 f, Nat.mul_le_mul_right (p^a*psigma (q^b*w)) h]
  have v : 6*psigma (q^b*w) ≤ 7*q^b*psigma w := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < q-1 by omega)
    have h : 6*q ≤ 7*(q-1) := by omega
    nlinarith only [Nat.mul_le_mul_left 6 g, Nat.mul_le_mul_right (q^b*psigma w) h]
  nlinarith only [u, Nat.mul_le_mul_left (p^a) v]

lemma odd_large {p q w P x y : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3 ≤ p) (hq7 : 7 ≤ q) (hpq : p < q)
    (hw : Squarefree w) (hpw : ¬p ∣ w) (hqw : ¬q ∣ w)
    (hP : P.Prime) (hPq : q < P) :
    psigma (p^(x+1)*(q^(y+1)*w)) + P * (p*q*w) * psigma (p^x*q^y) <
      P * (2 * (p^(x+1)*(q^(y+1)*w))) := by
  have hP11 : 11 ≤ P := by
    by_contra! h
    have hp8 : 8 ≤ P := by omega
    interval_cases P <;> norm_num at hP
  have h1 := odd_product x y hp hq hp3 hq7 hpq one_ne_zero hp.not_dvd_one hq.not_dvd_one
  have hunit := Murthy.psigma_le_divisors 1
  simp at hunit
  rw [mul_one] at h1
  have ht : 4 * psigma (p^x*q^y) ≤ 7*(p^x*q^y) := h1.trans (by simpa using Nat.mul_le_mul_left (7*(p^x*q^y)) hunit)
  have h2 := odd_product (x+1) (y+1) hp hq hp3 hq7 hpq hw.ne_zero hpw hqw
  have hm : 8 * psigma (p^(x+1)*(q^(y+1)*w)) ≤ 21*(p^(x+1)*(q^(y+1)*w)) := by
    nlinarith only [h2, Nat.mul_le_mul_left (p^(x+1)*q^(y+1)) (Murthy.squarefree_ratio w hw)]
  have hw0 := Nat.pos_of_ne_zero hw.ne_zero
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hpos : 0 < p^x*p*(q^y*q*w) := by positivity
  have ht' := Nat.mul_le_mul_left (P*(p*q*w)) ht
  rw [pow_succ p x, pow_succ q y] at hm ⊢
  nlinarith only [hm,ht',Nat.mul_le_mul_right (p^x*p*(q^y*q*w)) hP11,hpos]

lemma single_factor {d q : ℕ} (hd : d ≠ 0) (hs : ∀ r ∈ d.primeFactors, r = q) :
    d = q ^ d.factorization q := by
  refine (Nat.prod_primeFactors_pow_factorization hd).trans ?_
  apply prod_eq_single q
  · exact fun r hr hne => (hne (hs r hr)).elim
  · intro h
    rw [Finsupp.notMem_support_iff.mp (show q ∉ d.factorization.support from h),pow_zero]

-- With a unique exponent above the first, the terms left modulo p are explicit.
set_option maxHeartbeats 1500000 in
lemma high_obstruction {m p q a b : ℕ} (hm : m ≠ 0)
    (hp : p.Prime) (hp0 : p = m.minFac) (hq : q.Prime) (hpq : p < q)
    (ha : m.factorization p = a) (hb : m.factorization q = b)
    (hmax : ∀ r ∈ m.primeFactors, r ≠ q → m.factorization r ≤ a)
    (hd : p ∣ psigma m) :
    p ∣ 1 + ∑ j ∈ range (b-a), q^(a+1+j) := by
  classical
  let g (j : ℕ) := a+1+j
  let A := insert 0 ((range (b-a)).image g)
  let f (i : ℕ) := primeSignature (q^i)
  let B := m.divisors.image primeSignature
  let rep (s : Multiset ℕ) := sInf {x : ℕ | x ∈ m.divisors ∧ primeSignature x = s}
  have ind (i : ℕ) : i ∈ A ↔ i = 0 ∨ a < i ∧ i ≤ b := by
    simp only [A,mem_insert,mem_image,mem_range,g]
    constructor
    · rintro (h|⟨j,hj,h⟩) <;> omega
    · rintro (h|h)
      · exact Or.inl h
      · exact Or.inr ⟨i-(a+1),by omega,by omega⟩
  have powmem {i : ℕ} (hi : i ∈ A) : q^i ∈ m.divisors := by
    have := (ind i).mp hi
    exact Nat.mem_divisors.mpr ⟨(hq.pow_dvd_iff_le_factorization hm).mpr (by omega),hm⟩
  have hsub : A.image f ⊆ B := by
    intro s hs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    exact mem_image_of_mem _ (powmem hi)
  have hrep {i : ℕ} (hi : i ∈ A) : rep (f i) = q^i := by
    obtain ⟨hx,hxs⟩ : rep (f i) ∈ m.divisors ∧ primeSignature (rep (f i)) = f i :=
      Murthy.rep_mem (hsub (mem_image_of_mem _ hi))
    have hx0 := Nat.pos_of_mem_divisors hx
    rcases (ind i).mp hi with h|h
    · have hle : rep (f i) ≤ q^i := Murthy.rep_le (powmem hi)
      rw [h] at hx0
      rw [h,pow_zero] at hle ⊢
      omega
    have hs : primeSignature (rep (f i)) = i ::ₘ 0 := by
      rw [hxs]
      simp only [f,Murthy.sig_pp hq,if_neg (show i ≠ 0 by omega)]
    have he := single_factor (q := q) hx0.ne' (by
      intro r hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hrm := Nat.primeFactors_mono (Nat.mem_divisors.mp hx).1 hm hr
      have hi' : (rep (f i)).factorization r ∈ primeSignature (rep (f i)) :=
        Multiset.mem_map.mpr ⟨r, hr, rfl⟩
      rw [hs] at hi'
      have hre : (rep (f i)).factorization r = i := by simpa using hi'
      have hrle : (rep (f i)).factorization r ≤ m.factorization r :=
        (hrp.pow_dvd_iff_le_factorization hm).mp
          (((hrp.pow_dvd_iff_le_factorization hx0.ne').mpr le_rfl).trans
            (Nat.mem_divisors.mp hx).1)
      by_contra hne
      have := hmax r hrm hne
      omega)
    have hh := congrArg (fun z => (primeSignature z).sum) he
    change (primeSignature (rep (f i))).sum = (primeSignature (q^_)).sum at hh
    rw [hs,sig_sum_pow hq] at hh
    simpa using he.trans (congrArg (fun k => q^k) hh.symm)
  have hrest : p ∣ ∑ s ∈ B \ A.image f, rep s := by
    apply Finset.dvd_sum
    intro s hs
    obtain ⟨hsB,hsA⟩ := mem_sdiff.mp hs
    obtain ⟨hx,hxs⟩ : rep s ∈ m.divisors ∧ primeSignature (rep s) = s := Murthy.rep_mem hsB
    by_contra hmiss
    have hx0 := (Nat.pos_of_mem_divisors hx).ne'
    have he := single_factor (q := q) hx0 (by
      intro r hr
      have hrm := Nat.primeFactors_mono (Nat.mem_divisors.mp hx).1 hm hr
      have hpr : p < r := lt_of_le_of_ne (by
        rw [hp0]
        exact Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hr).two_le
          (Nat.dvd_of_mem_primeFactors hrm)) (by
        intro h; exact hmiss (h.symm ▸ Nat.dvd_of_mem_primeFactors hr))
      by_contra hne
      exact no_skip hx (by rw [hxs]) hp hmiss hr hpr (ha.symm ▸ hmax r hrm hne))
    let i := (rep s).factorization q
    have hi : i ≤ b := by
      rw [← hb]
      exact (hq.pow_dvd_iff_le_factorization hm).mp (he ▸ (Nat.mem_divisors.mp hx).1)
    have hiA : i ∈ A := by
      apply (ind i).mpr
      by_cases h : i = 0
      · exact Or.inl h
      refine Or.inr ⟨?_,hi⟩
      by_contra! hle
      have hl : p^i ∈ m.divisors :=
        Nat.mem_divisors.mpr ⟨(hp.pow_dvd_iff_le_factorization hm).mpr (by omega),hm⟩
      have hs' : primeSignature (p^i) = s := by
        rw [← hxs, he, Murthy.sig_pp hp, Murthy.sig_pp hq]
      have hbound : rep s ≤ p^i := Nat.sInf_le ⟨hl,hs'⟩
      exact (not_lt_of_ge hbound) (show p^i < rep s from
        lt_of_lt_of_eq (Nat.pow_lt_pow_left hpq h) he.symm)
    exact hsA (mem_image.mpr ⟨i,hiA,(congrArg primeSignature he.symm).trans hxs⟩)
  have hinj : Set.InjOn f A := by
    intro i _ j _ he
    exact (sig_sum_pow hq i).symm.trans ((congrArg Multiset.sum he).trans (sig_sum_pow hq j))
  have hsum : (∑ s ∈ A.image f, rep s) = 1 + ∑ j ∈ range (b-a), q^(a+1+j) := by
    rw [sum_image hinj]
    refine (sum_congr rfl fun _ hi => hrep hi).trans ?_
    have hn : 0 ∉ (range (b-a)).image g := by
      intro h; obtain ⟨j,_,hj⟩ := mem_image.mp h; unfold g at hj; omega
    unfold A
    rw [sum_insert hn, pow_zero, sum_image (by
      intro i _ j _ he; unfold g at he; omega)]
  have he := sum_sdiff hsub (f := rep)
  change p ∣ ∑ s ∈ B, rep s at hd
  rw [hsum] at he
  rw [← he] at hd
  exact (Nat.dvd_add_right hrest).mp hd

lemma three_five {a b : ℕ} (h5 : 5 ∣ ∑ i ∈ range (a+1), 3^i)
    (h3 : 3 ∣ 1 + ∑ j ∈ range (b-a), 5^(a+1+j)) : False := by
  have hgeom := geom_nat 3 (a+1) (by decide)
  obtain ⟨k,hk⟩ := h5
  rw [hk] at hgeom
  have h4 (n : ℕ) : 9^n % 5 = 1 ∨ 9^n % 5 = 4 := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have he : 5^(a+1) % 3 = 1 := by
    obtain ⟨n,hn|hn⟩ := Nat.even_or_odd' (a+1)
    · rw [hn,pow_mul]
      change 25^n ≡ 1 [MOD 3]
      simpa using (show 25 ≡ 1 [MOD 3] by decide).pow n
    · rw [hn,pow_succ,pow_mul] at hgeom
      change 2*(5*k)+1 = 9^n*3 at hgeom
      have := h4 n
      omega
  have hsum (n : ℕ) : 3 ∣ (1 + ∑ j ∈ range n, 5^(a+1+j)) ↔ False := by
    have hg := geom_nat 5 n (by decide)
    have hmod : 5^n % 3 ≠ 0 := by
      intro h
      exact (by decide : ¬3 ∣ 5) ((by decide : Nat.Prime 3).dvd_of_dvd_pow
        (Nat.dvd_of_mod_eq_zero h))
    have hshift : (∑ j ∈ range n, 5^(a+1+j)) = 5^(a+1)*(∑ j ∈ range n, 5^j) := by
      rw [Finset.mul_sum]; exact sum_congr rfl fun j _ => pow_add _ _ _
    rw [hshift, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, he,one_mul,Nat.mod_mod,← Nat.add_mod]
    norm_num at hg
    refine iff_false_intro ?_
    intro h
    apply hmod
    rw [← hg]
    have heq (s : ℕ) : (4*s+1)%3 = (1+s)%3 := by omega
    rwa [heq]
  exact (hsum _).mp h3

lemma odd_gap {q a b : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (hd : 2 ∣ 1 + ∑ j ∈ range (b-a), q^(a+1+j)) : Odd (b-a) := by
  have ho := hq.odd_of_ne_two hq2.ne'
  have hsum (n : ℕ) : (∑ j ∈ range n, q^(a+1+j)) % 2 = n % 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, Nat.add_mod, ih, Nat.odd_iff.mp (show Odd (q^(a+1+n)) from ho.pow)]
      omega
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hsum] at hd
  rw [Nat.odd_iff]
  omega

lemma prime_gap {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p)
    (hpq : p < q) : p+2 ≤ q := by
  have hpodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2.ne')
  have := Nat.odd_iff.mp (hq.odd_of_ne_two (show q ≠ 2 by omega))
  omega

lemma support_pow_pair {t p q : ℕ} (ht : t ≠ 0) (hp : p ∈ t.primeFactors)
    (hq : q ∈ t.primeFactors) (hpq : p ≠ q) (hc : t.primeFactors.card < 3) :
    t = p^t.factorization p*q^t.factorization q := by
  have hsub : ({p,q} : Finset ℕ) ⊆ t.primeFactors := by
    intro r hr
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl <;> assumption
  have he := eq_of_subset_of_card_le hsub (by simp [hpq]; omega)
  exact (Nat.prod_primeFactors_pow_factorization ht).trans (by rw [← he]; simp [hpq])

lemma split_radical {R p q : ℕ} (hR : Squarefree R) (hp : p ∈ R.primeFactors)
    (hq : q ∈ R.primeFactors) (hpq : p < q) (hc : 3 ≤ R.primeFactors.card) :
    ∃ w : ℕ, R = p*q*w ∧ Squarefree w ∧ 1 < w ∧ ¬ p ∣ w ∧ ¬ q ∣ w := by
  have hs : ({p,q} : Finset ℕ) ⊆ R.primeFactors := by
    intro r hr
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl <;> assumption
  let S := R.primeFactors \ {p,q}
  let w := ∏ r ∈ S, r
  have hpf : w.primeFactors = S := Nat.primeFactors_prod fun _ h =>
    Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1
  have he : R = p*q*w := by
    have hu := Finset.prod_sdiff hs (f := fun i => i)
    rw [Nat.prod_primeFactors_of_squarefree hR] at hu
    simpa [w,S,hpq.ne,mul_comm] using hu.symm
  have hw : Squarefree w := hR.squarefree_of_dvd (he ▸ dvd_mul_left _ _)
  have hc' : 0 < w.primeFactors.card := by
    rw [hpf, card_sdiff_of_subset hs]
    simp [hpq.ne]
    omega
  refine ⟨w,he,hw,Nat.nonempty_primeFactors.mp (Finset.card_pos.mp hc'),?_,?_⟩
  · intro hd
    have := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,hd,hw.ne_zero⟩
    simp [hpf,S] at this
  · intro hd
    have := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,hd,hw.ne_zero⟩
    simp [hpf,S] at this

-- Necessary upper bound for q from the size of the deficit.
set_option maxHeartbeats 900000 in
lemma q_bound {q w x y P : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (hw : Squarefree w) (h2w : ¬2 ∣ w) (hqw : ¬q ∣ w)
    (hP : q < P)
    (he : psigma (2^(x+1)*(q^(y+1)*w)) + P * (2*q*w) * psigma (2^x*q^y) =
      P * (2 * (2^(x+1)*(q^(y+1)*w)))) :
    q < 5*2^x ∧ P*q ≤ 3*q*2^x + P*2^(x+1) ∧
      (psigma (2^x*q^y) < 2*(2^x*q^y) → P ≤ 3*q*(2^x*q^y)) := by
  have hcq (n : ℕ) : ¬ 2 ∣ q^n := fun h =>
    hq2.ne ((Nat.dvd_prime hq).mp (Nat.prime_two.dvd_of_dvd_pow h) |>.resolve_left (by decide))
  have hcwq : ¬2 ∣ q^(y+1)*w := fun h =>
    (Nat.prime_two.dvd_mul.mp h).elim (hcq _) h2w
  have hw0 := hw.ne_zero
  have ht : (q-1)*psigma (2^x*q^y) ≤ (2^(x+1)-1)*(q*q^y) := by
    have hu := Nat.mul_le_mul_left (q-1) (two_upper x (pow_ne_zero y hq.ne_zero) (hcq y))
    have hg := pow_upper y one_ne_zero hq hq.not_dvd_one
    rw [mul_one] at hg
    have hunit := Murthy.psigma_le_divisors 1
    simp at hunit
    have hle : (q-1)*psigma (q^y) ≤ q*q^y :=
      hg.trans (by simpa using Nat.mul_le_mul_left (q*q^y) hunit)
    nlinarith only [hu, Nat.mul_le_mul_left (2^(x+1)-1) hle]
  have hm : (q-1)*psigma (2^(x+1)*(q^(y+1)*w)) ≤ 3*q*(2^(x+1)*(q^(y+1)*w)) := by
    have hu := pow_upper (x+1) (mul_ne_zero (pow_ne_zero (y+1) hq.ne_zero) hw0)
      Nat.prime_two hcwq
    norm_num at hu
    have hv := pow_upper (y+1) hw0 hq hqw
    nlinarith only [Nat.mul_le_mul_left (q-1) hu, Nat.mul_le_mul_left (2*2^(x+1)) hv,
      Nat.mul_le_mul_left (2^(x+1)*q*q^(y+1)) (Murthy.squarefree_ratio w hw)]
  have hs : P*q ≤ 3*q*2^x + P*2^(x+1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*q*q^y*w by
      have := hq.pos; have := Nat.pos_of_ne_zero hw0; positivity)
    have hscale := congrArg (fun z => (q-1)*z) he
    have h1 : 2^(x+1)-1+1 = 2^(x+1) := Nat.sub_add_cancel (by
      exact Nat.succ_le_of_lt (by positivity))
    have h2 := congrArg (fun z => P*(2*q*w)*z*(q*q^y)) h1
    have h3 := congrArg (fun z => P*(2*q*w)*z*q^y*2^(x+1)) (Nat.sub_add_cancel (show 1 ≤ q by omega))
    have h4 := congrArg (fun z => 3*q*z*(q^(y+1)*w)) (pow_succ 2 x)
    rw [pow_succ q y] at hm hscale h4
    nlinarith only [hm,hscale,h2,h3,h4,Nat.mul_le_mul_left (P*(2*q*w)) ht]
  refine ⟨?_, hs, ?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a := P)
    rw [pow_succ] at hs
    nlinarith only [hs,Nat.mul_lt_mul_of_pos_right hP (show 0 < 2^x by positivity)]
  · intro hd
    have hc : 2^(x+1)*(q^(y+1)*w) = (2*q*w)*(2^x*q^y) := by
      rw [pow_succ,pow_succ]; ring
    let m := 2^(x+1)*(q^(y+1)*w)
    have hu : psigma m ≤ 3*q*m := by
      exact (Nat.le_mul_of_pos_left _ (show 0 < q-1 by omega)).trans hm
    have hpos : 0 < 2*q*w := Nat.mul_pos (Nat.mul_pos (by decide) hq.pos)
      (Nat.pos_of_ne_zero hw0)
    apply Nat.le_of_mul_le_mul_left _ hpos
    unfold m at hu
    rw [hc] at hu he
    nlinarith only [hu, he, Nat.mul_le_mul_left (P*(2*q*w)) (Nat.succ_le_of_lt hd)]

-- Above the highest multiplicity in M, a new exponent can only occur at q.
set_option maxHeartbeats 1300000 in
lemma add_top_layer {M q a : ℕ} (hm : M ≠ 0) (hq : q.Prime) (hc : ¬q ∣ M)
    (hmax : ∀ r : ℕ, M.factorization r ≤ a) :
    psigma (q^(a+1)*M) = psigma (q^a*M) + q^(a+1)*psigma M := by
  classical
  let L := q^a*M
  let N := q^(a+1)*M
  let S (n : ℕ) := n.divisors.image primeSignature
  let rep (n : ℕ) (s : Multiset ℕ) := sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}
  let f := Multiset.cons (a+1)
  have hl : L ≠ 0 := mul_ne_zero (pow_ne_zero _ hq.ne_zero) hm
  have hn : N ≠ 0 := mul_ne_zero (pow_ne_zero _ hq.ne_zero) hm
  have hln : L ∣ N := mul_dvd_mul (pow_dvd_pow q (by omega : a ≤ a+1)) dvd_rfl
  have small {s : Multiset ℕ} (hs : s ∈ S L) : a+1 ∉ s := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hs
    intro he
    obtain ⟨r,hr,he⟩ := Multiset.mem_map.mp he
    have hle := (Nat.factorization_le_iff_dvd (Nat.pos_of_mem_divisors hd).ne' hl).mpr
      (Nat.mem_divisors.mp hd).1
    have hh := Finsupp.le_def.mp hle r
    unfold L at hh
    rw [Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hm,hq.factorization_pow,
      Finsupp.add_apply] at hh
    by_cases hrq : r = q
    · subst r
      rw [Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd hc] at hh
      omega
    · rw [Finsupp.single_eq_of_ne hrq] at hh
      have := hmax r
      omega
  have split {d : ℕ} (hd : d ∈ N.divisors) :
      d ∈ L.divisors ∨ ∃ z ∈ M.divisors, d = q^(a+1)*z ∧ primeSignature d = f (primeSignature z) := by
    obtain ⟨u,z,hu,hz,he⟩ := exists_dvd_and_dvd_of_dvd_mul
      (show d ∣ q^(a+1)*M from (Nat.mem_divisors.mp hd).1)
    obtain ⟨i,hi,hu⟩ := (Nat.dvd_prime_pow hq).mp hu
    subst u
    by_cases h : i ≤ a
    · exact Or.inl (Nat.mem_divisors.mpr ⟨he ▸ mul_dvd_mul (pow_dvd_pow q h) hz,hl⟩)
    have hi' : i = a+1 := by omega
    subst i
    have hz' := Nat.mem_divisors.mpr ⟨hz,hm⟩
    refine Or.inr ⟨z,hz',he,?_⟩
    rw [he]
    exact Murthy.sig_primeLayer hq (Nat.pos_of_mem_divisors hz').ne' (by omega)
      (fun h => hc (h.trans hz))
  have lift {z : ℕ} (hz : z ∈ M.divisors) : q^(a+1)*z ∈ N.divisors ∧
      primeSignature (q^(a+1)*z) = f (primeSignature z) :=
    ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp hz).1,hn⟩,
      Murthy.sig_primeLayer hq (Nat.pos_of_mem_divisors hz).ne' (by omega)
        (fun h => hc (h.trans (Nat.mem_divisors.mp hz).1))⟩
  have hunion : S N = S L ∪ (S M).image f := by
    ext s
    constructor
    · intro hs
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hs
      rcases split hd with h|⟨z,hz,_,he⟩
      · exact mem_union_left _ (mem_image_of_mem _ h)
      · exact mem_union_right _ (mem_image.mpr ⟨_,mem_image_of_mem _ hz,he.symm⟩)
    · intro hs
      rcases mem_union.mp hs with h|h
      · obtain ⟨d,hd,rfl⟩ := mem_image.mp h
        exact mem_image_of_mem _ (Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans hln,hn⟩)
      · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
        obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
        exact mem_image.mpr ⟨_,(lift hz).1,(lift hz).2⟩
  have hf (s : Multiset ℕ) : f s ∉ S L := fun h =>
    small h (Multiset.mem_cons_self _ _)
  have hdis : Disjoint (S L) ((S M).image f) := by
    apply Finset.disjoint_left.mpr
    intro s hs ht
    obtain ⟨t,_,rfl⟩ := mem_image.mp ht
    exact hf t hs
  change (∑ s ∈ S N, rep N s) = (∑ s ∈ S L, rep L s) + q^(a+1)*(∑ s ∈ S M, rep M s)
  rw [hunion,sum_union hdis,sum_image (fun _ _ _ _ h => (Multiset.cons_inj_right _).mp h),
    Finset.mul_sum]
  congr 1
  · apply sum_congr rfl
    intro s hs
    refine le_antisymm (Murthy.rep_le_of_dvd hln hn hs) ?_
    have hsn : s ∈ S N := hunion ▸ mem_union_left _ hs
    obtain ⟨hd,he⟩ : rep N s ∈ N.divisors ∧ primeSignature (rep N s) = s :=
      Murthy.rep_mem hsn
    rcases split hd with h|⟨z,_,_,hz⟩
    · exact Nat.sInf_le ⟨h,he⟩
    · exact (hf _ ((he.symm.trans hz) ▸ hs)).elim
  · apply sum_congr rfl
    intro s hs
    obtain ⟨hz,he⟩ : rep M s ∈ M.divisors ∧ primeSignature (rep M s) = s :=
      Murthy.rep_mem hs
    have hsn : f s ∈ S N := hunion ▸ mem_union_right _ (mem_image_of_mem _ hs)
    obtain ⟨hd,hds⟩ : rep N (f s) ∈ N.divisors ∧ primeSignature (rep N (f s)) = f s :=
      Murthy.rep_mem hsn
    refine le_antisymm (Nat.sInf_le ⟨(lift hz).1, (lift hz).2.trans (congrArg f he)⟩) ?_
    rcases split hd with h|⟨z,hz',heq,hzsig⟩
    · exact (hf s (mem_image.mpr ⟨_,h,hds⟩)).elim
    · rw [heq]
      exact Nat.mul_le_mul_left _ (Nat.sInf_le ⟨hz',
        (Multiset.cons_inj_right _).mp (hzsig.symm.trans hds)⟩)

-- Clear the geometric denominator instead of using division on naturals.
lemma telescope {M q a b : ℕ} (hm : M ≠ 0) (hq : q.Prime) (hc : ¬q ∣ M)
    (hmax : ∀ r : ℕ, M.factorization r ≤ a) (hab : a ≤ b) :
    (q-1)*psigma (q^b*M) + q^(a+1)*psigma M =
      (q-1)*psigma (q^a*M) + q^(b+1)*psigma M := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    rw [add_top_layer hm hq hc (fun r => (hmax r).trans hab), pow_succ q (b+1)]
    have he := congrArg (fun z => z*q^(b+1)*psigma M) (Nat.sub_add_cancel hq.one_le)
    nlinarith only [ih,he]

lemma exponent_bound {M q a b : ℕ} (hm : M ≠ 0) (hq : q.Prime) (hc : ¬q ∣ M)
    (hmax : ∀ r : ℕ, M.factorization r ≤ a) (hab : a ≤ b)
    (hsol : psigma (q^b*M) = 2*(q^b*M)) :
    q^b ≤ q^(a+1)*psigma M := by
  have ht := telescope hm hq hc hmax hab
  rw [hsol] at ht
  have hu := Nat.mul_le_mul_left (q-1) (Murthy.psigma_mul_upper a hm hq hc)
  have he := congrArg (fun z => z*psigma M) (geom_nat q (a+1) hq.one_le)
  have hlt : (q-1)*psigma (q^a*M) < q^(a+1)*psigma M := by
    nlinarith only [he,hu,OMA.R_oeis_a086469_R1_H2_R1.positive_psigma hm]
  have hdiv : q^b ∣ q^(a+1)*psigma M - (q-1)*psigma (q^a*M) := by
    have hh : q^(a+1)*psigma M - (q-1)*psigma (q^a*M) =
        q^(b+1)*psigma M - (q-1)*(2*(q^b*M)) := by omega
    rw [hh]
    exact Nat.dvd_sub ((pow_dvd_pow q (show b ≤ b+1 by omega)).trans (dvd_mul_right _ _))
      ((((dvd_mul_right (q^b) M).trans (dvd_mul_left _ _))).trans (dvd_mul_left _ _))
  exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdiv).trans (Nat.sub_le _ _)

-- A unique top exponent also forces a divisibility test at the last tied level.
lemma truncated_dvd {M q a b : ℕ} (hm : M ≠ 0) (hq : q.Prime) (hc : ¬q ∣ M)
    (hmax : ∀ r : ℕ, M.factorization r ≤ a) (hab : a < b)
    (hsol : psigma (q^b*M) = 2*(q^b*M)) :
    q^(a+1) ∣ psigma (q^a*M) := by
  have ht := telescope hm hq hc hmax hab.le
  rw [hsol] at ht
  have hl : q^(a+1) ∣ (q-1)*(2*(q^b*M)) + q^(a+1)*psigma M :=
    dvd_add (((pow_dvd_pow q hab).trans (dvd_mul_right _ _)).trans
      ((dvd_mul_left _ _).trans (dvd_mul_left _ _))) (dvd_mul_right _ _)
  rw [ht] at hl
  have hright : q^(a+1) ∣ q^(b+1)*psigma M :=
    (pow_dvd_pow q (show a+1 ≤ b+1 by omega)).trans (dvd_mul_right _ _)
  have hc' : q.Coprime (q-1) := (Nat.coprime_self_sub_right hq.one_le).mpr (by simp)
  exact (hc'.pow_left _).dvd_of_dvd_mul_left ((Nat.dvd_add_left hright).mp hl)

lemma next_row {q x y : ℕ} (hq : q.Prime) (hq2 : 2 < q) (hxy : x+1 < y)
    (hdef : psigma (2^x*q^y) < 2*(2^x*q^y)) : 2^(x+1) < q := by
  rw [Murthy.psigma_pair_sum Nat.prime_two hq hq2 (by omega : x ≤ y)] at hdef
  let A := range (x+1) ×ˢ ({y-1,y} : Finset ℕ)
  have hsub : A ⊆ ((range (x+1)) ×ˢ (range (y+1))).filter
      (fun z => z.2 ≤ z.1 ∨ x < z.2) := by
    rintro ⟨i,j⟩ hij
    simp [A] at hij
    simp
    omega
  have hh := lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => Nat.zero_le _)) hdef
  have hne : y-1 ≠ y := by omega
  unfold A at hh
  rw [sum_product] at hh
  simp only [sum_insert (show y-1 ∉ ({y} : Finset ℕ) by simp [hne]), sum_singleton,
    ← mul_add, ← sum_mul] at hh
  have hg := geom_nat 2 (x+1) (by decide)
  norm_num at hg
  have hy : q^y = q^(y-1)*q := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ y)]
  have he : (∑ i ∈ range (x+1), 2^i) < q := by
    apply Nat.lt_of_mul_lt_mul_left (a := q^(y-1))
    rw [pow_succ] at hg
    nlinarith only [hh,hy,congrArg (fun z => z*q^y) hg]
  have ho := Nat.odd_iff.mp (hq.odd_of_ne_two hq2.ne')
  rw [pow_succ] at hg ⊢
  omega

lemma bound_y {x y q w P : ℕ} (hxy : x < y) (hq : q.Prime) (hq2 : 2 < q)
    (hw : Squarefree w) (h2w : ¬ 2 ∣ w) (hqw : ¬ q ∣ w)
    (hP : P.Prime) (hPq : q < P) (hwP : ∀ r ∈ w.primeFactors, r < P)
    (hsol : psigma (P*(2^(x+1)*(q^(y+1)*w))) = 2*(P*(2^(x+1)*(q^(y+1)*w)))) :
    let M := 2^(x+1)*(P*w)
    q^(y+1) ≤ q^(x+2)*psigma M ∧ q^(x+2) ∣ psigma (q^(x+1)*M) ∧
      (q-1)*(2*(q^(y+1)*M)) + q^(x+2)*psigma M =
        (q-1)*psigma (q^(x+1)*M) + q^(y+2)*psigma M := by
  have hw0 := hw.ne_zero
  have hPw : ¬ P ∣ w := fun h =>
    (lt_irrefl P) (hwP P (Nat.mem_primeFactors.mpr ⟨hP,h,hw0⟩))
  have h2P : ¬2 ∣ P := fun h => (show 2 ≠ P by omega)
    (((Nat.dvd_prime hP).mp h).resolve_left (by decide))
  have hqP : ¬q ∣ P := fun h => hPq.ne (((Nat.dvd_prime hP).mp h).resolve_left hq.ne_one)
  have hc : ¬q ∣ 2^(x+1)*(P*w) := by
    intro h
    rcases hq.dvd_mul.mp h with h|h
    · exact hq2.ne' (((Nat.dvd_prime Nat.prime_two).mp (hq.dvd_of_dvd_pow h)).resolve_left hq.ne_one)
    · exact (hq.dvd_mul.mp h).elim hqP hqw
  have h0 := mul_ne_zero hP.ne_zero hw0
  have hm := mul_ne_zero (show 2^(x+1) ≠ 0 by positivity) h0
  have hmax : ∀ r : ℕ, (2^(x+1)*(P*w)).factorization r ≤ x+1 := by
    intro r
    rw [Nat.factorization_mul (by positivity) h0,Nat.prime_two.factorization_pow,Finsupp.add_apply]
    by_cases hr : r = 2
    · subst r
      have h2 : ¬2 ∣ P*w := fun h => (Nat.prime_two.dvd_mul.mp h).elim h2P h2w
      rw [Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd h2]
    rw [Finsupp.single_eq_of_ne hr,zero_add,Nat.factorization_mul hP.ne_zero hw0,
      hP.factorization,Finsupp.add_apply]
    by_cases hrP : r = P
    · subst r; rw [Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd hPw]; omega
    rw [Finsupp.single_eq_of_ne hrP]
    have := (Nat.squarefree_iff_factorization_le_one hw0).mp hw r
    omega
  rw [← show q^(y+1)*(2^(x+1)*(P*w)) = P*(2^(x+1)*(q^(y+1)*w)) by ring] at hsol
  refine ⟨exponent_bound hm hq hc hmax (by omega) hsol,
    truncated_dvd hm hq hc hmax (by omega) hsol, ?_⟩
  have ht := telescope hm hq hc hmax (by omega : x+1 ≤ y+1)
  rwa [hsol] at ht

lemma remove_largest {n l : ℕ} (hn : n ≠ 0) (hl : l.Prime)
    (hmax : ∀ r ∈ n.primeFactors, r < l)
    (hd : ∀ r ∈ (l*n).primeFactors, r ∣ psigma (l*n)) :
    ∀ r ∈ n.primeFactors, r ∣ psigma n := by
  intro r hr
  have hm := Nat.primeFactors_mono (dvd_mul_left n l) (mul_ne_zero hl.ne_zero hn) hr
  have h := hd r hm
  let R := ∏ p ∈ n.primeFactors, p
  have hR : R*(n/R) = n := Nat.mul_div_cancel' (Nat.prod_primeFactors_dvd n)
  rw [(Murthy.adjoin_largest_prime hn hl hmax).1] at h
  dsimp only at h
  rw [full_shift hn (show R = _ from rfl) hR] at h
  have hrR : r ∣ R := Finset.dvd_prod_of_mem _ hr
  exact (Nat.dvd_add_left ((hrR.trans (dvd_mul_right _ _)).trans (dvd_mul_left _ _))).mp h

-- Strip all singly occurring primes larger than q, keeping the smaller ones.
set_option maxHeartbeats 850000 in
lemma strip_tail {q w A : ℕ} (ha : A ≠ 0) (hmax : ∀ r ∈ A.primeFactors, r ≤ q)
    (hw : Squarefree w) (hmid : ∃ r ∈ w.primeFactors, r < q)
    (hd : ∀ r ∈ (A*w).primeFactors, r ∣ psigma (A*w)) :
    ∃ v : ℕ, v ∣ w ∧ Squarefree v ∧ 1 < v ∧ (∀ r ∈ v.primeFactors, r ≤ q) ∧
      ∀ r ∈ (A*v).primeFactors, r ∣ psigma (A*v) := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    obtain ⟨r,hr,hrq⟩ := hmid
    have hne : w.primeFactors.Nonempty := ⟨r,hr⟩
    let l := w.primeFactors.max' hne
    have hl : l ∈ w.primeFactors := max'_mem _ _
    have hlp := Nat.prime_of_mem_primeFactors hl
    have hb (p : ℕ) (hp : p ∈ w.primeFactors) : p ≤ l := Finset.le_max' _ _ hp
    by_cases h : l ≤ q
    · exact ⟨w,dvd_rfl,hw,Nat.nonempty_primeFactors.mp hne,fun p hp => (hb p hp).trans h,hd⟩
    obtain ⟨z,hz⟩ := Nat.dvd_of_mem_primeFactors hl
    have hzw : z ∣ w := hz ▸ dvd_mul_left _ _
    have hsz := hw.squarefree_of_dvd hzw
    have hz0 := hsz.ne_zero
    have hlt : z < w := by nlinarith [Nat.pos_of_ne_zero hz0,hlp.two_le]
    have hn : ¬ l ∣ z :=
      hlp.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul (by rwa [← hz]))
    have hrz : r ∈ z.primeFactors := by
      have hpr := Nat.prime_of_mem_primeFactors hr
      have hrd := Nat.dvd_of_mem_primeFactors hr
      rw [hz] at hrd
      have hrl : ¬r ∣ l := by
        intro he
        have := ((Nat.dvd_prime hlp).mp he).resolve_left hpr.ne_one
        omega
      exact Nat.mem_primeFactors.mpr ⟨hpr,(hpr.dvd_mul.mp hrd).resolve_left hrl,hz0⟩
    have htop : ∀ p ∈ (A*z).primeFactors, p < l := by
      rw [Nat.primeFactors_mul ha hz0]
      intro p hp
      rcases mem_union.mp hp with hp|hp
      · exact lt_of_le_of_lt (hmax p hp) (by omega)
      · have hpw := Nat.primeFactors_mono hzw hw.ne_zero hp
        exact lt_of_le_of_ne (hb p hpw) (fun he => hn (he ▸ Nat.dvd_of_mem_primeFactors hp))
    rw [show A*w = l*(A*z) by rw [hz]; ring] at hd
    obtain ⟨v,hv,rest⟩ := ih z hlt hsz ⟨r,hrz,hrq⟩
      (remove_largest (mul_ne_zero ha hz0) hlp htop hd)
    exact ⟨v,hv.trans hzw,rest⟩

-- Evaluate small inputs by filtering the actual divisors, avoiding an
-- unbounded infimum. Every signature contributes exactly its least divisor.
lemma sum_minima (n : ℕ) :
    psigma n = ∑ d ∈ n.divisors.filter (fun d => ∀ e ∈ n.divisors,
      primeSignature e = primeSignature d → d ≤ e), d := by
  let rep (s : Multiset ℕ) := sInf {d : ℕ | d ∈ n.divisors ∧ primeSignature d = s}
  refine sum_bij (fun s _ => rep s) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro s hs
    obtain ⟨hd,hsig⟩ : rep s ∈ n.divisors ∧ primeSignature (rep s) = s := Murthy.rep_mem hs
    exact mem_filter.mpr ⟨hd, fun e he es => Nat.sInf_le ⟨he, es.trans hsig⟩⟩
  · intro s hs u hu he
    exact (Murthy.rep_mem hs).2.symm.trans ((congrArg primeSignature he).trans (Murthy.rep_mem hu).2)
  · intro d hd
    obtain ⟨hd,hmin⟩ := mem_filter.mp hd
    have hs := mem_image_of_mem primeSignature hd
    exact ⟨_,hs,le_antisymm (Murthy.rep_le hd) (hmin _ (Murthy.rep_mem hs).1 (Murthy.rep_mem hs).2)⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma core300 : psigma 300 = 515 := by
  rw [sum_minima]
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma core12 : psigma 12 = 25 := by
  rw [sum_minima]
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma core588 : psigma 588 = 935 := by
  rw [sum_minima]
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma core980 : psigma 980 = 1423 := by
  rw [sum_minima]
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma core2940 : psigma 2940 = 4469 := by
  rw [sum_minima]
  decide +kernel

set_option maxHeartbeats 900000 in
lemma no_small_core {q b v : ℕ} (hq : q.Prime) (hq2 : 2 < q) (hq10 : q < 10)
    (hb : 3 ≤ b) (hv : Squarefree v) (hv1 : 1 < v) (h2v : ¬2 ∣ v) (hqv : ¬q ∣ v)
    (hl : ∀ r ∈ v.primeFactors, r ≤ q)
    (hd : ∀ r ∈ (q^b*(4*v)).primeFactors, r ∣ psigma (q^b*(4*v))) : False := by
  have hcase : q = 3 ∨ q = 5 ∨ q = 7 := by
    interval_cases q <;> first | decide | norm_num at hq
  have hvd : v ∣ 15 := by
    have hu : v.primeFactors ⊆ Nat.primeFactors 15 := by
      intro r hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hr2 : r ≠ 2 := fun h => h2v (h ▸ Nat.dvd_of_mem_primeFactors hr)
      have hrq : r ≠ q := fun h => hqv (h ▸ Nat.dvd_of_mem_primeFactors hr)
      have hr3 := hrp.two_le
      have hb' := hl r hr
      have hr6 : r ≤ 6 := by omega
      apply Nat.mem_primeFactors.mpr
      refine ⟨hrp,?_,by decide⟩
      interval_cases r <;> first | decide | omega | norm_num at hrp
    exact (Nat.prod_primeFactors_of_squarefree hv) ▸
      (Nat.prod_primeFactors_dvd_iff (by decide : 15 ≠ 0)).mpr hu
  have hvcase : v = 3 ∨ v = 5 ∨ v = 15 := by
    have := Nat.le_of_dvd (by decide : 0 < 15) hvd
    interval_cases v <;> first | decide | norm_num at hvd
  have hq4 : ¬ q ∣ 4 := by
    rcases hcase with rfl|rfl|rfl <;> decide
  have hqM : ¬q ∣ 4*v := fun h => (hq.dvd_mul.mp h).elim hq4 hqv
  have hm : 4*v ≠ 0 := mul_ne_zero (by decide) hv.ne_zero
  have hmax : ∀ r : ℕ, (4*v).factorization r ≤ 2 := by
    intro r
    rw [Nat.factorization_mul (by decide) hv.ne_zero,show (4:ℕ) = 2^2 by rfl,
      Nat.prime_two.factorization_pow,Finsupp.add_apply]
    by_cases h : r = 2
    · subst r; rw [Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd h2v]
    rw [Finsupp.single_eq_of_ne h]
    have := hv.natFactorization_le_one r
    omega
  have hn := mul_ne_zero (pow_ne_zero b hq.ne_zero) hm
  have hqmem : q ∈ (q^b*(4*v)).primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq,(dvd_pow_self _ (by omega : b ≠ 0)).trans (dvd_mul_right _ _),hn⟩
  have hh := telescope hm hq hqM hmax (by omega : 2 ≤ b)
  rcases hcase with h|h|h
  · obtain ⟨r,hr⟩ := Nat.nonempty_primeFactors.mpr hv1
    have := (Nat.prime_of_mem_primeFactors hr).two_le
    have hrq := hl _ hr
    have hrd := Nat.dvd_of_mem_primeFactors hr
    have : r = 2 ∨ r = q := by omega
    rcases this with e|e
    · exact h2v (e ▸ hrd)
    · exact hqv (e ▸ hrd)
  · subst q
    have hv3 : v = 3 := by
      rcases hvcase with h|h|h
      · exact h
      · exact (hqv (by rw [h])).elim
      · exact (hqv (by rw [h]; decide)).elim
    subst v
    have h3 := hd 3 (Nat.mem_primeFactors.mpr ⟨by decide,
      (show 3 ∣ 4*3 by decide).trans (dvd_mul_left _ _),hn⟩)
    change 4*psigma (5^b*12) + 125*psigma 12 = 4*psigma 300 + 5^(b+1)*psigma 12 at hh
    rw [core300,core12] at hh
    have hnot : ¬3 ∣ 5^(b+1) := fun h' => (by decide : ¬3 ∣ 5)
      ((by decide : Nat.Prime 3).dvd_of_dvd_pow h')
    change 3 ∣ psigma (5^b*12) at h3
    omega
  · subst q
    have h7 := hd _ hqmem
    have hz : 7 ∣ 7^(b+1)*psigma (4*v) := (dvd_pow_self _ (by omega : b+1 ≠ 0)).trans
      (dvd_mul_right _ _)
    have hw : 7 ∣ 7^(2+1)*psigma (4*v) := (dvd_pow_self _ (by decide : 2+1 ≠ 0)).trans
      (dvd_mul_right _ _)
    have hz' : 7 ∣ psigma (7^2*(4*v)) := by omega
    rcases hvcase with rfl|rfl|rfl
    · change 7 ∣ psigma 588 at hz'; rw [core588] at hz'; omega
    · change 7 ∣ psigma 980 at hz'; rw [core980] at hz'; omega
    · change 7 ∣ psigma 2940 at hz'; rw [core2940] at hz'; omega

/-- Exactly two repeated primes remain, namely 2 and q. A prime strictly
between them divides w. Here x and y are the exponents after removing R. -/
def H1 : Prop :=
  ∀ (x y q w P : ℕ), 2 ≤ x → x < y → Odd (y-x) → q.Prime → 2^x < q → q < 5*2^x →
    Squarefree w → ¬ 2 ∣ w → ¬ q ∣ w → (∃ r ∈ w.primeFactors, r < q) →
    P.Prime → q < P → (∀ r ∈ w.primeFactors, r < P) →
    (∃ v : ℕ, v ∣ w ∧ 1 < v ∧ (∀ r ∈ v.primeFactors, r ≤ q) ∧
      ∀ r ∈ (q^(y+1)*(2^(x+1)*v)).primeFactors, r ∣ psigma (q^(y+1)*(2^(x+1)*v))) →
    P*q ≤ 3*q*2^x + P*2^(x+1) →
    (y = x+1 ∧ P ≤ 3*q*(2^x*q^(x+1)) ∨ 2^(x+1) < q ∧ P ≤ 3*q*2^x) →
    let M := 2^(x+1)*(P*w)
    q^(y+1) ≤ q^(x+2)*psigma M → q^(x+2) ∣ psigma (q^(x+1)*M) →
    (q-1)*(2*(q^(y+1)*M)) + q^(x+2)*psigma M ≠
      (q-1)*psigma (q^(x+1)*M) + q^(y+2)*psigma M

/-- At least three primes survive after removing one copy of every prime.
Both psigma values now involve unrestricted signature sums. -/
def H2 : Prop :=
  ∀ (R t P : ℕ), Squarefree R → t.primeFactors ⊆ R.primeFactors →
    3 ≤ t.primeFactors.card → R.minFac ∈ t.primeFactors →
    (∃ q ∈ t.primeFactors, t.factorization R.minFac < t.factorization q) →
    P.Prime → (∀ r ∈ R.primeFactors, r < P) →
    psigma t < 2*t → R ∣ psigma (R*t) →
    (∀ q ∈ R.primeFactors, R.minFac < q →
      (∀ r ∈ R.primeFactors, r = R.minFac ∨ q ≤ r) →
      (∀ r ∈ R.primeFactors, q < r → t.factorization r ≤ t.factorization q) →
      q ∣ ∑ i ∈ range (t.factorization R.minFac + 2), R.minFac^i) →
    (∀ M q a b : ℕ, M ≠ 0 → q.Prime → ¬ q ∣ M → q^b*M = P*(R*t) →
      (∀ r : ℕ, M.factorization r ≤ a) → a < b →
      q^b ≤ q^(a+1)*psigma M ∧ q^(a+1) ∣ psigma (q^a*M)) →
    psigma (R*t) ≠ P*R*(2*t - psigma t)

lemma top_tests {n : ℕ} (h : psigma n = 2*n) (M q a b : ℕ)
    (hm : M ≠ 0) (hq : q.Prime) (hc : ¬q ∣ M) (he : q^b*M = n)
    (hmax : ∀ r : ℕ, M.factorization r ≤ a) (hab : a < b) :
    q^b ≤ q^(a+1)*psigma M ∧ q^(a+1) ∣ psigma (q^a*M) := by
  rw [← he] at h
  exact ⟨exponent_bound hm hq hc hmax hab.le h, truncated_dvd hm hq hc hmax hab h⟩

set_option maxHeartbeats 1500000 in
lemma two_repeated (h1 : H1) {m R t p q P : ℕ} (hm : m ≠ 0) (hs : Squarefree R)
    (hpf : R.primeFactors = m.primeFactors) (hRt : R*t = m) (ht0 : t ≠ 0)
    (hcard : 3 ≤ m.primeFactors.card) (hc : t.primeFactors.card < 3)
    (hp0 : p = m.minFac) (hp : p ∈ t.primeFactors) (hq : q ∈ t.primeFactors)
    (hpq : p < q) (hxy : t.factorization p < t.factorization q)
    (hf : ∀ r ∈ m.primeFactors, m.factorization r = t.factorization r + 1)
    (hP : P.Prime) (hl : ∀ r ∈ m.primeFactors, r < P)
    (hd : psigma t < 2*t) (hdiv : R ∣ psigma m)
    (he : psigma m = P*R*(2*t - psigma t))
    (hsol : psigma (P*m) = 2*(P*m)) : False := by
  let x := t.factorization p
  let y := t.factorization q
  have hx : 0 < x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  change x < y at hxy
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hq' := Nat.prime_of_mem_primeFactors hq
  have hsub : t.primeFactors ⊆ m.primeFactors :=
    Nat.primeFactors_mono (hRt ▸ dvd_mul_left _ _) hm
  have hpR : p ∈ R.primeFactors := hpf.symm ▸ hsub hp
  have hqR : q ∈ R.primeFactors := hpf.symm ▸ hsub hq
  obtain ⟨w,hwR,hw,hw1,hpw,hqw⟩ :=
    split_radical hs hpR hqR hpq (by rw [hpf]; exact hcard)
  have ht : t = p^x*q^y := support_pow_pair ht0 hp hq hpq.ne hc
  have hmw : m = p^(x+1)*(q^(y+1)*w) := by
    rw [← hRt,hwR,ht,pow_succ,pow_succ]; ring
  have hwsub : w.primeFactors ⊆ m.primeFactors := by
    rw [← hpf]
    exact Nat.primeFactors_mono (hwR ▸ dvd_mul_left _ _) hs.ne_zero
  have he' : psigma (p^(x+1)*(q^(y+1)*w)) + P*(p*q*w)*psigma (p^x*q^y) =
      P*(2*(p^(x+1)*(q^(y+1)*w))) := by
    rw [← hmw,← hwR,← ht,he,← Nat.mul_add, Nat.sub_add_cancel hd.le,← hRt]
    ring
  have hPq := hl _ (hsub hq)
  have hrsmall : ∀ r ∈ m.primeFactors, r ≠ q → m.factorization r ≤ x+1 := by
    intro r hr hrq
    rw [hf _ hr]
    by_cases hrp : r = p
    · subst r; exact le_rfl
    have hrt : r ∉ t.primeFactors := by
      rw [ht, Nat.primeFactors_mul (pow_ne_zero _ hp'.ne_zero) (pow_ne_zero _ hq'.ne_zero),
        Nat.primeFactors_pow _ hx.ne', Nat.primeFactors_pow _ (show y ≠ 0 by omega),
        hp'.primeFactors, hq'.primeFactors]
      simp [hrp,hrq]
    rw [Finsupp.notMem_support_iff.mp (show r ∉ t.factorization.support from hrt)]
    omega
  have hfa : m.factorization p = x+1 := hf _ (hsub hp)
  have hfb : m.factorization q = y+1 := hf _ (hsub hq)
  have hhigh := high_obstruction hm hp' hp0 hq' hpq hfa hfb hrsmall
    ((Nat.dvd_of_mem_primeFactors hpR).trans hdiv)
  have second (hnext : ∀ r ∈ m.primeFactors, r = p ∨ q ≤ r) :
      q ∣ ∑ i ∈ range (x+2), p^i := by
    have hh := second_obstruction hp' hp0 (hsub hq) hnext
      (fun r hr hqr => (hrsmall r hr hqr.ne').trans (by omega))
      ((Nat.dvd_of_mem_primeFactors hqR).trans hdiv)
    rwa [hfa] at hh
  by_cases hp2 : p = 2
  · subst hp2
    rw [ht] at hd
    have hlow := pair_lower hq' hpq hxy hd
    by_cases hmiddle : ∃ r ∈ w.primeFactors, r < q
    · have hodd := odd_gap hq' hpq hhigh
      rw [Nat.add_sub_add_right] at hodd
      obtain ⟨hu,hsize,hbase⟩ := q_bound hq' hpq hw hpw hqw hPq he'
      have hcase : y = x+1 ∧ P ≤ 3*q*(2^x*q^(x+1)) ∨ 2^(x+1) < q ∧ P ≤ 3*q*2^x := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hxy) with heq|hgt
        · exact Or.inl ⟨heq.symm, by rw [show x+1 = y from heq]; exact hbase hd⟩
        · have hh := next_row hq' hpq hgt hd
          have hmul := Nat.mul_le_mul_left P (Nat.succ_le_of_lt hh)
          exact Or.inr ⟨hh,by nlinarith only [hmul,hsize]⟩
      have hwP : ∀ r ∈ w.primeFactors, r < P := fun r hr => hl r (hwsub hr)
      rw [hmw] at hsol
      obtain ⟨hyb,hydiv,hyform⟩ := bound_y hxy hq' hpq hw hpw hqw hP hPq hwP hsol
      let A := q^(y+1)*2^(x+1)
      have ha0 : A ≠ 0 := mul_ne_zero (pow_ne_zero _ hq'.ne_zero) (by positivity)
      have hA : ∀ r ∈ A.primeFactors, r ≤ q := by
        intro r hr
        unfold A at hr
        rw [Nat.primeFactors_mul (pow_ne_zero _ hq'.ne_zero) (by positivity),
          Nat.primeFactors_pow_succ, Nat.primeFactors_pow_succ,
          hq'.primeFactors, Nat.prime_two.primeFactors] at hr
        simp at hr
        omega
      have hAw : A*w = m := by unfold A; rw [hmw]; ring
      have hdivA : ∀ r ∈ (A*w).primeFactors, r ∣ psigma (A*w) := by
        rw [hAw]
        intro r hr
        exact (Nat.dvd_of_mem_primeFactors (hpf.symm ▸ hr : r ∈ R.primeFactors)).trans hdiv
      obtain ⟨v,hvw,hv,hv1,hvl,hvd⟩ := strip_tail ha0 hA hw hmiddle hdivA
      unfold A at hvd
      rw [mul_assoc] at hvd
      have hx2 : 2 ≤ x := by
        by_contra! h
        have hx1 : x = 1 := by omega
        rw [hx1] at hvd hu
        exact no_small_core hq' hpq hu (by omega : 3 ≤ y+1) hv hv1
          (fun h => hpw (h.trans hvw)) (fun h => hqw (h.trans hvw)) hvl hvd
      exact h1 x y q w P hx2 hxy hodd hq' hlow hu hw hpw hqw hmiddle hP hPq hwP
        ⟨v,hvw,hv1,hvl,hvd⟩ hsize hcase hyb hydiv hyform
    have hbig : ∀ r ∈ w.primeFactors, q+2 ≤ r := by
      intro r hr
      have hqr : q < r := lt_of_le_of_ne (le_of_not_gt (fun h => hmiddle ⟨r,hr,h⟩))
        (fun h => hqw (h.symm ▸ Nat.dvd_of_mem_primeFactors hr))
      exact prime_gap hq' (Nat.prime_of_mem_primeFactors hr) hpq hqr
    have hnext : ∀ r ∈ m.primeFactors, r = 2 ∨ q ≤ r := by
      intro r hr
      rw [← hpf,hwR,Nat.primeFactors_mul (mul_ne_zero (by decide) hq'.ne_zero) hw.ne_zero,
        Nat.primeFactors_mul (by decide) hq'.ne_zero, hp'.primeFactors, hq'.primeFactors] at hr
      simp only [mem_union,mem_singleton] at hr
      rcases hr with (h|h)|h
      · exact Or.inl h
      · exact Or.inr h.ge
      · have := hbig r h; omega
    obtain ⟨r,hr⟩ := Nat.nonempty_primeFactors.mpr hw1
    have hP3 : q+3 ≤ P := lt_of_le_of_lt (hbig r hr) (hl r (hwsub hr))
    rcases mersenne_factor hq' hx hlow (second hnext) with h|⟨hx2,hq5⟩
    · exact (mersenne_bound (x := x) (y := y) hq' hpq h hw hbig hP3).ne he'
    · rw [hx2,hq5] at hd
      exact (not_lt_of_ge (five_abundant (by omega : 2 < y))) hd
  · have hp3 : 3 ≤ p := by have := hp'.two_le; omega
    by_cases hq7 : 7 ≤ q
    · exact (odd_large (x := x) (y := y) hp' hq' hp3 hq7 hpq hw hpw hqw hP hPq).ne he'
    have h35 : p = 3 ∧ q = 5 := by
      have := prime_gap hp' hq' (by omega) hpq
      have hn : q ≠ 6 := by intro h; rw [h] at hq'; norm_num at hq'
      omega
    obtain ⟨rfl,rfl⟩ := h35
    have hnext : ∀ r ∈ m.primeFactors, r = 3 ∨ 5 ≤ r := by
      intro r hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hr3 := Nat.minFac_le_of_dvd hrp.two_le (Nat.dvd_of_mem_primeFactors hr)
      rw [← hp0] at hr3
      have hr4 : r ≠ 4 := by intro h; rw [h] at hrp; norm_num at hrp
      omega
    exact three_five (a := x+1) (b := y+1) (second hnext) hhigh

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_oeis_a086469_R1_H2_R1.H2 := by
  intro h1 h2 m P hm1 hcard ha hmore hP hl he
  have hm : m ≠ 0 := by omega
  let R := ∏ p ∈ m.primeFactors, p
  let t := m / R
  have hRt : R*t = m := Nat.mul_div_cancel' (Nat.prod_primeFactors_dvd m)
  have hs : Squarefree R := radical_sqfree m
  have hpf : R.primeFactors = m.primeFactors := Nat.primeFactors_prod_primeFactors m
  have ht0 : t ≠ 0 := by intro h; rw [h,mul_zero] at hRt; exact hm hRt.symm
  have hf (r : ℕ) (hr : r ∈ m.primeFactors) : m.factorization r = t.factorization r + 1 := by
    have hrR : r ∈ R.primeFactors := hpf.symm ▸ hr
    have h1r := Nat.factorization_eq_one_of_squarefree hs (Nat.prime_of_mem_primeFactors hrR)
      (Nat.dvd_of_mem_primeFactors hrR)
    have hmul := Nat.factorization_mul hs.ne_zero ht0
    rw [hRt] at hmul
    rw [hmul,Finsupp.add_apply,h1r,add_comm]
  have hsol := (OMA.R_oeis_a086469_R1_H2_R1.qp_iff hm hP hl).mp he
  have hshift := full_shift hm (show R = _ from rfl) hRt
  rw [hshift] at he
  have hscale : 2*m = R*(2*t) := by rw [← hRt]; ring
  rw [hscale,← Nat.mul_sub_left_distrib,← mul_assoc] at he
  have hd : psigma t < 2*t := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h,mul_zero] at he
    exact (OMA.R_oeis_a086469_R1_H2_R1.positive_psigma hm).ne' he
  have hdiv : R ∣ psigma m := by rw [he]; exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  let p := m.minFac
  have hp' : p.Prime := Nat.minFac_prime (by omega)
  have hp : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp',Nat.minFac_dvd m,hm⟩
  obtain ⟨q,hq',hqd,hxy⟩ := hmore
  have hq := Nat.mem_primeFactors.mpr ⟨hq',hqd,hm⟩
  have hpq : p < q := lt_of_le_of_ne (Nat.minFac_le_of_dvd hq'.two_le hqd)
    (fun h => (ne_of_lt hxy) (congrArg m.factorization h))
  change 2 ≤ m.factorization p at ha
  change m.factorization p < m.factorization q at hxy
  rw [hf p hp] at ha hxy
  rw [hf q hq] at hxy
  have hpt : p ∈ t.primeFactors := Finsupp.mem_support_iff.mpr (by omega : t.factorization p ≠ 0)
  have hqt : q ∈ t.primeFactors := Finsupp.mem_support_iff.mpr (by omega : t.factorization q ≠ 0)
  rcases lt_or_ge t.primeFactors.card 3 with hc|hc
  · exact two_repeated (p := p) h1 hm hs hpf hRt ht0 hcard hc rfl hpt hqt hpq
      (by omega) hf hP hl hd hdiv he hsol
  have hR1 : R ≠ 1 := by
    intro h
    rw [h] at hpf
    simp [← hpf] at hcard
  have hmin : R.minFac = p := by
    have hleft := Nat.minFac_le_of_dvd (n := R) hp'.two_le
      (Nat.dvd_of_mem_primeFactors (hpf.symm ▸ hp : p ∈ R.primeFactors))
    have hright : p ≤ R.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime hR1).two_le
      ((Nat.minFac_dvd R).trans (Nat.prod_primeFactors_dvd m))
    omega
  have hsub : t.primeFactors ⊆ R.primeFactors := by
    rw [hpf]
    exact Nat.primeFactors_mono (hRt ▸ dvd_mul_left _ _) hm
  have obstruction : ∀ u ∈ R.primeFactors, R.minFac < u →
      (∀ r ∈ R.primeFactors, r = R.minFac ∨ u ≤ r) →
      (∀ r ∈ R.primeFactors, u < r → t.factorization r ≤ t.factorization u) →
      u ∣ ∑ i ∈ range (t.factorization R.minFac + 2), R.minFac^i := by
    rw [hpf,hmin]
    intro u hu _ hu2 humax
    have huR : u ∈ R.primeFactors := hpf.symm ▸ hu
    have huv := (Nat.dvd_of_mem_primeFactors huR).trans hdiv
    have hh := second_obstruction hp' rfl hu hu2 (by
      intro r hr hur
      rw [hf r hr,hf u hu]
      exact Nat.add_le_add_right (humax r hr hur) 1) huv
    rwa [hf p hp] at hh
  apply h2 R t P hs hsub hc (hmin.symm ▸ hpt) ⟨q,hqt,by rw [hmin]; omega⟩ hP
    (by rw [hpf]; exact hl) hd (by rw [hRt]; exact hdiv) obstruction
    (top_tests (by rw [hRt]; exact hsol))
  rwa [hRt]

end OMA.R_oeis_a086469_R1_H2_R1_H2_R1
