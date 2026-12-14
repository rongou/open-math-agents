import OMAReductions.R_oeis_a364246_R1

/-!
Prime order follows from the first appearances of primorial divisibility. When the prefix
first contains a term divisible by every prime below p, H1 asks that it still omit p and H2
asks that it omit no further primes below its greatest prime factor. Together these make the
next kernel exactly p. Every later prime term q > p has a predecessor divisible by all
primes below q, so this first occurrence happened early enough to force p before q.
Unconditionally every prime occurs as a divisor, these first divisor appearances are ordered,
and every finite initial segment of the primes divides a single term.
-/

open OMA.S_oeis_a364246
namespace OMA.R_oeis_a364246_R1_H2_R1

private lemma missing_exists {x : ℕ} (hx : 0 < x) :
    ∃ p : ℕ, p.Prime ∧ ¬p ∣ x := by
  obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes (x+1)
  exact ⟨p,h, fun hd => by have := Nat.le_of_dvd hx hd; omega⟩

private lemma sieve_nonempty {x : ℕ}
    (h : ¬∀ q ∈ Finset.range (gpf x), q.Prime → q ∣ x) :
    ((Finset.range (gpf x)).filter fun q => q.Prime ∧ ¬q ∣ x).Nonempty := by
  push Not at h
  obtain ⟨q,hq,hp,hn⟩ := h
  exact ⟨q,Finset.mem_filter.mpr ⟨hq,hp,hn⟩⟩

private lemma kernel_large {x : ℕ} (hx : 0 < x) : 1 < kOf x := by
  classical
  unfold kOf
  split_ifs with h
  · have hm := Nat.sInf_mem (s:={p : ℕ | p.Prime ∧ ¬p ∣ x}) (missing_exists hx)
    exact hm.1.one_lt
  · obtain ⟨q,hq⟩ := sieve_nonempty h
    have d := Finset.dvd_prod_of_mem id hq
    have hp := (Finset.mem_filter.mp hq).2.1
    have hpos : 0 < ((Finset.range (gpf x)).filter fun q => q.Prime ∧ ¬q ∣ x).prod id := Finset.prod_pos (fun i hi => (Finset.mem_filter.mp hi).2.1.pos)
    exact hp.one_lt.trans_le (Nat.le_of_dvd hpos d)

private lemma kernel_prime_covers {x : ℕ} (hk : (kOf x).Prime) :
    (∀ q : ℕ, q.Prime → q < kOf x → q ∣ x) := by
  classical
  unfold kOf at hk ⊢
  split_ifs at hk ⊢ with h
  · intro q hq hlt
    by_contra hn
    have := Nat.sInf_le (s:={p : ℕ | p.Prime ∧ ¬p ∣ x}) (show q ∈ _ from ⟨hq,hn⟩)
    omega
  · obtain ⟨t,ht⟩ := sieve_nonempty h
    have ht' := (Finset.mem_filter.mp ht).2.1
    have hte := (hk.eq_one_or_self_of_dvd t (Finset.dvd_prod_of_mem id ht)).resolve_left ht'.ne_one
    intro q hq hlt
    by_contra hn
    have hqmax : q < gpf x := lt_trans (hte ▸ hlt) (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)
    have hqmem : q ∈ ((Finset.range (gpf x)).filter fun q => q.Prime ∧ ¬q ∣ x) := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqmax, hq, hn⟩
    exact hlt.ne ((hk.eq_one_or_self_of_dvd q (Finset.dvd_prod_of_mem id hqmem)).resolve_left hq.ne_one)

private lemma tab_len (n : ℕ) : (tab n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab,ih]

private lemma index_eq {n j : ℕ} (hj : j ≤ n) : (tab n).getD j 0 = a (j+1) := by
  unfold a
  simp only [Nat.add_sub_cancel]
  rw [tab, List.getD_append _ _ _ _ (by rw [tab_len]; omega)]
  induction n with
  | zero =>
    have he : j = 0 := by omega
    subst j
    rfl
  | succ n ih =>
    by_cases h : j ≤ n
    · rw [tab, List.getD_append _ _ _ _ (by rw [tab_len]; omega)]
      exact ih h
    · have : j=n+1 := by omega
      subst j
      rfl

private lemma end_value (n : ℕ) : (tab n).getD ((tab n).length-1) 0 = a (n+1) := by
  rw [tab_len,Nat.add_sub_cancel,index_eq (le_refl n)]

private lemma next_value (n : ℕ) : next (tab n) = a (n+2) := by
  rw [← index_eq (le_refl (n+1)),tab,List.getD_eq_getElem]
  · simp [tab_len]
  · simp [tab_len]

private lemma tab_value {n z : ℕ} : z ∈ tab n ↔ ∃ j, 0 < j ∧ j ≤ n+1 ∧ a j = z := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem h
    have hi' : i ≤ n := by rw [tab_len] at hi; omega
    refine ⟨i+1,by omega,by omega,?_⟩
    rw [← index_eq hi',List.getD_eq_getElem _ _ hi,he]
  · rintro ⟨j,hj,hjn,he⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    rw [← he, ← index_eq (show i ≤ n by omega),List.getD_eq_getElem _ _ (by rw [tab_len]; omega)]
    exact List.getElem_mem _

private lemma next_spec {n : ℕ} (hx : 0 < a (n+1)) :
    let k := kOf (a (n+1))
    IsLeast {z : ℕ | 0 < z ∧ z ∉ tab n ∧ k ∣ z} (a (n+2)) := by
  dsimp only
  rw [← next_value, next,end_value]
  have hk : 0 < kOf (a (n+1)) := by have := kernel_large hx; omega
  let m := (tab n).sum + 1
  let z := kOf (a (n+1)) * m
  have hm : 0 < m := Nat.succ_pos _
  have hn : z ∉ tab n := by
    intro hz
    have hle := List.single_le_sum (l:=tab n) (fun _ _ => Nat.zero_le _) z hz
    have hlarge : m ≤ z := Nat.le_mul_of_pos_left _ hk
    exact Nat.not_succ_le_self _ (hlarge.trans hle)
  exact ⟨Nat.sInf_mem ⟨z,Nat.mul_pos hk hm,hn,dvd_mul_right _ _⟩, fun _ => Nat.sInf_le⟩

private lemma a_pos (n : ℕ) : 0 < a (n+1) := by
  induction n with
  | zero => decide +kernel
  | succ n ih => exact (next_spec ih).1.1


private lemma a_injective {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (h : a i = a j) : i=j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi h.symm (by omega)).symm
  by_contra hn
  obtain ⟨k,hk⟩ : ∃ k, j=k+2 := ⟨j-2, by omega⟩
  subst j
  exact (next_spec (a_pos k)).1.2.1 (tab_value.mpr ⟨i,hi,by omega,h⟩)

private lemma next_prime_prev {q n : ℕ} (hq : q.Prime) (he : a (n+2) = q) :
    kOf (a (n+1)) = q ∧ (∀ r : ℕ, r.Prime → r < q → r ∣ a (n+1)) := by
  have hd := (next_spec (a_pos n)).1.2.2
  rw [he] at hd
  have hl := kernel_large (a_pos n)
  have hk := (hq.eq_one_or_self_of_dvd _ hd).resolve_left (by omega)
  exact ⟨hk, hk ▸ kernel_prime_covers (hk ▸ hq)⟩

private lemma first_reaches {q n : ℕ} (hn : 0 < n) (h : (∀ r : ℕ, r.Prime → r < q → r ∣ a n)) :
    ∃ i ≤ n, (0 < i ∧ (∀ r : ℕ, r.Prime → r < q → r ∣ a i) ∧
      ∀ j, 0 < j → j < i → ¬(∀ r : ℕ, r.Prime → r < q → r ∣ a j)) := by
  classical
  let S : Set ℕ := {j | 0 < j ∧ (∀ r : ℕ, r.Prime → r < q → r ∣ a j)}
  have hmem : n ∈ S := ⟨hn,h⟩
  have hmin := Nat.sInf_mem (s:=S) ⟨_,hmem⟩
  exact ⟨sInf S,Nat.sInf_le hmem,hmin.1,hmin.2, fun j hj hjn hc =>
    (not_lt_of_ge (Nat.sInf_le (s:=S) (show j ∈ S from ⟨hj,hc⟩))) hjn⟩

private lemma kernel_at_first {n p : ℕ} (hp : p.Prime) (hf : (0 < n ∧ (∀ q : ℕ, q.Prime → q < p → q ∣ a n) ∧
      ∀ j, 0 < j → j < n → ¬(∀ q : ℕ, q.Prime → q < p → q ∣ a j)))
    (hmiss : ¬p ∣ a n)
    (habove : ∀ q : ℕ, q.Prime → p < q → q < gpf (a n) → q ∣ a n) : kOf (a n) = p := by
  classical
  unfold kOf
  split_ifs with h
  · apply le_antisymm (Nat.sInf_le (s:={q : ℕ | q.Prime ∧ ¬q ∣ a n}) ⟨hp,hmiss⟩)
    have hmin := Nat.sInf_mem (s:={q : ℕ | q.Prime ∧ ¬q ∣ a n}) ⟨p,hp,hmiss⟩
    exact le_of_not_gt fun hlt => hmin.2 (hf.2.1 _ hmin.1 hlt)
  · let T := (Finset.range (gpf (a n))).filter fun q => q.Prime ∧ ¬q ∣ a n
    have single : T = {p} := by
      obtain ⟨t,ht⟩ := sieve_nonempty h
      have unique : ∀ q ∈ T, q = p := by
        intro q hq
        obtain ⟨hr, hqprime, hqd⟩ := Finset.mem_filter.mp hq
        rcases lt_trichotomy q p with hlt | eq | hgt
        · exact (hqd (hf.2.1 _ hqprime hlt)).elim
        · exact eq
        · exact (hqd (habove q hqprime hgt (Finset.mem_range.mp hr))).elim
      exact Finset.eq_singleton_iff_unique_mem.mpr ⟨unique t ht ▸ ht,unique⟩
    change T.prod id = _
    simp [single]

private lemma kernel_yields_prime {n p : ℕ} (hp : p.Prime) (hk : kOf (a (n+1)) = p) :
    ∃ j, 0 < j ∧ j ≤ n+2 ∧ a j = p := by
  by_cases he : p ∈ tab n
  · obtain ⟨j,hj,hjn,hjp⟩ := tab_value.mp he
    exact ⟨j,hj,by omega,hjp⟩
  · have hs := next_spec (a_pos n)
    have hevent := hs.2 (show p ∈ {z : ℕ | 0 < z ∧ z ∉ tab n ∧ kOf (a (n+1)) ∣ z} from
      ⟨hp.pos,he,hk ▸ dvd_rfl⟩)
    have hdiv := hs.1.2.2
    rw [hk] at hdiv
    exact ⟨n+2,by omega,le_rfl,le_antisymm hevent (Nat.le_of_dvd hs.1.1 hdiv)⟩

private lemma kernel_factor {x p q : ℕ} (hx : 0 < x) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hd : q ∣ kOf x) :
    p ∣ x ∨ ∃ r : ℕ, r.Prime ∧ q < r ∧ r ∣ x := by
  classical
  unfold kOf at hd
  split_ifs at hd with h
  · have hm := Nat.sInf_mem (s:={t : ℕ | t.Prime ∧ ¬t ∣ x}) (missing_exists hx)
    have hqeq := (hm.1.eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one
    left
    by_contra hn
    have := Nat.sInf_le (s:={t : ℕ | t.Prime ∧ ¬t ∣ x}) (show p ∈ _ from ⟨hp,hn⟩)
    omega
  · right
    obtain ⟨s,hs,hqs⟩ := (hq.prime.dvd_finsetProd_iff id).mp hd
    have hsp := (Finset.mem_filter.mp hs).2.1
    have he := (hsp.eq_one_or_self_of_dvd q hqs).resolve_left hq.ne_one
    have hqg : q < gpf x := he ▸ Finset.mem_range.mp (Finset.mem_filter.mp hs).1
    obtain ⟨r,hr,hlt⟩ := Finset.lt_sup_iff.mp hqg
    exact ⟨r,(Nat.mem_primeFactors.mp hr).1,hlt,(Nat.mem_primeFactors.mp hr).2.1⟩

/-- Whenever q occurs as a prime factor by time n, every smaller prime occurs at a strictly
earlier time than the first occurrence of q. This allows q's first multiple to be composite. -/
theorem smaller_factor_earlier (n : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hqdiv : q ∣ a (n+1)) :
    ∃ j, 0 < j ∧ j < n+1 ∧ p ∣ a j := by
  induction n using Nat.strong_induction_on generalizing q with
  | h n ih =>
    cases n with
    | zero => exact (hq.not_dvd_one hqdiv).elim
    | succ n =>
      let k := kOf (a (n+1))
      have hs := next_spec (a_pos n)
      have hk : 0 < k := by have := kernel_large (a_pos n); omega
      obtain ⟨m,hm⟩ := hs.1.2.2
      have hd : q ∣ k*m := hm ▸ hqdiv
      rcases hq.dvd_mul.mp hd with hkq | hmq
      · rcases kernel_factor (a_pos n) hp hq hpq hkq with hd | ⟨r,hr,hqr,hrd⟩
        · exact ⟨n+1,by omega,by omega,hd⟩
        · obtain ⟨i,hi,hin,hpi⟩ := ih n (by omega) hr (hpq.trans hqr) hrd
          exact ⟨i,hi,by omega,hpi⟩
      · have hmpos : 0 < m := by by_contra! h; have := hs.1.1; simp_all
        have hlt : k*p < a (n+2) := hm ▸ (Nat.mul_lt_mul_left hk).mpr (hpq.trans_le (Nat.le_of_dvd hmpos hmq))
        have hmem : k*p ∈ tab n := by
          by_contra hn
          exact (not_lt_of_ge (hs.2 (show k*p ∈ {z : ℕ | 0 < z ∧ z ∉ tab n ∧ k ∣ z} from
            ⟨Nat.mul_pos hk hp.pos,hn,dvd_mul_right _ _⟩))) hlt
        obtain ⟨i,hi,hin,he⟩ := tab_value.mp hmem
        exact ⟨i,hi,by omega,he ▸ dvd_mul_left _ _⟩


/-- Every prime occurs as a divisor of a term. Else all factors are at most p by
smaller_factor_earlier, all kernels are bounded, and the unused multiple k*p bounds each term. -/
theorem every_prime_factor (p : ℕ) (hp : p.Prime) : ∃ n : ℕ, p ∣ a (n+1) := by
  classical
  by_contra! h
  let B := p + (Finset.Icc 1 p).prod id
  have kend (n : ℕ) : kOf (a (n+1)) ≤ B := by
    have hg : gpf (a (n+1)) ≤ p := by
      apply Finset.sup_le
      intro q hq
      obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp hq
      by_contra! hlt
      obtain ⟨j,hj,_,hjdiv⟩ := smaller_factor_earlier n hp hq hlt hd
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
      exact h i hjdiv
    unfold kOf
    split_ifs with hc
    · have hmin := Nat.sInf_le (s:={q : ℕ | q.Prime ∧ ¬q ∣ a (n+1)}) (show p ∈ _ from ⟨hp,h n⟩)
      dsimp [B]
      omega
    · have hsub : ((Finset.range (gpf (a (n+1)))).filter fun q => q.Prime ∧ ¬q ∣ a (n+1)) ⊆
          Finset.Icc 1 p := by
        intro q hq
        have hprime := (Finset.mem_filter.mp hq).2.1
        exact Finset.mem_Icc.mpr ⟨hprime.one_lt.le,(Finset.mem_range.mp (Finset.mem_filter.mp hq).1).le.trans hg⟩
      exact (Finset.prod_le_prod_of_subset_of_one_le' (f:=id) hsub
        (fun i hi _ => (Finset.mem_Icc.mp hi).1)).trans (Nat.le_add_left _ _)
  have bound (n : ℕ) : a (n+2) ≤ B*p := by
    let k := kOf (a (n+1))
    have hk : 0 < k := by have := kernel_large (a_pos n); omega
    have hn : k*p ∉ tab n := by
      intro hm
      obtain ⟨j,hj,_,he⟩ := tab_value.mp hm
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
      exact h i (he ▸ dvd_mul_left _ _)
    have hle := (next_spec (a_pos n)).2 (show k*p ∈ {z : ℕ | 0 < z ∧ z ∉ tab n ∧ k ∣ z} from
      ⟨Nat.mul_pos hk hp.pos,hn,dvd_mul_right _ _⟩)
    exact hle.trans (Nat.mul_le_mul_right p (kend n))
  have hi : Function.Injective (fun n : ℕ => a (n+2)) := by
    intro i j he
    have := a_injective (by omega : 0 < i+2) (by omega : 0 < j+2) he
    omega
  exact (Set.infinite_range_of_injective hi).not_finite ((Set.finite_Iic (B*p)).subset
    (by rintro _ ⟨n,rfl⟩; exact bound n))

/-- The first occurrence of q as a divisor forces an earlier term covering every prime
below any fixed k for which the corresponding primorial is smaller than q. -/
theorem every_prefix_covered (k : ℕ) : ∃ i : ℕ, 0 < i ∧ (∀ p : ℕ, p.Prime → p < k → p ∣ a i) := by
  classical
  let P := ((Finset.range k).filter Nat.Prime).prod id
  have hP : 0 < P := Finset.prod_pos (fun _ hp => (Finset.mem_filter.mp hp).2.pos)
  have hPd {p : ℕ} (hp : p.Prime) (hlt : p < k) : p ∣ P :=
    Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,hp⟩)
  obtain ⟨q,hqbig,hq⟩ := Nat.exists_infinite_primes (max P k + 1)
  have hPq : P < q := by omega
  have hkq : k < q := by omega
  have hf := every_prime_factor q hq
  let i := Nat.find hf
  have hdiv : q ∣ a (i+1) := Nat.find_spec hf
  have hfirst {j : ℕ} (hj : j < i) : ¬q ∣ a (j+1) := Nat.find_min hf hj
  cases hi : i with
  | zero => rw [hi] at hdiv; exact (hq.not_dvd_one hdiv).elim
  | succ n =>
    rw [hi] at hdiv
    let K := kOf (a (n+1))
    have hmin := next_spec (a_pos n)
    obtain ⟨m,hm⟩ := hmin.1.2.2
    have hd : q ∣ K*m := hm ▸ hdiv
    rcases hq.dvd_mul.mp hd with hdK | hdm
    · refine ⟨n+1,by omega,?_⟩
      intro p hp hpk
      rcases kernel_factor (a_pos n) hp hq (hpk.trans hkq) hdK with hx | ⟨r,hr,hqr,hrdiv⟩
      · exact hx
      · obtain ⟨j,hj,hjb,hjdiv⟩ := smaller_factor_earlier n hq hr hqr hrdiv
        obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
        exact (hfirst (by omega) hjdiv).elim
    · have hK : 0 < K := by have := kernel_large (a_pos n); omega
      have hmpos : 0 < m := by by_contra! h; have := hmin.1.1; simp_all
      have hlt : K*P < a (n+2) := hm ▸ (Nat.mul_lt_mul_left hK).mpr (hPq.trans_le (Nat.le_of_dvd hmpos hdm))
      have hmem : K*P ∈ tab n := by
        by_contra h
        exact (not_lt_of_ge (hmin.2 (show K*P ∈ {z : ℕ | 0 < z ∧ z ∉ tab n ∧ K ∣ z} from
          ⟨Nat.mul_pos hK hP,h,dvd_mul_right _ _⟩))) hlt
      obtain ⟨j,hj,_,he⟩ := tab_value.mp hmem
      exact ⟨j,hj,fun p hp hlt => he ▸ dvd_mul_of_dvd_right (hPd hp hlt) _⟩

/-- At the first term divisible by all primes below p, p is itself still missing. -/
def H1 : Prop := ∀ n p : ℕ, p.Prime → (0 < n ∧ (∀ q : ℕ, q.Prime → q < p → q ∣ a n) ∧
      ∀ j, 0 < j → j < n → ¬(∀ q : ℕ, q.Prime → q < p → q ∣ a j)) → ¬p ∣ a n

/-- At that first term, the primes above p and below its greatest prime factor are present. -/
def H2 : Prop :=
  ∀ n p : ℕ, p.Prime → (0 < n ∧ (∀ q : ℕ, q.Prime → q < p → q ∣ a n) ∧
      ∀ j, 0 < j → j < n → ¬(∀ q : ℕ, q.Prime → q < p → q ∣ a j)) → ∀ q : ℕ, q.Prime → p < q → q < gpf (a n) → q ∣ a n

theorem main : H1 → H2 → OMA.R_oeis_a364246_R1.H2 := by
  intro h1 h2
  intro i j hi hj hpi hpj hlt
  have hj' : 1 < j := by
    by_contra hn
    obtain rfl : j=1 := by omega
    exact hpj.ne_one rfl
  obtain ⟨n,rfl⟩ : ∃ n, j=n+2 := ⟨j-2,by omega⟩
  have hc := (next_prime_prev hpj rfl).2
  obtain ⟨m,hm,hmf⟩ := first_reaches (q:=a i) (by omega : 0 < n+1)
    (fun q hp hq => hc q hp (hq.trans hlt))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hmf.1)
  obtain ⟨j,hj,hjk,he⟩ := kernel_yields_prime hpi (kernel_at_first hpi hmf (h1 _ _ hpi hmf) (h2 _ _ hpi hmf))
  have := a_injective hj hi he
  have hne : i ≠ n+2 := by rintro rfl; exact lt_irrefl _ hlt
  omega

/-- The same record hypotheses also force every prime to appear as a term. -/
lemma primes_occur_of_records (h1 : H1) (h2 : H2) {p : ℕ} (hp : p.Prime) :
    ∃ j : ℕ, 0 < j ∧ a j = p := by
  obtain ⟨i,hi,hcov⟩ := every_prefix_covered p
  obtain ⟨n,_,hf⟩ := first_reaches hi hcov
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hf.1)
  obtain ⟨j,hj,_,he⟩ := kernel_yields_prime hp
    (kernel_at_first hp hf (h1 _ _ hp hf) (h2 _ _ hp hf))
  exact ⟨j,hj,he⟩

end OMA.R_oeis_a364246_R1_H2_R1
