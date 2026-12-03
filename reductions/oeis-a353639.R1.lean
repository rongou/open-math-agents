import OMAStatements.S_oeis_a353639
import Mathlib

/-!
A353639 links to the fixed-point observation in A336702. This reduction
identifies a collision of the downward prime shift on an odd number and its
divisor sum exactly with power-of-two abundancy. The first residual is the
odd perfect number problem. Higher multipliers require at least four
distinct prime factors by the product bound on the abundancy of odd numbers.
-/

namespace OMA.R_oeis_a353639_R1
open OMA.S_oeis_a353639

private theorem adjacent {p : ℕ} (hp : p.Prime) (h : 2 < p) :
    (prevPrime p).Prime ∧ nextPrime (prevPrime p) = p := by
  have hl : prevPrime p < p := by
    have := Nat.findGreatest_le (P := Nat.Prime) (p-1)
    unfold prevPrime
    omega
  have hprev : (prevPrime p).Prime := Nat.findGreatest_spec (by omega : 2 ≤ p-1) Nat.prime_two
  refine ⟨hprev,le_antisymm (Nat.find_min' _ ⟨by omega,hp⟩) ?_⟩
  have hn : prevPrime p + 1 ≤ nextPrime (prevPrime p) ∧ (nextPrime (prevPrime p)).Prime :=
    Nat.find_spec (Nat.exists_infinite_primes _)
  by_contra! hf
  have hh : nextPrime (prevPrime p) ≤ prevPrime p := Nat.le_findGreatest (by omega) hn.2
  omega

private theorem up_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    a003961 (x*y) = a003961 x * a003961 y := by
  change (x*y).factorization.prod (fun p e => nextPrime p ^ e) =
    x.factorization.prod (fun p e => nextPrime p ^ e) * y.factorization.prod (fun p e => nextPrime p ^ e)
  rw [Nat.factorization_mul hx hy,Finsupp.prod_add_index' (by simp) (fun i a b => pow_add _ a b)]

private theorem up_pow {x : ℕ} (hx : x ≠ 0) (e : ℕ) : a003961 (x^e) = a003961 x ^ e := by
  induction e with
  | zero => simp [a003961]
  | succ e ih => rw [pow_succ,up_mul (pow_ne_zero _ hx) hx,ih,pow_succ]

private theorem up_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) (hpos : ∀ i ∈ s, 0 < f i) :
    a003961 (∏ i ∈ s, f i) = ∏ i ∈ s, a003961 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [a003961]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, up_mul
      (hpos i (Finset.mem_insert_self _ _)).ne'
      (Finset.prod_pos (fun j hj => hpos j (Finset.mem_insert_of_mem hj))).ne',
      ih (fun j hj => hpos j (Finset.mem_insert_of_mem hj))]

private theorem restore {n : ℕ} (hn : Odd n) : a003961 (a064989 n) = n := by
  have hn0 : n ≠ 0 := by rcases hn with ⟨x,hx⟩; omega
  have hne : ∀ p ∈ n.primeFactors, p ≠ 2 := by
    rintro p hp rfl
    exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
  have hprime {p : ℕ} (h : p ∈ n.primeFactors) := Nat.prime_of_mem_primeFactors h
  have hadj {p : ℕ} (hp : p ∈ n.primeFactors) :=
    adjacent (hprime hp) (by have := (hprime hp).two_le; have := hne p hp; omega)
  rw [a064989,Finset.filter_true_of_mem hne,up_prod]
  · trans ∏ p ∈ n.primeFactors, p ^ n.factorization p
    · apply Finset.prod_congr rfl
      intro p hp
      rw [up_pow (hadj hp).1.ne_zero]
      simp [a003961,(hadj hp).1.primeFactors,(hadj hp).1.factorization,(hadj hp).2]
    · exact (Nat.prod_primeFactors_pow_factorization hn0).symm
  · exact fun i hi => pow_pos (hadj hi).1.pos _

private theorem down_prod (n : ℕ) : a064989 n =
    n.factorization.prod (fun p e => (if p = 2 then 1 else prevPrime p)^e) := by
  unfold a064989
  rw [Finset.prod_filter]
  change _ = ∏ p ∈ n.primeFactors, (if p = 2 then 1 else prevPrime p) ^ n.factorization p
  apply Finset.prod_congr rfl
  intro p hp
  split_ifs <;> simp_all

private theorem down_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    a064989 (x*y) = a064989 x * a064989 y := by
  simp only [down_prod,Nat.factorization_mul hx hy,Finsupp.prod_add_index' (by simp) (fun i a b => pow_add _ a b)]

private theorem down_two_pow (e : ℕ) : a064989 (2^e) = 1 := by
  induction e with
  | zero => simp [a064989]
  | succ e ih => rw [pow_succ,down_mul (by positivity) (by decide),ih]; simp [a064989,Nat.prime_two.primeFactors]

private theorem growth {n : ℕ} (h : 1 < n) : n < sigma n := by
  have hsub : ({1,n} : Finset ℕ) ⊆ n.divisors := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors_self _ (by omega)
  have hh := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun i : ℕ => i) (by intros; omega)
  simp [show 1 ≠ n by omega] at hh
  unfold sigma
  simp only [id_eq]
  omega

private theorem collision {n : ℕ} (hn : Odd n) (h : 1 < n) :
    a064989 (sigma n) = a064989 n ↔ ∃ e : ℕ, 0 < e ∧ sigma n = 2^e*n := by
  have hg := growth h
  constructor
  · intro hc
    obtain ⟨e,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : sigma n ≠ 0)
    have hm0 : m ≠ 0 := by rcases hm with ⟨x,hx⟩; omega
    rw [he,down_mul (by positivity) hm0,down_two_pow,one_mul] at hc
    have heq : m = n := (restore hm).symm.trans ((congrArg a003961 hc).trans (restore hn))
    subst m
    exact ⟨e,by by_contra! hx; interval_cases e; simp_all,he⟩
  · rintro ⟨e,_,he⟩
    rw [he,down_mul (by positivity) (by omega),down_two_pow,one_mul]

private theorem abundancy_bound {n : ℕ} (hn : Odd n) :
    2^n.primeFactors.card * sigma n ≤ 3^n.primeFactors.card * n := by
  have hn0 : n ≠ 0 := by rcases hn with ⟨x,hx⟩; omega
  have hgeom {p : ℕ} (hp : 3 ≤ p) (e : ℕ) :
      2*(∑ j ∈ Finset.range (e+1),p^j) ≤ 3*p^e := by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [Finset.sum_range_succ,pow_succ]
      nlinarith [Nat.mul_le_mul_left (p^e) hp]
  have hpro := Finset.prod_le_prod' (s := n.primeFactors) (f := fun p => 2 * ∑ j ∈ Finset.range (n.factorization p+1), p^j)
    (g := fun p => 3*p^n.factorization p) (fun p hp => hgeom (by
      have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
      have hne : p ≠ 2 := by
        rintro rfl
        exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
      omega) _)
  simpa only [sigma,id_eq,Finset.prod_mul_distrib,Finset.prod_const,← Nat.sum_divisors hn0,
    ← Nat.prod_primeFactors_pow_factorization hn0] using hpro

def H1 : Prop := ∀ n : ℕ, Odd n → ¬ n.Perfect

def H2 : Prop := ∀ n e : ℕ, Odd n → 4 ≤ n.primeFactors.card → 2 ≤ e → sigma n ≠ 2^e*n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a353639.main := by
  intro h1 h2 n hn
  by_cases ho : n % 2 = 1
  · have hodd := Nat.odd_iff.mpr ho
    have hne : a064989 (sigma n) ≠ a064989 n := by
      intro hc
      obtain ⟨e,he,hs⟩ := (collision hodd hn).mp hc
      by_cases hx : e = 1
      · subst e
        exact h1 n hodd ((Nat.perfect_iff_sum_divisors_eq_two_mul (by omega)).mpr (by simpa [sigma] using hs))
      have hcard : 4 ≤ n.primeFactors.card := by
        have hbound := abundancy_bound hodd
        rw [hs] at hbound
        have h4 : 4 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ e)
        by_contra! hsmall
        generalize n.primeFactors.card = c at hsmall hbound
        interval_cases c <;> norm_num at hbound <;> nlinarith [Nat.mul_le_mul_right n h4]
      exact h2 n e hodd hcard (by omega) hs
    rcases lt_or_gt_of_ne hne with h | h <;>
      simp [a,a348737,a353638,a326042,restore hodd,ho,h,not_lt_of_ge h.le]
  · have hz : n%2 = 0 := by omega
    simp [a,a353638,hz]

end OMA.R_oeis_a353639_R1
