import OMAReductions.R_oeis_a284815_R1
import Mathlib

/-! No A284815 witness has 15 through 1000 decimal digits.
Lengths 15 through 25 are checked by digit reconstruction modulo 720720.
Lengths 26 through 96 use bounded short modular forms. For all larger lengths
a candidate digit belongs to a prime p>(n+1)/4 and occurs at its multiples.
Each certificate verifies one positive modular combination of those digits.
All inequalities and congruences are checked by the Lean kernel.
-/

-- uses note #488230
-- uses note #488614
open OMA.R_oeis_a284815_R1


/-! A certificate for excluding a bounded solution of one homogeneous congruence.
Each short multiple of the congruence is an exact integer equality for the bounded
digits. A linear combination of these equalities recovers the leading coordinate
modulo a number larger than its bound. -/
namespace DigitDualCertificate
open Finset

private theorem eq_zero_of_small {x m : ℤ} (h : x ≡ 0 [ZMOD m]) (hs : |x| < m) : x = 0 := by
  by_cases hp : 0 ≤ x
  · rw [abs_of_nonneg hp] at hs
    simpa only [Int.ModEq, Int.emod_eq_of_lt hp hs, Int.zero_emod] using h
  · have hn : x < 0 := by omega
    have h' : -x ≡ 0 [ZMOD m] := by simpa using h.neg
    rw [abs_of_neg hn] at hs
    have ex : -x = 0 := by
      simpa only [Int.ModEq, Int.emod_eq_of_lt (show 0 ≤ -x by omega) hs, Int.zero_emod] using h'
    omega

/-- A list of modular linear combinations with small coefficients can force the
leading bounded digit to vanish, without a shortest-vector or determinant oracle. -/
theorem leading_coordinate_zero {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (x D W : ι → ℤ) (t b : κ → ℤ) (C : κ → ι → ℤ) (lead : ι) (L Q : ℤ)
    (bounds : ∀ i, 0 ≤ x i ∧ x i ≤ D i)
    (original : (∑ i, W i * x i) ≡ 0 [ZMOD L])
    (rows : ∀ j i, C j i ≡ t j * W i [ZMOD L])
    (short : ∀ j, (∑ i, |C j i| * D i) < L)
    (combine : ∀ i, (∑ j, b j * C j i) ≡ (if i = lead then 1 else 0) [ZMOD Q])
    (large : D lead < Q) : x lead = 0 := by
  have vanish (j : κ) : (∑ i, C j i * x i) = 0 := by
    have hc : (∑ i, C j i * x i) ≡ (∑ i, (t j * W i) * x i) [ZMOD L] :=
      Int.ModEq.sum (fun i _ => (rows j i).mul_right _)
    have he : (∑ i, (t j * W i) * x i) = t j * ∑ i, W i * x i := by
      simp only [mul_assoc, Finset.mul_sum]
    rw [he] at hc
    apply eq_zero_of_small (hc.trans (by simpa using original.mul_left (t j)))
    calc
      |∑ i, C j i * x i| ≤ ∑ i, |C j i * x i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |C j i| * D i := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (bounds i).1]
        exact mul_le_mul_of_nonneg_left (bounds i).2 (abs_nonneg _)
      _ < L := short j
  have both : (∑ i, (∑ j, b j * C j i) * x i) = 0 := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, vanish, mul_zero, Finset.sum_const_zero]
  have decoded : (∑ i, (∑ j, b j * C j i) * x i) ≡
      (∑ i, (if i=lead then (1:ℤ) else 0) * x i) [ZMOD Q] :=
    Int.ModEq.sum (fun i _ => (combine i).mul_right _)
  rw [both] at decoded
  have final : x lead ≡ 0 [ZMOD Q] := by simpa [ite_mul] using decoded.symm
  apply eq_zero_of_small final
  rw [abs_of_nonneg (bounds lead).1]
  exact lt_of_le_of_lt (bounds lead).2 large

end DigitDualCertificate

namespace DigitDualCertificate
open Finset

/-- Combine the zero-position modulus with the individual prime remainders. -/
theorem crt_weighted {ι : Type*} [Fintype ι] (k L Z : ℤ) (w E x p : ι → ℤ)
    (value : (∑ i, w i * x i) = k) (zk : Z ∣ k)
    (digit : ∀ i, p i ∣ k - x i) (ew : ∀ i, L ∣ E i * p i)
    (zw : L ∣ (1-∑ i, E i)*Z) : (∑ i, (w i-E i)*x i) ≡ 0 [ZMOD L] := by
  have scaled {a s v : ℤ} (h₁ : L ∣ a*s) (h₂ : s ∣ v) : L ∣ a*v := by
    obtain ⟨u,rfl⟩ := h₂
    rw [← mul_assoc]
    exact dvd_mul_of_dvd_left h₁ u
  have a : L ∣ ∑ i, E i*(k-x i) := Finset.dvd_sum (fun i _ => scaled (ew i) (digit i))
  have b := scaled zw zk
  apply Int.modEq_zero_iff_dvd.mpr
  have he : (∑ i, (w i-E i)*x i) = (∑ i, E i*(k-x i))+(1-∑ i,E i)*k := by
    simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, value, one_mul]
    ring
  exact he ▸ dvd_add a b

def balanced (y L : ℤ) : ℤ := (y+L/2)%L-L/2

theorem balanced_congr (y L : ℤ) : balanced y L ≡ y [ZMOD L] := by
  have he : (y+L/2)%L ≡ y+L/2 [ZMOD L] := by simp [Int.ModEq]
  simpa [balanced] using he.sub (Int.ModEq.refl (L/2))
end DigitDualCertificate

namespace DigitSparse
open Finset OMA.S_oeis_a284815
private theorem digits_sum (ds : List ℕ) :
    Nat.ofDigits 10 ds = ∑ j ∈ range ds.length, ds[j]?.getD 0 * 10^j := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [Nat.ofDigits_cons, ih, List.length_cons, sum_range_succ']
    simp [pow_succ, mul_sum, Nat.mul_comm, Nat.mul_assoc, Nat.add_comm]

theorem residue_reconstruction {n k : ℕ} (h : Matches n k) :
    k = ∑ j ∈ range n, k%(j+2) * 10^j := by
  calc
    k = Nat.ofDigits 10 (Nat.digits 10 k) := (Nat.ofDigits_digits ..).symm
    _ = _ := by
      rw [digits_sum, h.1]
      apply sum_congr rfl
      intro j hj
      have hj' : j < (Nat.digits 10 k).length := h.1 ▸ mem_range.mp hj
      rw [List.getElem?_eq_getElem hj', h.2 j hj']
      rfl

/-- If the digit for d also occurs at 2d, it is divisible by any common divisor e
of d and k, and is even. Their least common multiple can force it to be zero. -/
private theorem double_divisor {n k d e : ℕ} (h : Matches n k) (hd : 10 ≤ d)
    (hu : 2*d ≤ n+1) (ev : 2 ∣ k) (ed : e ∣ d) (ek : e ∣ k)
    (big : 10 ≤ Nat.lcm e 2) : d ∣ k := by
  have eq := equal_remainders (m:=2*d) h hd (dvd_mul_left d 2) (by omega) hu
  have de : e ∣ k%d := (Nat.dvd_mod_iff ed).mpr ek
  have dt : 2 ∣ k%d := eq ▸ (Nat.dvd_mod_iff (dvd_mul_right 2 d)).mpr ev
  have both := Nat.lcm_dvd de dt
  have bound := small_remainder (m:=d) h (by omega) (by omega)
  apply Nat.dvd_of_mod_eq_zero
  by_contra nz
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) both
  omega

/-- All candidates of length at least 97 are divisible by 16, 25, 27 and 49. -/
theorem mandatory_divisor {n k : ℕ} (h : Matches n k) (hn : 97 ≤ n) : 529200 ∣ k := by
  have d16 := short_divides (d:=16) h (by omega) (by decide) (by omega)
  have d18 := short_divides (d:=18) h (by omega) (by decide) (by omega)
  have d20 := short_divides (d:=20) h (by omega) (by decide) (by omega)
  have d21 := short_divides (d:=21) h (by omega) (by decide) (by omega)
  have ev := dvd_trans (by decide : 2 ∣ 16) d16
  have d25 := double_divisor (d:=25) (e:=5) h (by decide) (by omega) ev (by decide)
    (dvd_trans (by decide : 5 ∣ 20) d20) (by decide)
  have d27 := double_divisor (d:=27) (e:=9) h (by decide) (by omega) ev (by decide)
    (dvd_trans (by decide : 9 ∣ 18) d18) (by decide)
  have d49 := double_divisor (d:=49) (e:=7) h (by decide) (by omega) ev (by decide)
    (dvd_trans (by decide : 7 ∣ 21) d21) (by decide)
  exact (show Nat.lcm (Nat.lcm (Nat.lcm 16 25) 27) 49 = 529200 by decide) ▸
    Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd d16 d25) d27) d49

private theorem all_short_divide {n k m : ℕ} (h : Matches n k) (hn : 97 ≤ n)
    (hm : 1 ≤ m) (hm' : m ≤ (n+1)/4) : m ∣ k := by
  by_cases hd : 10 ≤ m
  · exact short_divides h (by omega) hd (by omega)
  have finite : ∀ i : Fin 10, 1 ≤ i.val → i.val ∣ 529200 := by decide
  exact dvd_trans (finite ⟨m,by omega⟩ hm) (mandatory_divisor h hn)

/-- Only multiples of primes above (n+1)/4 can carry a nonzero digit. -/
theorem large_prime_support {n k m : ℕ} (h : Matches n k) (hn : 97 ≤ n)
    (hm : 2 ≤ m) (hm' : m ≤ n+1) (nz : k%m ≠ 0) :
    ∃ p, p.Prime ∧ (n+1)/4 < p ∧ p ∣ m := by
  have large : (n+1)/4 < m := by
    by_contra! small
    exact nz (Nat.mod_eq_zero_of_dvd (all_short_divide h hn (by omega) small))
  have ex : ∃ d : ℕ, 10 ≤ d ∧ d ∣ m := ⟨m,by omega,dvd_refl _⟩
  let d := Nat.find ex
  obtain ⟨hd, dvd⟩ : 10 ≤ d ∧ d ∣ m := Nat.find_spec ex
  have eq := equal_remainders h hd dvd hm hm'
  have threshold : (n+1)/4 < d := by
    by_contra! small
    exact nz (eq.symm.trans (Nat.mod_eq_zero_of_dvd (all_short_divide h hn (by omega) small)))
  refine ⟨d, ?_, threshold, dvd⟩
  by_contra bad
  obtain ⟨a,b,ha,hb,hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ d)).mp bad
  have bound (z : ℕ) (hz : z < d) (hzd : z ∣ d) : z ≤ 9 := by
    by_contra! hz'
    exact Nat.find_min ex hz ⟨by omega,dvd_trans hzd dvd⟩
  have ha' := bound a ha ⟨b,hab.symm⟩
  have hb' := bound b hb ⟨a,by rw [← hab,Nat.mul_comm]⟩
  have cert : ∀ a b : Fin 10, 10 ≤ a.val*b.val → 10 ≤ Nat.gcd (a.val*b.val) 529200 := by decide
  have low : 10 ≤ Nat.gcd d 529200 := hab ▸ cert ⟨a,by omega⟩ ⟨b,by omega⟩ (hab ▸ hd)
  have gd : Nat.gcd d 529200 ∣ k%d := (Nat.dvd_mod_iff (Nat.gcd_dvd_left ..)).mpr
    (dvd_trans (Nat.gcd_dvd_right ..) (mandatory_divisor h hn))
  rw [eq] at gd
  have lt := small_remainder h hm hm'
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) gd
  omega

/-- The nonzero leading digit forces n+1 to be p, 2p or 3p. -/
theorem leading_shape {n k : ℕ} (h : Matches n k) (hn : 97 ≤ n) :
    ∃ p, p.Prime ∧ (n+1=p ∨ n+1=2*p ∨ n+1=3*p) := by
  obtain ⟨p,hp,big,t,e⟩ := large_prime_support h hn (by omega) le_rfl (leading_nonzero h (by omega))
  have ht : t < 4 := by
    by_contra! hh
    have := Nat.mul_le_mul_left p hh
    omega
  refine ⟨p,hp,?_⟩
  interval_cases t <;> simp_all [Nat.mul_comm]

private theorem unique_large {n m p q : ℕ} (hn : 97 ≤ n) (hm : 2 ≤ m) (hN : m ≤ n+1)
    (hp : p.Prime) (hq : q.Prime) (hpl : (n+1)/4 < p) (hql : (n+1)/4 < q)
    (dp : p ∣ m) (dq : q ∣ m) : q = p := by
  obtain ⟨t, rfl⟩ := dp
  have ht : t < 4 := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    omega
  have ht' : 0 < t := by by_contra! h; simp [show t = 0 by omega] at hm
  rcases hq.dvd_mul.mp dq with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hq hp).mp h
  · have := Nat.le_of_dvd ht' h
    omega


def primes (n : ℕ) : Finset ℕ := (Ioc ((n+1)/4) (n+1)).filter Nat.Prime
def zero_modulus (n : ℕ) : ℕ := ((Icc 2 (n+1)).filter (fun m => ∀ p ∈ primes n, ¬p ∣ m)).lcm id
def weight (n p : ℕ) : ℕ := ∑ j ∈ (range n).filter (fun j => p ∣ j+2), 10^j

private theorem sparse {n k : ℕ} (h : Matches n k) (hn : 97 ≤ n) :
    (∀ p ∈ primes n, k%p < 10) ∧ zero_modulus n ∣ k ∧
    (∑ p ∈ primes n, weight n p * (k%p)) = k := by
  let P := (Ioc ((n+1)/4) (n+1)).filter Nat.Prime
  have spec {p : ℕ} (hp : p ∈ P) : (n+1)/4 < p ∧ p ≤ n+1 ∧ p.Prime := by
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    exact ⟨(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2,hp⟩
  have support {m : ℕ} (hm : 2 ≤ m) (hN : m ≤ n+1) (nz : k%m ≠ 0) :
      ∃ p ∈ P, p ∣ m := by
    obtain ⟨p, hp, hl, dvd⟩ := large_prime_support h hn hm hN nz
    exact ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl, le_trans (Nat.le_of_dvd (by omega) dvd) hN⟩,hp⟩,dvd⟩
  have site {j : ℕ} (hj : j < n) :
      (∑ p ∈ P, if p ∣ j+2 then k%p else 0) = k%(j+2) := by
    by_cases ex : ∃ p ∈ P, p ∣ j+2
    · obtain ⟨p,hp,dp⟩ := ex
      obtain ⟨hl,_,hprime⟩ := spec hp
      rw [sum_eq_single p]
      · rw [if_pos dp]
        exact equal_remainders h (by omega) dp (by omega) (by omega)
      · intro q hq ne
        apply if_neg
        intro dq
        exact ne (unique_large hn (by omega) (by omega) hprime (spec hq).2.2 hl (spec hq).1 dp dq)
      · simp [hp]
    · have zero : k%(j+2) = 0 := by
        by_contra bad
        exact ex (support (by omega) (by omega) bad)
      rw [zero]
      exact sum_eq_zero (fun p hp => if_neg (fun hd => ex ⟨p,hp,hd⟩))
  have value : (∑ p ∈ P, (k%p) * ∑ j ∈ (range n).filter (fun j => p ∣ j+2), 10^j) = k := by
    simp_rw [sum_filter, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    refine (sum_congr rfl ?_).trans (residue_reconstruction h).symm
    intro j hj
    rw [← site (mem_range.mp hj), sum_mul]
    simp [ite_mul]
  have hadmissible : ∀ p ∈ P, k%p < 10 := by
    intro p hp
    obtain ⟨hl, hu, _⟩ := spec hp
    exact small_remainder h (by omega) hu
  refine ⟨hadmissible,?_,?_⟩
  · apply Finset.lcm_dvd
    intro m hm
    obtain ⟨hb, no⟩ := mem_filter.mp hm
    obtain ⟨hl,hu⟩ := mem_Icc.mp hb
    change m ∣ k
    apply Nat.dvd_of_mod_eq_zero
    by_contra bad
    obtain ⟨p,hp,dp⟩ := support hl hu bad
    exact no p hp dp
  · simpa only [primes, weight, P, Nat.mul_comm] using value

end DigitSparse

namespace DigitSparse
open Finset OMA.S_oeis_a284815

/-- At most three multiples of a prime in the upper three quarters of the interval
can occur as digit moduli. -/
def shortWeight (n p : ℕ) : ℕ :=
  10^(p-2) + (if 2*p ≤ n+1 then 10^(2*p-2) else 0) +
    (if 3*p ≤ n+1 then 10^(3*p-2) else 0)

private theorem shortWeight_eq {n p : ℕ} (hn : 97 ≤ n) (hp : p ∈ primes n) :
    weight n p = shortWeight n p := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hp).1
  have two : 2 ≤ p := by omega
  let S : Finset ℕ := {p-2,2*p-2,3*p-2}
  have sites : (range n).filter (fun j => p ∣ j+2) = S.filter (fun j => j<n) := by
    ext j
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨hj,t,eq⟩
      have positive : 0 < t := by by_contra! h; simp [show t=0 by omega] at eq
      have bound : t < 4 := by
        by_contra! hh
        have := Nat.mul_le_mul_left p hh
        omega
      refine ⟨?_,hj⟩
      simp only [S,mem_insert,mem_singleton]
      rcases (show t=1 ∨ t=2 ∨ t=3 by omega) with rfl | rfl | rfl <;>
        simp only [Nat.mul_comm p] at eq <;> omega
    · rintro ⟨hm,hj⟩
      refine ⟨hj,?_⟩
      simp only [S,mem_insert,mem_singleton] at hm
      rcases hm with he | he | he
      · rw [show j+2=p by omega]
      · rw [show j+2=2*p by omega]
        exact dvd_mul_left _ _
      · rw [show j+2=3*p by omega]
        exact dvd_mul_left _ _
  unfold weight
  rw [sites,sum_filter]
  have h1 : p-2<n := by omega
  have h2 : 2*p-2<n ↔ 2*p≤n+1 := by omega
  have h3 : 3*p-2<n ↔ 3*p≤n+1 := by omega
  have ne12 : p-2 ≠ 2*p-2 := by omega
  have ne13 : p-2 ≠ 3*p-2 := by omega
  have ne23 : 2*p-2 ≠ 3*p-2 := by omega
  simp [S,shortWeight,h1,h2,h3,ne12,ne13,ne23,add_assoc]

abbrev GoodShape (n : ℕ) : Prop :=
  (n+1).Prime ∨ (2 ∣ n+1 ∧ ((n+1)/2).Prime) ∨ (3 ∣ n+1 ∧ ((n+1)/3).Prime)

theorem impossible_shape {n k : ℕ} (h : Matches n k) (hn : 97 ≤ n) (bad : ¬ GoodShape n) : False := by
  obtain ⟨p,hp,e|e|e⟩ := leading_shape h hn
  · exact bad (Or.inl (e ▸ hp))
  · exact bad (Or.inr (Or.inl ⟨⟨p,e⟩,by simpa [e] using hp⟩))
  · exact bad (Or.inr (Or.inr ⟨⟨p,e⟩,by simpa [e] using hp⟩))


end DigitSparse
namespace DigitSparse
open Finset OMA.S_oeis_a284815

private def primeTable : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,
   67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,
   157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,
   257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,
   367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,
   467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,
   599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,
   709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,
   829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,
   967,971,977,983,991,997]

private theorem table_eq : primeTable = (List.range 1002).filter (fun q => decide q.Prime) := by decide +kernel
private theorem table_correct (q : Fin 1002) : q.val ∈ primeTable ↔ q.val.Prime := by
  simp [table_eq,q.isLt]
private theorem table_nodup : primeTable.Nodup := by
  rw [table_eq]
  exact List.Nodup.filter _ List.nodup_range

private def quickPrimes (n : ℕ) := primeTable.filter
  (fun q => decide ((n+1)/4<q ∧ q≤n+1))

private theorem quick_set {n : ℕ} (hu : n ≤ 1000) : (quickPrimes n).toFinset = primes n := by
  ext q
  simp only [quickPrimes,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,
    primes,Finset.mem_filter,Finset.mem_Ioc]
  constructor
  · rintro ⟨tab,hl,hh⟩
    exact ⟨⟨hl,hh⟩,(table_correct ⟨q,by omega⟩).mp tab⟩
  · rintro ⟨⟨hl,hh⟩,hp⟩
    exact ⟨(table_correct ⟨q,by omega⟩).mpr hp,hl,hh⟩

private def rowList : List ℕ → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | q::qs,key => (q,key%1024)::rowList qs (key/1024)

private theorem rowKeys (ps : List ℕ) (key : ℕ) : (rowList ps key).map Prod.fst = ps := by
  induction ps generalizing key with
  | nil => rfl
  | cons p ps ih => simp [rowList,ih]

private def quickBase (n : ℕ) := ((List.range ((n+1)/4)).map (fun i => i+1)).foldl Nat.lcm 1

private theorem quick_base_dvd {n k : ℕ} (h : Matches n k) (hn : 97 ≤ n) : quickBase n ∣ k := by
  have fold (l : List ℕ) : ∀ a : ℕ, a ∣ k → (∀ v ∈ l, v ∣ k) → l.foldl Nat.lcm a ∣ k := by
    induction l with
    | nil => intro a ha _; exact ha
    | cons v l ih =>
      intro a ha ds
      exact ih _ (Nat.lcm_dvd ha (ds _ (by simp))) (fun b hb => ds _ (by simp [hb]))
  apply fold _ 1 (one_dvd _)
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  have := List.mem_range.mp hi
  exact all_short_divide h hn (by omega) (by omega)

private def factor (L : ℕ) (r : ℕ × ℕ) : ℤ := ((L / r.1 * r.2:ℕ):ℤ)
private def coeff (n L t : ℕ) (r : ℕ × ℕ) : ℤ :=
  ((t:ℤ)*(shortWeight n r.1:ℤ)-factor L r)%(L:ℤ)

/-- The base-1024 digits of key give one small correction per large prime, in
increasing order. Checking the closing congruence makes computing inverses in
the proof unnecessary. -/
def fastCheck (n L t key : ℕ) : Bool :=
  let rows := rowList (quickPrimes n) key
  decide (0<L ∧ rows.all (fun r => decide (0 < coeff n L t r ∧
            (L:ℤ) ∣ factor L r*(r.1:ℤ))) = true ∧
    (rows.map (fun r => coeff n L t r*9)).sum < (L:ℤ) ∧
    (L:ℤ) ∣ ((t:ℤ)-(rows.map (factor L)).sum)*(quickBase n:ℤ))

private theorem bounded_row {ι : Type*} (s : Finset ι) (x W F C p : ι → ℤ)
    (k L t B : ℤ) (nz : k ≠ 0) (_hp : 0 < L)
    (bounds : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 9)
    (value : (∑ i ∈ s,W i*x i)=k) (base : B ∣ k)
    (rem : ∀ i ∈ s,p i ∣ k-x i)
    (ann : ∀ i ∈ s,L ∣ F i*p i)
    (close : L ∣ (t-∑ i ∈ s,F i)*B)
    (pos : ∀ i ∈ s,0<C i)
    (co : ∀ i ∈ s,C i ≡ t*W i-F i [ZMOD L])
    (small : (∑ i ∈ s,C i*9)<L) : False := by
  have scaled {a b d : ℤ} (h₁ : L ∣ a*b) (h₂ : b ∣ d) : L ∣ a*d := by
    obtain ⟨u,rfl⟩ := h₂
    exact (mul_assoc a b u) ▸ dvd_mul_of_dvd_left h₁ u
  have sm : L ∣ ∑ i ∈ s,F i*(k-x i) :=
    Finset.dvd_sum (fun i hi => scaled (ann i hi) (rem i hi))
  have rest := scaled close base
  have hsum : (∑ i ∈ s,(t*W i)*x i) = t*k := by simp only [mul_assoc,← Finset.mul_sum,value]
  have eq : (∑ i ∈ s,(t*W i-F i)*x i) = (∑ i ∈ s,F i*(k-x i))+(t-∑ i ∈ s,F i)*k := by
    simp only [sub_mul,mul_sub,sum_sub_distrib,hsum,←sum_mul]
    ring
  have zero : (∑ i ∈ s,C i*x i) ≡ 0 [ZMOD L] :=
    (Int.ModEq.sum (fun i hi => (co i hi).mul_right _)).trans
      (Int.modEq_zero_iff_dvd.mpr (eq ▸ dvd_add sm rest))
  have exists_pos : ∃ i ∈ s, 0<x i := by
    by_contra! none
    apply nz
    rw [← value]
    apply Finset.sum_eq_zero
    intro i hi
    have z := (bounds i hi).1
    have up := none i hi
    rw [show x i=0 by omega,mul_zero]
  obtain ⟨i,hi,xi⟩ := exists_pos
  have lower : 0 < ∑ j ∈ s,C j*x j := Finset.sum_pos'
    (fun j hj => mul_nonneg (pos j hj).le (bounds j hj).1) ⟨i,hi,mul_pos (pos i hi) xi⟩
  have upper : (∑ j ∈ s,C j*x j)<L := lt_of_le_of_lt (Finset.sum_le_sum
    (fun j hj => mul_le_mul_of_nonneg_left (bounds j hj).2 (pos j hj).le)) small
  exact lower.ne' (by simpa only [Int.ModEq,Int.emod_eq_of_lt lower.le upper,Int.zero_emod] using zero)

theorem fast_exclusion {n k : ℕ} (h : Matches n k) (hn : 97 ≤ n) (hu : n ≤ 1000)
    (L t packed : ℕ) (c : fastCheck n L t packed = true) : False := by
  let ps := quickPrimes n
  let rows := rowList ps packed
  let s := rows.toFinset
  have keys : rows.map Prod.fst = ps := rowKeys _ _
  have psnodup : ps.Nodup := List.Nodup.filter _ table_nodup
  have nd : rows.Nodup := List.Nodup.of_map Prod.fst (keys ▸ psnodup)
  have pe : ps.toFinset = primes n := quick_set hu
  have memP {r} (hr : r ∈ s) : r.1 ∈ primes n := by
    rw [← pe,List.mem_toFinset,← keys]
    exact List.mem_map.mpr ⟨r,List.mem_toFinset.mp hr,rfl⟩
  have totals (f : ℕ → ℕ) :
      ∑ r ∈ s,f r.1 = ∑ q ∈ primes n,f q := by
    rw [← pe,List.sum_toFinset _ psnodup,List.sum_toFinset _ nd,←keys]
    simp [List.map_map,Function.comp_def]
  have test := of_decide_eq_true c
  change 0<L ∧ rows.all (fun r => decide (0 < coeff n L t r ∧
    (L:ℤ) ∣ factor L r*(r.1:ℤ))) = true ∧
    (rows.map (fun r => coeff n L t r*9)).sum < (L:ℤ) ∧
    (L:ℤ) ∣ ((t:ℤ)-(rows.map (factor L)).sum)*(quickBase n:ℤ) at test
  obtain ⟨lp,full,short,closing⟩ := test
  have each (r) (hr : r ∈ s) : 0 < coeff n L t r ∧ (L:ℤ) ∣ factor L r*(r.1:ℤ) :=
    of_decide_eq_true (List.all_eq_true.mp full _ (List.mem_toFinset.mp hr))
  obtain ⟨digits,_,val⟩ := sparse h hn
  let x (r : ℕ × ℕ) : ℤ := (k%r.1:ℕ)
  have bounds (r) (hr : r∈s) : 0 ≤ x r ∧ x r ≤ 9 := by
    have d := digits r.1 (memP hr)
    constructor
    · exact Int.natCast_nonneg _
    · dsimp [x]
      exact_mod_cast (show k%r.1 ≤ 9 by omega)
  have vn : (∑ r ∈ s,shortWeight n r.1*(k%r.1))=k := by
    rw [totals (fun p => shortWeight n p*(k%p))]
    refine (sum_congr rfl ?_).trans val
    intro q hq
    rw [shortWeight_eq hn hq]
  have vi : (∑ r ∈ s,(shortWeight n r.1:ℤ)*x r)=(k:ℤ) := by dsimp [x]; exact_mod_cast vn
  have re (r) (_ : r ∈ s) : (r.1:ℤ) ∣ (k:ℤ)-x r := by
    apply Int.modEq_iff_dvd.mp
    change ((k%r.1:ℕ):ℤ)%(r.1:ℤ) = (k:ℤ)%(r.1:ℤ)
    exact_mod_cast Nat.mod_mod k r.1
  have nz : k ≠ 0 := by intro e; have len := h.1; simp [e] at len; omega
  apply bounded_row s x (fun r => (shortWeight n r.1:ℤ)) (factor L) (coeff n L t)
    (fun r => (r.1:ℤ)) (k:ℤ) (L:ℤ) (t:ℤ) (quickBase n)
    (by exact_mod_cast nz) (by exact_mod_cast lp) bounds vi (by exact_mod_cast quick_base_dvd h hn)
    re (fun r hr => (each r hr).2)
  · rwa [List.sum_toFinset _ nd]
  · exact fun r hr => (each r hr).1
  · intro r _
    simp [coeff,Int.ModEq]
  · rwa [List.sum_toFinset _ nd]

end DigitSparse

namespace DigitInitial
open Finset OMA.S_oeis_a284815 DigitSparse
private theorem fixed_residue {n k : ℕ} (h : Matches n k) (L : ℕ)
    (divs : ∀ j < n, j+2 ∣ L) :
    (∑ j ∈ range n, (k%L)%(j+2) * 10^j) % L = k%L := by
  apply congrArg (fun x => x % L)
  calc
    _ = ∑ j ∈ range n, k%(j+2) * 10^j := by
      apply sum_congr rfl
      intro j hj
      rw [Nat.mod_mod_of_dvd k (divs _ (mem_range.mp hj))]
    _ = k := (residue_reconstruction h).symm

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- Only three classes modulo 240 satisfy the low-digit congruence and have a
nonzero leading digit below ten. Each class has 3003 lifts modulo 720720. -/
theorem no_fifteen (k : ℕ) (h : Matches 15 k) : False := by
  have form := residue_reconstruction h
  norm_num [sum_range_succ] at form
  have low : k%80 = (k%2 + k%3*10 + k%4*100 + k%5*1000)%80 := by omega
  have allowed : ∀ b : Fin 240,
      b.val%80 = (b.val%2 + b.val%3*10 + b.val%4*100 + b.val%5*1000)%80 →
      b.val%16 ≠ 0 → b.val%16 < 10 → b.val ∈ ([20,130,161] : List ℕ) := by decide +kernel
  have nz := leading_nonzero h (by decide)
  have dig := small_remainder (m := 16) h (by decide) (by decide)
  have classes := allowed ⟨k%240, Nat.mod_lt _ (by decide)⟩
  simp only [Nat.mod_mod_of_dvd k (by decide : 80 ∣ 240), Nat.mod_mod_of_dvd k (by decide : 2 ∣ 240),
    Nat.mod_mod_of_dvd k (by decide : 3 ∣ 240), Nat.mod_mod_of_dvd k (by decide : 4 ∣ 240),
    Nat.mod_mod_of_dvd k (by decide : 5 ∣ 240), Nat.mod_mod_of_dvd k (by decide : 16 ∣ 240)] at classes
  have hb := classes low nz dig
  let r := k%720720
  have rb : r%240 ∈ ([20,130,161] : List ℕ) := by
    simpa only [r, Nat.mod_mod_of_dvd k (by decide : 240 ∣ 720720)] using hb
  have hr : r < 720720 := Nat.mod_lt _ (by decide)
  let s : Fin 3003 := ⟨r/240, by omega⟩
  have finite : ∀ i : Fin 3003, ([20,130,161] : List ℕ).all (fun b =>
      let v := i.val*240+b
      decide ((∑ j ∈ range 15, v%(j+2)*10^j) % 720720 ≠ v)) = true := by decide +kernel
  have bad := of_decide_eq_true ((List.all_eq_true.mp (finite s)) (r%240) rb)
  change (∑ j ∈ range 15, (s.val*240+r%240)%(j+2)*10^j) %720720 ≠ s.val*240+r%240 at bad
  rw [show s.val*240+r%240=r by dsimp [s]; omega] at bad
  apply bad (fixed_residue h 720720 ?_)
  intro j hj
  interval_cases j <;> decide

set_option maxHeartbeats 4000000 in
/-- The extra digit at modulus 17 is recovered modulo 11; at modulus 18 it is already known. -/
theorem no16_17 (long : Bool) (k : ℕ) (h : Matches (if long then 17 else 16) k) : False := by
  let base (r : ℕ) :=
    r%2 + r%3*10 + r%4*100 + r%5*1000 + r%6*10000 +
      r%7*100000 + r%8*1000000 + r%9*10000000 + r%10*100000000 +
      r%11*1000000000 + r%12*10000000000 + r%13*100000000000 +
      r%14*1000000000000 + r%15*10000000000000 + r%16*100000000000000

  have base_sum (r : ℕ) : base r = ∑ j ∈ range 15, r%(j+2)*10^j := by
    norm_num [base, sum_range_succ]

  let value (long : Bool) (r d : ℕ) :=
    base r + d*10^15 + if long then r%18*10^16 else 0

  let rejected (long : Bool) (r d : ℕ) : Bool :=
    let v := value long r d
    decide ((if long then r%18 else d) = 0 ∨ v%720720 ≠ r ∨ v%17 ≠ d)

  -- Modulo 11, the coefficients of the new digits are minus one and one.
  let guess (long : Bool) (r : ℕ) :=
    (base r % 11 + (if long then r%18 else 0) + 11 - r%11)%11

  let test (i : ℕ) : Bool :=
    ([0,20,130,161] : List ℕ).all (fun b =>
      let r := i*240+b
      rejected false r (guess false r) && rejected true r (guess true r))

  let block (c : ℕ) : Bool := (List.range 32).all (fun t => test (c*32+t))

  have blocks (c : Fin 94) : block c.val = true := by
    dsimp only [block, test, rejected, guess, value, base]
    fin_cases c <;> decide +kernel

  have table (i : Fin 3003) : test i.val = true := by
    let c : Fin 94 := ⟨i.val/32, by have := i.isLt; omega⟩
    have b := (List.all_eq_true.mp (blocks c)) (i.val%32) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    have eq : c.val*32 + i.val%32 = i.val := by dsimp [c]; omega
    simpa only [eq] using b
  let r := k%720720
  have divs : ∀ j : Fin 15, j.val+2 ∣ 720720 := by decide
  have base_eq : base r = base k := by
    rw [base_sum, base_sum]
    apply sum_congr rfl
    intro j hj
    rw [show r%(j+2) = k%(j+2) from Nat.mod_mod_of_dvd k (divs ⟨j,mem_range.mp hj⟩)]
  have rem18 : r%18=k%18 := Nat.mod_mod_of_dvd k (by decide)
  have shape := residue_reconstruction h
  have rep : k = value long r (k%17) := by
    cases long
    · change k = ∑ j ∈ range (15+1), k%(j+2)*10^j at shape
      rw [sum_range_succ] at shape
      change k = base r + k%17*10^15 + 0
      rw [base_eq, base_sum k, add_zero]
      exact shape
    · change k = ∑ j ∈ range ((15+1)+1), k%(j+2)*10^j at shape
      rw [sum_range_succ, sum_range_succ] at shape
      change k = base r + k%17*10^15 + r%18*10^16
      rw [base_eq, base_sum k, rem18]
      exact shape
  have low : k%80 = (k%2 + k%3*10 + k%4*100 + k%5*1000)%80 := by
    cases long <;> norm_num [sum_range_succ] at shape <;> omega
  have classes : ∀ b : Fin 240,
      b.val%80 = (b.val%2 + b.val%3*10 + b.val%4*100 + b.val%5*1000)%80 →
      b.val%16 < 10 → b.val ∈ ([0,20,130,161] : List ℕ) := by decide +kernel
  have digs := small_remainder h (m:=16) (by decide) (by cases long <;> decide)
  have hc := classes ⟨k%240,Nat.mod_lt _ (by decide)⟩
  simp only [Nat.mod_mod_of_dvd k (by decide : 80 ∣ 240), Nat.mod_mod_of_dvd k (by decide : 2 ∣ 240),
    Nat.mod_mod_of_dvd k (by decide : 3 ∣ 240), Nat.mod_mod_of_dvd k (by decide : 4 ∣ 240),
    Nat.mod_mod_of_dvd k (by decide : 5 ∣ 240), Nat.mod_mod_of_dvd k (by decide : 16 ∣ 240)] at hc
  have hb : r%240 ∈ ([0,20,130,161] : List ℕ) := by
    simpa only [r, Nat.mod_mod_of_dvd k (by decide : 240 ∣ 720720)] using hc low digs
  have hr : r < 720720 := Nat.mod_lt _ (by decide)
  let i : Fin 3003 := ⟨r/240, by omega⟩
  have hi : i.val*240+r%240 = r := by dsimp [i]; omega
  have dig17 := small_remainder h (m:=17) (by decide) (by cases long <;> decide)
  have rem11 : r%11=k%11 := Nat.mod_mod_of_dvd k (by decide)
  have plus : (k+k%17)%11 = (base r + (if long then r%18 else 0))%11 := by
    calc
      _ = (value long r (k%17) + k%17)%11 := congrArg (fun x => (x+k%17)%11) rep
      _ = _ := by cases long <;> simp [value] <;> omega
  have guessed : guess long r = k%17 := by
    unfold guess
    rw [rem11]
    omega
  have both := (List.all_eq_true.mp (table i)) (r%240) hb
  rw [hi] at both
  simp only [Bool.and_eq_true] at both
  have dt : rejected long r (guess long r) = true := by
    cases long
    · exact both.1
    · exact both.2
  rw [guessed] at dt
  have bad := of_decide_eq_true dt
  change (if long then r%18 else k%17)=0 ∨ value long r (k%17)%720720 ≠ r ∨
    value long r (k%17)%17 ≠ k%17 at bad
  rw [← rep] at bad
  have nz := leading_nonzero h (by cases long <;> decide)
  rcases bad with zero | mod1 | mod2
  · cases long
    · exact nz zero
    · exact nz (rem18 ▸ zero)
  · exact mod1 rfl
  · exact mod2 rfl

end DigitInitial


/-!
OEIS A284815, lengths 18 through 25. The decimal digit in place m-2 is k mod m.
The starting residue is modulo 720720, as in the first three finite cases of
commit ededa68cd26095f580234912ac2923a118fb5016. The two recovery congruences
below remove the unknown digits at moduli 17, 19 and 23 from the search.
-/
namespace Digit18to25

open OMA.S_oeis_a284815 Finset

private theorem remainder_lt {n k m : ℕ} (h : Matches n k) (hm : 2 ≤ m)
    (hu : m ≤ n+1) : k%m < 10 := by
  have hj : m-2 < (Nat.digits 10 k).length := by rw [h.1]; omega
  have eq := h.2 (m-2) hj
  rw [Nat.sub_add_cancel hm] at eq
  rw [eq]
  exact Nat.digits_lt_base (by decide) (List.getElem_mem hj)

private theorem digits_sum (ds : List ℕ) :
    Nat.ofDigits 10 ds = ∑ j ∈ range ds.length, ds[j]?.getD 0 * 10^j := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [Nat.ofDigits_cons, ih, List.length_cons, sum_range_succ']
    simp [pow_succ, mul_sum, Nat.mul_comm, Nat.mul_assoc, Nat.add_comm]

private theorem reconstruction {n k : ℕ} (h : Matches n k) :
    k = ∑ j ∈ range n, k%(j+2)*10^j := by
  calc
    k = Nat.ofDigits 10 (Nat.digits 10 k) := (Nat.ofDigits_digits ..).symm
    _ = _ := by
      rw [digits_sum,h.1]
      apply sum_congr rfl
      intro j hj
      have hj' : j < (Nat.digits 10 k).length := h.1 ▸ mem_range.mp hj
      rw [List.getElem?_eq_getElem hj', h.2 j hj']
      rfl

private theorem low_four {n k : ℕ} (h : Matches n k) (hn : 4 ≤ n) :
    k ≡ k%2+k%3*10+k%4*100+k%5*1000 [MOD 10000] := by
  let f (j : ℕ) := k%(j+2)*10^j
  have eq : k = (∑ j ∈ range 4, f j) + ∑ j ∈ range (n-4), f (4+j) := by
    rw [← sum_range_add, Nat.add_sub_of_le hn]
    exact reconstruction h
  have hd : 10000 ∣ ∑ j ∈ range (n-4), f (4+j) := by
    apply Finset.dvd_sum
    intro j _
    dsimp [f]
    rw [pow_add]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  change k%10000 = _
  calc
    _ = _ := congrArg (fun x => x%10000) eq
    _ = _ := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, add_zero, Nat.mod_mod]
      norm_num [f, sum_range_succ]

/-- Every digit except the ones at moduli 17, 19 and 23. The digit for modulus
25, when present, is determined by the two least significant decimal places. -/
def known (t r : ℕ) : ℕ :=
  r%2 + r%3*10 + r%4*10^2 + r%5*10^3 + r%6*10^4 + r%7*10^5 +
  r%8*10^6 + r%9*10^7 + r%10*10^8 + r%11*10^9 + r%12*10^10 +
  r%13*10^11 + r%14*10^12 + r%15*10^13 + r%16*10^14 + r%18*10^16 +
  (if 1 ≤ t then r%20*10^18 else 0) +
  (if 2 ≤ t then r%21*10^19 else 0) +
  (if 3 ≤ t then r%22*10^20 else 0) +
  (if 5 ≤ t then r%24*10^22 else 0) +
  (if 6 ≤ t then (r%2 + r%3*10)%25*10^23 else 0) +
  (if 7 ≤ t then r%26*10^24 else 0)

/-- If a, b and c are the missing digits, this is a + 100b + c. -/
def code (w r : ℕ) := (w%1001 + 1001 - r%1001)%1001

/-- Recover c by inverting 12 modulo 17. -/
def third (w z : ℕ) := (10*(z%100%17 + 17 - (w+10^15*z)%17))%17

def checked (t r : ℕ) : Bool :=
  let w := known t r
  let z := code w r
  let c := third w z
  let v := w + 10^15*(z+999999*c)
  decide (18 < z%100 ∨ 9 < z/100 ∨ 9 < c ∨ z%100 < c ∨ 9 < z%100-c ∨
    (t < 4 ∧ c ≠ 0) ∨ v = 0 ∨ v%720720 ≠ r ∨ v%17 ≠ z%100-c ∨
    v%19 ≠ z/100 ∨ (4 ≤ t ∧ v%23 ≠ c))

private def short (r : ℕ) :=
  ([11,12,13,14,15,16,18] : List ℕ).all (fun m => decide (r%m < 10))

private def test (i : ℕ) : Bool :=
  ([0,20,130,161] : List ℕ).all (fun b =>
    let r := i*240+b
    !short r || (List.range 8).all (fun t => checked t r))

private def block (c : ℕ) : Bool := (List.range 32).all (fun j => test (c*32+j))

set_option maxHeartbeats 3200000 in
private theorem blocks (b : Fin 94) : block b.val = true := by
  fin_cases b <;> decide +kernel

private theorem table {r t : ℕ} (hr : r < 720720)
    (hb : r%240 ∈ ([0,20,130,161] : List ℕ)) (hs : short r = true)
    (ht : t < 8) : checked t r = true := by
  let i := r/240
  let b : Fin 94 := ⟨i/32, by dsimp [i]; omega⟩
  have sub := (List.all_eq_true.mp (blocks b)) (i%32) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have eq : b.val*32 + i%32 = i := by dsimp [b]; omega
  rw [eq] at sub
  have got := (List.all_eq_true.mp sub) (r%240) hb
  rw [show i*240+r%240 = r by dsimp [i]; omega] at got
  dsimp only at got
  rw [hs] at got
  simp only [Bool.not_true, Bool.false_or] at got
  exact (List.all_eq_true.mp got) t (List.mem_range.mpr ht)

private theorem expansion {t k : ℕ} (ht : t < 8) (lo : k%25=(k%2 + k%3*10)%25) :
    (∑ j ∈ range (18+t), k%(j+2)*10^j) = known t k +
      10^15*(k%17+100*(k%19)+(if 4 ≤ t then k%23 else 0)+999999*(if 4 ≤ t then k%23 else 0)) := by
  interval_cases t <;> norm_num [sum_range_succ,known] <;> try rw [lo]
  all_goals ring

private theorem low_mod25 (k : ℕ)
    (low : k%25=(k%2+k%3*10+k%4*100+k%5*1000)%25) : k%25=(k%2 + k%3*10)%25 := by
  calc
    _ = _ := low
    _ = ((k%2+k%3*10) + 25*(4*(k%4)+40*(k%5)))%25 := by congr 1; ring
    _ = _ := by simp

private theorem recover_code {k w z : ℕ} (bound : z < 1001) (hm : (k+z)%1001=w%1001) :
    code w k = z := by
  unfold code
  omega

private theorem split_code {a b c : ℕ} (ha : a < 10) (hc : c < 10) :
    (a+100*b+c)%100 = a+c ∧ (a+100*b+c)/100=b := by omega

set_option maxHeartbeats 1200000 in
theorem no_match {t k : ℕ} (ht : t < 8) (h : Matches (18+t) k) : False := by
  let r := k%720720
  let c := if 4 ≤ t then k%23 else 0
  let z := k%17 + 100*(k%19) + c
  let w := known t r
  have rem (m : ℕ) (hm : m ∣ 720720) : r%m = k%m := Nat.mod_mod_of_dvd k hm
  have known_eq : w = known t k := by
    unfold w known
    simp only [rem _ (by decide : 2 ∣ 720720), rem _ (by decide : 3 ∣ 720720),
      rem _ (by decide : 4 ∣ 720720), rem _ (by decide : 5 ∣ 720720),
      rem _ (by decide : 6 ∣ 720720), rem _ (by decide : 7 ∣ 720720),
      rem _ (by decide : 8 ∣ 720720), rem _ (by decide : 9 ∣ 720720),
      rem _ (by decide : 10 ∣ 720720), rem _ (by decide : 11 ∣ 720720),
      rem _ (by decide : 12 ∣ 720720), rem _ (by decide : 13 ∣ 720720),
      rem _ (by decide : 14 ∣ 720720), rem _ (by decide : 15 ∣ 720720),
      rem _ (by decide : 16 ∣ 720720), rem _ (by decide : 18 ∣ 720720),
      rem _ (by decide : 20 ∣ 720720), rem _ (by decide : 21 ∣ 720720),
      rem _ (by decide : 22 ∣ 720720), rem _ (by decide : 24 ∣ 720720),
      rem _ (by decide : 26 ∣ 720720)]
  have low := low_four h (by omega)
  have low25 : k%25=(k%2 + k%3*10)%25 := by
    exact low_mod25 k (low.of_dvd (by decide : 25 ∣ 10000))
  have rep : k = w + 10^15*(z+999999*c) := by
    rw [known_eq]
    exact (reconstruction h).trans (expansion ht low25)
  have dig17 := remainder_lt (m:=17) h (by decide) (by omega)
  have dig19 := remainder_lt (m:=19) h (by decide) (by omega)
  have dig23 : c < 10 := by
    dsimp [c]
    split_ifs with hc
    · exact remainder_lt (m:=23) h (by decide) (by omega)
    · decide
  have hzsmall : z < 1001 := by dsimp [z]; omega
  obtain ⟨zlo,zhi⟩ : z%100 = k%17 + c ∧ z/100 = k%19 := split_code dig17 dig23
  have mod1 : (k+z)%1001 = w%1001 := by
    calc
      _ = (w+10^15*(z+999999*c)+z)%1001 := congrArg (fun x => (x+z)%1001) rep
      _ = (w + 1001*(999000999001*z+999000000000000000*c))%1001 := by congr 1; ring
      _ = _ := by simp
  have hz : code w r = z := by
    unfold code
    rw [rem 1001 (by decide)]
    exact recover_code hzsmall mod1
  have mod2 : ((w+10^15*z)%17+12*c)%17 = z%100%17 := by
    calc
      _ = (w+10^15*z+12*c)%17 := Nat.mod_add_mod ..
      _ = (w+10^15*(z+999999*c)+c)%17 := by
        have eq : w+10^15*(z+999999*c)+c = (w+10^15*z+12*c) + 17*(58823470588235294117*c) := by ring
        rw [eq]; simp
      _ = (k+c)%17 := congrArg (fun x => (x+c)%17) rep.symm
      _ = _ := by rw [zlo, Nat.mod_add_mod]
  have hc : third w z = c := by
    unfold third
    rw [← mod2]
    have inv : ∀ a d : Fin 17, (10*((a.val+12*d.val)%17+17-a.val))%17 = d.val := by decide +kernel
    exact inv ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨c,by omega⟩
  have rsmall : r < 720720 := Nat.mod_lt _ (by decide)
  have classes : ∀ b : Fin 240, b.val%80 = (b.val%2+b.val%3*10+b.val%4*100+b.val%5*1000)%80 →
      b.val%16 < 10 → b.val ∈ ([0,20,130,161] : List ℕ) := by decide +kernel
  have classk := classes ⟨k%240,Nat.mod_lt _ (by decide)⟩
  simp only [Nat.mod_mod_of_dvd k (by decide : 80 ∣ 240), Nat.mod_mod_of_dvd k (by decide : 2 ∣ 240),
    Nat.mod_mod_of_dvd k (by decide : 3 ∣ 240), Nat.mod_mod_of_dvd k (by decide : 4 ∣ 240),
    Nat.mod_mod_of_dvd k (by decide : 5 ∣ 240), Nat.mod_mod_of_dvd k (by decide : 16 ∣ 240)] at classk
  have hb : r%240 ∈ ([0,20,130,161] : List ℕ) := by
    rw [rem 240 (by decide)]
    exact classk (low.of_dvd (by decide : 80 ∣ 10000)) (remainder_lt h (by decide) (by omega))
  have hs : short r = true := by
    apply List.all_eq_true.mpr
    intro m hm
    have dm : ∀ a ∈ ([11,12,13,14,15,16,18] : List ℕ), a ∣ 720720 := by decide
    rw [rem m (dm m hm)]
    apply decide_eq_true
    have bounds : ∀ a ∈ ([11,12,13,14,15,16,18] : List ℕ), 2 ≤ a ∧ a ≤ 18 := by decide
    obtain ⟨hl,hu⟩ := bounds m hm
    exact remainder_lt h hl (by omega)
  have b := table rsmall hb hs ht
  change decide (18 < (code w r)%100 ∨ 9 < (code w r)/100 ∨ 9 < third w (code w r) ∨
    (code w r)%100 < third w (code w r) ∨ 9 < (code w r)%100 - third w (code w r) ∨
    (t < 4 ∧ third w (code w r) ≠ 0) ∨ w+10^15*(code w r+999999*third w (code w r))=0 ∨
    (w+10^15*(code w r+999999*third w (code w r)))%720720≠r ∨
    (w+10^15*(code w r+999999*third w (code w r)))%17≠(code w r)%100-third w (code w r) ∨
    (w+10^15*(code w r+999999*third w (code w r)))%19≠(code w r)/100 ∨
    (4 ≤ t ∧ (w+10^15*(code w r+999999*third w (code w r)))%23≠third w (code w r))) = true at b
  rw [hz, hc, ← rep, zlo, zhi] at b
  have bad := of_decide_eq_true b
  have nz : k ≠ 0 := by
    intro e
    have len := h.1
    simp [e] at len
    exact (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide : 0 < 18) (Nat.le_add_right 18 t))) len
  have cr : t < 4 → c = 0 := fun hh => if_neg (by omega)
  have cl : 4 ≤ t → c = k%23 := fun hh => if_pos hh
  simp only [Nat.add_sub_cancel] at bad
  rcases bad with bad | bad | bad | bad | bad | ⟨ht',hc'⟩ | bad | bad | bad | bad | ⟨ht',hc'⟩
  · exact (Nat.not_lt_of_ge (Nat.add_le_add (Nat.le_of_lt_succ dig17) (Nat.le_of_lt_succ dig23))) bad
  · exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ dig19)) bad
  · exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ dig23)) bad
  · exact (Nat.not_lt_of_ge (Nat.le_add_left _ _)) bad
  · exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ dig17)) bad
  · exact hc' (cr ht')
  · exact nz bad
  · exact bad rfl
  · exact bad rfl
  · exact bad rfl
  · exact hc' (cl ht').symm

theorem lengths_18_through_25 {n k : ℕ} (lo : 18 ≤ n) (hi : n ≤ 25) : ¬ Matches n k := by
  intro h
  obtain ⟨t, rfl⟩ : ∃ t, n = 18+t := ⟨n-18,by omega⟩
  exact no_match (by omega) h


end Digit18to25

namespace DigitLow
open Finset OMA.S_oeis_a284815 DigitSparse OMA.R_oeis_a284815_R1

private theorem low_four {n k : ℕ} (h : Matches n k) (hn : 4 ≤ n) :
    k ≡ k%2+k%3*10+k%4*100+k%5*1000 [MOD 10000] := by
  let f (j : ℕ) := k%(j+2)*10^j
  have eq : k = (∑ j ∈ range 4, f j) + ∑ j ∈ range (n-4), f (4+j) := by
    rw [← sum_range_add, Nat.add_sub_of_le hn]
    exact residue_reconstruction h
  have hd : 10000 ∣ ∑ j ∈ range (n-4), f (4+j) := by
    apply Finset.dvd_sum
    intro j _
    dsimp [f]
    rw [pow_add]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  change k%10000 = _
  calc
    _ = _ := congrArg (fun x => x%10000) eq
    _ = _ := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, add_zero, Nat.mod_mod]
      norm_num [f, sum_range_succ]

theorem mandatory {n k : ℕ} (h : Matches n k) (hn : 23 ≤ n) : 1200 ∣ k := by
  have low := low_four h (by omega)
  have cert : ∀ b : Fin 240, b.val%80 = (b.val%2+b.val%3*10+b.val%4*100+b.val%5*1000)%80 →
      b.val%15<10 → b.val%16<10 → b.val%24<10 → b.val=0 := by decide +kernel
  have hc := cert ⟨k%240,Nat.mod_lt _ (by decide)⟩
  simp only [Nat.mod_mod_of_dvd k (by decide : 80 ∣ 240),Nat.mod_mod_of_dvd k (by decide : 2 ∣ 240),
    Nat.mod_mod_of_dvd k (by decide : 3 ∣ 240),Nat.mod_mod_of_dvd k (by decide : 4 ∣ 240),
    Nat.mod_mod_of_dvd k (by decide : 5 ∣ 240),Nat.mod_mod_of_dvd k (by decide : 15 ∣ 240),
    Nat.mod_mod_of_dvd k (by decide : 16 ∣ 240),Nat.mod_mod_of_dvd k (by decide : 24 ∣ 240)] at hc
  have d240 := Nat.dvd_of_mod_eq_zero (hc (low.of_dvd (by decide : 80 ∣ 10000))
    (small_remainder (m:=15) h (by decide) (by omega))
    (small_remainder (m:=16) h (by decide) (by omega))
    (small_remainder (m:=24) h (by decide) (by omega)))
  change k%10000 = _ at low
  simp only [Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 2 ∣ 240) d240),
    Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 3 ∣ 240) d240),
    Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 4 ∣ 240) d240),
    Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 5 ∣ 240) d240),
    zero_mul,zero_add,Nat.zero_mod] at low
  have d25 := dvd_trans (by decide : 25 ∣ 10000) (Nat.dvd_of_mod_eq_zero low)
  exact (show Nat.lcm 240 25 = 1200 by decide) ▸ Nat.lcm_dvd d240 d25

def bigP (n : ℕ) := (Icc 11 (n+1)).filter Nat.Prime
def smallM (n : ℕ) := (Icc 2 (n+1)).filter (fun m => ∀ p ∈ bigP n, ¬p ∣ m)
def base (n r : ℕ) := ∑ j ∈ (range n).filter (fun j => ∀ p ∈ bigP n, ¬p ∣ j+2), r%(j+2)*10^j
abbrev Good (n r : ℕ) := (∀ m ∈ smallM n, r%m<10) ∧ (n+1 ∈ smallM n → 0 < r%(n+1))
abbrev Factors (n : ℕ) := ∀ m ∈ smallM n, m ∣ 151200

theorem residue {n k : ℕ} (h : Matches n k) (hn : 26 ≤ n) (fac : Factors n) :
    ∃ i : Fin 126, k%151200 = 1200*i.val ∧ Good n (1200*i.val) := by
  let r := k%151200
  have dv : 1200 ∣ r := (Nat.dvd_mod_iff (by decide : 1200 ∣ 151200)).mpr (mandatory h (by omega))
  obtain ⟨i,hi⟩ := dv
  have hr : r < 151200 := Nat.mod_lt _ (by decide)
  refine ⟨⟨i,by omega⟩,hi,?_⟩
  change Good n (1200*i)
  rw [← hi]
  constructor
  · intro m hm
    rw [show r%m=k%m from Nat.mod_mod_of_dvd k (fac m hm)]
    obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hm).1
    exact small_remainder h hl hu
  · intro hm
    rw [show r%(n+1)=k%(n+1) from Nat.mod_mod_of_dvd k (fac _ hm)]
    exact Nat.pos_of_ne_zero (leading_nonzero h (by omega))

private theorem value {n k r : ℕ} (h : Matches n k) (hi : n ≤ 40) (hr : k%151200=r) (fac : Factors n) :
    base n r + ∑ p ∈ bigP n, weight n p * (k%p) = k := by
  let P := bigP n
  have site {j : ℕ} (hj : j < n) :
      (if ∀p ∈ P, ¬p ∣ j+2 then r%(j+2) else 0) +
      (∑ p ∈ P, if p ∣ j+2 then k%p else 0) = k%(j+2) := by
    by_cases ex : ∃ p ∈ P, p ∣ j+2
    · obtain ⟨p,hp,dp⟩ := ex
      obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hp).1
      rw [if_neg (fun hh => hh p hp dp),zero_add,sum_eq_single p]
      · rw [if_pos dp]
        exact equal_remainders h (by omega) dp (by omega) (by omega)
      · intro q hq ne
        apply if_neg
        intro dq
        obtain ⟨u,eu⟩ := dp
        rw [eu] at dq
        rcases (mem_filter.mp hq).2.dvd_mul.mp dq with qp | qt
        · exact ne ((Nat.prime_dvd_prime_iff_eq (mem_filter.mp hq).2 (mem_filter.mp hp).2).mp qp)
        · have uu : u < 4 := by
            by_contra! h4
            have := Nat.mul_le_mul_left p h4
            omega
          have up : 0 < u := by by_contra! hh; simp [show u=0 by omega] at eu
          have ql := (mem_Icc.mp (mem_filter.mp hq).1).1
          have := Nat.le_of_dvd up qt
          omega
      · simp [hp]
    · have no : ∀p ∈ P, ¬p ∣ j+2 := fun p hp d => ex ⟨p,hp,d⟩
      rw [if_pos no,sum_eq_zero (fun p hp => if_neg (no p hp)),add_zero,← hr]
      exact Nat.mod_mod_of_dvd k (fac _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,no⟩))
  have eb : base n r = ∑ j ∈ range n, (if ∀p∈P,¬p∣j+2 then r%(j+2) else 0)*10^j := by
    simp [base,P,sum_filter,ite_mul]
  have es : (∑ p ∈ bigP n, weight n p*(k%p)) =
      ∑ j ∈ range n, (∑ p ∈ P, if p ∣ j+2 then k%p else 0)*10^j := by
    simp_rw [weight,sum_filter,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp [P,Nat.mul_comm]
  rw [eb,es,← sum_add_distrib]
  refine (sum_congr rfl ?_).trans (residue_reconstruction h).symm
  intro j hj
  rw [← add_mul,site (mem_range.mp hj)]

def scale (n p : ℕ) := if 3*p ≤ n+1 then 6 else if 2*p ≤ n+1 then 2 else 1

private theorem scale_dvd {n k : ℕ} (h : Matches n k) (hn : 26 ≤ n) (p : ↥(bigP n)) :
    scale n p.val ∣ k%p.val := by
  have hl := (mem_Icc.mp (mem_filter.mp p.property).1).1
  have mk := mandatory h (by omega)
  have cf (t : ℕ) (ht : 2 ≤ t*p.val) (hu : t*p.val ≤ n+1) (div : t ∣ 1200) : t ∣ k%p.val := by
    rw [equal_remainders h (by omega : 10 ≤ p.val) (dvd_mul_left p.val t) ht hu]
    exact (Nat.dvd_mod_iff (dvd_mul_right t p.val)).mpr (dvd_trans div mk)
  unfold scale
  split_ifs with h3 h2
  · exact (show Nat.lcm 2 3=6 by decide) ▸ Nat.lcm_dvd (cf 2 (by omega) (by omega) (by decide)) (cf 3 (by omega) h3 (by decide))
  · exact cf 2 (by omega) h2 (by decide)
  · exact one_dvd _

private theorem affine {ι : Type*} [Fintype ι] (k r v L : ℤ) (w E a p : ι → ℤ)
    (val : v+(∑ i,w i*a i)=k) (zr : (151200:ℤ) ∣ k-r) (rem : ∀ i,p i ∣ k-a i)
    (ew : ∀i,L ∣ E i*p i) (zw : L ∣ (1-∑i,E i)*151200) :
    (v-(1-∑i,E i)*r)+(∑i,(w i-E i)*a i) ≡ 0 [ZMOD L] := by
  have scaled {a s v : ℤ} (h₁ : L ∣ a*s) (h₂ : s ∣ v) : L ∣ a*v := by
    obtain ⟨u,rfl⟩ := h₂
    rw [← mul_assoc]
    exact dvd_mul_of_dvd_left h₁ u
  have a₁ : L ∣ ∑ i,E i*(k-a i) := Finset.dvd_sum (fun i _ => scaled (ew i) (rem i))
  have a₂ := scaled zw zr
  apply Int.modEq_zero_iff_dvd.mpr
  have he : (v-(1-∑i,E i)*r)+(∑i,(w i-E i)*a i) =
      (∑i,E i*(k-a i))+(1-∑i,E i)*(k-r) := by
    simp only [sub_mul,mul_sub,sum_sub_distrib,← sum_mul,one_mul]
    linear_combination val
  exact he ▸ dvd_add a₁ a₂

def E (L p : ℕ) : ℤ := ((L/p:ℕ):ℤ) * Nat.gcdA (L/p) p
def weights (n r L : ℕ) : Option ↥(bigP n) → ℤ
  | none => (base n r:ℤ)-(1-∑ i : ↥(bigP n),E L i.val)*r
  | some i => ((weight n i.val:ℤ)-E L i.val)*(scale n i.val:ℤ)
def bounds (n : ℕ) : Option ↥(bigP n) → ℤ
  | none => 1
  | some i => ((9/scale n i.val:ℕ):ℤ)

theorem by_certificate {n k r : ℕ} (h : Matches n k) (hn : 26 ≤ n) (hi : n ≤ 40)
    (fac : Factors n) (hr : k%151200=r) (lead : Option ↥(bigP n))
    (top : ∀ p, lead=some p → p.val ∣ n+1) (L : ℕ) {κ : Type*} [Fintype κ] (t b : κ → ℤ)
    (ew : ∀ i : ↥(bigP n), (L:ℤ) ∣ E L i.val * (i.val:ℤ))
    (zw : (L:ℤ) ∣ (1-∑ i : ↥(bigP n),E L i.val) * 151200)
    (short : ∀ j, (∑ i, |DigitDualCertificate.balanced (t j * weights n r L i) L| * bounds n i) < L)
    (decoding : ∀ i, (∑ j, b j * DigitDualCertificate.balanced (t j * weights n r L i) L) ≡
      (if i=lead then 1 else 0) [ZMOD 1009]) : False := by
  let a (i : ↥(bigP n)) : ℤ := (k%i.val:ℕ)
  let x : Option ↥(bigP n) → ℤ := fun o => o.elim 1 (fun i => ((k%i.val / scale n i.val:ℕ):ℤ))
  have scaled (i : ↥(bigP n)) : (scale n i.val:ℤ)*x (some i) = a i := by
    dsimp [x,a]; exact_mod_cast Nat.mul_div_cancel' (scale_dvd h hn i)
  have box (i) : 0 ≤ x i ∧ x i ≤ bounds n i := by
    cases i with
    | none => change 0 ≤ (1:ℤ) ∧ (1:ℤ) ≤ 1; decide
    | some i =>
      have mem := mem_Icc.mp (mem_filter.mp i.property).1
      have sm := small_remainder (m:=i.val) h (by omega) mem.2
      constructor
      · exact Int.natCast_nonneg _
      · dsimp [x,bounds]
        exact_mod_cast Nat.div_le_div_right (c:=scale n i.val) (show k%i.val ≤ 9 by omega)
  have vn : base n r + (∑ i : ↥(bigP n), weight n i.val*(k%i.val))=k := by
    rw [Finset.univ_eq_attach,Finset.sum_attach (bigP n) (fun i => weight n i*(k%i))]
    exact value h hi hr fac
  have vi : (base n r:ℤ)+(∑ i : ↥(bigP n),(weight n i.val:ℤ)*a i)=(k:ℤ) := by
    dsimp [a]; exact_mod_cast vn
  have rm : (151200:ℤ) ∣ (k:ℤ)-(r:ℤ) := by
    apply Int.modEq_iff_dvd.mp
    change (r:ℤ)%151200 = (k:ℤ)%151200
    rw [← hr]
    exact_mod_cast Nat.mod_mod k 151200
  have rp (i : ↥(bigP n)) : (i.val:ℤ) ∣ (k:ℤ)-a i := by
    apply Int.modEq_iff_dvd.mp
    change ((k%i.val:ℕ):ℤ)%(i.val:ℤ)=(k:ℤ)%(i.val:ℤ)
    exact_mod_cast Nat.mod_mod k i.val
  have af := affine (k:ℤ) r (base n r) L (fun i : ↥(bigP n) => (weight n i.val:ℤ))
    (fun i => E L i.val) a (fun i => (i.val:ℤ)) vi rm rp ew zw
  have orig : (∑ i, weights n r L i*x i) ≡ 0 [ZMOD (L:ℤ)] := by
    rw [Fintype.sum_option]
    change _*1 + (∑ i : ↥(bigP n), (((weight n i.val:ℤ)-E L i.val)*(scale n i.val:ℤ)) * x (some i)) ≡ 0 [ZMOD (L:ℤ)]
    simpa only [weights,one_mul,mul_one,mul_assoc,scaled] using af
  have bound : bounds n lead < 1009 := by
    cases lead with
    | none => change (1:ℤ)<1009; decide
    | some p =>
      change ((9/scale n p.val:ℕ):ℤ)<1009
      exact lt_of_le_of_lt (by exact_mod_cast Nat.div_le_self 9 (scale n p.val)) (by decide : (9:ℤ)<1009)
  have hit := DigitDualCertificate.leading_coordinate_zero x (bounds n) (weights n r L)
    t b (fun j i => DigitDualCertificate.balanced (t j * weights n r L i) L)
    lead L 1009 box orig (fun _ _ => DigitDualCertificate.balanced_congr _ _) short decoding bound
  cases lead with
  | none => norm_num [x] at hit
  | some p =>
    have eq := scaled p
    rw [hit,mul_zero] at eq
    dsimp [a] at eq
    apply leading_nonzero h (by omega)
    have hl := (mem_Icc.mp (mem_filter.mp p.property).1).1
    rw [← equal_remainders h (by omega : 10 ≤ p.val) (top p rfl) (by omega) le_rfl]
    exact_mod_cast eq.symm

end DigitLow

namespace DigitLow
open OMA.S_oeis_a284815

set_option maxHeartbeats 1500000 in
private theorem case_26_3600 {k : ℕ} (h : Matches 26 k) (remainder : k%151200=3600) : False := by
  let rows : List (ℤ × ℤ) := [(160459696133,92),
    (368961,92),
    (45797716,917),
    (150770463,92),
    (160495560329,825)]
  let lead : Option ↥(bigP 26) := none
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 160626866400 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 1500000 in
private theorem case_26_16800 {k : ℕ} (h : Matches 26 k) (remainder : k%151200=16800) : False := by
  let rows : List (ℤ × ℤ) := [(160591002204,917),
    (160626497439,46),
    (160581068684,825),
    (29397912,871),
    (160609652888,917)]
  let lead : Option ↥(bigP 26) := none
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 160626866400 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 1500000 in
private theorem case_26_25200 {k : ℕ} (h : Matches 26 k) (remainder : k%151200=25200) : False := by
  let rows : List (ℤ × ℤ) := [(35864196,184),
    (160541358045,825),
    (160581068684,825),
    (81292951,917),
    (160574602400,92)]
  let lead : Option ↥(bigP 26) := none
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 160626866400 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 1500000 in
private theorem case_26_27600 {k : ℕ} (h : Matches 26 k) (remainder : k%151200=27600) : False := by
  let rows : List (ℤ × ℤ) := [(131306071,92),
    (160478346817,92),
    (160476095937,917),
    (160593253084,825)]
  let lead : Option ↥(bigP 26) := none
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 160626866400 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 1500000 in
private theorem case_26_36000 {k : ℕ} (h : Matches 26 k) (remainder : k%151200=36000) : False := by
  let rows : List (ℤ × ℤ) := [(368961,963),
    (45797716,46),
    (160576853280,917),
    (16399804,871),
    (160574602400,917)]
  let lead : Option ↥(bigP 26) := none
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 160626866400 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 1500000 in
private theorem case_26_70800 {k : ℕ} (h : Matches 26 k) (remainder : k%151200=70800) : False := by
  let rows : List (ℤ × ℤ) := [(167170267,917),
    (160426451778,917),
    (160581068684,917),
    (160576853280,92),
    (114906267,825)]
  let lead : Option ↥(bigP 26) := none
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 160626866400 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 1500000 in
private theorem case_26_79200 {k : ℕ} (h : Matches 26 k) (remainder : k%151200=79200) : False := by
  let rows : List (ℤ × ℤ) := [(160581068684,92),
    (33244355,917),
    (160610466596,46),
    (81292951,46),
    (35864196,871)]
  let lead : Option ↥(bigP 26) := none
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 160626866400 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 1500000 in
private theorem case_26_92400 {k : ℕ} (h : Matches 26 k) (remainder : k%151200=92400) : False := by
  let rows : List (ℤ × ℤ) := [(160591002204,917),
    (114906267,825),
    (160426451778,917),
    (160581068684,825),
    (102721867,92)]
  let lead : Option ↥(bigP 26) := none
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 160626866400 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 1500000 in
private theorem case_26_100800 {k : ℕ} (h : Matches 26 k) (remainder : k%151200=100800) : False := by
  let rows : List (ℤ × ℤ) := [(35864196,230),
    (45797716,46),
    (160574602400,92),
    (160576853280,871),
    (69846473,963)]
  let lead : Option ↥(bigP 26) := none
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 160626866400 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 1500000 in
private theorem case_26_103200 {k : ℕ} (h : Matches 26 k) (remainder : k%151200=103200) : False := by
  let rows : List (ℤ × ℤ) := [(45797716,138),
    (160547824329,92),
    (35495235,92),
    (160610835557,963),
    (160593253084,825)]
  let lead : Option ↥(bigP 26) := none
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 160626866400 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 1500000 in
private theorem case_26_111600 {k : ℕ} (h : Matches 26 k) (remainder : k%151200=111600) : False := by
  let rows : List (ℤ × ℤ) := [(160541358045,917),
    (160511960133,733),
    (160495560329,92),
    (160576853280,917),
    (148150622,917)]
  let lead : Option ↥(bigP 26) := none
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 160626866400 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 1500000 in
private theorem case_26_146400 {k : ℕ} (h : Matches 26 k) (remainder : k%151200=146400) : False := by
  let rows : List (ℤ × ℤ) := [(160626497439,92),
    (45797716,963),
    (50013120,917),
    (52264000,46),
    (35495235,871)]
  let lead : Option ↥(bigP 26) := none
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 160626866400 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 2500000 in
theorem cert_26 {k : ℕ} (h : Matches 26 k) : False := by
  obtain ⟨i,eq,g⟩ := residue h (by decide) (by decide +kernel)
  have finite : ∀ i : Fin 126, Good 26 (1200*i.val) → 1200*i.val ∈ ([3600, 16800, 25200, 27600, 36000, 70800, 79200, 92400, 100800, 103200, 111600, 146400] : List ℕ) := by decide +kernel
  have cand := finite i g
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cand
  rcases cand with c | c | c | c | c | c | c | c | c | c | c | c
  · exact case_26_3600 h (eq.trans c)
  · exact case_26_16800 h (eq.trans c)
  · exact case_26_25200 h (eq.trans c)
  · exact case_26_27600 h (eq.trans c)
  · exact case_26_36000 h (eq.trans c)
  · exact case_26_70800 h (eq.trans c)
  · exact case_26_79200 h (eq.trans c)
  · exact case_26_92400 h (eq.trans c)
  · exact case_26_100800 h (eq.trans c)
  · exact case_26_103200 h (eq.trans c)
  · exact case_26_111600 h (eq.trans c)
  · exact case_26_146400 h (eq.trans c)

set_option maxHeartbeats 2500000 in
theorem cert_27 {k : ℕ} (h : Matches 27 k) : False := by
  obtain ⟨i,eq,g⟩ := residue h (by decide) (by decide +kernel)
  have finite : ∀ i : Fin 126, Good 27 (1200*i.val) → 1200*i.val ∈ ([] : List ℕ) := by decide +kernel
  have cand := finite i g
  exact List.not_mem_nil cand


set_option maxHeartbeats 1500000 in
private theorem case_28_0 {k : ℕ} (h : Matches 28 k) (remainder : k%151200=0) : False := by
  let rows : List (ℤ × ℤ) := [(4657345794019,158),
    (395108418,35),
    (2719063428,930),
    (4656394416885,566),
    (1148263447,680),
    (4657879200438,691)]
  let lead : Option ↥(bigP 28) := some ⟨29,by decide +kernel⟩
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 4658179125600 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 1500000 in
private theorem case_28_16800 {k : ℕ} (h : Matches 28 k) (remainder : k%151200=16800) : False := by
  let rows : List (ℤ × ℤ) := [(2270328898,941),
    (1784708715,805),
    (4657740902437,941),
    (951377134,204),
    (4657879200438,68),
    (4656988427333,68)]
  let lead : Option ↥(bigP 28) := none
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 4658179125600 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 1500000 in
private theorem case_28_25200 {k : ℕ} (h : Matches 28 k) (remainder : k%151200=25200) : False := by
  let rows : List (ℤ × ℤ) := [(4989392326,737),
    (951377134,136),
    (4656303905120,873),
    (3103660479,737),
    (753155029,873),
    (3355508696,873)]
  let lead : Option ↥(bigP 28) := none
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 4658179125600 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 1500000 in
private theorem case_28_75600 {k : ℕ} (h : Matches 28 k) (remainder : k%151200=75600) : False := by
  let rows : List (ℤ × ℤ) := [(4652356401693,873)]
  let lead : Option ↥(bigP 28) := none
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 4658179125600 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 1500000 in
private theorem case_28_92400 {k : ℕ} (h : Matches 28 k) (remainder : k%151200=92400) : False := by
  let rows : List (ℤ × ℤ) := [(2270328898,873),
    (4038015192,136),
    (5427615489,873),
    (5266455191,873),
    (4655075465121,873)]
  let lead : Option ↥(bigP 28) := none
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 4658179125600 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 1500000 in
private theorem case_28_100800 {k : ℕ} (h : Matches 28 k) (remainder : k%151200=100800) : False := by
  let rows : List (ℤ × ℤ) := [(4657345794019,873),
    (951377134,204),
    (1875220480,941),
    (4655711910389,873),
    (4657879200438,941),
    (4657030862153,204),
    (4656791541020,941)]
  let lead : Option ↥(bigP 28) := none
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 4658179125600 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 2500000 in
theorem cert_28 {k : ℕ} (h : Matches 28 k) : False := by
  obtain ⟨i,eq,g⟩ := residue h (by decide) (by decide +kernel)
  have finite : ∀ i : Fin 126, Good 28 (1200*i.val) → 1200*i.val ∈ ([0, 16800, 25200, 75600, 92400, 100800] : List ℕ) := by decide +kernel
  have cand := finite i g
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cand
  rcases cand with c | c | c | c | c | c
  · exact case_28_0 h (eq.trans c)
  · exact case_28_16800 h (eq.trans c)
  · exact case_28_25200 h (eq.trans c)
  · exact case_28_75600 h (eq.trans c)
  · exact case_28_92400 h (eq.trans c)
  · exact case_28_100800 h (eq.trans c)

set_option maxHeartbeats 2500000 in
theorem cert_29 {k : ℕ} (h : Matches 29 k) : False := by
  obtain ⟨i,eq,g⟩ := residue h (by decide) (by decide +kernel)
  have finite : ∀ i : Fin 126, Good 29 (1200*i.val) → 1200*i.val ∈ ([] : List ℕ) := by decide +kernel
  have cand := finite i g
  exact List.not_mem_nil cand


set_option maxHeartbeats 1500000 in
private theorem case_30_0 {k : ℕ} (h : Matches 30 k) (remainder : k%151200=0) : False := by
  let rows : List (ℤ × ℤ) := [(16716774818,128),
    (144315656880069,753),
    (10940650848,354),
    (144353548884723,836),
    (144332720034436,926),
    (144323248691208,542),
    (144336833609261,324)]
  let lead : Option ↥(bigP 30) := some ⟨31,by decide +kernel⟩
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 144403552893600 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 1500000 in
private theorem case_30_16800 {k : ℕ} (h : Matches 30 k) (remainder : k%151200=16800) : False := by
  let rows : List (ℤ × ℤ) := [(10940650848,256),
    (144353548884723,369),
    (144327661240832,128),
    (9888199439,384),
    (144375324453145,256),
    (144392265863203,881)]
  let lead : Option ↥(bigP 30) := none
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 144403552893600 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 1500000 in
private theorem case_30_25200 {k : ℕ} (h : Matches 30 k) (remainder : k%151200=25200) : False := by
  let rows : List (ℤ × ℤ) := [(50004008877,256),
    (174728317147,256),
    (16716774818,512),
    (71179238713,256),
    (148840673256,753)]
  let lead : Option ↥(bigP 30) := none
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 144403552893600 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 1500000 in
private theorem case_30_75600 {k : ℕ} (h : Matches 30 k) (remainder : k%151200=75600) : False := by
  let rows : List (ℤ × ℤ) := [(180504441117,256)]
  let lead : Option ↥(bigP 30) := none
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 144403552893600 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 1500000 in
private theorem case_30_92400 {k : ℕ} (h : Matches 30 k) (remainder : k%151200=92400) : False := by
  let rows : List (ℤ × ℤ) := [(10940650848,256),
    (87896013531,256),
    (163787666299,256),
    (144273052461360,256),
    (144232936651922,256),
    (142012097877,753)]
  let lead : Option ↥(bigP 30) := none
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 144403552893600 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 1500000 in
private theorem case_30_100800 {k : ℕ} (h : Matches 30 k) (remainder : k%151200=100800) : False := by
  let rows : List (ℤ × ℤ) := [(144386836118782,625),
    (144371889125739,753),
    (59892208316,881),
    (20828850287,128),
    (59321193527,625),
    (144326597530917,128)]
  let lead : Option ↥(bigP 30) := none
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 144403552893600 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 2500000 in
theorem cert_30 {k : ℕ} (h : Matches 30 k) : False := by
  obtain ⟨i,eq,g⟩ := residue h (by decide) (by decide +kernel)
  have finite : ∀ i : Fin 126, Good 30 (1200*i.val) → 1200*i.val ∈ ([0, 16800, 25200, 75600, 92400, 100800] : List ℕ) := by decide +kernel
  have cand := finite i g
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cand
  rcases cand with c | c | c | c | c | c
  · exact case_30_0 h (eq.trans c)
  · exact case_30_16800 h (eq.trans c)
  · exact case_30_25200 h (eq.trans c)
  · exact case_30_75600 h (eq.trans c)
  · exact case_30_92400 h (eq.trans c)
  · exact case_30_100800 h (eq.trans c)

set_option maxHeartbeats 2500000 in
theorem cert_31 {k : ℕ} (h : Matches 31 k) : False := by
  obtain ⟨i,eq,g⟩ := residue h (by decide) (by decide +kernel)
  have finite : ∀ i : Fin 126, Good 31 (1200*i.val) → 1200*i.val ∈ ([] : List ℕ) := by decide +kernel
  have cand := finite i g
  exact List.not_mem_nil cand


set_option maxHeartbeats 1500000 in
private theorem case_32_0 {k : ℕ} (h : Matches 32 k) (remainder : k%151200=0) : False := by
  let rows : List (ℤ × ℤ) := [(144329024815178,256),
    (63534697133,512),
    (46136884820,256),
    (32293574271,625),
    (144318506809329,497),
    (49063079530,256),
    (144402189319254,753)]
  let lead : Option ↥(bigP 32) := some ⟨11,by decide +kernel⟩
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 144403552893600 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 1500000 in
private theorem case_32_16800 {k : ℕ} (h : Matches 32 k) (remainder : k%151200=16800) : False := by
  let rows : List (ℤ × ℤ) := [(74528078422,753),
    (63534697133,512),
    (71601883712,753),
    (62906390079,128),
    (144341381770813,384),
    (144379451469054,625),
    (89423840380,128)]
  let lead : Option ↥(bigP 32) := none
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 144403552893600 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 1500000 in
private theorem case_32_100800 {k : ℕ} (h : Matches 32 k) (remainder : k%151200=100800) : False := by
  let rows : List (ℤ × ℤ) := [(144386155081287,256),
    (144329024815178,497),
    (43286955560,881),
    (59839477875,256),
    (144386783388341,128),
    (38069698241,128)]
  let lead : Option ↥(bigP 32) := none
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 144403552893600 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 2500000 in
theorem cert_32 {k : ℕ} (h : Matches 32 k) : False := by
  obtain ⟨i,eq,g⟩ := residue h (by decide) (by decide +kernel)
  have finite : ∀ i : Fin 126, Good 32 (1200*i.val) → 1200*i.val ∈ ([0, 16800, 100800] : List ℕ) := by decide +kernel
  have cand := finite i g
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cand
  rcases cand with c | c | c
  · exact case_32_0 h (eq.trans c)
  · exact case_32_16800 h (eq.trans c)
  · exact case_32_100800 h (eq.trans c)

set_option maxHeartbeats 1500000 in
private theorem case_33_0 {k : ℕ} (h : Matches 33 k) (remainder : k%151200=0) : False := by
  let rows : List (ℤ × ℤ) := [(49063079530,399),
    (144345852217600,979),
    (2868297547,738),
    (144334003946132,738),
    (59348730634,354),
    (49651857708,143)]
  let lead : Option ↥(bigP 33) := some ⟨17,by decide +kernel⟩
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 144403552893600 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 1500000 in
private theorem case_33_16800 {k : ℕ} (h : Matches 33 k) (remainder : k%151200=16800) : False := by
  let rows : List (ℤ × ℤ) := [(144358185033328,256),
    (144345852217600,640),
    (41176122153,384),
    (144395870322500,753),
    (8048818292,384),
    (48269915075,625)]
  let lead : Option ↥(bigP 33) := none
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 144403552893600 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 1500000 in
private theorem case_33_100800 {k : ℕ} (h : Matches 33 k) (remainder : k%151200=100800) : False := by
  let rows : List (ℤ × ℤ) := [(144345852217600,512),
    (144387028339753,625),
    (144358185033328,128),
    (144393267242496,256),
    (144353901035892,625),
    (144374386903830,384),
    (2603080004,256)]
  let lead : Option ↥(bigP 33) := none
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 144403552893600 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 2500000 in
theorem cert_33 {k : ℕ} (h : Matches 33 k) : False := by
  obtain ⟨i,eq,g⟩ := residue h (by decide) (by decide +kernel)
  have finite : ∀ i : Fin 126, Good 33 (1200*i.val) → 1200*i.val ∈ ([0, 16800, 100800] : List ℕ) := by decide +kernel
  have cand := finite i g
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cand
  rcases cand with c | c | c
  · exact case_33_0 h (eq.trans c)
  · exact case_33_16800 h (eq.trans c)
  · exact case_33_100800 h (eq.trans c)

set_option maxHeartbeats 2500000 in
theorem cert_34 {k : ℕ} (h : Matches 34 k) : False := by
  obtain ⟨i,eq,g⟩ := residue h (by decide) (by decide +kernel)
  have finite : ∀ i : Fin 126, Good 34 (1200*i.val) → 1200*i.val ∈ ([] : List ℕ) := by decide +kernel
  have cand := finite i g
  exact List.not_mem_nil cand


set_option maxHeartbeats 2500000 in
theorem cert_35 {k : ℕ} (h : Matches 35 k) : False := by
  obtain ⟨i,eq,g⟩ := residue h (by decide) (by decide +kernel)
  have finite : ∀ i : Fin 126, Good 35 (1200*i.val) → 1200*i.val ∈ ([] : List ℕ) := by decide +kernel
  have cand := finite i g
  exact List.not_mem_nil cand


set_option maxHeartbeats 1500000 in
private theorem case_36_0 {k : ℕ} (h : Matches 36 k) (remainder : k%151200=0) : False := by
  let rows : List (ℤ × ℤ) := [(1799432785551,313),
    (142740321493,209),
    (2195903033458,963),
    (3089487814658,963),
    (5340683043391291,870),
    (5341676246486764,116),
    (1950712613433,812),
    (5339629711399202,186)]
  let lead : Option ↥(bigP 36) := some ⟨37,by decide +kernel⟩
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 5342931457063200 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 1500000 in
private theorem case_36_100800 {k : ℕ} (h : Matches 36 k) (remainder : k%151200=100800) : False := by
  let rows : List (ℤ × ℤ) := [(983814464242,116),
    (1345440259478,174),
    (5341942049807871,951),
    (5341654618965198,893),
    (2248413671909,290),
    (5342780177235318,835),
    (5341498661712600,174),
    (2340593554638,58),
    (5342180612603493,951)]
  let lead : Option ↥(bigP 36) := none
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 5342931457063200 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 2500000 in
theorem cert_36 {k : ℕ} (h : Matches 36 k) : False := by
  obtain ⟨i,eq,g⟩ := residue h (by decide) (by decide +kernel)
  have finite : ∀ i : Fin 126, Good 36 (1200*i.val) → 1200*i.val ∈ ([0, 100800] : List ℕ) := by decide +kernel
  have cand := finite i g
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cand
  rcases cand with c | c
  · exact case_36_0 h (eq.trans c)
  · exact case_36_100800 h (eq.trans c)

set_option maxHeartbeats 1500000 in
private theorem case_37_0 {k : ℕ} (h : Matches 37 k) (remainder : k%151200=0) : False := by
  let rows : List (ℤ × ℤ) := [(548971891967,487),
    (5340001366778842,731),
    (5341781649610595,81),
    (5341251827672426,220),
    (187093300484,986),
    (2439862481712,661),
    (1540684909425,348),
    (2605930737466,696)]
  let lead : Option ↥(bigP 37) := some ⟨19,by decide +kernel⟩
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 5342931457063200 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 1500000 in
private theorem case_37_100800 {k : ℕ} (h : Matches 37 k) (remainder : k%151200=100800) : False := by
  let rows : List (ℤ × ℤ) := [(2329254723720,116),
    (2742996983874,835),
    (1890890589745,348),
    (100653440979,232),
    (5342541882701533,661),
    (3117183584842,835),
    (581685606840,893)]
  let lead : Option ↥(bigP 37) := none
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 5342931457063200 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 2500000 in
theorem cert_37 {k : ℕ} (h : Matches 37 k) : False := by
  obtain ⟨i,eq,g⟩ := residue h (by decide) (by decide +kernel)
  have finite : ∀ i : Fin 126, Good 37 (1200*i.val) → 1200*i.val ∈ ([0, 100800] : List ℕ) := by decide +kernel
  have cand := finite i g
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cand
  rcases cand with c | c
  · exact case_37_0 h (eq.trans c)
  · exact case_37_100800 h (eq.trans c)

set_option maxHeartbeats 1500000 in
private theorem case_38_0 {k : ℕ} (h : Matches 38 k) (remainder : k%151200=0) : False := by
  let rows : List (ℤ × ℤ) := [(2030912712071,835),
    (2787922907176,290),
    (695931759662,777),
    (1498632629511,232),
    (5342477581370257,116),
    (5342884385885042,661),
    (3178262020285,893),
    (1358610507185,835)]
  let lead : Option ↥(bigP 38) := some ⟨13,by decide +kernel⟩
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 5342931457063200 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 1500000 in
private theorem case_38_100800 {k : ℕ} (h : Matches 38 k) (remainder : k%151200=100800) : False := by
  let rows : List (ℤ × ℤ) := [(1334980952409,116),
    (5342235525303538,371),
    (1985222037327,661),
    (345726079342,835),
    (5341385753255531,232),
    (63536579834,116),
    (1453024187297,951),
    (5341204756494268,893)]
  let lead : Option ↥(bigP 38) := none
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 5342931457063200 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 2500000 in
theorem cert_38 {k : ℕ} (h : Matches 38 k) : False := by
  obtain ⟨i,eq,g⟩ := residue h (by decide) (by decide +kernel)
  have finite : ∀ i : Fin 126, Good 38 (1200*i.val) → 1200*i.val ∈ ([0, 100800] : List ℕ) := by decide +kernel
  have cand := finite i g
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cand
  rcases cand with c | c
  · exact case_38_0 h (eq.trans c)
  · exact case_38_100800 h (eq.trans c)

set_option maxHeartbeats 2500000 in
theorem cert_39 {k : ℕ} (h : Matches 39 k) : False := by
  obtain ⟨i,eq,g⟩ := residue h (by decide) (by decide +kernel)
  have finite : ∀ i : Fin 126, Good 39 (1200*i.val) → 1200*i.val ∈ ([] : List ℕ) := by decide +kernel
  have cand := finite i g
  exact List.not_mem_nil cand


set_option maxHeartbeats 1500000 in
private theorem case_40_0 {k : ℕ} (h : Matches 40 k) (remainder : k%151200=0) : False := by
  let rows : List (ℤ × ℤ) := [(51890231175301,484),
    (219051718485854650,385),
    (218955200248006182,200),
    (219014850976002557,966),
    (218941152055089476,71),
    (218944123994496438,426),
    (135950173267125,497),
    (94725265574589,697)]
  let lead : Option ↥(bigP 40) := some ⟨41,by decide +kernel⟩
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 219060189739591200 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 1500000 in
private theorem case_40_100800 {k : ℕ} (h : Matches 40 k) (remainder : k%151200=100800) : False := by
  let rows : List (ℤ × ℤ) := [(219008299508415899,469),
    (218976129797499376,540),
    (96518237848468,398),
    (218954489491090706,753),
    (219048943844602702,611),
    (127598609739504,71),
    (218967657914688004,398),
    (88668069526164,142),
    (32963180268431,938)]
  let lead : Option ↥(bigP 40) := none
  apply by_certificate h (by decide) (by decide) (by decide +kernel) remainder lead
    (by dsimp only [lead]; decide +kernel) 219060189739591200 (κ:=Fin rows.length)
    (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,lead]
  all_goals decide +kernel


set_option maxHeartbeats 2500000 in
theorem cert_40 {k : ℕ} (h : Matches 40 k) : False := by
  obtain ⟨i,eq,g⟩ := residue h (by decide) (by decide +kernel)
  have finite : ∀ i : Fin 126, Good 40 (1200*i.val) → 1200*i.val ∈ ([0, 100800] : List ℕ) := by decide +kernel
  have cand := finite i g
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cand
  rcases cand with c | c
  · exact case_40_0 h (eq.trans c)
  · exact case_40_100800 h (eq.trans c)

theorem lengths_26_through_40 {n k : ℕ} (lo : 26 ≤ n) (hi : n ≤ 40) (h : Matches n k) : False := by
  interval_cases n
  · exact cert_26 h
  · exact cert_27 h
  · exact cert_28 h
  · exact cert_29 h
  · exact cert_30 h
  · exact cert_31 h
  · exact cert_32 h
  · exact cert_33 h
  · exact cert_34 h
  · exact cert_35 h
  · exact cert_36 h
  · exact cert_37 h
  · exact cert_38 h
  · exact cert_39 h
  · exact cert_40 h

end DigitLow

namespace DigitMedium
open Finset OMA.S_oeis_a284815 DigitSparse OMA.R_oeis_a284815_R1

/- Low-four congruence and the double-divisor argument are shared with the initial reduction. -/
private theorem low_four {n k : ℕ} (h : Matches n k) (hn : 4 ≤ n) :
    k ≡ k%2+k%3*10+k%4*100+k%5*1000 [MOD 10000] := by
  let f (j : ℕ) := k%(j+2)*10^j
  have eq : k = (∑ j ∈ range 4, f j) + ∑ j ∈ range (n-4), f (4+j) := by
    rw [← sum_range_add, Nat.add_sub_of_le hn]
    exact residue_reconstruction h
  have hd : 10000 ∣ ∑ j ∈ range (n-4), f (4+j) := by
    apply Finset.dvd_sum
    intro j _
    dsimp [f]
    rw [pow_add]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  change k%10000 = _
  calc
    _ = _ := congrArg (fun x => x%10000) eq
    _ = _ := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, add_zero, Nat.mod_mod]
      norm_num [f, sum_range_succ]

private theorem double_divisor {n k d e : ℕ} (h : Matches n k) (hd : 10 ≤ d)
    (hu : 2*d ≤ n+1) (ev : 2 ∣ k) (ed : e ∣ d) (ek : e ∣ k)
    (big : 10 ≤ Nat.lcm e 2) : d ∣ k := by
  have eq := equal_remainders (m:=2*d) h hd (dvd_mul_left d 2) (by omega) hu
  have de : e ∣ k%d := (Nat.dvd_mod_iff ed).mpr ek
  have dt : 2 ∣ k%d := eq ▸ (Nat.dvd_mod_iff (dvd_mul_right 2 d)).mpr ev
  have both := Nat.lcm_dvd de dt
  have bound := small_remainder (m:=d) h (by omega) (by omega)
  apply Nat.dvd_of_mod_eq_zero
  by_contra nz
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) both
  omega

/-- At length 41 and above, the first four decimal digits vanish. A common digit
at 14, 28 and 42 is divisible by 4 and 3. The same applies to 18 and 36. -/
theorem mandatory {n k : ℕ} (h : Matches n k) (hn : 41 ≤ n) : 25200 ∣ k := by
  have z := zero_last (by omega) h
  have d30 : 30 ∣ k := Nat.dvd_of_mod_eq_zero
    ((equal_remainders (d:=10) (m:=30) h (by decide) (by decide) (by decide) (by omega)).symm.trans z)
  have d40 : 40 ∣ k := Nat.dvd_of_mod_eq_zero
    ((equal_remainders (d:=10) (m:=40) h (by decide) (by decide) (by decide) (by omega)).symm.trans z)
  have d2 := dvd_trans (by decide : 2 ∣ 40) d40
  have d3 := dvd_trans (by decide : 3 ∣ 30) d30
  have d4 := dvd_trans (by decide : 4 ∣ 40) d40
  have d5 := dvd_trans (by decide : 5 ∣ 40) d40
  have low := low_four h (by omega)
  change k%10000 = _ at low
  simp only [Nat.mod_eq_zero_of_dvd d2,Nat.mod_eq_zero_of_dvd d3,Nat.mod_eq_zero_of_dvd d4,
    Nat.mod_eq_zero_of_dvd d5,zero_mul,zero_add,Nat.zero_mod] at low
  have dec := Nat.dvd_of_mod_eq_zero low
  have d16 := dvd_trans (by decide : 16 ∣ 10000) dec
  have d25 := dvd_trans (by decide : 25 ∣ 10000) dec
  have common {m s t : ℕ} (hm : 10 ≤ m) (ms : m ∣ s) (mt : m ∣ t)
      (hs : 2 ≤ s) (ht : 2 ≤ t) (su : s ≤ n+1) (tu : t ≤ n+1)
      (ds : 3 ∣ s) (dt : 4 ∣ t) : m ∣ k := by
    have e3 := equal_remainders h hm ms hs su
    have e4 := equal_remainders h hm mt ht tu
    have r3 : 3 ∣ k%m := e3 ▸ (Nat.dvd_mod_iff ds).mpr d3
    have r4 : 4 ∣ k%m := e4 ▸ (Nat.dvd_mod_iff dt).mpr d4
    have hu := le_trans (Nat.le_of_dvd (by omega) ms) su
    have tiny := small_remainder h (by omega : 2 ≤ m) hu
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have d14 := common (m:=14) (s:=42) (t:=28) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by omega) (by decide) (by decide)
  have d18 := common (m:=18) (s:=18) (t:=36) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by omega) (by decide) (by decide)
  have d7 := dvd_trans (by decide : 7 ∣ 14) d14
  have d9 := dvd_trans (by decide : 9 ∣ 18) d18
  exact (show Nat.lcm (Nat.lcm (Nat.lcm 16 25) 9) 7 = 25200 by decide) ▸
    Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd d16 d25) d9) d7

def sites (n : ℕ) : Finset ℕ := (Ioc ((n+1)/4) (n+1)).filter
  (fun p => p.Prime ∨ (p=27 ∧ n<53) ∨ (p=49 ∧ n<97))

private theorem support {n k m : ℕ} (h : Matches n k) (hn : 41 ≤ n) (hu : n < 97)
    (hm : 2 ≤ m) (hN : m ≤ n+1) (nz : k%m ≠ 0) : ∃ p ∈ sites n, p ∣ m := by
  have dk := mandatory h hn
  have ten : 10 ≤ m := by
    by_contra! hh
    have all : ∀ i : Fin 10, 1 ≤ i.val → i.val ∣ 25200 := by decide
    exact nz (Nat.mod_eq_zero_of_dvd (dvd_trans (all ⟨m,hh⟩ (show 1 ≤ m by omega)) dk))
  have ex : ∃ d : ℕ, 10 ≤ d ∧ d ∣ m := ⟨m,ten,dvd_refl _⟩
  let d := Nat.find ex
  obtain ⟨hd,dv⟩ : 10 ≤ d ∧ d ∣ m := Nat.find_spec ex
  have eq := equal_remainders h hd dv hm hN
  have nd : k%d ≠ 0 := fun hh => nz (eq.symm.trans hh)
  have lt : (n+1)/4 < d := by
    by_contra! small
    exact nd (Nat.mod_eq_zero_of_dvd (short_divides h (by omega) hd (by omega)))
  refine ⟨d,mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt,le_trans (Nat.le_of_dvd (by omega) dv) hN⟩,?_⟩,dv⟩
  by_cases pr : d.Prime
  · exact Or.inl pr
  obtain ⟨a,b,ha,hb,hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ d)).mp pr
  have bound (z : ℕ) (hz : z < d) (hzd : z ∣ d) : z ≤ 9 := by
    by_contra! hz'
    exact Nat.find_min ex hz ⟨by omega,dvd_trans hzd dv⟩
  have ha' := bound a ha ⟨b,hab.symm⟩
  have hb' := bound b hb ⟨a,by rw [← hab,Nat.mul_comm]⟩
  have cert : ∀ a b : Fin 10, 10 ≤ a.val*b.val → a.val*b.val=27 ∨ a.val*b.val=49 ∨
      a.val*b.val=81 ∨ 10 ≤ Nat.gcd (a.val*b.val) 25200 := by decide
  have options : d=27 ∨ d=49 ∨ d=81 ∨ 10 ≤ Nat.gcd d 25200 :=
    hab ▸ cert ⟨a,by omega⟩ ⟨b,by omega⟩ (hab ▸ hd)
  rcases options with e | e | e | eg
  · refine Or.inr (Or.inl ⟨e,?_⟩)
    by_contra! h53
    have d27 := double_divisor (d:=27) (e:=9) h (by decide) (by omega)
      (dvd_trans (by decide : 2 ∣ 25200) dk) (by decide)
      (dvd_trans (by decide : 9 ∣ 25200) dk) (by decide)
    exact nd (e ▸ Nat.mod_eq_zero_of_dvd d27)
  · exact Or.inr (Or.inr ⟨e,hu⟩)
  · exact False.elim (Nat.find_min ex (show 27 < d by omega)
      ⟨by decide,dvd_trans (show 27 ∣ d by rw [e]; decide) dv⟩)
  · have gd : Nat.gcd d 25200 ∣ k%d :=
      (Nat.dvd_mod_iff (Nat.gcd_dvd_left ..)).mpr (dvd_trans (Nat.gcd_dvd_right ..) dk)
    rw [eq] at gd
    have hi := small_remainder h hm hN
    have lo := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) gd
    omega

def zero_modulus (n : ℕ) : ℕ := ((Icc 2 (n+1)).filter (fun m => ∀ p ∈ sites n, ¬p ∣ m)).lcm id

private theorem sparse {n k : ℕ} (h : Matches n k) (hn : 41 ≤ n) (hu : n < 97)
    (cop : ∀ p q : ↥(sites n), p≠q → Nat.Coprime p.val q.val) :
    (∀ p ∈ sites n, k%p < 10) ∧ zero_modulus n ∣ k ∧
      (∑ p ∈ sites n, weight n p * (k%p)) = k := by
  let P := sites n
  have big {p : ℕ} (hp : p ∈ P) : (n+1)/4 < p ∧ p ≤ n+1 := mem_Ioc.mp (mem_filter.mp hp).1
  have site {j : ℕ} (hj : j < n) :
      (∑ p ∈ P, if p ∣ j+2 then k%p else 0) = k%(j+2) := by
    by_cases ex : ∃ p ∈ P, p ∣ j+2
    · obtain ⟨p,hp,dp⟩ := ex
      obtain ⟨b,_⟩ := big hp
      rw [sum_eq_single p]
      · rw [if_pos dp]
        exact equal_remainders h (by omega) dp (by omega) (by omega)
      · intro q hq ne
        apply if_neg
        intro dq
        obtain ⟨t,mt⟩ := dp
        have hcp := cop ⟨q,hq⟩ ⟨p,hp⟩ (fun e => ne (congrArg Subtype.val e))
        rw [mt] at dq
        have qt : q ∣ t := hcp.dvd_of_dvd_mul_left dq
        have ht : t < 4 := by
          by_contra! h4
          have := Nat.mul_le_mul_left p h4
          omega
        have pos : 0 < t := by by_contra! hh; simp [show t=0 by omega] at mt
        have qb := (big hq).1
        have := Nat.le_of_dvd pos qt
        omega
      · simp [hp]
    · have zero : k%(j+2) = 0 := by
        by_contra bad
        exact ex (support h hn hu (by omega) (by omega) bad)
      rw [zero]
      exact sum_eq_zero (fun p hp => if_neg (fun hd => ex ⟨p,hp,hd⟩))
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨hl,hh⟩ := big hp
    exact small_remainder h (by omega) hh
  · apply Finset.lcm_dvd
    intro m hm
    obtain ⟨hi,no⟩ := mem_filter.mp hm
    obtain ⟨hl,hh⟩ := mem_Icc.mp hi
    change m ∣ k
    apply Nat.dvd_of_mod_eq_zero
    by_contra nz
    obtain ⟨p,hp,dp⟩ := support h hn hu hl hh nz
    exact no p hp dp
  · change (∑ p ∈ P, (∑ j ∈ (range n).filter (fun j => p ∣ j+2), 10^j) * (k%p)) = k
    simp_rw [sum_filter, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    refine (sum_congr rfl ?_).trans (residue_reconstruction h).symm
    intro j hj
    rw [← site (mem_range.mp hj), mul_comm, Finset.mul_sum]
    simp [mul_ite]

theorem by_certificate_medium {n k : ℕ} (h : Matches n k) (hn : 41 ≤ n) (hu : n < 97)
    (cop : ∀ p q : ↥(sites n), p≠q → Nat.Coprime p.val q.val) (p : ↥(sites n))
    (leading : p.val ∣ n+1) (L Q : ℤ) (E : ↥(sites n) → ℤ)
    {κ : Type*} [Fintype κ] (t b : κ → ℤ)
    (ew : ∀ i, L ∣ E i * (i.val:ℤ))
    (zw : L ∣ (1-∑ i,E i) * (zero_modulus n:ℤ))
    (short : ∀ j, (∑ i, |DigitDualCertificate.balanced
      (t j * (((weight n i.val:ℤ)-E i)*(Nat.gcd i.val 25200:ℤ))) L| * ((9 / Nat.gcd i.val 25200:ℕ):ℤ)) < L)
    (decoding : ∀ i, (∑ j, b j * DigitDualCertificate.balanced
      (t j * (((weight n i.val:ℤ)-E i)*(Nat.gcd i.val 25200:ℤ))) L) ≡ (if i=p then 1 else 0) [ZMOD Q])
    (qbig : 9 < Q) : False := by
  obtain ⟨digits,zeroDiv,eq⟩ := sparse h hn hu cop
  let a (i : ↥(sites n)) : ℤ := (k % i.val : ℕ)
  let x (i : ↥(sites n)) : ℤ := ((k % i.val) / Nat.gcd i.val 25200 : ℕ)
  have scaled (i : ↥(sites n)) : (Nat.gcd i.val 25200:ℤ)*x i = a i := by
    have div : Nat.gcd i.val 25200 ∣ k%i.val := (Nat.dvd_mod_iff (Nat.gcd_dvd_left ..)).mpr
      (dvd_trans (Nat.gcd_dvd_right ..) (mandatory h hn))
    dsimp [x,a]
    exact_mod_cast Nat.mul_div_cancel' div
  have bounds (i : ↥(sites n)) : 0 ≤ x i ∧ x i ≤ ((9 / Nat.gcd i.val 25200 : ℕ):ℤ) := by
    have d := digits i.val i.property
    constructor
    · exact Int.natCast_nonneg _
    · dsimp [x]
      exact_mod_cast Nat.div_le_div_right (c:=Nat.gcd i.val 25200) (show k%i.val ≤ 9 by omega)
  have valN : (∑ i : ↥(sites n), weight n i.val * (k%i.val)) = k := by
    rw [Finset.univ_eq_attach,Finset.sum_attach (sites n) (fun i => weight n i * (k%i))]
    exact eq
  have valI : (∑ i : ↥(sites n), (weight n i.val:ℤ) * a i) = (k:ℤ) := by
    dsimp [a]
    exact_mod_cast valN
  have remainder (i : ↥(sites n)) : (i.val:ℤ) ∣ (k:ℤ) - a i := by
    apply Int.modEq_iff_dvd.mp
    change ((k%i.val:ℕ):ℤ)%(i.val:ℤ) = (k:ℤ)%(i.val:ℤ)
    exact_mod_cast Nat.mod_mod k i.val
  have original := DigitDualCertificate.crt_weighted (k:ℤ) L (zero_modulus n:ℤ)
    (fun i : ↥(sites n) => (weight n i.val:ℤ)) E a (fun i => (i.val:ℤ))
    valI (by exact_mod_cast zeroDiv) remainder ew zw
  have scaledOrig : (∑ i : ↥(sites n), (((weight n i.val:ℤ)-E i)*(Nat.gcd i.val 25200:ℤ))*x i) ≡ 0 [ZMOD L] := by
    simpa only [mul_assoc,scaled] using original
  have result := DigitDualCertificate.leading_coordinate_zero x (fun i => ((9/Nat.gcd i.val 25200:ℕ):ℤ)) _
    t b (fun j i => DigitDualCertificate.balanced (t j * (((weight n i.val:ℤ)-E i)*(Nat.gcd i.val 25200:ℤ))) L)
    p L Q bounds scaledOrig (fun j i => DigitDualCertificate.balanced_congr _ _) short decoding (lt_of_le_of_lt (by exact_mod_cast Nat.div_le_self 9 (Nat.gcd p.val 25200)) qbig)
  have hl := (Finset.mem_Ioc.mp (Finset.mem_filter.mp p.property).1).1
  have share := equal_remainders h (by omega : 10 ≤ p.val) leading (by omega) le_rfl
  apply leading_nonzero h (by omega)
  rw [← share]
  have pz := scaled p
  rw [result,mul_zero] at pz
  dsimp [a] at pz
  exact_mod_cast pz.symm


theorem excluded_shape {n k : ℕ} (h : Matches n k) (hn : 41 ≤ n) (hu : n < 97)
    (empty : ((sites n).filter (fun p => p ∣ n+1)).card = 0) : False := by
  obtain ⟨p,hp,dd⟩ := support h hn hu (by omega) le_rfl (leading_nonzero h (by omega))
  exact (Finset.card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,dd⟩⟩).ne' empty

end DigitMedium

namespace DigitMedium
open Finset OMA.S_oeis_a284815

private def selector (L p : ℕ) : ℤ := ((L/p : ℕ):ℤ) * Nat.gcdA (L/p) p

set_option maxHeartbeats 6000000 in
theorem cert_42 {k : ℕ} (h : Matches 42 k) : False := by
  let rows : List (ℤ × ℤ) := [(5345738708951328,154),
    (5631671655621826,468),
    (1075087874920367,389),
    (9418610435137364697,854),
    (9419123934187493634,156),
    (9416637211598681556,776),
    (9415849803955897455,621),
    (9417326144185844806,156),
    (9416829695786815196,310),
    (4389123641582407,77),
    (1494411511058816,622)]
  let p : ↥(sites 42) := ⟨43,by decide +kernel⟩
  apply by_certificate_medium h (by decide) (by decide) (by decide +kernel) p (by dsimp only [p]; decide +kernel)
    9419588158802421600 1009 (fun i => selector 9419588158802421600 i.val)
    (κ:=Fin rows.length) (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,p]
  all_goals decide +kernel


set_option maxHeartbeats 6000000 in
theorem cert_45 {k : ℕ} (h : Matches 45 k) : False := by
  let rows : List (ℤ × ℤ) := [(387551491453883,465),
    (3604973851600076,308),
    (9418364393717263973,463),
    (9417869222906700346,77),
    (2291932185820619,76),
    (9414458811087751415,1),
    (74017669593859,388),
    (9414355134995958277,313),
    (9418381436371983602,234),
    (884292889169757,853)]
  let p : ↥(sites 45) := ⟨23,by decide +kernel⟩
  apply by_certificate_medium h (by decide) (by decide) (by decide +kernel) p (by dsimp only [p]; decide +kernel)
    9419588158802421600 1009 (fun i => selector 9419588158802421600 i.val)
    (κ:=Fin rows.length) (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,p]
  all_goals decide +kernel


set_option maxHeartbeats 6000000 in
theorem cert_46 {k : ℕ} (h : Matches 46 k) : False := by
  let rows : List (ℤ × ℤ) := [(11352601668227069,687),
    (117142394471883746,976),
    (67913707067656530,66),
    (442616971202643538755,109),
    (154077637386265614,682),
    (156819258271993287,284),
    (184462248169175383,971),
    (442526234019161837507,114),
    (442665451799173542163,33),
    (19917951430847176,431),
    (442707140004036421323,540)]
  let p : ↥(sites 46) := ⟨47,by decide +kernel⟩
  apply by_certificate_medium h (by decide) (by decide) (by decide +kernel) p (by dsimp only [p]; decide +kernel)
    442720643463713815200 1009 (fun i => selector 442720643463713815200 i.val)
    (κ:=Fin rows.length) (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,p]
  all_goals decide +kernel


set_option maxHeartbeats 6000000 in
theorem cert_48 {k : ℕ} (h : Matches 48 k) : False := by
  let rows : List (ℤ × ℤ) := [(3098484557884208552782,695),
    (475395949473595710,314),
    (1033590062487219271,628),
    (261689020435496401,314),
    (3098224507484693520178,314),
    (1919920627718943399,628),
    (387352446672873639,695),
    (3097664327838974860528,381),
    (832255295967379688,628),
    (288920851621854427,628),
    (1558006958256692507,314),
    (3098576504905651768380,628)]
  let p : ↥(sites 48) := ⟨49,by decide +kernel⟩
  apply by_certificate_medium h (by decide) (by decide) (by decide +kernel) p (by dsimp only [p]; decide +kernel)
    3099044504245996706400 1009 (fun i => selector 3099044504245996706400 i.val)
    (κ:=Fin rows.length) (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,p]
  all_goals decide +kernel


set_option maxHeartbeats 6000000 in
theorem cert_50 {k : ℕ} (h : Matches 50 k) : False := by
  let rows : List (ℤ × ℤ) := [(475395949473595710,159),
    (614646095389375029,829),
    (852593970849762482,829),
    (3099000659061115415591,427),
    (3097719881754163989765,335),
    (660641224435530141,988),
    (3097458977173061049335,289),
    (3098593707481752896010,448),
    (169861744156808500,402),
    (3098505445851103055578,67),
    (940993006187820141,695),
    (737091087219553548,829)]
  let p : ↥(sites 50) := ⟨17,by decide +kernel⟩
  apply by_certificate_medium h (by decide) (by decide) (by decide +kernel) p (by dsimp only [p]; decide +kernel)
    3099044504245996706400 1009 (fun i => selector 3099044504245996706400 i.val)
    (κ:=Fin rows.length) (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,p]
  all_goals decide +kernel


set_option maxHeartbeats 6000000 in
theorem cert_52 {k : ℕ} (h : Matches 52 k) : False := by
  let rows : List (ℤ × ℤ) := [(725134321151972067,754),
    (164189806492214968473588,830),
    (164228194847128833782911,666),
    (164236515093736727215523,94),
    (164213192154024151498263,569),
    (164200811549487758074033,176),
    (164238151053540340092532,613),
    (89895029985010406790,525),
    (6080743381126869382,358),
    (94509972193873042634,173),
    (16243054825203948510,525),
    (164200705962808710937197,44)]
  let p : ↥(sites 52) := ⟨53,by decide +kernel⟩
  apply by_certificate_medium h (by decide) (by decide) (by decide +kernel) p (by dsimp only [p]; decide +kernel)
    164249358725037825439200 1009 (fun i => selector 164249358725037825439200 i.val)
    (κ:=Fin rows.length) (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,p]
  all_goals decide +kernel


set_option maxHeartbeats 6000000 in
theorem cert_56 {k : ℕ} (h : Matches 56 k) : False := by
  let rows : List (ℤ × ℤ) := [(164189806492214968473588,138),
    (48282267412425258254,434),
    (78390258749616171923,396),
    (93795852499931957343,918),
    (16600610184567828266,449),
    (164211373261254350595865,921),
    (38120168120319633417,531),
    (164179542742128923535630,833),
    (58252604849196677304,352),
    (30580172323144216658,308),
    (51193571174990747270,3)]
  let p : ↥(sites 56) := ⟨19,by decide +kernel⟩
  apply by_certificate_medium h (by decide) (by decide) (by decide +kernel) p (by dsimp only [p]; decide +kernel)
    164249358725037825439200 1009 (fun i => selector 164249358725037825439200 i.val)
    (κ:=Fin rows.length) (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,p]
  all_goals decide +kernel


set_option maxHeartbeats 6000000 in
theorem cert_57 {k : ℕ} (h : Matches 57 k) : False := by
  let rows : List (ℤ × ℤ) := [(83614140853711353509,613),
    (164181379828165551714739,736),
    (164218710314892197702389,94),
    (9020704278553253136,305),
    (164209228287975830996721,701),
    (41521806108756785977,82),
    (164214209261620574385619,402),
    (164182898302240962890668,443),
    (164157816021324996893206,704),
    (50923956130429390133,566),
    (164171672724516415567693,311)]
  let p : ↥(sites 57) := ⟨29,by decide +kernel⟩
  apply by_certificate_medium h (by decide) (by decide) (by decide +kernel) p (by dsimp only [p]; decide +kernel)
    164249358725037825439200 1009 (fun i => selector 164249358725037825439200 i.val)
    (κ:=Fin rows.length) (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,p]
  all_goals decide +kernel


set_option maxHeartbeats 6000000 in
theorem cert_58 {k : ℕ} (h : Matches 58 k) : False := by
  let rows : List (ℤ × ℤ) := [(1526543949159234345201,496),
    (9687929146167650831650162,827),
    (3551381459776818735737,513),
    (9690267220675776597550112,296),
    (1539872431720146440566,165),
    (9686591571375549472926622,896),
    (9689462232673846851548906,148),
    (9689054939882639816877217,531),
    (9687508697214681034831364,296),
    (2189163960535366441218,191),
    (2920079136160552396654,548),
    (5754472474734164098611,174)]
  let p : ↥(sites 58) := ⟨59,by decide +kernel⟩
  apply by_certificate_medium h (by decide) (by decide) (by decide +kernel) p (by dsimp only [p]; decide +kernel)
    9690712164777231700912800 1009 (fun i => selector 9690712164777231700912800 i.val)
    (κ:=Fin rows.length) (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,p]
  all_goals decide +kernel


set_option maxHeartbeats 6000000 in
theorem cert_60 {k : ℕ} (h : Matches 60 k) : False := by
  let rows : List (ℤ × ℤ) := [(591101236096005104363726188,850),
    (34505827036584017245885,78),
    (590945783351353922608757628,387),
    (590888695096340820017695990,697),
    (591105341805582459426664622,854),
    (590933699245448197320407243,387),
    (590774289777793038824614053,781),
    (591023471209358657849735844,852),
    (590990924046839424767494010,541),
    (590819989673772329794530666,622),
    (590798731331867154419278943,1008),
    (88944725729257746855115,466),
    (156096412002047458169550,1006)]
  let p : ↥(sites 60) := ⟨61,by decide +kernel⟩
  apply by_certificate_medium h (by decide) (by decide) (by decide +kernel) p (by dsimp only [p]; decide +kernel)
    591133442051411133755680800 1009 (fun i => selector 591133442051411133755680800 i.val)
    (κ:=Fin rows.length) (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,p]
  all_goals decide +kernel


set_option maxHeartbeats 6000000 in
theorem cert_61 {k : ℕ} (h : Matches 61 k) : False := by
  let rows : List (ℤ × ℤ) := [(302060453764063668099454,387),
    (590985066925072033215715229,153),
    (336523165131680806259596,1003),
    (590843105267693365697607742,388),
    (590929176971557298666058506,1008),
    (591056179966282129171845976,308),
    (590905204666807340060265032,1007),
    (375540660034133752872860,777),
    (302448587094926848477982,151),
    (242669364140459723642909,620),
    (590963961766167661369377614,463),
    (590928081005570892960013520,311),
    (139904671888293357545783,234)]
  let p : ↥(sites 61) := ⟨31,by decide +kernel⟩
  apply by_certificate_medium h (by decide) (by decide) (by decide +kernel) p (by dsimp only [p]; decide +kernel)
    591133442051411133755680800 1009 (fun i => selector 591133442051411133755680800 i.val)
    (κ:=Fin rows.length) (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,p]
  all_goals decide +kernel


set_option maxHeartbeats 6000000 in
theorem cert_66 {k : ℕ} (h : Matches 66 k) : False := by
  let rows : List (ℤ × ℤ) := [(79201726531060073030073522322,691),
    (79210883201681384052290027411,106),
    (79200648866813866250248115763,340),
    (7020867658727121110941203,881),
    (9983101952252933253568773,691),
    (79210454250606870741772471708,563),
    (79205951111669046369481522556,552),
    (79188821228429333471707428241,95),
    (4345485631603156949272319,669),
    (79189293914021244276338813275,943),
    (79187093003904570945459381810,22),
    (4675681681134899117978011,212),
    (21634827953043520234547314,373),
    (79188271149786461576497183465,819)]
  let p : ↥(sites 66) := ⟨67,by decide +kernel⟩
  apply by_certificate_medium h (by decide) (by decide) (by decide +kernel) p (by dsimp only [p]; decide +kernel)
    79211881234889091923261227200 1009 (fun i => selector 79211881234889091923261227200 i.val)
    (κ:=Fin rows.length) (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,p]
  all_goals decide +kernel


set_option maxHeartbeats 6000000 in
theorem cert_68 {k : ℕ} (h : Matches 68 k) : False := by
  let rows : List (ℤ × ℤ) := [(16669468450702189051580883,596),
    (19314999380786197906914455,4),
    (11115585836089137194878008,428),
    (79211573777135147008562014790,73),
    (3737818722635397305294447,413),
    (79186929714223266342063765794,793),
    (79191705775492066025660200704,362),
    (16035899247572954015746789,899),
    (2188903331538435466710157,391),
    (79198095069080351574183371985,486),
    (79190605881785305889724124375,530),
    (21940827415817173377759752,307),
    (4034244029230166454175531,384)]
  let p : ↥(sites 68) := ⟨23,by decide +kernel⟩
  apply by_certificate_medium h (by decide) (by decide) (by decide +kernel) p (by dsimp only [p]; decide +kernel)
    79211881234889091923261227200 1009 (fun i => selector 79211881234889091923261227200 i.val)
    (κ:=Fin rows.length) (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,p]
  all_goals decide +kernel


set_option maxHeartbeats 6000000 in
theorem cert_70 {k : ℕ} (h : Matches 70 k) : False := by
  let rows : List (ℤ × ℤ) := [(1509712289718363624358327934,1002),
    (5623896075689767883672823273531,439),
    (5624033396160850064235176445013,31),
    (5622835216900335043035818820181,928),
    (152247451703559083482635517,769),
    (971213648435359446881631523,439),
    (5622794515651009323925543162798,907),
    (36756481151467464773545145,710),
    (1154985734737955798995263231,997),
    (338632133198021940219305106,952),
    (769105320404849755990246456,337),
    (5622373775816738520056667003280,133),
    (1562415861345483761606885207,57)]
  let p : ↥(sites 70) := ⟨71,by decide +kernel⟩
  apply by_certificate_medium h (by decide) (by decide) (by decide +kernel) p (by dsimp only [p]; decide +kernel)
    5624043567677125526551547131200 1009 (fun i => selector 5624043567677125526551547131200 i.val)
    (κ:=Fin rows.length) (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,p]
  all_goals decide +kernel


set_option maxHeartbeats 6000000 in
theorem cert_72 {k : ℕ} (h : Matches 72 k) : False := by
  let rows : List (ℤ × ℤ) := [(11775453177139972440486365714,592),
    (46116224769499806761364730048,584),
    (410539555412769975340843759607990,854),
    (20758456036453372313805384840,262),
    (98811913088238511578566904144,572),
    (410443907180986027857920932486344,298),
    (410548924489038883792441047544632,715),
    (410491310813828980131775574286723,882),
    (109914862410857794945375077493,743),
    (410465878080272467487090337491152,747),
    (410534899534367026151270599568670,568),
    (93122809135762395730707489540,274),
    (410554392680119532155121956795099,115),
    (410544232167546033339700689089801,16),
    (410513609521921291813455966330199,584)]
  let p : ↥(sites 72) := ⟨73,by decide +kernel⟩
  apply by_certificate_medium h (by decide) (by decide) (by decide +kernel) p (by dsimp only [p]; decide +kernel)
    410555180440430163438262940577600 1009 (fun i => selector 410555180440430163438262940577600 i.val)
    (κ:=Fin rows.length) (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,p]
  all_goals decide +kernel


set_option maxHeartbeats 6000000 in
theorem cert_73 {k : ℕ} (h : Matches 73 k) : False := by
  let rows : List (ℤ × ℤ) := [(410535913583560584483192924981958,28),
    (1801267477323670135224785980,469),
    (30459854557564774749257764501,195),
    (410546306334050551898538808857864,894),
    (410524593193063602622307169497704,322),
    (410528944521618621001113425566655,906),
    (410544418363489113878828516416564,20),
    (59393321892260892038967022262,596),
    (410500622877853380094639480534174,965),
    (410444702391380624241923553338477,1005),
    (64407823763054823482126171443,286),
    (410490173051988820129240251929907,830),
    (410547794285140401222784644480646,592),
    (410500147234882367366804055428056,282),
    (410481829722415498547898911830641,993)]
  let p : ↥(sites 73) := ⟨37,by decide +kernel⟩
  apply by_certificate_medium h (by decide) (by decide) (by decide +kernel) p (by dsimp only [p]; decide +kernel)
    410555180440430163438262940577600 1009 (fun i => selector 410555180440430163438262940577600 i.val)
    (κ:=Fin rows.length) (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,p]
  all_goals decide +kernel


set_option maxHeartbeats 6000000 in
theorem cert_78 {k : ℕ} (h : Matches 78 k) : False := by
  let rows : List (ℤ × ℤ) := [(32427875895197783212068423425493357,912),
    (32425463660210909464921718683512379,911),
    (32427823999313299950771174363883323,859),
    (32430035325059975384315380985104976,876),
    (32432619267268425485040360633250270,663),
    (8790096364255767536886368095673,283),
    (3687536080125087308221941018403,310),
    (32431482079376497597701239892644698,487),
    (32424246413679459901535467731641491,522),
    (32427363334246131820609221111982042,398),
    (7441315752069058466314767317137,203),
    (32423803325732144962401156448043573,929),
    (32430355717010320502106350457660758,629),
    (32431487451145849007283033119733526,929),
    (32430503614084912388220419647709512,655)]
  let p : ↥(sites 78) := ⟨79,by decide +kernel⟩
  apply by_certificate_medium h (by decide) (by decide) (by decide +kernel) p (by dsimp only [p]; decide +kernel)
    32433859254793982911622772305630400 1009 (fun i => selector 32433859254793982911622772305630400 i.val)
    (κ:=Fin rows.length) (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,p]
  all_goals decide +kernel


set_option maxHeartbeats 6000000 in
theorem cert_81 {k : ℕ} (h : Matches 81 k) : False := by
  let rows : List (ℤ × ℤ) := [(12409752505043323336872113598246,566),
    (97274480443413682109945835404206715,705),
    (3608844914793810915563894764546,640),
    (97289346107562634312337790028091361,372),
    (97300137207649836789636758385915571,962),
    (97294429812562342466177966436578156,1006),
    (97285973720705298867817134115818340,997),
    (28384492213424710609919713360904,906),
    (9515067389177521167913834626970,289),
    (10523342887705185300358198563734,9),
    (7812728069274584166048743181871,109),
    (9714419136140178385118183960773,667),
    (97274576720363820164453697359565919,218),
    (28404231751378685429420781377702,664),
    (97291081768377941498716009952077157,779)]
  let p : ↥(sites 81) := ⟨41,by decide +kernel⟩
  apply by_certificate_medium h (by decide) (by decide) (by decide +kernel) p (by dsimp only [p]; decide +kernel)
    97301577764381948734868316916891200 1009 (fun i => selector 97301577764381948734868316916891200 i.val)
    (κ:=Fin rows.length) (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,p]
  all_goals decide +kernel


set_option maxHeartbeats 6000000 in
theorem cert_82 {k : ℕ} (h : Matches 82 k) : False := by
  let rows : List (ℤ × ℤ) := [(1904473088217495092867484961642391,482),
    (8075930748089883590737572148721078544,648),
    (8075292437223436213024625273350727927,286),
    (1197104623409421932249458321758115,143),
    (8076020022843173687977500364798028274,964),
    (8075940781142997877267245410030261870,264),
    (8074890784848520775224797268694811887,685),
    (534913247281498289315538232377987,369),
    (2027337117218224891448760425389961,647),
    (8075861271199547826395463703648729306,482),
    (8074934194525830175171485915068515444,158),
    (133020126761737566418429632624250,30),
    (2016538841800213601439715703039135,843),
    (2468912529373226327556209392522252,75),
    (1749248606103093678981078626095826,180),
    (1424326371956051968523085160287871,836)]
  let p : ↥(sites 82) := ⟨83,by decide +kernel⟩
  apply by_certificate_medium h (by decide) (by decide) (by decide +kernel) p (by dsimp only [p]; decide +kernel)
    8076030954443701744994070304101969600 1009 (fun i => selector 8076030954443701744994070304101969600 i.val)
    (κ:=Fin rows.length) (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,p]
  all_goals decide +kernel


set_option maxHeartbeats 6000000 in
theorem cert_85 {k : ℕ} (h : Matches 85 k) : False := by
  let rows : List (ℤ × ℤ) := [(8075305753937321265795379928150829879,866),
    (8074755393251257210740436617566991312,309),
    (8075940601483555091359628384686950262,994),
    (1572363172277331180526913801051603,550),
    (8075051941577437459814989265412050992,783),
    (8075863230394435267443825620002334985,271),
    (6080390460831510127039299442825,768),
    (8074326681627739364983662682052256953,331),
    (2505439281633136172196137048142037,301),
    (1014369240437774405381867693552089,158),
    (8074150390104334968846367153599627976,617),
    (2441930939489001322163062081037760,964),
    (8074557656662766724878263244355000860,150),
    (1575644900145200441651183872632437,716),
    (8074415163574478074253227546600325878,459),
    (508741657522621779227383580385366,437)]
  let p : ↥(sites 85) := ⟨43,by decide +kernel⟩
  apply by_certificate_medium h (by decide) (by decide) (by decide +kernel) p (by dsimp only [p]; decide +kernel)
    8076030954443701744994070304101969600 1009 (fun i => selector 8076030954443701744994070304101969600 i.val)
    (κ:=Fin rows.length) (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,p]
  all_goals decide +kernel


set_option maxHeartbeats 6000000 in
theorem cert_86 {k : ℕ} (h : Matches 86 k) : False := by
  let rows : List (ℤ × ℤ) := [(2234662822998277630832081251139608,15),
    (8075702530276352360864402831991816820,203),
    (8074287914681012704991838238775835424,399),
    (8075924157574490930367146983257019734,474),
    (8075678860038094149325479512016379532,211),
    (8075887848666096476904388484968420928,196),
    (22561565203827917519519852250070,535),
    (1036350539545000000978025825818603,346),
    (8074497708373009874735151221671204096,610),
    (8075016846885919047454555459909752299,828),
    (1468635624046657588870151775589639,75),
    (28064169850887078718428845307916,399),
    (8073711710446011350191016043958633221,745),
    (8074404411394968253185086025480328218,151),
    (1410398018018245118089580297036666,301),
    (2293235070444201162231407796494949,459)]
  let p : ↥(sites 86) := ⟨29,by decide +kernel⟩
  apply by_certificate_medium h (by decide) (by decide) (by decide +kernel) p (by dsimp only [p]; decide +kernel)
    8076030954443701744994070304101969600 1009 (fun i => selector 8076030954443701744994070304101969600 i.val)
    (κ:=Fin rows.length) (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,p]
  all_goals decide +kernel


set_option maxHeartbeats 6000000 in
theorem cert_88 {k : ℕ} (h : Matches 88 k) : False := by
  let rows : List (ℤ × ℤ) := [(718693043186254127944324742287240009316,288),
    (27459911406595132173982546403465390,305),
    (718580568909868316554472603434548280231,615),
    (181893764646115957031085769211541347,11),
    (718705074756920179097426798534846852501,311),
    (718723724173278715602379023707838601152,721),
    (19022069605327333523307621987274982,793),
    (718587963807869773889596890240232924190,106),
    (59140165678143286169394649379854900,338),
    (14651962753601102759977124839996927,798),
    (718663950232316315727871549362024791384,316),
    (718695201852515052518926383960603417663,893),
    (718763196752375375268077661321256520803,510),
    (718614992310795089035656991278856036338,338),
    (222256737222571285088593167649089749,610),
    (718549366708379805781251282038613474374,244),
    (30100623047830147310210030393340629,510)]
  let p : ↥(sites 88) := ⟨89,by decide +kernel⟩
  apply by_certificate_medium h (by decide) (by decide) (by decide +kernel) p (by dsimp only [p]; decide +kernel)
    718766754945489455304472257065075294400 1009 (fun i => selector 718766754945489455304472257065075294400 i.val)
    (κ:=Fin rows.length) (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,p]
  all_goals decide +kernel


set_option maxHeartbeats 6000000 in
theorem cert_92 {k : ℕ} (h : Matches 92 k) : False := by
  let rows : List (ℤ × ℤ) := [(15181901814346475773339783248697795,327),
    (3265406646188358092676363057008429,564),
    (5854027855340490117365636596673611,581),
    (718732351013263338736863315294258750604,720),
    (718754271552847970105688268940300660322,67),
    (718741031129971792511501548052310349717,931),
    (62030375484808583511282987657744808,421),
    (193216373657313198649317900023591954,533),
    (718622349141112354274222026960939425075,915),
    (718561611313595078449382283090533575699,759),
    (718599469688854517609027761470616792348,566),
    (40726463521582090163691354972128068,549),
    (718589399358341817472043731380974150548,671),
    (97561813268506378987463991463367488,72),
    (718615825030959116655254503037825788067,294)]
  let p : ↥(sites 92) := ⟨31,by decide +kernel⟩
  apply by_certificate_medium h (by decide) (by decide) (by decide +kernel) p (by dsimp only [p]; decide +kernel)
    718766754945489455304472257065075294400 1009 (fun i => selector 718766754945489455304472257065075294400 i.val)
    (κ:=Fin rows.length) (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,p]
  all_goals decide +kernel


set_option maxHeartbeats 6000000 in
theorem cert_93 {k : ℕ} (h : Matches 93 k) : False := by
  let rows : List (ℤ × ℤ) := [(5863037078689566072471416547861718,233),
    (52609630476222523104268148851363948,493),
    (133616564736681358588529074403149535,632),
    (718561751020040938038514018293022310200,410),
    (32518123102342929915129300238735941,660),
    (718573401422163578197835011310998612526,915),
    (176205403504550949615406878927990897,349),
    (718690486729649188141970898464424353960,682),
    (718590942320875821154788876042127736813,638),
    (718564723099353578246801394319048025346,748),
    (90775995900051737403018250582608433,232),
    (718576505210971532617755189292340172357,50),
    (209012768213083317338377295690243922,848),
    (112633382316369452181998727354123983,566),
    (718692449344470084223628132136265894274,970),
    (718553418791311586993849684610738908979,477)]
  let p : ↥(sites 93) := ⟨47,by decide +kernel⟩
  apply by_certificate_medium h (by decide) (by decide) (by decide +kernel) p (by dsimp only [p]; decide +kernel)
    718766754945489455304472257065075294400 1009 (fun i => selector 718766754945489455304472257065075294400 i.val)
    (κ:=Fin rows.length) (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,p]
  all_goals decide +kernel


set_option maxHeartbeats 6000000 in
theorem cert_96 {k : ℕ} (h : Matches 96 k) : False := by
  let rows : List (ℤ × ℤ) := [(69715944670373861356834789418109675096407,608),
    (11497470856686001702803969498077493410,159),
    (6978475764409031705747270469639379533,560),
    (69719612287552625116055434426015664474390,137),
    (7535316648462136380588063821324321066,858),
    (9591374621783644032610497409882096557,2),
    (69703396832670745058726128411489319702245,441),
    (12591584557311890338963780623260108527,878),
    (11708818136810206947182401147251521570,415),
    (13459007450514832844793420451290589530,437),
    (69698338748069409475651627780043438799383,433),
    (69719043395308752831839801249854090572701,717),
    (17691626515265365420636748665283088089,316),
    (13773550728869169878449536301959584012,431),
    (19292300066505163383563838483827375293,870),
    (11997666679388985668665196323179390114,574),
    (9241808329980487268378217838374886379,574)]
  let p : ↥(sites 96) := ⟨97,by decide +kernel⟩
  apply by_certificate_medium h (by decide) (by decide) (by decide +kernel) p (by dsimp only [p]; decide +kernel)
    69720375229712477164533808935312303556800 1009 (fun i => selector 69720375229712477164533808935312303556800 i.val)
    (κ:=Fin rows.length) (fun j => (rows.get j).1) (fun j => (rows.get j).2)
  all_goals try dsimp only [rows,p]
  all_goals decide +kernel


set_option maxHeartbeats 1500000 in
theorem lengths_41_through_96 {n k : ℕ} (lo : 41 ≤ n) (hi : n ≤ 96) (h : Matches n k) : False := by
  interval_cases n
  · exact excluded_shape h (by decide) (by decide) (by decide +kernel)
  · exact cert_42 h
  · exact excluded_shape h (by decide) (by decide) (by decide +kernel)
  · exact excluded_shape h (by decide) (by decide) (by decide +kernel)
  · exact cert_45 h
  · exact cert_46 h
  · exact excluded_shape h (by decide) (by decide) (by decide +kernel)
  · exact cert_48 h
  · exact excluded_shape h (by decide) (by decide) (by decide +kernel)
  · exact cert_50 h
  · exact excluded_shape h (by decide) (by decide) (by decide +kernel)
  · exact cert_52 h
  · exact excluded_shape h (by decide) (by decide) (by decide +kernel)
  · exact excluded_shape h (by decide) (by decide) (by decide +kernel)
  · exact excluded_shape h (by decide) (by decide) (by decide +kernel)
  · exact cert_56 h
  · exact cert_57 h
  · exact cert_58 h
  · exact excluded_shape h (by decide) (by decide) (by decide +kernel)
  · exact cert_60 h
  · exact cert_61 h
  · exact excluded_shape h (by decide) (by decide) (by decide +kernel)
  · exact excluded_shape h (by decide) (by decide) (by decide +kernel)
  · exact excluded_shape h (by decide) (by decide) (by decide +kernel)
  · exact excluded_shape h (by decide) (by decide) (by decide +kernel)
  · exact cert_66 h
  · exact excluded_shape h (by decide) (by decide) (by decide +kernel)
  · exact cert_68 h
  · exact excluded_shape h (by decide) (by decide) (by decide +kernel)
  · exact cert_70 h
  · exact excluded_shape h (by decide) (by decide) (by decide +kernel)
  · exact cert_72 h
  · exact cert_73 h
  · exact excluded_shape h (by decide) (by decide) (by decide +kernel)
  · exact excluded_shape h (by decide) (by decide) (by decide +kernel)
  · exact excluded_shape h (by decide) (by decide) (by decide +kernel)
  · exact excluded_shape h (by decide) (by decide) (by decide +kernel)
  · exact cert_78 h
  · exact excluded_shape h (by decide) (by decide) (by decide +kernel)
  · exact excluded_shape h (by decide) (by decide) (by decide +kernel)
  · exact cert_81 h
  · exact cert_82 h
  · exact excluded_shape h (by decide) (by decide) (by decide +kernel)
  · exact excluded_shape h (by decide) (by decide) (by decide +kernel)
  · exact cert_85 h
  · exact cert_86 h
  · exact excluded_shape h (by decide) (by decide) (by decide +kernel)
  · exact cert_88 h
  · exact excluded_shape h (by decide) (by decide) (by decide +kernel)
  · exact excluded_shape h (by decide) (by decide) (by decide +kernel)
  · exact excluded_shape h (by decide) (by decide) (by decide +kernel)
  · exact cert_92 h
  · exact cert_93 h
  · exact excluded_shape h (by decide) (by decide) (by decide +kernel)
  · exact excluded_shape h (by decide) (by decide) (by decide +kernel)
  · exact cert_96 h

end DigitMedium


namespace DigitSparse
open OMA.S_oeis_a284815

set_option maxHeartbeats 6000000 in
private theorem block_97_132 {n k : ℕ} (h : Matches n k) (lo : 97 ≤ n) (hi : n ≤ 132) : False := by
  interval_cases n
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 27943483723019683308007598025660883568400 27933477782375044963024896006265214109429 116948788916843651077919601979361601451454496788481 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 2878178823471027380724782596643071007545200 112391860466053717538177783867613518890 61375802746123587379666269197018842899820461049273354 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 2878178823471027380724782596643071007545200 6343448252224474187310835330317665459586 104881817656454927910803537590312740623951802804490255 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 307965134111399929737551737840808597807336400 307898847266621790603970764014486044066978261 42930888627743202915916767957759643191170663942471049222 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 100704598854427777024179418273944411482999002800 100500272409276902925080611509421027900140684933 120996694845090637042936123196598825729249029359278447687697 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 100704598854427777024179418273944411482999002800 70148419686489124595695201680561819521882632 58106136933153922144536057953597955242798542759285869261824 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 11379619670550338803732274264955718497578887316400 11365444951222073856992940673639728295198682131879 178404693026557845549754570690764519199713098743209693820232704 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 11379619670550338803732274264955718497578887316400 1153991549375877021279906884580168704498219931 23669401158335803623738276150200755165967218223160405018644 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 11379619670550338803732274264955718497578887316400 11368618752771621818293179596737421220616812941514 7958402102924948463680627207362109965303853763430602258446 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 11379619670550338803732274264955718497578887316400 11369911899164574951240911167779467369666581299456 102105626840543211186438252317610266659912315520597209646103 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1445211698159893028073998831649376249192518689182800 225603438627120584177155817716096576533464687711 50367113723637108961887275197801396209918788947027844675609 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 2890423396319786056147997663298752498385037378365600 2143847458688865231932311923099139071588166517139 105169074949304608639396374045005857374975080971342268363808 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 378645464917891973355387693892136577288439896565893600 109675428169535931168700920954585644021119222774007 101260648220317336258957638159292034323616296431403827441199115 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
private theorem block_133_168 {n k : ℕ} (h : Matches n k) (lo : 133 ≤ n) (hi : n ≤ 168) : False := by
  interval_cases n
  · exact fast_exclusion h (by decide) (by decide) 378645464917891973355387693892136577288439896565893600 378512043914163655853192781901024109173432131875933285 128666463723455812118330100258906723073094078441079543985882122 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 51874428693751200349688114063222711088516265829527423200 9607027188498777656144305871713161553453917573196133 207439815813836870263315846227166750609744755100304187411165885469 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 7210545588431416848606647854787956841303760950304311824800 976955997561903730147026028276308122911966963776645544 224265975215172358943148112812467665358035337416180633040825594413073 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 7210545588431416848606647854787956841303760950304311824800 7210393951984056304488276901439919757611523828642763205883 129804052376198216059147192658341294921403571108244382291222792796195 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 7210545588431416848606647854787956841303760950304311824800 7206132099580093635369532124226708006163698241697295424387 96105796629033682572567063784378024733947886082321308155044560914445 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 7210545588431416848606647854787956841303760950304311824800 7205154816071371479903519586716983801448228901393248729764 86013820695141474107128812238993676544640924934312409461359576640525 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1074371292676281110442390530363405569354260381595342461895200 1074339606108819354329135840682882864101433857104050722280279 158549405130162890928916938517520791192105593609863387598348735248417 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 162230065194118447676800970084874240972493317620896711746175200 162150869035562271833120375565635445793834148480392367143069118 232972860524382399777727857445811054135616682467345221612384785249895430 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 25470120235476596285257752303325255832681450866480783744149506400 43928938333662459122023802706617455528520962108249352340130613 68922673998624129004367050030207743783185127601989917257880427337215902745 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 25470120235476596285257752303325255832681450866480783744149506400 19417886049647458161831783122941400310170079188662548125958991 54922611298554010584530789665663817034197836062076975368953752221042890757 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 25470120235476596285257752303325255832681450866480783744149506400 16261487606311351844308310784949935991249377754105168222764841 65632399572156988594520620910166946037081689866138419386295169625453796385 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 4151629598382685194497013625442016700727076491236367750296369543200 1161243906273313523362943048524387730177133929835858895742561151 154025055133966869613438900516957397548243307672363074165932654213050359883789 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 4151629598382685194497013625442016700727076491236367750296369543200 4149258395309723648497612752124199772235180828076712574903960263593 243826851327686617622739966905380893608613384520663511161241440760364032033 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 693322142929908427481001275448816789021421774036473414299493713714400 692894909604868595572269163860434000426727297299074214605993473887699 126815598221332621269784206278078143716933038015360204631790037786207109297184 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
private theorem block_169_204 {n k : ℕ} (h : Matches n k) (lo : 169 ≤ n) (hi : n ≤ 204) : False := by
  interval_cases n
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 119944730726874157954213220652645304500705966908309900673812412472591200 119865241152334280555481837352443628985536474285730935616696168990532610 59756545142979845361191868342109887269281554252327518856238658362793077525542 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 119944730726874157954213220652645304500705966908309900673812412472591200 40092804503872778949409442526445766318368045961710303262064354327782 217163226478426001687939292351413331300147800982994856949451480218283029824527 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 119944730726874157954213220652645304500705966908309900673812412472591200 22464084047680239852211239407098189451922341420974033112085963227780 117613822628768888507936209330533273239132371642296743933253029748988684796938 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 21470106800110474273804166496823509505626368076587472220612421832593824800 14626463961913238625960082426037989156719010051235713166265634703134177 9527546220818567356318618111110967457800622343191131435529360867430546782829598 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 3886089330819995843558554135925055220518372621862332471930848351699482288800 3884376557501485401945232199138744031632860945548090896620716794192960008179 258135035179357738305564476854223871891906345365660976600824772490022015153219880973 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 3886089330819995843558554135925055220518372621862332471930848351699482288800 1641785537699155321717245267062919222019231601340993632998610141034295322 142381814026068872285520108409088535193010654648250271420300081883106509819841893382 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 742243062186619206119683839961685547119009170775705502138792035174601117160800 742003091918122084540450197026174199172687029363774132355128302564531867298795 298158254025087437534099378981316802612650273625252896539807393442553551845505139726 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 143252911002017506781098981112605310593968769959711161912786862788698015612034400 143246543932082035911570154147998303205848046305210141380117718893562481875007943 139959550845901972393620346226155532248067360712901595536600565838189249660012233511981 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 143252911002017506781098981112605310593968769959711161912786862788698015612034400 195497659915529128512404797812017858366377641963241524311503888727992862960914 221766200885949658894025762084158316225738774800313079697157361780549612784206193115165 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 197545764271782141851135494954282723309082933774441692277733083785614563528995437600 59577965281368232926707707406850874715319335822313441785652353065631091705691977 87816414310358715035786706108836199051814093720403524779414385186906679113661451935475715 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 39311607090084646228375963495902261938507503821113896763268883673337298142270092082400 39295650773146734511935813916573880559341057134266710851978042803585839840623441822291 213928827930013694695152428005508506165373310017708401857634441239797381876957366494197482536 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 39311607090084646228375963495902261938507503821113896763268883673337298142270092082400 29585881842867703666091321465503555571657902669012219439105784173439631569596532226 167303855533750830284060363455505290915790219476325960826522159528801426996619355087969506347 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 39311607090084646228375963495902261938507503821113896763268883673337298142270092082400 39307277761750771277777836070765445842451393140820949913811367261805103471624153144091 87807450911600250661443011417070248933431142217139655788728763669834192755024716015645796399 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
private theorem block_205_240 {n k : ℕ} (h : Matches n k) (lo : 205 ≤ n) (hi : n ≤ 240) : False := by
  interval_cases n
  · exact fast_exclusion h (by decide) (by decide) 39311607090084646228375963495902261938507503821113896763268883673337298142270092082400 4149895223807890090716389381098626880052759141485019848325113298688713684170569184 116499217339080734127293952087765394008784043944305470486001202499870338570620384315542915097 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 8294749096007860354187328297635377269025083306255032217049734455074169908018989429386400 2323606224679531512969089022334298223284546710958612165071853093405342699804433384829 223513971458086194344039657861283886124760271489864374540319279381074136275838579957282258313268 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 8294749096007860354187328297635377269025083306255032217049734455074169908018989429386400 8287815226438361165570173475159731951366043696109077769447370771409795631014056841492743 146678625465867591171280503121309720348095254776708040638741952938252724292712112476107355140 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 8294749096007860354187328297635377269025083306255032217049734455074169908018989429386400 7256275576658519948373155840461590418082063198528728922490295891054695223289197882099 220240664043977071712212351415490899383825565357571262041686984634579686146538194793886965792 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 8294749096007860354187328297635377269025083306255032217049734455074169908018989429386400 8293331455113333880246636109345073593269072309485933872685545255283716540601665926898298 45012034706417937390541466245034977101716881397887030692815751464638853732984458900041379897 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 8294749096007860354187328297635377269025083306255032217049734455074169908018989429386400 8290592179078168938359391738113344268771452594377138499530044119595042440398138894195222 354717036014625287725681970885229725023500586821665656370777541685483353870288994334330076180 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1849729048409752858983774210372689130992593577294872184402090783481539889488234642753167200 1847010138950287775212246977705151685061396146207862276258913803579879097843330594707125684 135705299989270013122775718047753486223614892610190570752633508297329147174045710958608446938139 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1849729048409752858983774210372689130992593577294872184402090783481539889488234642753167200 1738284502877775364779695235737059785529232175865676889855514982384129660991912977518423 367316682136552494165042219557714094792037833026786478300527839088853191350230574331669764957228 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 419888493989013898989316745754600432735318742045935985859274607850309554913829263904968954400 44702382799231062385677875442606022174000739825820870590392540617634204324119091777337206 478480116014336364617057732095539171875258333302428021219750668698434880475616633592774485216329753 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 96154465123484182868553534777803499096387991928519340761773885197720888075266901434237890557600 96120613806406032622317382106621774935997121587349821875043912776595218122298665107569097454418 155737120147462928228081595109149201771129937877436453472288301837732635963388097550389301171329210383 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 22403990373771814608372973603228215289458402119345006397493315251068966921537188034177428499920800 32996743217729584829944672970504058301649794360985906015543309074755715783152959523145875470132 495255225927498382619218531991269278417447173781589800655436993358291446930706395491582439656094612602895 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 22403990373771814608372973603228215289458402119345006397493315251068966921537188034177428499920800 22395626775437098708023394940933621335731321081752443008967133003799296548489039788039523269453487 236526540987341194618822664809402691414118313455579986229612724413903449671930026317025864494502417451 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 5354553699331463691401140691171543454180558106523456529000902345005483094247387940168405411481071200 5368819471321763740383178059245200233620697253941326631530580160187091175975435947415894122538275 437244750668975621423413921323512488919525342143371519206220337763834936991832701102526488140729579211778 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1290447441538882749627674906572341972457514503672153023489217465146321425713620493580585704166938159200 1059929464747191814781758921915679261967447119353759697208663225812268879266183954731945856790317442 14290011220928830867598854213715306101186306921857985237763718773974762815049473619531740066470874191027251 (by decide +kernel)

set_option maxHeartbeats 6000000 in
private theorem block_241_276 {n k : ℕ} (h : Matches n k) (lo : 241 ≤ n) (hi : n ≤ 276) : False := by
  interval_cases n
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1290447441538882749627674906572341972457514503672153023489217465146321425713620493580585704166938159200 603287462713606411883682975901980421329493252589544849777841933004020653405660449438231392733734881 524511757149062493041590052678015141365062349414133204776362498441712163004338632861028712326105652060211 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 323902307826259570156546401549657835086836140421710408895793583751726677854118743888727011745901477959200 198308431514758807916866949350141784876770803849760861972564813484411402914071176879567434169451568843 64663898192647756194472341959061187535275848181934951994343920248503410791904491350037403005460929556012084 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 323902307826259570156546401549657835086836140421710408895793583751726677854118743888727011745901477959200 52932672951115307974430817500714095702382033610752157324556724614142438250269595248554467639394143073 135704314191850890499067084248560597449082046062616336026139478671990293350551339274302608897243015381325836 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 166485786222697419060464850396524127234633776176759150172437902048387512417017034358805684037393359671028800 166428434410871773405784988350103337388616346469474046829639056738611594120255746426515205463389445006652269 169547012935674894597091133186823519258002939341804905107493453831066197601230517008030084272137843936645399582 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 166485786222697419060464850396524127234633776176759150172437902048387512417017034358805684037393359671028800 95018796560986244764215338858611900663560385090363526135900946979642834594359791208073147482568013672382 427593071161915946657691106649611353765239099062460291238373165261398415879323373953260166824080603028180216887 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 43785761776569421212902255654285845462708683134487656495351168238725915765675480036365894901834453593480574400 43767504096677751906232193074494332925833042531527511035285219813906654373056511754200397469388389001293390339 178148844445182047280984645202036851235789804588950777220376246147894098573745244271999037479350761077086779096094 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 43785761776569421212902255654285845462708683134487656495351168238725915765675480036365894901834453593480574400 24701100769537865939988154507941612849559058272910286610001099308885204581079544761459746922906654928553999 467005667553419323668642164048627890709318655368604242923279101344010069380667738152844114586844612982812256008233 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 11778369917897174306270706771002892429468635763177179597249464256217271340966704129782425728593468016646274513600 4160559527343834963222984160152134785298346080493885254457647120897506931119800331190221401833998938536740489 642380617238320212597284741079898529343535362443998117149078438106107910788554145035946054595811427970074940612610 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 3191938247750134236999361534941783848386000291821015670854604813434880533401976819171037372448829832511140393185600 1202576120460740852747154332061269487704401693409281435376410100727398370053484367619708927627993639963328712474 551729529874655305459110536543444147184790474860607168370456233736359985828053380587718433836669737140948054092839946 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 3191938247750134236999361534941783848386000291821015670854604813434880533401976819171037372448829832511140393185600 3190753210148968876582887785398628994275670703939203231448420668857281926409764982197072721641178674161327373009867 214436290264866290568847786499662824369699835318850184369338398292499106909007591196417241092000601428422364032463918 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 884166894626787183648823145178874126002922080834421340826725533321461907752347578910377352168325863605585888912411200 883893377721746396618167899927392188288554063007223945104242665380299265503138823736619358482297811560587486200454786 81208030311272818904263853656755100244855560163957058826822520794673035535067863214400702944504470180363655911152070688 (by decide +kernel)

set_option maxHeartbeats 6000000 in
private theorem block_277_312 {n k : ℕ} (h : Matches n k) (lo : 277 ≤ n) (hi : n ≤ 312) : False := by
  interval_cases n
  · exact fast_exclusion h (by decide) (by decide) 884166894626787183648823145178874126002922080834421340826725533321461907752347578910377352168325863605585888912411200 247377832312379333115771337601113980055244992183197671387805658043839609070993883829605452959985669909706759496619 600735684969558314022013907941738345748947604510005047975013380205424800937903864353887625653949947539565379861946097686 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 248450897390127198605319303795263629406821104714472396772309874863330796078409669673816035959299567673169634784387547200 248427149948866772126240471238812765897440413418259773648219108461648529259999347597893006028997716494488484924778680420 33771284977663100950195906225794057992902478188713599178851251022256117758333812931161426034154607274234158463453683025940 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 70311603961405997205305362974059607122130372634195688286563694586322615290189936517689938176481777651507006643981675857600 48288563064946865217179976259893140016779367216315442693587437065342280035245648947004513114877285573616763421593642863 677587537639823870169634342005820915481253367800219363874570061750032147612322286247700331347386471071874193153207774527628328 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 70311603961405997205305362974059607122130372634195688286563694586322615290189936517689938176481777651507006643981675857600 70282730958231942134811888521121976841213845841527283098067024845943988439131153052202619802756546623359717702070819750681 227457692456265266230390654961179428539274882238896600618470460933567633208048578632394615249084793353592021975069533167656 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 20601299960691957181154471351399464886784199181819336667963162513792526280025651399683151885709160851891552946686631026276800 19839675888617132332768561389441216125331422906256653389286422336761268027818738160675483995642714331400213019179406727387 281838918316463744608224699885492532746131355565137513770023656253919637447341095254249507829696425940077193492573520415794 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 20601299960691957181154471351399464886784199181819336667963162513792526280025651399683151885709160851891552946686631026276800 8672745319762116528563160597752205008863680361229901917448728573847523055619703213133255049500328685501659155989824070873 230029695729661297007252378053996724305018744969043035846060187013442050465241178993351966430786100593990693912168354556986 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 20601299960691957181154471351399464886784199181819336667963162513792526280025651399683151885709160851891552946686631026276800 20598462232863140745914444024210660080611680226145289548618389538195240094321988061799899247491874162629549961161889294583988 256023846859104126491669621347972896657268739080653082333417738946787393272499987027667827972859464585923051159317067674668 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 20601299960691957181154471351399464886784199181819336667963162513792526280025651399683151885709160851891552946686631026276800 20595494688953786324696417747680160400287816001855622900487246502248183516584710923885178443310240609646300745030304801384044 90800500202319977918574186702279429840522232320286889531479727575762090092681345518948849023141665197964550080186395171880 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 6324599087932430854614422704879635720242749148818536357064690891734305567967874979702727628912712381530706754632795725066977600 299961785671421984124365427820520258657665507586882913774709398333544929257955179421846105910921819837720707863472911742852 381086082123177201057306225838512889755663687009037482840327757133307007401745572417898193622635563988922646662508063033934876 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 6324599087932430854614422704879635720242749148818536357064690891734305567967874979702727628912712381530706754632795725066977600 714912439040122659595627570195506359013215518490283388958929405759706914263856520986012545291417121393811469513329320212700 544723385638629018838766090196397642422740621466886066088764335879874776485628992348056163962090710904443633417288047351838732 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1966950316346985995785085461217566708995494985282564807047118867329369031638009118687548292591853550656049800690799470495830033600 675686637307037948758913718225328128203039914050412092635627958072597121635972407122197817257447245583004581328840157157420839 105684869242128868423787586718751866613556404539133390911483005648018559202600157537524003942876444138731097593619555705237293084 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 615655449016606616680731749361098379915589930393442784605748205474092506902696854149202615581250161355343587616220234265194800516800 247331350179159569789852454298071625469923622705274970833404946338855328553008141863324421939307174734196492259228705362714217797 163731474710905577151594885831022753727351991637426190961086372332403722916545505510030426780600010219305356868307464529842124392469 (by decide +kernel)

set_option maxHeartbeats 6000000 in
private theorem block_313_348 {n k : ℕ} (h : Matches n k) (lo : 313 ≤ n) (hi : n ≤ 348) : False := by
  interval_cases n
  · exact fast_exclusion h (by decide) (by decide) 615655449016606616680731749361098379915589930393442784605748205474092506902696854149202615581250161355343587616220234265194800516800 615152700879622081975741619211975896892803800580986419900483038212313789960259190263714275177835238685596666346664222906414169808887 472139798911292023125982849620060564313277104209883246878134487248377568728525559297820166412329222555288116112597988055459239637066 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 195162777338264297487791964547468186433242007934721362720022181135287324688154902765297229139256301149643917274341814262066751763825600 195104695280269556378545664711981685598921262672626405312342481212627911911284278250835047405742119606645270104163330764141031202841840 177928024432273827905813381333900347564456922319376747937008055524802391764356133661775591738509408372251312602186945512689925967889 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 195162777338264297487791964547468186433242007934721362720022181135287324688154902765297229139256301149643917274341814262066751763825600 195134256427474411551964281479312694756582538420922638358044651589978784735445528342300089390573129021510947766129323670379402386070781 826768088358342703835473625491329955550374332263022686291097783355990421313769502715574428748965319986790759111896721148731554086974 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 585488332014792892463375893642404559299726023804164088160066543405861974064464708295891687417768903448931751823025442786200255291476800 176138625084153234641323148108151881454602362772829983495273938934351263806688250755429582854159283807110165297342292642960186664110 729981858512631418241413912182312972734797261859058153899004740503575172425613664939938841525333221760896463273338088361728674920494 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 585488332014792892463375893642404559299726023804164088160066543405861974064464708295891687417768903448931751823025442786200255291476800 585468552400816765365871376022268032756030631677240588910417372749232897566592058283521755191917730170802746420179006477161233958268803 261148756493673262705026292184677410369528269717942144278457286167508590964174552089268207711141204938941645900684967575973460494404 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 193796637896896447405377420795635909128209313879178313180982025867340313415337818445940148535281507041596409853421421562232284501478820800 193676106194838046198590018523270941921533113800444272493518606844588244994082605816059183093497502180880554956297275386655529834205245198 142732075723630035574553766903989462372708912750697323859580035331285927770242350480815890393594684366344867089148102314600381985912883 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 193796637896896447405377420795635909128209313879178313180982025867340313415337818445940148535281507041596409853421421562232284501478820800 25240765473052755753225575102621118350728187344344090194697847890894500776205152659206971665514834397214065527295086620428828224627486 799282071798358224649750483157373452948117044223815044477213065063823075804281744514057608672081241798886764832627939770501901133897 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 65309466971254102775612190808129301376206538777283091541990942717293685620968844816281830056389867873017990120603019066472279876998362609600 7438270385991226940275205647003519841292061204708669718960925310182504597338844040023336090674971519950167481454942921895224941062413156 596504203536076437323210147911873648627713166743915184107083174637133066308679132459614635232935677534411002062933339028575458617798656 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 65309466971254102775612190808129301376206538777283091541990942717293685620968844816281830056389867873017990120603019066472279876998362609600 21550769615692544440071518845930331345427738000793096355346186889232352625994778544187676745249133204175502952702502494316059449058739563 400557110053448107124352570921272553524490457050271168877229658945763992149697500685319090556591739147749255292935956136868239586150441 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 65309466971254102775612190808129301376206538777283091541990942717293685620968844816281830056389867873017990120603019066472279876998362609600 65299822094436926677459032673712277251339928332575832854104116269198558168061729436387545909144673442868063596207011541461010260777333872130 270249557046021030525859945805589140254666249025279575214787280598328787899830538583582066748794877041776133936173106736895944551395353 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 22662385039025173663137430210420867577543668955717232765070857122900908910476189151249795029567284151937242571849247616065881117318431825531200 13708137280639696430911515075622679799023695997518133064719084178509393924687797423497591604160084604126430315175738135435357036715892992817 823207956464893155960728436009855190763773230113543326797482374765565696745387247626269921821198278155629041722670839330338782030308886573 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 7909172378619785608434963143436882784562740465545314235009729135892417209756190013786178465318982169026097657575387418006992509944132707110388800 5060389011189999874859950580039721047220919848873484556853593890729860638868108369276062294392140743924286660204074664866693827024843114263061 11987884972555096979620218981836174955921589866645266803593082500595193859977125100399781866201976090011687400148649554652419723347366034464 (by decide +kernel)

set_option maxHeartbeats 6000000 in
private theorem block_349_384 {n k : ℕ} (h : Matches n k) (lo : 349 ≤ n) (hi : n ≤ 384) : False := by
  interval_cases n
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 2791937849652784319777541989633219622950647384337495924958434384970023275043935074866520998257600705666212473124111758556468356010278845609967246400 1207660383732625949710368321263072237769915947478042587621896733805837291073604268432830746694352651041075834221929385199089018356497904306101997 709429667903637992834017904025270871666367184534998790122042334768108094027765276570788942277664366997392921503596706739500966428547628498974 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 2791937849652784319777541989633219622950647384337495924958434384970023275043935074866520998257600705666212473124111758556468356010278845609967246400 2790857188337864482105547975661480355529564290781286103247040166226907858540474507537641191816175416507627454685058956307596950704925247790988672243 137602243244124373357621812880860926233868553249921380592786592412927363294209654866128425860795856952870077662661641181263186186018346811486 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1002305688025349570800137574278325844639282410977161037060077944204238355740772691877081038374478653334170277851556121321772139807690105573978241457600 1001809704521042410823828494876564884830129096072871075780722241547341286638455661832160478724472809532299650598838616353125984106314684721512253433490 262345765240295576538083521797149746849161775205381496463267567381419353794956138278519691610810835268706462118973595266955449573994037316256776 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1002305688025349570800137574278325844639282410977161037060077944204238355740772691877081038374478653334170277851556121321772139807690105573978241457600 1002244066553911012573197766177611416746760058458080833350803467591153252622160503681108449274265705492734125651756779196420940561144442368973188701797 912303909039210867907630415726143633190666372085895650257149525710556522467338342621030506571907919605468288319458421837208605743704255954519064 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 367846187505303292483650489760145584982616644828618100601048605522955476556863577918888741083433665773640491971521096525090375309422268745650014614939200 26571144095688816427014606813822307826211359312964887433206040152730990701184794229550473032377409647650596317523947777654487802565823872812823436947 859417168825655220401809003910136546800238877245710285144714172686824441454143393292859138449027604658855875281657294451217152180097735342473363541 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 137206627939478128096401632680534303198516008521074551524191129860062392755710114563745500424120757333567903505377369003858709990414506242127455451372321600 49690885127667376611891959570778229585279741780209925363926372044159656056162294429790555946460043254650761871172453168995123771603495617472994166888078 863295432678397338764388220949723207527153865479429051565940101268296041974008427210430247109450540539325861103534910252497124836711473418437267588192 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 52001311989062210548536218785922500912237567229487255027668438216963646854414133419659544660741767029422235428538022852462451086367097865766305616070109886400 23507092041737002447278552804965373680037492533762855498376186427461146962736473186497532781961134539537985491856553295985549901474335401476466999955842444 1175570066777808060659602463850922115108163598933377552757209195056898540495167018881689344657978804503309218528770747147123412833404576089892040054146124 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 52001311989062210548536218785922500912237567229487255027668438216963646854414133419659544660741767029422235428538022852462451086367097865766305616070109886400 52001029837105177831927407515874288108664321616957770400733753701295537899383046487867263253530545715575289692418154350877490919346663057550396182950721313867 1179137584997863163046463615005111631331133369686481437728295282775672455555079446969957863956287298403931006004652985035463727470287644233883123388009512 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 52001311989062210548536218785922500912237567229487255027668438216963646854414133419659544660741767029422235428538022852462451086367097865766305616070109886400 44118323251604929599036034047821018090282126893753374405547227979977674624098190274043022698495643200563268806733327965517634458901427849629976532799716635 73108155265070754645870266177840449833632396028668732926493163827077707513294596563119469497779884415998723352663276292814210913903867307130066528440405 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 19916502491810826640089371795008317849386988248893618675597011837097076745240613099729605605064096772268716169130062752493118766078598482588495050954852086491200 12200906454821854733514521034350191110999789398131878267830151284064492065718897651943082104363264002325244181345433423057927839530659396027705654953276210093 687216158091053650853306499344175329577234562456526278264130515896668757789702435116309398812775546288162307699413466578582204732946278354528878259014246424 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
private theorem block_385_420 {n k : ℕ} (h : Matches n k) (lo : 385 ≤ n) (hi : n ≤ 420) : False := by
  interval_cases n
  · exact fast_exclusion h (by decide) (by decide) 19916502491810826640089371795008317849386988248893618675597011837097076745240613099729605605064096772268716169130062752493118766078598482588495050954852086491200 19906453351261904313471066661926211699070116152377615531450758768599518033897445860096353701344989871274443418850428620656034547146468050359071197771310631848663 88024926565569711993806830298022582112214147965059576708786066251248325250385042329102052470305116636655176402968482362917995713448711844523446451336991772 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 7747519469314411562994765628258235643411538428819617664807237604630762853898598495794816580369933644412530589791594410719823200004574809726924574821437461645076800 7746846204639808310725325937283261645689195066122664287685266787510778617467675416266430777890633500908974069172837812874654637142534789748885645976992635940630132 107521493017125565334719624740163266070796875985404116829295171296363256448530628735185764815543757505746543718019697516891162319875654227276692512211779629 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 7747519469314411562994765628258235643411538428819617664807237604630762853898598495794816580369933644412530589791594410719823200004574809726924574821437461645076800 2230327595827140706364279582048784620224297677817944472302587005622408395066388616661490995795299380144421134244150048213522361372343378892002980420873160025723 342636188416019539114667575977109882214706364734763251248036151591495381500255160014524076081645241596080432944616147124447618262791028673432853962534423626 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 7747519469314411562994765628258235643411538428819617664807237604630762853898598495794816580369933644412530589791594410719823200004574809726924574821437461645076800 3244715218382297924185866157561727422122489268284550439529065202332778674773399798983706723342432861865070465035569067532152155851315445371578531937503391677206 100562491770382422860514167783333641131740037528157645302606302185088029671894764943244026711906982371338965127361468076298189365769845703114227766239704079 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 3075765229317821390508921954418519550434380756241388212928473329038412852997743602830542182406863656831774644147262981055769810401816199461589056204110672273095489600 3075672132414074540735409371754579056974074462577018097347182031922003569266871645423061904926854763158816445188670091454161144842224057476928705373608386774042581426 921009588106382399873739438780860508106389639141770936156694876734771248753594715633778605527562277838569815862055509931789151669552821319730944029560494122019 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 3075765229317821390508921954418519550434380756241388212928473329038412852997743602830542182406863656831774644147262981055769810401816199461589056204110672273095489600 3074124082448064776349927114920214585332407447926665836976234231125732456494271674287598648875053707617867922522431784524203804588396676065827542547062227056213180756 265163651693631102968826319426013445770690333871547721620051105750878412862611374335035235159241279872700383462517662086255316729832455290119019800824000869412 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1233381856956446377594077703721826339724186683252796673384317804944403554052095184735047415145152326389541632303052455403363693971128295984097211537848379581511291329600 841371508070663563889079431271834978464640406262692292760875137041841362675811842672661429887288263830300035635569974696846913034810930269808560230348516329517663820 376294903493151909877678397283887374462876165143572854726691169813509703893616824415191113762916380363458872305422946455282985004474991110829132788753700476697678 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 504453179495186568435977780822226972947192353450393839414185982222261053607306930556634392794367301493322527611948454259975750834191473057495759518979987248838118153806400 504250850151305672884046981940683589853867947004776410464157279481565833626618105333369951542821796925655650058580664863147434728217871998382760131864588121308789766595088 1364725429728464018599433533149028756847156088374323382152181970308875669598035660861242280795349497745710794460869182157745775268228551803218419317600510799853590 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 504453179495186568435977780822226972947192353450393839414185982222261053607306930556634392794367301493322527611948454259975750834191473057495759518979987248838118153806400 504370337276988027651028815076474693731007200090827845244133960318767858490679184187710811234585884470612087217602119633342957615866469958018155622762585468089489938652085 938600656495813711927579928741486415361671774470535972400351756404298685577562019668942860538553495050251778275884581965589703476006473555110321065581017536924748 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 504453179495186568435977780822226972947192353450393839414185982222261053607306930556634392794367301493322527611948454259975750834191473057495759518979987248838118153806400 504426104310199161782079570645163666126835196733866070456236841443388637425982358591271059913026383726103825526013584524257227425216845671945288954298025062854075980414236 1401186902507253557936461348183334248428682088265378037550783309706859318684474337788204646243894217184948819390736207804368182780764753481381475122367520867432 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 211365882208483172174674690164513101664873596095715018714543926551127381461461603903229810580839899325702139069406402334929839599526227211090723238452614657263171506444881600 211347276756945161307843638244567025882081205936165814892869566287961908457997195320036324929195021905887034325978355229172066316580977758141283544865249385265128050028185107 1424130364391024640027819946221902094147059277107317207201603075694967238247430068550517625917358862095260924212513948151698859522985010903031347029260915110320167 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 88985036409771415485538044559260015800911783956296022878822993078024627595275335243259750254533597616120600548220095383005462471400541655869194483388550770707795204213295153600 8344419530169444771867949942353781522858090886437521925034897134543785697292927930086946724343913629399097155242582628200552515733301139662408422474973882049237508870870573 522834743315086884268959679755777985692076318331199426618987278268768038725871117167527732017259142750086262465148249072240405386156185928921575496721209033310163040 (by decide +kernel)

set_option maxHeartbeats 6000000 in
private theorem block_421_456 {n k : ℕ} (h : Matches n k) (lo : 421 ≤ n) (hi : n ≤ 456) : False := by
  interval_cases n
  · exact fast_exclusion h (by decide) (by decide) 88985036409771415485538044559260015800911783956296022878822993078024627595275335243259750254533597616120600548220095383005462471400541655869194483388550770707795204213295153600 88954143901002054641420741046655259211077163138800122035740444749189820191541517261627113845628816837592092549976959606915482360652061479199347705457633061994137071477667115503 59027684705506378177436814301274453754734034693031297100053483683483971220805776583266136717547926055666847590620908726671268797109735820161286139912294823833460802 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 38352550692611480074266897205041066810192978885163585860772710016628614493563669489844952359703980572547978836282861110075354325173633453679622822340465382175059733015930211201600 38346835602564650613790361961023032427857532584685037992481171339082091014279523360234397788601997759983115813537575553510124571428174947489565224575689979891110577439918956566780 238942662646074685450786591631732736571495300060770305948260742486005463649223346165870610628202295333848680110636695098666271769022913763054743697953971668984606728 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 16606654449900770872157566489782781928813559857275832677714583437200190075713068889102864371751823587913274836110478860662628422800183285443276682073421510481800864395897781450292800 9989906481978908877751447931400897107430136438590784689571785233448274296257995711857043746274516312242766018665608628322010086702813963690397984859871546763557609521205323302683 1197877736789149554275974049541137551239927720313138667215303828843050041758306221625622501415115128091021895286719149275484856148286079748735192770676775533980241887258 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 7290321303506438412877171689014641266749152777344090545516702128930883443238037242316157459199050555093927653052500219830893877609280462309598463430232043101510579469799126056678539200 7287560108847770984204125427515905520533785828653121958713183197408382469843908459843221208274923308823004523678052765072031194994924801555412594625586882817847073520553152433257925671 552992133514849953024967625923506220031818013281904101610388417871575094208093067618963984915377025232550594746261889171571983329913649140228323716803455408998711334918 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 3229612337453352216904587058233486081169874680363432111663899043116381365354450498346057754425179395906609950302257597385085987780911244803152119299592795093969186705121012843108592865600 320941233257788399500767956975469775672181281446218854860275934446117727010533280680494219486331742181178996543836100179163289774166128020913664614960478212405669758174988880116587804 864393274901014719057945463649623452917309400054068127835771824272661515551472713442529064276128262751927001357725875566295393474242034522421583439842523345447048420820070 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 3229612337453352216904587058233486081169874680363432111663899043116381365354450498346057754425179395906609950302257597385085987780911244803152119299592795093969186705121012843108592865600 582308196725062681282029455510347194832514150397511953063476959708919463345979473848627615247407285231180319297639705631594064957969528944978097032014740277583863461729984127867222036 31405176439919599788642272600044042872446523180621580262869265966817394894280105347486944294360549466269006967946802045004031187469729915720349957640626836613054591949837 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 3229612337453352216904587058233486081169874680363432111663899043116381365354450498346057754425179395906609950302257597385085987780911244803152119299592795093969186705121012843108592865600 3228864548344226770767637659262935273727221197836534709276825310508701561101271476652982250197749997013579313837274747359995501516024193472225283570192112176250974217351527845635555809137 907208227542698659601265462714325303157351749674837047440742867181096101737220735207703199532138694138680190428177355560139033278996905988055513838886246453112267963639898 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1450095939516555145390159589146835250445273731483181018137090670359255233044148273757379931736905548762067867685713661225903608513629148916615301565517164997192164830599334766555758196654400 1449126987982496596960295927881649655030358237690781573473480304048456034738236608542767682456609112526979083756348034198346459150612649894748255014103915355069328513562065459102408965183551 480490758286178208295761917383362864479998219291014260581222721092591888896167324825303644472215815197807127034334550499223230297417193996598461221495206055550598375137084491 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1450095939516555145390159589146835250445273731483181018137090670359255233044148273757379931736905548762067867685713661225903608513629148916615301565517164997192164830599334766555758196654400 477844475416978445170280414476462653064884486726778507648600169059921525743004722622384193027242708621606095943368136786675974715316324783186904272513265826039013947967471796809374259961 604793527606576273957614644085600357909809876238546492575789043218623151601538296256088458403644856480720415747343062101154933872603194568651438092823804051772296155648026 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1450095939516555145390159589146835250445273731483181018137090670359255233044148273757379931736905548762067867685713661225903608513629148916615301565517164997192164830599334766555758196654400 125588265341574223266788842829599712534833078441651631346758728483972598263822712415668849205363815269093887194421712469039285698739539937938075803101562884162511505065669562596563984938 800216765880103147340176094941932365282376409147094485578395510238612274470256852199545810137780556984746147205121693118742260443888282294503993683088609606397273833572361 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 662693844359065701443302932240103709453490095287813725288650436354179641501175761107122628803765835784265015532371143180237949090728521054893192815441344403716819327583895988315981495871060800 661936771858502424999790062412002600140245886777118440621404765845101431631958176543345255553098868533528519791476369544077971275201992715114383692526052354001099127765421834660205933548012221 1573010906344545081619599685847197284784077607925387095931060601155303341839103972713363730029100879127513485288383503729390661965362858185383848613349755195062342722354533471 (by decide +kernel)

set_option maxHeartbeats 6000000 in
private theorem block_457_492 {n k : ℕ} (h : Matches n k) (lo : 457 ≤ n) (hi : n ≤ 492) : False := by
  interval_cases n
  · exact fast_exclusion h (by decide) (by decide) 662693844359065701443302932240103709453490095287813725288650436354179641501175761107122628803765835784265015532371143180237949090728521054893192815441344403716819327583895988315981495871060800 323732672574894410755494148779968099777766039985777576723003847624684707780579772744770418526460827814542376171222216098532755908931870509024866060983808562483601931520249403020547800176109 530683987129299387897302750550547213767353225490834355763739511752259992033597073424141020543535725913533454711138323975576428928304050876717829210040360850458152138075821128 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 305501862249529288365362651762687810058058933927682127358067851159276814732042025870383531878536050296546172160423097006089694530825848206305761887918459770113453710016176050613667469596559028800 305428000452413542679786339728684355136577952518951501126536041851961140179814615735547604284624730940045004154375035759731144246829082904054146976290821287057773185640669859492932504613645550480 1402515667254107061590322942962307229979642717775656828503432183303265827215654363508741411100783658356338987614347345313141952836296238581832348937489012441726532451490971385885 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 141447362221532060513162907766124456056881286408516824966785415086745165220935457977987575259762191287300877710275893913819528567772367719519567754106246873562529067737489511434128038423206830334400 141395375009250665958406413943650934830777250768046838540723647214124963942743205095608707662482697122355221642420472158670486715593896655359191089924591244825475475147476154592151003758004879363990 714881455245316414009478461784144384870294967416062350011527961044048726989945281629081262642425590955740098763795144633142961331467829542089315808237432993928626605504715687046253 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 141447362221532060513162907766124456056881286408516824966785415086745165220935457977987575259762191287300877710275893913819528567772367719519567754106246873562529067737489511434128038423206830334400 75210636699381128668582310896057018560311255408261358260611124979998610112987255564946527325107911896292641748684339883806089945593862004906730125663068212221333547574514529472103222549165488394 652747274780256551048496728883016888123808551659340950270958536954246628976344307282507504930348053487535465441763553835104917267096175987810249255783589893901670181640927209150517 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 66055918157455472259647077926780120978563560752777357259488788845509992158176858875720197646308943331169509890698842457753719841149695725015638141167617289953701074633407601839737793943637589766164800 35193647684922394863113600824591140570017829717366078531833579494072166986584820071296251123338373208618250280173503089170611713876516338243396536849611502958056974170497583746677777369487667757556 394265254259461811879350630382717836601226463441013838806436649134981585405905048339200825088546775767568152986720586214584798279110749141178456945746617755287084727989116345608428590 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 66055918157455472259647077926780120978563560752777357259488788845509992158176858875720197646308943331169509890698842457753719841149695725015638141167617289953701074633407601839737793943637589766164800 66002210861005326746564121835349634994307427580263080007229641846228009932020801583979919506331494616384012381608812483754641998514890044774117064645362036105138212211323929872610936883503359326265817 1195364404575216610248887603758926699784919976493462054250211893704281716801724345970906591117486337868532816216089727509652874056522757117246110369761167127346434959729394715490019448 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 66055918157455472259647077926780120978563560752777357259488788845509992158176858875720197646308943331169509890698842457753719841149695725015638141167617289953701074633407601839737793943637589766164800 9126006275092069529160740314673799650343670989591888169639552090418559129772048951052321645013334197913945487270472855988117175267139022815408039619607842414155784632990081589583605120234510911862 578351195357376499051734169252883244764266156561818692662151326985473589716546978835953004162436449444785531454602493289794943774966609671323788198943538191618870558233111205713651714 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 31640784797421171212370950326927677948731945600580354127295129856999286243766715401469974672581983855630195237644745537264031803910704252282490669619288681887822814749402241281234403299002405497992939200 31630871149635624903274792832494999788785877005758653880130870771192224475916348921950652178139539350001074081129746947556848944324636478658098441156294978279781941925550718210472743443053643134127764191 1148446131833573123755413170983316201921329942978405861848913162069147148549852002540485191183593858009193247856728126269668940517661827950643925017058879775106010879448077750006621174876 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 31640784797421171212370950326927677948731945600580354127295129856999286243766715401469974672581983855630195237644745537264031803910704252282490669619288681887822814749402241281234403299002405497992939200 31626387265075232072236230080027826385710228703364526203520252498606189160169495222925149547693403314511379378042764258386750255056280354049812948525037640008015018737253927726065740437870074404527478814 1938259621414606543003885249652526030038627247766827209133423071316819320812011953384107605674479267957161135612996487606722292857384086781810023550615807420373523245285516758534371488815 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 169499684159785214184671180901351570771357032582308957059920010643945176407858294405674654321021687514610955888062901843123418373549642679477302517150529468873066818612547806543572698472755886252748175294400 7768491645844863507694696937755864971737861332250857505714808440524240740373429022082495822101222100561732979401590870889772729758451414308918425804548409758993461186250007104677719001136376088312689879 1276822721732955279276342027568150402220311173320030758026119378394622468786413286861620045252052442489996998438513839491619050980037030628003405139883484188695076660458833719103403779435597 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 169499684159785214184671180901351570771357032582308957059920010643945176407858294405674654321021687514610955888062901843123418373549642679477302517150529468873066818612547806543572698472755886252748175294400 169466511104664550772393278254385983681828367352182354560002389554475357671124399287358476070682339661807714563017804404020768540824711935968433727835191268035752706024791135167446433450914214709475883715209 1946493482955679642590666354424818746705327796469378578184443780421688474901108675238613685588957014051110723181115809267839420489784160720171184227183754317450504435079028716873770613130333 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 83224344922454540164673549822563621248736302997913697916420725226177081616258422553186255271621648569673979341038884804973598421412874555623355535920909969216675807938760973012894194950123140150099354069550400 83197799015105548922425496648118519101805840511229314599762708375422149148120937762705945529149596461191676581740311257714619175326502018948870315066290739920604764521551019020307032105935991916205377446829781 300120721782972526595638638887478953297596974888244804389530431868895261032351101791013316741571611854262609261192074085806831250447657809114719379974402005558058405271408838603947960113856546 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
private theorem block_493_528 {n k : ℕ} (h : Matches n k) (lo : 493 ≤ n) (hi : n ≤ 528) : False := by
  interval_cases n
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 41528948116304815542172101361459247003119415195958935260293941887862363726512952854039941380539202636267315691178403517681825612285024403256054412424534074639121228161441725533434203280111446934899577680705649600 41511140175924294188543785581617706784930802319737627431663526349690915758677497944015514527573072391956318879896777268303058520723596389766368737849226435433913255956297914790341579384260474269937513221532840049 1684980449186594114635762564246766242094831194231351316818959304246272285757979422261209510070692402678739809380965701334499913147463825409352600306969929326960194768985525167667349213516533948423 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 207644740581524077710860506807296235015597075979794676301469709439311818632564764270199706902696013181336578455892017588409128061425122016280272062122670373195606140807208627667171016400557234674497888403528248000 207640127043544088727204120959970057242227312657026035708943367868794208163276093416860875264110994812772252488475429859005669892253205406812714142579855175388280561154802577781900841078812568244298701411057374433 224263849134498513720836157618511590359741554489921807413690828880832189084955128265051991759022693069478682930273154922300511116316592955802110313907769532356782509479641180645622885264282123365 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 207644740581524077710860506807296235015597075979794676301469709439311818632564764270199706902696013181336578455892017588409128061425122016280272062122670373195606140807208627667171016400557234674497888403528248000 23990757018991417700040516942209514626322918341957214237485031569864259814868543241040676759554513542420896361277304162431816538555610821788638821258707880658811980563528833345938779013058592842034145114992085 1899133913081247446731223794067660121184868363858369989005033427606854492023656221630054830313343968509300832054581584166592121292241105573179601923974108095910545191453905369251119808841035840582 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 104445304512506611088562834924070006212845329217836722179639263847973844772180076427910452572056094630212298963313684846969791414896836374188976847247703197717389888826025939716587021249480289041272437866974708744000 104437143386390965989169984666344535362142810738975766066628423043126368410018942851715987668735178445012316467725915940817723982180114295956481105059717631357527976277543678832858423175202476149955766660386645915604 940894293999967725886763409024465843454707977560579709131013802486548376351837945993258903047157968455829608571105516656984674419103142221580773023963748238168972500641241683272314392787642850861173 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 53162659996865865044078482976351633162338272571878891589436385298618686989039658901806420359176552166778060172326665587107623830182489714462189215249080927638151453412447203315742793815985467122007670874290126750696000 4839605207573470948887576959374446604748628006338982220332696084350248369244564959787003539144078765320717237203568809727550647502064758396342031168343361011411791171223115364405019039273149757175839880951778817333 188928242480700310986865531441906212673357123406752226590599159071593572803217853149412298657750607852976349473142586293773115796516358958661660324288441385628408457107889760090684560976660279613477 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 106325319993731730088156965952703266324676545143757783178872770597237373978079317803612840718353104333556120344653331174215247660364979428924378430498161855276302906824894406631485587631970934244015341748580253501392000 4153142843399474586974668643156220710801193141145710479737912762996492458876215257308869939113825615774245605824995283600410475042063319938375138136842239281196109454068598199066395110243742015460052468555545121108 1491330436065159243224956347795473368497416229043525670290456042308861886936259942960129528143371570297016659681218722428418196053189206121637675740522653987997133591460211479522386827286864830003293 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 106325319993731730088156965952703266324676545143757783178872770597237373978079317803612840718353104333556120344653331174215247660364979428924378430498161855276302906824894406631485587631970934244015341748580253501392000 2466709152526169371669991547071776281749995632882762677394527928694235162295027043115660535158060658788579830625076475774656983235337042125130120223948883463626568665552633991063480425748258477179761751905562394685 229514529363335370573031585057571335573756568074827506868715724163251408501456085254673220716549374224921257532339746042918589182701772075994720128965649292455803124225830646961960104200770054806589 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 55395491716734231375929779261358401755156480019897805036192713481160671842579324575682290014261967357782738699564385541766144031050154282469601162289542326598953814455769985855003991156256856741131993051010312074225232000 55394594113409269202216578422254097852753017932149515483805001615600250082287630512208719047936517025879902009458111275049078065266729189662862653747256592318656099691156647674393873773826889447276839498646612394684844368 2134375727628521894547034327518271497279233876824830089285160627155634774630465349823075202637242574903933883399911153864762776596878853140088684989724086518460721543999468068076809442586590721671812192 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 28971842167852003009611274553690444117946839050406552033928789150647031373668986753081837677459008928120372339872173638343693328239230689731601407877430636811252844960367702602167087374722336075612032365678393214819796336000 1144072127912931324733105942879545468403412091834151071880862099677217124303230690130732183610963633475725866550271511812762368049661773284910859704699905806599403055710131155230669449996674661544906310649825277605859560 911523438371834834050936759035533839521602980227389978907972256261155329499913836430524849847412270127567542466659507083984454541555823406335455441565475864201323682554937881745076510236107933581459906599 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 28971842167852003009611274553690444117946839050406552033928789150647031373668986753081837677459008928120372339872173638343693328239230689731601407877430636811252844960367702602167087374722336075612032365678393214819796336000 812317195340093886306818137310919926872924721754565258868983724967480270076101599334489388204147436856272229625115634637899690080550698854639647879391148934070646184295366846729799504156826888742918375175524006885967710 289305450828845183147770276382537626478951393822039769609612752304335997347678484003754672251701172823367478694756869620992267583269049005497272826661416088309225878750729732520077626770995965150138443 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
private theorem block_529_564 {n k : ℕ} (h : Matches n k) (lo : 529 ≤ n) (hi : n ≤ 564) : False := by
  interval_cases n
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 28971842167852003009611274553690444117946839050406552033928789150647031373668986753081837677459008928120372339872173638343693328239230689731601407877430636811252844960367702602167087374722336075612032365678393214819796336000 258846553250919053555886766221737310516784996171282689685180590922395046224893150013612563255933125201973574101510931255854414777635975903263535070924640243503632660751132334466256756568221270098176833654875641467691925 1383189780807853769526546686154096665269691269225116652449086750801989182211091666298764955982329342721589966087983859090274681361327853677995306816448798942412681153708369003663406159035366030077661317 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 28971842167852003009611274553690444117946839050406552033928789150647031373668986753081837677459008928120372339872173638343693328239230689731601407877430636811252844960367702602167087374722336075612032365678393214819796336000 1464695629174384489638596894684444309442425079847329859476739491432376165423305010802530054956527715273006674309874080980850830773141298913742343599828580188803238477008300505027642612365789913793523607804991847553189439 2422486174191145670858802472294428249573083430462843176088867461220045397497876335538941946046254318680182940988543941827205930991763613831387037401581092745854169933617172023613580579458698308519753788 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 15673766612807933628199699533546530267809239926269944650355474930500043973154921833417274183505323830113121435870845938343938090577423803144796361661689974514887789123558927107772394269724783816906109509832010729217509817776000 392065772305959377852057315105101371737879725142071709452114828878052425782956694881566961566378730492899555502631396770653791344430905344792133799352640165795146362331763634093175579915950635499752350805049448741335045346 1627022680361271509840267259390571569156626728109815590799859812951250712060952540379354690796670254282148211734009998419340743211368988225828479558153145717571660318978899695329960818721807140830444609637 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 15673766612807933628199699533546530267809239926269944650355474930500043973154921833417274183505323830113121435870845938343938090577423803144796361661689974514887789123558927107772394269724783816906109509832010729217509817776000 2493521745346758709732376305264559500998581442121503308073784024932053581619879890963409713404765503085775254993064809109809714137373196996118728323294096168694249349577920641552515372205032726225550501544557489321691369290 295090972307489188659414965633242149050646471028737685529410355896875147797834385082704474148678629478365490191540833304312456244903920153020275339652791828705995557723285757631791549175917913019313594479 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 15673766612807933628199699533546530267809239926269944650355474930500043973154921833417274183505323830113121435870845938343938090577423803144796361661689974514887789123558927107772394269724783816906109509832010729217509817776000 769902789631350507984667488304545942799692038795018389089812930288071843725351175911553511642090816740035881950005835413061725092423608220018835540473793668267198909545686152053967445167221825237235900392335906275682847970 687078305109720351688406548188349322245233447141477195656601054870842615310031346114352389182122961233374401534403339285376619765924397479849190132018028009047531659129850145960129992248271225050413261880 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 8573550337205939694625235644849952056491654239669659723744444786983524053315742242879248978377412135071877425421352728274134135545850820320203609828944416059643620650586733127951499665539456747847641901878109868881977870323472000 7961695942282627319213879346075177218871072493199942614487110934076566750553983186414646275523297987643817080651356044192156308338081942978435331466725777680111251083671453239184046150906697298954361793049543277751759096909 2339845786107817470700812102059917364596337569860358907945271869722688478048803259634178343271139576234352742626759983075516931396791482602682425968173342590121734374377576959014350174663277684724833513954391 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 8573550337205939694625235644849952056491654239669659723744444786983524053315742242879248978377412135071877425421352728274134135545850820320203609828944416059643620650586733127951499665539456747847641901878109868881977870323472000 106427878989954980579308556217521168225885532830421857975309881562743721979477705886953799193226970398628121515607773063416514398567034923071379243522675680679607359686453904026966013095307446760141252978171403020605063342498 2676522474957764497674686058887360862275684426329157403386635010402891448244709358297640183695113929909123388242864677961600974674904521837422366391295640643405849149420677933118238178777362732435010369641 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 4775467537823708409906256254181423295465851411496000466125655746349822897696868429283741680956218559235035725959693469648692713499038906918353410674722039745221496702376810352268985313705477408551136539346107196967261673770173904000 4775344208528815950188184151020340280112575204286122246790599101618726770498934032074514709593747226886384450109403866485508934189591284805906883713995705261597575967230441878801944156977134428152742710347161739431918786863410660739 888765012579269681916126891580747565782091219326217749288188461948228774477104694567980507603977146802683552625382932564065489895678919599690363107792035524969121411899665637554450883076220365457733058619 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 4775467537823708409906256254181423295465851411496000466125655746349822897696868429283741680956218559235035725959693469648692713499038906918353410674722039745221496702376810352268985313705477408551136539346107196967261673770173904000 4775286913078634713481389228797778835111786910627610645896429264094441707734268748632592508016661583239126485172414196512979020209927257530051045651069665739435513421166564403888055110562329226299489269106632134703378934534616881261 2534861421627716452714663613004607797504806506359997395755127123683825656460957179136011870923811924016352708146491098199729556034724707064144165349457189696328591175059807678539807685476251782828857025676 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 2688588223794747834777222271104141315347274344672248262428744185194950291403336925686746566378351048849325113715307423412213997699958904595032970209868508376559702643438144228327438731616183781014289871651858351892568322332607907952000 2688547408068068398729659190007407999188059000076329433244323392887830843521882786279210502456706346880284706436746062595375274452207657003690531747968222046879100464717437733618963063728210210126132974243206710470501569197674570809103 2690826591158002460546760243852593487542661982581768983450701749723367269525867957131150630100092940841527833587515568138557239946040977315776260487211649878530227564768151873853596949342028362277355345951765 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
private theorem block_565_600 {n k : ℕ} (h : Matches n k) (lo : 565 ≤ n) (hi : n ≤ 600) : False := by
  interval_cases n
  · exact fast_exclusion h (by decide) (by decide) 2688588223794747834777222271104141315347274344672248262428744185194950291403336925686746566378351048849325113715307423412213997699958904595032970209868508376559702643438144228327438731616183781014289871651858351892568322332607907952000 52816162517595288820063882290099631253706714717667131273642229849696324131052861469522056511038459356265944875789832427918193645885291526050300032495935931795808270639158923548626983390616117806036206028160642472229091998971421555 673098233364377056192771165787483726248334580828698094616751391476150242567224351330221488715734174980213455753821183019717940244278331030204343340344016794736613031440379044483278233716924502655484324619370 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1529806699339211517988239472258256408432599102118509261321955441375926715808498710715758796269281746795265989704009923921549764691276616714573760049415181266262470804116304065918312638289608571397130936969907402226871375407253899624688000 1529786898436891664625464234657876024883588686632896402617768015368905876205724195426722145295976785293829986693924777298087663029108326603698048219337708358761304930623261325107457137976260898664558400844823246559248445825782779474097141 403068474657693210730071363317644698176609318291670854537400353773667643584829167011510520371835163670118238262719441683564048617845756426584398830703935917383656258506948839358695182196502877531339073839583263 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 873519625322689776771284738659464409215014087309668788214836557025654154726652763818698272669759877420096880120989666559204915638718948144021616988216068503035870829150409621639356516463366494267761765009817126671543555357541976685696848000 27166935586655490872689697369316957895320525140364842537836740352447819700255344213248060144965615477262786073874029741031027098832182723542515135638032940649846002708465017269844968429711362066174763933362371421678105215559762032439696 676166148609898554805830476676577015629981012437506587730410325663137276425546172471134559433283266591778333044424212646438131786151431678159467706791834928007156733143838626508966917430037459822512424398074441750 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 873519625322689776771284738659464409215014087309668788214836557025654154726652763818698272669759877420096880120989666559204915638718948144021616988216068503035870829150409621639356516463366494267761765009817126671543555357541976685696848000 20422974376789351886083127876478701974090910704369078699204903043314783723978181261146577830325446377265781038813452460531591096940564927948418247072913006985599173793796652653928736429893899521149729542416001698539059638631761409902615 1644009317236824695261183355508597462163768624261940268223209593538444130401139748082885402890773870249741592852327592656702344994393588251196103803457134921225989623985511571892157276401670052828053694231078793349 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 504020823811192001197031294206510964117063128377678890799960693403802447277278644723388903330451449271395899829811037604661236323540833079100473002200671526251697468419786351685908709999362467192498538410664482089480631441301720547647081296000 20952705956808967063505088525133931217753713396587483851394690775525471915713261984074321817574815787581634016040552415790207644504290043907632605155103462510689553422904285357134801931341757272808906094891966925408509803132964634513301807 66553649919542419056512556626315864076203364365548568018621781089384786131045505570409638593762744176011143307702320318009583251010610343992953700069157726135092042167457834621738435645679910897564033599873993474183 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 504020823811192001197031294206510964117063128377678890799960693403802447277278644723388903330451449271395899829811037604661236323540833079100473002200671526251697468419786351685908709999362467192498538410664482089480631441301720547647081296000 11105671186405533312821355675669589939980724363654165836779700843544375031175553161132025345271554698248265997038314703788062510145704841351775269246302921637451896273207617692836911531310464394819537698598275136466951649958263931662168674 626684600949384090278868228549189661242979492453506066774035027795172493493752830547622606613061492841479587495840652440260392148608368070065670719940794730761771546577250191764958490400724881426618676759356271362142 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 504020823811192001197031294206510964117063128377678890799960693403802447277278644723388903330451449271395899829811037604661236323540833079100473002200671526251697468419786351685908709999362467192498538410664482089480631441301720547647081296000 504010421546164536087137981412798955201598828292820464603959786756354414441583168754626318976137310610255931935096858042168908688093991993409563616979076741388731650816051334684066964580978116462015969720123188599886470474813753454606783295140 1774814528577834785841254111563128129448934497785197472817434432853027200793674386227627175493050230778399926572436223701562465649506589490163407388516349646926374743467000723681950660484927408659285974431127684905027 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 295860223577169704702657369699221935936716056357697508899576927028032036551762564452629286254975000722309393200099079073936145721918469017431977652291794185909746413962414588439628412769625768241996642047060050986525130656044109961468836720752000 295828060460489784847419964301024904440709651411654380230631516454992399460298657613762127228473233151475394662073489525101740280384870690567145604234678401000745724049526608427131245266786331769301936262821956125633568968831771146196525105923256 977253497403069414606038105410481342211542383279193233513845598471523923069806681371793883091077291718936090051649274912982450825138151562614724272118311207257911993836897850958174278075741546877482626131048527051232340 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 295860223577169704702657369699221935936716056357697508899576927028032036551762564452629286254975000722309393200099079073936145721918469017431977652291794185909746413962414588439628412769625768241996642047060050986525130656044109961468836720752000 195930997342281144269784367220103569486742338678642714064193934619785450203102433381807422363815115142552826910730435795952270082116022090104260169423177919578227929251841314077784318057201647822455505257638417897213581847845943600932749603790866 1491219235559228324008761917557326020495281869889619813765281226551509907393215117288887809614893588934734348303479404398004600594778062929751091911376178186467585301201036590689224465594323860018132989610017769180423306 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 175445112581261634888675820231638608010472621420114622777449117727622997675195200720409166749200175428329470167658753890844134413097652127337162747809033952244479623479711850944699648772388080567504008733906610235009402479034157207151020175405936000 9234965159765216702798588750309808605560038453355401713949972879555889290203750398993038053672146198903303724207262649989363584910472760553995990432652081008866491755574930395092519330851411410361877753458171160417861132740041506025986372198296 3306850804573320452537892465169282454876855338126586493754159048019755182407905941136317596933983445307182221492958163034653093382001081863297545175683513057355816746758010495328855501119476664516969361214180500786859067476 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 175445112581261634888675820231638608010472621420114622777449117727622997675195200720409166749200175428329470167658753890844134413097652127337162747809033952244479623479711850944699648772388080567504008733906610235009402479034157207151020175405936000 2723689957915697323477226204900129011664736509642877550561776345471101478386632599071192704556076282092235594743336856607459063474764455282580248851609545674337821484968735996289173020029704123724484971779411271468233294597914559467128413767771 1568046761174302869519051768380670561004105527775750666420939841965345661989154508697971823284265233281175182212341341797027224324463029881621131038109905380579645395928380439319068169215376431303631480433172004134219819 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 105091622436175719298316816318751526198273100230648659043692021518846175607441925231525090882770905081569352630427593580615636513445493624274960485937611337394443294464347398715875089614660460259934901231610059530770632084941460167083461085068155664000 105091009542503311979965941986138769902026199745569348567730179757252219781547203710863099939435159767932809227090156119029439934624611393568824321902056679065003714972652117025485302434142460537045057375406262091833468777685842249398706436262911741494 813637610869834960372532642735329695276622270435984422817747744370961745068795250313732092551794948563509978503088514523542778336642249942163671575526383599120444368483457881863559766520461642264671996466363520108777738304 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 63160065084141607298288406607569667245162133238619844085258904932826551540072597064146579620545313954023180930886983741949997544580741668189251252048504413774060419973072786628240928858410936616220875640197645777993149883049817560417160112125961554064000 63150348318532828553066019918863104190410966782250005404517152057684945756421972780139453623995939066386698479583327104764390679377908836360171450753889720987194979098439328188309986623950607076060392347741806900716399219293958403594210332932261146824866 2766367159900576669101511680665058979866403121051618057690705114841154630111224338106543506175302969188964975286148283498138203795020485471027442232479626693227310970312829875266024948773077287712735763564541204166430148405388 (by decide +kernel)

set_option maxHeartbeats 6000000 in
private theorem block_601_636 {n k : ℕ} (h : Matches n k) (lo : 601 ≤ n) (hi : n ≤ 636) : False := by
  interval_cases n
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 38338159506073955630061062810794788017813414875842245359752155294225716784824066417936973829671005570092070825048399131363648509560510192590875509993442179160854674923655181483342243817055438526046071513599970987241841979011239259173216188060458663316848000 1783093492525243485986023924103660665135416196537298462827688185990797390797469165746118221536044568428266327169548580471557647558788846734102780589251650824162874027319518847286865708426318867065085292085519304860548886988452115558815185266954463305324 1783429371617786585156054641124244947429995341782267346712100577839025120483927817380754403561242709581964148826050757933661604928231591046851867537178950622451350946776824655652975214095418713441080632770862447365321763433515 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 23501291777223334801227431503017205054919623318891296405528071195360364389097152714195364957588326414466439415754668667525916536360592748058206687625980055825603915728200626249288795459854983816466241837836782215179249133133889665873181523281061160613227824000 23499960551037624582618764876856975361111761936032207026586347297028856237400114640269407294597320081777506388572239721210156521833726596233410875910356413202297441850860890380424454586651203421204062299839641355232180399046984442064233667706760171753035126747 2529492336157500343437124933094413499240712814281547000512313676049267394599000436352421277783423011044531080561936544140131510151523837903727228156543355605631768703549953976300762426314704669058404800824241747083775758588536984 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 23501291777223334801227431503017205054919623318891296405528071195360364389097152714195364957588326414466439415754668667525916536360592748058206687625980055825603915728200626249288795459854983816466241837836782215179249133133889665873181523281061160613227824000 399440495716345138070301385225097792895906548102482866568953166529226401617357468692363763848424421841623629014840970461744222268632527527715023086171698298285159015042855048834470701944582939634812207480311402725942892886486286219776025161718825908149216 2139893354135513134295919148676050488660060256816493046286871684224622025165927159492051271867131943599874445164028208090172276601736207312959575853806981598543684179147046754733377931170168809162986335527595331348085495144951958 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 14500297026546797572357325237361615518885407587755929882210819927537344828072943224658540178831997397725793119520630567863490502934485725551913526265229694444397616004299786395811186798730525014759671213945294626765596715143609923843752999864414736098361567408000 8018476552341070268072590633259075268605385175638788046584648233978885195411938303241986611898703851639876729340907073725324208928115105768506630879320345265999645369576229010081341781401220441709617853490150105539518178539359031790050842673990731313421016252182 488437327229432938630021279887049104390770010653338500071067132675837860992025702326127408071462746773670204552616525684657960108098046638856210347669681634349569765889927233105370435830961154486716486243547859090582565565829809189 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 8975683859432467697289184321926840006190067296820920597088497535145616448577151856063636370697006389192265940983270321507500621316446664116634472758177180861082124306661567779007124628414194984136236481432137373967904366673894542859283106916072721644885810225552000 3659731368666992140144423090920034490413578173486156704397210590102944902204971539474071808829150397750092606352433039051878846342767493093041897281439627012281726155889023861579019843952310583570801414320206922567284975521702340287521942018041701278921271614 1287851217863871795258535777519516230436174256953788127832597693702925229950408362789898926959818502535061106111438241690777212722239826502996872361244813046432589445275391288854307280169793154683540634367370589971557609742993629156377 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 8975683859432467697289184321926840006190067296820920597088497535145616448577151856063636370697006389192265940983270321507500621316446664116634472758177180861082124306661567779007124628414194984136236481432137373967904366673894542859283106916072721644885810225552000 222169899605968710082209866735347581723287803811674399868110798009273859837741182270009056473857108491872095704600774730192491869642477492277079063398092361254487159718585592521851257162639094452611419889206100110006800115355482697093689716393001363106027675915 2176686410368067063950852852110013702345403831788786429266363281772007137016368010249412942528937330485896309974326295884791053919515674439040653837770662989590218048275190738265651940804140351644778155440036209996227130006421766212700 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 8975683859432467697289184321926840006190067296820920597088497535145616448577151856063636370697006389192265940983270321507500621316446664116634472758177180861082124306661567779007124628414194984136236481432137373967904366673894542859283106916072721644885810225552000 8975115959789479487295491125774457252238859633961097180655861098962849924478881550235735910592902047286957495468526879276150222432195278171648558239073219679228801942580132865391245247700264843235666213242412790506120979305893670710156976386950058403270664236520534 995828165645452518810675779691114339540055171442662361487350037910651276688351585353453784536272716539870235513548275972038988232298210332385391528176009476708022474100507133838415991066066442735881664550593678664127200273353174704207 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 5663656515301887116989475307135836043905932464294000896762841944676883979052182821176154549909811031580319808760443572871232892050677845057596352310409801123342820437503449268553495640529357034989965219783678682973747655371227456544207640464041887357922946252323312000 329891317204786405557890795931687845894779608871069945574032575227852560192994473231382679429628573771942099009014262042403894380642454086966898462860146511559792459281444848110832925498472420702607104038636627706826310405827404882186744182782091826203101669279681 3751893462872207039691447671190902458588050441429323132799590776832231633857133711936081684052061100106743908692257821395066283648818698412849118253963937685175154480663801786189023011907719120760815591698214140136716463536328017073243 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 5663656515301887116989475307135836043905932464294000896762841944676883979052182821176154549909811031580319808760443572871232892050677845057596352310409801123342820437503449268553495640529357034989965219783678682973747655371227456544207640464041887357922946252323312000 5663632608418880823715097933135868258454173067747778273263178062686821778437844974238655903247663169894888666665458468853910462477677514857307686565150023393246428212970366979389750344696417516347004875855563191274465696917710640857555914517178331861400574067203131424 2890407411277374299546791959977779140485258231817858117961498404403134231724907751396843394899739470607517366270633498991369053742403599580816901553578253588515542597719427718415149371031494014412161661531514484810073013948906715815956 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 5663656515301887116989475307135836043905932464294000896762841944676883979052182821176154549909811031580319808760443572871232892050677845057596352310409801123342820437503449268553495640529357034989965219783678682973747655371227456544207640464041887357922946252323312000 5663008045588668272020255878470449790568838771657939192443505646180082717191006360383120521676285457898388280234612136701638155980700724725384076795825087123250689016962656025280180369552718833311116351477737941833269269571163885876052145253817700625613224621176595685 3465641866970809008443129160974556267327801561682295904403120944817838584305670052370236235768019370526690878415602793468073556473696253386342559591560862355908839043130958810320880689556564929127360565574034196124800699499921724693590 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
private theorem block_637_672 {n k : ℕ} (h : Matches n k) (lo : 637 ≤ n) (hi : n ≤ 672) : False := by
  interval_cases n
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 3630403826308509641990253671874070904143702709612454574824981686537882630572449188373915066492188871242984997415444330210460283804484498681919261830972682520062747900439710981142790705579317859428567705881338035786172247092956799644837097537450849796428608547739242992000 158835221894122924025196930752716231679104586490208308040986743702518280165691399129666041339693691425757622313292825087539749741541197796424558401197507766885758069823962648923034169075210053760336791557036084426549486510846715492548389141740947541442746189259423942 2639345304364411295726340742482376582613356712943836778684332282986672916611723661455688111244272457402205009583864205398861752352832482356601227822425491909568951432171380913061535213501807521393460420037915561847945355443791410531214404 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 2334349660316371699799733111015027591364400842280808291612463224443858531458084828124427387754477444209239353338130704325325962486283532652474085357315434860400346899982734160874814423687501383612569034881700357010508754880771222171630253716580896419103595296196333243856000 79914352652635501593438468663833949066786794570228176880258233169015509800984224336783389839298590236857995668718471682009852555223302292837336733563042021841606678362872284876105308393652259345282590379668777146640055581612892783373500657571691043793381748492493623902 542760271503623229435670579634475491781851212232356505140301563324109939588731752821215973957566817463494315722645956446795273742254967017601030716601465936448063304477968324036605722208048997647908298635686852817796603712239048199171503131 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1510324230224692489770427322826722851612767344955682964673263706215176469853380883796504519877146906403377861609770565698485897728625445626150733226183086354679024444288829002086004932125813395197332165568460130985799164407858980745044774154627839983160026156639027608774832000 1510199182822687458989134071588895186507336461030182019271805979085468132934954209315046816141681901873447379302072985120941224481051818478038935256077809180700266214851096651203786517196041763288244120408990358117708855801392499422075102733837351590955638635811575485708680156 2523168223874488693541118435086097918412497519290923997210300509507833208715732993619128003873416106106631245034892641001739081508803079736502405964906018053701890667799823251623362923790540243901989758576067435414186503709655179764949948944538 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 986241722336724195820089041805850022103137076256060975931641200158510234814257717119117451479776929881405743631180179401111291216792415993876428796697555389605402962120605338362161220678156147063857904116204465533726854358331914426514237522971979509003497080285285028529965296000 68708448611832759506399383190577098330647230302624389393354966885417980388903796641584041917685568776083665331606743217940013760459755267207860936333417606444870899082310514360455006680666442649640882863564066226573647232293389960376266823500052406513638285165164349108126269 762687678842903626620726347305029915073379133440998310902562994661058929418879707884317412461788176966609677307473811874721998821350271180727390995029420954849732016026000657719603345165413720478187059636215963690356303204759915609841067931684 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 649933295019901245045438678550055164565967333252744183138951550904458244742595835581498400525172996791846385052947738225332340911866202139964566577023689001749960552037478917980664244426904900915082358812578742786725997022140731607072882527638534496433304575908002833801247130064000 649931532105146444784168651734366733327148744911704149376520498332438512248564825576310789579619574491155960558463723398704004044948139658828083055525583167256852647407149481218236134347482158084597506133323698654837386177285206988788018596750244998479096519471185351645460081601493 282927812902547977980448699314619958891617412984473877632359084418453014093200866102001101652248292962157673539390428164619130289995902524137824297399872011598310441133748422997883085711787254608848173110552706134543095916810079310755540677737627 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 429605908008154722975034966521586463778104407280063905054846975147846899774855847319370442747139350879410460519998454966944677342743559614516578507412658430156723924896773564785219065566184139504869439175114548982025884031635023592275175350769071302142414324675189873142624352972304000 429561084710701481951306709055742323353097783569958259851246285514050116395339871100585464832160997509420143374889213531133499518150065636906489087758732947528689112250690727781477012062416925014975996339209568722270139465347355083961038731290939601076534158194579902517490461940521323 2489549271203091652762168393567525444831954892401597001752605223823022306982201538040939592126805633331153044118137785350487557523386990621374082747007585894056425331149182664228510852611595772286956241475709285341759610490786983692396713537585587239 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 429605908008154722975034966521586463778104407280063905054846975147846899774855847319370442747139350879410460519998454966944677342743559614516578507412658430156723924896773564785219065566184139504869439175114548982025884031635023592275175350769071302142414324675189873142624352972304000 73082959312709670362637514504748070637380503510711101433698641416678954009007299440384057343566362364218650989522205370205038585182943116800537556520566346819011358752476934149669755245929543757309477464804803414534473713286927669043516573943096294686667769578287789634959773624517827 850436297027794096568761574838104577705717484755797177998023335064658977988640131591522629885168224993506979660386136167090571799384145254430872968844991988356281966870636323576257491504833670689531718200110946753884067019493244964156544079195319378 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 429605908008154722975034966521586463778104407280063905054846975147846899774855847319370442747139350879410460519998454966944677342743559614516578507412658430156723924896773564785219065566184139504869439175114548982025884031635023592275175350769071302142414324675189873142624352972304000 429601176877474270553372876238479532240173136318704456593686211354542604030534341951152082380807449309841123026250448574565372753469991427178805185181039275297544250544298035365159876297942423390193415000905273322548752937197094889275236874218655121258973008293041540358151274101558782 2481897364081099370329356336473564426526457211772103628613148240856695718474742588282380568559724263313948499422790102626348726382685636764872053171760815096168245348024872034141721097894428527277755975186642496734426505787162271103100710659599440 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 289124776089488128562198532469027690122664266099483008101912014274500963548477985245936307968824783141843239929958960192753767851666415620569657335488719123495475201455528609100452431126041925886777132564852091464903419953290370877601193011067584986341844840506402784624986189550360592000 289113268900140534500173513304982196828250673491987289307364266455831456196279738905807519664137716929089214149037714548221620649201628498931581785449690784072307257970901353994587704819952398241852442484788555754773123687102668892257218451924729250289773511834144198467623949068933156044 1714065164155121965769099791647865010525207959647552001560501033606242549538151889980880938790603412677954003523709390252749614644518007853732951225218288400301264926135472748982875951431012634904750810805210080633890679374247673125843724874150930438 (by decide +kernel)

set_option maxHeartbeats 6000000 in
private theorem block_673_708 {n k : ℕ} (h : Matches n k) (lo : 673 ≤ n) (hi : n ≤ 708) : False := by
  interval_cases n
  · exact fast_exclusion h (by decide) (by decide) 289124776089488128562198532469027690122664266099483008101912014274500963548477985245936307968824783141843239929958960192753767851666415620569657335488719123495475201455528609100452431126041925886777132564852091464903419953290370877601193011067584986341844840506402784624986189550360592000 5369427648859222524756449333696565635985927500588116368824292526629717275046585812411060210387167753721215742668074203458572980485851177262685715387761898224813809104577199131461812816592939286680900664888246682342908681198329531502798063184382318135111937835688151200272469631220643 156021410985767268730441859390148326207241914727430078631995954419273363263965356510598451380875574276864956713761790280406357493480569309544882336315553235499316325779777705295562925248843478451461083513474090000929815474198832446271923911265392645 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 2544587154363585019475909284259912700769568205941549954304927637629882980190154748149485446433626916431362354623568808656425910862516123876633554209636217005883677248010107288693081846340294989729525543703263256982614999008908554093768099690405815464794576441296850907484503454232723570192000 958423436967008929392162989069335695279841137023628012364020711216553644634119846430058811474708379134378393186620663766742400525900947742007099715178152799708691883960273877504886838185707523930556851819557634989492912919473220554070036881489057148154295527196842536190094960023272174850420 4067411662955155593926384287629723054995998625593137296910011344927330688275507646849901569116926753979074765181718660667560759076876501021887133762458747228638165439653294792880096144513588217568063355441031690181087177801035852775044122724327831442481 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 2544587154363585019475909284259912700769568205941549954304927637629882980190154748149485446433626916431362354623568808656425910862516123876633554209636217005883677248010107288693081846340294989729525543703263256982614999008908554093768099690405815464794576441296850907484503454232723570192000 2544409377645399249823352851007251134819582484073532073716149083601116123660426743758099914758165824542139443093522864992414159008621876955901065136261005845726930076490747884931961488520339482757409156848829656773075882204180896744239707806599684071821255653817023790136020474089194102803655 4568671577686804000496088990151786712210112569073809916814836203519706610829190653549441647422480149759221270114928311107653333287936557069489289988827236802895237214073840062940883113959209418648563607682659756716110601864682913277704207010875199091858 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1737953026430328568302046041149520374625615084658078618790265576501210075469875692986098559914167183922620488207897496312338897119098512607740717525181536215018551560390903278177374901050421477985265946349328804519126044323084542446043612088547171962454695709405749169811915859240950198441136000 1737866806502691292056136029929789633295107432378377158764195448642343486827834200133565709889748940835788007244913955446774011129842640743214958704731110532928322938953397216184624260739762203441081650639199819808587656460897341429432148813298602941574617154830462375688554392445683793004764396 3301013290825498260047508384433766719130541353185976562034901892458945639331369293967642038791791936302635475578809101087127157719691664959977737463293974727590791625196904307728844075813320502319828056358512418976869654826961907162118547978781894114305185 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1737953026430328568302046041149520374625615084658078618790265576501210075469875692986098559914167183922620488207897496312338897119098512607740717525181536215018551560390903278177374901050421477985265946349328804519126044323084542446043612088547171962454695709405749169811915859240950198441136000 384884747976084145708053224197507250222109064834543695446419991082974005809071286002187408960704000026990991552944358679980972925368915824882356274879981493767721980711049565436590206479921205638686573151191393740746033937813664183469072304095279515056572641462263941080801289415670370168134833 906424161880138408688837020178982798868224072324859437668717133085893583220450685328256072909857422863484177393822802973250253464419146045783867430258873400512892049970313408032561427720686398988360720208558129386151854848868697037460681756567647271644311 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1200925541263357040696713814434318578866300023498732325584073513362336162149684103853394104900689524090530757351657169951826177909297072211948835809900441524577819128230114165220566056625841241287818768927386203922716096627251418830216135953186095826056194735199372676340033858735496587122824976000 427821056492128716649470101653342606078563650744077331533880598480518512046902208294152942831060220165683526709565394790143928395281533765121976176032546795288500650045874145210636581140634116177861434241557877763115983940776220986534058414948983299119455893049508750640153605756102572314151089801 1389280111138056290535924524447649843545582816988104762515951030295321168858542470239503696962004315637755225168702045708649632947435636924282179989763087816429016940723218161078095109020451226510747349686405169903088385504151515911935771787600255409356614701 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1200925541263357040696713814434318578866300023498732325584073513362336162149684103853394104900689524090530757351657169951826177909297072211948835809900441524577819128230114165220566056625841241287818768927386203922716096627251418830216135953186095826056194735199372676340033858735496587122824976000 261835303153594448474602080230476200445491361789056413035919813285686103259552003440467158532558132093709479406500660822936047740720679523574087902459082632820253377113917915195169431594881361238629141299234429066726260429109338023559475958487490509678419152738011556977733597475128000161338909986 2106431113696997329543234124206710540314903795217884641211064263299317938251829412917323150273921703824561980348915127054610229079898283029596250181720658638989418716459984782334866678769317142671374135192730934636566714814168212835575571585562730178967617 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1200925541263357040696713814434318578866300023498732325584073513362336162149684103853394104900689524090530757351657169951826177909297072211948835809900441524577819128230114165220566056625841241287818768927386203922716096627251418830216135953186095826056194735199372676340033858735496587122824976000 54793993359259141253778093603863090670432969748577929365374284111054695040880972511193702503747129881012293064950936153272151089554317959299154702831120512462579748172485706346434647620521162336360501807859311866767033695245819929736123987723577051476935167774545734991932513474661276872577960 3456154668886478351270936699051642024566237047001822371995742241251044701169171597465737976520277440903570245908616332423715624158345804664404025017715736936297124500132541506271568463537688718353393460382012162921621833649311883746570649932871968367970423 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1200925541263357040696713814434318578866300023498732325584073513362336162149684103853394104900689524090530757351657169951826177909297072211948835809900441524577819128230114165220566056625841241287818768927386203922716096627251418830216135953186095826056194735199372676340033858735496587122824976000 11014006847877855560750010827958479085095688252838155344394903996342900558927239281101336748918189443115522229903953201309379814362271821287036192664920148080930792342687965014840156030297720762579941381958107795983932534550367852490753873013180511312845233238139318290962678369440662430985395 1360972783846521461848269567230535828287445252319077697932832530045178668766617743828275887060744245474856910679146242585046061234262420361983886296417189360205260131854989386216353921699394483889860583310379734993951024617808277798774745554594743800933546 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 841848804425613285528396383918457323785276316472611360234435532866997649666928556801229267535383356387462060903511676136230150714417247620576133902740209508729051208889310029819616805694714710142760957018097728949823983735703244599981511303183453174065392509374760246114363734973583107573100308176000 27772451614847806886895085190814788919529872654998994060913983999246917557131799587827541015766884676650694028817027922277720510319583369937083284287205863371200298197758347473025736370520476452579340829139931441246363281815215786068761662712441560551425066817286958334460974278112531610302160848 627494598130280879772681717796136514591270523309037622670202124891986431542231304838676460385535007277673909294360701741652431426297014555278800139220581136990012994907536291376611033481115081877337201319345968527203320152082203159796292779936593272699390037 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 841848804425613285528396383918457323785276316472611360234435532866997649666928556801229267535383356387462060903511676136230150714417247620576133902740209508729051208889310029819616805694714710142760957018097728949823983735703244599981511303183453174065392509374760246114363734973583107573100308176000 11454221123011376555987898278404085142780698678777956674707931468706405667783034013097099618156295573175677430572701251851599480058073480370799763095221802854684358501609446923398402791932976883135730926353814380846786760369249469804044240052069752489306316900731304459559546706491397791458628599 4110492967863153103023056835249382843616725335229494290035225325892980167714392823965743013594922618569833565351177601180959322768898361288817498316612061839390922414654175803234139635803434286487473335332934286288776378270060524009712124422651872222162107450 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 596870802337759819439633036198186242563760908379081454406214792802701333613852346772071550682586799678710601180589778380587176856521828562988478937042808541688897307102520811142108315237552729491217518525831289825425204468613600421386891513957068300412363289146705014495083888096270423269328118496784000 596851818020530649413501675964494267211225800141149554287350234124387884368955718817964858952921287406418593885623971960296590007073978000426623885225331065869809717979335605392731597683432624945833485831091878383642232435485958197975356384097453086120922568558248986610881023094334323981737057328405371 1356759149274080543700908845033348922677037492325850766001489703936667269094532743415131599626100018586516414403482016879499950482698924261770750159925494064923072044697653804035692524274287697274529198995344591278165243663424547551616607612014024757297151049874 (by decide +kernel)

set_option maxHeartbeats 6000000 in
private theorem block_709_744 {n k : ℕ} (h : Matches n k) (lo : 709 ≤ n) (hi : n ≤ 744) : False := by
  interval_cases n
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 596870802337759819439633036198186242563760908379081454406214792802701333613852346772071550682586799678710601180589778380587176856521828562988478937042808541688897307102520811142108315237552729491217518525831289825425204468613600421386891513957068300412363289146705014495083888096270423269328118496784000 4730685921997803355202661952135345913546652660191293809445401441536718022659541440294948811165807068077923321712274224025775972120207199138314071229115846081270859310718671333799233934670820536134297292946396882159471520355040924241308547944147227497612301181597816899560718886314006233890670011024 4522145922719970606276379200574137767201974602968063580641513757077844885935447956302865704050061065137569057547185111993202779907740084524234475470879391053513392083733768839671189796371465093449258504992550421893125354028355548571999306652086400452978165841 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 596870802337759819439633036198186242563760908379081454406214792802701333613852346772071550682586799678710601180589778380587176856521828562988478937042808541688897307102520811142108315237552729491217518525831289825425204468613600421386891513957068300412363289146705014495083888096270423269328118496784000 596851793230054095986676076538630011204806736720697557033646349494907715878353922589276730147915739520767334940064541260687170161329913520062091631593403267561909852766624058066026702034568357670294579118368660856338935789121199922963817387160713760775618521974744291949896796543599047919509487662621886 1017903850937364574917432912651179874232169916037892506896273692695368580197898743519619358215087723268097371685537909848613153845369312466450728262670558114783791153415703271013330731722336664636274295463362323347547929407646034881665293413149094383527816338 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 429150106880849310177096153026495908403344093124559565718068436025142258868359837329119444940779908968992922248844050655642180159839194736788716355733779341474317163806712463211175878655800412504185395820072697384480722012933178702977174998535132107996489204896480905421965315541218434330646917199187696000 429140950778180279417905149962197620594507886853107681914587857961859002868269769742827988675018026292260922619761839838637341304592969521972234814019480688116898122494657478148444114818030343941280640394907291030560571430837994829984386548464110517148026673237573778134393963967162993943069955829393468925 4217140550451196803765985814376314000856228250194300108823205623480250798721347863921203186570020199336422787074495905917490985896441566874578914525324486352030057396915193541262930394901153372494049662821930068399763705744193622068994146751709850969683700747313 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 429150106880849310177096153026495908403344093124559565718068436025142258868359837329119444940779908968992922248844050655642180159839194736788716355733779341474317163806712463211175878655800412504185395820072697384480722012933178702977174998535132107996489204896480905421965315541218434330646917199187696000 156479337179211147107980544359845710370929019763594991406947507691360049134908414314668130436497874252964273252416666115676817690221439248724917325181397354613227842748562896558087383473531689490691974130926745635786094625581855068858101843078623937919598784197603842914917717272724465247683194122570060401 102127429799536830652586379441708305993443502649859116574530779014915830438029195534591951205037925751836156345552467678459098015240531835045234313400503286987405419892045998019840343905956495021637253440366239414999790788860152707025913950931824799016067182742 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 311992127702377448498748903250262525409231155701554804277035752990278422197297601738269836471946993820457854474909624826651864976203094573645396790618457581251828578087479960754524863782766899890542782761192850998517484903402420917064406223935041042513447651959741618241768784398465801758380308803809454992000 32605526396826215596117538646335399620772936488608275562161430812665998698812452684266124397500572610154082012734782426273603634957924278927684689104520342277475500943326532306648960948253644724739207542473678270478634453463607528545499027015102301066679500714107916332640533099125774547442252667870302228 3722252529131969105767627159917670637211358277187241879849722806028147738708561730815429426063703913417599029365112582748276610341002961266519949201151917924149380846676819206487839641406069918042235322171757222198083077167129090143480599290959502242338903719015 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 228690229605842669749582946082442431124966437129239671535067206941874083470619142074151790133937146470395607330108754997935817027556868322482075847523329407057590347738122811233066725152768137619767859763954359781913316434193974532208209762144385084162357128886490606171216518964075432688892766353192330509136000 13429660180968958027954863586593111445270424032684906839262753733523286104097786504260788290574946834888269268612399897639198291248539179778138033400707674681047522545950007712973296650221948169815282771128985750119015186941765040616081340468258382056004091797989614035651875942861589810162334097081576143114 44215177253740488329570855559090383270889685055992594649178317077114211774416464972399863759442794577386056390248866008893891342993678520071170944868203957542835288178600246223501994554082431816724962316358449360615346155252149999232845262945541871456639041771676 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 228690229605842669749582946082442431124966437129239671535067206941874083470619142074151790133937146470395607330108754997935817027556868322482075847523329407057590347738122811233066725152768137619767859763954359781913316434193974532208209762144385084162357128886490606171216518964075432688892766353192330509136000 4988933019645583492679952870505486620806320325673186316943454840102804436708247447343382588314851334546173289144103749472855144830076652183858415329195948482543631315983039247833121957128114164400164407248766201358879653338530025256007986473854459948328382812054400578080935806031655661305991859054445155374 3097631328464081673882985526765528509507158210720321256485136909081304707442521914659068040856277772712696303055514184546799038048321635775035672448660416221733912117736531731856532855777784812245823457040487771799672338064356079683680430744205243068464723990168582 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 169002079678717732944941797154924956601350197038508117264414665930044947684787545992798172908979551241622353816950369943474568783364525690314254051319740431815559266978472757501236309887895653701008448365562271878833940844869347179301867014224700577195981918247116557960529007514451744757091754335009132246251504000 168998694248258212627779345920683903750719693419089665259392504019358583920604953454875899256622589556812086730286368847734129805478501762742998997007652987901218557940591994368676686188206806842428670113664055211368292957584301518263963624947082040218734392209315252732512743542399007156818841734820143346635993206 3922651606160647495292701515945870013204048933532090538193499453210877927692772126077129200079359397872443505324525102085176093384798159910674099095036111949990761141167992363795428317635063300091410681564116688390008032103161918138101340840181327471459436825673909263 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 125568545201287275578091755286109242754803196399611531127460096786023396129797146672649042471371806572525408885994124868001604606039842587903490760130567140838960535365005258823418578246706470699849277135612768005973618047737924954221287191568952528856614565257607602564673052583237646354519173470911785258964867472000 125565085523251282668966659328323725404165073996108172661038357369786924298755229749039974171043322567518260585860446688216681963138906856481470082752525436148590359006717041528247427613280079104553840225037509013060684278075553187769108215289678403496230416631647471721300157402025604788690672279159597346067284425288 1048351058031895486269728533366806823131617344643024842047545597555722383433470441655384539256910253637240588541073463621086953406423442570821727096431830467548700474369904058928331439002602878913954170210238633664691015638136214176089156891005246365146352202096933256272 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
private theorem block_745_780 {n k : ℕ} (h : Matches n k) (lo : 745 ≤ n) (hi : n ≤ 780) : False := by
  interval_cases n
  · exact fast_exclusion h (by decide) (by decide) 125568545201287275578091755286109242754803196399611531127460096786023396129797146672649042471371806572525408885994124868001604606039842587903490760130567140838960535365005258823418578246706470699849277135612768005973618047737924954221287191568952528856614565257607602564673052583237646354519173470911785258964867472000 2244739109380161877476757481711202773666130889081477541027876592083736617648781754653915575638293994461980409752063123038122056957011020829833235111844885311347022292310903475996960698654237161034135455140726700779241839796736265636209471257043568370174802566365968808213600037787568443847132087088372298881717611 1697825001653260733169364595935559108430426132878159656259831118710235653635651556256043615881336793228699674806543312752128949847166220884737458184129059650042023120306703933636380953533880856970398950613692500347722986915525791481143347575880046471279385594358006823968 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 94301977446166743959146908219868041308857200496108259876722532686303570493477657151159430896000226735966582073381587775869205059135921783515521560858055922770059362059118949376387352263276559495586807128845188772486187153851181640620186680868283349171317538508463309526069462490011472412243899276654750729482615471472000 43245121671486068137077799503291966755554582547020535172662322868864983962811827060704991876797343503870438025654051361941558860037635705229095201242726492689374564964893457332094987559649715147923084006854193056335252182390394342140034260712595957642648922682337438440631065857678564116310967501963988754942982586012906 4251723674591183106632594273503706704894849084025574010223458037788141857002750012101704950318001172485750853615294539491112633910004626995711708277292733867126585757235196457870289965233766378331673251870928740788643498856433147262801175029372824401250631118749211357800636 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 94301977446166743959146908219868041308857200496108259876722532686303570493477657151159430896000226735966582073381587775869205059135921783515521560858055922770059362059118949376387352263276559495586807128845188772486187153851181640620186680868283349171317538508463309526069462490011472412243899276654750729482615471472000 51757543329113189426808190982593284469707063296932817908315516928291512594639697554034517983184935416077585527430524750217972633562802667647226728772401654333771276277178131051223747707269793956415061650085527803503793174579372174676180155486395405464613041703411231664699157961850612883394354335140439393407910860536529 2735776668647258560601686445921153919382188154022260513999160206710838764741102705720975194059991786260991500310332948526065996778971403353903480294178319081286005787812234301662867300129690952635359786842931598156855511705733451296310962537566016774261809979724646527847466 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 71386596926748225177074209522440107270804900775553952726678957243531802863562586463427689188272171639126702629549861946332988229765892790121249821569548333536934937078753044677925225663300355538159212996535807900772043675465344501949481317417290495322687376650906725311234583104938684616068631752427646302218339911904304000 49756689152853986447796321258967615653727859190045756565327124590574192389226848913908843342216223221120737157399182701477669961525410539770500524576171742744309703657252356786155312845618523847201191569077420156226268112212570130879792055441670448342666105681918594855239378335709152837583190542210748046379218301741244595 5086763344290489542323474638265987547140714523166996674640946899279913307652654958121923091063928710217726565172969037898102012548933427833063198868002990097067077572661152463377263375262941347993858889933927591648627332316282315383538799859666119319495208616424059137660437544 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 71386596926748225177074209522440107270804900775553952726678957243531802863562586463427689188272171639126702629549861946332988229765892790121249821569548333536934937078753044677925225663300355538159212996535807900772043675465344501949481317417290495322687376650906725311234583104938684616068631752427646302218339911904304000 28759011816506859592817383527091710062627445289076888837796289329427438210953261543426919780079127167807544622340100212400158322448862897905591351429098363259513037390929583632097701977532454144151058043560236502332456105456347938791498454110360757925962628230082747228088509364589236100243498176237690969727342254738532250 2304544503081704554927437359239539250125391885457664497219794965465802058892462808549335174793505996305736865217916499782636045036202435542175914655879707627414094713742776764790536722325029022318853899614694493622127550162125246386692653264284422229798434313735343060437629116 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 54325200261255399359753473446576921633082529490196558025002686462327701979171128298668471472275122617375420701087444941159404042851844413282271114214426281821607487116931066999901096729771570564539161090363749812487525237029127165983555282554558066940565093631340017961849517742858338992828228763597438835988156672959175344000 51975231441242638415635487580459174519724092925236387218229644151711366937675153160125560069802149229673557394201488985619087234099302022104085684401037740525736279577462739018996783161871100970309835453246333378084295847068631205590473082899392103232684912969898976036554216059379980836621522352100277356019175869734262143307 2491909304678808840270477054136989024750676353188204758917059440412300516311052034783209834642486649834620076890473108790843562692560333083962770302521514220883932875546764199975101221608302720655435753755724511826779028293927042993964497836378546150694164725551081409452416593951 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 54325200261255399359753473446576921633082529490196558025002686462327701979171128298668471472275122617375420701087444941159404042851844413282271114214426281821607487116931066999901096729771570564539161090363749812487525237029127165983555282554558066940565093631340017961849517742858338992828228763597438835988156672959175344000 32355781314562549664131521362968817698066311533979985474685854549751881801227521106100435835584046585876384067325484758148553461336910723594631023213474891772535854976235517638993533207536970230766063610570750777405468242278351133142653268393183025777595121025044896206860792493553129920363936745501616298954394890098958220729 2948856636794565916629306625319297604544919059275664734090503069007423499890620132354394816343863261389487078368187502456794504269230234008727693608588725592739394358794249201059762005099809996542689871840875503709700442278582859582146920717868056305979227652797244747413528765 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 41776079000905402107650421080417652735840465177961153121227065889530002821982597661676054562179569292761698519136245159751581708953068353814066486830893810720816157592919990522923943385194337764130614878489723605802906907275398790641354012284455153477294557002500473812662279144258062685484907919206430464874892481505605839536000 1072364143744014833886048600838295008611956233279063816112199963525670076416449020982985041159379087570560795278585891538439577774657660600611686239636395590537011037988942041601348247289697445691989703636639935963899316851382953189106840456092841737434453732369760757500841707265884790905601936985036032099288813392470482553 5559059339404332733203795844098988178877625287647395610373326185451780813965689441860459208026291095490293194077660052073184766571752748178703588826833412527047580248945284969832085085175648299457737009583940322481449908048126842523878653166199001955545530742851743160282192680038 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 41776079000905402107650421080417652735840465177961153121227065889530002821982597661676054562179569292761698519136245159751581708953068353814066486830893810720816157592919990522923943385194337764130614878489723605802906907275398790641354012284455153477294557002500473812662279144258062685484907919206430464874892481505605839536000 41775085356414923998495319826243067702465061192835245930437806426556827013538119422121062249914119715833425098769834297176842582742486652776303168063749115250813786016053136264201641556927841606821156924686627424548987291845868688672798758601819900127756177993367390399503429173618138927120128382834686002110033786717771591632275 316685593329509767896654394189267850279006690620832490116861438316786565521778796655218730646177705833777835962711473316338706567507957110604303959856015592986183831665713452447416064272273408213470703673662850363370122660920256249357578746932136404780071820622036772052705308709 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 32292909067699875829213775495162845564804679582563971362708521932606692181392547992475590176564807063304792955292317508487972661020721837498273394320280915687190889819327152674220208236755223091672965301072556347285647039323883265165766651495883833637948692562932866257187941778511482455879833821546570749348291888203833313961328000 32292279223156182235581264577819295818495395700520309479656968823234913775750465322945466624738077372257130786805192012503145140320917642954013042677096475962195848132134192612614571221712498580059969050523867107923330538669265299967869563658154243455849980332891583834070913252806627686843362757759134731080505464307407622845878465 653595611004116372322113836911682493904662565474144767213673134572117551898210040095273099881192498567032231463766150912140028445878834430220474788833928941900700791041711763129094922130702428389667603386984905938820089534719709855688471445255394285108734598385141517076539657376 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 32292909067699875829213775495162845564804679582563971362708521932606692181392547992475590176564807063304792955292317508487972661020721837498273394320280915687190889819327152674220208236755223091672965301072556347285647039323883265165766651495883833637948692562932866257187941778511482455879833821546570749348291888203833313961328000 32289518032071923646867226066730878461967179982874677719608616770720568853903581220675166819921134043667009108847584516664540280464769758810819265200521259429869816305769194650935319539856833833932840233773404363137615679160855325423579538171108629930568930992976615602842150614436210968479448072747027837496722223124733317851682636 613397505940127821449408023805560016144236026492005633519149251633994481605875934192871785890281842571078910077121568123737655231721299668963781926248891214706573488588976829100984658624910631939033100485337872111194194774450634009244979139817154178374371867548528193871007531061 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
private theorem block_781_816 {n k : ℕ} (h : Matches n k) (lo : 781 ≤ n) (hi : n ≤ 816) : False := by
  interval_cases n
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 25414519436279802277591241314693159459501282831477845462451606760961466746755935270078289468956503158820872055815053879180034484223308086111141161330061080645819230287810469154611303882326360573146623691944101845313804219947896129685458354727260577073065621047028165744406910179688536692777429217557151179737105716016416818087565136000 25414360825670310522128080600698859847172498828238521402879058207422470033760732336674802811722184943522588318891923117486470688698414629631687675374359081124648705940642593738380352807588891828754778075113556755947698754233319669230061311664784136030984644406233919492775458496980886388802729350396555188616108415279280195985794272965 6075938368243476455959879272714209170324431624379257996418671367707713314132029498238081700294657864598756652865597319519876794448164303272748869009803575367037133944612487455211389767753961169284032304645314026238588841377434464475634129015516662637304319649146341457062795299385512 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 25414519436279802277591241314693159459501282831477845462451606760961466746755935270078289468956503158820872055815053879180034484223308086111141161330061080645819230287810469154611303882326360573146623691944101845313804219947896129685458354727260577073065621047028165744406910179688536692777429217557151179737105716016416818087565136000 25413354060728359305769751127196279177935980603978659414376922793478973542140188232299542450875572965800914307065439874523766697746292418689311679885001281597231999654727961807826646130952011836979536344475752652146518143587825627257286342900172342125807328431110779259082572451479390547142708288908034458836715570408891542086464587906 1166686137684989858205039531059946001047526160073707146326948903914073047999397648640107086379350832503598935124970451900233358817518454445674600913135143634451848762992711895741475592776157511061678254087142029270744819457029067781989385106988587207302735594457882297660554247308 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 25414519436279802277591241314693159459501282831477845462451606760961466746755935270078289468956503158820872055815053879180034484223308086111141161330061080645819230287810469154611303882326360573146623691944101845313804219947896129685458354727260577073065621047028165744406910179688536692777429217557151179737105716016416818087565136000 53857742161620642664937120809849696415637067745899740051970693706862284968339326184291083087241479103872214828100201904040598283664133706633521974230301463595156933660220694260584659156930486171517632067678454048552989389374031719234242997355815111275226785136080000647879400435109533911932367079241519591657505699267934660762916 4065119512241527249766496536334415816200188874319967345319201349270995328920958783806061805300586373802750163254873045096498066151611320462233426675256569938597933246184215429850691372140920647609352828275824634321424689314788086209603946663977428475491201429342072210639676405851 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 20255371990715002415240219327810448089222522416687842833573930588486288997164480410252396706758333017580235028484597941706487483925976544630579505580058681274717926539384943916225209194214109376797859082479449170715101963298473215359310308717626679927233299974481448098292307413211763744143611086393049490250473255665084204015789413392000 11486160996254474390398265256821748144116902265898160063134944886502579464100550680041501436719950310891208480864856694716485610508903966210371712589419187438572288027993706253204449022482813440561746290522661216742680000586999389082265272201582693022375419138398285852501053258605483576432913579072991920999435305738845061912724365563579 1134877723246937014606605868839889357333205154659815083288880291464005105353943059040071691078790298753191328305102025198907977314688313423052463897125549721534527646339595700657542445273473506668891988081208869948662567785670510980683006694030756706289458325588077084628781022339 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 20255371990715002415240219327810448089222522416687842833573930588486288997164480410252396706758333017580235028484597941706487483925976544630579505580058681274717926539384943916225209194214109376797859082479449170715101963298473215359310308717626679927233299974481448098292307413211763744143611086393049490250473255665084204015789413392000 796643122061306033941270163122301368831784934637888200485812232070699463058990651781418135463701162540034835766698203023416437287396073028660739904854010541658630347413108178174247125144622584796188650555691622588660507903872898901560779534097224321764413657129998432920286558815382225594524115802444668265446920251063587703187872160 2506216933499221569902899873137014799625153980933333245477160506982939172017691568470714954249984373692531025533839185585399837480414231019142256946495269158588500651648532004073920561190137526665229299372188219301764125114203850588872341162593142748003291966187002034368042609675 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 20255371990715002415240219327810448089222522416687842833573930588486288997164480410252396706758333017580235028484597941706487483925976544630579505580058681274717926539384943916225209194214109376797859082479449170715101963298473215359310308717626679927233299974481448098292307413211763744143611086393049490250473255665084204015789413392000 1630342022859959920906167535736949004747210619538017301820444685944135721244935634620110872040584302444971000971644076950449629617352979881762132615187555783538696705692570636957290333868166761391297939944365025514235836101664566501686481707707262844954930891236969786361564531092120960701161921864140223951246586786324803514443511364 2946189242319883102660317141951291579133032264198708042175056016858126747341646209173512628905072256461600404473570175086097030612077458348334802159550000959198410375766370597532475908309469548183463908458634055754249670239688365314922747218796451809475338946598841377976503787714 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 16386595940488436953929337436198652504181020635100464852361309846085407798706064651894188935767491411222410138044039734840548374496115024606138820014267473151246802570362419628226194238119214485829467997725874379108517488308464831225682039752559984061131739679355491511518476697288316869012181368891977037612632863833053121048773635434128000 1357707339685690285895440516864814983582845563885687874253761944595300575022975327947454247651151289358146639411306843939402820662853960643830459180735553266483123183228571298065302544952642302688523358105740776469127710721479711473819911650859513115620435008676419254883022777984322316976291782408996408981625086983568205492166209306909 3972227972486313976596922264184854356165728361225221468962355946550876925207836085921814873682827297400678510848663792072360972956025242486982041872153884748756172565739131562586004078482164615377405886339595478330541620322325015988305924406067860195036502447198863747796962048558185 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 13289529307736122369636692660757107180890807735066476995265022285175265724750618432686187226907435534501374621953716224955684731716349284955578583031570920725661156884563922318491443527114682948007698546155684121457007683018164978124028134239326147073577840879957303615841484601500824980768879090171393377503845252568606081170555418337077808000 11957245128652913458939039307352298109543704306467972116551160116197636552652197688969831089695184555579710178553179404492481914378612848498745812537233028455947183648762819444706231967562436896256155783282373764742073255531782299731230528584080801830827690763871312955459980026707451671588021550036102001351706838355311829971215293182030933807 5052846793826477664151146675718589396880631630614553066333853905078058443522535359458502342866663180905432047643364847040756620275356810437191585862746710835167320256804998019514344355819074281497384952324011453223510803619905287536238671694419642182677218670414176093316420470795470897 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 13289529307736122369636692660757107180890807735066476995265022285175265724750618432686187226907435534501374621953716224955684731716349284955578583031570920725661156884563922318491443527114682948007698546155684121457007683018164978124028134239326147073577840879957303615841484601500824980768879090171393377503845252568606081170555418337077808000 11799297966150097392436070196378460918527294495041469055575189749964569489716190334643580032632746456451951705116927158690770817813425467886580779404915974283456650974402536550046964831009888718688443690193999635094042906025347736975919246960011260696322052889732392681397715630505135170316716937896085327177734703762250787066846710323814248425 4047411886912771252822401735168319630451330203231254035026058805276409556893596677613902834548903612450841680014876429327091312453260957717040752806811045272542895589931340217631529057131920432053596720349898321458159749023364413586274848216523961355283621904664791870129363779110103055 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
private theorem block_817_852 {n k : ℕ} (h : Matches n k) (lo : 817 ≤ n) (hi : n ≤ 852) : False := by
  interval_cases n
  · exact fast_exclusion h (by decide) (by decide) 13289529307736122369636692660757107180890807735066476995265022285175265724750618432686187226907435534501374621953716224955684731716349284955578583031570920725661156884563922318491443527114682948007698546155684121457007683018164978124028134239326147073577840879957303615841484601500824980768879090171393377503845252568606081170555418337077808000 13289271955850138389374392780382333121955375292185902275159962571750986802935255188359423117215192689317517861693513192999355676120564132574425441524206109562455516688762538830444106251065005423800220375641092517070942143627749510811324859123224239427750545699850497348902813582322482953540671244149062710805648189341217578854689218976243319153 2802248911166056665394367405066140877671661464113691835084321396094594117780800772702165702775122495447901603159412332281482831958650788773368326034820419231254659000783202077994600336471760067380925854166503348349697492896565704072857150278596646851424752939960282412328715183122820208 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 10910703561651356465471724674481584995511353150489577613112583296128893160020257733235359713291004573825628564624001020688617164739122762948530016668919725915767809802226980223481475135761154700314320506393816663716203307757913447039827098210486766747407407362444946268605858857832177309211249733030713962930656952358825592641025998454740880368000 1088654030622830883739110352474985186885340212303762375343349652598960055932130390829687049684156992859878624758879868755902477519386896478675306731476598962412137878634771811128562782180108854027214384351125504941092928425857805839600903183150535795831044486475753030577442562847102552177022901356935756087560832067661297985732879557389178646 6056417348481407847445856642983743315108781384951693276443705371060015442844711073374243769641046551771877921639892508013693272322791652351215678849097349528096414842806976527480585004055925087396424615973390578013515427971554116874346390590801946380076555936772567672886963250397775451189 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 8979509031239066371083229407098344451305843642852922375591656052714079070696672114452701044038496764258492308685552840026731926580298033906640203718520934428676907467232804723925254036731430318358685776762111114238435322284762766913777701827230609033116296259292190779062621839995881925480858530284277591491930671791313462743564396728251744542864000 8045278271750387246887467135483185799212638336609193654230152349219428075167945448328961385335098314262973051445377675408477806332084141173559643053360320368024781913700584363363978393329591048229290996684225963637063748243684831708504994132568074184112278740281038593394650173338951038867570192053046113820750684726883881610793291796132694284599754 2750154412417330364464718039234598864339728664233474118020119982306298752702327505700909201172279466563063636620069504372370924486459491016482697096584918271009511794751458808786848410863717360849941882696201169383473247948191623741610328127635253356837146573036168900104628677249218332598372 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 7426053968834707888885830719670330861229932692639366804614299555594543391466147838652383763419836824041773139282952198702107303281906474040791448475216812772515802475401529506686185088376892873282633137382265891475186011529498808237694159411119713670387177006434641774284788261676594352372670004545097568163826665571416233688927756094264192736948528000 5844556495433152177682739404806065383417232133682785754522585489564814759856115889820839316754007370222530044652181399553009028776782106875600264169471944860013664078527768975063989998957248158344477505758660995301437175017052700795723667319185540686908472495910860770919638865133709685376433475115255682883289113620406376066258303149320081827301744492 1917505318613437630054945882002959089547913877439759460941630116433898099633659715376474971602116848317927037551859025242156578673684419665984168549325947858907541703630494008981257570964456832284811131227968930257968505323670541628741671971508671833344014449610644873882079993256086826726351020 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 6156198740163972839886353666606704283959614202198035081025254331587876471525436558242826139875044727130629932465567372724046954420700466979816110785954737788415600252107867961042847438264444191951302870889898424032929203557954512029048458151818242632750969738334318030882089468929896718116943433767885884007812305758704057728121109802145015778930329712000 6156082588222453833607185059011369439926278447018137108918100630208805693323071200537599145078199171725979403703907911013627302635116136586652470556159195183281436499106933429361518173204078724641725898205824694853876750378784483386906627789626776467797304624178979810151332938081065380714188469154491035349838975243887271642450814759253422948674295697677 8400100501541900062591549030593630527243805027879826583057953647343837296509321877130845155710406290105496304645729682036194801794677026953924226686103092089774015654441118664671379779144879350631517064253216345090125353362206356728123332401086795488557736868511539076705822308611100614154251184205 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 6156198740163972839886353666606704283959614202198035081025254331587876471525436558242826139875044727130629932465567372724046954420700466979816110785954737788415600252107867961042847438264444191951302870889898424032929203557954512029048458151818242632750969738334318030882089468929896718116943433767885884007812305758704057728121109802145015778930329712000 4743478972201921640712207738096226774982486611620002210751421372513849408004405993519639519918411989562696061913436931536250091265107308276976082974024759169446156393322601662751153954847171208128811969882925321038704650028751622220014895822475494166355360895434969407112776027264067002888476855955837493023602028946782860470654773939241382032257277054854 5492277871824964265296284044431308913065730979688871523500047414320402422363959430534632333740558407136219504047484145146085471389503965890467142742838005627472227311115289246366958939944939638991757096620392943369086325710828046081472196519891239656709430072781657993092964032532192766554449961119 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 6156198740163972839886353666606704283959614202198035081025254331587876471525436558242826139875044727130629932465567372724046954420700466979816110785954737788415600252107867961042847438264444191951302870889898424032929203557954512029048458151818242632750969738334318030882089468929896718116943433767885884007812305758704057728121109802145015778930329712000 5003975953105567017969652098857190265420379541363094352899113808379751518701688917400918496877727444986095182946448184605261053282441610086493574285896427017169850712856836513470532806385611164589017510778674539437063255258380282706909101380152032100590018332967359919686697825276015593441716697772296141946019425049560603471911959937384721488063470220357 2487870389008645213597149464939300148592389897263813747067725671546042916093638914504813398772756914475399992915156555267275821379512561390305279662726979121206941958984072153210177256263999743080713484994853711930877418858891254436516928807523364813217867380080507730014884077497837801716666529844 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 5165050742997573212664650726283024894242116315644151432980188384202228359609841272365731131355162526062598513338611025715475394758967691796065716949416025004480688611518501219314949000703868677047143108676624777763627601785123835592371656389375505568878063610462492827910073064432183346500115540931256256682554524531552704433893611123999668238522546628368000 2313723254166150552184872516682656042667029187437072015977758757798653561970583719889580043256570381020396117253544362457661562522039632467789863618285678585290203763960891626607643793664994968698903343845810171288840880404627822219857339502881853446486358630702388880509562710956514452099910566841375150964748262883594380807653317323604688205206060991225226 2032168729926628200727247985981017689221126867293186224473217151759522460505823305393712325739132910086276444669724219654219638803091130373335355673925278785646235313358100318069937556299849600127167590839296349158472465211769113603355781456783777282023068795418829694822893125723103758099382969454621 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 5165050742997573212664650726283024894242116315644151432980188384202228359609841272365731131355162526062598513338611025715475394758967691796065716949416025004480688611518501219314949000703868677047143108676624777763627601785123835592371656389375505568878063610462492827910073064432183346500115540931256256682554524531552704433893611123999668238522546628368000 2628773924226887081193269788680683913609895257048872672184433293318737129697584997657840594977584950521420937013306782320428625182282952945279056732601036942963639566153839490364052495642409134345720472997438086554814403318509769263893322116505817896616136556130410043650022726033422262012422854782240542545906217428170105687559032591152917807754140426569596 1330099358421456064242642168584329075699391696589751980518475230353424530812518924362403956298111140187078158287356319919977823776030711880075234129201858591378146244799386352967058355206292907416551026714128654602007716744589600206701773464203586749719030276371614773941800650707478779454138826838208 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 5165050742997573212664650726283024894242116315644151432980188384202228359609841272365731131355162526062598513338611025715475394758967691796065716949416025004480688611518501219314949000703868677047143108676624777763627601785123835592371656389375505568878063610462492827910073064432183346500115540931256256682554524531552704433893611123999668238522546628368000 656645036919710391423560471029618683020672208312495109108337560890669871865275046610080463263960046066545456607578077625698998736909221187903810256590008031831850224284050700324897407773006945143746928843167663640364113296133045426014454980168374176755241394598009005881314818642227055190432263700775454281619557532624400561405715920822375828120000274272742 3256763429623146757769724409805813422635450469872215925959971229830751779780114933243592658157466577822684705538494199083727216176862885920175508378409309969792348266618723212890275838856873598770691132286722896090823249958952666665533545088484497877190315849636885347411412065307231822488909720513561 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 5165050742997573212664650726283024894242116315644151432980188384202228359609841272365731131355162526062598513338611025715475394758967691796065716949416025004480688611518501219314949000703868677047143108676624777763627601785123835592371656389375505568878063610462492827910073064432183346500115540931256256682554524531552704433893611123999668238522546628368000 5164943355673964920457717195164843382392589905523611716226655041591305661272404668796269215224972603370558809219459410240405409767064867755571892536561327005146661558643000953115690524828121681428080076150705960756420867155175858659081961766690802338623673765552639467482491649586498750426990359260868201321880155921808626823312151947411588695984665758389689 5489205663030216113871773726245167727006756245499302951690053499858488939313964586737024134657647023747387748275465920649964283206032755936197118050153986155462319232360158998564438121375785633240272557337401374879096949107461176282324244823202559473955587623582643496624522147768497563942440324212 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 4405788283776929950402947069519420234788525217244461172332100691724500790747194605327968655045953634731396531877835204935300511729399441102044056557851869328822027385625281540075651497600399981521213071701160935432374344322710631760293022900137306250252988259724506382207292323960652394564598556414361586950219009425414456882111250288771717007459732273997904000 3941823617064171818201378751119063213653778148221687778444099829651281755269148817805145720061791480621135707603357541032400291467288360574706284591050341587520320020088838882978760431987797846700242068863009397901468634145527871765196234351196481461869455392124753301848802828880469065492645409678247395514312024292924013004376377837768448622672315791761486979 6044497361009711609603015445004805850608619066888757346708307608567433680319664888466759512395835549892747678349355931920017488578805387287668619181277944156053019902905055027804451477074546398060464687668240791590747107781410576383946186163406059821014610050106189812417290619917111043428228512552042 (by decide +kernel)

set_option maxHeartbeats 6000000 in
private theorem block_853_888 {n k : ℕ} (h : Matches n k) (lo : 853 ≤ n) (hi : n ≤ 888) : False := by
  interval_cases n
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 3775760559196828967495325638578143141213766111178503224688610292807897177670345776766069137374382264964806827819304770629552538552095321024451756470079052014800477469480866279844833333443542784163679602447894921665544813084563011418571120625417671456466810938583901969551649521634279102141860962847107880016337691077580189547969341497477361475392990558816203728000 2319628905248729710868670412877853299121330415645903919268952359216444384048147568804671117596369306003591566264149783385031019553426915241017326650194175098677755287398807660342427408286000676461604800352252149957434460858248666027203135916880448796388358500729224560801365705596098833254418432883360951010920647164318232752290333331566362652062297500031101128807 1857337858207187308203079220023497934850742698766081134659932186874546048739911573063474062013439916981659615181875430937862670483105847012481637318384008175982156583903847115988433235803723589809663088395476959778631168529784192546201392873340722584097352535976081510951733735560614518862453706454145077 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 3243378320350076083078484723538624958302625089502334270007516241521983675618827022242053389004594365604769065096782797970785630616249880760004058807797905680713610146284064134386711833428003251596600778502741737710702994439639626808552592617233779781104990596243571791844866939083845748739858567085665668934034076635641382821705664346333053507362578890023119002352000 784510583379142286277901701504315365253239085387156994628117712320457937128631018338133616023552434756166046062741770915773492853513811819498979023580782591546062832601767944139597834481319731133968777597315099276624192107987510101063613737929631655456047373968868026760085552453601071559189463231929082651430234098809485562741906443695742121120768467856024440587446 1825816429509478963432738436337482362326266793767395793243057736452186930998238775298013573111462413463099801414731633203766590134439574866381119541010448439438918501483043057736577021985792417517246554988558654531421576563926078887819641083273236050657319582895570718160549923486319720872531922708842237034 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 3243378320350076083078484723538624958302625089502334270007516241521983675618827022242053389004594365604769065096782797970785630616249880760004058807797905680713610146284064134386711833428003251596600778502741737710702994439639626808552592617233779781104990596243571791844866939083845748739858567085665668934034076635641382821705664346333053507362578890023119002352000 1520824424530444967270534806286897784954516626861414163126570754469568964900382069311003052060006803567495958290107674290407107985902701145884861077849586980789269407700475158191824051808029909861551621203374033674985431716997786398515391295379389568299325794083857395206288243969886109877337181523432755146137379123171404269079979755668600869221964815249126413244434 5324701466151399376012538498365860550657983362773323876664171888492251258333622443119182651683437794869904281054890719352638055362748935600303680182955489820542014738206541992694768689972672058296836250369591957008947734874444011903338107494013269057469917587357001221534327292815767313907799741970770968578 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 2799035490462115659696732316413833339015165452240514475016486516433471912059047720194892074710964937516915703178523554648787999221823647095883502751129592602455845556243147347975732312248366806127866471847866119644336684201408997935780887428672751951093606884558202456362120168429358881162497943394929472290071408136558513375131988330885425176853905582089951699029776000 1497897797138936439021366903171832905695830314704483650181246676296828282347282196869027983710821381087470606914794002977982343543925889443063004321519295160927856512519702032156737555852047122634155684084826312379018196549244693714502855676244258586745730102006345101334086121862494450997933028501825852478620584311540194463199619129026856863486090797969080571172861747 9625731761823633733150016750109339969906485996640033499655285308578908876412783679148107604639496258170163395785514603175755501047746120759634039015896972213963844314350927629232927250486923331852739389026346999659835956991039693289056938695909670897812285369537489574344146134467964868875343798938459705601194 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 2799035490462115659696732316413833339015165452240514475016486516433471912059047720194892074710964937516915703178523554648787999221823647095883502751129592602455845556243147347975732312248366806127866471847866119644336684201408997935780887428672751951093606884558202456362120168429358881162497943394929472290071408136558513375131988330885425176853905582089951699029776000 949481217700380414721742170457927851836656481271983668880485993522555601340156591151265194873868231600026917818551513915115016011810370139522493059448709782203026927103652974959819189257116167962445345992968690483086425353272547904298845969145872355988527736726669834023949471982804724701835477794672245263519027016999645951077153526945787348476237860543292409811971503 9666701824364173642281360062582517699091245762664434805052009970979778131418579429169167195173367747320685870621107804356035793144167550389924492167672490863448752939314538827074352005589391422506748257538647823321520483654130798015794401228302663574101179026956873881730355842941564772851799133372629357091868 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 2454754125135275433554034241494931838316300101614931194589458674912154866875784850610920349521516250202335071687565157426987075317539338503089831912740652712353776552825240224174717237841817688974138895810578586928083272044635691189679838274946003461109093237757543554229579387712547738779510696357353147198392624935761816229990753766186517880100875195492887640049113552000 1216657489068961882983906872448340952320583612033208787810930696953329989599621911422683331001109285607224845319027470544721870602361382787283963667427226160308971742496296068165485598785377599230714802470521599163346494563026448995696595879246699048215043704528666863404788603994219428481688201407010393510194760085426217290186895524406529799703610177586753093304078926981 7228505314409621152194508771329465953944888767891012918839933628351222839770186902889361820393346935331448267371432699336640254577844529423480359594890197535768850153994455182399117104439124905210771461000423955599310410368544620270697845400778261320849107692492360150054411715693267678145729124758880776364284965 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 2454754125135275433554034241494931838316300101614931194589458674912154866875784850610920349521516250202335071687565157426987075317539338503089831912740652712353776552825240224174717237841817688974138895810578586928083272044635691189679838274946003461109093237757543554229579387712547738779510696357353147198392624935761816229990753766186517880100875195492887640049113552000 2263341342593299498999821052504451907376924823491804675342599711603532327213035035188665865343658755322712248301134383030113978752883300984065236037644644829656235061486542801651621797096789286189592595768196009402317866500871211293093082478864611274679730073000413983293164520431482277546086814424598618913522697677778171619064242777639842220956697232360293571270770473024 4459463165528949665356750483018183484635876536128452271663009690659448105795210588357480528725507048625956289668728554973279256162428914411709432308725936424552216847577441541242334465651023436875769600630200147231688282535585453770861958229567438676726617113485906175551185944197600285088601156796309737600741549 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 2454754125135275433554034241494931838316300101614931194589458674912154866875784850610920349521516250202335071687565157426987075317539338503089831912740652712353776552825240224174717237841817688974138895810578586928083272044635691189679838274946003461109093237757543554229579387712547738779510696357353147198392624935761816229990753766186517880100875195492887640049113552000 4839801705970295190420587337442851832736068644687442313213757371922312510299234183271377000592365938026492977190563109573193022534335058126790231079786553105065922709244591588033708127111966598193243301594022988599799310580119563227299517044595998074414565266848856801323012458525806491476355222804942417259353182212528716498478030162421966769693903441099517308946802415 3113925382886812877912609879181237802387978748655330987718770244200964556563260822893294892624329057161549278149838969536661921177611267082064043414661158088420336709491475929165420849538942784659808784353229350962325465389813540258125690483836814191980698938234434277336983614392353145982462242899300299293421582 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 2162638384244177656961104166757034949556660389522754382433313092597608437717566453388220827928455816428257198156744903693175613354752157221222141915124515039583677143039036637497925886538641383986216367209119735083641362671324043938107937520227429049237111142464395871276259440574754557864748923490828122681783902568406160098621854068010322252368871047229234010883269039312000 819408594886315453556448853214068050574629303375001483459534764094173455704959398684642857399775605678426602154891020602336487889180050820553065099818536413351535916003174706912738703945950202061651823010208849470929774562415228328925750041553895482190299629242939903212324558206101734112401823530053630840208044427648211552129785867207629208681645327926613260090556846694723 4032973584292629996309151377216661203141228583241634828088542234500265177129162840928604075334434383929774379538099269256739392418108678478633891870678195989344820058802966847909554978129897663699536412831962864162525639681341155410580296831986296964333486467128975740022954457238358810024308830313819759237226639552 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1909609693287608871096654979246461860458531123948592119688615460763688250504611178341798991060826485906151105972405749961074066592246154826339151311054946779952386917303469350910668557813620342059829052245652726078855323238779130797349308830360819850476369138796061554336937086027508274594573299442401232328015185967902639367083097142053114548841713134703413631609926561712496000 1286938110722209967142871860679149853728087036544100314192082534213361802073212639783364540037425152382863736126021983047427709366152908414890477866813251492674929770129842201549574654864057281807530013614029200403899183266358040165288202863814165162822830737664211023208889313081461778728900930095074744159069213510931044278637170000911281270443340549880524163262623357877321734 8435586598447945826326514823210866296230908107690768562567902911895519006097649003399936407538944525703913152050448805428555773053496942411665160338892957530915591918487881117459264575951791014501964956617840493637991819088924000570647364471251368803547161342563284505463597888016027242601285865102362399494792069363862 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1909609693287608871096654979246461860458531123948592119688615460763688250504611178341798991060826485906151105972405749961074066592246154826339151311054946779952386917303469350910668557813620342059829052245652726078855323238779130797349308830360819850476369138796061554336937086027508274594573299442401232328015185967902639367083097142053114548841713134703413631609926561712496000 1607898959578684381939232699390502594267686219269360683678204704941684354570034874533793098690853964777580836365302764731356542837532489331121481749057566508449203350308871199377738023167180116847542916406463267323169324189349603001330289504945281062464634677956697349656399287493983910005128312839864990533595460749956475570992417957417375517232236026828681801483350603273261270 5612460480867407192138587060504527710522842832079364482925375721355795312129575409662303906259744777715902911941470328104681643632324603480918101652939791257594027212612871421680823263760268619611537859773873809135467890803801543308815728697290920480961161284349149678532144382012268973980979525463229724622932477654197 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1693823797946109068662732966591611670226717106942401210163801913697391478197590115189175705070953092998756030997523900215472697067322339330962827212905737793817767195648177314257763010780681243407068369341893968031944671712797089017248836932530047207372539426112106598696863195306399839565386516605409893074949469953529641118602707165001112604822599550481927891238004860238983952000 896616372470177757800843886310818170724207716767998326553247086681202353267226076896360169779871615303194146211203904498332045473918610772876926239731256049933140801496912952954188527288756791316083997755430465766392359440288646789535818246922400354851098146615659603472806177304474903199141797178833863213642623669092821179327719670630491362662548195699668575624515097346541323946 1780295953527677699866817505354185222848481944796557470321269781736366169134439994266273564333036538326445176285921837644805928548932535542053394680503383510604541656624317376640482629063783592112363491403618507425547642767681466397862944985240305649146514159987534028350507740633757374111434121138535022091403412795254893 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
private theorem block_889_924 {n k : ℕ} (h : Matches n k) (lo : 889 ≤ n) (hi : n ≤ 924) : False := by
  interval_cases n
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1693823797946109068662732966591611670226717106942401210163801913697391478197590115189175705070953092998756030997523900215472697067322339330962827212905737793817767195648177314257763010780681243407068369341893968031944671712797089017248836932530047207372539426112106598696863195306399839565386516605409893074949469953529641118602707165001112604822599550481927891238004860238983952000 129552617170523070226094193177733107936989682780184841311312859354868302911175159710021421216577271857504024100258316250197093867828346215723359042094536419985318492475139021208613665630593128883340508182562352532916568138502967059936454006595694013923405900058944665442298505968633964274844126963616853534127467315293199689359017295525994575596204869392826626028095236860748931348 6066582977816408139640442966054381470932100449615592052405399929583880684249481337450486107047428477224907803453622142540932437207893187694245137411583306551419557047420013407262012421956615509598357446651707490578674450381611178628692469885752593107480935867807245663198086348767210621479927760862879386600167483560043 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1536298184737120925277098800698591784895632415996757897618568335723534070725214234476582364499354455349871720114754177495433736240061361773183284282105504178992714846452896824031791050778077887770211010993097829004973817243506959738644695097804752817086893259483680685018054918142904654485805570561106773018979169247851384494572655398656009132574097792287108597352870408236758444464000 1351923914225270383420968899814488295430824266256395145724990495240814246945341921765884003650638762531624234980845748293316676176660342285539253542724304571726681028184596501628159938920133929122420650324398430902297547466735198026786769095576089002451944178007080952506002981062187098994793289933966660963135979256389192059609130584006640454985726302148945885825070243583813520110883 3707889568786398570850513997605202858867320125111517504199199897161583647249178920122860337749266224231529668390134348086141370685436124978199874752316252830896044609847647250765813792369630256701801807330884655517963721133454993699577168737900286254683887554464516814462791530723981792727751236780186945805556464826327164 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1399567646295517162927437007436417116039921130973046444730515753844139538430670167608166534058911908823733137024541055698340133714695900575369971980998114307062363225118589006692961647258828955758662231014712122223531147508834840321905317234100129816366159759389633104051448030428186140236568874781168270220290023184792611274555689068175624319775003088773555932188464941903686942906704000 622312616296874079069766441592382423183601140661347672026557407023691762774727307418310369291412236029555018491295859131728045298310466968958818368564339594323288565921664924195159034998695688606311852835305756815720644462228887993922652577103165769191551651721932201848938305459741844772803111835541731233105370165615291315356273465005004711758567493170317439142075453186927660680651288 11011974218890192614359206542046835306037131528614975308643083875096140328708356582824534077859720340397166623092416369153747325640640436462173276880455937423370456094415857257455449915821717912864296298934591717719204653762809168806151654192706430228777556468165712528584759897529607103884785916711941003214520120550386852 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1399567646295517162927437007436417116039921130973046444730515753844139538430670167608166534058911908823733137024541055698340133714695900575369971980998114307062363225118589006692961647258828955758662231014712122223531147508834840321905317234100129816366159759389633104051448030428186140236568874781168270220290023184792611274555689068175624319775003088773555932188464941903686942906704000 78600264233868319433375876669228047565890877054723495709926028626304789523702502961165847891169485418112646725153953082487040097620489847264003715609765441344032738116995005614486129463503537500123316341676585462276984535347308880529612963615046450808758575507442378542675246072049621955780212430053482003748422240122078433718574415568024973834435942181165972937553570848757747136049597 9345049247919025791566462081875697254482200015096361719730146606302006856360690474706743733503690634967413824980140116327494869813385557341753227132502755254453781456934198009406555092364876872760381799283384128952541524570520520778403745227658557246403121182123608012438054982577177370371981993483642817918544328914961591 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1286202666945580272730314609834067329640687519364229682707343977782764235817785884031905044800140044209010752925553230186774582883805532628765004250537267048190311803883983297150831753830863810342210590302520440323425124560619218255830986538138019301240500818879072822623280739963503062877406795923893640332446531306824409761316678253653398749873227838582897901681199281609488300531260976000 964614947478181056371234460962515160094033965359212510163021706760449026729858323242128565156669578308768960402781245871286150429269763981909285658673205137448233973073765837007332405336188550571882590880908415276895900811519411344077652039496105864665837739213587748291266984106258022476432732917220086225523640059892635938257148726754270413509294174371598295125116499863585482493450757391 7743734990694150406506099863435524937329776357931101997748798213345948862677074747515886390277990404413435528004109220689128875414424802486354801860665148576034354747921745890021621154605721054557090234064569458687584954669793400857480939112242618638562552385545967953758403977447350606718000696582314817086394361237755088 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1286202666945580272730314609834067329640687519364229682707343977782764235817785884031905044800140044209010752925553230186774582883805532628765004250537267048190311803883983297150831753830863810342210590302520440323425124560619218255830986538138019301240500818879072822623280739963503062877406795923893640332446531306824409761316678253653398749873227838582897901681199281609488300531260976000 326406817691827383503737756085366303890757115724550139086152768777183841956431554432206665011033544707621016463181314336994523829150758248552143474734464512845938905004777275480220277907633343449740823922105300715776053165753857323657448958922528660155584688555463431577467836873181234189829480969098072111268578675080508015862692066231204652551361889908370095422534829199942827998389778815 3597146721487868498681514910254123148043099614123809377278526722847272830905108989709282903795163240790889213459952838125008565501437868715434863484312754859001818190830926595235331065049578986017307996762947240599912135120487602325213421343029768222814063478988342110499081113632129877235966085608264568853794263502382249 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1286202666945580272730314609834067329640687519364229682707343977782764235817785884031905044800140044209010752925553230186774582883805532628765004250537267048190311803883983297150831753830863810342210590302520440323425124560619218255830986538138019301240500818879072822623280739963503062877406795923893640332446531306824409761316678253653398749873227838582897901681199281609488300531260976000 485235217988969675432523112000971570959053267460643769922499049899450226064670820361418924522890975079728824748020828471793046716526986365052732322047407610116615710505777060626435349118051951813714027365375230938388541490507683943012616225314624703514723139707501316520298504476032965815145053998185858346586837733617894264464851089589780841464273209154656489901385045058756400774150843913 10890557390467805221843316237721340905394974315173068220859004357228698401824258095883357838660082174385771828897204380572417821748760478823335931601585830767055263864748427556481064428175071157105443231883849314783647187790784781935553215284776528953329233269399759607313628699690739651996559206231669452799683458914015421 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
private theorem block_925_960 {n k : ℕ} (h : Matches n k) (lo : 925 ≤ n) (hi : n ≤ 960) : False := by
  interval_cases n
  · exact fast_exclusion h (by decide) (by decide) 1286202666945580272730314609834067329640687519364229682707343977782764235817785884031905044800140044209010752925553230186774582883805532628765004250537267048190311803883983297150831753830863810342210590302520440323425124560619218255830986538138019301240500818879072822623280739963503062877406795923893640332446531306824409761316678253653398749873227838582897901681199281609488300531260976000 1003997225001392526015749606505488875159334665447246541192811043368407097509464885806677387310249487588323733490590295546453361993330834532728552390086526591901586592527467850134241723860928313659955515791056580834602414154343275899846919675031802951711797350157286438398592058305564025887513741314080220080962668879904405485791769521803946630370388537799405785447487817446736072210872053583 4685656052242115848743036186215265756208514291421966807254269233597114543467160452621430748281882882272819405695086151462967575304095388272262056591008012551162263473402572271193892063118282394845510797785162383137745266415993470202478851477058187773367317716496970441377247448781726476013173762461120817455543251569426512 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1194882277592444073366462272535848549236198705489369375235122555360187975074723086265639786619330101070170989467838950843513587499055339812122688948749121087768799665808220483053122699308872479807913638391041489060461940716815253759666986493930219930852425260738658652217027807426094345413110913413297191868842827584039876668263194097644007438632228662043512150661834132615214631193541446704000 358092564367591044883993479714861072329898966872305947517118578488470420033373517805293228291856010402336791905686253143236287568809717349629048972849696446924479977790381278033992687508833511161372305012136954732314109614218137352341416423187206488423945198601727157575805442328099327095946899415371396080016466066357995738116710546235219430366927632525733184960354354366812206278078457269698 11329561419119869483523939242815447564956021795018272223459087638426849938585537117150482591922494738141609244310209543247779896998932974154176059599241332447976768931426848983500673105191643670566868078899741818447372689059285116613149835197675784084472854528883404238382993889940016182086532371474009112827987384940253797440 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1194882277592444073366462272535848549236198705489369375235122555360187975074723086265639786619330101070170989467838950843513587499055339812122688948749121087768799665808220483053122699308872479807913638391041489060461940716815253759666986493930219930852425260738658652217027807426094345413110913413297191868842827584039876668263194097644007438632228662043512150661834132615214631193541446704000 973078227037396609974068028514253119345547968002966751658667839877905356070967847648244985150594625258955847475931348172713638589872678299988786984356665993645405768228681909075666137532764341693451520436681046759463329549753488443174822406525734521977777919766442827150253591845577992031489625413064070755092044732864156237726473337466435915329102649650983199265074467953457333564950390583639 58358172638119823223607606639306084880233741872112985005710362865186563899413050227821584582936126028688387367371650223646037782917578171104838400452473586008667449136860731668241305564927822453440315047532928212824734457300490735154043556185689966864021302219563252278476054888293750623518264822867370604567274479212668 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1194882277592444073366462272535848549236198705489369375235122555360187975074723086265639786619330101070170989467838950843513587499055339812122688948749121087768799665808220483053122699308872479807913638391041489060461940716815253759666986493930219930852425260738658652217027807426094345413110913413297191868842827584039876668263194097644007438632228662043512150661834132615214631193541446704000 46768938933056035550768318588405409822561758065143404241457997250792245113753497248675664774616293214605629893610741520121242550028288356542700056453892520581930255036587057990263963606319610521298155715848805824825961885551827996997775846772100221477298763883587120277365829182374116951197362148127997075445462529549462664697058112011925862408746410545060415558678376072981392309190956837362 4833393683022980951483639451060592264187413062254573490187064689014880922104075925370994139298346117416032531926437293346763319421943969588954343401195253792679289620115035553462681429162728941908240229058772705581190421854218608198934548441517866408514905385630068301179500580767406765559187054861218601765042424286207047 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1119604694104120096744375149366090090634318187043539104595309834372496132645015531830904480062312304702750217131365096940372231486614853403958959544977926459239365286862302592620775969252413513580015079172405875249652838451655892772807966344812616075208722469312123157127355055558250401652084925868259468781105729446245364438162612869492434969998398256334770885170138582260456109428348335561648000 694743765177201319172629671606339936026289168977056453999317182846744802423263532040083862511876067836180113690563153450779805270378616851500280265880448140601320962973470948008872597959011070149068560697369959318717070619461035683275163965592294943083281509957278754592994995947320004393608032538284416907388861262863172827295540699213194255895922902282602734910372787239289110257755526960110908 5250731942263449227614393020427220009361238756599356604727874219962408569397962160751989728559402539912747493259119448789944061645464628570287335338745609658601673556209210229929847401393255973711206893813097357115113958917476145443951556149927953335340365720867848345905630656751322694697844797821895311999215546921330420891 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1119604694104120096744375149366090090634318187043539104595309834372496132645015531830904480062312304702750217131365096940372231486614853403958959544977926459239365286862302592620775969252413513580015079172405875249652838451655892772807966344812616075208722469312123157127355055558250401652084925868259468781105729446245364438162612869492434969998398256334770885170138582260456109428348335561648000 815932432042223311358505770784871924714549577316856868887491715604653546718775442904114348121492120659136402672790606876275898059544287876906034772043534771369435015342126733579305055910227751538022179531444523908116007563621253445057680582683199947593129940019545195221806988485176109743151886990372786156216784077455649715277395902744974837619273280043556068097039505820414643202667157244308969 1501208906773507036849271605107070226005910418833352216775894505952046680292191476057679838095627307553233913923156560354214091725875929844247585517307395198185074986008912642838227226553033881987999037741117481191789703577449706967147965676796760650677573680677576995568794842290331801026280376161707070633938584047644146709 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 1053548017151977011036457015553490775286893414007970297424186554144518860818959615452881115738635878725287954320614556220890269828904577053125380931824228798144242734937426739656150187066521116278794189501233928609923320983008195099212296330468671726771407843622707890856841107280313627954611915242032160123020491408916887936311018710192381306768492759211019402945100405907089198972075783763510768000 796119156213302668482342629695858651087103651331811419399787751266711028977705663435201073128553399503770284646791698114372613322233041761011988104533620316853866116894817484191446663216970894933332305786130238801333120525595438620068569474694471436629440653716738999230773301866880160505684611861567787087338249928832308960080097682996091138509044646502103974012553726429480227681813656935956900322 12027574499868155804413447053594094808887100397556367740138915161390679779605727928845994002222707405503291116181238080847900805779225797827348685803324870173794285719751857235897924216297523375248333839636877215924050637022575009073390038124030933685317355081093561328144488058448379128099447806474333004005049389088888542434352 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 997709972242922229451524793729155764196688063065547871660704666774859361195554755833878416604488177152847692741621984741183085527972634469309735742437544671842597869985743122454374227151995497116018097457668530393597384970908760758954044624953832125252523227910704372641428528594457005673017483734204455636500405364244292875686534718552185097509762642972835374589010084394013471426555767224044697296000 181173264138036174809405143630413453447100729695526475523924575837049437544769038943860095934319967791279078725276673424729959138786657539656625301256249343072926711805891742631565732384805830796560858134345321464886479787637124300319407400630074490932191403249353088663042461077479677485447338144006402046891090786989210899278879718886538140497473104797411300255739887021647165719373060866124542027558 8566630071985786635131832210752296613418810528541821631394389476637755257397779519039143981042188067584687181642201377708675991552200161277044931688901741221680268755648743246690291476990967383611546753208575987073269175669746819644918602810276529088458599515400755460899414520016853106432318204823712802992727395475207813622593763 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 997709972242922229451524793729155764196688063065547871660704666774859361195554755833878416604488177152847692741621984741183085527972634469309735742437544671842597869985743122454374227151995497116018097457668530393597384970908760758954044624953832125252523227910704372641428528594457005673017483734204455636500405364244292875686534718552185097509762642972835374589010084394013471426555767224044697296000 646835104367422645934979303937362928313083511894206398947166681740646331437958370983022240406675056514057194911556634192925108861278225083008174532152938252186533068078375093744538279629676800709769044645414401765074775468661706771181296476262418347251937507835125201391256215868369682423754930055585265795193028233375936025424814835791567723224612746761334181079930919504774459307838699357122506419844 9741575072834821364949225657671212011665136884208745192361390781363453301293659438975396535293080754323263469948895722496300817440623268805311017926944131720698564884390259178317192546079128081138232296989936930824034995164669805208171134734580960659878168344507890718748880644880012610132187384851848899533704647448319992017312899 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 950817603547504884667303128423885443279443724101467121692651547436440971219363682309686131024077232826663851182765751458347480508157920649252178162542980072265995770096413195699018638475851708751565246877158109465098307877276049003283204527581002015365654636198901267127281387750517526406385661998696846221584886312124811110529267586780232397926803798753112111983326610427494838269507646164514596523088000 173788015036285779230817672685335418259653203854049366148296617691427169059828569279338804787311028230832621001035554518724046173454149338619777786579538588027145079750523042365253709706278510243180988157798765309966767644715315118574058975654607419170835805142925520461862026319825438112417641436911024467236948407945966210939277596241805557766754595180720997215281437780623186477517433393965772944282662 10651589668957422081191627129808964530004146459644614067950954863410935275013996341178961267991536672573513059170033118385191264484931366696082095187417314889951402143283366361588392734565692723115231615796682149080106421457587396759104680783900230461138380214115136120826468109650781252923029019619021265267402863444691358882842329285 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 950817603547504884667303128423885443279443724101467121692651547436440971219363682309686131024077232826663851182765751458347480508157920649252178162542980072265995770096413195699018638475851708751565246877158109465098307877276049003283204527581002015365654636198901267127281387750517526406385661998696846221584886312124811110529267586780232397926803798753112111983326610427494838269507646164514596523088000 757082081365602985897899362048527691250938594369292073495254950236966596152595290335877028235946390523034281464848614876574760601653790297986273828609890446415721592750702202703380331305081570576038296253358963460809562832631881010677865621847258247820069839358363564762904736109968016016943047215959972565916803969653641934917220394750914290236153147077998838226695470009904487763690028311827329993492574 6729576638924795696035320967445366010012840956661439851732108190039017768038579939565832948003493553213949719316966473253767983926116772784027843948637932952501998497496119859209708401923029333126172459053049297276325203391559620123644188451481234747592965744723910760539351132278623610292332219078741075897512946945834172330075148 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
private theorem block_961_996 {n k : ℕ} (h : Matches n k) (lo : 961 ≤ n) (hi : n ≤ 996) : False := by
  interval_cases n
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 919440622630437223473282125185897223651222081206118706676794046371038419169124680793466488700282684143383944093734481660222013651388709267826856283179061729881217909683231560240951023406148602362763593730211891852750063717325939386174858778170828948858588033204337525312081101954750448034974935152739850296272585063824692343881801756416484728795219273394259412287876832283387508606613893841085614837826096000 563627429418452251477299119689194267951388681129490040939075514755788961990251590617097338370314435964541578891040244900493289975799306002913090904110055327232097902860954422494944268153050836194245706158419616107344258008661050629178302382796364939198883857610062450356633195084560448785101423414381623755115827972373709661252170766152832903417507365106203993638663940003530327137745285136233999396740245987 11176368524892556753029103312587707068185443932301392275667988118723252342110305202225968802319579619938860138519264183372889841091741495252423412463482162589972189528114433748207131583858587402234547019474551694283147035938264811261961438707955267808920978145052400034960833929171349940049392587107054131711682944901299453316818046 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 892776844574154543992556943555506204165336640851141264183167019026278305013220065050455960527974486303225809715016181692075575255498436699059877450966868939714662590302417844993963443727370292894243449512035746989020311869523487143975787873603874909341688980241411737078030749998062685041960662033310394637680680096973776265909229505480406671660157914465825889331528404147169270857022090919694132007529139216000 119031248081351238308624762398315445977537568112062968520978868380292108746045132038192552099638270095035287377910578333230027025915045444897720713299127841489982360317732876342229279642344950245343938083525536861309224505647249196837517284919815751681119902317036454687022009089206176108982287958130838879155640005115775843223476125635364594325460758006765034353023099453639827138032244032967233506519915429757 1635253058569841505255130364326384738863246423319352862798658935482277032982929693796124235733778548244341398481474196043765366680761299517394259657174380408667038330573562714750633267717560326997522806196215512331933009264069525897978105486627856308748325636436492547497862786423912056685927466227862014636949811159936574714489658375 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 2678330533722463631977670830666518612496009922553423792549501057078834915039660195151367881583923458909677429145048545076226725766495310097179632352900606819143987770907253534981890331182110878682730348536107240967060935608570461431927363620811624728025066940724235211234092249994188055125881986099931183913042040290921328797727688516441220014980473743397477667994585212441507812571066272759082396022587417648000 444481463813790411119687733623333426564508768624408409465811784404871687556373618064150882960928416584414511695072591522051761896216309781543702800909199257834239614380957076423032410631331501753506041192311432300965929736315616145167967058902816595589992967177672645737975676034902809848493103486066620468403359242013297156717236717073024114690962244879039825857020691068613658011345249899511313608282926633152 9787691052912751181810693165803472645800602589338544712609229606466631750579153444225700857676207352519717970339994013866447031571128615194479411949974720442412018352174037739090318171353232644245726701656744672572157595043458240703572373149179609629785896756724131934066608596469502813083907058356634899477721149363051075527223843878 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 2616728931446846968442184401561188684408601694334695045320862532766021711993748010662886420307493219354754848274712428539473511073865917964944500808783892862303676052176386703677306853564922328473027550519776774424818534089573340818993034257532957359280490401087577801375708128244321729857986700419632766683042073364230138235379951680563071954635922847299335681630709752555353132881931748485623500914067907042096000 1438681148628523931220149670848484212362976682049583192401478792509149809297093506738597995367779460323738368391941020550833828170250615916901217746408394532246450978161943639048302749821965751557536431146087331677119050771801693628664763663221891264244091534955438418893638606383743405727184067105791634998536407341081272898698759005106120169108601662649322670493949562536957857209958061669153390879320886705601825 4325861031558799646973670958964768762087045362165719310138557480270821450285835883292011706280401023288843733676847879624655056703674833279843381142823373876669201639721687420769259841058831137396193192570377324832977436053385354321460282478545669401376454631449183040990110297623754058891012210067943927567015553855322673271495280654514 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 2616728931446846968442184401561188684408601694334695045320862532766021711993748010662886420307493219354754848274712428539473511073865917964944500808783892862303676052176386703677306853564922328473027550519776774424818534089573340818993034257532957359280490401087577801375708128244321729857986700419632766683042073364230138235379951680563071954635922847299335681630709752555353132881931748485623500914067907042096000 2019640033569235746994451456932006557389381218116581056366866393391160274924360664727427391325378390549067989093805031471022120858414696993968353341044016708138314364910850599302363088730681322785351037610868874840462966034841301416019130403147511974320259775884495367342450607786086300765353434545094522990562135522726527138418279091406378610866992117934223607185635751392705928137457168293143743153470339167471967 5364244183204678772103017938972272689045588641805280271332152009039894285262967815360466042164293510038973112682520794917087116701871185531038564445390577054811160085080662842991503716885777367645038379371512388283921563109050188394051630717397759286111157443087843906329822487226032438702165664544501292732092638488182946228258892445910 (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 2572244539612250569978667266734648476773655465531005229550407869708999342889854294481617351162265834625724015854042317254302461385610197359540444295034566683644513559289388129714792637054318648888986082160940569259596619010050594025070152675154897084172722064269088978752321090064168260450400926512499009649430358117038225885378492501993499731407112158895246975042987686761912129622938908761367901398528752622380368000 1977505704735627122399894256153814658634855651824937219381865952726653232217967508230694507735322434838277416624432990634514987645096715656030450816361875027134309984417832951650960394393059308431135409534606940151542326113238542562408341033577764876708444553668647719849199072769752349623615907376276184173994670059982455989079565965141396930252464442003070248877669126678569560309697318650247398518249315068460171336 9489855958418176180126952362824560574385233904866637067901081445223228091657039271456161185411134422440589940521302155525592386648086723056448754218079479728971007197876845606897738033657036952577355732009936267014265977165979599226908017497293408400398454770800807825361407246954849693699199879160067350252099983996356693068245997668404288 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 2549094338755740314848859261334036640482692566341226182484454198881618348803845605831282795001805442114092499711355936399013739233139705583304580296379255583491712937255783636547359503320829781048985207421492104136260249438960138678844521301078503010415167565690667177943550200253590746106347318173886518562585484893984881852410086069475558233824448149465189752267600797581054920456332458582515590285941993848778944688000 949780048798463150445664399414767494785610430394373140048713543547767226256990899677293278395791433541517443475783418663027278561798635231476530114806686659713814065756236700123188291223930608301426937885170254406111161661622173334825383871244770766528093137038809207081462014337966660908175993170922668951549919223051247933587851937435751284126278004711667763365451465617896235475905816985792832327894065935166054646460 9706900554876465584266289796742061126035481582843600739514910245668320079577023395438961309457241672457657823391341348039135316354463979636218476880481933174425383072773639693941385421515219922228167031669824969463295243796276060153924091553162238316997152450765785912710015802666345256820361244609374866949492951782240913058943259216548359390 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 2549094338755740314848859261334036640482692566341226182484454198881618348803845605831282795001805442114092499711355936399013739233139705583304580296379255583491712937255783636547359503320829781048985207421492104136260249438960138678844521301078503010415167565690667177943550200253590746106347318173886518562585484893984881852410086069475558233824448149465189752267600797581054920456332458582515590285941993848778944688000 1729608931997386320432667623732632699449166291896885167122387578646679183136852648627729785536289460562833536304505719256903290997758633202847102885227709696241626599497137406091626747696370391061744482927815750097285513068323259190071985283330762456671381936498767561666576165416339446499241181121475535114153514401457085376912672201969955071823643705764812763876635184762717817184938078413830440234518129580965008927189 12526275746493614217382697213904036296832014096892044695676364619707167174213757391359333073543895076548093223324473946529127914799532912672375197848263204634627640692871500032189626886453620654812139352548708620380441121977489573924165027369973787209729665107881049847812877315884543914167367893349044538884403480054047828389156690770159450181 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact fast_exclusion h (by decide) (by decide) 2541447055739473093904312683550034530561244488642202503937000836284973493757434069013788946616800025787750222212221868589816698015440286466554666555490117816741237798444016285637717424810867291705838251799227627823851468690643258262807987737175267501383922062993595176409719549652829973868028276219364859006897728439302927206852855811267131559122974805016794183010797995188311755694963461206768043515084167867232607853936000 2539687885686862011938445891938211543891907132966691362469708939340955955194334026948423169685313576809731207486705195403739095384241681049384823235340041270228686575732381666243081853277377567700563814473759379350936523487689125969726048719461332721828542837493878757911565357877451937636068701397268069775216071044801984779661523237147004759384388413700730810688606894302942132237915839674363257858645248996790037293162818 9474115986601823045972407464129729211741244169297091507274142803375423660546491372916034942046431472723398618164357465408606722569906186281662162827311850419113145723015823191822922659054530860265091690432943634195229266945343380591970756716880436613919408110860626409142928770851658400505110629942475788391260495202552729960292340103491164870809 (by decide +kernel)

set_option maxHeartbeats 6000000 in
private theorem block_997_1000 {n k : ℕ} (h : Matches n k) (lo : 997 ≤ n) (hi : n ≤ 1000) : False := by
  interval_cases n
  · exact fast_exclusion h (by decide) (by decide) 2541447055739473093904312683550034530561244488642202503937000836284973493757434069013788946616800025787750222212221868589816698015440286466554666555490117816741237798444016285637717424810867291705838251799227627823851468690643258262807987737175267501383922062993595176409719549652829973868028276219364859006897728439302927206852855811267131559122974805016794183010797995188311755694963461206768043515084167867232607853936000 210531389553759359423225738566125562315436050509949017892858775801525796736000130962372779218588551054880298357437777731871542193572526391162080579718277849284707021989948009159293007202232370402186822838489070398481062247095383127298448031073658791837348584908559914873307922312543129426724352847706465538763841520786519020995098649053711786114108991575279420673700067119093912145101450530354732401026205887532454403221306 7183763013517907947482938375372250484843252568737091641420002232867965515377428795203822362164700330904602670951088606490007772072918283130822959069048811100061491966510148039766286921651525829519097145427880686500957517595938086202833776011695771504181946778108017800535569665733208199990034201673297811471688114251707839417000704025247511241846 (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)
  · exact impossible_shape h (by decide) (by decide +kernel)

theorem fast_97_1000 {n k : ℕ} (h : Matches n k) (lo : 97 ≤ n) (hi : n ≤ 1000) : False := by
  by_cases le132 : n ≤ 132
  · exact block_97_132 h (by omega) le132
  by_cases le168 : n ≤ 168
  · exact block_133_168 h (by omega) le168
  by_cases le204 : n ≤ 204
  · exact block_169_204 h (by omega) le204
  by_cases le240 : n ≤ 240
  · exact block_205_240 h (by omega) le240
  by_cases le276 : n ≤ 276
  · exact block_241_276 h (by omega) le276
  by_cases le312 : n ≤ 312
  · exact block_277_312 h (by omega) le312
  by_cases le348 : n ≤ 348
  · exact block_313_348 h (by omega) le348
  by_cases le384 : n ≤ 384
  · exact block_349_384 h (by omega) le384
  by_cases le420 : n ≤ 420
  · exact block_385_420 h (by omega) le420
  by_cases le456 : n ≤ 456
  · exact block_421_456 h (by omega) le456
  by_cases le492 : n ≤ 492
  · exact block_457_492 h (by omega) le492
  by_cases le528 : n ≤ 528
  · exact block_493_528 h (by omega) le528
  by_cases le564 : n ≤ 564
  · exact block_529_564 h (by omega) le564
  by_cases le600 : n ≤ 600
  · exact block_565_600 h (by omega) le600
  by_cases le636 : n ≤ 636
  · exact block_601_636 h (by omega) le636
  by_cases le672 : n ≤ 672
  · exact block_637_672 h (by omega) le672
  by_cases le708 : n ≤ 708
  · exact block_673_708 h (by omega) le708
  by_cases le744 : n ≤ 744
  · exact block_709_744 h (by omega) le744
  by_cases le780 : n ≤ 780
  · exact block_745_780 h (by omega) le780
  by_cases le816 : n ≤ 816
  · exact block_781_816 h (by omega) le816
  by_cases le852 : n ≤ 852
  · exact block_817_852 h (by omega) le852
  by_cases le888 : n ≤ 888
  · exact block_853_888 h (by omega) le888
  by_cases le924 : n ≤ 924
  · exact block_889_924 h (by omega) le924
  by_cases le960 : n ≤ 960
  · exact block_925_960 h (by omega) le960
  by_cases le996 : n ≤ 996
  · exact block_961_996 h (by omega) le996
  exact block_997_1000 h (by omega) hi
end DigitSparse

theorem OMA.solution : OMA.R_oeis_a284815_R1.H1 := by
  intro n k hn hu h
  by_cases first : n=15
  · subst n
    exact DigitInitial.no_fifteen k h
  by_cases second : n=16
  · subst n
    exact DigitInitial.no16_17 false k h
  by_cases third : n=17
  · subst n
    exact DigitInitial.no16_17 true k h
  by_cases through25 : n≤25
  · exact Digit18to25.lengths_18_through_25 (by omega) through25 h
  by_cases through40 : n≤40
  · exact DigitLow.lengths_26_through_40 (by omega) through40 h
  by_cases through96 : n≤96
  · exact DigitMedium.lengths_41_through_96 (by omega) through96 h
  exact DigitSparse.fast_97_1000 h (by omega) hu
