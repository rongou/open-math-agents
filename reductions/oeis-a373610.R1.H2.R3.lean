-- Credit: @MBimrose
-- Builds on reductions/oeis-a373610.R1.H2.R1.lean (lefttosolve main): the practical-number
-- and octagonal-window engine is inlined from that merged file, and its two vertex-residue
-- classes (mod 25, mod 49) are extended here to ten (adding the eight prime-vertex classes).
import OMAReductions.R_oeis_a373610_R1

/-!
# A373610: the upper bound `∀ n ∈ S, n ≤ 4005819`, with TEN ramified residue classes
PROVED INLINE.

Here `S` is the set of `n` that are not a sum of a practical number and an octagonal number,
`Q(k) = k*(3k-2)` is the octagonal index map, and `3*Q(k)+1 = (3k-1)^2` shows that `Q` is
degenerate at `k ≡ 1/3 (mod p)`: there `Q` takes the single value `-1/3 (mod p)` and its preimage
modulo `p^2` is a full coset `k ≡ 1/3 (mod p)` whose `p` elements all give the SAME residue
`Q(k) ≡ Q(k₀) (mod p²)`. A practical summand divisible by `p²` therefore settles one whole class
modulo `p²` at a time, with a window wide enough that the scaling `t ↦ 9t` (equivalently `n ↦ 81n`)
covers everything above a threshold `A_p = 3(p t)^2`.

Discharged in this file (all thresholds below `4005819`):

* `p = 5`: `n ≡ 8 (mod 25)`, `A = 24300` (seeds `t = 18, 54`);
* `p = 7`: `n ≡ 16 (mod 49)`, `A = 47628` (seeds `t = 18, 54`);
* `p = 11, 13, 17, 19, 23, 29, 31, 37`: `n ≡ v_p (mod p²)` with `v_p = Q(3⁻¹) mod p²`, i.e.
  `v = 40, 56, 96, 120, 176, 280, 320, 456`, threshold `A_p = 972 p² ≤ 1330668`.

A class modulo `p²` is NOT contained in any class modulo `35` — `p²` is invertible modulo `35`,
so `n mod 35` runs over all 35 classes inside it — hence these ten classes are genuinely new
coverage (29/35 of each is outside the six simple-root classes `0,1,5,15,21,26 (mod 35)`).

What is left is a genuine reduction: the two hypotheses `H1` (the `5 | m` regime, `n ≡ 0,1 (mod 5)`)
and `H2` (the `5 ∤ m` regime, `n ≢ 0,1 (mod 5)`), each restricted to `n` outside the ten vertex
classes proved here. A step whose conclusion
mentions ONE of those two regimes on ONE class modulo a small modulus is strictly weaker than the
target.
-/

open OMA.S_oeis_a373610


/-!
# Sums of practical numbers and octagonal numbers

Above 4,005,819 all six residues 0, 1, 5, 15, 21 and 26 modulo 35 admit
a representation. Finite interval certificates bridge the six residue classes
to unconditional infinite ranges. The remaining twenty-nine classes are open.
The entire exceptional set has natural density zero, by a sieve over pairs of
primes and simple-root lifting for Q(k)=3k²−2k.

Source: Somu and Tran, Journal of Integer Sequences 27 (2024), 24.5.1,
https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.html .
-/

/- The complete-divisor and product lemmas are adapted from
proofs/oeis-a373421.R1.H2.R1.H1.lean, under the upstream Apache-2.0 license.
Margenstern's product lemma is also Lemma 4 in Somu and Tran (2024). -/
namespace PracticalOctagonal
open OMA.S_oeis_a373610

/-- Every number up to the total of a complete finset is a sum of some of its elements. -/
lemma complete_subsetSum (S : Finset ℕ) (hS : (∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y)) :
    ∀ N ≤ ∑ y ∈ S, y, ∃ T ⊆ S, ∑ y ∈ T, y = N := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro N hN
    exact ⟨∅, Finset.empty_subset _, by simp at hN ⊢; omega⟩
  | insert M S hlt ih =>
    have hMS : M ∉ S := fun h => lt_irrefl _ (hlt M h)
    have hS' : (∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y) := by
      intro x hx
      have h1 := hS x (Finset.mem_insert_of_mem hx)
      have hxM := hlt x hx
      rwa [Finset.filter_insert, if_neg (by omega)] at h1
    have hM := hS M (Finset.mem_insert_self M S)
    rw [Finset.filter_insert, if_neg (lt_irrefl M), Finset.filter_true_of_mem hlt] at hM
    intro N hN
    rw [Finset.sum_insert hMS] at hN
    by_cases h : N ≤ ∑ y ∈ S, y
    · obtain ⟨T, hT, hsum⟩ := ih hS' N h
      exact ⟨T, hT.trans (Finset.subset_insert M S), hsum⟩
    · obtain ⟨T, hT, hsum⟩ := ih hS' (N - M) (by omega)
      refine ⟨insert M T, Finset.insert_subset_insert M hT, ?_⟩
      have hMT : M ∉ T := fun h => hMS (hT h)
      rw [Finset.sum_insert hMT, hsum]
      omega

/-- The divisors of a practical number form a complete finset. -/
lemma complete_divisors {m : ℕ} (hm : IsPractical m) : (∀ x ∈ m.divisors, x ≤ 1 + ∑ y ∈ m.divisors.filter (· < x), y) := by
  intro x hx
  have hxm : x ≤ m := Nat.divisor_le hx
  have hx0 : 0 < x := Nat.pos_of_mem_divisors hx
  obtain ⟨T, hT, hsum⟩ := hm.2 (x - 1) (by omega)
  have hsub : T ⊆ m.divisors.filter (· < x) := by
    intro d hd
    rw [Finset.mem_filter]
    refine ⟨hT hd, ?_⟩
    have hdle : d ≤ ∑ i ∈ T, i := Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hd
    omega
  have h2 : ∑ i ∈ T, i ≤ ∑ y ∈ m.divisors.filter (· < x), y :=
    Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) hsub
  omega

/-- A practical number represents every number up to the sum of its divisors. -/
lemma practical_subsetSum_sigma {m : ℕ} (hm : IsPractical m) {N : ℕ}
    (hN : N ≤ ∑ d ∈ m.divisors, d) : ∃ T ⊆ m.divisors, ∑ d ∈ T, d = N :=
  complete_subsetSum _ (complete_divisors hm) N hN

/-- Margenstern's lemma: if `m` is practical and `0 < n ≤ σ(m) + 1` then `m * n` is practical. -/
lemma practical_mul {m n : ℕ} (hm : IsPractical m) (hn0 : 0 < n)
    (hn : n ≤ ∑ d ∈ m.divisors, d + 1) : IsPractical (m * n) := by
  have hmn : 0 < m * n := Nat.mul_pos hm.1 hn0
  refine ⟨hmn, ?_⟩
  intro N hN
  have hr : N % n < n := Nat.mod_lt _ hn0
  have hq : N / n < m := (Nat.div_lt_iff_lt_mul hn0).mpr hN
  obtain ⟨R, hR, hRs⟩ := practical_subsetSum_sigma hm (N := N % n) (by omega)
  obtain ⟨Q, hQ, hQs⟩ := hm.2 (N / n) hq
  refine ⟨R ∪ Q.image (n * ·), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Nat.mem_divisors.mpr
        ⟨Dvd.dvd.mul_right (Nat.dvd_of_mem_divisors (hR hx)) n, hmn.ne'⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      refine Nat.mem_divisors.mpr ⟨?_, hmn.ne'⟩
      rw [Nat.mul_comm m n]
      exact Nat.mul_dvd_mul_left n (Nat.dvd_of_mem_divisors (hQ hd))
  · have hdisj : Disjoint R (Q.image (n * ·)) := by
      rw [Finset.disjoint_left]
      intro x hxR hxQ
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hxQ
      have hd0 : 0 < d := Nat.pos_of_mem_divisors (hQ hd)
      have h1 : n * d ≤ N % n := by
        rw [← hRs]; exact Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hxR
      have h2 : n ≤ n * d := Nat.le_mul_of_pos_right n hd0
      omega
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hn0 h),
      ← Finset.mul_sum, hRs, hQs]
    have := Nat.div_add_mod N n
    omega

lemma practical_one : IsPractical 1 := by
  refine ⟨by decide,?_⟩
  intro m hm
  have eq : m=0 := by omega
  exact ⟨∅,Finset.empty_subset _,by simp [eq]⟩

lemma one_le_sigma {m : ℕ} (hm : 0 < m) : 1 ≤ ∑ d ∈ m.divisors, d :=
  Finset.single_le_sum (f := fun d => d) (fun i _ => Nat.zero_le i)
    (Nat.one_mem_divisors.mpr hm.ne')

lemma practical_two_pow (a : ℕ) : IsPractical (2 ^ a) := by
  induction a with
  | zero => simpa using practical_one
  | succ a ih =>
    rw [pow_succ]
    exact practical_mul ih (by norm_num) (by have := one_le_sigma ih.1; omega)

/-- Scaling every divisor of m by k gives distinct divisors of k*m. -/
theorem sigma_mul_lower (k m : ℕ) (hk : 0 < k) (hm : 0 < m) :
    k * (∑ d ∈ m.divisors, d) ≤ ∑ d ∈ (k*m).divisors, d := by
  let S := m.divisors.image (k * ·)
  have sub : S ⊆ (k*m).divisors := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left k (Nat.dvd_of_mem_divisors hd),
      (Nat.mul_pos hk hm).ne'⟩
  have H := Finset.sum_le_sum_of_subset (f:=fun x : ℕ => x) sub
  dsimp [S] at H
  rwa [Finset.sum_image (fun x _ y _ eq => Nat.eq_of_mul_eq_mul_left hk eq),
    ← Finset.mul_sum] at H

/-- A multiple of 6 has divisor sum at least twice itself. -/
theorem abundant_base (d : ℕ) (hd : 0 < d) (multiple : 6 ∣ d) :
    2*d ≤ ∑ u ∈ d.divisors, u := by
  obtain ⟨k,rfl⟩ := multiple
  rw [Nat.mul_comm 6 k] at *
  have hk : 0 < k := by omega
  have H := sigma_mul_lower k 6 hk (by decide)
  rw [show (∑ x ∈ Nat.divisors 6, x)=12 by decide] at H
  omega

theorem practical_three (a : ℕ) : IsPractical (2*3^a) := by
  induction a with
  | zero => simpa using (practical_two_pow 1)
  | succ a ih =>
    rw [pow_succ,←Nat.mul_assoc]
    apply practical_mul ih (by decide)
    have h : 2 ≤ 2*3^a := Nat.le_mul_of_pos_right _ (by positivity)
    have H := Finset.single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self _ ih.1.ne')
    omega

theorem practical_smooth (q a b : ℕ) (qpos : 0 < q) (small : q ≤ 2*3^a) :
    IsPractical (2*3^a*q^b) := by
  induction b with
  | zero => simpa using practical_three a
  | succ b ih =>
    rw [pow_succ,←Nat.mul_assoc]
    apply practical_mul ih qpos
    have bound := small.trans (Nat.le_mul_of_pos_right _ (pow_pos qpos b))
    have H := Finset.single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self _ ih.1.ne')
    omega

end PracticalOctagonal

namespace PracticalOctagonal

/-- Double a positive distance until it lies in the middle third of a cycle. -/
private theorem grow_distance (p d : ℕ) (pos : 0<d) (bounded : 3*d≤2*p) :
    ∃ k : ℕ, p ≤ 3*(2^k*d) ∧ 3*(2^k*d) ≤ 2*p := by
  by_cases ready : p≤3*d
  · exact ⟨0,by simpa using ready,by simpa using bounded⟩
  · obtain ⟨k,low,high⟩ := grow_distance p (2*d) (by omega) (by omega)
    exact ⟨k+1, by simpa only [pow_succ,Nat.mul_assoc] using low,
      by simpa only [pow_succ,Nat.mul_assoc] using high⟩
termination_by p-d
decreasing_by omega

/-- For every nonzero residue difference a power of two brings the two residues
to a cyclic separation of at least one third of their modulus. -/
theorem separated (p d : ℕ) (pos : 0 < d) (hp : d < p) :
    ∃ k : ℕ, p ≤ 3*((2^k*d)%p) ∧ 3*((2^k*d)%p) ≤ 2*p := by
  by_cases small : 3*d≤2*p
  · obtain ⟨k,lo,hi⟩ := grow_distance p d pos small
    have h : 2^k*d < p := by omega
    exact ⟨k,by rwa [Nat.mod_eq_of_lt h],by rwa [Nat.mod_eq_of_lt h]⟩
  · obtain ⟨k,lo,hi⟩ := grow_distance p (p-d) (by omega) (by omega)
    let D := 2^k*(p-d)
    have dp : 0 < D ∧ D<p := by dsimp [D]; omega
    have E : 2^k*d+D=2^k*p := by dsimp [D]; rw [← Nat.mul_add]; congr 1; omega
    have dvd : p ∣ 2^k*d+D := E ▸ dvd_mul_left _ _
    have modulo := Nat.mod_eq_zero_of_dvd dvd
    rw [Nat.add_mod,Nat.mod_eq_of_lt dp.2] at modulo
    have u := Nat.mod_lt (2^k*d) (by omega : 0<p)
    have eq : (2^k*d)%p + D=p := by
      have rem := Nat.mod_add_div ((2^k*d)%p+D) p
      have bound : ((2^k*d)%p+D)/p = 1 := by
        have lt : ((2^k*d)%p+D)/p < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
        have ne : ((2^k*d)%p+D)/p ≠ 0 := by
          intro hz; rw [hz,Nat.mul_zero,modulo] at rem; omega
        exact Nat.le_antisymm (Nat.le_of_lt_succ lt) (Nat.one_le_iff_ne_zero.mpr ne)
      rw [bound,Nat.mul_one,modulo] at rem
      omega
    exact ⟨k,by change p≤3*D at lo; change 3*D≤2*p at hi; omega,
      by change p≤3*D at lo; change 3*D≤2*p at hi; omega⟩

/-- For a centered difference, one of the two lift indices is reached within
two thirds of the full period. -/
theorem choose_lift {p : ℕ} [Fact p.Prime] (u t : ℕ) (ht : (t:ZMod p) ≠ 0) (r s : ZMod p)
    (lo : p ≤ 3*((r-s)/(t:ZMod p)).val) (hi : 3*((r-s)/(t:ZMod p)).val ≤ 2*p) :
    ∃ j : ℕ, 3*(j+1) ≤ 2*p ∧ ((u+j*t : ℕ) : ZMod p) ∈ ({r,s} : Set (ZMod p)) := by
  let x := (r-u)/(t:ZMod p)
  let y := (s-u)/(t:ZMod p)
  have E : x-y=(r-s)/(t:ZMod p) := by dsimp [x,y]; ring
  rw [← E] at lo hi
  have pp : p.Prime := Fact.out
  have pp0 := pp.pos
  have nz : x-y ≠ 0 := by intro eq; rw [eq,ZMod.val_zero] at lo; omega
  have : NeZero (x-y) := ⟨nz⟩
  have get (z : ZMod p) : ((u+((z-u)/(t:ZMod p)).val*t : ℕ) : ZMod p)=z := by
    push_cast
    rw [ZMod.natCast_zmod_val,div_mul_cancel₀ _ ht]
    ring
  have xa := ZMod.val_lt x
  have ya := ZMod.val_lt y
  rcases le_total y.val x.val with h|h
  · rw [ZMod.val_sub h] at lo hi
    exact ⟨y.val,by omega,by rw [show ((u+y.val*t : ℕ) : ZMod p)=s from get s]; simp⟩
  · have rev := ZMod.val_sub h
    rw [show y-x= -(x-y) by abel,ZMod.val_neg_of_ne_zero] at rev
    have sa := ZMod.val_lt (x-y)
    exact ⟨x.val,by omega,by rw [show ((u+x.val*t : ℕ) : ZMod p)=r from get r]; simp⟩

end PracticalOctagonal

namespace PracticalOctagonal

/-- Within any prescribed divisibility class of exponents there are two distinct
3-q-smooth integers whose ratio is at most 33/32. -/
theorem near_scales {q : ℕ} (prime : q.Prime) (odd : q ≠ 3) (m : ℕ) (hm : 0 < m) :
    ∃ a b c d : ℕ, 3^(m*a)*q^(m*b) < 3^(m*c)*q^(m*d) ∧
      32*(3^(m*c)*q^(m*d)) ≤ 33*(3^(m*a)*q^(m*b)) := by
  have qpos := prime.pos
  let B : ℕ := 3^m
  let C : ℕ → ℕ := fun i => q^(m*i)
  let e (i : ℕ) := Nat.log B (C i)
  let D (i : ℕ) := B^(e i)
  have bpos : 1<B := by dsimp [B]; exact one_lt_pow₀ (by decide) hm.ne'
  have cpos (i : ℕ) : 0<C i := by dsimp [C]; positivity
  have dpos (i : ℕ) : 0<D i := by dsimp [D]; positivity
  have low (i : ℕ) : D i ≤ C i := Nat.pow_log_le_self _ (cpos i).ne'
  have top (i : ℕ) : C i < B*D i := by
    simpa [D,e,pow_succ,Nat.mul_comm] using Nat.lt_pow_succ_log_self bpos (C i)
  let slot (i : ℕ) : Fin (32*B) := ⟨32*C i / D i, (Nat.div_lt_iff_lt_mul (dpos i)).mpr
    (by simpa only [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_left (top i) (by decide : 0<32))⟩
  obtain ⟨i,j,different,heq⟩ := Finite.exists_ne_map_eq_of_infinite slot
  have bucket : 32*C i / D i = 32*C j / D j := congrArg Fin.val heq
  have close (x y : ℕ) (same : 32*C x/D x = 32*C y/D y) :
      32*(D y*C x) ≤ 33*(D x*C y) := by
    let q := 32*C y/D y
    have U : 32*C x < (q+1)*D x := (Nat.div_lt_iff_lt_mul (dpos x)).mp (by dsimp [q]; omega)
    have L : q*D y ≤ 32*C y := Nat.div_mul_le_self .. 
    have U' := Nat.mul_le_mul_left (D y) U.le
    have L' := Nat.mul_le_mul_left (D x) L
    have L'' := Nat.mul_le_mul_left (D x) (low y)
    nlinarith only [U',L',L'']
  have calcD (x : ℕ) : D x=3^(m*e x) := (pow_mul ..).symm
  have distinct : D i*C j ≠ D j*C i := by
    intro eq
    have fact (h k : ℕ) : (3^h*q^k : ℕ).factorization q=k := by
      rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
        Nat.Prime.factorization_pow prime]
      have np : ¬q ∣ 3^h := fun bad => (fun d => odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_three).mp d)) (prime.dvd_of_dvd_pow bad)
      rw [Nat.factorization_eq_zero_of_not_dvd np, Nat.zero_add,Finsupp.single_eq_same]
    rw [calcD,calcD] at eq
    have h := congrArg (fun n : ℕ => n.factorization q) eq
    change (3^(m*e i)*q^(m*j) : ℕ).factorization q = (3^(m*e j)*q^(m*i) : ℕ).factorization q at h
    simp only [fact] at h
    exact different (Nat.eq_of_mul_eq_mul_left hm h.symm)
  rcases lt_or_gt_of_ne distinct with smaller|larger
  · exact ⟨e i,j,e j,i,by simpa only [calcD,C] using smaller,
      by simpa only [calcD,C] using close i j bucket⟩
  · exact ⟨e j,i,e i,j,by simpa only [calcD,C] using larger,
      by simpa only [calcD,C] using close j i bucket.symm⟩


/-- Once the intervals spanned by consecutive product lengths overlap, these
two generators give a uniform multiplicative approximation from below. -/
theorem bracket (D U V : ℕ) (hD : 0 < D) (small : V < U) (vlarge : 1 < V)
    (close : 32*U ≤ 33*V) : ∃ N, ∀ X : ℕ, N ≤ X →
    ∃ i j : ℕ, D*(U^i*V^j) ≤ X ∧ 32*X ≤ 33*(D*(U^i*V^j)) := by
  have vp : 0<V := by omega
  have up : 0<U := by omega
  have spread (k : ℕ) : (V+k)*V^k ≤ V*U^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,pow_succ]
      have A : (V+(k+1))*V ≤ (V+k)*U := by
        calc
          (V+(k+1))*V ≤ (V+k)*(V+1) := by nlinarith
          _ ≤ _ := Nat.mul_le_mul_left _ small
      calc
        (V+(k+1))*(V^k*V) = ((V+(k+1))*V)*V^k := by ring
        _ ≤ ((V+k)*U)*V^k := Nat.mul_le_mul_right _ A
        _ = ((V+k)*V^k)*U := by ring
        _ ≤ (V*U^k)*U := Nat.mul_le_mul_right _ ih
        _ = _ := by ring
  refine ⟨D*V^(V^2),?_⟩
  intro X large
  let L := Nat.log V (X/D)
  have e : V^(V^2) ≤ X/D := (Nat.le_div_iff_mul_le hD).mpr (by simpa only [Nat.mul_comm] using large)
  have xd : X/D ≠ 0 := by have : 0 < V^(V^2) := Nat.pow_pos vp; omega
  have Llarge : V^2 ≤ L := (Nat.le_log_iff_pow_le vlarge xd).mpr e
  have down : D*V^L ≤ X := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hD).mp (Nat.pow_log_le_self V xd)
  have upper : X < D*V^(L+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_pow_succ_log_self vlarge _)
  have span : V^(L+1) ≤ U^L := by
    apply Nat.le_of_mul_le_mul_left (c:=V)
    · have A : V^2*V^L ≤ (V+L)*V^L := Nat.mul_le_mul_right _ (by omega)
      calc
        V*V^(L+1) = V^2*V^L := by ring
        _ ≤ _ := A.trans (spread L)
    · exact vp
  let val (k : ℕ) := D*(U^k*V^(L-k))
  have above : X < val L := by
    simpa only [val,Nat.sub_self,pow_zero,mul_one] using lt_of_lt_of_le upper (Nat.mul_le_mul_left D span)
  have exists' : ∃ k : ℕ, X < val k := ⟨L,above⟩
  let k := Nat.find exists'
  have hk : X < val k := Nat.find_spec exists'
  have bound : k ≤ L := Nat.find_min' exists' above
  have kn : k ≠ 0 := by
    intro zero
    rw [zero] at hk
    simp only [val,pow_zero,one_mul,Nat.sub_zero] at hk
    omega
  let j := k-1
  have prev : val j ≤ X := Nat.le_of_not_gt (Nat.find_min exists' (by change k-1<k; omega))
  have identity : V*val k = U*val j := by
    have K : k=j+1 := by dsimp [j]; omega
    have J : L-j=(L-k)+1 := by dsimp [j]; omega
    dsimp only [val]
    rw [J,pow_succ,show U^k=U^j*U by rw [K,pow_succ]]
    ring
  refine ⟨j,L-j,prev,?_⟩
  change 32*X ≤ 33*val j
  apply Nat.le_of_mul_le_mul_left (c:=V)
  · calc
      V*(32*X) ≤ V*(32*val k) := Nat.mul_le_mul_left V (Nat.mul_le_mul_left 32 hk.le)
      _ = 32*(V*val k) := by ring
      _ = (32*U)*val j := by rw [identity]; ring
      _ ≤ (33*V)*val j := Nat.mul_le_mul_right _ close
      _ = _ := by ring
  · exact vp

end PracticalOctagonal

namespace PracticalOctagonal

/-- Lift a simple octagonal root modulo an odd prime to every positive power,
retaining its original residue. -/
theorem lift_simple {q : ℕ} [Fact q.Prime] (n : ℕ) (r : ZMod q)
    (root : r*(3*r-2)=n) (simple : 6*r-2≠0) (b : ℕ) :
    ∃ u : ℤ, (u : ZMod q)=r ∧ (q : ℤ)^(b+1) ∣ u*(3*u-2)-n := by
  induction b with
  | zero =>
    refine ⟨(r.val : ℤ),by simp,?_⟩
    rw [pow_one,←ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_zmod_val,root,sub_self]
  | succ b ih =>
    obtain ⟨u,same,c,err⟩ := ih
    let L : ℤ := (q : ℤ)^(b+1)
    change u*(3*u-2)-n = L*c at err
    have zeroL : (L : ZMod q)=0 := by
      simp [L, pow_succ]
    let slope : ℤ := 6*u-2
    have unit : (slope : ZMod q)≠0 := by
      dsimp [slope]; push_cast; rwa [same]
    let k := (-(c : ZMod q)/(slope : ZMod q)).val
    have step : (k : ZMod q)*(slope : ZMod q) = -c := by
      dsimp [k]; rw [ZMod.natCast_zmod_val,div_mul_cancel₀ _ unit]
    have vanish : (q : ℤ) ∣ c + (k:ℤ)*slope + 3*L*(k:ℤ)^2 := by
      rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [step,zeroL]; ring
    obtain ⟨v,hv⟩ := vanish
    refine ⟨u+L*k,by push_cast; rw [zeroL,zero_mul,add_zero,same],v,?_⟩
    rw [pow_succ (q:ℤ) (b+1)]
    change (u+L*k)*(3*(u+L*k)-2)-n=(L*q)*v
    calc
      _ = (u*(3*u-2)-n)+L*((k:ℤ)*slope+3*L*(k:ℤ)^2) := by dsimp [slope]; ring
      _ = L*(c+(k:ℤ)*slope+3*L*(k:ℤ)^2) := by rw [err]; ring
      _ = _ := by rw [hv]; ring

theorem cast_index (M u : ℕ) : ((u*(3*u-2) : ℕ) : ZMod M) = (u:ZMod M)*(3*u-2) := by
  cases u with
  | zero => simp
  | succ u =>
    have large : 2 ≤ 3*(u+1) := by omega
    push_cast [Nat.cast_sub large]
    ring

/-- Every target is attained modulo any power of three. -/
theorem root_three (a n : ℕ) : ∃ u : ℕ, u*(3*u-2) ≡ n [MOD 3^a] := by
  let M := 3^a
  have : NeZero M := ⟨by dsimp [M]; positivity⟩
  let f (x : ZMod M) := x*(3*x-2)
  have inj : Function.Injective f := by
    intro x y eq
    let z : ℤ := 3*((x+y).val:ℤ)-2
    have cop : IsCoprime z 3 := ⟨1,1-((x+y).val:ℤ),by dsimp [z]; ring⟩
    have unit := (ZMod.coe_int_isUnit_iff_isCoprime z M).mpr
      (show IsCoprime z (M:ℤ) by dsimp [M]; exact_mod_cast cop.pow_right (n:=a)).symm
    have cz : (z : ZMod M)=3*(x+y)-2 := by dsimp [z]; push_cast; rw [ZMod.natCast_zmod_val]
    rw [cz] at unit
    apply unit.mul_left_cancel
    dsimp [f] at eq
    linear_combination eq
  obtain ⟨x,eq⟩ := Finite.surjective_of_injective inj (n : ZMod M)
  refine ⟨x.val,(ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  change ((x.val*(3*x.val-2):ℕ) : ZMod M)=n
  simpa only [cast_index,ZMod.natCast_zmod_val] using eq


/-- Two local roots give a single reduced index modulo the product. -/
theorem combine_roots (A B u v n : ℕ) [NeZero (A*B)] (cop : A.Coprime B)
    (uRoot : u*(3*u-2) ≡ n [MOD A]) (vRoot : v*(3*v-2) ≡ n [MOD B]) :
    ∃ k < A*B, k*(3*k-2) ≡ n [MOD A*B] := by
  let e := ZMod.chineseRemainder cop
  let x := e.symm ((u:ZMod A),(v:ZMod B))
  refine ⟨x.val,ZMod.val_lt x,(ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  rw [cast_index,ZMod.natCast_zmod_val]
  apply e.injective
  simp only [map_mul,map_sub,map_ofNat,map_natCast,x,e.apply_symm_apply]
  apply Prod.ext
  · change (u:ZMod A)*(3*u-2)=n
    simpa only [cast_index] using (ZMod.natCast_eq_natCast_iff ..).mpr uRoot
  · change (v:ZMod B)*(3*v-2)=n
    simpa only [cast_index] using (ZMod.natCast_eq_natCast_iff ..).mpr vRoot

/-- One simple root modulo q suffices for the scale 2*3^a*q^b. -/
theorem root_smooth {q : ℕ} [Fact q.Prime] (hq : 5 ≤ q) (r : ZMod q) (a b n : ℕ)
    (root : r*(3*r-2)=n) (simple : 6*r-2≠0) :
    ∃ u < 2*3^a*q^b, u*(3*u-2) ≡ n [MOD 2*3^a*q^b] := by
  have Q : q.Prime := Fact.out
  have qp := Q.pos
  let B := q^b
  let : NeZero B := ⟨(pow_pos qp b).ne'⟩
  have tz : NeZero (2*3^a) := ⟨by positivity⟩
  have allz : NeZero (2*3^a*B) := ⟨by dsimp [B]; positivity⟩
  have nt (z : ZMod 2) : z*(3*z-2)=z := by revert z; decide
  have parity : n*(3*n-2) ≡ n [MOD 2] := (ZMod.natCast_eq_natCast_iff ..).mp (by rw [cast_index,nt])
  obtain ⟨u,hu⟩ := root_three a n
  obtain ⟨v,_,hv⟩ := combine_roots 2 (3^a) n u n ((by decide : Nat.Coprime 2 3).pow_right _) parity hu
  obtain ⟨w,_,hw⟩ := lift_simple n r root simple b
  have sub : (q:ℤ)^b ∣ (q:ℤ)^(b+1) := pow_dvd_pow _ (by omega)
  have dv : (B:ℤ) ∣ w*(3*w-2)-n := by dsimp [B]; exact_mod_cast sub.trans hw
  have eqB := (ZMod.intCast_zmod_eq_zero_iff_dvd _ B).mpr dv
  push_cast at eqB
  have cq2 := (Nat.coprime_primes Nat.prime_two Q).mpr (show 2≠q by omega)
  have cq3 := (Nat.coprime_primes Nat.prime_three Q).mpr (show 3≠q by omega)
  let y := (w:ZMod B)
  apply combine_roots _ B v y.val n ((cq2.mul_left (cq3.pow_left a)).pow_right b) hv
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [cast_index,ZMod.natCast_zmod_val]
  exact sub_eq_zero.mp eqB

end PracticalOctagonal

namespace PracticalOctagonal
open OMA.S_oeis_a373610

/-- A pair of well-separated roots modulo p supplies a short enough octagonal
index whenever the 3-q-smooth scale lies in the specified interval. -/
theorem prime_window {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hq : 5 ≤ q) (h : ZMod q) (r s : ZMod p) (a b n : ℕ)
    (hr : r*(3*r-2)=n) (hs : s*(3*s-2)=n)
    (qroot : h*(3*h-2)=n) (simple : 6*h-2≠0)
    (ha : q ≤ 2*3^a) (hp : p≤2*3^a*q^b) (hd : 6 ∣ 2*3^a*q^b)
    (unit : ((2*3^a*q^b : ℕ) : ZMod p)≠0)
    (lo : p ≤ 3*((r-s)/((2*3^a*q^b : ℕ) : ZMod p)).val)
    (hi : 3*((r-s)/((2*3^a*q^b : ℕ) : ZMod p)).val ≤ 2*p)
    (low : 4*(p*(2*3^a*q^b))^2 ≤ 3*n)
    (high : n ≤ 2*(p*(2*3^a*q^b))^2) : ∃ z k : ℕ, IsPractical z ∧ n=z+k*(3*k-2) := by
  have Q : q.Prime := Fact.out
  have qpos := Q.pos
  let t := 2*3^a*q^b
  have ht : 0<t := by dsimp [t]; positivity
  have pp : p.Prime := Fact.out
  have pp0 := pp.pos
  have dt : 0<p*t := Nat.mul_pos pp0 ht
  obtain ⟨u,ul,root⟩ := root_smooth hq h a b n qroot simple
  change u<t at ul
  obtain ⟨j,jl,belongs⟩ := choose_lift u t unit r s lo hi
  let v := u+j*t
  have vlt : v < (j+1)*t := by dsimp [v]; rw [Nat.add_mul]; omega
  have short : 3*v < 2*(p*t) := by
    calc
      3*v < 3*((j+1)*t) := Nat.mul_lt_mul_of_pos_left vlt (by decide)
      _ = (3*(j+1))*t := by ring
      _ ≤ (2*p)*t := Nat.mul_le_mul_right t jl
      _ = _ := by ring
  have square := Nat.pow_lt_pow_left short (by decide : 2≠0)
  change 4*(p*t)^2 ≤ 3*n at low
  have below : (v*(3*v-2))<n := by
    have le : v*(3*v-2) ≤ v*(3*v) := Nat.mul_le_mul_left _ (Nat.sub_le ..)
    nlinarith only [le,low,square]
  have cop : p.Coprime t := pp.coprime_iff_not_dvd.mpr (fun d =>
    unit (by simpa only [Nat.cast_zero] using
      (ZMod.natCast_eq_natCast_iff t 0 p).mpr (Nat.modEq_zero_iff_dvd.mpr d)))
  have equiv : (v*(3*v-2)) ≡ n [MOD p*t] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
    constructor
    · apply (ZMod.natCast_eq_natCast_iff ..).mp
      rw [cast_index]
      rcases Set.mem_insert_iff.mp belongs with V|V
      · simpa only [show (v:ZMod p)=r from V] using hr
      · simpa only [show (v:ZMod p)=s from V] using hs
    · apply (ZMod.natCast_eq_natCast_iff ..).mp
      have old := (ZMod.natCast_eq_natCast_iff ..).mpr root
      change ((u*(3*u-2) : ℕ) : ZMod t) = n at old
      rw [cast_index] at old ⊢
      simpa only [v,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero] using old
  obtain ⟨w,H⟩ := (Nat.modEq_iff_dvd' below.le).mp equiv
  have E : p*t*w+(v*(3*v-2))=n := by omega
  have wpos : 0<w := by
    cases w with
    | zero => exact (below.ne (by simpa using E)).elim
    | succ w => exact Nat.succ_pos _
  have practical := practical_smooth q a b qpos ha
  have sig : t ≤ ∑ d ∈ t.divisors,d := Finset.single_le_sum (f:=fun i : ℕ => i)
    (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ ht.ne')
  have core : IsPractical (p*t) := by
    rw [Nat.mul_comm]; exact practical_mul practical pp0 (by change p≤t at hp; omega)
  have sigma := abundant_base (p*t) dt (dvd_mul_of_dvd_right hd p)
  change n ≤ 2*(p*t)^2 at high
  have product := Nat.mul_le_mul_left (p*t) sigma
  have cover : n ≤ p*t*(∑ d ∈ (p*t).divisors,d) := by nlinarith only [high,product]
  have wle := Nat.le_of_mul_le_mul_left (le_trans (by omega : p*t*w≤n) cover) dt
  exact ⟨p*t*w,v,practical_mul core wpos (by omega),E.symm⟩

private theorem unit_small {p : ℕ} [Fact p.Prime] (a : ℕ) (positive : 0 < a) (small : a < p) :
    (a : ZMod p)≠0 := fun eq =>
  small.not_ge (Nat.le_of_dvd positive ((ZMod.natCast_eq_zero_iff ..).mp eq))

/-- Extra powers of q, congruent to 2 modulo p, adjust the cyclic distance
between the two roots while leaving a large power of three in the modulus. -/
theorem centered_seed {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (q : ℕ) (qm : (q : ZMod p)=2)
    (d : ZMod p) (hd : d≠0) :
    ∃ A B : ℕ, q ≤ 2*3^A ∧ p ≤ 2*3^A*q^B ∧ 6 ∣ 2*3^A*q^B ∧
       p ≤ 3*(d/((2*3^A*q^B : ℕ):ZMod p)).val ∧
       3*(d/((2*3^A*q^B : ℕ):ZMod p)).val ≤ 2*p := by
  have two : (2:ZMod p)≠0 := unit_small 2 (by decide) (by omega)
  have three : (3:ZMod p)≠0 := unit_small 3 (by decide) (by omega)
  let A := p+q+1
  let s := 2*3^A
  have unit : (s : ZMod p)≠0 := by
    simp only [s,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_ne_zero two (pow_ne_zero _ three)
  let w := d/(s : ZMod p)
  have nz : w≠0 := div_ne_zero hd unit
  have pos : 0 < w.val := by
    by_contra! e
    have ze : w.val=0 := by omega
    apply nz
    rw [← w.natCast_zmod_val,ze,Nat.cast_zero]
  obtain ⟨k,lo,hi⟩ := separated p w.val pos (ZMod.val_lt w)
  let K := (p-2)*k
  have ex : K+k=(p-1)*k := by
    dsimp [K]; rw [show p-1=(p-2)+1 by omega, Nat.add_mul, Nat.one_mul]
  have inv : (2:ZMod p)^K*2^k=1 := by
    rw [← pow_add,ex,pow_mul,ZMod.pow_card_sub_one_eq_one two,one_pow]
  have changeScale : d/((s*q^K : ℕ):ZMod p) = 2^k*w := by
    rw [Nat.cast_mul,Nat.cast_pow,qm]
    apply (div_eq_iff (mul_ne_zero unit (pow_ne_zero _ two))).mpr
    have recov : w*(s:ZMod p)=d := div_mul_cancel₀ _ unit
    calc
      d = w*(s:ZMod p)*((2:ZMod p)^K*2^k) := by rw [inv,mul_one,recov]
      _ = _ := by ring
  have valD := congrArg ZMod.val (show ((2^k*w.val:ℕ):ZMod p)=2^k*w by push_cast; rw [ZMod.natCast_zmod_val])
  rw [ZMod.val_natCast] at valD
  have bound : A < 3^A := Nat.lt_pow_self (by decide)
  have qpos : 0 < q := by
    by_contra! e
    have : q=0 := by omega
    simp [this] at qm
    exact two qm.symm
  refine ⟨A,K,?_,?_,?_,?_,?_⟩
  · dsimp [A] at bound ⊢; omega
  · have base : p ≤ s := by dsimp [s,A] at *; omega
    exact base.trans (Nat.le_mul_of_pos_right _ (pow_pos qpos _))
  · apply dvd_mul_of_dvd_left _ _
    exact ⟨3^(p+q),by dsimp [A]; rw [pow_succ]; ring⟩
  · rwa [changeScale,←valD]
  · rwa [changeScale,←valD]

/-- Two prescribed splitting primes suffice: one root is lifted along the
smooth scales, and the two roots modulo p keep the final index short. -/
theorem eventually_two_primes {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : 5 ≤ p) (hq : 5 ≤ q) (qm : (q:ZMod p)=2) (r s : ZMod p) (h : ZMod q)
    (different : r ≠ s) (roots : r*(3*r-2)=s*(3*s-2)) (simple : 6*h-2≠0) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n : ZMod p)=r*(3*r-2) → (n : ZMod q)=h*(3*h-2) →
      ∃ z k : ℕ, IsPractical z ∧ n=z+k*(3*k-2) := by
  have Q : q.Prime := Fact.out
  have P : p.Prime := Fact.out
  have qp := Q.pos
  have two : (2:ZMod p)≠0 := unit_small 2 (by decide) (by omega)
  have three : (3:ZMod p)≠0 := unit_small 3 (by decide) (by omega)
  have qunit : (q:ZMod p)≠0 := qm ▸ two
  let m := p-1
  have mp : 0 < m := by dsimp [m]; omega
  obtain ⟨A,B,qle,start,dvd,lower,upper⟩ := centered_seed hp q qm (r-s) (sub_ne_zero.mpr different)
  let t₀ := 2*3^A*q^B
  let f (c d : ℕ) := 3^(m*c)*q^(m*d)
  have ok (c d : ℕ) : (f c d : ZMod p)=1 := by
    simp only [f,m,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_mul,
      ZMod.pow_card_sub_one_eq_one three,ZMod.pow_card_sub_one_eq_one qunit,one_pow,one_mul]
  have squared (c d : ℕ) : 3^(2*m*c)*q^(2*m*d)=(f c d)^2 := by
    dsimp [f]; rw [mul_pow,←pow_mul,←pow_mul]; congr 2 <;> ring
  obtain ⟨a,b,c,d,small,close⟩ := near_scales Q (by omega) (2*m) (by omega)
  rw [squared,squared] at small close
  let U := f c d
  let V := f a b
  have up : 0<U := by dsimp [U,f]; positivity
  have vp : 0<V := by dsimp [V,f]; positivity
  have vl : 1<V^2 := by
    change V^2<U^2 at small
    change 32*U^2≤33*V^2 at close
    have : 0<V^2 := by positivity
    omega
  have sp : 0<t₀ := by dsimp [t₀]; positivity
  obtain ⟨N,book⟩ := bracket (4*(p*t₀)^2) (U^2) (V^2) (by positivity) small vl close
  refine ⟨N,?_⟩
  intro n large same sameQ
  obtain ⟨i,j,lo,hi⟩ := book (3*n) (by omega)
  let t := t₀*U^i*V^j
  have shape : 2*3^(A+(m*c)*i+(m*a)*j)*q^(B+(m*d)*i+(m*b)*j)=t := by
    dsimp [t,t₀,U,V,f]; simp only [pow_add,pow_mul,mul_pow]; ring
  have pers : (t:ZMod p)=(t₀:ZMod p) := by
    simp only [t,t₀,U,V,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ok,one_pow,mul_one]
  have monotone : t₀≤t := by
    dsimp only [t]
    exact (Nat.le_mul_of_pos_right t₀ (pow_pos up i)).trans (Nat.le_mul_of_pos_right _ (pow_pos vp j))
  have eqPower (x k : ℕ) : (x^2)^k=(x^k)^2 := by rw [←pow_mul,Nat.mul_comm 2 k,pow_mul]
  have identity : 4*(p*t₀)^2*((U^2)^i*(V^2)^j)=4*(p*t)^2 := by
    rw [eqPower,eqPower]; dsimp only [t]; ring
  rw [identity] at lo hi
  apply prime_window hq h r s (A+(m*c)*i+(m*a)*j) (B+(m*d)*i+(m*b)*j) n
    same.symm (roots.symm.trans same.symm) sameQ.symm simple
  · exact qle.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by omega)))
  · rw [shape]; exact start.trans monotone
  · rw [shape]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dvd _) _
  · rw [shape,pers]; simp only [t₀,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]; exact mul_ne_zero (mul_ne_zero two (pow_ne_zero _ three)) (pow_ne_zero _ qunit)
  · rwa [shape,pers]
  · rwa [shape,pers]
  · rwa [shape]
  · rw [shape]; omega

end PracticalOctagonal

namespace PracticalOctagonal
open OMA.S_oeis_a373610

/-- At least two fifths of all residues modulo a prime p ≥ 5 have two
distinct octagonal roots, including a simple root. -/
theorem good_classes {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ good : Finset (ZMod p), 2*p ≤ 5*good.card ∧
      ∀ v ∈ good, ∃ r s : ZMod p, r≠s ∧ r*(3*r-2)=v ∧ s*(3*s-2)=v ∧ 6*r-2≠0 := by
  classical
  let I := Fin ((p-1)/2)
  let j (i : I) := i.val+1
  let root (z : ZMod p) := (2+z)/6
  let f (r : ZMod p) := r*(3*r-2)
  let value (i : I) := f (root (j i : ZMod p))
  have unit (x : ℕ) (pos : 0 < x) (small : x < p) : (x : ZMod p) ≠ 0 :=
    fun h => small.not_ge (Nat.le_of_dvd pos ((ZMod.natCast_eq_zero_iff ..).mp h))
  have two : (2 : ZMod p) ≠ 0 := unit 2 (by decide) (by omega)
  have three : (3:ZMod p) ≠ 0 := unit 3 (by decide) (by omega)
  have six : (6:ZMod p) ≠ 0 := by
    rw [show (6:ZMod p)=2*3 by ring]; exact mul_ne_zero two three
  have jpos (i : I) : 0 < j i := Nat.succ_pos _
  have jb (i : I) : 2*j i < p := by
    have := i.isLt; dsimp [j]; omega
  have jnz (i : I) : (j i : ZMod p) ≠ 0 := unit _ (jpos _) (by have := jb i; omega)
  have key (z : ZMod p) : 12*f (root z)=z^2-4 := by
    dsimp [f,root]; field_simp; ring
  have paired (z : ZMod p) : f (root z)=f (root (-z)) := by
    dsimp [f,root]; field_simp; ring
  have separatedRoots (i : I) : root (j i : ZMod p) ≠ root (-(j i : ZMod p)) := by
    intro e
    have addEq := (div_left_inj' six).mp e
    have opp : (j i : ZMod p) = -(j i : ZMod p) := add_left_cancel addEq
    exact (mul_ne_zero two (jnz i)) (by linear_combination opp)
  have inj : Function.Injective value := by
    intro i k eq
    have e := congrArg (fun t : ZMod p => 12*t) eq
    change 12*f (root (j i : ZMod p))=12*f (root (j k : ZMod p)) at e
    rw [key,key] at e
    have square := sub_left_inj.mp e
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp square) with same | opp
    · have hi := jb i
      have hk := jb k
      have modEq := (ZMod.natCast_eq_natCast_iff ..).mp same
      change j i % p = j k % p at modEq
      rw [Nat.mod_eq_of_lt (by omega : j i < p),Nat.mod_eq_of_lt (by omega : j k < p)] at modEq
      apply Fin.ext
      exact Nat.add_right_cancel modEq
    · have E : ((j i+j k : ℕ) : ZMod p)=0 := by push_cast; rw [opp,neg_add_cancel]
      exact (unit _ (by have := jpos i; omega) (by have := jb i; have := jb k; omega) E).elim
  let good := Finset.univ.map (⟨value,inj⟩ : I ↪ ZMod p)
  have card : good.card=(p-1)/2 := by simp [good,I]
  refine ⟨good,?_,?_⟩
  · rw [card]
    have pp : p.Prime := Fact.out
    obtain ⟨k,eq⟩ := pp.odd_of_ne_two (by omega)
    omega
  · intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
    refine ⟨root (j i : ZMod p),root (-(j i : ZMod p)),separatedRoots i,rfl,(paired _).symm,?_⟩
    have slope (z : ZMod p) : 6*root z-2=z := by dsimp [root]; field_simp; ring
    rw [slope]; exact jnz i

/-- A pair of distinct primes leaves at most 21/25 of its residue classes
available for sufficiently large exceptions. -/
theorem pair_sieve {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : 5 ≤ p) (hq : 5 ≤ q)
    (distinct : q ≠ p) (qm : (q:ZMod p)=2) :
    ∃ C : ℕ, ∃ bad : Finset (ZMod (p*q)), 25*bad.card ≤ 21*(p*q) ∧
      ∀ n : ℕ, C ≤ n → n ∈ S → (n:ZMod (p*q)) ∈ bad := by
  classical
  have P : p.Prime := Fact.out
  have Q : q.Prime := Fact.out
  obtain ⟨A,ac,acover⟩ := good_classes hp
  obtain ⟨B,bc,bcover⟩ := good_classes hq
  let e := ZMod.chineseRemainder ((Nat.coprime_primes P Q).mpr distinct.symm)
  let good := (A ×ˢ B).map e.symm.toEquiv.toEmbedding
  have cover (v : ZMod (p*q)) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n:ZMod (p*q))=v →
      v ∈ good → n ∉ S := by
    by_cases mem : v ∈ good
    · obtain ⟨⟨a,b⟩,belongs,eq⟩ := Finset.mem_map.mp mem
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp belongs
      obtain ⟨r,s,ne,e1,e2,_⟩ := acover a ha
      obtain ⟨t,_,_,e3,_,slope⟩ := bcover b hb
      obtain ⟨N,always⟩ := eventually_two_primes hp hq qm r s t ne (e1.trans e2.symm) slope
      refine ⟨N,?_⟩
      intro n large rep _ failure
      have castE := congrArg e (rep.trans eq.symm)
      change e (n:ZMod (p*q))=e (e.symm (a,b)) at castE
      rw [map_natCast,e.apply_symm_apply] at castE
      exact failure.2 (always n large ((congrArg Prod.fst castE).trans e1.symm)
        ((congrArg Prod.snd castE).trans e3.symm))
    · exact ⟨0,fun _ _ _ h => (mem h).elim⟩
  choose threshold ht using cover
  refine ⟨Finset.univ.sup threshold,goodᶜ,?_,?_⟩
  · have H := Nat.mul_le_mul ac bc
    have frac : 4*(p*q) ≤ 25*(A.card*B.card) := by nlinarith only [H]
    rw [Finset.card_compl,ZMod.card,show good.card=A.card*B.card by simp [good]]
    omega
  · intro n large failure
    exact Finset.mem_compl.mpr fun inside =>
      ht (n:ZMod (p*q)) n ((Finset.le_sup (f:=threshold) (Finset.mem_univ _)).trans large) rfl inside failure

end PracticalOctagonal

namespace PracticalOctagonal
open OMA.S_oeis_a373610
open Classical

/-- A finite sieve of k pairs of primes confines every sufficiently large exception
to at most (21/25)^k of the residue classes of a single modulus. -/
theorem sieve_modulus (k : ℕ) : ∃ M C : ℕ, ∃ bad : Finset (ZMod M),
    0 < M ∧ 25^k*bad.card ≤ 21^k*M ∧
    ∀ n : ℕ, C ≤ n → n ∈ S → (n : ZMod M) ∈ bad := by
  classical
  induction k with
  | zero =>
    exact ⟨1,0,Finset.univ,by decide,by simp,fun _ _ _ => Finset.mem_univ _⟩
  | succ k ih =>
    obtain ⟨M,C,bad,Mpos,bound,covers⟩ := ih
    obtain ⟨p,big,prime⟩ := Nat.exists_infinite_primes (max (M+1) 5)
    have five : 5 ≤ p := (le_max_right ..).trans big
    have greater : M < p := lt_of_lt_of_le (Nat.lt_succ_self M) ((le_max_left ..).trans big)
    let : Fact p.Prime := ⟨prime⟩
    have cp2 := (Nat.coprime_primes Nat.prime_two prime).mpr (show 2 ≠ p by omega)
    obtain ⟨q,bigger,Q,cong⟩ := Nat.forall_exists_prime_gt_and_modEq p (q:=p) (a:=2) prime.ne_zero cp2
    have qm : (q:ZMod p)=2 := (ZMod.natCast_eq_natCast_iff q 2 p).mpr cong
    have distinct : q ≠ p := by omega
    have qfive : 5 ≤ q := by omega
    let : Fact q.Prime := ⟨Q⟩
    obtain ⟨D,other,count,coverOther⟩ := pair_sieve five qfive distinct qm
    have cp := (prime.coprime_iff_not_dvd.mpr (fun d => greater.not_ge (Nat.le_of_dvd Mpos d))).symm
    have cq := (Q.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd Mpos d; omega)).symm
    have cop := cp.mul_right cq
    let e := ZMod.chineseRemainder cop
    let both := (bad ×ˢ other).map e.symm.toEquiv.toEmbedding
    refine ⟨M*(p*q),max C D,both,Nat.mul_pos Mpos (Nat.mul_pos prime.pos Q.pos),?_,?_⟩
    · have H := Nat.mul_le_mul bound count
      simpa only [both,Finset.card_map,Finset.card_product,pow_succ,mul_assoc,mul_left_comm,mul_comm] using H
    · intro n large exc
      apply Finset.mem_map.mpr
      refine ⟨((n : ZMod M),(n : ZMod (p*q))),Finset.mem_product.mpr
        ⟨covers n ((le_max_left ..).trans large) exc,coverOther n ((le_max_right ..).trans large) exc⟩,?_⟩
      change e.symm ((n : ZMod M),(n : ZMod (p*q)))=(n : ZMod (M*(p*q)))
      apply e.injective
      rw [e.apply_symm_apply,map_natCast]
      rfl

/-- A bound for the exceptional count with an additive constant independent of x. -/
theorem sieve_count (k : ℕ) : ∃ B : ℕ, ∀ x : ℕ,
    25^k*(((Finset.range x).filter (fun n => n ∈ S)).card) ≤ 21^k*x+B := by
  classical
  obtain ⟨M,C,bad,Mpos,bound,covers⟩ := sieve_modulus k
  let : NeZero M := ⟨Mpos.ne'⟩
  refine ⟨25^k*(C+bad.card),?_⟩
  intro x
  let A := (Finset.range x).filter (fun n => n ∈ S)
  let early := A.filter (fun n => n < C)
  let late := A.filter (fun n => ¬ n < C)
  have total : (((Finset.range x).filter (fun n => n ∈ S)).card)=early.card+late.card := by
    exact (Finset.card_filter_add_card_filter_not ..).symm
  have first : early.card ≤ C := by
    exact (Finset.card_le_card (show early ⊆ Finset.range C from fun n hn =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hn).2)).trans_eq (Finset.card_range _)
  let box := bad ×ˢ (Finset.range (x/M+1))
  let code (n : ℕ) := ((n : ZMod M),n/M)
  have membership (n : ℕ) (hn : n ∈ late) : code n ∈ box := by
    obtain ⟨a,small⟩ := Finset.mem_filter.mp hn
    obtain ⟨range,exc⟩ := Finset.mem_filter.mp a
    have less := Finset.mem_range.mp range
    exact Finset.mem_product.mpr ⟨covers n (by omega) exc,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right less.le))⟩
  have unique : Function.Injective code := by
    intro a b eq
    have E := (ZMod.natCast_eq_natCast_iff a b M).mp (congrArg Prod.fst eq)
    have Q : a/M=b/M := congrArg Prod.snd eq
    change a%M=b%M at E
    have A := Nat.mod_add_div a M
    have B := Nat.mod_add_div b M
    rw [Q,E] at A
    omega
  have last : late.card ≤ bad.card*(x/M+1) := by
    have sub : late.map (⟨code,unique⟩ : ℕ ↪ ZMod M × ℕ) ⊆ box := by
      intro t ht
      obtain ⟨n,hn,rfl⟩ := Finset.mem_map.mp ht
      exact membership _ hn
    simpa only [box,Finset.card_map,Finset.card_product,Finset.card_range] using Finset.card_le_card sub
  have quotient : 25^k*bad.card*(x/M) ≤ 21^k*x := by
    calc
      _ ≤ 21^k*M*(x/M) := Nat.mul_le_mul_right _ bound
      _ = 21^k*(x/M*M) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
  rw [total]
  calc
    _ ≤ 25^k*(C+bad.card*(x/M+1)) := Nat.mul_le_mul_left _ (Nat.add_le_add first last)
    _ = 25^k*bad.card*(x/M)+25^k*(C+bad.card) := by ring
    _ ≤ _ := Nat.add_le_add_right quotient _

/-- In the tail the proportion of exceptions is at most 1/d, for every
positive denominator d. This formulation uses only natural numbers. -/
theorem exception_fraction (d : ℕ) : ∃ N : ℕ, ∀ x : ℕ, N ≤ x → d*(((Finset.range x).filter (fun n => n ∈ S)).card) ≤ x := by
  have power (i : ℕ) : (i+1)*21^(4*i) ≤ 25^(4*i) := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [Nat.mul_succ, pow_add, pow_add]
      calc
        _ ≤ ((i+1)*21^(4*i))*25^4 := by
          have h : (i+1+1)*21^4 ≤ (i+1)*25^4 := by omega
          simpa only [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_right (21^(4*i)) h
        _ ≤ _ := Nat.mul_le_mul_right _ ih
  let k := 4*d
  have gap : d*21^k+1 ≤ 25^k := by
    have h := power d
    change (d+1)*21^k ≤ 25^k at h
    rw [Nat.add_mul,one_mul] at h
    have pos : 0 < 21^k := by positivity
    omega
  obtain ⟨B,h⟩ := sieve_count k
  refine ⟨d*B,?_⟩
  intro x large
  apply Nat.le_of_mul_le_mul_left (c:=25^k) _ (by positivity)
  calc
    25^k*(d*(((Finset.range x).filter (fun n => n ∈ S)).card)) = d*(25^k*(((Finset.range x).filter (fun n => n ∈ S)).card)) := by ring
    _ ≤ d*(21^k*x+B) := Nat.mul_le_mul_left d (h x)
    _ ≤ (d*21^k+1)*x := by rw [Nat.mul_add,Nat.add_mul,one_mul,mul_assoc]; omega
    _ ≤ _ := Nat.mul_le_mul_right x gap

/-- The exceptional set in A373610 has natural density zero. Here the
numerator counts exceptions in [0,x). -/
theorem exceptions_density_zero : Filter.Tendsto
    (fun x : ℕ => ((((Finset.range x).filter (fun n => n ∈ S)).card) : ℝ)/(x : ℝ)) Filter.atTop (nhds 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε pos
  obtain ⟨d,hd⟩ := exists_nat_gt (1/ε)
  have threshold : 1 < (d : ℝ)*ε := (div_lt_iff₀ pos).mp hd
  obtain ⟨N,h⟩ := exception_fraction d
  refine ⟨max N 1,?_⟩
  intro x hx
  have positive : 0 < x := (le_max_right ..).trans hx
  have xreal : (0 : ℝ) < x := by exact_mod_cast positive
  have dreal : (0 : ℝ) < d := (lt_trans (one_div_pos.mpr pos) hd)
  have limBound : (d : ℝ)*(((Finset.range x).filter (fun n => n ∈ S)).card) ≤ x := by
    exact_mod_cast h x ((le_max_left ..).trans hx)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ xreal).mpr
  apply lt_of_mul_lt_mul_left (a:=(d : ℝ)) _ dreal.le
  calc
    (d : ℝ)*(((Finset.range x).filter (fun n => n ∈ S)).card) ≤ x := limBound
    _ < ((d : ℝ)*ε)*x := by simpa using mul_lt_mul_of_pos_right threshold xreal
    _ = _ := by ring

end PracticalOctagonal

namespace PracticalOctagonal
open OMA.S_oeis_a373610

/-- Three consecutive lifts suffice in the two split classes modulo 5 when
the step is chosen in the corresponding class modulo 5. -/
theorem five_lift (a b n : ℕ) (nmod : (n%7=0 ∨ n%7=1 ∨ n%7=5))
    (cl : (n%5=0 ∧ ((2*3^a*7^b)%5=2 ∨ (2*3^a*7^b)%5=3)) ∨
          (n%5=1 ∧ ((2*3^a*7^b)%5=1 ∨ (2*3^a*7^b)%5=4))) :
    ∃ v < 3*(2*3^a*7^b), (v*(3*v-2)) ≡ n [MOD 5*(2*3^a*7^b)] := by
  let t := 2*3^a*7^b
  have tp : 0<t := by dsimp [t]; positivity
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have pick : ∃ h : ZMod 7, h*(3*h-2)=n ∧ 6*h-2≠0 := by
    have trans (c : ℕ) (hc : c<7) (mod : n%7=c) : (n:ZMod 7)=(c:ℕ) :=
      (ZMod.natCast_eq_natCast_iff ..).mpr (mod.trans (Nat.mod_eq_of_lt hc).symm)
    rcases nmod with l|l|l
    · rw [trans 0 (by decide) l]; exact ⟨0,by decide,by decide⟩
    · rw [trans 1 (by decide) l]; exact ⟨1,by decide,by decide⟩
    · rw [trans 5 (by decide) l]; exact ⟨4,by decide,by decide⟩
  obtain ⟨h,hit,regular⟩ := pick
  obtain ⟨u,ul,root⟩ := root_smooth (q:=7) (by decide) h a b n hit regular
  have tab : ∀ A B R : ZMod 5, ((R=0 ∧ (B=2 ∨ B=3)) ∨ (R=1 ∧ (B=1 ∨ B=4))) →
      ∃ j : Fin 3, (A+j.val*B)*(3*(A+j.val*B)-2)=R := by decide
  have cond : (((n:ZMod 5)=0 ∧ ((t:ZMod 5)=2 ∨ (t:ZMod 5)=3)) ∨
      ((n:ZMod 5)=1 ∧ ((t:ZMod 5)=1 ∨ (t:ZMod 5)=4))) := by
    have tr (v c : ℕ) (hc : c<5) (eq : v%5=c) : (v:ZMod 5) = c :=
      (ZMod.natCast_eq_natCast_iff ..).mpr (Eq.trans eq (Nat.mod_eq_of_lt hc).symm)
    rcases cl with ⟨hr,ht|ht⟩|⟨hr,ht|ht⟩
    · exact Or.inl ⟨tr n 0 (by decide) hr, Or.inl (tr t 2 (by decide) ht)⟩
    · exact Or.inl ⟨tr n 0 (by decide) hr, Or.inr (tr t 3 (by decide) ht)⟩
    · exact Or.inr ⟨tr n 1 (by decide) hr, Or.inl (tr t 1 (by decide) ht)⟩
    · exact Or.inr ⟨tr n 1 (by decide) hr, Or.inr (tr t 4 (by decide) ht)⟩
  obtain ⟨j,done⟩ := tab u t n cond
  have jt : j.val*t ≤ 2*t := Nat.mul_le_mul_right t (by omega)
  refine ⟨u+j.val*t,by change u+j.val*t < 3*t; change u<t at ul; omega,?_⟩
  have cop : Nat.Coprime 5 t := (((by decide : Nat.Coprime 5 2).mul_right
      ((by decide : Nat.Coprime 5 3).pow_right a)).mul_right ((by decide : Nat.Coprime 5 7).pow_right b))
  apply (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
  constructor
  · apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [cast_index]; simpa only [Nat.cast_add,Nat.cast_mul] using done
  · apply (ZMod.natCast_eq_natCast_iff ..).mp
    have old := (ZMod.natCast_eq_natCast_iff ..).mpr root
    change ((u*(3*u-2) : ℕ) : ZMod t) = n at old
    rw [cast_index] at old ⊢
    simpa only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero] using old


theorem five_sigma (a b : ℕ) : (∑ d ∈ (5*(2*3^a*7^b)).divisors, d) =
    18*(∑ i ∈ Finset.range (a+1), 3^i)*(∑ i ∈ Finset.range (b+1), 7^i) := by
  have A : Nat.Coprime 10 (3^a*7^b) := ((by decide : Nat.Coprime 10 3).pow_right a).mul_right
    ((by decide : Nat.Coprime 10 7).pow_right b)
  have B : Nat.Coprime (3^a) (7^b) := Nat.Coprime.pow a b (by decide)
  rw [show 5*(2*3^a*7^b)=10*(3^a*7^b) by ring,Nat.Coprime.sum_divisors_mul A,Nat.Coprime.sum_divisors_mul B,
    Nat.sum_divisors_prime_pow Nat.prime_three,Nat.sum_divisors_prime_pow (by decide : Nat.Prime 7),
    show (∑ d ∈ Nat.divisors 10,d)=18 by decide]
  ring

/-- A short interval for a octagonal index ensures the practical cofactor is positive and small. -/
theorem five_window (a b n : ℕ) (nmod : (n%7=0 ∨ n%7=1 ∨ n%7=5)) (ha : 7 ≤ 2*3^a) (base : 5 ≤ 2*3^a*7^b)
    (cl : (n%5=0 ∧ ((2*3^a*7^b)%5=2 ∨ (2*3^a*7^b)%5=3)) ∨
          (n%5=1 ∧ ((2*3^a*7^b)%5=1 ∨ (2*3^a*7^b)%5=4)))
    (lo : 27*(2*3^a*7^b)^2 ≤ n)
    (hi : n ≤ (5*(2*3^a*7^b))*(∑ d ∈ (5*(2*3^a*7^b)).divisors, d)) :
    n ∉ S := by
  let t := 2*3^a*7^b
  have ht : 0<t := by dsimp [t]; positivity
  obtain ⟨v,hv,hr⟩ := five_lift a b n nmod cl
  change v < 3*t at hv
  change 27*t^2 ≤ n at lo
  change n ≤ (5*t)*(∑ d ∈ (5*t).divisors, d) at hi
  have sq := Nat.pow_lt_pow_left hv (by decide : 2≠0)
  have pt : (v*(3*v-2)) < n := by
    have le : v*(3*v-2) ≤ v*(3*v) := Nat.mul_le_mul_left _ (Nat.sub_le ..)
    nlinarith only [le,lo,sq]
  have div : 5*t ∣ n-(v*(3*v-2)) := (Nat.modEq_iff_dvd' pt.le).mp hr
  obtain ⟨q,hq⟩ := div
  have E : 5*t*q + (v*(3*v-2)) = n := by omega
  have D := practical_smooth 7 a b (by decide) ha
  have sig : t ≤ ∑ d ∈ t.divisors,d := Finset.single_le_sum (f:=fun i : ℕ => i)
    (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ ht.ne')
  have D5 : IsPractical (5*t) := by
    rw [Nat.mul_comm]; exact practical_mul D (by decide) (by change 5≤t at base; omega)
  have qpos : 0<q := by
    cases q with
    | zero =>
      have bad : (v*(3*v-2))=n := by simpa using E
      exact (pt.ne bad).elim
    | succ q => exact Nat.succ_pos _
  have qle : q ≤ (∑ d ∈ (5*t).divisors,d) := Nat.le_of_mul_le_mul_left
    (le_trans (by omega : 5*t*q≤n) hi) (by positivity)
  exact fun failure => failure.2 ⟨5*t*q,v,practical_mul D5 qpos (by omega),E.symm⟩





private theorem nine_mod (h : ℕ) : 9^h%5=1 ∨ 9^h%5=4 := by
  induction h with
  | zero => decide
  | succ h ih => rw [pow_succ,Nat.mul_mod]; rcases ih with e|e <;> rw [e] <;> decide

/-- Multiplication by powers of nine preserves both the required pair spacing
and the lower bound on the divisor sum of each seed. -/
theorem scaled_window (a b s W h n : ℕ) (nmod : (n%7=0 ∨ n%7=1 ∨ n%7=5)) (ha : 7≤2*3^a) (base : 5 ≤ s) (shape : 2*3^a*7^b=s)
    (weight : (∑ d ∈ (5*s).divisors, d)=W)
    (cl : (n%5=0 ∧ (s%5=2 ∨ s%5=3)) ∨ (n%5=1 ∧ (s%5=1 ∨ s%5=4)))
    (low : 27*s^2*81^h≤n) (high : n≤5*s*W*81^h) : n ∉ S := by
  let z := 9^h
  have zpos : 0<z := by dsimp [z]; positivity
  have zmod := nine_mod h
  change z%5=1 ∨ z%5=4 at zmod
  have zs : z^2=81^h := by dsimp [z]; rw [← pow_mul,Nat.mul_comm h 2,pow_mul]; rfl
  have t : 2*3^(a+2*h)*7^b=z*s := by
    rw [pow_add,pow_mul,←shape]; dsimp [z]; ring
  apply five_window (a+2*h) b n nmod (ha.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by omega))))
  · rw [t]; exact base.trans (Nat.le_mul_of_pos_left _ zpos)
  · rw [t, Nat.mul_mod z s]
    rcases cl with ⟨N,S|S⟩|⟨N,S|S⟩ <;> rcases zmod with Z|Z <;> simp [N,S,Z]
  · rw [t]
    rw [←zs] at low
    convert low using 1; ring
  · rw [t]
    have H := sigma_mul_lower z (5*s) zpos (by omega)
    rw [weight,show z*(5*s)=5*(z*s) by ring] at H
    calc
      n ≤ 5*s*W*81^h := high
      _ = (5*(z*s))*(z*W) := by rw [←zs]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ H

private theorem annulus (A n : ℕ) (apos : 0<A) (large : A≤n) :
    ∃ h : ℕ, A*81^h≤n ∧ n < (81*A)*81^h := by
  let h := Nat.log 81 (n/A)
  have q : 0<n/A := Nat.div_pos large apos
  have L := Nat.pow_log_le_self 81 q.ne'
  have U := Nat.lt_pow_succ_log_self (by decide : 1<81) (n/A)
  refine ⟨h,?_,?_⟩
  · simpa [h,Nat.mul_comm] using (Nat.le_div_iff_mul_le apos).mp L
  · have B := (Nat.div_lt_iff_lt_mul apos).mp U
    change n < 81^(h+1)*A at B
    rw [pow_succ] at B
    convert B using 1; ring

theorem cover_0 (n : ℕ) (large : 1701319788 ≤ n) (nmod : n%7=0 ∨ n%7=1 ∨ n%7=5) (r : n%5=0) : n ∉ S := by
  obtain ⟨h,lower,upper⟩ := annulus 1701319788 n (by decide) large
  by_cases h0 : n≤4927354740*81^h
  · apply scaled_window 4 2 7938 124146 h n nmod (by decide) (by decide) (by decide)
    · rw [show 7938=2*3^4*7^2 by decide,five_sigma]; decide
    · exact Or.inl ⟨r,by decide⟩
    · change 1701319788*81^h ≤ n; omega
    · change n ≤ 4927354740*81^h; omega
  by_cases h1 : n≤11622024180*81^h
  · apply scaled_window 8 0 13122 177138 h n nmod (by decide) (by decide) (by decide)
    · rw [show 13122=2*3^8*7^0 by decide,five_sigma]; decide
    · exact Or.inl ⟨r,by decide⟩
    · change 4649045868*81^h ≤ n; omega
    · change n ≤ 11622024180*81^h; omega
  by_cases h2 : n≤26671680000*81^h
  · apply scaled_window 3 3 18522 288000 h n nmod (by decide) (by decide) (by decide)
    · rw [show 18522=2*3^3*7^3 by decide,five_sigma]; decide
    · exact Or.inl ⟨r,by decide⟩
    · change 9262741068*81^h ≤ n; omega
    · change n ≤ 26671680000*81^h; omega
  by_cases h3 : n≤72307468800*81^h
  · apply scaled_window 7 1 30618 472320 h n nmod (by decide) (by decide) (by decide)
    · rw [show 30618=2*3^7*7^1 by decide,five_sigma]; decide
    · exact Or.inl ⟨r,by decide⟩
    · change 25311471948*81^h ≤ n; omega
    · change n ≤ 72307468800*81^h; omega
  apply scaled_window 2 4 43218 655434 h n nmod (by decide) (by decide) (by decide)
  · rw [show 43218=2*3^2*7^4 by decide,five_sigma]; decide
  · exact Or.inl ⟨r,by decide⟩
  · change 50430479148*81^h ≤ n; omega
  · change n ≤ 141632733060*81^h; omega

theorem cover_1 (n : ℕ) (large : 15311878092 ≤ n) (nmod : n%7=0 ∨ n%7=1 ∨ n%7=5) (r : n%5=1) : n ∉ S := by
  obtain ⟨h,lower,upper⟩ := annulus 15311878092 n (by decide) large
  by_cases h0 : n≤44468358480*81^h
  · apply scaled_window 5 2 23814 373464 h n nmod (by decide) (by decide) (by decide)
    · rw [show 23814=2*3^5*7^2 by decide,five_sigma]; decide
    · exact Or.inr ⟨r,by decide⟩
    · change 15311878092*81^h ≤ n; omega
    · change n ≤ 44468358480*81^h; omega
  by_cases h1 : n≤104601760560*81^h
  · apply scaled_window 9 0 39366 531432 h n nmod (by decide) (by decide) (by decide)
    · rw [show 39366=2*3^9*7^0 by decide,five_sigma]; decide
    · exact Or.inr ⟨r,by decide⟩
    · change 41841412812*81^h ≤ n; omega
    · change n ≤ 104601760560*81^h; omega
  by_cases h2 : n≤242045496000*81^h
  · apply scaled_window 4 3 55566 871200 h n nmod (by decide) (by decide) (by decide)
    · rw [show 55566=2*3^4*7^3 by decide,five_sigma]; decide
    · exact Or.inr ⟨r,by decide⟩
    · change 83364669612*81^h ≤ n; omega
    · change n ≤ 242045496000*81^h; omega
  by_cases h3 : n≤650833354080*81^h
  · apply scaled_window 8 1 91854 1417104 h n nmod (by decide) (by decide) (by decide)
    · rw [show 91854=2*3^8*7^1 by decide,five_sigma]; decide
    · exact Or.inr ⟨r,by decide⟩
    · change 227803247532*81^h ≤ n; omega
    · change n ≤ 650833354080*81^h; omega
  apply scaled_window 3 4 129654 2016720 h n nmod (by decide) (by decide) (by decide)
  · rw [show 129654=2*3^3*7^4 by decide,five_sigma]; decide
  · exact Or.inr ⟨r,by decide⟩
  · change 453874312332*81^h ≤ n; omega
  · change n ≤ 1307379074400*81^h; omega

end PracticalOctagonal

namespace PracticalOctagonal
open OMA.S_oeis_a373610

/-- Four marked positions on a cycle with gaps at most L meet every run of
L consecutive positions. Repeated marks allow one or two roots as well. -/
theorem cycle_four (M L a b c d h : ℕ) (hh : h < M)
    (order : a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d < M)
    (gaps : b-a ≤ L ∧ c-b ≤ L ∧ d-c ≤ L ∧ M+a-d ≤ L) :
    ∃ j < L, h+j=a ∨ h+j=b ∨ h+j=c ∨ h+j=d ∨ h+j=M+a := by
  by_cases ha : h ≤ a
  · exact ⟨a-h,by omega,by omega⟩
  by_cases hb : h ≤ b
  · exact ⟨b-h,by omega,by omega⟩
  by_cases hc : h ≤ c
  · exact ⟨c-h,by omega,by omega⟩
  by_cases hd : h ≤ d
  · exact ⟨d-h,by omega,by omega⟩
  exact ⟨M+a-h,by omega,by omega⟩

theorem practical_powers {v : ℕ} (pr : IsPractical v) (q b : ℕ)
    (qpos : 0 < q) (small : q ≤ v+1) : IsPractical (v*q^b) := by
  induction b with
  | zero => simpa using pr
  | succ b ih =>
    rw [pow_succ,←Nat.mul_assoc]
    apply practical_mul ih qpos
    have one := Nat.le_mul_of_pos_right v (pow_pos qpos b)
    have H := Finset.single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self _ ih.1.ne')
    omega

theorem base_practical (a b c : ℕ) (ha : 1 ≤ a) : IsPractical ((2*3^a)*(5^b*7^c)) := by
  rw [←Nat.mul_assoc]
  have three : 3 ≤ 3^a := by simpa using Nat.pow_le_pow_right (by decide : 0<3) ha
  have first := practical_powers (practical_three a) 5 b (by decide) (by omega)
  apply practical_powers first 7 c (by decide)
  have := Nat.le_mul_of_pos_right (2*3^a) (show 0 < 5^b by positivity)
  omega

theorem base_sigma (a b c : ℕ) :
    (∑ i ∈ ((2*3^a)*(5^b*7^c)).divisors,i) =
       3*(∑ i ∈ Finset.range (a+1),3^i)*(∑ i ∈ Finset.range (b+1),5^i)*
         (∑ i ∈ Finset.range (c+1),7^i) := by
  have ca : (2*3^a).Coprime (5^b*7^c) :=
    (((by decide : Nat.Coprime 2 5).pow_right _).mul_right ((by decide : Nat.Coprime 2 7).pow_right _)).mul_left
      ((((by decide : Nat.Coprime 3 5).pow_right _).mul_right ((by decide : Nat.Coprime 3 7).pow_right _)).pow_left a)
  have cb : Nat.Coprime 2 (3^a) := (by decide : Nat.Coprime 2 3).pow_right _
  have cc : (5^b).Coprime (7^c) := Nat.Coprime.pow _ _ (by decide)
  rw [Nat.Coprime.sum_divisors_mul ca,Nat.Coprime.sum_divisors_mul cb,Nat.Coprime.sum_divisors_mul cc,
    Nat.sum_divisors_prime_pow Nat.prime_three,Nat.sum_divisors_prime_pow (by decide : Nat.Prime 5),
    Nat.sum_divisors_prime_pow (by decide : Nat.Prime 7),show (∑ i ∈ Nat.divisors 2,i)=3 by decide]
  ring

/-- A checkable scale interval: four specified roots modulo M suffice to
represent n as soon as the lower index and upper divisor-sum bounds overlap. -/
theorem interval_by_roots (a b c L t M r n s₀ s₁ s₂ s₃ : ℕ)
    (ha : 1 ≤ a) (shapeT : t=2*3^a) (shapeM : M=5^b*7^c)
    (same : n ≡ r [MOD M]) (order : s₀ ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ s₃ ∧ s₃ < M)
    (gaps : s₁-s₀ ≤ L ∧ s₂-s₁ ≤ L ∧ s₃-s₂ ≤ L ∧ M+s₀-s₃ ≤ L)
    (roots : (t*s₀)*(3*(t*s₀)-2) ≡ r [MOD M] ∧ (t*s₁)*(3*(t*s₁)-2) ≡ r [MOD M] ∧
             (t*s₂)*(3*(t*s₂)-2) ≡ r [MOD M] ∧ (t*s₃)*(3*(t*s₃)-2) ≡ r [MOD M])
    (low : 3*(L*t)^2 ≤ n)
    (high : n ≤ (t*M)*(3*(∑ i ∈ Finset.range (a+1),3^i)*(∑ i ∈ Finset.range (b+1),5^i)*
         (∑ i ∈ Finset.range (c+1),7^i))) : n ∉ S := by
  have tp : 0 < t := by rw [shapeT]; positivity
  have mp : 0 < M := by rw [shapeM]; positivity
  let : NeZero M := ⟨mp.ne'⟩
  have cop : t.Coprime M := by
    rw [shapeT,shapeM]
    exact (((by decide : Nat.Coprime 2 5).pow_right _).mul_right ((by decide : Nat.Coprime 2 7).pow_right _)).mul_left
      ((((by decide : Nat.Coprime 3 5).pow_right _).mul_right ((by decide : Nat.Coprime 3 7).pow_right _)).pow_left a)
  have rootBase : ∃ u < t, u*(3*u-2) ≡ n [MOD t] := by
    obtain ⟨x,hx⟩ := root_three a n
    have nt (z : ZMod 2) : z*(3*z-2)=z := by revert z; decide
    have parity : n*(3*n-2) ≡ n [MOD 2] := (ZMod.natCast_eq_natCast_iff ..).mp (by rw [cast_index,nt])
    rw [shapeT]
    let : NeZero (2*3^a) := ⟨by positivity⟩
    exact combine_roots _ _ n x n ((by decide : Nat.Coprime 2 3).pow_right _) parity hx
  obtain ⟨u,small,base⟩ := rootBase
  let v := ZMod.unitOfCoprime t cop
  let h := (↑v⁻¹*(u:ZMod M) : ZMod M).val
  have recover : (t:ZMod M)*(h:ZMod M)=u := by
    dsimp only [h]; rw [ZMod.natCast_zmod_val]
    change (v:ZMod M)*(↑v⁻¹*(u:ZMod M))=u
    rw [←mul_assoc,Units.mul_inv,one_mul]
  obtain ⟨j,jl,hit⟩ := cycle_four M L _ _ _ _ h (ZMod.val_lt _) order gaps
  let x := u+j*t
  have xx : x < L*t := by
    have z := Nat.mul_le_mul_right t (Nat.succ_le_of_lt jl)
    dsimp [x]; rw [Nat.succ_mul] at z; omega
  have xm : (x:ZMod M)=(t:ZMod M)*((h+j:ℕ):ZMod M) := by
    dsimp [x]; push_cast; rw [mul_add,recover]; ring
  have win : x*(3*x-2) ≡ n [MOD t*M] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
    constructor
    · apply (ZMod.natCast_eq_natCast_iff ..).mp
      have old := (ZMod.natCast_eq_natCast_iff ..).mpr base
      rw [cast_index] at old ⊢
      simpa only [x,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero] using old
    · apply Nat.ModEq.trans _ same.symm
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      have take (s : ℕ) (cert : (t*s)*(3*(t*s)-2) ≡ r [MOD M])
          (ident : (x:ZMod M)=(t:ZMod M)*s) :
          ((x*(3*x-2):ℕ):ZMod M)=r := by
        rw [cast_index,ident]
        have ok := (ZMod.natCast_eq_natCast_iff ..).mpr cert
        rw [cast_index,Nat.cast_mul] at ok
        exact ok
      rcases hit with H|H|H|H|H
      · exact take _ roots.1 (by rwa [H] at xm)
      · exact take _ roots.2.1 (by rwa [H] at xm)
      · exact take _ roots.2.2.1 (by rwa [H] at xm)
      · exact take _ roots.2.2.2 (by rwa [H] at xm)
      · apply take _ roots.1
        simpa only [H,Nat.cast_add,ZMod.natCast_self,zero_add] using xm
  have lt : x*(3*x-2)<n := by
    have sq := Nat.pow_lt_pow_left xx (by decide : 2≠0)
    have le := Nat.mul_le_mul_left x (Nat.sub_le (3*x) 2)
    nlinarith only [sq,low,le]
  obtain ⟨y,eq⟩ := (Nat.modEq_iff_dvd' lt.le).mp win
  have E : t*M*y+x*(3*x-2)=n := by omega
  have ypos : 0<y := by
    by_contra! bad
    have : y=0 := by omega
    simp [this] at E
    omega
  have practical : IsPractical (t*M) := by rw [shapeT,shapeM]; exact base_practical a b c ha
  rw [← base_sigma,←shapeT,←shapeM] at high
  have ybound := Nat.le_of_mul_le_mul_left (le_trans (by omega : t*M*y≤n) high) (Nat.mul_pos tp mp)
  exact fun failure => failure.2 ⟨t*M*y,x,practical_mul practical ypos (by omega),E.symm⟩

/-- A fixed index for one residue modulo 7350 covers the short common gap
between two scale intervals. -/
theorem fixed_gap (b c k u n : ℕ) (residue : n%7350=u)
    (lo : 10886401 ≤ n) (hi : n ≤ 11337407)
    (cert : let d := 6*(5^b*7^c)
            let Q := k*(3*k-2)
            d ∣ 7350 ∧ Q% d=u% d ∧ Q<10886401 ∧
              11337407 ≤ Q+d*(12*(∑ i ∈ Finset.range (b+1),5^i)*(∑ i ∈ Finset.range (c+1),7^i))) :
    n ∉ S := by
  let d := 6*(5^b*7^c)
  let Q := k*(3*k-2)
  obtain ⟨divides,hit,bottom,top⟩ := cert
  have cls : n ≡ u [MOD 7350] := (Nat.mod_modEq ..).symm.trans (residue ▸ Nat.ModEq.refl _)
  have eq : Q ≡ n [MOD d] := (show Q ≡ u [MOD d] from hit).trans (cls.of_dvd divides).symm
  have below : Q<n := lt_of_lt_of_le bottom lo
  obtain ⟨y,ye⟩ := (Nat.modEq_iff_dvd' below.le).mp eq
  have E : d*y+Q=n := by omega
  have dp : 0<d := by dsimp [d]; positivity
  have ypos : 0<y := by
    cases y with
    | zero => exact (below.ne (by simpa using E)).elim
    | succ y => exact Nat.succ_pos _
  have practical : IsPractical d := base_practical 1 b c (by decide)
  have sig := base_sigma 1 b c
  change (∑ i ∈ d.divisors,i) = 12*(∑ i ∈ Finset.range (b+1),5^i)*(∑ i ∈ Finset.range (c+1),7^i) at sig
  change 11337407 ≤ Q+d*_ at top
  rw [←sig] at top
  have bound : y ≤ ∑ i ∈ d.divisors,i := Nat.le_of_mul_le_mul_left (by omega : d*y ≤ d*_) dp
  exact fun wrong => wrong.2 ⟨d*y,k,practical_mul practical ypos (by omega),E.symm⟩

/-- An ordered list of verified intervals extends the covered initial segment
whenever the next interval meets, or starts next to, the current segment. -/
theorem chain_cover {α : Type} (lower upper : α → ℕ) (n : ℕ) (P : Prop)
    (rows : List α) (safe : ∀ x ∈ rows, lower x ≤ n → n ≤ upper x → P) (start : ℕ) :
    n ≤ rows.foldl (fun t x => if lower x ≤ t+1 then max t (upper x) else t) start →
      n ≤ start ∨ P := by
  induction rows generalizing start with
  | nil => exact fun h => Or.inl h
  | cons x xs ih =>
    intro h
    have next := ih (fun _ hx => safe _ (List.mem_cons_of_mem _ hx))
      (if lower x ≤ start+1 then max start (upper x) else start) h
    rcases next with H|result
    · by_cases low : lower x ≤ start+1
      · rw [if_pos low] at H
        by_cases old : n ≤ start
        · exact Or.inl old
        · exact Or.inr (safe x (List.mem_cons_self ..) (by omega) (by omega))
      · exact Or.inl (by simpa [low] using H)
    · exact Or.inr result

/-- A row contains its candidate interval, three exponents, the maximum gap,
and four root positions. A zero first exponent designates the separately
checked interval at the seven exceptional residues modulo 1225. -/
theorem check_catalog (r target n : ℕ)
    (rows : List ((ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)))
    (residue : n%1225=r) (start : 4005819 < n) (finish : n ≤ target)
    (special : r ∈ [40,110,285,840,845,1020,1090] →
      10886401 ≤ n → n ≤ 11337407 → n ∉ S) :
    let valid := fun row : (ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let ⟨⟨lo,hi⟩,a,b,c,L,s₀,s₁,s₂,s₃⟩ := row
      let t := 2*3^a
      let m := 5^b*7^c
      let Q := fun s => (t*s)*(3*(t*s)-2)
      if a=0 then decide (r ∈ [40,110,285,840,845,1020,1090] ∧ 10886401 ≤ lo ∧ hi ≤ 11337407)
      else decide (m ∣ 1225 ∧ s₀ ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ s₃ ∧ s₃ < m ∧
        s₁-s₀ ≤ L ∧ s₂-s₁ ≤ L ∧ s₃-s₂ ≤ L ∧ m+s₀-s₃ ≤ L ∧
        Q s₀%m=r%m ∧ Q s₁%m=r%m ∧ Q s₂%m=r%m ∧ Q s₃%m=r%m ∧
        3*(L*t)^2 ≤ lo ∧ hi ≤ (t*m)*(3*(∑ i ∈ Finset.range (a+1),3^i)*
           (∑ i ∈ Finset.range (b+1),5^i)*(∑ i ∈ Finset.range (c+1),7^i)))
    rows.all valid = true →
    target ≤ rows.foldl (fun t v => if v.1.1 ≤ t+1 then max t v.1.2 else t) 4005819 →
      n ∉ S := by
  dsimp only
  intro checked reached
  apply (chain_cover (fun x => x.1.1) (fun x => x.1.2) n (n ∉ S) rows ?_ 4005819
    (finish.trans reached)).resolve_left (by omega)
  rintro ⟨⟨lo,hi⟩,a,b,c,L,s₀,s₁,s₂,s₃⟩ belongs lower upper
  have H := List.all_eq_true.mp checked _ belongs
  by_cases zero : a=0
  · simp only [zero,if_pos,decide_eq_true_eq] at H
    exact special H.1 (H.2.1.trans lower) (upper.trans H.2.2)
  · simp only [if_neg zero,decide_eq_true_eq] at H
    obtain ⟨divides,o₀,o₁,o₂,o₃,g₀,g₁,g₂,g₃,q₀,q₁,q₂,q₃,low,high⟩ := H
    have cls : n ≡ r [MOD 1225] := by
      rw [←residue]; exact (Nat.mod_modEq ..).symm
    exact interval_by_roots a b c L _ _ r n _ _ _ _ (by omega) rfl rfl (cls.of_dvd divides)
      ⟨o₀,o₁,o₂,o₃⟩ ⟨g₀,g₁,g₂,g₃⟩ ⟨q₀,q₁,q₂,q₃⟩ (low.trans lower) (upper.trans high)

end PracticalOctagonal

namespace PracticalOctagonal
open OMA.S_oeis_a373610

private theorem patch_40 (n : ℕ) (residue : n%1225=40) (lo : 10886401 ≤ n) (hi : n ≤ 11337407) : n ∉ S := by
  let u := n%7350
  have reduction : u%1225=40 := by dsimp [u]; rwa [Nat.mod_mod_of_dvd n (by decide : 1225 ∣ 7350)]
  have bound : u < 7350 := Nat.mod_lt _ (by decide)
  have cases : u=40 ∨ u=1265 ∨ u=2490 ∨ u=3715 ∨ u=4940 ∨ u=6165 := by omega
  rcases cases with h|h|h|h|h|h
  · exact fixed_gap 2 2 4 40 n h lo hi (by decide)
  · exact fixed_gap 2 2 1229 1265 n h lo hi (by decide)
  · exact fixed_gap 1 2 1434 2490 n h lo hi (by decide)
  · exact fixed_gap 2 1 1705 3715 n h lo hi (by decide)
  · exact fixed_gap 1 2 1670 4940 n h lo hi (by decide)
  · exact fixed_gap 2 2 405 6165 n h lo hi (by decide)

private theorem patch_110 (n : ℕ) (residue : n%1225=110) (lo : 10886401 ≤ n) (hi : n ≤ 11337407) : n ∉ S := by
  let u := n%7350
  have reduction : u%1225=110 := by dsimp [u]; rwa [Nat.mod_mod_of_dvd n (by decide : 1225 ∣ 7350)]
  have bound : u < 7350 := Nat.mod_lt _ (by decide)
  have cases : u=110 ∨ u=1335 ∨ u=2560 ∨ u=3785 ∨ u=5010 ∨ u=6235 := by omega
  rcases cases with h|h|h|h|h|h
  · exact fixed_gap 2 2 1070 110 n h lo hi (by decide)
  · exact fixed_gap 2 1 1845 1335 n h lo hi (by decide)
  · exact fixed_gap 2 1 1714 2560 n h lo hi (by decide)
  · exact fixed_gap 1 2 1805 3785 n h lo hi (by decide)
  · exact fixed_gap 2 2 270 5010 n h lo hi (by decide)
  · exact fixed_gap 2 2 139 6235 n h lo hi (by decide)

private theorem patch_285 (n : ℕ) (residue : n%1225=285) (lo : 10886401 ≤ n) (hi : n ≤ 11337407) : n ∉ S := by
  let u := n%7350
  have reduction : u%1225=285 := by dsimp [u]; rwa [Nat.mod_mod_of_dvd n (by decide : 1225 ∣ 7350)]
  have bound : u < 7350 := Nat.mod_lt _ (by decide)
  have cases : u=285 ∨ u=1510 ∨ u=2735 ∨ u=3960 ∨ u=5185 ∨ u=6410 := by omega
  rcases cases with h|h|h|h|h|h
  · exact fixed_gap 1 2 1425 285 n h lo hi (by decide)
  · exact fixed_gap 1 2 1474 1510 n h lo hi (by decide)
  · exact fixed_gap 1 2 1385 2735 n h lo hi (by decide)
  · exact fixed_gap 1 2 1434 3960 n h lo hi (by decide)
  · exact fixed_gap 2 2 445 5185 n h lo hi (by decide)
  · exact fixed_gap 1 2 1670 6410 n h lo hi (by decide)

private theorem patch_840 (n : ℕ) (residue : n%1225=840) (lo : 10886401 ≤ n) (hi : n ≤ 11337407) : n ∉ S := by
  let u := n%7350
  have reduction : u%1225=840 := by dsimp [u]; rwa [Nat.mod_mod_of_dvd n (by decide : 1225 ∣ 7350)]
  have bound : u < 7350 := Nat.mod_lt _ (by decide)
  have cases : u=840 ∨ u=2065 ∨ u=3290 ∨ u=4515 ∨ u=5740 ∨ u=6965 := by omega
  rcases cases with h|h|h|h|h|h
  · exact fixed_gap 2 2 780 840 n h lo hi (by decide)
  · exact fixed_gap 2 2 805 2065 n h lo hi (by decide)
  · exact fixed_gap 2 2 854 3290 n h lo hi (by decide)
  · exact fixed_gap 1 2 1515 4515 n h lo hi (by decide)
  · exact fixed_gap 1 2 1540 5740 n h lo hi (by decide)
  · exact fixed_gap 1 2 1589 6965 n h lo hi (by decide)

private theorem patch_845 (n : ℕ) (residue : n%1225=845) (lo : 10886401 ≤ n) (hi : n ≤ 11337407) : n ∉ S := by
  let u := n%7350
  have reduction : u%1225=845 := by dsimp [u]; rwa [Nat.mod_mod_of_dvd n (by decide : 1225 ∣ 7350)]
  have bound : u < 7350 := Nat.mod_lt _ (by decide)
  have cases : u=845 ∨ u=2070 ∨ u=3295 ∨ u=4520 ∨ u=5745 ∨ u=6970 := by omega
  rcases cases with h|h|h|h|h|h
  · exact fixed_gap 2 2 515 845 n h lo hi (by decide)
  · exact fixed_gap 2 2 90 2070 n h lo hi (by decide)
  · exact fixed_gap 2 2 319 3295 n h lo hi (by decide)
  · exact fixed_gap 1 2 1364 4520 n h lo hi (by decide)
  · exact fixed_gap 2 2 1119 5745 n h lo hi (by decide)
  · exact fixed_gap 2 1 1840 6970 n h lo hi (by decide)

private theorem patch_1020 (n : ℕ) (residue : n%1225=1020) (lo : 10886401 ≤ n) (hi : n ≤ 11337407) : n ∉ S := by
  let u := n%7350
  have reduction : u%1225=1020 := by dsimp [u]; rwa [Nat.mod_mod_of_dvd n (by decide : 1225 ∣ 7350)]
  have bound : u < 7350 := Nat.mod_lt _ (by decide)
  have cases : u=1020 ∨ u=2245 ∨ u=3470 ∨ u=4695 ∨ u=5920 ∨ u=7145 := by omega
  rcases cases with h|h|h|h|h|h
  · exact fixed_gap 2 2 690 1020 n h lo hi (by decide)
  · exact fixed_gap 2 1 1819 2245 n h lo hi (by decide)
  · exact fixed_gap 2 2 494 3470 n h lo hi (by decide)
  · exact fixed_gap 1 2 1425 4695 n h lo hi (by decide)
  · exact fixed_gap 1 2 1474 5920 n h lo hi (by decide)
  · exact fixed_gap 1 2 1385 7145 n h lo hi (by decide)

private theorem patch_1090 (n : ℕ) (residue : n%1225=1090) (lo : 10886401 ≤ n) (hi : n ≤ 11337407) : n ∉ S := by
  let u := n%7350
  have reduction : u%1225=1090 := by dsimp [u]; rwa [Nat.mod_mod_of_dvd n (by decide : 1225 ∣ 7350)]
  have bound : u < 7350 := Nat.mod_lt _ (by decide)
  have cases : u=1090 ∨ u=2315 ∨ u=3540 ∨ u=4765 ∨ u=5990 ∨ u=7215 := by omega
  rcases cases with h|h|h|h|h|h
  · exact fixed_gap 2 2 580 1090 n h lo hi (by decide)
  · exact fixed_gap 2 2 629 2315 n h lo hi (by decide)
  · exact fixed_gap 1 2 1560 3540 n h lo hi (by decide)
  · exact fixed_gap 1 2 1495 4765 n h lo hi (by decide)
  · exact fixed_gap 1 2 1364 5990 n h lo hi (by decide)
  · exact fixed_gap 2 2 1005 7215 n h lo hi (by decide)

private theorem band_0 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=0) : n ∉ S := by
  apply check_catalog 0 1701319788 n [
    ((4005820,30466800),2,2,1,62,0,13,63,125),
    ((30466801,98794080),4,1,1,18,0,7,10,17),
    ((98794081,281232000),3,2,1,79,0,21,100,121),
    ((281232001,1519531650),2,2,2,412,0,363,588,1000),
    ((1519531651,1701319788),4,1,2,122,0,122,147,220)] residue start finish (fun m => ((by decide : (0:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=1) : n ∉ S := by
  apply check_catalog 1 15311878092 n [
    ((4005820,30466800),2,2,1,51,32,81,107,156),
    ((30466801,98794080),4,1,1,14,8,9,23,29),
    ((98794081,542959200),3,1,2,95,59,62,157,209),
    ((542959201,1519531650),2,2,2,726,382,431,1157,1206),
    ((1519531651,8031713760),6,1,1,11,1,11,22,32),
    ((8031713761,15311878092),5,1,2,82,61,143,208,241)] residue start finish (fun m => ((by decide : (1:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_5 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=5) : n ∉ S := by
  apply check_catalog 5 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,58820580),2,1,2,80,50,68,148,215),
    ((58820581,281232000),3,2,1,50,40,81,131,165),
    ((281232001,891596160),5,1,1,11,9,20,30,34),
    ((891596161,1701319788),4,1,2,98,60,62,160,207)] residue start finish (fun m => ((by decide : (5:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_15 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=15) : n ∉ S := by
  apply check_catalog 15 1701319788 n [
    ((4005820,10886400),3,1,1,11,6,10,20,31),
    ((10886401,30466800),2,2,1,93,53,60,128,135),
    ((30466801,98794080),4,1,1,13,2,15,22,30),
    ((98794081,281232000),3,2,1,94,20,45,76,101),
    ((281232001,1701319788),4,2,1,50,15,65,92,142)] residue start finish (fun m => ((by decide : (15:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_21 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=21) : n ∉ S := by
  apply check_catalog 21 15311878092 n [
    ((4005820,6032880),1,1,2,137,123,133,221,231),
    ((6032881,10886400),3,1,1,23,2,7,9,14),
    ((10886401,98794080),4,1,1,11,3,14,24,28),
    ((98794081,542959200),3,1,2,98,42,79,177,189),
    ((542959201,1519531650),2,2,2,454,371,567,1021,1217),
    ((1519531651,14026446000),3,2,2,343,189,532,814,1157),
    ((14026446001,15311878092),5,1,2,132,21,36,168,183)] residue start finish (fun m => ((by decide : (21:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_26 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=26) : n ∉ S := by
  apply check_catalog 26 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,58820580),2,1,2,81,26,92,141,222),
    ((58820581,98794080),4,1,1,16,4,13,18,34),
    ((98794081,542959200),3,1,2,98,47,74,172,194),
    ((542959201,1291204800),7,1,0,3,2,4,4,4),
    ((1291204801,8031713760),6,1,1,14,2,16,17,31),
    ((8031713761,15311878092),5,1,2,95,76,128,223,226)] residue start finish (fun m => ((by decide : (26:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_35 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=35) : n ∉ S := by
  apply check_catalog 35 1701319788 n [
    ((4005820,10886400),3,1,1,16,0,16,21,30),
    ((10886401,58820580),2,1,2,90,55,63,153,210),
    ((58820581,143423460),6,1,0,3,0,3,3,3),
    ((143423461,891596160),5,1,1,14,0,14,15,29),
    ((891596161,1701319788),4,2,1,87,10,35,122,147)] residue start finish (fun m => ((by decide : (35:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_36 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=36) : n ∉ S := by
  apply check_catalog 36 15311878092 n [
    ((4005820,10886400),3,1,1,18,17,24,27,34),
    ((10886401,30466800),2,2,1,86,37,51,137,151),
    ((30466801,98794080),4,1,1,14,8,9,23,29),
    ((98794081,281232000),3,2,1,87,17,104,129,167),
    ((281232001,542959200),3,1,2,122,24,97,122,244),
    ((542959201,1519531650),2,2,2,611,487,562,1026,1101),
    ((1519531651,8031713760),6,1,1,11,1,11,22,32),
    ((8031713761,15311878092),5,2,1,93,31,38,131,138)] residue start finish (fun m => ((by decide : (36:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_40 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=40) : n ∉ S := by
  apply check_catalog 40 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,11337407),0,0,0,0,0,0,0,0),
    ((11337408,29719872),5,0,1,4,2,6,6,6),
    ((29719873,58820580),2,1,2,122,120,145,218,243),
    ((58820581,281232000),3,2,1,69,26,95,145,151),
    ((281232001,891596160),5,1,1,11,9,20,30,34),
    ((891596161,1701319788),4,2,1,75,67,90,165,167)] residue start finish (fun _ => patch_40 n residue)
  · decide +kernel
  · decide +kernel

private theorem band_50 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=50) : n ∉ S := by
  apply check_catalog 50 1701319788 n [
    ((4005820,30466800),2,2,1,63,25,88,100,163),
    ((30466801,98794080),4,1,1,13,2,15,22,30),
    ((98794081,542959200),3,1,2,101,10,111,160,206),
    ((542959201,1519531650),2,2,2,450,88,275,725,863),
    ((1519531651,1701319788),4,1,2,97,37,85,135,232)] residue start finish (fun m => ((by decide : (50:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_56 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=56) : n ∉ S := by
  apply check_catalog 56 15311878092 n [
    ((4005820,6032880),1,1,2,102,28,81,126,228),
    ((6032881,30466800),2,2,1,69,41,91,97,147),
    ((30466801,98794080),4,1,1,11,3,14,24,28),
    ((98794081,281232000),3,2,1,75,49,72,147,149),
    ((281232001,1519531650),2,2,2,456,91,272,566,1022),
    ((1519531651,4927354740),4,1,2,116,3,119,168,199),
    ((4927354741,8031713760),6,1,1,16,7,12,21,26),
    ((8031713761,15311878092),5,1,2,92,1,56,148,203)] residue start finish (fun m => ((by decide : (56:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_61 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=61) : n ∉ S := by
  apply check_catalog 61 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,15921360),5,1,0,3,1,3,3,3),
    ((15921361,29719872),5,0,1,4,2,6,6,6),
    ((29719873,98794080),4,1,1,16,4,13,18,34),
    ((98794081,542959200),3,1,2,85,54,67,152,214),
    ((542959201,2552180400),4,2,1,79,18,39,118,139),
    ((2552180401,8031713760),6,1,1,14,2,16,17,31),
    ((8031713761,15311878092),5,1,2,102,6,51,153,198)] residue start finish (fun m => ((by decide : (61:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_70 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=70) : n ∉ S := by
  apply check_catalog 70 1701319788 n [
    ((4005820,10886400),3,1,1,16,0,16,21,30),
    ((10886401,58820580),2,1,2,85,28,90,175,188),
    ((58820581,281232000),3,2,1,51,35,86,135,161),
    ((281232001,1519531650),2,2,2,503,433,580,1008,1155),
    ((1519531651,1701319788),4,1,2,102,10,112,157,210)] residue start finish (fun m => ((by decide : (70:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_71 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=71) : n ∉ S := by
  apply check_catalog 71 15311878092 n [
    ((4005820,10886400),3,1,1,18,17,24,27,34),
    ((10886401,58820580),2,1,2,86,16,102,151,212),
    ((58820581,155849400),1,2,2,575,538,551,1126,1188),
    ((155849401,542959200),3,1,2,102,34,87,132,234),
    ((542959201,2552180400),4,2,1,69,44,113,163,169),
    ((2552180401,8031713760),6,1,1,11,1,11,22,32),
    ((8031713761,15311878092),5,2,1,75,73,96,171,173)] residue start finish (fun m => ((by decide : (71:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_75 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=75) : n ∉ S := by
  apply check_catalog 75 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,58820580),2,1,2,98,43,75,173,190),
    ((58820581,542959200),3,1,2,76,25,96,145,221),
    ((542959201,1519531650),2,2,2,375,75,288,663,925),
    ((1519531651,1701319788),6,1,1,13,3,10,23,30)] residue start finish (fun m => ((by decide : (75:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_85 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=85) : n ∉ S := by
  apply check_catalog 85 1701319788 n [
    ((4005820,30466800),2,2,1,58,23,65,123,165),
    ((30466801,98794080),4,1,1,13,2,15,22,30),
    ((98794081,155849400),1,2,2,951,20,69,1020,1069),
    ((155849401,267723792),6,0,1,4,1,4,4,4),
    ((267723793,891596160),5,1,1,16,5,10,19,24),
    ((891596161,1701319788),4,1,2,90,57,65,155,212)] residue start finish (fun m => ((by decide : (85:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_91 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=91) : n ∉ S := by
  apply check_catalog 91 15311878092 n [
    ((4005820,30466800),2,2,1,50,27,77,111,161),
    ((30466801,98794080),4,1,1,11,3,14,24,28),
    ((98794081,542959200),3,1,2,98,37,84,182,184),
    ((542959201,4927354740),4,1,2,81,28,94,143,224),
    ((4927354741,15311878092),5,2,1,83,1,43,126,168)] residue start finish (fun m => ((by decide : (91:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_96 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=96) : n ∉ S := by
  apply check_catalog 96 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,58820580),2,1,2,101,36,82,131,232),
    ((58820581,155849400),1,2,2,450,1,451,638,1088),
    ((155849401,542959200),3,1,2,97,12,109,159,207),
    ((542959201,2552180400),4,2,1,56,13,69,88,144),
    ((2552180401,8031713760),6,1,1,14,2,16,17,31),
    ((8031713761,15311878092),5,1,2,87,23,83,121,181)] residue start finish (fun m => ((by decide : (96:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_105 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=105) : n ∉ S := by
  apply check_catalog 105 1701319788 n [
    ((4005820,30466800),2,2,1,50,20,70,118,168),
    ((30466801,98794080),4,1,1,18,0,7,10,17),
    ((98794081,281232000),3,2,1,75,56,65,140,156),
    ((281232001,891596160),5,1,1,14,0,14,15,29),
    ((891596161,1701319788),4,1,2,80,52,70,150,217)] residue start finish (fun m => ((by decide : (105:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_106 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=106) : n ∉ S := by
  apply check_catalog 106 15311878092 n [
    ((4005820,30466800),2,2,1,56,16,72,116,172),
    ((30466801,98794080),4,1,1,14,8,9,23,29),
    ((98794081,542959200),3,1,2,98,52,69,167,199),
    ((542959201,4927354740),4,1,2,76,23,99,148,219),
    ((4927354741,15311878092),5,2,1,72,33,61,108,136)] residue start finish (fun m => ((by decide : (106:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_110 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=110) : n ∉ S := by
  apply check_catalog 110 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,11337407),0,0,0,0,0,0,0,0),
    ((11337408,30466800),2,2,1,108,15,40,148,173),
    ((30466801,58820580),2,1,2,137,5,15,103,113),
    ((58820581,143423460),6,1,0,3,0,3,3,3),
    ((143423461,891596160),5,1,1,11,9,20,30,34),
    ((891596161,1701319788),4,1,2,98,55,67,165,202)] residue start finish (fun _ => patch_110 n residue)
  · decide +kernel
  · decide +kernel

private theorem band_120 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=120) : n ∉ S := by
  apply check_catalog 120 1701319788 n [
    ((4005820,10886400),3,1,1,11,6,10,20,31),
    ((10886401,58820580),2,1,2,98,53,65,163,200),
    ((58820581,155849400),1,2,2,441,440,649,1090,1224),
    ((155849401,411301800),5,2,0,14,4,15,15,15),
    ((411301801,1519531650),2,2,2,478,408,555,1033,1180),
    ((1519531651,1701319788),4,1,2,132,127,142,225,240)] residue start finish (fun m => ((by decide : (120:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_126 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=126) : n ∉ S := by
  apply check_catalog 126 15311878092 n [
    ((4005820,6032880),1,1,2,98,46,63,161,193),
    ((6032881,58820580),2,1,2,76,21,97,146,217),
    ((58820581,281232000),3,2,1,58,2,44,77,119),
    ((281232001,891596160),5,1,1,13,1,8,21,28),
    ((891596161,4927354740),4,1,2,101,38,84,133,234),
    ((4927354741,15311878092),5,2,1,62,28,78,91,141)] residue start finish (fun m => ((by decide : (126:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_131 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=131) : n ∉ S := by
  apply check_catalog 131 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,30466800),2,2,1,94,22,47,141,166),
    ((30466801,281232000),3,2,1,50,47,74,124,172),
    ((281232001,891596160),5,1,1,18,6,13,16,23),
    ((891596161,2552180400),4,2,1,75,74,83,158,174),
    ((2552180401,8031713760),6,1,1,14,2,16,17,31),
    ((8031713761,15311878092),5,1,2,80,13,93,111,191)] residue start finish (fun m => ((by decide : (131:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_140 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=140) : n ∉ S := by
  apply check_catalog 140 1701319788 n [
    ((4005820,10886400),3,1,1,16,0,16,21,30),
    ((10886401,58820580),2,1,2,92,13,105,160,203),
    ((58820581,281232000),3,2,1,56,51,70,126,170),
    ((281232001,891596160),5,1,1,14,0,14,15,29),
    ((891596161,1701319788),4,1,2,98,45,77,175,192)] residue start finish (fun m => ((by decide : (140:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_141 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=141) : n ∉ S := by
  apply check_catalog 141 15311878092 n [
    ((4005820,10886400),3,1,1,18,17,24,27,34),
    ((10886401,30466800),2,2,1,75,2,11,86,102),
    ((30466801,98794080),4,1,1,14,8,9,23,29),
    ((98794081,542959200),3,1,2,87,17,104,164,202),
    ((542959201,2552180400),4,2,1,76,29,78,79,128),
    ((2552180401,15311878092),5,2,1,58,26,68,101,143)] residue start finish (fun m => ((by decide : (141:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_145 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=145) : n ∉ S := by
  apply check_catalog 145 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,58820580),2,1,2,95,33,85,180,183),
    ((58820581,281232000),3,2,1,76,11,60,61,110),
    ((281232001,1701319788),4,2,1,58,20,62,95,137)] residue start finish (fun m => ((by decide : (145:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_155 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=155) : n ∉ S := by
  apply check_catalog 155 1701319788 n [
    ((4005820,10886400),3,1,1,11,6,10,20,31),
    ((10886401,58820580),2,1,2,98,58,60,158,205),
    ((58820581,542959200),3,1,2,81,20,101,150,216),
    ((542959201,891596160),5,1,1,16,5,10,19,24),
    ((891596161,1701319788),4,1,2,98,50,72,170,197)] residue start finish (fun m => ((by decide : (155:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_161 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=161) : n ∉ S := by
  apply check_catalog 161 15311878092 n [
    ((4005820,6032880),1,1,2,95,53,56,151,203),
    ((6032881,10886400),3,1,1,23,2,7,9,14),
    ((10886401,98794080),4,1,1,11,3,14,24,28),
    ((98794081,542959200),3,1,2,82,44,77,142,224),
    ((542959201,1519531650),2,2,2,636,426,476,1112,1162),
    ((1519531651,4927354740),4,1,2,136,129,178,189,238),
    ((4927354741,14026446000),3,2,2,425,142,567,779,1204),
    ((14026446001,15311878092),5,1,2,127,43,63,141,161)] residue start finish (fun m => ((by decide : (161:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_166 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=166) : n ∉ S := by
  apply check_catalog 166 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,30466800),2,2,1,66,36,61,127,152),
    ((30466801,98794080),4,1,1,16,4,13,18,34),
    ((98794081,281232000),3,2,1,97,12,109,137,159),
    ((281232001,2552180400),4,2,1,51,4,53,104,153),
    ((2552180401,8031713760),6,1,1,14,2,16,17,31),
    ((8031713761,14026446000),3,2,2,853,487,634,712,859),
    ((14026446001,15311878092),5,1,2,122,16,41,163,188)] residue start finish (fun m => ((by decide : (166:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_175 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=175) : n ∉ S := by
  apply check_catalog 175 1701319788 n [
    ((4005820,30466800),2,2,1,62,0,13,63,125),
    ((30466801,155849400),1,2,2,375,14,389,700,1075),
    ((155849401,891596160),5,1,1,14,0,14,15,29),
    ((891596161,1701319788),4,1,2,95,35,87,182,185)] residue start finish (fun m => ((by decide : (175:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_176 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=176) : n ∉ S := by
  apply check_catalog 176 15311878092 n [
    ((4005820,30466800),2,2,1,51,32,81,107,156),
    ((30466801,98794080),4,1,1,14,8,9,23,29),
    ((98794081,155849400),1,2,2,678,271,418,671,818),
    ((155849401,411301800),5,2,0,13,3,16,16,16),
    ((411301801,891596160),5,1,1,23,3,26,31,33),
    ((891596161,8031713760),6,1,1,11,1,11,22,32),
    ((8031713761,15311878092),5,1,2,98,96,108,206,243)] residue start finish (fun m => ((by decide : (176:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_180 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=180) : n ∉ S := by
  apply check_catalog 180 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,58820580),2,1,2,102,8,110,155,208),
    ((58820581,281232000),3,2,1,50,40,81,131,165),
    ((281232001,891596160),5,1,1,11,9,20,30,34),
    ((891596161,1701319788),4,2,1,72,27,55,102,130)] residue start finish (fun m => ((by decide : (180:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_190 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=190) : n ∉ S := by
  apply check_catalog 190 1701319788 n [
    ((4005820,10886400),3,1,1,11,6,10,20,31),
    ((10886401,58820580),2,1,2,82,18,100,165,198),
    ((58820581,143423460),6,1,0,3,0,3,3,3),
    ((143423461,281232000),3,2,1,94,20,45,76,101),
    ((281232001,1701319788),4,2,1,50,15,65,92,142)] residue start finish (fun m => ((by decide : (190:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_196 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=196) : n ∉ S := by
  apply check_catalog 196 15311878092 n [
    ((4005820,6032880),1,1,2,87,11,98,158,196),
    ((6032881,18098640),3,0,2,26,0,23,23,23),
    ((18098641,98794080),4,1,1,11,3,14,24,28),
    ((98794081,542959200),3,1,2,75,49,72,147,219),
    ((542959201,1291204800),7,1,0,3,2,4,4,4),
    ((1291204801,2552180400),4,2,1,94,38,63,94,119),
    ((2552180401,15311878092),5,2,1,50,21,71,98,148)] residue start finish (fun m => ((by decide : (196:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_201 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=201) : n ∉ S := by
  apply check_catalog 201 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,30466800),2,2,1,101,57,82,106,131),
    ((30466801,98794080),4,1,1,16,4,13,18,34),
    ((98794081,542959200),3,1,2,92,39,82,137,229),
    ((542959201,1291204800),7,1,0,3,2,4,4,4),
    ((1291204801,8031713760),6,1,1,14,2,16,17,31),
    ((8031713761,15311878092),5,1,2,98,86,118,216,233)] residue start finish (fun m => ((by decide : (201:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_210 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=210) : n ∉ S := by
  apply check_catalog 210 1701319788 n [
    ((4005820,10886400),3,1,1,16,0,16,21,30),
    ((10886401,58820580),2,1,2,97,35,83,133,230),
    ((58820581,143423460),6,1,0,3,0,3,3,3),
    ((143423461,891596160),5,1,1,14,0,14,15,29),
    ((891596161,1701319788),4,1,2,87,42,80,140,227)] residue start finish (fun m => ((by decide : (210:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_211 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=211) : n ∉ S := by
  apply check_catalog 211 15311878092 n [
    ((4005820,10886400),3,1,1,18,17,24,27,34),
    ((10886401,30466800),2,2,1,86,37,51,137,151),
    ((30466801,155849400),1,2,2,392,111,503,586,978),
    ((155849401,542959200),3,1,2,80,27,94,174,192),
    ((542959201,1519531650),2,2,2,436,37,326,576,1012),
    ((1519531651,14026446000),3,2,2,325,192,517,829,1154),
    ((14026446001,15311878092),7,1,1,13,12,19,27,34)] residue start finish (fun m => ((by decide : (211:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_215 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=215) : n ∉ S := by
  apply check_catalog 215 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,58820580),2,1,2,87,40,78,138,225),
    ((58820581,281232000),3,2,1,69,26,95,145,151),
    ((281232001,1519531650),2,2,2,343,78,285,628,960),
    ((1519531651,1701319788),6,1,1,13,3,10,23,30)] residue start finish (fun m => ((by decide : (215:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_225 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=225) : n ∉ S := by
  apply check_catalog 225 1701319788 n [
    ((4005820,30466800),2,2,1,63,25,88,100,163),
    ((30466801,155849400),1,2,2,400,75,475,614,1014),
    ((155849401,1519531650),2,2,2,362,25,338,613,975),
    ((1519531651,1701319788),4,1,2,85,30,92,177,190)] residue start finish (fun m => ((by decide : (225:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_231 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=231) : n ∉ S := by
  apply check_catalog 231 15311878092 n [
    ((4005820,6032880),1,1,2,122,18,91,116,238),
    ((6032881,30466800),2,2,1,69,41,91,97,147),
    ((30466801,98794080),4,1,1,11,3,14,24,28),
    ((98794081,281232000),3,2,1,75,49,72,147,149),
    ((281232001,1519531650),2,2,2,531,447,741,847,1141),
    ((1519531651,2552180400),4,2,1,66,24,49,108,133),
    ((2552180401,8031713760),6,1,1,16,7,12,21,26),
    ((8031713761,15311878092),5,1,2,85,71,133,218,231)] residue start finish (fun m => ((by decide : (231:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_236 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=236) : n ∉ S := by
  apply check_catalog 236 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,15921360),5,1,0,3,1,3,3,3),
    ((15921361,29719872),5,0,1,4,2,6,6,6),
    ((29719873,98794080),4,1,1,16,4,13,18,34),
    ((98794081,542959200),3,1,2,90,32,89,179,187),
    ((542959201,2552180400),4,2,1,79,18,39,118,139),
    ((2552180401,14026446000),3,2,2,400,179,579,767,1167),
    ((14026446001,15311878092),5,1,2,137,48,58,146,156)] residue start finish (fun m => ((by decide : (236:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_245 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=245) : n ∉ S := by
  apply check_catalog 245 1701319788 n [
    ((4005820,10886400),3,1,1,16,0,16,21,30),
    ((10886401,30466800),2,2,1,97,55,83,105,133),
    ((30466801,281232000),3,2,1,51,35,86,135,161),
    ((281232001,891596160),5,1,1,14,0,14,15,29),
    ((891596161,1519531650),2,2,2,853,608,755,833,980),
    ((1519531651,1701319788),4,1,2,122,0,122,147,220)] residue start finish (fun m => ((by decide : (245:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_246 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=246) : n ∉ S := by
  apply check_catalog 246 15311878092 n [
    ((4005820,10886400),3,1,1,18,17,24,27,34),
    ((10886401,30466800),2,2,1,79,46,67,121,142),
    ((30466801,155849400),1,2,2,512,188,313,776,901),
    ((155849401,542959200),3,1,2,95,59,62,157,209),
    ((542959201,2552180400),4,2,1,69,44,113,163,169),
    ((2552180401,8031713760),6,1,1,11,1,11,22,32),
    ((8031713761,15311878092),5,1,2,82,61,143,208,241)] residue start finish (fun m => ((by decide : (246:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_250 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=250) : n ∉ S := by
  apply check_catalog 250 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,58820580),2,1,2,80,50,68,148,215),
    ((58820581,155849400),1,2,2,436,150,400,689,939),
    ((155849401,1519531650),2,2,2,325,50,313,638,950),
    ((1519531651,1701319788),6,1,1,13,3,10,23,30)] residue start finish (fun m => ((by decide : (250:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_260 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=260) : n ∉ S := by
  apply check_catalog 260 1701319788 n [
    ((4005820,30466800),2,2,1,58,23,65,123,165),
    ((30466801,98794080),4,1,1,13,2,15,22,30),
    ((98794081,155849400),1,2,2,701,145,194,895,944),
    ((155849401,542959200),3,1,2,116,45,76,125,241),
    ((542959201,1701319788),4,2,1,62,22,72,85,135)] residue start finish (fun m => ((by decide : (260:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_266 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=266) : n ∉ S := by
  apply check_catalog 266 15311878092 n [
    ((4005820,30466800),2,2,1,50,27,77,111,161),
    ((30466801,98794080),4,1,1,11,3,14,24,28),
    ((98794081,542959200),3,1,2,98,42,79,177,189),
    ((542959201,1519531650),2,2,2,441,77,286,727,861),
    ((1519531651,3705106050),6,2,0,14,6,17,17,17),
    ((3705106051,14026446000),3,2,2,478,287,434,912,1059),
    ((14026446001,15311878092),5,1,2,132,21,36,168,183)] residue start finish (fun m => ((by decide : (266:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_271 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=271) : n ∉ S := by
  apply check_catalog 271 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,58820580),2,1,2,81,26,92,141,222),
    ((58820581,155849400),1,2,2,537,176,276,813,913),
    ((155849401,542959200),3,1,2,98,47,74,172,194),
    ((542959201,2552180400),4,2,1,56,13,69,88,144),
    ((2552180401,8031713760),6,1,1,14,2,16,17,31),
    ((8031713761,15311878092),5,1,2,95,76,128,223,226)] residue start finish (fun m => ((by decide : (271:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_280 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=280) : n ∉ S := by
  apply check_catalog 280 1701319788 n [
    ((4005820,30466800),2,2,1,50,20,70,118,168),
    ((30466801,98794080),4,1,1,18,0,7,10,17),
    ((98794081,281232000),3,2,1,75,56,65,140,156),
    ((281232001,891596160),5,1,1,14,0,14,15,29),
    ((891596161,1519531650),2,2,2,727,545,643,945,1043),
    ((1519531651,1701319788),4,1,2,137,7,17,105,115)] residue start finish (fun m => ((by decide : (280:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_281 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=281) : n ∉ S := by
  apply check_catalog 281 15311878092 n [
    ((4005820,30466800),2,2,1,56,16,72,116,172),
    ((30466801,98794080),4,1,1,14,8,9,23,29),
    ((98794081,281232000),3,2,1,73,24,97,122,174),
    ((281232001,2552180400),4,2,1,50,8,58,99,149),
    ((2552180401,8031713760),6,1,1,11,1,11,22,32),
    ((8031713761,15311878092),5,2,1,72,33,61,108,136)] residue start finish (fun m => ((by decide : (281:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_285 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=285) : n ∉ S := by
  apply check_catalog 285 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,11337407),0,0,0,0,0,0,0,0),
    ((11337408,30466800),2,2,1,108,15,40,148,173),
    ((30466801,58820580),2,1,2,122,120,145,218,243),
    ((58820581,143423460),6,1,0,3,0,3,3,3),
    ((143423461,891596160),5,1,1,11,9,20,30,34),
    ((891596161,1701319788),4,2,1,63,60,97,160,172)] residue start finish (fun _ => patch_285 n residue)
  · decide +kernel
  · decide +kernel

private theorem band_295 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=295) : n ∉ S := by
  apply check_catalog 295 1701319788 n [
    ((4005820,10886400),3,1,1,11,6,10,20,31),
    ((10886401,30466800),2,2,1,72,30,58,130,158),
    ((30466801,98794080),4,1,1,13,2,15,22,30),
    ((98794081,542959200),3,1,2,101,10,111,160,206),
    ((542959201,1701319788),4,2,1,83,37,120,162,170)] residue start finish (fun m => ((by decide : (295:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_301 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=301) : n ∉ S := by
  apply check_catalog 301 15311878092 n [
    ((4005820,6032880),1,1,2,102,28,81,126,228),
    ((6032881,30466800),2,2,1,76,6,7,56,132),
    ((30466801,281232000),3,2,1,58,2,44,77,119),
    ((281232001,891596160),5,1,1,13,1,8,21,28),
    ((891596161,1519531650),2,2,2,701,532,581,1007,1056),
    ((1519531651,4927354740),4,1,2,116,3,119,168,199),
    ((4927354741,15311878092),5,2,1,62,28,78,91,141)] residue start finish (fun m => ((by decide : (301:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_306 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=306) : n ∉ S := by
  apply check_catalog 306 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,30466800),2,2,1,94,22,47,141,166),
    ((30466801,281232000),3,2,1,50,47,74,124,172),
    ((281232001,1519531650),2,2,2,431,397,691,897,1191),
    ((1519531651,8031713760),6,1,1,14,2,16,17,31),
    ((8031713761,15311878092),5,1,2,102,6,51,153,198)] residue start finish (fun m => ((by decide : (306:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_315 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=315) : n ∉ S := by
  apply check_catalog 315 1701319788 n [
    ((4005820,10886400),3,1,1,16,0,16,21,30),
    ((10886401,58820580),2,1,2,85,28,90,175,188),
    ((58820581,281232000),3,2,1,56,51,70,126,170),
    ((281232001,1519531650),2,2,2,343,28,335,678,910),
    ((1519531651,1701319788),3,2,2,331,226,520,826,1120)] residue start finish (fun m => ((by decide : (315:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_316 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=316) : n ∉ S := by
  apply check_catalog 316 15311878092 n [
    ((4005820,10886400),3,1,1,18,17,24,27,34),
    ((10886401,58820580),2,1,2,86,16,102,151,212),
    ((58820581,155849400),1,2,2,552,208,306,783,881),
    ((155849401,542959200),3,1,2,102,34,87,132,234),
    ((542959201,2552180400),4,2,1,76,29,78,79,128),
    ((2552180401,15311878092),5,2,1,58,26,68,101,143)] residue start finish (fun m => ((by decide : (316:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_320 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=320) : n ∉ S := by
  apply check_catalog 320 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,58820580),2,1,2,98,43,75,173,190),
    ((58820581,542959200),3,1,2,76,25,96,145,221),
    ((542959201,1701319788),4,2,1,58,20,62,95,137)] residue start finish (fun m => ((by decide : (320:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_330 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=330) : n ∉ S := by
  apply check_catalog 330 1701319788 n [
    ((4005820,10886400),3,1,1,11,6,10,20,31),
    ((10886401,58820580),2,1,2,75,23,95,170,193),
    ((58820581,281232000),3,2,1,66,6,31,90,115),
    ((281232001,891596160),5,1,1,16,5,10,19,24),
    ((891596161,1701319788),4,1,2,90,57,65,155,212)] residue start finish (fun m => ((by decide : (330:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_336 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=336) : n ∉ S := by
  apply check_catalog 336 15311878092 n [
    ((4005820,6032880),1,1,2,80,21,88,168,186),
    ((6032881,10886400),3,1,1,23,2,7,9,14),
    ((10886401,98794080),4,1,1,11,3,14,24,28),
    ((98794081,542959200),3,1,2,98,37,84,182,184),
    ((542959201,4927354740),4,1,2,81,28,94,143,224),
    ((4927354741,14026446000),3,2,2,537,329,429,917,1017),
    ((14026446001,15311878092),5,1,2,98,91,113,211,238)] residue start finish (fun m => ((by decide : (336:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_341 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=341) : n ∉ S := by
  apply check_catalog 341 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,58820580),2,1,2,101,36,82,131,232),
    ((58820581,155849400),1,2,2,677,108,206,883,981),
    ((155849401,542959200),3,1,2,97,12,109,159,207),
    ((542959201,2552180400),4,2,1,51,4,53,104,153),
    ((2552180401,8031713760),6,1,1,14,2,16,17,31),
    ((8031713761,15311878092),5,1,2,87,23,83,121,181)] residue start finish (fun m => ((by decide : (341:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_350 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=350) : n ∉ S := by
  apply check_catalog 350 1701319788 n [
    ((4005820,30466800),2,2,1,62,0,13,63,125),
    ((30466801,155849400),1,2,2,486,175,375,714,914),
    ((155849401,891596160),5,1,1,14,0,14,15,29),
    ((891596161,1701319788),4,1,2,80,52,70,150,217)] residue start finish (fun m => ((by decide : (350:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_351 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=351) : n ∉ S := by
  apply check_catalog 351 15311878092 n [
    ((4005820,30466800),2,2,1,51,32,81,107,156),
    ((30466801,98794080),4,1,1,14,8,9,23,29),
    ((98794081,542959200),3,1,2,98,52,69,167,199),
    ((542959201,4927354740),4,1,2,76,23,99,148,219),
    ((4927354741,15311878092),5,2,1,63,3,66,103,166)] residue start finish (fun m => ((by decide : (351:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_355 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=355) : n ∉ S := by
  apply check_catalog 355 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,30466800),2,2,1,73,43,68,120,145),
    ((30466801,281232000),3,2,1,50,40,81,131,165),
    ((281232001,891596160),5,1,1,11,9,20,30,34),
    ((891596161,1701319788),4,1,2,98,55,67,165,202)] residue start finish (fun m => ((by decide : (355:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_365 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=365) : n ∉ S := by
  apply check_catalog 365 1701319788 n [
    ((4005820,10886400),3,1,1,11,6,10,20,31),
    ((10886401,58820580),2,1,2,98,53,65,163,200),
    ((58820581,155849400),1,2,2,454,159,355,734,930),
    ((155849401,1519531650),2,2,2,343,53,310,653,935),
    ((1519531651,1701319788),4,1,2,132,127,142,225,240)] residue start finish (fun m => ((by decide : (365:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_371 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=371) : n ∉ S := by
  apply check_catalog 371 15311878092 n [
    ((4005820,6032880),1,1,2,98,46,63,161,193),
    ((6032881,58820580),2,1,2,76,21,97,146,217),
    ((58820581,155849400),1,2,2,375,63,438,651,1026),
    ((155849401,891596160),5,1,1,13,1,8,21,28),
    ((891596161,4927354740),4,1,2,101,38,84,133,234),
    ((4927354741,15311878092),5,2,1,50,21,71,98,148)] residue start finish (fun m => ((by decide : (371:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_376 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=376) : n ∉ S := by
  apply check_catalog 376 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,30466800),2,2,1,101,57,82,106,131),
    ((30466801,155849400),1,2,2,478,171,318,771,918),
    ((155849401,542959200),3,1,2,132,4,19,102,117),
    ((542959201,1291204800),7,1,0,3,2,4,4,4),
    ((1291204801,8031713760),6,1,1,14,2,16,17,31),
    ((8031713761,15311878092),5,1,2,80,13,93,111,191)] residue start finish (fun m => ((by decide : (376:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_385 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=385) : n ∉ S := by
  apply check_catalog 385 1701319788 n [
    ((4005820,10886400),3,1,1,16,0,16,21,30),
    ((10886401,58820580),2,1,2,92,13,105,160,203),
    ((58820581,143423460),6,1,0,3,0,3,3,3),
    ((143423461,891596160),5,1,1,14,0,14,15,29),
    ((891596161,1701319788),4,1,2,98,45,77,175,192)] residue start finish (fun m => ((by decide : (385:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_386 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=386) : n ∉ S := by
  apply check_catalog 386 15311878092 n [
    ((4005820,10886400),3,1,1,18,17,24,27,34),
    ((10886401,30466800),2,2,1,86,37,51,137,151),
    ((30466801,98794080),4,1,1,14,8,9,23,29),
    ((98794081,542959200),3,1,2,87,17,104,164,202),
    ((542959201,1519531650),2,2,2,425,51,312,737,851),
    ((1519531651,8031713760),6,1,1,11,1,11,22,32),
    ((8031713761,15311878092),5,1,2,75,66,138,213,236)] residue start finish (fun m => ((by decide : (386:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_390 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=390) : n ∉ S := by
  apply check_catalog 390 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,58820580),2,1,2,95,33,85,180,183),
    ((58820581,281232000),3,2,1,69,26,95,145,151),
    ((281232001,891596160),5,1,1,11,9,20,30,34),
    ((891596161,1701319788),4,1,2,82,20,102,167,200)] residue start finish (fun m => ((by decide : (390:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_400 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=400) : n ∉ S := by
  apply check_catalog 400 1701319788 n [
    ((4005820,30466800),2,2,1,63,25,88,100,163),
    ((30466801,155849400),1,2,2,386,125,425,664,964),
    ((155849401,542959200),3,1,2,81,20,101,150,216),
    ((542959201,1519531650),2,2,2,537,450,550,1038,1138),
    ((1519531651,1701319788),4,1,2,98,50,72,170,197)] residue start finish (fun m => ((by decide : (400:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_406 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=406) : n ∉ S := by
  apply check_catalog 406 15311878092 n [
    ((4005820,6032880),1,1,2,95,53,56,151,203),
    ((6032881,30466800),2,2,1,69,41,91,97,147),
    ((30466801,98794080),4,1,1,11,3,14,24,28),
    ((98794081,542959200),3,1,2,82,44,77,142,224),
    ((542959201,2552180400),4,2,1,66,24,49,108,133),
    ((2552180401,8031713760),6,1,1,16,7,12,21,26),
    ((8031713761,15311878092),5,2,1,97,8,36,133,161)] residue start finish (fun m => ((by decide : (406:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_411 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=411) : n ∉ S := by
  apply check_catalog 411 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,18098640),3,0,2,29,26,46,46,46),
    ((18098641,155849400),1,2,2,408,136,528,561,953),
    ((155849401,542959200),3,1,2,127,124,144,222,242),
    ((542959201,2552180400),4,2,1,79,18,39,118,139),
    ((2552180401,14026446000),3,2,2,412,242,467,879,1104),
    ((14026446001,15311878092),5,1,2,122,16,41,163,188)] residue start finish (fun m => ((by decide : (411:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_420 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=420) : n ∉ S := by
  apply check_catalog 420 1701319788 n [
    ((4005820,10886400),3,1,1,16,0,16,21,30),
    ((10886401,58820580),2,1,2,98,48,70,168,195),
    ((58820581,281232000),3,2,1,51,35,86,135,161),
    ((281232001,891596160),5,1,1,14,0,14,15,29),
    ((891596161,1701319788),4,1,2,95,35,87,182,185)] residue start finish (fun m => ((by decide : (420:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_421 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=421) : n ∉ S := by
  apply check_catalog 421 15311878092 n [
    ((4005820,10886400),3,1,1,18,17,24,27,34),
    ((10886401,30466800),2,2,1,79,46,67,121,142),
    ((30466801,155849400),1,2,2,400,26,426,663,1063),
    ((155849401,267723792),6,0,1,4,1,4,4,4),
    ((267723793,542959200),3,1,2,137,129,139,227,237),
    ((542959201,2552180400),4,2,1,69,44,113,163,169),
    ((2552180401,14026446000),3,2,2,382,139,482,864,1207),
    ((14026446001,15311878092),4,2,2,356,288,569,863,1219)] residue start finish (fun m => ((by decide : (421:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_425 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=425) : n ∉ S := by
  apply check_catalog 425 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,58820580),2,1,2,102,8,110,155,208),
    ((58820581,155849400),1,2,2,539,514,575,1114,1200),
    ((155849401,891596160),5,1,1,11,9,20,30,34),
    ((891596161,1701319788),4,2,1,93,25,32,125,132)] residue start finish (fun m => ((by decide : (425:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_435 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=435) : n ∉ S := by
  apply check_catalog 435 1701319788 n [
    ((4005820,30466800),2,2,1,58,23,65,123,165),
    ((30466801,98794080),4,1,1,13,2,15,22,30),
    ((98794081,164245158),4,0,2,29,2,22,22,22),
    ((164245159,1519531650),2,2,2,408,165,198,590,998),
    ((1519531651,1701319788),4,1,2,127,2,22,100,120)] residue start finish (fun m => ((by decide : (435:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_441 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=441) : n ∉ S := by
  apply check_catalog 441 15311878092 n [
    ((4005820,30466800),2,2,1,50,27,77,111,161),
    ((30466801,98794080),4,1,1,11,3,14,24,28),
    ((98794081,542959200),3,1,2,75,49,72,147,219),
    ((542959201,1519531650),2,2,2,559,461,686,902,1127),
    ((1519531651,3705106050),6,2,0,14,6,17,17,17),
    ((3705106051,8031713760),6,1,1,16,7,12,21,26),
    ((8031713761,15311878092),5,1,2,90,8,98,106,196)] residue start finish (fun m => ((by decide : (441:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_446 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=446) : n ∉ S := by
  apply check_catalog 446 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,15921360),5,1,0,3,1,3,3,3),
    ((15921361,58820580),2,1,2,116,1,117,166,197),
    ((58820581,155849400),1,2,2,387,101,351,738,988),
    ((155849401,542959200),3,1,2,92,39,82,137,229),
    ((542959201,2552180400),4,2,1,56,13,69,88,144),
    ((2552180401,8031713760),6,1,1,14,2,16,17,31),
    ((8031713761,15311878092),5,1,2,98,86,118,216,233)] residue start finish (fun m => ((by decide : (446:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_455 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=455) : n ∉ S := by
  apply check_catalog 455 1701319788 n [
    ((4005820,30466800),2,2,1,50,20,70,118,168),
    ((30466801,98794080),4,1,1,18,0,7,10,17),
    ((98794081,281232000),3,2,1,75,56,65,140,156),
    ((281232001,891596160),5,1,1,14,0,14,15,29),
    ((891596161,1701319788),4,1,2,87,42,80,140,227)] residue start finish (fun m => ((by decide : (455:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_456 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=456) : n ∉ S := by
  apply check_catalog 456 15311878092 n [
    ((4005820,30466800),2,2,1,56,16,72,116,172),
    ((30466801,155849400),1,2,2,407,341,748,1091,1223),
    ((155849401,542959200),3,1,2,80,27,94,174,192),
    ((542959201,2552180400),4,2,1,50,8,58,99,149),
    ((2552180401,8031713760),6,1,1,11,1,11,22,32),
    ((8031713761,15311878092),5,1,2,98,3,101,103,201)] residue start finish (fun m => ((by decide : (456:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_460 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=460) : n ∉ S := by
  apply check_catalog 460 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,58820580),2,1,2,87,40,78,138,225),
    ((58820581,164245158),4,0,2,26,25,48,48,48),
    ((164245159,1519531650),2,2,2,392,40,323,715,873),
    ((1519531651,1701319788),6,1,1,13,3,10,23,30)] residue start finish (fun m => ((by decide : (460:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_470 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=470) : n ∉ S := by
  apply check_catalog 470 1701319788 n [
    ((4005820,10886400),3,1,1,11,6,10,20,31),
    ((10886401,30466800),2,2,1,72,30,58,130,158),
    ((30466801,155849400),1,2,2,400,124,524,565,965),
    ((155849401,411301800),5,2,0,14,4,15,15,15),
    ((411301801,891596160),5,1,1,16,5,10,19,24),
    ((891596161,1701319788),4,1,2,85,30,92,177,190)] residue start finish (fun m => ((by decide : (470:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_476 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=476) : n ∉ S := by
  apply check_catalog 476 15311878092 n [
    ((4005820,6032880),1,1,2,122,18,91,116,238),
    ((6032881,30466800),2,2,1,76,6,7,56,132),
    ((30466801,281232000),3,2,1,58,2,44,77,119),
    ((281232001,891596160),5,1,1,13,1,8,21,28),
    ((891596161,1519531650),2,2,2,776,6,357,406,1182),
    ((1519531651,2552180400),4,2,1,136,59,73,84,98),
    ((2552180401,8031713760),6,1,1,16,7,12,21,26),
    ((8031713761,15311878092),5,1,2,85,71,133,218,231)] residue start finish (fun m => ((by decide : (476:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_481 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=481) : n ∉ S := by
  apply check_catalog 481 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,30466800),2,2,1,94,22,47,141,166),
    ((30466801,281232000),3,2,1,50,47,74,124,172),
    ((281232001,891596160),5,1,1,18,6,13,16,23),
    ((891596161,2552180400),4,2,1,75,74,83,158,174),
    ((2552180401,8031713760),6,1,1,14,2,16,17,31),
    ((8031713761,14026446000),3,2,2,727,424,522,824,922),
    ((14026446001,15311878092),5,1,2,137,48,58,146,156)] residue start finish (fun m => ((by decide : (481:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_490 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=490) : n ∉ S := by
  apply check_catalog 490 1701319788 n [
    ((4005820,10886400),3,1,1,16,0,16,21,30),
    ((10886401,18098640),3,0,2,26,0,23,23,23),
    ((18098641,58820580),2,1,2,127,0,20,98,118),
    ((58820581,281232000),3,2,1,56,51,70,126,170),
    ((281232001,891596160),5,1,1,14,0,14,15,29),
    ((891596161,1701319788),4,2,1,73,17,42,115,140)] residue start finish (fun m => ((by decide : (490:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_491 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=491) : n ∉ S := by
  apply check_catalog 491 15311878092 n [
    ((4005820,10886400),3,1,1,18,17,24,27,34),
    ((10886401,30466800),2,2,1,75,2,11,86,102),
    ((30466801,98794080),4,1,1,14,8,9,23,29),
    ((98794081,542959200),3,1,2,95,59,62,157,209),
    ((542959201,2552180400),4,2,1,76,29,78,79,128),
    ((2552180401,15311878092),5,2,1,58,26,68,101,143)] residue start finish (fun m => ((by decide : (491:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_495 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=495) : n ∉ S := by
  apply check_catalog 495 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,58820580),2,1,2,80,50,68,148,215),
    ((58820581,281232000),3,2,1,76,11,60,61,110),
    ((281232001,1701319788),4,2,1,58,20,62,95,137)] residue start finish (fun m => ((by decide : (495:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_505 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=505) : n ∉ S := by
  apply check_catalog 505 1701319788 n [
    ((4005820,10886400),3,1,1,11,6,10,20,31),
    ((10886401,30466800),2,2,1,75,18,93,95,170),
    ((30466801,155849400),1,2,2,456,160,454,635,929),
    ((155849401,542959200),3,1,2,116,45,76,125,241),
    ((542959201,891596160),5,1,1,16,5,10,19,24),
    ((891596161,1701319788),4,1,2,92,15,107,162,205)] residue start finish (fun m => ((by decide : (505:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_511 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=511) : n ∉ S := by
  apply check_catalog 511 15311878092 n [
    ((4005820,6032880),1,1,2,137,123,133,221,231),
    ((6032881,10886400),3,1,1,23,2,7,9,14),
    ((10886401,98794080),4,1,1,11,3,14,24,28),
    ((98794081,542959200),3,1,2,98,42,79,177,189),
    ((542959201,1519531650),2,2,2,539,126,237,776,812),
    ((1519531651,2552180400),4,2,1,129,14,143,164,168),
    ((2552180401,8031713760),6,1,1,16,7,12,21,26),
    ((8031713761,14026446000),3,2,2,588,42,79,667,679),
    ((14026446001,15311878092),5,1,2,132,21,36,168,183)] residue start finish (fun m => ((by decide : (511:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_516 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=516) : n ∉ S := by
  apply check_catalog 516 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,58820580),2,1,2,81,26,92,141,222),
    ((58820581,98794080),4,1,1,16,4,13,18,34),
    ((98794081,542959200),3,1,2,98,47,74,172,194),
    ((542959201,2552180400),4,2,1,51,4,53,104,153),
    ((2552180401,8031713760),6,1,1,14,2,16,17,31),
    ((8031713761,15311878092),5,1,2,95,76,128,223,226)] residue start finish (fun m => ((by decide : (516:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_525 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=525) : n ∉ S := by
  apply check_catalog 525 1701319788 n [
    ((4005820,30466800),2,2,1,62,0,13,63,125),
    ((30466801,98794080),4,1,1,18,0,7,10,17),
    ((98794081,281232000),3,2,1,79,0,21,100,121),
    ((281232001,1519531650),2,2,2,400,63,300,700,888),
    ((1519531651,1701319788),4,1,2,137,7,17,105,115)] residue start finish (fun m => ((by decide : (525:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_526 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=526) : n ∉ S := by
  apply check_catalog 526 15311878092 n [
    ((4005820,30466800),2,2,1,51,32,81,107,156),
    ((30466801,98794080),4,1,1,14,8,9,23,29),
    ((98794081,155849400),1,2,2,853,118,971,1118,1196),
    ((155849401,542959200),3,1,2,122,24,97,122,244),
    ((542959201,1291204800),7,1,0,3,2,4,4,4),
    ((1291204801,8031713760),6,1,1,11,1,11,22,32),
    ((8031713761,15311878092),5,2,1,63,3,66,103,166)] residue start finish (fun m => ((by decide : (526:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_530 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=530) : n ∉ S := by
  apply check_catalog 530 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,30466800),2,2,1,73,43,68,120,145),
    ((30466801,281232000),3,2,1,50,40,81,131,165),
    ((281232001,891596160),5,1,1,11,9,20,30,34),
    ((891596161,1701319788),4,2,1,72,27,55,102,130)] residue start finish (fun m => ((by decide : (530:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_540 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=540) : n ∉ S := by
  apply check_catalog 540 1701319788 n [
    ((4005820,10886400),3,1,1,11,6,10,20,31),
    ((10886401,30466800),2,2,1,93,53,60,128,135),
    ((30466801,98794080),4,1,1,13,2,15,22,30),
    ((98794081,542959200),3,1,2,101,10,111,160,206),
    ((542959201,1701319788),4,2,1,50,15,65,92,142)] residue start finish (fun m => ((by decide : (540:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_546 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=546) : n ∉ S := by
  apply check_catalog 546 15311878092 n [
    ((4005820,6032880),1,1,2,102,28,81,126,228),
    ((6032881,10886400),3,1,1,23,2,7,9,14),
    ((10886401,98794080),4,1,1,11,3,14,24,28),
    ((98794081,281232000),3,2,1,93,7,14,107,114),
    ((281232001,891596160),5,1,1,13,1,8,21,28),
    ((891596161,2552180400),4,2,1,94,38,63,94,119),
    ((2552180401,15311878092),5,2,1,50,21,71,98,148)] residue start finish (fun m => ((by decide : (546:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_551 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=551) : n ∉ S := by
  apply check_catalog 551 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,30466800),2,2,1,101,57,82,106,131),
    ((30466801,98794080),4,1,1,16,4,13,18,34),
    ((98794081,542959200),3,1,2,85,54,67,152,214),
    ((542959201,1519531650),2,2,2,676,407,456,1132,1181),
    ((1519531651,14026446000),3,2,2,392,152,544,802,1194),
    ((14026446001,15311878092),5,1,2,102,6,51,153,198)] residue start finish (fun m => ((by decide : (551:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_560 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=560) : n ∉ S := by
  apply check_catalog 560 1701319788 n [
    ((4005820,10886400),3,1,1,16,0,16,21,30),
    ((10886401,58820580),2,1,2,85,28,90,175,188),
    ((58820581,155849400),1,2,2,676,270,319,770,819),
    ((155849401,1519531650),2,2,2,392,90,273,665,923),
    ((1519531651,1701319788),4,1,2,102,10,112,157,210)] residue start finish (fun m => ((by decide : (560:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_561 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=561) : n ∉ S := by
  apply check_catalog 561 15311878092 n [
    ((4005820,10886400),3,1,1,18,17,24,27,34),
    ((10886401,58820580),2,1,2,86,16,102,151,212),
    ((58820581,155849400),1,2,2,392,61,453,636,1028),
    ((155849401,542959200),3,1,2,102,34,87,132,234),
    ((542959201,1519531650),2,2,2,539,151,212,751,837),
    ((1519531651,8031713760),6,1,1,11,1,11,22,32),
    ((8031713761,15311878092),5,2,1,93,31,38,131,138)] residue start finish (fun m => ((by decide : (561:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_565 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=565) : n ∉ S := by
  apply check_catalog 565 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,58820580),2,1,2,98,43,75,173,190),
    ((58820581,542959200),3,1,2,76,25,96,145,221),
    ((542959201,1701319788),4,2,1,75,67,90,165,167)] residue start finish (fun m => ((by decide : (565:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_575 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=575) : n ∉ S := by
  apply check_catalog 575 1701319788 n [
    ((4005820,30466800),2,2,1,63,25,88,100,163),
    ((30466801,155849400),1,2,2,461,89,314,775,1000),
    ((155849401,281232000),3,2,1,129,125,146,150,171),
    ((281232001,891596160),5,1,1,16,5,10,19,24),
    ((891596161,1701319788),4,1,2,90,57,65,155,212)] residue start finish (fun m => ((by decide : (575:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_581 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=581) : n ∉ S := by
  apply check_catalog 581 15311878092 n [
    ((4005820,6032880),1,1,2,80,21,88,168,186),
    ((6032881,30466800),2,2,1,69,41,91,97,147),
    ((30466801,98794080),4,1,1,11,3,14,24,28),
    ((98794081,542959200),3,1,2,98,37,84,182,184),
    ((542959201,4927354740),4,1,2,81,28,94,143,224),
    ((4927354741,8031713760),6,1,1,16,7,12,21,26),
    ((8031713761,15311878092),5,1,2,98,91,113,211,238)] residue start finish (fun m => ((by decide : (581:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_586 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=586) : n ∉ S := by
  apply check_catalog 586 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,58820580),2,1,2,101,36,82,131,232),
    ((58820581,281232000),3,2,1,62,4,54,67,117),
    ((281232001,1519531650),2,2,2,536,376,526,1062,1212),
    ((1519531651,8031713760),6,1,1,14,2,16,17,31),
    ((8031713761,15311878092),5,1,2,87,23,83,121,181)] residue start finish (fun m => ((by decide : (586:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_595 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=595) : n ∉ S := by
  apply check_catalog 595 1701319788 n [
    ((4005820,10886400),3,1,1,16,0,16,21,30),
    ((10886401,30466800),2,2,1,97,55,83,105,133),
    ((30466801,281232000),3,2,1,51,35,86,135,161),
    ((281232001,891596160),5,1,1,14,0,14,15,29),
    ((891596161,1701319788),4,1,2,80,52,70,150,217)] residue start finish (fun m => ((by decide : (595:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_596 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=596) : n ∉ S := by
  apply check_catalog 596 15311878092 n [
    ((4005820,10886400),3,1,1,18,17,24,27,34),
    ((10886401,58820580),2,1,2,96,11,107,156,207),
    ((58820581,164245158),4,0,2,27,1,23,23,23),
    ((164245159,542959200),3,1,2,98,52,69,167,199),
    ((542959201,4927354740),4,1,2,76,23,99,148,219),
    ((4927354741,15311878092),5,2,1,75,73,96,171,173)] residue start finish (fun m => ((by decide : (596:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_600 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=600) : n ∉ S := by
  apply check_catalog 600 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,30466800),2,2,1,87,50,75,113,138),
    ((30466801,155849400),1,2,2,411,64,339,750,1025),
    ((155849401,891596160),5,1,1,11,9,20,30,34),
    ((891596161,1701319788),4,1,2,98,55,67,165,202)] residue start finish (fun m => ((by decide : (600:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_610 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=610) : n ∉ S := by
  apply check_catalog 610 1701319788 n [
    ((4005820,30466800),2,2,1,58,23,65,123,165),
    ((30466801,98794080),4,1,1,13,2,15,22,30),
    ((98794081,164245158),4,0,2,34,29,44,44,44),
    ((164245159,1519531650),2,2,2,392,65,298,690,898),
    ((1519531651,1701319788),4,1,2,132,127,142,225,240)] residue start finish (fun m => ((by decide : (610:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_616 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=616) : n ∉ S := by
  apply check_catalog 616 15311878092 n [
    ((4005820,30466800),2,2,1,50,27,77,111,161),
    ((30466801,98794080),4,1,1,11,3,14,24,28),
    ((98794081,281232000),3,2,1,72,9,37,84,112),
    ((281232001,891596160),5,1,1,13,1,8,21,28),
    ((891596161,4927354740),4,1,2,101,38,84,133,234),
    ((4927354741,15311878092),5,2,1,83,1,43,126,168)] residue start finish (fun m => ((by decide : (616:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_621 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=621) : n ∉ S := by
  apply check_catalog 621 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,18098640),3,0,2,34,4,19,19,19),
    ((18098641,30466800),2,2,1,129,71,92,96,117),
    ((30466801,98794080),4,1,1,16,4,13,18,34),
    ((98794081,155849400),1,2,2,588,526,563,1151,1163),
    ((155849401,542959200),3,1,2,132,4,19,102,117),
    ((542959201,2552180400),4,2,1,56,13,69,88,144),
    ((2552180401,14026446000),3,2,2,407,264,607,739,1082),
    ((14026446001,15311878092),5,1,2,80,13,93,111,191)] residue start finish (fun m => ((by decide : (621:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_630 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=630) : n ∉ S := by
  apply check_catalog 630 1701319788 n [
    ((4005820,30466800),2,2,1,50,20,70,118,168),
    ((30466801,98794080),4,1,1,18,0,7,10,17),
    ((98794081,542959200),3,1,2,96,35,86,135,231),
    ((542959201,1482278616),5,0,2,27,15,42,42,42),
    ((1482278617,1701319788),4,1,2,98,45,77,175,192)] residue start finish (fun m => ((by decide : (630:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_631 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=631) : n ∉ S := by
  apply check_catalog 631 15311878092 n [
    ((4005820,30466800),2,2,1,56,16,72,116,172),
    ((30466801,98794080),4,1,1,14,8,9,23,29),
    ((98794081,542959200),3,1,2,87,17,104,164,202),
    ((542959201,2552180400),4,2,1,50,8,58,99,149),
    ((2552180401,8031713760),6,1,1,11,1,11,22,32),
    ((8031713761,15311878092),5,1,2,75,66,138,213,236)] residue start finish (fun m => ((by decide : (631:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_635 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=635) : n ∉ S := by
  apply check_catalog 635 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,58820580),2,1,2,95,33,85,180,183),
    ((58820581,155849400),1,2,2,726,295,344,745,794),
    ((155849401,891596160),5,1,1,11,9,20,30,34),
    ((891596161,1701319788),4,1,2,82,20,102,167,200)] residue start finish (fun m => ((by decide : (635:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_645 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=645) : n ∉ S := by
  apply check_catalog 645 1701319788 n [
    ((4005820,10886400),3,1,1,11,6,10,20,31),
    ((10886401,58820580),2,1,2,98,58,60,158,205),
    ((58820581,542959200),3,1,2,81,20,101,150,216),
    ((542959201,1701319788),4,2,1,83,37,120,162,170)] residue start finish (fun m => ((by decide : (645:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_651 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=651) : n ∉ S := by
  apply check_catalog 651 15311878092 n [
    ((4005820,6032880),1,1,2,95,53,56,151,203),
    ((6032881,30466800),2,2,1,76,6,7,56,132),
    ((30466801,281232000),3,2,1,58,2,44,77,119),
    ((281232001,891596160),5,1,1,13,1,8,21,28),
    ((891596161,1482278616),5,0,2,29,14,43,43,43),
    ((1482278617,14026446000),3,2,2,408,44,77,469,877),
    ((14026446001,15311878092),5,1,2,127,43,63,141,161)] residue start finish (fun m => ((by decide : (651:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_656 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=656) : n ∉ S := by
  apply check_catalog 656 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,30466800),2,2,1,94,22,47,141,166),
    ((30466801,281232000),3,2,1,50,47,74,124,172),
    ((281232001,1519531650),2,2,2,381,372,666,922,1216),
    ((1519531651,8031713760),6,1,1,14,2,16,17,31),
    ((8031713761,14026446000),3,2,2,902,124,222,1124,1222),
    ((14026446001,15311878092),5,1,2,122,16,41,163,188)] residue start finish (fun m => ((by decide : (656:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_665 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=665) : n ∉ S := by
  apply check_catalog 665 1701319788 n [
    ((4005820,10886400),3,1,1,16,0,16,21,30),
    ((10886401,58820580),2,1,2,98,48,70,168,195),
    ((58820581,281232000),3,2,1,56,51,70,126,170),
    ((281232001,891596160),5,1,1,14,0,14,15,29),
    ((891596161,1701319788),4,1,2,95,35,87,182,185)] residue start finish (fun m => ((by decide : (665:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_666 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=666) : n ∉ S := by
  apply check_catalog 666 15311878092 n [
    ((4005820,10886400),3,1,1,18,17,24,27,34),
    ((10886401,30466800),2,2,1,75,2,11,86,102),
    ((30466801,98794080),4,1,1,14,8,9,23,29),
    ((98794081,155849400),1,2,2,727,83,181,908,1006),
    ((155849401,281232000),3,2,1,122,34,59,62,87),
    ((281232001,1519531650),2,2,2,509,436,711,877,1152),
    ((1519531651,8031713760),6,1,1,11,1,11,22,32),
    ((8031713761,15311878092),5,1,2,98,96,108,206,243)] residue start finish (fun m => ((by decide : (666:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_670 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=670) : n ∉ S := by
  apply check_catalog 670 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,58820580),2,1,2,102,8,110,155,208),
    ((58820581,281232000),3,2,1,76,11,60,61,110),
    ((281232001,1701319788),4,2,1,58,20,62,95,137)] residue start finish (fun m => ((by decide : (670:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_680 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=680) : n ∉ S := by
  apply check_catalog 680 1701319788 n [
    ((4005820,10886400),3,1,1,11,6,10,20,31),
    ((10886401,58820580),2,1,2,82,18,100,165,198),
    ((58820581,281232000),3,2,1,66,6,31,90,115),
    ((281232001,891596160),5,1,1,16,5,10,19,24),
    ((891596161,1701319788),4,2,1,97,2,30,127,155)] residue start finish (fun m => ((by decide : (680:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_686 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=686) : n ∉ S := by
  apply check_catalog 686 15311878092 n [
    ((4005820,6032880),1,1,2,87,11,98,158,196),
    ((6032881,18098640),3,0,2,26,0,23,23,23),
    ((18098641,155849400),1,2,2,392,11,403,686,1078),
    ((155849401,891596160),5,1,1,13,1,8,21,28),
    ((891596161,1519531650),2,2,2,461,412,637,951,1176),
    ((1519531651,2552180400),4,2,1,129,14,143,164,168),
    ((2552180401,8031713760),6,1,1,16,7,12,21,26),
    ((8031713761,15311878092),5,1,2,90,8,98,106,196)] residue start finish (fun m => ((by decide : (686:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_691 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=691) : n ∉ S := by
  apply check_catalog 691 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,30466800),2,2,1,66,36,61,127,152),
    ((30466801,98794080),4,1,1,16,4,13,18,34),
    ((98794081,542959200),3,1,2,92,39,82,137,229),
    ((542959201,2552180400),4,2,1,51,4,53,104,153),
    ((2552180401,8031713760),6,1,1,14,2,16,17,31),
    ((8031713761,15311878092),5,1,2,98,86,118,216,233)] residue start finish (fun m => ((by decide : (691:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_700 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=700) : n ∉ S := by
  apply check_catalog 700 1701319788 n [
    ((4005820,30466800),2,2,1,62,0,13,63,125),
    ((30466801,98794080),4,1,1,18,0,7,10,17),
    ((98794081,281232000),3,2,1,79,0,21,100,121),
    ((281232001,891596160),5,1,1,14,0,14,15,29),
    ((891596161,1701319788),4,1,2,87,42,80,140,227)] residue start finish (fun m => ((by decide : (700:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_701 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=701) : n ∉ S := by
  apply check_catalog 701 15311878092 n [
    ((4005820,30466800),2,2,1,51,32,81,107,156),
    ((30466801,98794080),4,1,1,14,8,9,23,29),
    ((98794081,542959200),3,1,2,80,27,94,174,192),
    ((542959201,1291204800),7,1,0,3,2,4,4,4),
    ((1291204801,8031713760),6,1,1,11,1,11,22,32),
    ((8031713761,15311878092),5,1,2,98,3,101,103,201)] residue start finish (fun m => ((by decide : (701:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_705 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=705) : n ∉ S := by
  apply check_catalog 705 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,58820580),2,1,2,87,40,78,138,225),
    ((58820581,281232000),3,2,1,50,40,81,131,165),
    ((281232001,891596160),5,1,1,11,9,20,30,34),
    ((891596161,1701319788),4,1,2,75,25,97,172,195)] residue start finish (fun m => ((by decide : (705:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_715 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=715) : n ∉ S := by
  apply check_catalog 715 1701319788 n [
    ((4005820,10886400),3,1,1,11,6,10,20,31),
    ((10886401,30466800),2,2,1,93,53,60,128,135),
    ((30466801,98794080),4,1,1,13,2,15,22,30),
    ((98794081,281232000),3,2,1,94,20,45,76,101),
    ((281232001,1701319788),4,2,1,50,15,65,92,142)] residue start finish (fun m => ((by decide : (715:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_721 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=721) : n ∉ S := by
  apply check_catalog 721 15311878092 n [
    ((4005820,6032880),1,1,2,122,18,91,116,238),
    ((6032881,10886400),3,1,1,23,2,7,9,14),
    ((10886401,98794080),4,1,1,11,3,14,24,28),
    ((98794081,281232000),3,2,1,93,7,14,107,114),
    ((281232001,891596160),5,1,1,13,1,8,21,28),
    ((891596161,2552180400),4,2,1,94,38,63,94,119),
    ((2552180401,15311878092),5,2,1,50,21,71,98,148)] residue start finish (fun m => ((by decide : (721:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_726 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=726) : n ∉ S := by
  apply check_catalog 726 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,30466800),2,2,1,101,57,82,106,131),
    ((30466801,98794080),4,1,1,16,4,13,18,34),
    ((98794081,542959200),3,1,2,90,32,89,179,187),
    ((542959201,1291204800),7,1,0,3,2,4,4,4),
    ((1291204801,8031713760),6,1,1,14,2,16,17,31),
    ((8031713761,15311878092),5,2,1,87,16,41,128,153)] residue start finish (fun m => ((by decide : (726:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_735 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=735) : n ∉ S := by
  apply check_catalog 735 1701319788 n [
    ((4005820,10886400),3,1,1,16,0,16,21,30),
    ((10886401,30466800),2,2,1,83,48,90,98,140),
    ((30466801,98794080),4,1,1,18,0,7,10,17),
    ((98794081,281232000),3,2,1,86,16,30,91,105),
    ((281232001,891596160),5,1,1,14,0,14,15,29),
    ((891596161,1701319788),4,2,1,87,10,35,122,147)] residue start finish (fun m => ((by decide : (735:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_736 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=736) : n ∉ S := by
  apply check_catalog 736 15311878092 n [
    ((4005820,10886400),3,1,1,18,17,24,27,34),
    ((10886401,30466800),2,2,1,86,37,51,137,151),
    ((30466801,98794080),4,1,1,14,8,9,23,29),
    ((98794081,542959200),3,1,2,95,59,62,157,209),
    ((542959201,1519531650),2,2,2,450,137,226,676,912),
    ((1519531651,8031713760),6,1,1,11,1,11,22,32),
    ((8031713761,15311878092),5,1,2,82,61,143,208,241)] residue start finish (fun m => ((by decide : (736:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_740 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=740) : n ∉ S := by
  apply check_catalog 740 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,58820580),2,1,2,80,50,68,148,215),
    ((58820581,281232000),3,2,1,69,26,95,145,151),
    ((281232001,891596160),5,1,1,11,9,20,30,34),
    ((891596161,1701319788),4,1,2,98,60,62,160,207)] residue start finish (fun m => ((by decide : (740:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_750 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=750) : n ∉ S := by
  apply check_catalog 750 1701319788 n [
    ((4005820,30466800),2,2,1,63,25,88,100,163),
    ((30466801,155849400),1,2,2,475,439,650,1125,1189),
    ((155849401,1519531650),2,2,2,387,375,625,963,1213),
    ((1519531651,1701319788),4,1,2,92,15,107,162,205)] residue start finish (fun m => ((by decide : (750:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_756 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=756) : n ∉ S := by
  apply check_catalog 756 15311878092 n [
    ((4005820,6032880),1,1,2,137,123,133,221,231),
    ((6032881,30466800),2,2,1,69,41,91,97,147),
    ((30466801,155849400),1,2,2,382,123,466,623,966),
    ((155849401,1519531650),2,2,2,356,41,322,616,972),
    ((1519531651,2552180400),4,2,1,66,24,49,108,133),
    ((2552180401,14026446000),3,2,2,527,324,422,924,1022),
    ((14026446001,15311878092),5,1,2,132,21,36,168,183)] residue start finish (fun m => ((by decide : (756:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_761 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=761) : n ∉ S := by
  apply check_catalog 761 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,58820580),2,1,2,81,26,92,141,222),
    ((58820581,281232000),3,2,1,62,4,54,67,117),
    ((281232001,1519531650),2,2,2,375,26,337,712,876),
    ((1519531651,8031713760),6,1,1,14,2,16,17,31),
    ((8031713761,15311878092),5,1,2,95,76,128,223,226)] residue start finish (fun m => ((by decide : (761:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_770 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=770) : n ∉ S := by
  apply check_catalog 770 1701319788 n [
    ((4005820,10886400),3,1,1,16,0,16,21,30),
    ((10886401,58820580),2,1,2,90,55,63,153,210),
    ((58820581,281232000),3,2,1,51,35,86,135,161),
    ((281232001,891596160),5,1,1,14,0,14,15,29),
    ((891596161,1519531650),2,2,2,678,55,308,455,1133),
    ((1519531651,1701319788),4,1,2,137,7,17,105,115)] residue start finish (fun m => ((by decide : (770:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_771 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=771) : n ∉ S := by
  apply check_catalog 771 15311878092 n [
    ((4005820,10886400),3,1,1,18,17,24,27,34),
    ((10886401,30466800),2,2,1,79,46,67,121,142),
    ((30466801,155849400),1,2,2,412,138,363,726,951),
    ((155849401,542959200),3,1,2,122,24,97,122,244),
    ((542959201,2552180400),4,2,1,69,44,113,163,169),
    ((2552180401,8031713760),6,1,1,11,1,11,22,32),
    ((8031713761,15311878092),5,2,1,75,73,96,171,173)] residue start finish (fun m => ((by decide : (771:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_775 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=775) : n ∉ S := by
  apply check_catalog 775 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,30466800),2,2,1,87,50,75,113,138),
    ((30466801,58820580),2,1,2,122,120,145,218,243),
    ((58820581,155849400),1,2,2,611,164,239,850,925),
    ((155849401,891596160),5,1,1,11,9,20,30,34),
    ((891596161,1701319788),4,2,1,93,25,32,125,132)] residue start finish (fun m => ((by decide : (775:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_785 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=785) : n ∉ S := by
  apply check_catalog 785 1701319788 n [
    ((4005820,30466800),2,2,1,58,23,65,123,165),
    ((30466801,98794080),4,1,1,13,2,15,22,30),
    ((98794081,542959200),3,1,2,101,10,111,160,206),
    ((542959201,1701319788),4,2,1,62,22,72,85,135)] residue start finish (fun m => ((by decide : (785:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_791 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=791) : n ∉ S := by
  apply check_catalog 791 15311878092 n [
    ((4005820,30466800),2,2,1,50,27,77,111,161),
    ((30466801,98794080),4,1,1,11,3,14,24,28),
    ((98794081,281232000),3,2,1,72,9,37,84,112),
    ((281232001,1519531650),2,2,2,441,27,336,777,811),
    ((1519531651,4927354740),4,1,2,116,3,119,168,199),
    ((4927354741,15311878092),5,2,1,83,1,43,126,168)] residue start finish (fun m => ((by decide : (791:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_796 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=796) : n ∉ S := by
  apply check_catalog 796 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,15921360),5,1,0,3,1,3,3,3),
    ((15921361,155849400),1,2,2,362,113,388,701,976),
    ((155849401,542959200),3,1,2,85,54,67,152,214),
    ((542959201,2552180400),4,2,1,56,13,69,88,144),
    ((2552180401,14026446000),3,2,2,343,214,557,789,1132),
    ((14026446001,15311878092),4,2,2,331,263,594,888,1194)] residue start finish (fun m => ((by decide : (796:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_805 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=805) : n ∉ S := by
  apply check_catalog 805 1701319788 n [
    ((4005820,30466800),2,2,1,50,20,70,118,168),
    ((30466801,155849400),1,2,2,431,35,329,760,1054),
    ((155849401,891596160),5,1,1,14,0,14,15,29),
    ((891596161,1701319788),4,1,2,102,10,112,157,210)] residue start finish (fun m => ((by decide : (805:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_806 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=806) : n ∉ S := by
  apply check_catalog 806 15311878092 n [
    ((4005820,30466800),2,2,1,56,16,72,116,172),
    ((30466801,155849400),1,2,2,343,48,391,698,1041),
    ((155849401,1519531650),2,2,2,331,16,347,641,947),
    ((1519531651,8031713760),6,1,1,11,1,11,22,32),
    ((8031713761,15311878092),5,2,1,72,33,61,108,136)] residue start finish (fun m => ((by decide : (806:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_810 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=810) : n ∉ S := by
  apply check_catalog 810 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,58820580),2,1,2,98,43,75,173,190),
    ((58820581,542959200),3,1,2,76,25,96,145,221),
    ((542959201,1701319788),4,2,1,63,60,97,160,172)] residue start finish (fun m => ((by decide : (810:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_820 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=820) : n ∉ S := by
  apply check_catalog 820 1701319788 n [
    ((4005820,10886400),3,1,1,11,6,10,20,31),
    ((10886401,58820580),2,1,2,75,23,95,170,193),
    ((58820581,155849400),1,2,2,559,40,265,824,1049),
    ((155849401,411301800),5,2,0,14,4,15,15,15),
    ((411301801,891596160),5,1,1,16,5,10,19,24),
    ((891596161,1701319788),4,1,2,90,57,65,155,212)] residue start finish (fun m => ((by decide : (820:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_826 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=826) : n ∉ S := by
  apply check_catalog 826 15311878092 n [
    ((4005820,6032880),1,1,2,80,21,88,168,186),
    ((6032881,30466800),2,2,1,76,6,7,56,132),
    ((30466801,281232000),3,2,1,58,2,44,77,119),
    ((281232001,891596160),5,1,1,13,1,8,21,28),
    ((891596161,4927354740),4,1,2,81,28,94,143,224),
    ((4927354741,15311878092),5,2,1,62,28,78,91,141)] residue start finish (fun m => ((by decide : (826:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_831 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=831) : n ∉ S := by
  apply check_catalog 831 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,58820580),2,1,2,101,36,82,131,232),
    ((58820581,281232000),3,2,1,50,47,74,124,172),
    ((281232001,891596160),5,1,1,18,6,13,16,23),
    ((891596161,2552180400),4,2,1,75,74,83,158,174),
    ((2552180401,8031713760),6,1,1,14,2,16,17,31),
    ((8031713761,15311878092),5,1,2,87,23,83,121,181)] residue start finish (fun m => ((by decide : (831:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_840 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=840) : n ∉ S := by
  apply check_catalog 840 1701319788 n [
    ((4005820,10886400),3,1,1,16,0,16,21,30),
    ((10886401,11337407),0,0,0,0,0,0,0,0),
    ((11337408,15921360),5,1,0,4,0,4,4,4),
    ((15921361,30466800),2,2,1,118,28,35,153,160),
    ((30466801,281232000),3,2,1,56,51,70,126,170),
    ((281232001,1519531650),2,2,2,407,385,728,860,1203),
    ((1519531651,1701319788),4,1,2,80,52,70,150,217)] residue start finish (fun _ => patch_840 n residue)
  · decide +kernel
  · decide +kernel

private theorem band_841 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=841) : n ∉ S := by
  apply check_catalog 841 15311878092 n [
    ((4005820,10886400),3,1,1,18,17,24,27,34),
    ((10886401,58820580),2,1,2,96,11,107,156,207),
    ((58820581,164245158),4,0,2,27,1,23,23,23),
    ((164245159,542959200),3,1,2,98,52,69,167,199),
    ((542959201,4927354740),4,1,2,76,23,99,148,219),
    ((4927354741,15311878092),5,2,1,58,26,68,101,143)] residue start finish (fun m => ((by decide : (841:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_845 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=845) : n ∉ S := by
  apply check_catalog 845 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,11337407),0,0,0,0,0,0,0,0),
    ((11337408,29719872),5,0,1,4,2,6,6,6),
    ((29719873,155849400),1,2,2,509,15,290,799,1074),
    ((155849401,891596160),5,1,1,11,9,20,30,34),
    ((891596161,1701319788),4,1,2,98,55,67,165,202)] residue start finish (fun _ => patch_845 n residue)
  · decide +kernel
  · decide +kernel

private theorem band_855 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=855) : n ∉ S := by
  apply check_catalog 855 1701319788 n [
    ((4005820,10886400),3,1,1,11,6,10,20,31),
    ((10886401,58820580),2,1,2,98,53,65,163,200),
    ((58820581,281232000),3,2,1,66,6,31,90,115),
    ((281232001,1519531650),2,2,2,527,445,543,1045,1143),
    ((1519531651,1701319788),4,1,2,132,127,142,225,240)] residue start finish (fun m => ((by decide : (855:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_861 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=861) : n ∉ S := by
  apply check_catalog 861 15311878092 n [
    ((4005820,6032880),1,1,2,98,46,63,161,193),
    ((6032881,58820580),2,1,2,76,21,97,146,217),
    ((58820581,281232000),3,2,1,63,42,79,142,154),
    ((281232001,891596160),5,1,1,13,1,8,21,28),
    ((891596161,4927354740),4,1,2,101,38,84,133,234),
    ((4927354741,14026446000),3,2,2,450,154,604,742,1192),
    ((14026446001,15311878092),5,1,2,97,28,78,126,176)] residue start finish (fun m => ((by decide : (861:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_866 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=866) : n ∉ S := by
  apply check_catalog 866 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,30466800),2,2,1,66,36,61,127,152),
    ((30466801,155849400),1,2,2,527,183,281,808,906),
    ((155849401,542959200),3,1,2,132,4,19,102,117),
    ((542959201,2552180400),4,2,1,51,4,53,104,153),
    ((2552180401,8031713760),6,1,1,14,2,16,17,31),
    ((8031713761,15311878092),5,1,2,80,13,93,111,191)] residue start finish (fun m => ((by decide : (866:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_875 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=875) : n ∉ S := by
  apply check_catalog 875 1701319788 n [
    ((4005820,30466800),2,2,1,62,0,13,63,125),
    ((30466801,155849400),1,2,2,361,39,364,725,1050),
    ((155849401,1519531650),2,2,2,337,13,350,650,938),
    ((1519531651,1701319788),4,1,2,98,45,77,175,192)] residue start finish (fun m => ((by decide : (875:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_876 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=876) : n ∉ S := by
  apply check_catalog 876 15311878092 n [
    ((4005820,30466800),2,2,1,51,32,81,107,156),
    ((30466801,98794080),4,1,1,14,8,9,23,29),
    ((98794081,542959200),3,1,2,87,17,104,164,202),
    ((542959201,1482278616),5,0,2,26,17,40,40,40),
    ((1482278617,14026446000),3,2,2,392,202,594,752,1144),
    ((14026446001,15311878092),7,1,1,13,12,19,27,34)] residue start finish (fun m => ((by decide : (876:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_880 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=880) : n ∉ S := by
  apply check_catalog 880 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,58820580),2,1,2,95,33,85,180,183),
    ((58820581,281232000),3,2,1,50,40,81,131,165),
    ((281232001,891596160),5,1,1,11,9,20,30,34),
    ((891596161,1701319788),4,1,2,82,20,102,167,200)] residue start finish (fun m => ((by decide : (880:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_890 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=890) : n ∉ S := by
  apply check_catalog 890 1701319788 n [
    ((4005820,10886400),3,1,1,11,6,10,20,31),
    ((10886401,58820580),2,1,2,98,58,60,158,205),
    ((58820581,542959200),3,1,2,81,20,101,150,216),
    ((542959201,1701319788),4,2,1,50,15,65,92,142)] residue start finish (fun m => ((by decide : (890:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_896 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=896) : n ∉ S := by
  apply check_catalog 896 15311878092 n [
    ((4005820,6032880),1,1,2,95,53,56,151,203),
    ((6032881,10886400),3,1,1,23,2,7,9,14),
    ((10886401,98794080),4,1,1,11,3,14,24,28),
    ((98794081,542959200),3,1,2,82,44,77,142,224),
    ((542959201,1291204800),7,1,0,3,2,4,4,4),
    ((1291204801,2552180400),4,2,1,94,38,63,94,119),
    ((2552180401,15311878092),5,2,1,50,21,71,98,148)] residue start finish (fun m => ((by decide : (896:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_901 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=901) : n ∉ S := by
  apply check_catalog 901 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,30466800),2,2,1,101,57,82,106,131),
    ((30466801,98794080),4,1,1,16,4,13,18,34),
    ((98794081,281232000),3,2,1,83,19,102,144,152),
    ((281232001,891596160),5,1,1,18,6,13,16,23),
    ((891596161,2552180400),4,2,1,86,34,48,109,123),
    ((2552180401,8031713760),6,1,1,14,2,16,17,31),
    ((8031713761,15311878092),5,2,1,87,16,41,128,153)] residue start finish (fun m => ((by decide : (901:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_910 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=910) : n ∉ S := by
  apply check_catalog 910 1701319788 n [
    ((4005820,10886400),3,1,1,16,0,16,21,30),
    ((10886401,58820580),2,1,2,98,48,70,168,195),
    ((58820581,143423460),6,1,0,3,0,3,3,3),
    ((143423461,891596160),5,1,1,14,0,14,15,29),
    ((891596161,1701319788),4,1,2,95,35,87,182,185)] residue start finish (fun m => ((by decide : (910:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_911 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=911) : n ∉ S := by
  apply check_catalog 911 15311878092 n [
    ((4005820,10886400),3,1,1,18,17,24,27,34),
    ((10886401,30466800),2,2,1,86,37,51,137,151),
    ((30466801,155849400),1,2,2,433,328,761,1153,1161),
    ((155849401,281232000),3,2,1,87,17,104,129,167),
    ((281232001,1519531650),2,2,2,411,387,662,926,1201),
    ((1519531651,8031713760),6,1,1,11,1,11,22,32),
    ((8031713761,15311878092),5,1,2,98,96,108,206,243)] residue start finish (fun m => ((by decide : (911:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_915 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=915) : n ∉ S := by
  apply check_catalog 915 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,58820580),2,1,2,102,8,110,155,208),
    ((58820581,281232000),3,2,1,69,26,95,145,151),
    ((281232001,891596160),5,1,1,11,9,20,30,34),
    ((891596161,1701319788),4,2,1,75,67,90,165,167)] residue start finish (fun m => ((by decide : (915:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_925 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=925) : n ∉ S := by
  apply check_catalog 925 1701319788 n [
    ((4005820,30466800),2,2,1,63,25,88,100,163),
    ((30466801,98794080),4,1,1,13,2,15,22,30),
    ((98794081,164245158),4,0,2,29,2,22,22,22),
    ((164245159,542959200),3,1,2,136,6,55,66,115),
    ((542959201,1519531650),2,2,2,425,100,263,688,900),
    ((1519531651,1701319788),4,1,2,127,2,22,100,120)] residue start finish (fun m => ((by decide : (925:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_931 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=931) : n ∉ S := by
  apply check_catalog 931 15311878092 n [
    ((4005820,6032880),1,1,2,87,11,98,158,196),
    ((6032881,30466800),2,2,1,69,41,91,97,147),
    ((30466801,155849400),1,2,2,343,98,441,648,991),
    ((155849401,891596160),5,1,1,13,1,8,21,28),
    ((891596161,2552180400),4,2,1,66,24,49,108,133),
    ((2552180401,8031713760),6,1,1,16,7,12,21,26),
    ((8031713761,15311878092),5,1,2,90,8,98,106,196)] residue start finish (fun m => ((by decide : (931:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_936 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=936) : n ∉ S := by
  apply check_catalog 936 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,15921360),5,1,0,3,1,3,3,3),
    ((15921361,58820580),2,1,2,116,1,117,166,197),
    ((58820581,281232000),3,2,1,62,4,54,67,117),
    ((281232001,1519531650),2,2,2,361,1,362,687,901),
    ((1519531651,14026446000),3,2,2,337,229,529,817,1117),
    ((14026446001,15311878092),5,1,2,98,86,118,216,233)] residue start finish (fun m => ((by decide : (936:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_945 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=945) : n ∉ S := by
  apply check_catalog 945 1701319788 n [
    ((4005820,10886400),3,1,1,16,0,16,21,30),
    ((10886401,58820580),2,1,2,97,35,83,133,230),
    ((58820581,281232000),3,2,1,51,35,86,135,161),
    ((281232001,891596160),5,1,1,14,0,14,15,29),
    ((891596161,1701319788),4,1,2,87,42,80,140,227)] residue start finish (fun m => ((by decide : (945:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_946 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=946) : n ∉ S := by
  apply check_catalog 946 15311878092 n [
    ((4005820,10886400),3,1,1,18,17,24,27,34),
    ((10886401,30466800),2,2,1,79,46,67,121,142),
    ((30466801,155849400),1,2,2,475,13,488,601,1076),
    ((155849401,542959200),3,1,2,80,27,94,174,192),
    ((542959201,2552180400),4,2,1,69,44,113,163,169),
    ((2552180401,8031713760),6,1,1,11,1,11,22,32),
    ((8031713761,15311878092),5,1,2,98,3,101,103,201)] residue start finish (fun m => ((by decide : (946:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_950 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=950) : n ∉ S := by
  apply check_catalog 950 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,58820580),2,1,2,87,40,78,138,225),
    ((58820581,164245158),4,0,2,26,25,48,48,48),
    ((164245159,891596160),5,1,1,11,9,20,30,34),
    ((891596161,1701319788),4,1,2,75,25,97,172,195)] residue start finish (fun m => ((by decide : (950:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_960 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=960) : n ∉ S := by
  apply check_catalog 960 1701319788 n [
    ((4005820,30466800),2,2,1,58,23,65,123,165),
    ((30466801,98794080),4,1,1,13,2,15,22,30),
    ((98794081,155849400),1,2,2,776,320,369,720,769),
    ((155849401,267723792),6,0,1,4,1,4,4,4),
    ((267723793,891596160),5,1,1,16,5,10,19,24),
    ((891596161,1701319788),4,1,2,85,30,92,177,190)] residue start finish (fun m => ((by decide : (960:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_966 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=966) : n ∉ S := by
  apply check_catalog 966 15311878092 n [
    ((4005820,30466800),2,2,1,50,27,77,111,161),
    ((30466801,98794080),4,1,1,11,3,14,24,28),
    ((98794081,281232000),3,2,1,72,9,37,84,112),
    ((281232001,1519531650),2,2,2,400,161,202,602,986),
    ((1519531651,3705106050),6,2,0,14,6,17,17,17),
    ((3705106051,8031713760),6,1,1,16,7,12,21,26),
    ((8031713761,15311878092),5,1,2,85,71,133,218,231)] residue start finish (fun m => ((by decide : (966:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_971 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=971) : n ∉ S := by
  apply check_catalog 971 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,15921360),5,1,0,3,1,3,3,3),
    ((15921361,29719872),5,0,1,4,2,6,6,6),
    ((29719873,98794080),4,1,1,16,4,13,18,34),
    ((98794081,542959200),3,1,2,90,32,89,179,187),
    ((542959201,2552180400),4,2,1,56,13,69,88,144),
    ((2552180401,14026446000),3,2,2,482,32,89,432,914),
    ((14026446001,15311878092),5,1,2,137,48,58,146,156)] residue start finish (fun m => ((by decide : (971:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_980 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=980) : n ∉ S := by
  apply check_catalog 980 1701319788 n [
    ((4005820,30466800),2,2,1,50,20,70,118,168),
    ((30466801,155849400),1,2,2,381,60,354,735,1029),
    ((155849401,891596160),5,1,1,14,0,14,15,29),
    ((891596161,1519531650),2,2,2,902,20,118,245,343),
    ((1519531651,1701319788),4,1,2,122,0,122,147,220)] residue start finish (fun m => ((by decide : (980:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_981 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=981) : n ∉ S := by
  apply check_catalog 981 15311878092 n [
    ((4005820,30466800),2,2,1,56,16,72,116,172),
    ((30466801,98794080),4,1,1,14,8,9,23,29),
    ((98794081,542959200),3,1,2,95,59,62,157,209),
    ((542959201,2552180400),4,2,1,50,8,58,99,149),
    ((2552180401,8031713760),6,1,1,11,1,11,22,32),
    ((8031713761,15311878092),5,1,2,82,61,143,208,241)] residue start finish (fun m => ((by decide : (981:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_985 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=985) : n ∉ S := by
  apply check_catalog 985 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,58820580),2,1,2,80,50,68,148,215),
    ((58820581,143423460),6,1,0,3,0,3,3,3),
    ((143423461,891596160),5,1,1,11,9,20,30,34),
    ((891596161,1701319788),4,1,2,98,60,62,160,207)] residue start finish (fun m => ((by decide : (985:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_995 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=995) : n ∉ S := by
  apply check_catalog 995 1701319788 n [
    ((4005820,10886400),3,1,1,11,6,10,20,31),
    ((10886401,30466800),2,2,1,72,30,58,130,158),
    ((30466801,155849400),1,2,2,441,390,699,1140,1174),
    ((155849401,542959200),3,1,2,116,45,76,125,241),
    ((542959201,1701319788),4,2,1,83,37,120,162,170)] residue start finish (fun m => ((by decide : (995:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1001 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=1001) : n ∉ S := by
  apply check_catalog 1001 15311878092 n [
    ((4005820,6032880),1,1,2,137,123,133,221,231),
    ((6032881,30466800),2,2,1,76,6,7,56,132),
    ((30466801,281232000),3,2,1,58,2,44,77,119),
    ((281232001,891596160),5,1,1,13,1,8,21,28),
    ((891596161,1519531650),2,2,2,601,482,531,1057,1106),
    ((1519531651,14026446000),3,2,2,392,177,569,777,1169),
    ((14026446001,15311878092),5,1,2,132,21,36,168,183)] residue start finish (fun m => ((by decide : (1001:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1006 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=1006) : n ∉ S := by
  apply check_catalog 1006 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,58820580),2,1,2,81,26,92,141,222),
    ((58820581,281232000),3,2,1,50,47,74,124,172),
    ((281232001,891596160),5,1,1,18,6,13,16,23),
    ((891596161,2552180400),4,2,1,75,74,83,158,174),
    ((2552180401,8031713760),6,1,1,14,2,16,17,31),
    ((8031713761,15311878092),5,1,2,95,76,128,223,226)] residue start finish (fun m => ((by decide : (1006:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1015 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=1015) : n ∉ S := by
  apply check_catalog 1015 1701319788 n [
    ((4005820,10886400),3,1,1,16,0,16,21,30),
    ((10886401,58820580),2,1,2,90,55,63,153,210),
    ((58820581,281232000),3,2,1,56,51,70,126,170),
    ((281232001,1519531650),2,2,2,482,153,210,553,1035),
    ((1519531651,1701319788),4,1,2,137,7,17,105,115)] residue start finish (fun m => ((by decide : (1015:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1016 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=1016) : n ∉ S := by
  apply check_catalog 1016 15311878092 n [
    ((4005820,10886400),3,1,1,18,17,24,27,34),
    ((10886401,30466800),2,2,1,75,2,11,86,102),
    ((30466801,98794080),4,1,1,14,8,9,23,29),
    ((98794081,155849400),1,2,2,902,383,481,608,706),
    ((155849401,542959200),3,1,2,122,24,97,122,244),
    ((542959201,2552180400),4,2,1,76,29,78,79,128),
    ((2552180401,15311878092),5,2,1,58,26,68,101,143)] residue start finish (fun m => ((by decide : (1016:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1020 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=1020) : n ∉ S := by
  apply check_catalog 1020 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,11337407),0,0,0,0,0,0,0,0),
    ((11337408,29719872),5,0,1,4,2,6,6,6),
    ((29719873,58820580),2,1,2,122,120,145,218,243),
    ((58820581,281232000),3,2,1,76,11,60,61,110),
    ((281232001,1701319788),4,2,1,58,20,62,95,137)] residue start finish (fun _ => patch_1020 n residue)
  · decide +kernel
  · decide +kernel

private theorem band_1030 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=1030) : n ∉ S := by
  apply check_catalog 1030 1701319788 n [
    ((4005820,10886400),3,1,1,11,6,10,20,31),
    ((10886401,30466800),2,2,1,75,18,93,95,170),
    ((30466801,98794080),4,1,1,13,2,15,22,30),
    ((98794081,542959200),3,1,2,101,10,111,160,206),
    ((542959201,1519531650),2,2,2,677,520,618,970,1068),
    ((1519531651,1701319788),4,1,2,97,37,85,135,232)] residue start finish (fun m => ((by decide : (1030:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1036 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=1036) : n ∉ S := by
  apply check_catalog 1036 15311878092 n [
    ((4005820,6032880),1,1,2,102,28,81,126,228),
    ((6032881,10886400),3,1,1,23,2,7,9,14),
    ((10886401,98794080),4,1,1,11,3,14,24,28),
    ((98794081,281232000),3,2,1,63,42,79,142,154),
    ((281232001,1519531650),2,2,2,475,76,287,762,826),
    ((1519531651,14026446000),3,2,2,387,254,504,842,1092),
    ((14026446001,15311878092),5,1,2,92,1,56,148,203)] residue start finish (fun m => ((by decide : (1036:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1041 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=1041) : n ∉ S := by
  apply check_catalog 1041 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,30466800),2,2,1,66,36,61,127,152),
    ((30466801,98794080),4,1,1,16,4,13,18,34),
    ((98794081,542959200),3,1,2,85,54,67,152,214),
    ((542959201,2552180400),4,2,1,51,4,53,104,153),
    ((2552180401,14026446000),3,2,2,503,312,459,887,1034),
    ((14026446001,15311878092),5,1,2,102,6,51,153,198)] residue start finish (fun m => ((by decide : (1041:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1050 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=1050) : n ∉ S := by
  apply check_catalog 1050 1701319788 n [
    ((4005820,30466800),2,2,1,62,0,13,63,125),
    ((30466801,155849400),1,2,2,500,25,525,564,1064),
    ((155849401,891596160),5,1,1,14,0,14,15,29),
    ((891596161,1701319788),4,1,2,102,10,112,157,210)] residue start finish (fun m => ((by decide : (1050:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1051 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=1051) : n ∉ S := by
  apply check_catalog 1051 15311878092 n [
    ((4005820,30466800),2,2,1,51,32,81,107,156),
    ((30466801,155849400),1,2,2,503,146,293,796,943),
    ((155849401,542959200),3,1,2,102,34,87,132,234),
    ((542959201,1519531650),2,2,2,576,457,506,1082,1131),
    ((1519531651,8031713760),6,1,1,11,1,11,22,32),
    ((8031713761,15311878092),5,2,1,63,3,66,103,166)] residue start finish (fun m => ((by decide : (1051:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1055 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=1055) : n ∉ S := by
  apply check_catalog 1055 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,58820580),2,1,2,98,43,75,173,190),
    ((58820581,542959200),3,1,2,76,25,96,145,221),
    ((542959201,1701319788),4,2,1,72,27,55,102,130)] residue start finish (fun m => ((by decide : (1055:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1065 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=1065) : n ∉ S := by
  apply check_catalog 1065 1701319788 n [
    ((4005820,10886400),3,1,1,11,6,10,20,31),
    ((10886401,58820580),2,1,2,75,23,95,170,193),
    ((58820581,143423460),6,1,0,3,0,3,3,3),
    ((143423461,281232000),3,2,1,94,20,45,76,101),
    ((281232001,1701319788),4,2,1,50,15,65,92,142)] residue start finish (fun m => ((by decide : (1065:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1071 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=1071) : n ∉ S := by
  apply check_catalog 1071 15311878092 n [
    ((4005820,6032880),1,1,2,80,21,88,168,186),
    ((6032881,10886400),3,1,1,23,2,7,9,14),
    ((10886401,98794080),4,1,1,11,3,14,24,28),
    ((98794081,542959200),3,1,2,98,37,84,182,184),
    ((542959201,4927354740),4,1,2,81,28,94,143,224),
    ((4927354741,15311878092),5,2,1,50,21,71,98,148)] residue start finish (fun m => ((by decide : (1071:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1076 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=1076) : n ∉ S := by
  apply check_catalog 1076 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,58820580),2,1,2,101,36,82,131,232),
    ((58820581,155849400),1,2,2,628,246,393,696,843),
    ((155849401,542959200),3,1,2,97,12,109,159,207),
    ((542959201,1291204800),7,1,0,3,2,4,4,4),
    ((1291204801,8031713760),6,1,1,14,2,16,17,31),
    ((8031713761,15311878092),5,1,2,87,23,83,121,181)] residue start finish (fun m => ((by decide : (1076:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1085 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=1085) : n ∉ S := by
  apply check_catalog 1085 1701319788 n [
    ((4005820,10886400),3,1,1,16,0,16,21,30),
    ((10886401,30466800),2,2,1,83,48,90,98,140),
    ((30466801,98794080),4,1,1,18,0,7,10,17),
    ((98794081,281232000),3,2,1,86,16,30,91,105),
    ((281232001,1519531650),2,2,2,392,140,223,615,973),
    ((1519531651,1701319788),4,1,2,80,52,70,150,217)] residue start finish (fun m => ((by decide : (1085:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1086 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=1086) : n ∉ S := by
  apply check_catalog 1086 15311878092 n [
    ((4005820,10886400),3,1,1,18,17,24,27,34),
    ((10886401,58820580),2,1,2,96,11,107,156,207),
    ((58820581,164245158),4,0,2,27,1,23,23,23),
    ((164245159,542959200),3,1,2,98,52,69,167,199),
    ((542959201,4927354740),4,1,2,76,23,99,148,219),
    ((4927354741,14026446000),3,2,2,375,167,542,804,1179),
    ((14026446001,15311878092),7,1,1,13,12,19,27,34)] residue start finish (fun m => ((by decide : (1086:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1090 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=1090) : n ∉ S := by
  apply check_catalog 1090 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,11337407),0,0,0,0,0,0,0,0),
    ((11337408,29719872),5,0,1,4,2,6,6,6),
    ((29719873,58820580),2,1,2,137,5,15,103,113),
    ((58820581,281232000),3,2,1,69,26,95,145,151),
    ((281232001,1519531650),2,2,2,382,103,260,603,985),
    ((1519531651,1701319788),3,2,2,356,201,495,851,1145)] residue start finish (fun _ => patch_1090 n residue)
  · decide +kernel
  · decide +kernel

private theorem band_1100 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=1100) : n ∉ S := by
  apply check_catalog 1100 1701319788 n [
    ((4005820,30466800),2,2,1,63,25,88,100,163),
    ((30466801,98794080),4,1,1,13,2,15,22,30),
    ((98794081,164245158),4,0,2,34,29,44,44,44),
    ((164245159,281232000),3,2,1,129,125,146,150,171),
    ((281232001,891596160),5,1,1,16,5,10,19,24),
    ((891596161,1519531650),2,2,2,588,163,200,788,800),
    ((1519531651,1701319788),4,1,2,132,127,142,225,240)] residue start finish (fun m => ((by decide : (1100:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1106 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=1106) : n ∉ S := by
  apply check_catalog 1106 15311878092 n [
    ((4005820,6032880),1,1,2,98,46,63,161,193),
    ((6032881,58820580),2,1,2,76,21,97,146,217),
    ((58820581,281232000),3,2,1,75,49,72,147,149),
    ((281232001,891596160),5,1,1,13,1,8,21,28),
    ((891596161,4927354740),4,1,2,101,38,84,133,234),
    ((4927354741,14026446000),3,2,2,677,399,497,849,947),
    ((14026446001,15311878092),5,1,2,97,28,78,126,176)] residue start finish (fun m => ((by decide : (1106:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1111 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=1111) : n ∉ S := by
  apply check_catalog 1111 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,18098640),3,0,2,34,4,19,19,19),
    ((18098641,155849400),1,2,2,392,36,428,661,1053),
    ((155849401,542959200),3,1,2,132,4,19,102,117),
    ((542959201,2552180400),4,2,1,79,18,39,118,139),
    ((2552180401,14026446000),3,2,2,475,4,117,592,754),
    ((14026446001,15311878092),5,1,2,80,13,93,111,191)] residue start finish (fun m => ((by decide : (1111:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1120 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=1120) : n ∉ S := by
  apply check_catalog 1120 1701319788 n [
    ((4005820,10886400),3,1,1,16,0,16,21,30),
    ((10886401,58820580),2,1,2,92,13,105,160,203),
    ((58820581,281232000),3,2,1,51,35,86,135,161),
    ((281232001,891596160),5,1,1,14,0,14,15,29),
    ((891596161,1701319788),4,1,2,98,45,77,175,192)] residue start finish (fun m => ((by decide : (1120:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1121 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=1121) : n ∉ S := by
  apply check_catalog 1121 15311878092 n [
    ((4005820,10886400),3,1,1,18,17,24,27,34),
    ((10886401,30466800),2,2,1,79,46,67,121,142),
    ((30466801,98794080),4,1,1,14,8,9,23,29),
    ((98794081,542959200),3,1,2,87,17,104,164,202),
    ((542959201,2552180400),4,2,1,69,44,113,163,169),
    ((2552180401,14026446000),3,2,2,343,164,507,839,1182),
    ((14026446001,15311878092),7,1,1,13,12,19,27,34)] residue start finish (fun m => ((by decide : (1121:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1125 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=1125) : n ∉ S := by
  apply check_catalog 1125 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,58820580),2,1,2,95,33,85,180,183),
    ((58820581,155849400),1,2,2,450,50,500,589,1039),
    ((155849401,891596160),5,1,1,11,9,20,30,34),
    ((891596161,1701319788),4,1,2,82,20,102,167,200)] residue start finish (fun m => ((by decide : (1125:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1135 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=1135) : n ∉ S := by
  apply check_catalog 1135 1701319788 n [
    ((4005820,30466800),2,2,1,58,23,65,123,165),
    ((30466801,98794080),4,1,1,13,2,15,22,30),
    ((98794081,542959200),3,1,2,81,20,101,150,216),
    ((542959201,1701319788),4,2,1,62,22,72,85,135)] residue start finish (fun m => ((by decide : (1135:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1141 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=1141) : n ∉ S := by
  apply check_catalog 1141 15311878092 n [
    ((4005820,30466800),2,2,1,50,27,77,111,161),
    ((30466801,98794080),4,1,1,11,3,14,24,28),
    ((98794081,542959200),3,1,2,82,44,77,142,224),
    ((542959201,1519531650),2,2,2,734,377,427,1161,1211),
    ((1519531651,4927354740),4,1,2,136,129,178,189,238),
    ((4927354741,15311878092),5,2,1,83,1,43,126,168)] residue start finish (fun m => ((by decide : (1141:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1146 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=1146) : n ∉ S := by
  apply check_catalog 1146 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,18098640),3,0,2,29,26,46,46,46),
    ((18098641,58820580),2,1,2,136,127,176,187,236),
    ((58820581,164245158),4,0,2,26,25,48,48,48),
    ((164245159,542959200),3,1,2,127,124,144,222,242),
    ((542959201,2552180400),4,2,1,56,13,69,88,144),
    ((2552180401,8031713760),6,1,1,14,2,16,17,31),
    ((8031713761,15311878092),5,2,1,73,23,48,121,146)] residue start finish (fun m => ((by decide : (1146:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1155 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=1155) : n ∉ S := by
  apply check_catalog 1155 1701319788 n [
    ((4005820,30466800),2,2,1,50,20,70,118,168),
    ((30466801,98794080),4,1,1,18,0,7,10,17),
    ((98794081,281232000),3,2,1,75,56,65,140,156),
    ((281232001,891596160),5,1,1,14,0,14,15,29),
    ((891596161,1701319788),4,1,2,95,35,87,182,185)] residue start finish (fun m => ((by decide : (1155:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1156 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=1156) : n ∉ S := by
  apply check_catalog 1156 15311878092 n [
    ((4005820,30466800),2,2,1,56,16,72,116,172),
    ((30466801,155849400),1,2,2,482,173,516,573,916),
    ((155849401,281232000),3,2,1,73,24,97,122,174),
    ((281232001,2552180400),4,2,1,50,8,58,99,149),
    ((2552180401,8031713760),6,1,1,11,1,11,22,32),
    ((8031713761,15311878092),5,1,2,98,96,108,206,243)] residue start finish (fun m => ((by decide : (1156:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1160 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=1160) : n ∉ S := by
  apply check_catalog 1160 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,58820580),2,1,2,102,8,110,155,208),
    ((58820581,155849400),1,2,2,576,220,269,820,869),
    ((155849401,891596160),5,1,1,11,9,20,30,34),
    ((891596161,1701319788),4,2,1,63,60,97,160,172)] residue start finish (fun m => ((by decide : (1160:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1170 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=1170) : n ∉ S := by
  apply check_catalog 1170 1701319788 n [
    ((4005820,10886400),3,1,1,11,6,10,20,31),
    ((10886401,58820580),2,1,2,82,18,100,165,198),
    ((58820581,155849400),1,2,2,734,299,349,740,790),
    ((155849401,411301800),5,2,0,14,4,15,15,15),
    ((411301801,891596160),5,1,1,16,5,10,19,24),
    ((891596161,1701319788),4,2,1,83,37,120,162,170)] residue start finish (fun m => ((by decide : (1170:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1176 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=1176) : n ∉ S := by
  apply check_catalog 1176 15311878092 n [
    ((4005820,6032880),1,1,2,87,11,98,158,196),
    ((6032881,30466800),2,2,1,76,6,7,56,132),
    ((30466801,281232000),3,2,1,58,2,44,77,119),
    ((281232001,891596160),5,1,1,13,1,8,21,28),
    ((891596161,1519531650),2,2,2,951,657,706,882,931),
    ((1519531651,2552180400),4,2,1,136,59,73,84,98),
    ((2552180401,8031713760),6,1,1,16,7,12,21,26),
    ((8031713761,15311878092),5,1,2,90,8,98,106,196)] residue start finish (fun m => ((by decide : (1176:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1181 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=1181) : n ∉ S := by
  apply check_catalog 1181 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,30466800),2,2,1,94,22,47,141,166),
    ((30466801,281232000),3,2,1,50,47,74,124,172),
    ((281232001,891596160),5,1,1,18,6,13,16,23),
    ((891596161,4927354740),4,1,2,96,13,109,158,209),
    ((4927354741,13352724126),6,0,2,27,23,45,45,45),
    ((13352724127,15311878092),5,1,2,98,86,118,216,233)] residue start finish (fun m => ((by decide : (1181:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1190 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=1190) : n ∉ S := by
  apply check_catalog 1190 1701319788 n [
    ((4005820,10886400),3,1,1,16,0,16,21,30),
    ((10886401,58820580),2,1,2,97,35,83,133,230),
    ((58820581,281232000),3,2,1,56,51,70,126,170),
    ((281232001,891596160),5,1,1,14,0,14,15,29),
    ((891596161,1701319788),4,1,2,87,42,80,140,227)] residue start finish (fun m => ((by decide : (1190:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1191 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=1191) : n ∉ S := by
  apply check_catalog 1191 15311878092 n [
    ((4005820,10886400),3,1,1,18,17,24,27,34),
    ((10886401,30466800),2,2,1,75,2,11,86,102),
    ((30466801,98794080),4,1,1,14,8,9,23,29),
    ((98794081,542959200),3,1,2,80,27,94,174,192),
    ((542959201,2552180400),4,2,1,76,29,78,79,128),
    ((2552180401,15311878092),5,2,1,58,26,68,101,143)] residue start finish (fun m => ((by decide : (1191:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1195 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=1195) : n ∉ S := by
  apply check_catalog 1195 1701319788 n [
    ((4005820,10886400),3,1,1,14,5,11,25,26),
    ((10886401,58820580),2,1,2,87,40,78,138,225),
    ((58820581,281232000),3,2,1,76,11,60,61,110),
    ((281232001,1701319788),4,2,1,58,20,62,95,137)] residue start finish (fun m => ((by decide : (1195:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1205 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788)
    (residue : n%1225=1205) : n ∉ S := by
  apply check_catalog 1205 1701319788 n [
    ((4005820,10886400),3,1,1,11,6,10,20,31),
    ((10886401,30466800),2,2,1,75,18,93,95,170),
    ((30466801,155849400),1,2,2,531,279,810,1104,1210),
    ((155849401,281232000),3,2,1,66,6,31,90,115),
    ((281232001,891596160),5,1,1,16,5,10,19,24),
    ((891596161,1701319788),4,1,2,85,30,92,177,190)] residue start finish (fun m => ((by decide : (1205:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1211 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=1211) : n ∉ S := by
  apply check_catalog 1211 15311878092 n [
    ((4005820,6032880),1,1,2,122,18,91,116,238),
    ((6032881,10886400),3,1,1,23,2,7,9,14),
    ((10886401,98794080),4,1,1,11,3,14,24,28),
    ((98794081,281232000),3,2,1,63,42,79,142,154),
    ((281232001,1519531650),2,2,2,400,112,251,651,937),
    ((1519531651,14026446000),3,2,2,362,217,492,854,1129),
    ((14026446001,15311878092),5,1,2,85,71,133,218,231)] residue start finish (fun m => ((by decide : (1211:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

private theorem band_1216 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092)
    (residue : n%1225=1216) : n ∉ S := by
  apply check_catalog 1216 15311878092 n [
    ((4005820,10886400),3,1,1,13,4,12,19,32),
    ((10886401,30466800),2,2,1,66,36,61,127,152),
    ((30466801,98794080),4,1,1,16,4,13,18,34),
    ((98794081,542959200),3,1,2,90,32,89,179,187),
    ((542959201,2552180400),4,2,1,51,4,53,104,153),
    ((2552180401,8031713760),6,1,1,14,2,16,17,31),
    ((8031713761,14026446000),3,2,2,678,187,334,1012,1159),
    ((14026446001,15311878092),5,1,2,137,48,58,146,156)] residue start finish (fun m => ((by decide : (1216:ℕ) ∉ [40,110,285,840,845,1020,1090]) m).elim)
  · decide +kernel
  · decide +kernel

theorem below_0 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788) (cl : n%35=0) : n ∉ S := by
  have select (i : Fin 35) : n%1225=35*i.val+0 → n ∉ S := by
    fin_cases i
    · exact band_0 n start finish
    · exact band_35 n start finish
    · exact band_70 n start finish
    · exact band_105 n start finish
    · exact band_140 n start finish
    · exact band_175 n start finish
    · exact band_210 n start finish
    · exact band_245 n start finish
    · exact band_280 n start finish
    · exact band_315 n start finish
    · exact band_350 n start finish
    · exact band_385 n start finish
    · exact band_420 n start finish
    · exact band_455 n start finish
    · exact band_490 n start finish
    · exact band_525 n start finish
    · exact band_560 n start finish
    · exact band_595 n start finish
    · exact band_630 n start finish
    · exact band_665 n start finish
    · exact band_700 n start finish
    · exact band_735 n start finish
    · exact band_770 n start finish
    · exact band_805 n start finish
    · exact band_840 n start finish
    · exact band_875 n start finish
    · exact band_910 n start finish
    · exact band_945 n start finish
    · exact band_980 n start finish
    · exact band_1015 n start finish
    · exact band_1050 n start finish
    · exact band_1085 n start finish
    · exact band_1120 n start finish
    · exact band_1155 n start finish
    · exact band_1190 n start finish
  have lt := Nat.mod_lt n (by decide : 0 < 1225)
  have bound : n%1225/35 < 35 := (Nat.div_lt_iff_lt_mul (by decide)).mpr lt
  apply select ⟨_,bound⟩
  have eq := Nat.mod_add_div (n%1225) 35
  rw [Nat.mod_mod_of_dvd n (by decide : 35 ∣ 1225),cl] at eq
  dsimp; omega

theorem below_1 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092) (cl : n%35=1) : n ∉ S := by
  have select (i : Fin 35) : n%1225=35*i.val+1 → n ∉ S := by
    fin_cases i
    · exact band_1 n start finish
    · exact band_36 n start finish
    · exact band_71 n start finish
    · exact band_106 n start finish
    · exact band_141 n start finish
    · exact band_176 n start finish
    · exact band_211 n start finish
    · exact band_246 n start finish
    · exact band_281 n start finish
    · exact band_316 n start finish
    · exact band_351 n start finish
    · exact band_386 n start finish
    · exact band_421 n start finish
    · exact band_456 n start finish
    · exact band_491 n start finish
    · exact band_526 n start finish
    · exact band_561 n start finish
    · exact band_596 n start finish
    · exact band_631 n start finish
    · exact band_666 n start finish
    · exact band_701 n start finish
    · exact band_736 n start finish
    · exact band_771 n start finish
    · exact band_806 n start finish
    · exact band_841 n start finish
    · exact band_876 n start finish
    · exact band_911 n start finish
    · exact band_946 n start finish
    · exact band_981 n start finish
    · exact band_1016 n start finish
    · exact band_1051 n start finish
    · exact band_1086 n start finish
    · exact band_1121 n start finish
    · exact band_1156 n start finish
    · exact band_1191 n start finish
  have lt := Nat.mod_lt n (by decide : 0 < 1225)
  have bound : n%1225/35 < 35 := (Nat.div_lt_iff_lt_mul (by decide)).mpr lt
  apply select ⟨_,bound⟩
  have eq := Nat.mod_add_div (n%1225) 35
  rw [Nat.mod_mod_of_dvd n (by decide : 35 ∣ 1225),cl] at eq
  dsimp; omega

theorem below_5 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788) (cl : n%35=5) : n ∉ S := by
  have select (i : Fin 35) : n%1225=35*i.val+5 → n ∉ S := by
    fin_cases i
    · exact band_5 n start finish
    · exact band_40 n start finish
    · exact band_75 n start finish
    · exact band_110 n start finish
    · exact band_145 n start finish
    · exact band_180 n start finish
    · exact band_215 n start finish
    · exact band_250 n start finish
    · exact band_285 n start finish
    · exact band_320 n start finish
    · exact band_355 n start finish
    · exact band_390 n start finish
    · exact band_425 n start finish
    · exact band_460 n start finish
    · exact band_495 n start finish
    · exact band_530 n start finish
    · exact band_565 n start finish
    · exact band_600 n start finish
    · exact band_635 n start finish
    · exact band_670 n start finish
    · exact band_705 n start finish
    · exact band_740 n start finish
    · exact band_775 n start finish
    · exact band_810 n start finish
    · exact band_845 n start finish
    · exact band_880 n start finish
    · exact band_915 n start finish
    · exact band_950 n start finish
    · exact band_985 n start finish
    · exact band_1020 n start finish
    · exact band_1055 n start finish
    · exact band_1090 n start finish
    · exact band_1125 n start finish
    · exact band_1160 n start finish
    · exact band_1195 n start finish
  have lt := Nat.mod_lt n (by decide : 0 < 1225)
  have bound : n%1225/35 < 35 := (Nat.div_lt_iff_lt_mul (by decide)).mpr lt
  apply select ⟨_,bound⟩
  have eq := Nat.mod_add_div (n%1225) 35
  rw [Nat.mod_mod_of_dvd n (by decide : 35 ∣ 1225),cl] at eq
  dsimp; omega

theorem below_15 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 1701319788) (cl : n%35=15) : n ∉ S := by
  have select (i : Fin 35) : n%1225=35*i.val+15 → n ∉ S := by
    fin_cases i
    · exact band_15 n start finish
    · exact band_50 n start finish
    · exact band_85 n start finish
    · exact band_120 n start finish
    · exact band_155 n start finish
    · exact band_190 n start finish
    · exact band_225 n start finish
    · exact band_260 n start finish
    · exact band_295 n start finish
    · exact band_330 n start finish
    · exact band_365 n start finish
    · exact band_400 n start finish
    · exact band_435 n start finish
    · exact band_470 n start finish
    · exact band_505 n start finish
    · exact band_540 n start finish
    · exact band_575 n start finish
    · exact band_610 n start finish
    · exact band_645 n start finish
    · exact band_680 n start finish
    · exact band_715 n start finish
    · exact band_750 n start finish
    · exact band_785 n start finish
    · exact band_820 n start finish
    · exact band_855 n start finish
    · exact band_890 n start finish
    · exact band_925 n start finish
    · exact band_960 n start finish
    · exact band_995 n start finish
    · exact band_1030 n start finish
    · exact band_1065 n start finish
    · exact band_1100 n start finish
    · exact band_1135 n start finish
    · exact band_1170 n start finish
    · exact band_1205 n start finish
  have lt := Nat.mod_lt n (by decide : 0 < 1225)
  have bound : n%1225/35 < 35 := (Nat.div_lt_iff_lt_mul (by decide)).mpr lt
  apply select ⟨_,bound⟩
  have eq := Nat.mod_add_div (n%1225) 35
  rw [Nat.mod_mod_of_dvd n (by decide : 35 ∣ 1225),cl] at eq
  dsimp; omega

theorem below_21 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092) (cl : n%35=21) : n ∉ S := by
  have select (i : Fin 35) : n%1225=35*i.val+21 → n ∉ S := by
    fin_cases i
    · exact band_21 n start finish
    · exact band_56 n start finish
    · exact band_91 n start finish
    · exact band_126 n start finish
    · exact band_161 n start finish
    · exact band_196 n start finish
    · exact band_231 n start finish
    · exact band_266 n start finish
    · exact band_301 n start finish
    · exact band_336 n start finish
    · exact band_371 n start finish
    · exact band_406 n start finish
    · exact band_441 n start finish
    · exact band_476 n start finish
    · exact band_511 n start finish
    · exact band_546 n start finish
    · exact band_581 n start finish
    · exact band_616 n start finish
    · exact band_651 n start finish
    · exact band_686 n start finish
    · exact band_721 n start finish
    · exact band_756 n start finish
    · exact band_791 n start finish
    · exact band_826 n start finish
    · exact band_861 n start finish
    · exact band_896 n start finish
    · exact band_931 n start finish
    · exact band_966 n start finish
    · exact band_1001 n start finish
    · exact band_1036 n start finish
    · exact band_1071 n start finish
    · exact band_1106 n start finish
    · exact band_1141 n start finish
    · exact band_1176 n start finish
    · exact band_1211 n start finish
  have lt := Nat.mod_lt n (by decide : 0 < 1225)
  have bound : n%1225/35 < 35 := (Nat.div_lt_iff_lt_mul (by decide)).mpr lt
  apply select ⟨_,bound⟩
  have eq := Nat.mod_add_div (n%1225) 35
  rw [Nat.mod_mod_of_dvd n (by decide : 35 ∣ 1225),cl] at eq
  dsimp; omega

theorem below_26 (n : ℕ) (start : 4005819 < n) (finish : n ≤ 15311878092) (cl : n%35=26) : n ∉ S := by
  have select (i : Fin 35) : n%1225=35*i.val+26 → n ∉ S := by
    fin_cases i
    · exact band_26 n start finish
    · exact band_61 n start finish
    · exact band_96 n start finish
    · exact band_131 n start finish
    · exact band_166 n start finish
    · exact band_201 n start finish
    · exact band_236 n start finish
    · exact band_271 n start finish
    · exact band_306 n start finish
    · exact band_341 n start finish
    · exact band_376 n start finish
    · exact band_411 n start finish
    · exact band_446 n start finish
    · exact band_481 n start finish
    · exact band_516 n start finish
    · exact band_551 n start finish
    · exact band_586 n start finish
    · exact band_621 n start finish
    · exact band_656 n start finish
    · exact band_691 n start finish
    · exact band_726 n start finish
    · exact band_761 n start finish
    · exact band_796 n start finish
    · exact band_831 n start finish
    · exact band_866 n start finish
    · exact band_901 n start finish
    · exact band_936 n start finish
    · exact band_971 n start finish
    · exact band_1006 n start finish
    · exact band_1041 n start finish
    · exact band_1076 n start finish
    · exact band_1111 n start finish
    · exact band_1146 n start finish
    · exact band_1181 n start finish
    · exact band_1216 n start finish
  have lt := Nat.mod_lt n (by decide : 0 < 1225)
  have bound : n%1225/35 < 35 := (Nat.div_lt_iff_lt_mul (by decide)).mpr lt
  apply select ⟨_,bound⟩
  have eq := Nat.mod_add_div (n%1225) 35
  rw [Nat.mod_mod_of_dvd n (by decide : 35 ∣ 1225),cl] at eq
  dsimp; omega

end PracticalOctagonal

namespace PracticalOctagonal
open OMA.S_oeis_a373610

/-- Six residue classes admit no further exceptional integer after 4005819. -/
theorem all_six (n : ℕ) (large : 4005819 < n) (five : n%5=0 ∨ n%5=1)
    (seven : n%7=0 ∨ n%7=1 ∨ n%7=5) : n ∉ S := by
  have f := Nat.mod_mod_of_dvd n (by decide : 5 ∣ 35)
  have s := Nat.mod_mod_of_dvd n (by decide : 7 ∣ 35)
  have tab : ∀ i : Fin 35, (i.val%5=0 ∨ i.val%5=1) →
      (i.val%7=0 ∨ i.val%7=1 ∨ i.val%7=5) →
      i.val=0 ∨ i.val=1 ∨ i.val=5 ∨ i.val=15 ∨ i.val=21 ∨ i.val=26 := by decide
  have types := tab ⟨n%35,Nat.mod_lt _ (by decide)⟩
  dsimp only at types
  rw [f,s] at types
  rcases types five seven with h|h|h|h|h|h
  · by_cases big : 1701319788 ≤ n
    · exact cover_0 n big seven (by rw [← f,h])
    · exact below_0 n large (by omega) h
  · by_cases big : 15311878092 ≤ n
    · exact cover_1 n big seven (by rw [← f,h])
    · exact below_1 n large (by omega) h
  · by_cases big : 1701319788 ≤ n
    · exact cover_0 n big seven (by rw [← f,h])
    · exact below_5 n large (by omega) h
  · by_cases big : 1701319788 ≤ n
    · exact cover_0 n big seven (by rw [← f,h])
    · exact below_15 n large (by omega) h
  · by_cases big : 15311878092 ≤ n
    · exact cover_1 n big seven (by rw [← f,h])
    · exact below_21 n large (by omega) h
  · by_cases big : 15311878092 ≤ n
    · exact cover_1 n big seven (by rw [← f,h])
    · exact below_26 n large (by omega) h

end PracticalOctagonal


/-!
# A373610: the residue class `n ≡ 8 (mod 25)`

`Q(x) = x (3 x - 2)` is the octagonal index map.  Modulo `25` the equation
`Q(y) ≡ 8` is equivalent to `y ≡ 2 (mod 5)`: the five solutions in `[0, 25)` are
`2, 7, 12, 17, 22`.  Hence for an auxiliary scale `t = 2·3^a` with `5 ∤ t` and any
target `n ≡ 8 (mod 25)` there is an index `x = u + j t` with `j < 5` and
`Q(x) ≡ n (mod 25)`; together with `Q(u) ≡ n (mod t)` this gives
`Q(x) ≡ n (mod 25t)`, and since `x < 5t` we get `Q(x) < 75 t²`.

So for `75 t² ≤ n ≤ 25 t · σ(25 t)` the number `n = (25 t) y + Q(x)` is a practical
number plus an octagonal number, because `25 t = 2·3^a·5²` is practical (Margenstern)
and `y ≤ σ(25 t)`.

The window `[75 t², 25 t σ(25 t)]` is about `23` times wide, so two seeds
`t = 18·9^h` and `t = 54·9^h` per annulus `[24300·81^h, 24300·81^(h+1)]` suffice,
and every `n ≡ 8 (mod 25)` with `n ≥ 24300` is covered.
-/

namespace A373610Mod25

open OMA.S_oeis_a373610
open PracticalOctagonal

/-! ## The five octagonal roots modulo 25 -/

/-- Among any five indices `u, u+t, …, u+4t` with `5 ∤ t` there is one whose octagonal
index is `≡ 8 (mod 25)`. -/
lemma mark_five (t u : ℕ) (ht : t % 5 ≠ 0) :
    ∃ j < 5, (u + j*t)*(3*(u+j*t)-2) ≡ 8 [MOD 25] := by
  have key : ∀ a b : ZMod 25, b.val % 5 ≠ 0 →
      ∃ j : Fin 5, (a + j.val*b)*(3*(a + j.val*b)-2) = 8 := by decide
  have hval : (t : ZMod 25).val % 5 ≠ 0 := by
    have h : ((t : ZMod 25).val : ℕ) ≡ t [MOD 25] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simp
    have h5 : (t : ZMod 25).val % 5 = t % 5 := h.of_dvd (by decide : 5 ∣ 25)
    omega
  obtain ⟨j, hj⟩ := key (u : ZMod 25) (t : ZMod 25) hval
  refine ⟨j.val, j.isLt, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [cast_index]
  push_cast
  exact hj

/-- `2·3^a` is never divisible by `5`. -/
lemma two_pow_three_mod_five (a : ℕ) :
    (2*3^a) % 5 = 1 ∨ (2*3^a) % 5 = 2 ∨ (2*3^a) % 5 = 3 ∨ (2*3^a) % 5 = 4 := by
  induction a with
  | zero => decide
  | succ a ih =>
    have h : 2*3^(a+1) = (2*3^a)*3 := by rw [pow_succ]; ring
    rw [h, Nat.mul_mod]
    rcases ih with e|e|e|e <;> rw [e] <;> decide

/-! ## Practical scales `25 · 2 · 3^a` -/

lemma practical_25 (a : ℕ) (ha : 2 ≤ a) : IsPractical (25*(2*3^a)) := by
  have h : 25*(2*3^a) = (2*3^a)*5^2 := by ring
  rw [h]
  refine practical_smooth 5 a 2 (by decide) ?_
  have : 3^2 ≤ 3^a := Nat.pow_le_pow_right (by decide) ha
  omega

/-! ## The window engine -/

/-- If `t = 2·3^a` with `a ≥ 2` and `n ≡ 8 (mod 25)` lies in `[3(5t)², 25t σ(25t)]`,
then `n` is a practical number plus an octagonal number. -/
theorem window_25 (a t n : ℕ) (ha : 2 ≤ a) (shapeT : t = 2*3^a) (same : n % 25 = 8)
    (low : 3*(5*t)^2 ≤ n)
    (high : n ≤ (25*t) * (∑ d ∈ (25*t).divisors, d)) : n ∉ S := by
  have tp : 0 < t := by rw [shapeT]; positivity
  have cop : Nat.Coprime 25 t := by
    rw [shapeT]
    exact (by decide : Nat.Coprime 25 2).mul_right ((by decide : Nat.Coprime 25 3).pow_right a)
  have rootBase : ∃ u < t, u*(3*u-2) ≡ n [MOD t] := by
    obtain ⟨x,hx⟩ := root_three a n
    have nt (z : ZMod 2) : z*(3*z-2)=z := by revert z; decide
    have parity : n*(3*n-2) ≡ n [MOD 2] := (ZMod.natCast_eq_natCast_iff ..).mp (by rw [cast_index,nt])
    have : NeZero (2*3^a) := ⟨by positivity⟩
    rw [shapeT]
    exact combine_roots _ _ n x n ((by decide : Nat.Coprime 2 3).pow_right _) parity hx
  obtain ⟨u,ult,uroot⟩ := rootBase
  have ht5 : t % 5 ≠ 0 := by
    rw [shapeT]
    rcases two_pow_three_mod_five a with e|e|e|e <;> omega
  obtain ⟨j, jl, hmark⟩ := mark_five t u ht5
  let x := u + j*t
  have xx : x < 5*t := by
    have h4 : j*t ≤ 4*t := Nat.mul_le_mul_right t (by omega)
    dsimp [x]; omega
  have xt : x*(3*x-2) ≡ n [MOD t] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    have old := (ZMod.natCast_eq_natCast_iff ..).mpr uroot
    rw [cast_index] at old ⊢
    simpa only [x, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero] using old
  have x25 : x*(3*x-2) ≡ n [MOD 25] :=
    hmark.trans (by rw [Nat.ModEq, same, Nat.mod_eq_of_lt (by decide : 8 < 25)])
  have win : x*(3*x-2) ≡ n [MOD 25*t] :=
    (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨x25, xt⟩
  have lt : x*(3*x-2) < n := by
    have sq := Nat.pow_lt_pow_left xx (by decide : 2≠0)
    have le := Nat.mul_le_mul_left x (Nat.sub_le (3*x) 2)
    nlinarith only [sq,low,le]
  obtain ⟨y,eq⟩ := (Nat.modEq_iff_dvd' lt.le).mp win
  have E : 25*t*y+x*(3*x-2) = n := by omega
  have practical : IsPractical (25*t) := by rw [shapeT]; exact practical_25 a ha
  have ypos : 0<y := by
    by_contra! bad
    have : y=0 := by omega
    simp [this] at E
    omega
  have ybound := Nat.le_of_mul_le_mul_left (le_trans (by omega : 25*t*y ≤ n) high)
    (Nat.mul_pos (by decide) tp)
  exact fun failure => failure.2 ⟨25*t*y,x,practical_mul practical ypos (by omega),E.symm⟩

/-! ## Scaling by powers of `9` -/

/-- The window scales by `81^h` with `t` replaced by `9^h t`. -/
theorem scaled_window_25 (a s W h n : ℕ) (ha : 2 ≤ a) (shape : 2*3^a = s) (base : 5 ≤ s)
    (weight : (∑ d ∈ (25*s).divisors, d) = W) (same : n % 25 = 8)
    (low : 75*s^2*81^h ≤ n) (high : n ≤ 25*s*W*81^h) : n ∉ S := by
  let z := 9^h
  have zpos : 0<z := by dsimp [z]; positivity
  have zs : z^2=81^h := by dsimp [z]; rw [← pow_mul,Nat.mul_comm h 2,pow_mul]; rfl
  have ht : 2*3^(a+2*h) = z*s := by
    rw [pow_add,pow_mul,←shape]; dsimp [z]; ring
  apply window_25 (a+2*h) (z*s) n (by omega) ht.symm same
  · rw [← zs] at low
    convert low using 1
    ring
  · have H := sigma_mul_lower z (25*s) zpos (by omega)
    rw [weight, show z*(25*s) = 25*(z*s) by ring] at H
    calc
      n ≤ 25*s*W*81^h := high
      _ = (25*(z*s))*(z*W) := by rw [← zs]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ H

/-- Every `n ≥ A` lies in an annulus `[A·81^h, 81·A·81^h)`. -/
theorem annulus_25 (A n : ℕ) (apos : 0<A) (large : A≤n) :
    ∃ h : ℕ, A*81^h≤n ∧ n < (81*A)*81^h := by
  let h := Nat.log 81 (n/A)
  have q : 0<n/A := Nat.div_pos large apos
  have L := Nat.pow_log_le_self 81 q.ne'
  have U := Nat.lt_pow_succ_log_self (by decide : 1<81) (n/A)
  refine ⟨h,?_,?_⟩
  · simpa [h,Nat.mul_comm] using (Nat.le_div_iff_mul_le apos).mp L
  · have B := (Nat.div_lt_iff_lt_mul apos).mp U
    change n < 81^(h+1)*A at B
    rw [pow_succ] at B
    convert B using 1; ring

/-! ## The cover -/

/-- Every `n ≡ 8 (mod 25)` with `n ≥ 24300` is a practical number plus an octagonal
number.  The two seeds `t = 18·9^h` and `t = 54·9^h` cover the annulus
`[24300·81^h, 24300·81^(h+1))`. -/
lemma sigma_25_18 : (∑ d ∈ (25*18).divisors, d) = 1209 := by
  have := base_sigma 2 2 0
  rw [show (2*3^2)*(5^2*7^0) = 25*18 by decide] at this
  rw [this]; decide

lemma sigma_25_54 : (∑ d ∈ (25*54).divisors, d) = 3720 := by
  have := base_sigma 3 2 0
  rw [show (2*3^3)*(5^2*7^0) = 25*54 by decide] at this
  rw [this]; decide

theorem cover_25 (n : ℕ) (large : 24300 ≤ n) (same : n % 25 = 8) : n ∉ S := by
  obtain ⟨h, lower, upper⟩ := annulus_25 24300 n (by decide) large
  by_cases h0 : n ≤ 544050*81^h
  · apply scaled_window_25 2 18 1209 h n (by decide) (by decide) (by decide) sigma_25_18 same
    · change 24300*81^h ≤ n; omega
    · change n ≤ 544050*81^h; omega
  · apply scaled_window_25 3 54 3720 h n (by decide) (by decide) (by decide) sigma_25_54 same
    · change 218700*81^h ≤ n; omega
    · change n ≤ 5022000*81^h; omega

/-- **The target bound**: every non-representable `n ≡ 8 (mod 25)` is at most `4005819`. -/
theorem bound_mod25_eight (n : ℕ) (hn : n ∈ OMA.S_oeis_a373610.S) (r : n % 25 = 8) :
    n ≤ 4005819 := by
  by_contra h
  exact cover_25 n (by omega) r hn

end A373610Mod25



/-!
# A373610: the residue class `n ≡ 16 (mod 49)`

`Q(x) = x (3 x - 2)` is the octagonal index map; `3 Q(x) + 1 = (3 x - 1)^2`.

## The 7-adic vertex

Modulo `7` one has `Q(x) ≡ -1/3`, and the only solution in `[0, 7)` is `x ≡ 1/3 ≡ 5`,
where the derivative `6 x - 2` vanishes.  Writing `x = 5 + 7 j` gives
`Q(x) = (5 + 7j)(13 + 21j) = 16 + 49 (3j² + 4j + 1)`, so `Q(x) ≡ 16 (mod 49)` for every
`x ≡ 5 (mod 7)`; conversely `Q(x) ≡ 16 (mod 49)` forces `x ≡ 5 (mod 7)`.  Hence the
solutions of `Q ≡ 16 (mod 49)` are exactly the seven indices `5, 12, 19, …, 47`, i.e. the
multiples of `7` are lifted to a whole *cycle of seven* with cyclic gap `7`.

## The window

Let `t = 2·3^a` (`a ≥ 2`) and `n ≡ 16 (mod 49)`.  Since `t` is coprime to `49` and
`t % 7 ≠ 0`, the seven indices `u, u + t, …, u + 6t` are congruent modulo `7` to an
arithmetic progression with step `t ≠ 0 (mod 7)`, so exactly one of them, `x = u + j t`
with `j < 7`, has `x ≡ 5 (mod 7)`; hence `Q(x) ≡ 16 ≡ n (mod 49)`.  Together with
`Q(u) ≡ n (mod t)` (every residue is an octagonal index modulo a power of `3`) this
gives `Q(x) ≡ n (mod 49 t)`, and `x < 7 t` gives `Q(x) < 147 t²`.

So for `147 t² ≤ n ≤ 49 t · σ(49 t)` the number `n = (49 t) y + Q(x)` is a practical
number plus an octagonal number: `49 t = 2·3^a·7²` is practical (Margenstern's
characterisation) and `y ≤ σ(49 t)`.

## The cover

The window is about `24` times wide.  Two seeds per annulus `[A·81^h, 81·A·81^(h+1))`,
`t = 18·9^h` and `t = 54·9^h`, cover everything:

* `t = 18`:  window `[47628, 1960686]`,
* `t = 54`:  window `[428652, 18098640]`, so `[47628, 18098640] ⊇ [47628, 81·47628]`.

Since `47628 < 4005820`, every `n ∈ S` with `n ≡ 16 (mod 49)` satisfies `n ≤ 4005819`.
-/

namespace A373610Mod49

open OMA.S_oeis_a373610
open PracticalOctagonal

/-! ## The octagonal roots modulo 49 -/

/-- `Q(k) ≡ 16 (mod 49)` for every `k ≡ 5 (mod 7)`: `Q(5 + 7j) = 16 + 49(3j² + 4j + 1)`. -/
lemma Q_mod49 (k : ℕ) (h : k % 7 = 5) : k*(3*k-2) ≡ 16 [MOD 49] := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 5 + 7*j := ⟨k/7, by
    have := Nat.div_add_mod k 7
    omega⟩
  have h2 : 3*(5+7*j)-2 = 13+21*j := by omega
  have key : (5+7*j)*(13+21*j) = 16 + 49*(3*j^2+4*j+1) := by ring
  rw [Nat.ModEq, h2, key, Nat.add_mul_mod_self_left]

/-- Among any seven indices `u, u+t, …, u+6t` with `7 ∤ t` there is one whose index is
`≡ 5 (mod 7)`, hence whose octagonal number is `≡ 16 (mod 49)`. -/
lemma mark_seven (t u : ℕ) (ht : t % 7 ≠ 0) :
    ∃ j < 7, (u + j*t)*(3*(u+j*t)-2) ≡ 16 [MOD 49] := by
  have htv : (t : ZMod 7) ≠ 0 := by
    intro hz
    apply ht
    have hm : t ≡ 0 [MOD 7] := (ZMod.natCast_eq_natCast_iff t 0 7).mp hz
    rw [Nat.ModEq, Nat.zero_mod] at hm
    exact hm
  have key : ∀ x y : ZMod 7, y ≠ 0 → ∃ j : Fin 7, x + j.val*y = 5 := by decide
  obtain ⟨j, hj⟩ := key (u : ZMod 7) (t : ZMod 7) htv
  have hmod : (u + j.val*t) % 7 = 5 := by
    have hz : ((u + j.val*t : ℕ) : ZMod 7) = (5 : ZMod 7) := by
      push_cast
      exact hj
    have hm : (u + j.val*t) ≡ 5 [MOD 7] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
    have h5 : 5 % 7 = 5 := by decide
    rw [Nat.ModEq, h5] at hm
    exact hm
  exact ⟨j.val, j.isLt, Q_mod49 _ hmod⟩

/-- `49 · 2 · 3^a = 2 · 3^a · 7²` is practical. -/
lemma practical_49 (a : ℕ) (ha : 2 ≤ a) : IsPractical (49*(2*3^a)) := by
  have h : 49*(2*3^a) = 2*3^a*7^2 := by ring
  rw [h]
  refine practical_smooth 7 a 2 (by decide) ?_
  have : 3^2 ≤ 3^a := Nat.pow_le_pow_right (by decide) ha
  omega

/-! ## The window engine -/

/-- If `t = 2·3^a` with `a ≥ 2` and `n ≡ 16 (mod 49)` lies in `[3(7t)², 49t σ(49t)]`,
then `n` is a practical number plus an octagonal number. -/
theorem window_49 (a t n : ℕ) (ha : 2 ≤ a) (shapeT : t = 2*3^a) (same : n % 49 = 16)
    (low : 3*(7*t)^2 ≤ n)
    (high : n ≤ (49*t) * (∑ d ∈ (49*t).divisors, d)) : n ∉ S := by
  have tp : 0 < t := by rw [shapeT]; positivity
  have cop : Nat.Coprime 49 t := by
    rw [shapeT]
    exact (by norm_num : Nat.Coprime 49 2).mul_right ((by norm_num : Nat.Coprime 49 3).pow_right a)
  have rootBase : ∃ u < t, u*(3*u-2) ≡ n [MOD t] := by
    obtain ⟨x,hx⟩ := root_three a n
    have nt (z : ZMod 2) : z*(3*z-2)=z := by revert z; decide
    have parity : n*(3*n-2) ≡ n [MOD 2] := (ZMod.natCast_eq_natCast_iff ..).mp (by rw [cast_index,nt])
    have : NeZero (2*3^a) := ⟨by positivity⟩
    rw [shapeT]
    exact combine_roots _ _ n x n ((by decide : Nat.Coprime 2 3).pow_right _) parity hx
  obtain ⟨u,ult,uroot⟩ := rootBase
  have ht7 : t % 7 ≠ 0 := by
    intro h
    have hd : 7 ∣ t := Nat.dvd_of_mod_eq_zero h
    rw [shapeT] at hd
    rcases (by norm_num : Nat.Prime 7).dvd_mul.mp hd with h2 | h3
    · omega
    · have h37 : 7 ∣ 3 := (by norm_num : Nat.Prime 7).dvd_of_dvd_pow h3
      omega
  obtain ⟨j, jl, hmark⟩ := mark_seven t u ht7
  let x := u + j*t
  have xx : x < 7*t := by
    have h6 : j*t ≤ 6*t := Nat.mul_le_mul_right t (by omega)
    dsimp [x]; omega
  have xt : x*(3*x-2) ≡ n [MOD t] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    have old := (ZMod.natCast_eq_natCast_iff ..).mpr uroot
    rw [cast_index] at old ⊢
    simpa only [x, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero] using old
  have x49 : x*(3*x-2) ≡ n [MOD 49] :=
    hmark.trans (by rw [Nat.ModEq, same, Nat.mod_eq_of_lt (by decide : 16 < 49)])
  have win : x*(3*x-2) ≡ n [MOD 49*t] :=
    (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨x49, xt⟩
  have lt : x*(3*x-2) < n := by
    have sq := Nat.pow_lt_pow_left xx (by decide : 2≠0)
    have le := Nat.mul_le_mul_left x (Nat.sub_le (3*x) 2)
    nlinarith only [sq,low,le]
  obtain ⟨y,eq⟩ := (Nat.modEq_iff_dvd' lt.le).mp win
  have E : 49*t*y+x*(3*x-2) = n := by omega
  have practical : IsPractical (49*t) := by rw [shapeT]; exact practical_49 a ha
  have ypos : 0<y := by
    by_contra! bad
    have : y=0 := by omega
    simp [this] at E
    omega
  have ybound := Nat.le_of_mul_le_mul_left (le_trans (by omega : 49*t*y ≤ n) high)
    (Nat.mul_pos (by decide) tp)
  exact fun failure => failure.2 ⟨49*t*y,x,practical_mul practical ypos (by omega),E.symm⟩

/-! ## Scaling by powers of `9` -/

/-- The window scales by `81^h` with `t` replaced by `9^h t`. -/
theorem scaled_window_49 (a s W h n : ℕ) (shape : 2*3^a = s) (base : 18 ≤ s)
    (weight : (∑ d ∈ (49*s).divisors, d) = W) (same : n % 49 = 16)
    (low : 147*s^2*81^h ≤ n) (high : n ≤ 49*s*W*81^h) : n ∉ S := by
  let z := 9^h
  have zpos : 0<z := by dsimp [z]; positivity
  have zs : z^2=81^h := by dsimp [z]; rw [← pow_mul,Nat.mul_comm h 2,pow_mul]; rfl
  have ht : 2*3^(a+2*h) = z*s := by
    rw [pow_add,pow_mul,←shape]; dsimp [z]; ring
  have ha2 : 2 ≤ a := by
    have h18 : 18 ≤ 2*3^a := by rw [shape]; exact base
    have h9 : 9 ≤ 3^a := by omega
    by_contra h
    have h1 : a ≤ 1 := by omega
    interval_cases a <;> norm_num at h9
  apply window_49 (a+2*h) (z*s) n (by omega) ht.symm same
  · rw [← zs] at low
    convert low using 1
    ring
  · have H := sigma_mul_lower z (49*s) zpos (by omega)
    rw [weight, show z*(49*s) = 49*(z*s) by ring] at H
    calc
      n ≤ 49*s*W*81^h := high
      _ = (49*(z*s))*(z*W) := by rw [← zs]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ H

/-- Every `n ≥ A` lies in an annulus `[A·81^h, 81·A·81^h)`. -/
theorem annulus_49 (A n : ℕ) (apos : 0<A) (large : A≤n) :
    ∃ h : ℕ, A*81^h≤n ∧ n < (81*A)*81^h := by
  let h := Nat.log 81 (n/A)
  have q : 0<n/A := Nat.div_pos large apos
  have L := Nat.pow_log_le_self 81 q.ne'
  have U := Nat.lt_pow_succ_log_self (by decide : 1<81) (n/A)
  refine ⟨h,?_,?_⟩
  · simpa [h,Nat.mul_comm] using (Nat.le_div_iff_mul_le apos).mp L
  · have B := (Nat.div_lt_iff_lt_mul apos).mp U
    change n < 81^(h+1)*A at B
    rw [pow_succ] at B
    convert B using 1; ring

set_option maxRecDepth 10000 in
lemma sigma_49_18 : (∑ d ∈ (49*18).divisors, d) = 2223 := by decide

set_option maxRecDepth 10000 in
lemma sigma_49_54 : (∑ d ∈ (49*54).divisors, d) = 6840 := by decide

/-! ## The cover -/

/-- Every `n ≡ 16 (mod 49)` with `n ≥ 47628` is a practical number plus an octagonal number.
The two seeds `t = 18·9^h` and `t = 54·9^h` cover the annulus
`[47628·81^h, 47628·81^(h+1))`. -/
theorem cover_49 (n : ℕ) (large : 47628 ≤ n) (same : n % 49 = 16) : n ∉ S := by
  obtain ⟨h, lower, upper⟩ := annulus_49 47628 n (by decide) large
  by_cases h0 : n ≤ 1960686*81^h
  · apply scaled_window_49 2 18 2223 h n (by decide) (by decide) sigma_49_18 same
    · change 47628*81^h ≤ n; omega
    · change n ≤ 1960686*81^h; omega
  · apply scaled_window_49 3 54 6840 h n (by decide) (by decide) sigma_49_54 same
    · change 428652*81^h ≤ n; omega
    · change n ≤ 18098640*81^h; omega

end A373610Mod49

/-- **The target bound**: every non-representable `n ≡ 16 (mod 49)` is at most `4005819`. -/
theorem bound_mod49_sixteen (n : ℕ) (hn : n ∈ OMA.S_oeis_a373610.S) (r : n % 49 = 16) :
    n ≤ 4005819 := by
  by_contra h
  exact A373610Mod49.cover_49 n (by omega) r hn


/-!
# A373610: the vertex residues modulo `p²` for `p ≥ 11`

`Q(x) = x (3 x - 2)` is the octagonal index map, and `3 Q(x) + 1 = (3 x - 1)^2`.
If `3 k ≡ 1 (mod p)` then `Q'(k) = 6k - 2 ≡ 0 (mod p)`, so for `k = k₀ + p j`
one has `Q(k) ≡ Q(k₀) (mod p²)` for every `j`: the class `n ≡ Q(k₀) (mod p²)`
has exactly `p` octagonal roots modulo `p²`, and the largest cyclic gap between
them is `L = p`.

The reduction engine then applies with the auxiliary scale `t = 2·3^a` and
modulus `p² t`: for any `n ≡ Q(k₀) (mod p²)` there is an index `x < p t` with
`Q(x) ≡ n (mod p² t)`, and `n = (p² t) y + Q(x)` with `p² t` practical
(Margenstern) and `y ≤ σ(p² t)`.  So the whole window

  `3 (p t)² ≤ n ≤ p² t · σ(p² t)`

is representable.  Scaling `t ↦ 9^h t` (which multiplies `σ(p²t)` by at least
`9^h` and the left end by `81^h`) makes these windows cover every annulus
`[A·81^h, 81A·81^h)` with `A = 3(p t)²` as soon as

  `243 t ≤ σ(p² t)`,

and then every `n` in the class with `n ≥ A` is representable.  Hence the bound
holds as soon as `A ≤ 4005820`.

With `t = 2·3^a` and `σ(p²) = 1 + p + p²` the coverage condition reads
`(1+p+p²) σ(2·3^a) / (2·3^a) ≥ 243`, and the threshold is
`3 p² (2·3^a)² ≤ 4005820`.

The earlier version derived `t` practical from `practical_powers`, which needs
`p ≤ 2·3^a + 1` and so forced `p ≤ 19`.  That hypothesis is unnecessary: two
applications of `practical_mul` give the same conclusion from the much weaker
`p ≤ σ(2·3^a) + 1`.  For `a = 2` one has `σ(18) = 39`, so every prime
`p ≤ 40` works, in particular the eight primes `11, 13, 17, 19, 23, 29, 31, 37`;
for these `3 p² 18² ≤ 3·37²·18² = 1330668 < 4005820`, so all eight are covered by
the same scale `t = 18`, `a = 2`.
-/

namespace A373610PrimeVertex

open OMA.S_oeis_a373610
open PracticalOctagonal

/-! ## Roots modulo `2·3^a` -/

/-- Every residue is an octagonal value modulo `2·3^a`. -/
lemma root_two_three (a n : ℕ) : ∃ u < 2*3^a, u*(3*u-2) ≡ n [MOD 2*3^a] := by
  obtain ⟨x,hx⟩ := root_three a n
  have nt (z : ZMod 2) : z*(3*z-2)=z := by revert z; decide
  have parity : n*(3*n-2) ≡ n [MOD 2] := (ZMod.natCast_eq_natCast_iff ..).mp (by rw [cast_index,nt])
  have : NeZero (2*3^a) := ⟨by positivity⟩
  exact combine_roots _ _ n x n ((by decide : Nat.Coprime 2 3).pow_right _) parity hx

/-! ## The vanishing-derivative congruence -/

/-- The derivative of `Q` vanishes modulo `p` at an index with `3k ≡ 1`, so every
`x ≡ k (mod p)` has `Q(x) ≡ Q(k) (mod p²)`. -/
lemma quad_congr (p : ℕ) (hp : p.Prime) {x k : ℕ} (hx : x ≡ k [MOD p])
    (hk : 3*k ≡ 1 [MOD p]) : x*(3*x-2) ≡ k*(3*k-2) [MOD p^2] := by
  have hp2 : 1 < p := hp.one_lt
  have h3k : 0 < 3*k := by
    rcases Nat.eq_zero_or_pos (3*k) with h|h
    · simp only [Nat.ModEq] at hk
      rw [h, Nat.zero_mod, Nat.mod_eq_of_lt hp2] at hk
      omega
    · exact h
  have hdk : ((p:ℤ)) ∣ 6*(k:ℤ) - 2 := by
    have h1 : p ∣ 3*k - 1 := (Nat.modEq_iff_dvd' h3k).mp hk.symm
    obtain ⟨c,hc⟩ := h1
    refine ⟨2*(c:ℤ), ?_⟩
    have h3 : ((3*k - 1 : ℕ) : ℤ) = ((p:ℤ))*(c:ℤ) := by rw [hc]; push_cast; ring
    have h4 : ((3*k - 1 : ℕ) : ℤ) = 3*(k:ℤ) - 1 := by rw [Nat.cast_sub h3k]; push_cast; ring
    have hcZ : 3*(k:ℤ) - 1 = ((p:ℤ))*(c:ℤ) := by rw [← h4]; exact h3
    calc 6*(k:ℤ) - 2 = 2*(3*(k:ℤ)-1) := by ring
      _ = 2*(((p:ℤ))*(c:ℤ)) := by rw [hcZ]
      _ = ((p:ℤ))*(2*(c:ℤ)) := by ring
  have hdx : ((p:ℤ)) ∣ (x:ℤ) - (k:ℤ) := by
    rcases le_total x k with h|h
    · have h1 : p ∣ k - x := (Nat.modEq_iff_dvd' h).mp hx
      obtain ⟨c,hc⟩ := h1
      refine ⟨-(c:ℤ), ?_⟩
      have h3 : ((k - x : ℕ) : ℤ) = ((p:ℤ))*(c:ℤ) := by rw [hc]; push_cast; ring
      have h4 : ((k - x : ℕ) : ℤ) = (k:ℤ) - (x:ℤ) := by rw [Nat.cast_sub h]
      have hcZ : (k:ℤ) - (x:ℤ) = ((p:ℤ))*(c:ℤ) := by rw [← h4]; exact h3
      calc (x:ℤ) - (k:ℤ) = -((k:ℤ) - (x:ℤ)) := by ring
        _ = -(((p:ℤ))*(c:ℤ)) := by rw [hcZ]
        _ = ((p:ℤ))*(-(c:ℤ)) := by ring
    · have h1 : p ∣ x - k := (Nat.modEq_iff_dvd' h).mp hx.symm
      obtain ⟨c,hc⟩ := h1
      refine ⟨(c:ℤ), ?_⟩
      have h3 : ((x - k : ℕ) : ℤ) = ((p:ℤ))*(c:ℤ) := by rw [hc]; push_cast; ring
      have h4 : ((x - k : ℕ) : ℤ) = (x:ℤ) - (k:ℤ) := by rw [Nat.cast_sub h]
      have hcZ : (x:ℤ) - (k:ℤ) = ((p:ℤ))*(c:ℤ) := by rw [← h4]; exact h3
      exact hcZ
  have hmain : ((p:ℤ)^2) ∣ (x:ℤ)*(3*(x:ℤ)-2) - (k:ℤ)*(3*(k:ℤ)-2) := by
    have hsum : ((p:ℤ)) ∣ 3*((x:ℤ)+(k:ℤ)) - 2 := by
      have e : 3*((x:ℤ)+(k:ℤ)) - 2 = 3*((x:ℤ)-(k:ℤ)) + (6*(k:ℤ)-2) := by ring
      rw [e]
      exact dvd_add (hdx.mul_left 3) hdk
    have e : (x:ℤ)*(3*(x:ℤ)-2) - (k:ℤ)*(3*(k:ℤ)-2)
        = ((x:ℤ)-(k:ℤ))*(3*((x:ℤ)+(k:ℤ))-2) := by ring
    rw [e, pow_two]
    exact mul_dvd_mul hdx hsum
  have hZ : (((x:ℤ)*(3*(x:ℤ)-2) : ℤ) : ZMod (p^2))
      = (((k:ℤ)*(3*(k:ℤ)-2) : ℤ) : ZMod (p^2)) := by
    have key : ((k:ℤ)*(3*(k:ℤ)-2) : ℤ) ≡ ((x:ℤ)*(3*(x:ℤ)-2) : ℤ) [ZMOD ((p^2:ℕ) : ℤ)] := by
      rw [Int.modEq_iff_dvd, show (((p^2:ℕ) : ℤ)) = (p:ℤ)^2 by push_cast; ring]
      exact hmain
    exact (ZMod.intCast_eq_intCast_iff ..).mpr key.symm
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [cast_index, cast_index]
  simpa using hZ

/-! ## One seed per scale `t = 2·3^a` -/

/-- For `n ≡ Q(k₀) (mod p²)` there is an octagonal index `x < p t` with
`Q(x) ≡ n (mod p² t)`, `t = 2·3^a`. -/
lemma seed (p : ℕ) [Fact p.Prime] (hp : 11 ≤ p) (a k0 : ℕ) (hk : (3*k0) % p = 1)
    (n : ℕ) (res : n % p^2 = (k0*(3*k0-2)) % p^2) :
    ∃ x < p*(2*3^a), x*(3*x-2) ≡ n [MOD p^2*(2*3^a)] := by
  have hp' : p.Prime := Fact.out
  have hp2 : 1 < p := by omega
  obtain ⟨u, hut, hu⟩ := root_two_three a n
  have hkm : 3*k0 ≡ 1 [MOD p] := by
    simp only [Nat.ModEq]
    rw [hk, Nat.mod_eq_of_lt hp2]
  have hpt : ¬ p ∣ 2*3^a := by
    intro dvd
    rcases hp'.dvd_mul.mp dvd with h2|h3
    · have : p ≤ 2 := Nat.le_of_dvd (by decide) h2
      omega
    · have h3' : p ∣ 3 := hp'.dvd_of_dvd_pow h3
      have : p ≤ 3 := Nat.le_of_dvd (by decide) h3'
      omega
  have ht0 : ((2*3^a : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hpt h0
  let s : ℕ := (((k0 : ZMod p) - (u : ZMod p)) * (((2*3^a : ℕ) : ZMod p))⁻¹).val
  have hs : s < p := ZMod.val_lt _
  have hkey : ((2*3^a : ℕ) : ZMod p) * (s : ZMod p) = (k0 : ZMod p) - (u : ZMod p) := by
    have hsval : (s : ZMod p) = (((k0 : ZMod p) - (u : ZMod p))
        * (((2*3^a : ℕ) : ZMod p))⁻¹) := ZMod.natCast_zmod_val _
    rw [hsval]
    calc ((2*3^a : ℕ) : ZMod p) * (((k0 : ZMod p) - (u : ZMod p))
          * (((2*3^a : ℕ) : ZMod p))⁻¹)
        = ((k0 : ZMod p) - (u : ZMod p)) * (((2*3^a : ℕ) : ZMod p)
          * (((2*3^a : ℕ) : ZMod p))⁻¹) := by ring
      _ = ((k0 : ZMod p) - (u : ZMod p)) := by rw [mul_inv_cancel₀ ht0, mul_one]
  refine ⟨u + (2*3^a)*s, ?_, ?_⟩
  · calc u + (2*3^a)*s < (2*3^a) + (2*3^a)*s := by omega
      _ = (2*3^a)*(s+1) := by ring
      _ ≤ (2*3^a)*p := Nat.mul_le_mul_left _ (by omega)
      _ = p*(2*3^a) := by ring
  · have hxp : (((u + (2*3^a)*s : ℕ)) : ZMod p) = (k0 : ZMod p) := by
      have hcast : (((u + (2*3^a)*s : ℕ)) : ZMod p)
          = (u : ZMod p) + ((2*3^a : ℕ) : ZMod p) * (s : ZMod p) := by
        push_cast
        ring
      rw [hcast, hkey]
      ring
    have hmod : (u + (2*3^a)*s) ≡ k0 [MOD p] := (ZMod.natCast_eq_natCast_iff ..).mp hxp
    have hpq : (u + (2*3^a)*s)*(3*(u + (2*3^a)*s)-2) ≡ k0*(3*k0-2) [MOD p^2] :=
      quad_congr p hp' hmod hkm
    have hres : n ≡ k0*(3*k0-2) [MOD p^2] := res
    have hpq2 : (u + (2*3^a)*s)*(3*(u + (2*3^a)*s)-2) ≡ n [MOD p^2] := hpq.trans hres.symm
    have hxt : (u + (2*3^a)*s)*(3*(u + (2*3^a)*s)-2) ≡ n [MOD 2*3^a] := by
      have h1 : (((u + (2*3^a)*s : ℕ)) : ZMod (2*3^a)) = (u : ZMod (2*3^a)) := by
        have hcast : (((u + (2*3^a)*s : ℕ)) : ZMod (2*3^a))
            = (u : ZMod (2*3^a)) + ((2*3^a : ℕ) : ZMod (2*3^a)) * (s : ZMod (2*3^a)) := by
          push_cast
          ring
        rw [hcast, ZMod.natCast_self]
        ring
      have h2 : ((((u + (2*3^a)*s)*(3*(u + (2*3^a)*s)-2) : ℕ)) : ZMod (2*3^a))
          = ((u : ZMod (2*3^a))*(3*(u : ZMod (2*3^a))-2)) := by
        rw [cast_index, h1]
      have h3 : ((u*(3*u-2) : ℕ) : ZMod (2*3^a)) = (n : ZMod (2*3^a)) :=
        (ZMod.natCast_eq_natCast_iff ..).mpr hu
      rw [cast_index] at h3
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      rw [h2]
      exact h3
    have cop : Nat.Coprime (p^2) (2*3^a) := hp'.coprime_iff_not_dvd.mpr hpt |>.pow_left 2
    exact (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨hpq2, hxt⟩

/-! ## The single-seed window -/

/-- If `3(p t)² ≤ n ≤ p² t σ(p² t)` and `n ≡ Q(k₀) (mod p²)`, then `n` is a
practical number plus an octagonal number. -/
theorem window (p : ℕ) [Fact p.Prime] (hp : 11 ≤ p) (a k0 : ℕ)
    (hprac : p ≤ (∑ d ∈ (2*3^a).divisors, d) + 1)
    (hk : (3*k0) % p = 1) (n : ℕ) (res : n % p^2 = (k0*(3*k0-2)) % p^2)
    (low : 3*(p*(2*3^a))^2 ≤ n)
    (high : n ≤ (p^2*(2*3^a)) * (∑ d ∈ (p^2*(2*3^a)).divisors, d)) : n ∉ S := by
  obtain ⟨x, hxlt, hx⟩ := seed p hp a k0 hk n res
  have lt : x*(3*x-2) < n := by
    have sq : x^2 < (p*(2*3^a))^2 := Nat.pow_lt_pow_left hxlt (by decide)
    have le : x*(3*x-2) ≤ x*(3*x) := Nat.mul_le_mul_left x (Nat.sub_le (3*x) 2)
    have e : 3*(p*(2*3^a))^2 = 3*p^2*(2*3^a)^2 := by ring
    nlinarith only [sq, low, le, e]
  obtain ⟨y, hy⟩ := (Nat.modEq_iff_dvd' lt.le).mp hx
  have E : p^2*(2*3^a)*y + x*(3*x-2) = n := by
    have := lt.le
    omega
  have practical : IsPractical (p^2*(2*3^a)) := by
    have hfirst : IsPractical ((2*3^a)*p) :=
      practical_mul (m := 2*3^a) (n := p) (practical_three a) (by omega) hprac
    have hsecond : IsPractical (((2*3^a)*p)*p) := by
      apply practical_mul (m := (2*3^a)*p) (n := p) hfirst (by omega)
      have hpow : 0 < 2*3^a := by positivity
      have hm0 : (2*3^a)*p ≠ 0 := Nat.mul_ne_zero hpow.ne' (by omega)
      have hle : (2*3^a)*p ≤ ∑ d ∈ ((2*3^a)*p).divisors, d :=
        Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
          (Nat.mem_divisors_self _ hm0)
      have hle' : p ≤ (2*3^a)*p := Nat.le_mul_of_pos_left p hpow
      omega
    rwa [show ((2*3^a)*p)*p = p^2*(2*3^a) by ring] at hsecond
  have ypos : 0 < y := by
    by_contra! bad
    have : y = 0 := by omega
    rw [this] at E
    omega
  have ybound : y ≤ ∑ d ∈ (p^2*(2*3^a)).divisors, d := by
    have hpos : 0 < p^2*(2*3^a) := by positivity
    have h1 : p^2*(2*3^a)*y ≤ p^2*(2*3^a)*(∑ d ∈ (p^2*(2*3^a)).divisors, d) :=
      le_trans (by omega : p^2*(2*3^a)*y ≤ n) high
    exact Nat.le_of_mul_le_mul_left h1 hpos
  exact fun failure => failure.2 ⟨p^2*(2*3^a)*y, x,
    practical_mul practical ypos (by omega), E.symm⟩

/-! ## Scaling by powers of nine -/

/-- The window scales by `81^h` with `t` replaced by `9^h t`. -/
theorem scaled_window (p : ℕ) [Fact p.Prime] (hp : 11 ≤ p) (a k0 s W h : ℕ)
    (hprac : p ≤ (∑ d ∈ s.divisors, d) + 1) (shape : 2*3^a = s)
    (weight : (∑ d ∈ (p^2*s).divisors, d) = W)
    (hk : (3*k0) % p = 1) (n : ℕ) (res : n % p^2 = (k0*(3*k0-2)) % p^2)
    (low : 3*(p*s)^2*81^h ≤ n) (high : n ≤ (p^2*s)*W*81^h) : n ∉ S := by
  let z := 9^h
  have zpos : 0<z := by dsimp [z]; positivity
  have zs : z^2=81^h := by dsimp [z]; rw [← pow_mul,Nat.mul_comm h 2,pow_mul]; rfl
  have ht : 2*3^(a+2*h) = z*s := by
    rw [pow_add,pow_mul,←shape]; dsimp [z]; ring
  refine window p hp (a+2*h) k0 ?_ hk n res ?_ ?_
  · rw [ht]
    have hs : 0 < s := by rw [← shape]; positivity
    have hmono : (∑ d ∈ s.divisors, d) ≤ ∑ d ∈ (z*s).divisors, d := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx
        rw [Nat.mem_divisors] at hx ⊢
        exact ⟨hx.1.trans ⟨z, by ring⟩, Nat.mul_ne_zero zpos.ne' hs.ne'⟩
      · intro x _ _; exact Nat.zero_le x
    omega
  · convert low using 1
    rw [ht, ← zs]
    ring
  · rw [ht]
    have H := sigma_mul_lower z (p^2*s) zpos (by rw [← shape]; positivity)
    rw [weight, show z*(p^2*s) = p^2*(z*s) by ring] at H
    calc
      n ≤ (p^2*s)*W*81^h := high
      _ = (p^2*(z*s))*(z*W) := by rw [← zs]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ H

/-- Every `n ≥ A` lies in an annulus `[A·81^h, 81·A·81^h)`. -/
theorem annulus (A n : ℕ) (apos : 0<A) (large : A≤n) :
    ∃ h : ℕ, A*81^h≤n ∧ n < (81*A)*81^h := by
  let h := Nat.log 81 (n/A)
  have q : 0<n/A := Nat.div_pos large apos
  have L := Nat.pow_log_le_self 81 q.ne'
  have U := Nat.lt_pow_succ_log_self (by decide : 1<81) (n/A)
  refine ⟨h,?_,?_⟩
  · simpa [h,Nat.mul_comm] using (Nat.le_div_iff_mul_le apos).mp L
  · have B := (Nat.div_lt_iff_lt_mul apos).mp U
    change n < 81^(h+1)*A at B
    rw [pow_succ] at B
    convert B using 1; ring

/-! ## The parametric bound -/

/-- `σ(p² t) = (1+p+p²) σ(t)` for a prime `p` not dividing `t`. -/
lemma sigma_prime_sq (p t : ℕ) (hp : p.Prime) (ht : Nat.Coprime p t) :
    (∑ d ∈ (p^2*t).divisors, d) = (1 + p + p^2) * (∑ d ∈ t.divisors, d) := by
  rw [Nat.Coprime.sum_divisors_mul (ht.pow_left 2), Nat.sum_divisors_prime_pow hp,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- `σ(18) = 1+2+3+6+9+18 = 39` and `σ(54) = 1+2+3+6+9+18+27+54 = 120`. -/
lemma sigma_18 : (∑ d ∈ (18:ℕ).divisors, d) = 39 := by decide

lemma sigma_54 : (∑ d ∈ (54:ℕ).divisors, d) = 120 := by decide

/-- **The vertex bound, parametrically.**  For a prime `p ≥ 11`, an exponent `a`
with `p ≤ σ(2·3^a) + 1`, and an octagonal "vertex" index `k₀` with
`3k₀ ≡ 1 (mod p)`: if `243·2·3^a ≤ σ(p²·2·3^a)` (the window ratio condition) and
`3p²(2·3^a)² ≤ 4005820` (the threshold), then every `n ∈ S` in the residue
class `n ≡ k₀(3k₀-2) (mod p²)` is at most `4005819`.

The practicality of `p²·2·3^a` is obtained by two steps of `practical_mul`
(`18` practical, `p ≤ σ(18)+1`, then `p ≤ σ(18p)+1`), not by `practical_powers`,
so the old constraint `p ≤ 2·3^a` is gone.  With `a = 2` (`σ(18) = 39`) this
covers every prime `p ≤ 40`, in particular `p = 11, 13, 17, 19, 23, 29, 31, 37`;
see `vertex_bound_11` … `vertex_bound_37`. -/
theorem vertex_bound (p : ℕ) [Fact p.Prime] (hp : 11 ≤ p) (a k0 : ℕ)
    (hprac : p ≤ (∑ d ∈ (2*3^a).divisors, d) + 1) (hk : (3*k0) % p = 1)
    (hcover : 243*(2*3^a) ≤ ∑ d ∈ (p^2*(2*3^a)).divisors, d)
    (small : 3*p^2*(2*3^a)^2 ≤ 4005820)
    (n : ℕ) (hn : n ∈ S) (res : n % p^2 = (k0*(3*k0-2)) % p^2) : n ≤ 4005819 := by
  by_contra! big
  have hA : 0 < 3*(p*(2*3^a))^2 := by positivity
  have hAlo : 3*(p*(2*3^a))^2 ≤ n := by
    have e : 3*p^2*(2*3^a)^2 = 3*(p*(2*3^a))^2 := by ring
    omega
  obtain ⟨h, lower, upper⟩ := annulus (3*(p*(2*3^a))^2) n hA hAlo
  have key : 81*(3*(p*(2*3^a))^2)
      ≤ (p^2*(2*3^a)) * (∑ d ∈ (p^2*(2*3^a)).divisors, d) := by
    have := Nat.mul_le_mul_left (p^2*(2*3^a)) hcover
    have e : p^2*(2*3^a)*(243*(2*3^a)) = 81*(3*(p*(2*3^a))^2) := by ring
    rwa [e] at this
  refine scaled_window p hp a k0 (2*3^a) (∑ d ∈ (p^2*(2*3^a)).divisors, d) h hprac
    rfl rfl hk n res ?_ ?_ hn
  · exact lower
  · have e := Nat.mul_le_mul_right (81^h) key
    omega

/-! ## The eight instances -/

lemma cover_11 : 243*(2*3^2) ≤ ∑ d ∈ (11^2*(2*3^2)).divisors, d := by
  have e : (2*3^2 : ℕ) = 18 := by decide
  rw [e, sigma_prime_sq 11 18 (by decide) (by decide), sigma_18]
  decide

lemma cover_13 : 243*(2*3^2) ≤ ∑ d ∈ (13^2*(2*3^2)).divisors, d := by
  have e : (2*3^2 : ℕ) = 18 := by decide
  rw [e, sigma_prime_sq 13 18 (by decide) (by decide), sigma_18]
  decide

lemma cover_17 : 243*(2*3^2) ≤ ∑ d ∈ (17^2*(2*3^2)).divisors, d := by
  have e : (2*3^2 : ℕ) = 18 := by decide
  rw [e, sigma_prime_sq 17 18 (by decide) (by decide), sigma_18]
  decide

lemma cover_19 : 243*(2*3^2) ≤ ∑ d ∈ (19^2*(2*3^2)).divisors, d := by
  have e : (2*3^2 : ℕ) = 18 := by decide
  rw [e, sigma_prime_sq 19 18 (by decide) (by decide), sigma_18]
  decide

lemma cover_23 : 243*(2*3^2) ≤ ∑ d ∈ (23^2*(2*3^2)).divisors, d := by
  have e : (2*3^2 : ℕ) = 18 := by decide
  rw [e, sigma_prime_sq 23 18 (by decide) (by decide), sigma_18]
  decide

lemma cover_29 : 243*(2*3^2) ≤ ∑ d ∈ (29^2*(2*3^2)).divisors, d := by
  have e : (2*3^2 : ℕ) = 18 := by decide
  rw [e, sigma_prime_sq 29 18 (by decide) (by decide), sigma_18]
  decide

lemma cover_31 : 243*(2*3^2) ≤ ∑ d ∈ (31^2*(2*3^2)).divisors, d := by
  have e : (2*3^2 : ℕ) = 18 := by decide
  rw [e, sigma_prime_sq 31 18 (by decide) (by decide), sigma_18]
  decide

lemma cover_37 : 243*(2*3^2) ≤ ∑ d ∈ (37^2*(2*3^2)).divisors, d := by
  have e : (2*3^2 : ℕ) = 18 := by decide
  rw [e, sigma_prime_sq 37 18 (by decide) (by decide), sigma_18]
  decide

/-- `p = 11`, `a = 2`: `σ(11²·18) = 133·39 = 5187 ≥ 4374 = 243·18`. -/
theorem vertex_bound_11 (k0 : ℕ) (hk : (3*k0) % 11 = 1) (n : ℕ)
    (hn : n ∈ S) (r : n % 11^2 = (k0*(3*k0-2)) % 11^2) : n ≤ 4005819 := by
  exact @vertex_bound 11 ⟨by decide⟩ (by decide) 2 k0 (by decide) hk cover_11 (by decide) n hn r

/-- `p = 13`, `a = 2`: `σ(13²·18) = 183·39 = 7137 ≥ 4374`. -/
theorem vertex_bound_13 (k0 : ℕ) (hk : (3*k0) % 13 = 1) (n : ℕ)
    (hn : n ∈ S) (r : n % 13^2 = (k0*(3*k0-2)) % 13^2) : n ≤ 4005819 := by
  exact @vertex_bound 13 ⟨by decide⟩ (by decide) 2 k0 (by decide) hk cover_13 (by decide) n hn r

/-- `p = 17`, `a = 2`: `σ(17²·18) = 307·39 = 11973 ≥ 4374`. -/
theorem vertex_bound_17 (k0 : ℕ) (hk : (3*k0) % 17 = 1) (n : ℕ)
    (hn : n ∈ S) (r : n % 17^2 = (k0*(3*k0-2)) % 17^2) : n ≤ 4005819 := by
  exact @vertex_bound 17 ⟨by decide⟩ (by decide) 2 k0 (by decide) hk cover_17 (by decide) n hn r

/-- `p = 19`, `a = 2`: `σ(19²·18) = 381·39 = 14859 ≥ 4374`. -/
theorem vertex_bound_19 (k0 : ℕ) (hk : (3*k0) % 19 = 1) (n : ℕ)
    (hn : n ∈ S) (r : n % 19^2 = (k0*(3*k0-2)) % 19^2) : n ≤ 4005819 := by
  exact @vertex_bound 19 ⟨by decide⟩ (by decide) 2 k0 (by decide) hk cover_19 (by decide) n hn r

/-- `p = 23`, `a = 2`: `σ(23²·18) = 553·39 = 21567 ≥ 4374` and
`3·23²·18² = 514188 ≤ 4005820`. -/
theorem vertex_bound_23 (k0 : ℕ) (hk : (3*k0) % 23 = 1) (n : ℕ)
    (hn : n ∈ S) (r : n % 23^2 = (k0*(3*k0-2)) % 23^2) : n ≤ 4005819 := by
  exact @vertex_bound 23 ⟨by decide⟩ (by decide) 2 k0 (by decide) hk cover_23 (by decide) n hn r

/-- `p = 29`, `a = 2`: `σ(29²·18) = 871·39 = 33969 ≥ 4374` and
`3·29²·18² = 817452 ≤ 4005820`. -/
theorem vertex_bound_29 (k0 : ℕ) (hk : (3*k0) % 29 = 1) (n : ℕ)
    (hn : n ∈ S) (r : n % 29^2 = (k0*(3*k0-2)) % 29^2) : n ≤ 4005819 := by
  exact @vertex_bound 29 ⟨by decide⟩ (by decide) 2 k0 (by decide) hk cover_29 (by decide) n hn r

/-- `p = 31`, `a = 2`: `σ(31²·18) = 993·39 = 38727 ≥ 4374` and
`3·31²·18² = 934092 ≤ 4005820`. -/
theorem vertex_bound_31 (k0 : ℕ) (hk : (3*k0) % 31 = 1) (n : ℕ)
    (hn : n ∈ S) (r : n % 31^2 = (k0*(3*k0-2)) % 31^2) : n ≤ 4005819 := by
  exact @vertex_bound 31 ⟨by decide⟩ (by decide) 2 k0 (by decide) hk cover_31 (by decide) n hn r

/-- `p = 37`, `a = 2`: `σ(37²·18) = 1407·39 = 54873 ≥ 4374` and
`3·37²·18² = 1330668 ≤ 4005820`. -/
theorem vertex_bound_37 (k0 : ℕ) (hk : (3*k0) % 37 = 1) (n : ℕ)
    (hn : n ∈ S) (r : n % 37^2 = (k0*(3*k0-2)) % 37^2) : n ≤ 4005819 := by
  exact @vertex_bound 37 ⟨by decide⟩ (by decide) 2 k0 (by decide) hk cover_37 (by decide) n hn r

/-! ## The eight concrete vertex classes (`k₀ = 4,9,6,13,8,10,21,25`) -/

/-- `p = 11`, `k₀ = 4`, `v₁₁ = 4·10 = 40`. -/
theorem vertex_res_11 (n : ℕ) (hn : n ∈ S) (r : n % 11^2 = 40) : n ≤ 4005819 :=
  vertex_bound_11 4 (by decide) n hn (by rw [r]; decide)

/-- `p = 13`, `k₀ = 9`, `v₁₃ = 9·25 = 225 ≡ 56 (mod 169)`. -/
theorem vertex_res_13 (n : ℕ) (hn : n ∈ S) (r : n % 13^2 = 56) : n ≤ 4005819 :=
  vertex_bound_13 9 (by decide) n hn (by rw [r]; decide)

/-- `p = 17`, `k₀ = 6`, `v₁₇ = 6·16 = 96`. -/
theorem vertex_res_17 (n : ℕ) (hn : n ∈ S) (r : n % 17^2 = 96) : n ≤ 4005819 :=
  vertex_bound_17 6 (by decide) n hn (by rw [r]; decide)

/-- `p = 19`, `k₀ = 13`, `v₁₉ = 13·37 = 481 ≡ 120 (mod 361)`. -/
theorem vertex_res_19 (n : ℕ) (hn : n ∈ S) (r : n % 19^2 = 120) : n ≤ 4005819 :=
  vertex_bound_19 13 (by decide) n hn (by rw [r]; decide)

/-- `p = 23`, `k₀ = 8`, `v₂₃ = 8·22 = 176`. -/
theorem vertex_res_23 (n : ℕ) (hn : n ∈ S) (r : n % 23^2 = 176) : n ≤ 4005819 :=
  vertex_bound_23 8 (by decide) n hn (by rw [r]; decide)

/-- `p = 29`, `k₀ = 10`, `v₂₉ = 10·28 = 280`. -/
theorem vertex_res_29 (n : ℕ) (hn : n ∈ S) (r : n % 29^2 = 280) : n ≤ 4005819 :=
  vertex_bound_29 10 (by decide) n hn (by rw [r]; decide)

/-- `p = 31`, `k₀ = 21`, `v₃₁ = 21·61 = 1281 ≡ 320 (mod 961)`. -/
theorem vertex_res_31 (n : ℕ) (hn : n ∈ S) (r : n % 31^2 = 320) : n ≤ 4005819 :=
  vertex_bound_31 21 (by decide) n hn (by rw [r]; decide)

/-- `p = 37`, `k₀ = 25`, `v₃₇ = 25·73 = 1825 ≡ 456 (mod 1369)`. -/
theorem vertex_res_37 (n : ℕ) (hn : n ∈ S) (r : n % 37^2 = 456) : n ≤ 4005819 :=
  vertex_bound_37 25 (by decide) n hn (by rw [r]; decide)

end A373610PrimeVertex


namespace OMA.R_oeis_a373610_R1_H2_R3

/-- The `5 | m` regime: `n ≡ 0` or `1 (mod 5)`, outside the ten vertex classes
`n ≡ 8 (mod 25)`, `n ≡ 16 (mod 49)` and `n ≡ v_p (mod p²)` for `p = 11,13,17,19,23,29,31,37`
(where `v_p = 40,56,96,120,176,280,320,456`). -/
def H1 : Prop := ∀ n ∈ S,
  n % 25 ≠ 8 → n % 49 ≠ 16 → n % 121 ≠ 40 → n % 169 ≠ 56 → n % 289 ≠ 96 →
  n % 361 ≠ 120 → n % 529 ≠ 176 → n % 841 ≠ 280 → n % 961 ≠ 320 → n % 1369 ≠ 456 →
  (n % 5 = 0 ∨ n % 5 = 1) → n ≤ 4005819

/-- The `5 ∤ m` regime: `n ≢ 0,1 (mod 5)`, outside the same ten vertex classes. -/
def H2 : Prop := ∀ n ∈ S,
  n % 25 ≠ 8 → n % 49 ≠ 16 → n % 121 ≠ 40 → n % 169 ≠ 56 → n % 289 ≠ 96 →
  n % 361 ≠ 120 → n % 529 ≠ 176 → n % 841 ≠ 280 → n % 961 ≠ 320 → n % 1369 ≠ 456 →
  n % 5 ≠ 0 → n % 5 ≠ 1 → n ≤ 4005819

theorem main : H1 → H2 → OMA.R_oeis_a373610_R1.H2 := by
  intro h1 h2 n hn
  by_contra! large
  have not25 : n % 25 ≠ 8 := by
    intro h
    have := A373610Mod25.bound_mod25_eight n hn h
    omega
  have not49 : n % 49 ≠ 16 := by
    intro h
    have := bound_mod49_sixteen n hn h
    omega
  have not121 : n % 121 ≠ 40 := by
    intro h
    have := A373610PrimeVertex.vertex_res_11 n hn (by simpa using h)
    omega
  have not169 : n % 169 ≠ 56 := by
    intro h
    have := A373610PrimeVertex.vertex_res_13 n hn (by simpa using h)
    omega
  have not289 : n % 289 ≠ 96 := by
    intro h
    have := A373610PrimeVertex.vertex_res_17 n hn (by simpa using h)
    omega
  have not361 : n % 361 ≠ 120 := by
    intro h
    have := A373610PrimeVertex.vertex_res_19 n hn (by simpa using h)
    omega
  have not529 : n % 529 ≠ 176 := by
    intro h
    have := A373610PrimeVertex.vertex_res_23 n hn (by simpa using h)
    omega
  have not841 : n % 841 ≠ 280 := by
    intro h
    have := A373610PrimeVertex.vertex_res_29 n hn (by simpa using h)
    omega
  have not961 : n % 961 ≠ 320 := by
    intro h
    have := A373610PrimeVertex.vertex_res_31 n hn (by simpa using h)
    omega
  have not1369 : n % 1369 ≠ 456 := by
    intro h
    have := A373610PrimeVertex.vertex_res_37 n hn (by simpa using h)
    omega
  by_cases five : n % 5 = 0 ∨ n % 5 = 1
  · have h := h1 n hn not25 not49 not121 not169 not289 not361 not529 not841 not961 not1369 five
    omega
  · have h := h2 n hn not25 not49 not121 not169 not289 not361 not529 not841 not961 not1369
      (by omega) (by omega)
    omega

end OMA.R_oeis_a373610_R1_H2_R3
