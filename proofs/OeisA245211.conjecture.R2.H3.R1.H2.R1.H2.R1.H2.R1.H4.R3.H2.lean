import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3
import Mathlib
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Squarefree fixed points with 141 prime factors

The prime cycle gives multipliers of product `2^141 + 1`, which has the seven
prime factors `3, 3, 283, 1681003, 35273039401, 111349165273, 165768537521`
(counted with multiplicity). Seven tokens meet at most seven of eight
disjoint blocks of 17 positions, so one block has every multiplier equal to
one. Eighteen nonzero values of a unit walk modulo 3, 5, 11, 13 and 19 force
that block to start at minus one in each modulus.

From there, track the unused multiplier product together with the five
residues. For each nonunit product the reachable residues are stored in a
binary search tree; once the product is one only unit steps remain, and
these never return to minus one from any other state. The kernel checks
that the table is closed under every feasible transition and that the
required return to minus one with unused product one does not occur.

The cycle extraction, prime allocation, Lucas certificate verifier and the
block argument are adapted from the merged proofs of the 119-factor case
`.H4.R2.H1` and of the 209- and 221-factor cases `.H4.R1.H1` in this
reduction tree. The factorization, certificates and state tables here are
new for 141.
-/

namespace Count141

open Finset Function
open OMA.R_OeisA245211_conjecture_R2
  (baseProduct_lt large_prime squarefree_fixed_point_product)

-- Cycle extraction follows the length-independent argument of reduction
-- OeisA245211.conjecture.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R2.
section FiniteProducts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- No nonempty proper subset can be closed under a prime-divisibility map:
its integer product quotient is already too large. -/
private theorem closed_subset_is_all (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hi : Injective p)
    (hbalance : (∏ i, (2 * p i + 1)) =
      (2 ^ Fintype.card ι + 1) * ∏ i, p i)
    (f : ι → ι) (hf : ∀ i, p i ∣ 2 * p (f i) + 1)
    (S : Finset ι) (hS : S.Nonempty) (hclosed : ∀ i ∈ S, f i ∈ S) :
    S = univ := by
  have hdiv : (∏ i ∈ S, p i) ∣ ∏ i ∈ S, (2 * p i + 1) := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro i _ j _ hij
      apply Nat.coprime_iff_isRelPrime.mp
      exact (Nat.coprime_primes (hp i) (hp j)).mpr (fun h => hij (hi h))
    · intro i him
      exact (hf i).trans (dvd_prod_of_mem _ (hclosed i him))
  obtain ⟨k, hk⟩ := hdiv
  have hSpos : 0 < ∏ i ∈ S, p i := prod_pos fun i _ => (hp i).pos
  have hkmin : 2 ^ S.card + 1 ≤ k := by
    have hstrict := baseProduct_lt p S hS hp
    rw [hk, mul_comm (∏ i ∈ S, p i) k] at hstrict
    exact Nat.succ_le_of_lt ((Nat.mul_lt_mul_right hSpos).mp hstrict)

  let T : Finset ι := univ \ S
  have hdisj : Disjoint T S := disjoint_sdiff_self_left
  have hcover : T ∪ S = univ := sdiff_union_of_subset (subset_univ S)
  have hcard : Fintype.card ι = T.card + S.card := by
    rw [← card_union_of_disjoint hdisj, hcover, card_univ]
  have hremaining : k * (∏ i ∈ T, (2 * p i + 1)) =
      (2 ^ Fintype.card ι + 1) * ∏ i ∈ T, p i := by
    have htotal := hbalance
    rw [← hcover, prod_union hdisj, prod_union hdisj, hk] at htotal
    apply Nat.eq_of_mul_eq_mul_right hSpos
    nlinarith only [htotal]
  by_contra hproper
  have hT : T.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro hempty
    apply hproper
    simpa only [hempty, empty_union] using hcover
  have hTpos : 0 < ∏ i ∈ T, p i := prod_pos fun i _ => (hp i).pos
  have hTbound : 2 ^ T.card * (∏ i ∈ T, p i) ≤
      ∏ i ∈ T, (2 * p i + 1) := by
    rw [← prod_const, ← prod_mul_distrib]
    exact prod_le_prod' fun _ _ => Nat.le_succ _
  have hineq := Nat.mul_le_mul hkmin hTbound
  rw [hremaining, hcard, pow_add, ← mul_assoc] at hineq
  have hcancel : (2 ^ S.card + 1) * 2 ^ T.card ≤
      2 ^ T.card * 2 ^ S.card + 1 := le_of_mul_le_mul_right hineq hTpos
  have htwo : 2 ≤ 2 ^ T.card := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (card_pos.mpr hT)
  rw [add_mul, one_mul, mul_comm (2 ^ S.card)] at hcancel
  omega

/-- A finite function with no nonempty proper closed subset has an enumeration
in which it is exactly cyclic successor. -/
private theorem enumerate_cycle [Nonempty ι] (f : ι → ι)
    (hfull : ∀ S : Finset ι, S.Nonempty →
      (∀ i ∈ S, f i ∈ S) → S = univ) :
    Bijective f ∧ ∃ e : Fin (Fintype.card ι) ≃ ι,
      ∀ i, e ((⟨(i.val + 1) % _, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) = f (e i) := by
  have hsurj : Surjective f := by
    have himage : univ.image f = univ := by
      apply hfull _ (univ_nonempty.image f)
      intro i _
      exact mem_image.mpr ⟨i, mem_univ i, rfl⟩
    intro y
    have hy : y ∈ univ.image f := by rw [himage]; exact mem_univ y
    obtain ⟨x, _, hxy⟩ := mem_image.mp hy
    exact ⟨x, hxy⟩
  have hinj : Injective f := Finite.injective_iff_surjective.mpr hsurj
  classical
  let x : ι := Classical.choice inferInstance
  let period : ℕ := minimalPeriod f x
  have hperiodpos : 0 < period :=
    minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts x)
  let orbit : Finset ι := (range period).image (fun j => f^[j] x)
  have horbit : orbit = univ := by
    apply hfull
    · exact ⟨x, mem_image.mpr ⟨0, mem_range.mpr hperiodpos, rfl⟩⟩
    · intro y hy
      obtain ⟨j, _, rfl⟩ := mem_image.mp hy
      refine mem_image.mpr ⟨(j + 1) % period,
        mem_range.mpr (Nat.mod_lt _ hperiodpos), ?_⟩
      dsimp only [period]
      rw [iterate_mod_minimalPeriod_eq, iterate_succ_apply']
  have horbitcard : orbit.card = period := by
    dsimp only [orbit]
    rw [card_image_of_injOn, card_range]
    intro i hi j hj hij
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod
      (mem_range.mp hi) (mem_range.mp hj)).mp hij
  have hperiod : minimalPeriod f x = Fintype.card ι := by
    rw [horbit, card_univ] at horbitcard
    exact horbitcard.symm
  let enumerate : Fin (Fintype.card ι) → ι := fun i => f^[i.val] x
  have heinj : Injective enumerate := by
    intro i j hij
    apply Fin.ext
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod
      (by rw [hperiod]; exact i.isLt)
      (by rw [hperiod]; exact j.isLt)).mp hij
  have hesurj : Surjective enumerate := by
    intro y
    have hy : y ∈ orbit := by rw [horbit]; exact mem_univ y
    obtain ⟨j, hj, hjy⟩ := mem_image.mp hy
    refine ⟨⟨j, ?_⟩, hjy⟩
    have hjlt : j < minimalPeriod f x := mem_range.mp hj
    rwa [hperiod] at hjlt
  refine ⟨⟨hinj, hsurj⟩, Equiv.ofBijective enumerate ⟨heinj, hesurj⟩, ?_⟩
  intro i
  change f^[((i.val + 1) % Fintype.card ι)] x = f (f^[i.val] x)
  have hindex : (i.val + 1) % Fintype.card ι =
      (i.val + 1) % minimalPeriod f x :=
    congrArg (fun k : ℕ => (i.val + 1) % k) hperiod.symm
  rw [hindex, iterate_mod_minimalPeriod_eq, iterate_succ_apply']

private theorem prime_product_cycle [Nonempty ι] (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hi : Injective p)
    (hsize : 2 ≤ Fintype.card ι)
    (hbalance : (∏ i, (2 * p i + 1)) =
      (2 ^ Fintype.card ι + 1) * ∏ i, p i) :
    ∃ P d : Fin (Fintype.card ι) → ℕ,
      (∀ i, (P i).Prime ∧ 2 ^ (Fintype.card ι - 1) < P i) ∧
      (∀ i, 2 * P ((⟨(i.val + 1) % _, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) + 1 = d i * P i) ∧
      (∏ i, d i) = 2 ^ Fintype.card ι + 1 := by
  classical
  have hfactor (i : ι) : ∃ j, p i ∣ 2 * p j + 1 := by
    have hdiv : p i ∣ ∏ j, (2 * p j + 1) := by
      rw [hbalance]
      exact dvd_mul_of_dvd_right (dvd_prod_of_mem p (mem_univ i)) _
    obtain ⟨j, _, hj⟩ := ((hp i).prime.dvd_finsetProd_iff
      (fun j => 2 * p j + 1)).mp hdiv
    exact ⟨j, hj⟩
  choose f hf using hfactor
  obtain ⟨hbij, e, he⟩ := enumerate_cycle f
    (closed_subset_is_all p hp hi hbalance f hf)
  choose coefficient hc using hf
  have hcoeff : (∏ i, coefficient i) = 2 ^ Fintype.card ι + 1 := by
    apply Nat.eq_of_mul_eq_mul_left
      (show 0 < ∏ i, p i from prod_pos fun i _ => (hp i).pos)
    calc
      (∏ i, p i) * (∏ i, coefficient i) = ∏ i, (2 * p (f i) + 1) := by
        rw [← prod_mul_distrib]
        exact prod_congr rfl fun i _ => (hc i).symm
      _ = ∏ i, (2 * p i + 1) :=
        Fintype.prod_equiv (Equiv.ofBijective f hbij) _ _ (fun _ => rfl)
      _ = (∏ i, p i) * (2 ^ Fintype.card ι + 1) := by rw [hbalance]; ring
  refine ⟨fun i => p (e i), fun i => coefficient (e i), ?_, ?_, ?_⟩
  · intro i
    exact ⟨hp _, large_prime p hp hsize hbalance _⟩
  · intro i
    change 2 * p (e ((⟨(i.val + 1) % _, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩))) + 1 = coefficient (e i) * p (e i)
    rw [he i, hc (e i), mul_comm]
  · calc
      (∏ i, coefficient (e i)) = ∏ i, coefficient i :=
        Fintype.prod_equiv e _ _ (fun _ => rfl)
      _ = 2 ^ Fintype.card ι + 1 := hcoeff

end FiniteProducts

/-- Every squarefree fixed point with at least three distinct prime factors
produces one complete cycle of large primes with the prescribed multiplier
product.  The recurrence has a unique next residue modulo every odd modulus. -/
theorem squarefree_cycle {n r : ℕ} (hs : Squarefree n)
    (ha : OeisA245211.a n = n) (hr : n.primeFactors.card = r) (hr3 : 3 ≤ r) :
    ∃ p d : Fin r → ℕ,
      (∀ i, (p i).Prime ∧ 2 ^ (r - 1) < p i) ∧
      (∀ i, 2 * p ((⟨(i.val + 1) % _, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) + 1 = d i * p i) ∧
      (∏ i, d i) = 2 ^ r + 1 := by
  classical
  let S := n.primeFactors
  have hcard : Fintype.card S = r := by simpa [S] using hr
  have hnonempty : S.Nonempty := card_pos.mp (by dsimp [S]; omega)
  let inst : Nonempty S := hnonempty.to_subtype
  have hbalance : (∏ i : S, (2 * (i : ℕ) + 1)) =
      (2 ^ Fintype.card S + 1) * ∏ i : S, (i : ℕ) := by
    calc
      (∏ i : S, (2 * (i : ℕ) + 1)) = ∏ p ∈ S, (2 * p + 1) :=
        prod_coe_sort S (fun p => 2 * p + 1)
      _ = (2 ^ S.card + 1) * ∏ p ∈ S, p := squarefree_fixed_point_product hs ha
      _ = (2 ^ Fintype.card S + 1) * ∏ i : S, (i : ℕ) := by
        rw [Fintype.card_coe]
        exact congrArg (fun v : ℕ => (2 ^ S.card + 1) * v)
          (prod_coe_sort S (fun p => p)).symm
  have hcycle := prime_product_cycle (fun i : S => (i : ℕ))
    (fun i => Nat.prime_of_mem_primeFactors i.property) Subtype.val_injective
    (by omega) hbalance
  cases hcard
  exact hcycle

/-- A fixed point forces a nonzero cyclic walk modulo each of the five primes. -/
def MultiplierTest (r : ℕ) [NeZero r] : Prop :=
  ∀ d : Fin r → ℕ, (∏ i, d i) = 2 ^ r + 1 →
    (∀ q ∈ ({3, 5, 11, 13, 19} : Finset ℕ), ∃ x : Fin r → ZMod q,
      (∀ i, x i ≠ 0) ∧ (∀ i, 2 * x (i + 1) + 1 = (d i : ZMod q) * x i)) → False

private theorem fixed_point_impossible {n r : ℕ} [NeZero r] (hr : 6 ≤ r)
    (test : MultiplierTest r) (hs : Squarefree n) (hcard : n.primeFactors.card = r) :
    OeisA245211.a n ≠ n := by
  intro ha
  obtain ⟨p, d, hp, hrec, hd⟩ := squarefree_cycle hs ha hcard (by omega)
  apply test d hd
  intro q hq
  have casesQ : q = 3 ∨ q = 5 ∨ q = 11 ∨ q = 13 ∨ q = 19 := by
    simpa only [mem_insert, mem_singleton] using hq
  have primeQ : q.Prime := by
    rcases casesQ with rfl | rfl | rfl | rfl | rfl <;> decide
  have boundQ : q < 2 ^ (r-1) := by
    calc
      q < 2 ^ 5 := by rcases casesQ with rfl | rfl | rfl | rfl | rfl <;> decide
      _ ≤ 2 ^ (r-1) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨fun i => (p i : ZMod q), ?_, ?_⟩
  · intro i h
    have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp h
    have heq := (Nat.prime_dvd_prime_iff_eq primeQ (hp i).1).mp hdiv
    exact (boundQ.trans (hp i).2).ne heq
  · intro i
    have he := congrArg (Nat.cast : ℕ → ZMod q) (hrec i)
    push_cast at he
    have idx : i + 1 = ⟨(i.val + 1) % r, Nat.mod_lt _ (NeZero.pos r)⟩ := by
      apply Fin.ext
      change (i.val + (1 % r)) % r = (i.val + 1) % r
      rw [Nat.mod_eq_of_lt (by omega : 1 < r)]
    simpa only [idx] using he

theorem join (h141 : MultiplierTest 141) :
    OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3.H2 := by
  intro n hs hcard
  exact fixed_point_impossible (by decide) h141 hs hcard

end Count141
namespace Count141

private def powMod (a m : ℕ) : ℕ → ℕ :=
  Nat.binaryRec (1 % m) fun b _ r =>
    let square := r * r % m
    if b then square * a % m else square

private theorem powMod_eq (a m e : ℕ) : powMod a m e = a ^ e % m := by
  induction e using Nat.binaryRec' with
  | zero => simp [powMod]
  | bit b n hb ih =>
    unfold powMod at ih ⊢
    rw [Nat.binaryRec_eq b n (Or.inr hb), ih]
    cases b
    · simp only [Nat.bit_false, Bool.false_eq_true, if_false]
      rw [Nat.mul_comm 2 n, pow_mul, pow_two]
      exact (Nat.mul_mod _ _ _).symm
    · simp only [Nat.bit_true, if_true]
      rw [Nat.mul_comm 2 n, pow_succ, pow_mul, pow_two]
      rw [← Nat.mul_mod (a ^ n) (a ^ n) m, Nat.mod_mul_mod]

private theorem powMod_eq_one_iff {a m e : ℕ} (hm : 1 < m) :
    powMod a m e = 1 ↔ (a : ZMod m) ^ e = 1 := by
  rw [powMod_eq, ← Nat.cast_pow]
  simpa only [Nat.cast_one, Nat.mod_eq_of_lt hm] using
    (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 m).symm

private structure Certificate where
  prime : ℕ
  generator : ℕ
  factors : List ℕ

private def check (c : Certificate) (verified : List ℕ) : Bool :=
  decide (1 < c.prime) && decide (c.factors.prod = c.prime - 1) &&
    (c.factors.all (fun q => verified.contains q)) &&
    decide (powMod c.generator c.prime (c.prime - 1) = 1) &&
    c.factors.all (fun q => decide (powMod c.generator c.prime ((c.prime - 1) / q) ≠ 1))

private theorem check_sound {verified : List ℕ} (hv : ∀ p ∈ verified, Nat.Prime p)
    {c : Certificate} (h : check c verified = true) : c.prime.Prime := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_eq_mem] at h
  obtain ⟨⟨⟨⟨hp, hprod⟩, hknown⟩, hg⟩, horder⟩ := h
  apply lucas_primality c.prime (c.generator : ZMod c.prime) ((powMod_eq_one_iff hp).mp hg)
  intro q hq hd
  rw [← hprod] at hd
  have hqmem := mem_list_primes_of_dvd_prod hq.prime
    (fun r hr => (hv r (hknown r hr)).prime) hd
  exact fun heq => horder q hqmem ((powMod_eq_one_iff hp).mpr heq)

private def checkAll : List Certificate → List ℕ → Bool
  | [], _ => true
  | c :: cs, verified => check c verified && checkAll cs (c.prime :: verified)

private theorem checkAll_sound (cs : List Certificate) (verified : List ℕ)
    (hv : ∀ p ∈ verified, Nat.Prime p) (h : checkAll cs verified = true) :
    ∀ p ∈ cs.map Certificate.prime, Nat.Prime p := by
  induction cs generalizing verified with
  | nil => simp
  | cons c cs ih =>
    change (check c verified && checkAll cs (c.prime :: verified)) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hc, hs⟩ := h
    have hp := check_sound hv hc
    intro p hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact hp
    · refine ih (c.prime :: verified) (fun r hr => ?_) hs p hmem
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hp
      · exact hv r hr

private def certificates : List Certificate := [
  ⟨2, 1, []⟩,
  ⟨3, 2, [2]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨47, 5, [2, 23]⟩,
  ⟨283, 3, [2, 3, 47]⟩,
  ⟨331, 3, [2, 3, 5, 11]⟩,
  ⟨1987, 2, [2, 3, 331]⟩,
  ⟨1681003, 11, [2, 3, 3, 47, 1987]⟩,
  ⟨73, 5, [2, 2, 2, 3, 3]⟩,
  ⟨293, 2, [2, 2, 73]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨79, 3, [2, 3, 13]⟩,
  ⟨1423, 3, [2, 3, 3, 79]⟩,
  ⟨35273039401, 7, [2, 2, 2, 3, 3, 5, 5, 47, 293, 1423]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨4889, 3, [2, 2, 2, 13, 47]⟩,
  ⟨111349165273, 5, [2, 2, 2, 3, 47, 61, 331, 4889]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨2887, 5, [2, 3, 13, 37]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨127, 3, [2, 3, 3, 7]⟩,
  ⟨509, 2, [2, 2, 127]⟩,
  ⟨15271, 11, [2, 3, 5, 509]⟩,
  ⟨165768537521, 3, [2, 2, 2, 2, 5, 47, 2887, 15271]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem certificates_valid : checkAll certificates [] = true := by decide +kernel
theorem certified {factors : List ℕ}
    (h : factors.all (fun p => (certificates.map Certificate.prime).contains p) = true) :
    ∀ p ∈ factors, Nat.Prime p := by
  intro p hp
  apply checkAll_sound certificates [] (by simp) certificates_valid
  simpa only [List.contains_eq_mem, decide_eq_true_eq] using (List.all_eq_true.mp h p hp)


end Count141

namespace Count141
open Finset

/-- The product of all prime tokens assigned to one position. -/
def tokenMultiplier {ι : Type*} [DecidableEq ι] (L : List ℕ)
    (pos : Fin L.length → ι) (i : ι) : ℕ :=
  ∏ j : Fin L.length, if pos j = i then L[j] else 1

/-- Every factorization of a finite product of prime occurrences allocates
each occurrence to exactly one factor.  Repeated primes remain distinct
because the allocation is indexed by positions in the list. -/
theorem allocate_prime_tokens {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : List ℕ) (hL : ∀ q ∈ L, Nat.Prime q)
    (d : ι → ℕ) (hprod : (∏ i, d i) = L.prod) :
    ∃ pos : Fin L.length → ι, ∀ i, d i = tokenMultiplier L pos i := by
  classical
  revert hprod
  revert d
  revert hL
  induction L with
  | nil =>
      intro hL d hprod
      refine ⟨Fin.elim0, ?_⟩
      intro i
      have hdiv : d i ∣ 1 := by
        simpa only [hprod, List.prod_nil] using
          (dvd_prod_of_mem d (mem_univ i))
      simpa [tokenMultiplier] using hdiv
  | cons q L ih =>
      intro hL d hprod
      have hq : q.Prime := hL q (by simp)
      have htailprime : ∀ t ∈ L, t.Prime := by
        intro t ht
        exact hL t (by simp [ht])
      have hqdiv : q ∣ ∏ i, d i := by
        rw [hprod, List.prod_cons]
        exact dvd_mul_right q L.prod
      obtain ⟨a, _, ha⟩ := (hq.prime.dvd_finsetProd_iff d).mp hqdiv
      obtain ⟨c, hc⟩ := ha
      let rest : ι → ℕ := fun i => if a = i then c else d i
      have hpoint (i : ι) : d i = (if a = i then q else 1) * rest i := by
        by_cases hai : a = i
        · subst i
          simpa [rest] using hc
        · simp [rest, hai]
      have hsplit : (∏ i, d i) = q * ∏ i, rest i := by
        calc
          (∏ i, d i) = ∏ i, ((if a = i then q else 1) * rest i) :=
            prod_congr rfl fun i _ => hpoint i
          _ = (∏ i : ι, if a = i then q else 1) * ∏ i, rest i :=
            prod_mul_distrib
          _ = q * ∏ i, rest i := by simp
      have hrest : (∏ i, rest i) = L.prod := by
        apply Nat.eq_of_mul_eq_mul_left hq.pos
        rw [← hsplit, hprod, List.prod_cons]
      obtain ⟨pos, hpos⟩ := ih htailprime rest hrest
      refine ⟨Fin.cons a pos, ?_⟩
      intro i
      rw [hpoint i, hpos i]
      simp [tokenMultiplier, Fin.prod_univ_succ]

namespace Case141

private abbrev primes : List ℕ := [3, 3, 283, 1681003, 35273039401, 111349165273, 165768537521]
private abbrev total : ℕ := 2^141+1
private abbrev State := ZMod 3 × ZMod 5 × ZMod 11 × ZMod 13 × ZMod 19
private def advance (d : ℕ) (s : State) : State :=
  ((d*s.1-1)*2, (d*s.2.1-1)*3, (d*s.2.2.1-1)*6, (d*s.2.2.2.1-1)*7, (d*s.2.2.2.2-1)*10)
private def live (s : State) : Bool :=
  s.1 != 0 && s.2.1 != 0 && s.2.2.1 != 0 && s.2.2.2.1 != 0 && s.2.2.2.2 != 0
private abbrev base : State := (2,4,10,12,18)

/-- The position of a state in the lexicographic order used by the search trees. -/
private def key (s : State) : ℕ :=
  s.1.val + 3 * (s.2.1.val + 5 * (s.2.2.1.val + 11 * (s.2.2.2.1.val + 13 * s.2.2.2.2.val)))

/-- Binary search trees of states ordered by `key`. -/
private inductive Tree where
  | nil
  | leaf (s : State)
  | node (pivot : ℕ) (l r : Tree)

private def Tree.mem : Tree → State → Bool
  | .nil, _ => false
  | .leaf c, s => decide (s = c)
  | .node p l r, s => if key s < p then l.mem s else r.mem s

private def Tree.toList : Tree → List State
  | .nil => []
  | .leaf c => [c]
  | .node _ l r => l.toList ++ r.toList

private theorem Tree.mem_toList : ∀ (t : Tree) (s : State), t.mem s = true → s ∈ t.toList
  | .nil, _, h => by simp [Tree.mem] at h
  | .leaf c, s, h => by
      simp only [Tree.mem, decide_eq_true_eq] at h
      simp [Tree.toList, h]
  | .node p l r, s, h => by
      simp only [Tree.mem] at h
      simp only [Tree.toList, List.mem_append]
      split at h
      · exact Or.inl (Tree.mem_toList l s h)
      · exact Or.inr (Tree.mem_toList r s h)

private def divisors : List ℕ := [1, 3, 9, 283, 849, 2547, 1681003, 5043009, 15129027, 475723849, 1427171547, 4281514641, 35273039401, 105819118203, 111349165273, 165768537521, 317457354609, 334047495819, 497305612563, 1002142487457, 1491916837689, 9982270150483, 29946810451449, 31511813772259, 46912496118443, 89840431354347, 94535441316777, 140737488355329, 283606323950331, 422212465065987, 59294085052199203, 177882255156597609, 187178280871408819, 278657408878413563, 533646765469792827, 561534842614226457, 835972226635240689, 1684604527842679371, 2507916679905722067, 16780226069772374449, 50340678209317123347, 52971453486608695777, 78860046712591038329, 151022034627951370041, 158914360459826087331, 236580140137773114987, 476743081379478261993, 709740420413319344961, 3927623493942989921473, 5847160155424379864921, 11782870481828969764419, 17541480466273139594763, 18458188281489330708233, 35348611445486909293257, 52624441398819418784289, 55374564844467992124699, 166123694533403976374097, 1111517448785866147776859, 1654746323985099501772643, 3334552346357598443330577, 4964238971955298505317929, 5223667283661480590429939, 10003657039072795329991731, 14892716915865895515953787, 15671001850984441771289817, 47013005552953325313869451, 6602346876188647886965877419, 9829093762748848826071795763, 19807040628565943660897632257, 29487281288246546478215387289, 31028269875748409388531797699, 59421121885697830982692896771, 88461843864739639434646161867, 93084809627245228165595393097, 279254428881735684496786179291, 1868464165961387352011343309577, 2781633534857924217778318200929, 5605392497884162056034029928731, 8344900604573772653334954602787, 8781000374836799856954498748817, 16816177493652486168102089786193, 25034701813721317960004863808361, 26343001124510399570863496246451, 79029003373531198712590488739353, 651076402524049641032621844088433, 1953229207572148923097865532265299, 5859687622716446769293596596795897, 184254621914306048412231981877026539, 552763865742918145236695945631079617, 1658291597228754435710087836893238851, 1094461385872135018724760417778188138299, 3283384157616405056174281253334564414897, 9850152472849215168522843760003693244691, 309732572201814210299107198231227243138617, 929197716605442630897321594693681729415851, 2787593149816327892691964784081045188247553]

set_option maxRecDepth 100000 in
private def t0 : Tree :=
  (.node 22979 (.node 12344 (.node 6839 (.node 4564 (.node 3403 (.node 2759 (.node 2540 (.node 2429 (.node 2369 (.node 2354 (.leaf (2,4,1,1,1)) (.leaf (2,4,2,1,1))) (.node 2384 (.leaf (2,4,3,1,1)) (.node 2428 (.leaf (2,4,4,1,1)) (.leaf (1,4,7,1,1))))) (.node 2450 (.node 2444 (.leaf (2,4,7,1,1)) (.leaf (2,4,8,1,1))) (.node 2474 (.leaf (2,1,9,1,1)) (.node 2524 (.leaf (2,4,10,1,1)) (.leaf (1,1,3,2,1)))))) (.node 2624 (.node 2579 (.node 2570 (.leaf (2,1,4,2,1)) (.leaf (2,1,6,2,1))) (.node 2594 (.leaf (2,4,6,2,1)) (.node 2609 (.leaf (2,4,7,2,1)) (.leaf (2,4,8,2,1))))) (.node 2699 (.node 2638 (.leaf (2,4,9,2,1)) (.node 2669 (.leaf (1,4,10,2,1)) (.leaf (2,4,1,3,1)))) (.node 2714 (.leaf (2,4,3,3,1)) (.node 2735 (.leaf (2,4,4,3,1)) (.leaf (2,1,6,3,1))))))) (.node 3035 (.node 2863 (.node 2804 (.node 2789 (.leaf (2,4,7,3,1)) (.leaf (2,4,9,3,1))) (.node 2830 (.leaf (2,4,10,3,1)) (.node 2834 (.leaf (1,3,1,4,1)) (.leaf (2,4,1,4,1))))) (.node 2969 (.node 2929 (.leaf (1,4,3,4,1)) (.node 2939 (.leaf (1,1,8,4,1)) (.leaf (2,4,8,4,1)))) (.node 3014 (.leaf (2,4,10,4,1)) (.node 3029 (.leaf (2,4,2,5,1)) (.leaf (2,4,3,5,1)))))) (.node 3134 (.node 3089 (.node 3074 (.leaf (2,1,4,5,1)) (.leaf (2,4,6,5,1))) (.node 3104 (.leaf (2,4,7,5,1)) (.node 3119 (.leaf (2,4,8,5,1)) (.leaf (2,4,9,5,1))))) (.node 3359 (.node 3320 (.leaf (2,4,10,5,1)) (.node 3329 (.leaf (2,1,1,7,1)) (.leaf (2,4,1,7,1)))) (.node 3374 (.leaf (2,4,3,7,1)) (.node 3395 (.leaf (2,4,4,7,1)) (.leaf (2,1,6,7,1)))))))) (.node 3890 (.node 3575 (.node 3464 (.node 3419 (.node 3404 (.leaf (1,4,6,7,1)) (.leaf (2,4,6,7,1))) (.node 3425 (.leaf (2,4,7,7,1)) (.node 3434 (.leaf (2,1,8,7,1)) (.leaf (2,4,8,7,1))))) (.node 3530 (.node 3494 (.leaf (2,4,10,7,1)) (.leaf (2,4,1,8,1))) (.node 3539 (.leaf (2,1,4,8,1)) (.node 3574 (.leaf (2,4,4,8,1)) (.leaf (1,1,7,8,1)))))) (.node 3740 (.node 3620 (.node 3614 (.leaf (2,1,7,8,1)) (.leaf (2,4,9,8,1))) (.node 3724 (.leaf (2,1,10,8,1)) (.node 3739 (.leaf (1,1,6,9,1)) (.leaf (1,1,7,9,1))))) (.node 3854 (.node 3764 (.leaf (2,1,7,9,1)) (.node 3824 (.leaf (2,4,8,9,1)) (.leaf (2,4,1,10,1)))) (.node 3859 (.leaf (2,4,3,10,1)) (.node 3869 (.leaf (1,1,4,10,1)) (.leaf (2,4,4,10,1))))))) (.node 4109 (.node 3989 (.node 3935 (.node 3914 (.leaf (2,1,6,10,1)) (.leaf (2,4,7,10,1))) (.node 3944 (.leaf (2,1,9,10,1)) (.node 3959 (.leaf (2,4,9,10,1)) (.leaf (2,4,10,10,1))))) (.node 4034 (.node 4004 (.leaf (2,4,1,11,1)) (.node 4019 (.leaf (2,4,2,11,1)) (.leaf (2,4,3,11,1)))) (.node 4070 (.leaf (2,4,4,11,1)) (.node 4100 (.leaf (2,1,7,11,1)) (.leaf (2,1,9,11,1)))))) (.node 4474 (.node 4199 (.node 4124 (.leaf (2,4,9,11,1)) (.leaf (2,4,10,11,1))) (.node 4264 (.leaf (2,4,4,12,1)) (.node 4289 (.leaf (1,1,9,12,1)) (.leaf (2,4,10,12,1))))) (.node 4519 (.node 4475 (.leaf (1,1,1,1,2)) (.node 4484 (.leaf (2,1,1,1,2)) (.leaf (2,4,1,1,2)))) (.node 4529 (.leaf (1,1,4,1,2)) (.node 4550 (.leaf (2,4,4,1,2)) (.leaf (2,1,6,1,2))))))))) (.node 5564 (.node 4931 (.node 4724 (.node 4604 (.node 4588 (.node 4565 (.leaf (1,1,7,1,2)) (.leaf (2,1,7,1,2))) (.node 4589 (.leaf (1,4,8,1,2)) (.node 4600 (.leaf (2,4,8,1,2)) (.leaf (1,3,9,1,2))))) (.node 4649 (.node 4619 (.leaf (2,4,9,1,2)) (.leaf (2,4,10,1,2))) (.node 4655 (.leaf (2,4,1,2,2)) (.node 4670 (.leaf (2,1,2,2,2)) (.leaf (2,1,3,2,2)))))) (.node 4829 (.node 4780 (.node 4739 (.leaf (2,4,6,2,2)) (.leaf (2,4,7,2,2))) (.node 4784 (.leaf (1,3,10,2,2)) (.node 4814 (.leaf (2,4,10,2,2)) (.leaf (2,4,1,3,2))))) (.node 4889 (.node 4844 (.leaf (2,4,2,3,2)) (.node 4849 (.leaf (2,4,3,3,2)) (.leaf (1,1,4,3,2)))) (.node 4919 (.leaf (2,4,6,3,2)) (.node 4925 (.leaf (2,4,8,3,2)) (.leaf (2,1,9,3,2))))))) (.node 5174 (.node 5095 (.node 4994 (.node 4934 (.leaf (2,3,9,3,2)) (.leaf (2,4,9,3,2))) (.node 5054 (.leaf (2,4,2,4,2)) (.node 5084 (.leaf (2,4,6,4,2)) (.leaf (2,4,8,4,2))))) (.node 5143 (.node 5099 (.leaf (1,3,9,4,2)) (.node 5104 (.leaf (2,4,9,4,2)) (.leaf (1,1,10,4,2)))) (.node 5144 (.leaf (1,4,1,5,2)) (.node 5159 (.leaf (2,4,1,5,2)) (.leaf (2,4,2,5,2)))))) (.node 5279 (.node 5216 (.node 5189 (.leaf (2,4,3,5,2)) (.leaf (2,4,4,5,2))) (.node 5224 (.leaf (2,3,6,5,2)) (.node 5234 (.leaf (1,1,7,5,2)) (.leaf (2,4,7,5,2))))) (.node 5504 (.node 5474 (.leaf (2,4,10,5,2)) (.node 5489 (.leaf (2,4,1,7,2)) (.leaf (2,4,2,7,2)))) (.node 5549 (.leaf (2,4,3,7,2)) (.node 5563 (.leaf (2,4,6,7,2)) (.leaf (1,4,7,7,2)))))))) (.node 6035 (.node 5728 (.node 5639 (.node 5579 (.node 5570 (.leaf (2,4,7,7,2)) (.leaf (2,1,8,7,2))) (.node 5594 (.leaf (2,4,8,7,2)) (.node 5609 (.leaf (2,4,9,7,2)) (.leaf (2,4,10,7,2))))) (.node 5675 (.node 5659 (.leaf (2,4,1,8,2)) (.node 5669 (.leaf (1,1,3,8,2)) (.leaf (2,4,3,8,2)))) (.node 5713 (.leaf (2,1,4,8,2)) (.node 5714 (.leaf (1,4,6,8,2)) (.leaf (2,4,6,8,2)))))) (.node 5885 (.node 5774 (.node 5744 (.leaf (1,4,7,8,2)) (.leaf (2,4,8,8,2))) (.node 5824 (.leaf (2,4,10,8,2)) (.node 5840 (.leaf (1,1,3,9,2)) (.leaf (2,1,4,9,2))))) (.node 5989 (.node 5924 (.leaf (2,1,7,9,2)) (.node 5969 (.leaf (2,4,9,9,2)) (.leaf (2,4,1,10,2)))) (.node 5999 (.leaf (1,1,3,10,2)) (.node 6014 (.leaf (2,4,3,10,2)) (.leaf (2,4,4,10,2))))))) (.node 6410 (.node 6224 (.node 6089 (.node 6074 (.leaf (2,1,6,10,2)) (.leaf (2,4,8,10,2))) (.node 6206 (.leaf (2,4,9,10,2)) (.node 6209 (.leaf (2,3,6,11,2)) (.leaf (2,4,6,11,2))))) (.node 6320 (.node 6239 (.leaf (2,4,7,11,2)) (.node 6269 (.leaf (2,4,8,11,2)) (.leaf (2,4,10,11,2)))) (.node 6389 (.leaf (2,1,3,12,2)) (.node 6395 (.leaf (2,4,7,12,2)) (.leaf (2,1,8,12,2)))))) (.node 6719 (.node 6629 (.node 6419 (.leaf (2,1,9,12,2)) (.leaf (2,4,9,12,2))) (.node 6635 (.leaf (2,4,1,1,3)) (.node 6674 (.leaf (2,1,2,1,3)) (.leaf (2,4,4,1,3))))) (.node 6793 (.node 6734 (.leaf (2,4,7,1,3)) (.node 6764 (.leaf (2,4,8,1,3)) (.leaf (2,4,10,1,3)))) (.node 6794 (.leaf (1,4,1,2,3)) (.node 6824 (.leaf (2,4,1,2,3)) (.leaf (2,4,3,2,3)))))))))) (.node 9200 (.node 7865 (.node 7304 (.node 7049 (.node 6929 (.node 6869 (.node 6860 (.leaf (2,4,4,2,3)) (.leaf (2,1,6,2,3))) (.node 6884 (.leaf (2,4,6,2,3)) (.node 6890 (.leaf (2,4,7,2,3)) (.leaf (2,1,8,2,3))))) (.node 7004 (.node 6989 (.leaf (2,4,10,2,3)) (.leaf (2,4,3,3,3))) (.node 7025 (.leaf (2,4,4,3,3)) (.node 7034 (.leaf (2,1,6,3,3)) (.leaf (2,4,6,3,3)))))) (.node 7220 (.node 7094 (.node 7079 (.leaf (2,4,7,3,3)) (.leaf (2,4,9,3,3))) (.node 7124 (.leaf (2,4,10,3,3)) (.node 7154 (.leaf (2,4,1,4,3)) (.leaf (2,4,3,4,3))))) (.node 7256 (.node 7244 (.leaf (2,1,8,4,3)) (.node 7250 (.leaf (2,4,9,4,3)) (.leaf (2,1,10,4,3)))) (.node 7289 (.leaf (2,3,10,4,3)) (.node 7301 (.leaf (2,4,1,5,3)) (.leaf (2,3,2,5,3))))))) (.node 7685 (.node 7414 (.node 7355 (.node 7334 (.leaf (2,4,2,5,3)) (.leaf (2,4,4,5,3))) (.node 7364 (.leaf (2,1,6,5,3)) (.node 7394 (.leaf (2,4,6,5,3)) (.leaf (2,4,8,5,3))))) (.node 7649 (.node 7618 (.leaf (1,1,10,5,3)) (.node 7619 (.leaf (1,4,1,7,3)) (.leaf (2,4,1,7,3)))) (.node 7655 (.leaf (2,4,3,7,3)) (.node 7664 (.leaf (2,1,4,7,3)) (.leaf (2,4,4,7,3)))))) (.node 7744 (.node 7709 (.node 7708 (.leaf (2,1,6,7,3)) (.leaf (1,4,7,7,3))) (.node 7724 (.leaf (2,4,7,7,3)) (.node 7739 (.leaf (2,4,8,7,3)) (.leaf (2,4,9,7,3))))) (.node 7814 (.node 7754 (.leaf (1,1,10,7,3)) (.node 7810 (.leaf (2,4,10,7,3)) (.leaf (1,3,3,8,3)))) (.node 7829 (.leaf (2,4,3,8,3)) (.node 7850 (.leaf (2,4,4,8,3)) (.leaf (2,1,6,8,3)))))))) (.node 8345 (.node 8084 (.node 7910 (.node 7889 (.node 7874 (.leaf (2,1,7,8,3)) (.leaf (2,4,7,8,3))) (.node 7904 (.leaf (2,4,8,8,3)) (.node 7909 (.leaf (2,4,9,8,3)) (.leaf (1,1,10,8,3))))) (.node 7979 (.node 7919 (.leaf (2,1,10,8,3)) (.leaf (2,4,10,8,3))) (.node 8023 (.leaf (2,4,3,9,3)) (.node 8060 (.leaf (1,4,6,9,3)) (.leaf (2,1,9,9,3)))))) (.node 8204 (.node 8114 (.node 8105 (.leaf (2,4,10,9,3)) (.leaf (2,1,1,10,3))) (.node 8144 (.leaf (2,4,1,10,3)) (.node 8156 (.leaf (2,4,3,10,3)) (.leaf (2,3,4,10,3))))) (.node 8249 (.node 8219 (.leaf (2,4,7,10,3)) (.node 8234 (.leaf (2,4,8,10,3)) (.leaf (2,4,9,10,3)))) (.node 8279 (.leaf (2,4,10,10,3)) (.node 8324 (.leaf (2,4,1,11,3)) (.leaf (2,4,4,11,3))))))) (.node 8579 (.node 8414 (.node 8369 (.node 8360 (.leaf (2,1,6,11,3)) (.leaf (2,1,7,11,3))) (.node 8384 (.leaf (2,4,7,11,3)) (.node 8396 (.leaf (2,4,8,11,3)) (.leaf (2,3,9,11,3))))) (.node 8539 (.node 8444 (.leaf (2,4,10,11,3)) (.node 8480 (.leaf (2,4,1,12,3)) (.leaf (2,1,4,12,3)))) (.node 8554 (.leaf (1,1,8,12,3)) (.node 8564 (.leaf (1,1,9,12,3)) (.leaf (2,4,9,12,3)))))) (.node 8929 (.node 8786 (.node 8774 (.leaf (2,4,10,12,3)) (.leaf (2,4,1,1,4))) (.node 8795 (.leaf (2,3,2,1,4)) (.node 8885 (.leaf (2,1,3,1,4)) (.leaf (2,1,9,1,4))))) (.node 9073 (.node 8945 (.leaf (1,1,1,2,4)) (.node 9065 (.leaf (2,1,2,2,4)) (.leaf (2,1,10,2,4)))) (.node 9094 (.leaf (1,4,10,2,4)) (.node 9194 (.leaf (1,1,1,3,4)) (.leaf (2,4,7,3,4))))))))) (.node 11030 (.node 10184 (.node 9545 (.node 9404 (.node 9365 (.node 9289 (.leaf (2,1,8,3,4)) (.leaf (1,1,3,4,4))) (.node 9380 (.leaf (2,1,8,4,4)) (.node 9394 (.leaf (2,1,9,4,4)) (.leaf (1,1,10,4,4))))) (.node 9449 (.node 9440 (.leaf (2,4,10,4,4)) (.leaf (2,1,2,5,4))) (.node 9455 (.leaf (2,4,2,5,4)) (.node 9530 (.leaf (2,1,3,5,4)) (.leaf (2,1,8,5,4)))))) (.node 10004 (.node 9839 (.node 9779 (.leaf (2,1,9,5,4)) (.leaf (2,4,2,7,4))) (.node 9845 (.leaf (2,4,6,7,4)) (.node 9884 (.leaf (2,1,7,7,4)) (.leaf (2,4,9,7,4))))) (.node 10064 (.node 10025 (.leaf (2,4,6,8,4)) (.node 10049 (.leaf (2,1,8,8,4)) (.leaf (2,4,9,8,4)))) (.node 10109 (.leaf (2,4,10,8,4)) (.node 10139 (.leaf (2,4,2,9,4)) (.leaf (2,4,4,9,4))))))) (.node 10556 (.node 10364 (.node 10259 (.node 10214 (.leaf (2,4,7,9,4)) (.leaf (2,4,9,9,4))) (.node 10300 (.leaf (2,4,1,10,4)) (.node 10339 (.leaf (1,3,4,10,4)) (.leaf (1,1,7,10,4))))) (.node 10469 (.node 10445 (.leaf (2,4,8,10,4)) (.node 10460 (.leaf (2,1,3,11,4)) (.leaf (2,1,4,11,4)))) (.node 10511 (.leaf (2,4,4,11,4)) (.node 10514 (.leaf (2,3,7,11,4)) (.leaf (2,4,7,11,4)))))) (.node 10625 (.node 10585 (.node 10559 (.leaf (2,3,10,11,4)) (.leaf (2,4,10,11,4))) (.node 10595 (.leaf (1,3,1,12,4)) (.node 10624 (.leaf (2,1,2,12,4)) (.leaf (1,1,4,12,4))))) (.node 10984 (.node 10679 (.leaf (2,1,4,12,4)) (.node 10949 (.leaf (2,4,7,12,4)) (.leaf (2,4,3,1,5)))) (.node 11009 (.leaf (1,1,6,1,5)) (.node 11024 (.leaf (2,4,7,1,5)) (.leaf (2,4,8,1,5)))))))) (.node 11504 (.node 11279 (.node 11114 (.node 11045 (.node 11039 (.leaf (2,1,9,1,5)) (.leaf (2,4,9,1,5))) (.node 11054 (.leaf (2,1,10,1,5)) (.node 11084 (.leaf (2,4,10,1,5)) (.leaf (2,4,1,2,5))))) (.node 11165 (.node 11129 (.leaf (2,4,3,2,5)) (.node 11159 (.leaf (2,4,4,2,5)) (.leaf (2,4,6,2,5)))) (.node 11189 (.leaf (2,1,7,2,5)) (.node 11219 (.leaf (2,4,8,2,5)) (.leaf (2,4,10,2,5)))))) (.node 11384 (.node 11354 (.node 11324 (.leaf (2,4,3,3,5)) (.leaf (2,4,6,3,5))) (.node 11369 (.leaf (2,4,8,3,5)) (.node 11374 (.leaf (2,4,9,3,5)) (.leaf (1,1,10,3,5))))) (.node 11435 (.node 11404 (.leaf (2,4,10,3,5)) (.node 11429 (.leaf (1,1,1,4,5)) (.leaf (2,4,2,4,5)))) (.node 11444 (.leaf (2,1,3,4,5)) (.node 11489 (.leaf (2,4,3,4,5)) (.leaf (2,4,6,4,5))))))) (.node 11999 (.node 11624 (.node 11549 (.node 11539 (.leaf (2,4,7,4,5)) (.leaf (1,1,10,4,5))) (.node 11594 (.leaf (2,4,10,4,5)) (.node 11609 (.leaf (2,4,2,5,5)) (.leaf (2,4,3,5,5))))) (.node 11714 (.node 11660 (.leaf (2,4,4,5,5)) (.node 11683 (.leaf (2,1,7,5,5)) (.leaf (1,4,8,5,5)))) (.node 11939 (.leaf (2,4,10,5,5)) (.node 11984 (.leaf (2,4,3,7,5)) (.leaf (2,4,6,7,5)))))) (.node 12104 (.node 12014 (.node 12013 (.leaf (2,4,7,7,5)) (.leaf (1,4,8,7,5))) (.node 12074 (.leaf (2,4,8,7,5)) (.node 12094 (.leaf (2,4,1,8,5)) (.leaf (1,1,3,8,5))))) (.node 12179 (.node 12149 (.leaf (2,4,3,8,5)) (.node 12164 (.leaf (2,4,6,8,5)) (.leaf (2,4,7,8,5)))) (.node 12185 (.leaf (2,4,8,8,5)) (.node 12254 (.leaf (2,1,9,8,5)) (.leaf (2,4,2,9,5))))))))))) (.node 16394 (.node 14294 (.node 13394 (.node 12839 (.node 12703 (.node 12539 (.node 12419 (.node 12373 (.leaf (2,4,8,9,5)) (.leaf (1,4,10,9,5))) (.node 12449 (.leaf (2,4,2,10,5)) (.node 12479 (.leaf (2,4,4,10,5)) (.leaf (2,4,6,10,5))))) (.node 12634 (.node 12599 (.leaf (2,4,10,10,5)) (.leaf (2,4,3,11,5))) (.node 12659 (.leaf (1,1,6,11,5)) (.node 12689 (.leaf (2,4,7,11,5)) (.leaf (2,4,9,11,5)))))) (.node 12779 (.node 12734 (.node 12704 (.leaf (1,4,10,11,5)) (.leaf (2,4,10,11,5))) (.node 12740 (.leaf (2,4,1,12,5)) (.node 12755 (.leaf (2,1,2,12,5)) (.leaf (2,1,3,12,5))))) (.node 12808 (.node 12799 (.leaf (2,4,4,12,5)) (.node 12800 (.leaf (1,1,6,12,5)) (.leaf (2,1,6,12,5)))) (.node 12815 (.leaf (1,4,6,12,5)) (.node 12821 (.leaf (2,1,7,12,5)) (.leaf (2,3,7,12,5))))))) (.node 13199 (.node 13100 (.node 13070 (.node 13064 (.leaf (2,4,8,12,5)) (.leaf (2,4,1,1,6))) (.node 13079 (.leaf (2,1,2,1,6)) (.node 13094 (.leaf (2,4,2,1,6)) (.leaf (2,4,3,1,6))))) (.node 13154 (.node 13109 (.leaf (2,1,4,1,6)) (.node 13138 (.leaf (2,4,4,1,6)) (.leaf (1,4,6,1,6)))) (.node 13184 (.leaf (2,4,7,1,6)) (.node 13190 (.leaf (2,4,9,1,6)) (.leaf (2,1,10,1,6)))))) (.node 13304 (.node 13259 (.node 13235 (.leaf (2,4,10,1,6)) (.leaf (2,1,2,2,6))) (.node 13265 (.leaf (2,4,3,2,6)) (.node 13274 (.leaf (2,1,4,2,6)) (.leaf (2,4,4,2,6))))) (.node 13324 (.node 13310 (.leaf (2,4,6,2,6)) (.node 13319 (.leaf (2,1,7,2,6)) (.leaf (2,4,7,2,6)))) (.node 13325 (.leaf (1,1,8,2,6)) (.node 13364 (.leaf (2,1,8,2,6)) (.leaf (2,4,10,2,6)))))))) (.node 13799 (.node 13588 (.node 13490 (.node 13424 (.node 13423 (.leaf (2,4,1,3,6)) (.leaf (1,4,3,3,6))) (.node 13430 (.leaf (2,4,3,3,6)) (.node 13439 (.leaf (2,1,4,3,6)) (.leaf (2,4,4,3,6))))) (.node 13499 (.node 13498 (.leaf (2,1,8,3,6)) (.leaf (1,4,8,3,6))) (.node 13514 (.leaf (2,4,8,3,6)) (.node 13529 (.leaf (2,4,9,3,6)) (.leaf (2,4,10,3,6)))))) (.node 13739 (.node 13648 (.node 13639 (.leaf (1,4,3,4,6)) (.leaf (1,1,7,4,6))) (.node 13714 (.leaf (1,4,7,4,6)) (.node 13724 (.leaf (1,1,1,5,6)) (.leaf (2,4,1,5,6))))) (.node 13754 (.node 13745 (.leaf (2,4,2,5,6)) (.node 13753 (.leaf (2,1,3,5,6)) (.leaf (1,4,3,5,6)))) (.node 13760 (.leaf (2,4,3,5,6)) (.node 13796 (.leaf (2,1,4,5,6)) (.leaf (2,3,6,5,6))))))) (.node 14126 (.node 14054 (.node 13814 (.node 13804 (.leaf (2,4,6,5,6)) (.leaf (1,1,7,5,6))) (.node 13844 (.leaf (2,4,7,5,6)) (.node 13859 (.leaf (2,4,9,5,6)) (.leaf (2,4,10,5,6))))) (.node 14090 (.node 14060 (.leaf (2,4,1,7,6)) (.node 14069 (.leaf (2,1,2,7,6)) (.leaf (2,4,2,7,6)))) (.node 14098 (.leaf (2,1,4,7,6)) (.node 14099 (.leaf (1,4,4,7,6)) (.leaf (2,4,4,7,6)))))) (.node 14234 (.node 14159 (.node 14144 (.leaf (2,3,6,7,6)) (.leaf (2,4,7,7,6))) (.node 14189 (.leaf (2,4,8,7,6)) (.node 14219 (.leaf (2,4,10,7,6)) (.leaf (2,4,1,8,6))))) (.node 14263 (.node 14245 (.leaf (2,4,2,8,6)) (.node 14249 (.leaf (1,3,3,8,6)) (.leaf (2,4,3,8,6)))) (.node 14264 (.leaf (1,4,4,8,6)) (.node 14293 (.leaf (2,4,4,8,6)) (.leaf (1,4,6,8,6))))))))) (.node 15394 (.node 14714 (.node 14504 (.node 14414 (.node 14324 (.node 14314 (.leaf (2,4,6,8,6)) (.leaf (1,1,8,8,6))) (.node 14345 (.leaf (2,4,8,8,6)) (.node 14354 (.leaf (2,1,10,8,6)) (.leaf (2,4,10,8,6))))) (.node 14465 (.node 14459 (.leaf (2,4,3,9,6)) (.leaf (2,4,6,9,6))) (.node 14474 (.leaf (2,1,7,9,6)) (.node 14480 (.leaf (2,4,7,9,6)) (.leaf (2,1,8,9,6)))))) (.node 14623 (.node 14555 (.node 14549 (.leaf (2,4,9,9,6)) (.leaf (2,4,1,10,6))) (.node 14564 (.leaf (2,1,2,10,6)) (.node 14594 (.leaf (2,4,2,10,6)) (.leaf (2,4,4,10,6))))) (.node 14639 (.node 14624 (.leaf (1,4,6,10,6)) (.node 14630 (.leaf (2,4,6,10,6)) (.leaf (2,1,7,10,6)))) (.node 14645 (.leaf (2,4,7,10,6)) (.node 14669 (.leaf (2,1,8,10,6)) (.leaf (2,4,9,10,6))))))) (.node 14900 (.node 14789 (.node 14735 (.node 14726 (.leaf (2,4,1,11,6)) (.leaf (2,3,2,11,6))) (.node 14744 (.leaf (2,1,3,11,6)) (.node 14759 (.leaf (2,4,3,11,6)) (.leaf (2,4,4,11,6))))) (.node 14825 (.node 14804 (.leaf (2,4,6,11,6)) (.node 14819 (.leaf (2,4,7,11,6)) (.leaf (2,4,8,11,6)))) (.node 14849 (.leaf (2,1,9,11,6)) (.node 14893 (.leaf (2,4,10,11,6)) (.leaf (1,4,2,12,6)))))) (.node 15209 (.node 14960 (.node 14924 (.leaf (2,1,3,12,6)) (.leaf (2,4,4,12,6))) (.node 14969 (.leaf (2,1,7,12,6)) (.node 14990 (.leaf (2,4,7,12,6)) (.leaf (2,1,9,12,6))))) (.node 15314 (.node 15254 (.leaf (2,4,1,1,7)) (.node 15299 (.leaf (2,4,4,1,7)) (.leaf (2,4,7,1,7)))) (.node 15344 (.leaf (2,4,8,1,7)) (.node 15374 (.leaf (2,4,10,1,7)) (.leaf (2,4,1,2,7)))))))) (.node 15809 (.node 15584 (.node 15479 (.node 15419 (.node 15404 (.leaf (1,1,3,2,7)) (.leaf (2,4,3,2,7))) (.node 15449 (.leaf (2,4,4,2,7)) (.node 15464 (.leaf (2,4,6,2,7)) (.leaf (2,4,7,2,7))))) (.node 15530 (.node 15494 (.leaf (2,4,8,2,7)) (.node 15509 (.leaf (2,4,9,2,7)) (.leaf (2,4,10,2,7)))) (.node 15539 (.leaf (2,1,1,3,7)) (.node 15569 (.leaf (2,4,1,3,7)) (.leaf (2,4,3,3,7)))))) (.node 15665 (.node 15620 (.node 15614 (.leaf (2,4,4,3,7)) (.leaf (2,4,6,3,7))) (.node 15650 (.leaf (2,1,7,3,7)) (.node 15659 (.leaf (2,1,9,3,7)) (.leaf (2,4,9,3,7))))) (.node 15749 (.node 15674 (.leaf (2,1,10,3,7)) (.node 15704 (.leaf (2,4,10,3,7)) (.leaf (2,4,1,4,7)))) (.node 15779 (.leaf (2,4,4,4,7)) (.node 15794 (.leaf (2,4,6,4,7)) (.leaf (2,4,7,4,7))))))) (.node 16004 (.node 15899 (.node 15839 (.node 15824 (.leaf (2,4,8,4,7)) (.leaf (2,4,9,4,7))) (.node 15869 (.leaf (2,4,10,4,7)) (.node 15881 (.leaf (2,4,1,5,7)) (.leaf (2,3,2,5,7))))) (.node 15959 (.node 15914 (.leaf (2,4,3,5,7)) (.node 15943 (.leaf (2,4,4,5,7)) (.leaf (1,4,6,5,7)))) (.node 15964 (.leaf (2,4,7,5,7)) (.node 15989 (.leaf (1,1,8,5,7)) (.leaf (2,4,9,5,7)))))) (.node 16270 (.node 16211 (.node 16199 (.leaf (2,4,10,5,7)) (.leaf (2,4,1,7,7))) (.node 16214 (.leaf (2,3,2,7,7)) (.node 16244 (.leaf (2,4,2,7,7)) (.leaf (2,4,4,7,7))))) (.node 16319 (.node 16289 (.leaf (1,3,6,7,7)) (.node 16304 (.leaf (2,4,7,7,7)) (.leaf (2,4,8,7,7)))) (.node 16334 (.leaf (2,4,9,7,7)) (.node 16354 (.leaf (2,4,10,7,7)) (.leaf (1,1,1,8,7)))))))))) (.node 18629 (.node 17564 (.node 16880 (.node 16694 (.node 16469 (.node 16435 (.node 16409 (.leaf (2,4,3,8,7)) (.leaf (2,4,4,8,7))) (.node 16439 (.leaf (1,3,6,8,7)) (.node 16454 (.leaf (2,4,6,8,7)) (.leaf (2,4,7,8,7))))) (.node 16601 (.node 16499 (.leaf (2,4,8,8,7)) (.leaf (2,4,10,8,7))) (.node 16654 (.leaf (2,3,6,9,7)) (.node 16684 (.leaf (1,1,10,9,7)) (.leaf (1,1,1,10,7)))))) (.node 16790 (.node 16724 (.node 16723 (.leaf (2,4,1,10,7)) (.leaf (1,4,3,10,7))) (.node 16739 (.leaf (2,4,3,10,7)) (.node 16775 (.leaf (2,4,4,10,7)) (.leaf (2,1,7,10,7))))) (.node 16829 (.node 16814 (.leaf (2,1,8,10,7)) (.node 16820 (.leaf (2,4,9,10,7)) (.leaf (2,1,10,10,7)))) (.node 16859 (.leaf (2,4,10,10,7)) (.node 16874 (.leaf (2,4,1,11,7)) (.leaf (2,4,2,11,7))))))) (.node 17354 (.node 17030 (.node 16970 (.node 16934 (.leaf (2,1,3,11,7)) (.leaf (2,4,6,11,7))) (.node 16979 (.leaf (2,1,9,11,7)) (.node 17024 (.leaf (2,4,9,11,7)) (.leaf (2,4,1,12,7))))) (.node 17129 (.node 17045 (.leaf (2,1,2,12,7)) (.node 17090 (.leaf (2,1,3,12,7)) (.leaf (2,1,6,12,7)))) (.node 17150 (.leaf (2,4,8,12,7)) (.node 17159 (.leaf (2,1,10,12,7)) (.leaf (2,4,10,12,7)))))) (.node 17459 (.node 17399 (.node 17384 (.leaf (2,4,1,1,8)) (.leaf (2,4,3,1,8))) (.node 17443 (.leaf (2,4,4,1,8)) (.node 17444 (.leaf (1,4,7,1,8)) (.leaf (2,4,7,1,8))))) (.node 17519 (.node 17474 (.leaf (2,4,8,1,8)) (.node 17489 (.leaf (2,4,9,1,8)) (.leaf (2,4,10,1,8)))) (.node 17549 (.leaf (2,4,1,2,8)) (.node 17563 (.leaf (2,4,3,2,8)) (.leaf (1,4,4,2,8)))))))) (.node 18034 (.node 17801 (.node 17684 (.node 17609 (.node 17594 (.leaf (2,4,4,2,8)) (.leaf (2,4,6,2,8))) (.node 17624 (.leaf (2,4,7,2,8)) (.node 17675 (.leaf (2,4,8,2,8)) (.leaf (2,1,1,3,8))))) (.node 17720 (.node 17690 (.leaf (2,4,1,3,8)) (.leaf (2,1,2,3,8))) (.node 17774 (.leaf (2,1,4,3,8)) (.node 17789 (.leaf (2,4,7,3,8)) (.leaf (2,4,8,3,8)))))) (.node 17915 (.node 17840 (.node 17804 (.leaf (2,3,9,3,8)) (.leaf (2,4,9,3,8))) (.node 17849 (.leaf (2,1,1,4,8)) (.node 17855 (.leaf (2,4,1,4,8)) (.leaf (2,1,2,4,8))))) (.node 17968 (.node 17939 (.leaf (2,1,6,4,8)) (.node 17954 (.leaf (2,4,7,4,8)) (.leaf (2,4,8,4,8)))) (.node 18026 (.leaf (1,4,9,4,8)) (.node 18029 (.leaf (2,3,2,5,8)) (.leaf (2,4,2,5,8))))))) (.node 18425 (.node 18344 (.node 18088 (.node 18040 (.leaf (1,1,3,5,8)) (.leaf (1,3,3,5,8))) (.node 18104 (.leaf (1,4,6,5,8)) (.node 18134 (.leaf (2,4,7,5,8)) (.leaf (2,4,9,5,8))))) (.node 18389 (.node 18356 (.leaf (2,4,1,7,8)) (.node 18374 (.leaf (2,3,2,7,8)) (.leaf (2,4,3,7,8)))) (.node 18410 (.leaf (2,4,4,7,8)) (.node 18419 (.leaf (2,1,6,7,8)) (.leaf (2,4,6,7,8)))))) (.node 18509 (.node 18449 (.node 18434 (.leaf (2,1,7,7,8)) (.leaf (2,4,7,7,8))) (.node 18479 (.leaf (2,4,8,7,8)) (.node 18500 (.leaf (2,4,10,7,8)) (.leaf (2,1,1,8,8))))) (.node 18613 (.node 18515 (.leaf (2,4,1,8,8)) (.node 18539 (.leaf (2,1,2,8,8)) (.leaf (2,4,3,8,8)))) (.node 18614 (.leaf (1,4,8,8,8)) (.node 18619 (.leaf (2,4,8,8,8)) (.leaf (1,1,9,8,8))))))))) (.node 21899 (.node 19109 (.node 18869 (.node 18763 (.node 18674 (.node 18644 (.leaf (2,4,9,8,8)) (.leaf (2,4,10,8,8))) (.node 18689 (.leaf (2,4,1,9,8)) (.node 18740 (.leaf (2,4,2,9,8)) (.leaf (2,1,6,9,8))))) (.node 18779 (.node 18764 (.leaf (1,4,7,9,8)) (.leaf (2,4,7,9,8))) (.node 18785 (.leaf (2,4,8,9,8)) (.node 18809 (.leaf (2,1,9,9,8)) (.leaf (2,4,10,9,8)))))) (.node 18950 (.node 18911 (.node 18884 (.leaf (2,4,3,10,8)) (.leaf (2,4,4,10,8))) (.node 18914 (.leaf (2,3,6,10,8)) (.node 18935 (.leaf (2,4,6,10,8)) (.leaf (2,1,8,10,8))))) (.node 19049 (.node 18974 (.leaf (2,1,9,10,8)) (.node 19004 (.leaf (2,4,10,10,8)) (.leaf (2,4,1,11,8)))) (.node 19070 (.leaf (2,4,4,11,8)) (.node 19100 (.leaf (2,1,6,11,8)) (.leaf (2,1,8,11,8))))))) (.node 21689 (.node 19199 (.node 19139 (.node 19124 (.leaf (2,4,8,11,8)) (.leaf (2,4,9,11,8))) (.node 19165 (.leaf (2,4,10,11,8)) (.node 19169 (.leaf (1,3,1,12,8)) (.leaf (2,4,1,12,8))))) (.node 19289 (.node 19205 (.leaf (2,4,3,12,8)) (.node 19274 (.leaf (2,1,4,12,8)) (.leaf (2,4,8,12,8)))) (.node 21644 (.leaf (2,4,9,12,8)) (.node 21680 (.leaf (2,4,1,1,10)) (.leaf (2,1,4,1,10)))))) (.node 21764 (.node 21725 (.node 21719 (.leaf (2,4,4,1,10)) (.leaf (2,4,6,1,10))) (.node 21749 (.leaf (2,1,7,1,10)) (.node 21755 (.leaf (2,4,8,1,10)) (.leaf (2,1,9,1,10))))) (.node 21809 (.node 21775 (.leaf (2,4,9,1,10)) (.node 21779 (.leaf (1,3,10,1,10)) (.leaf (2,4,10,1,10)))) (.node 21839 (.leaf (2,4,1,2,10)) (.node 21884 (.leaf (2,4,3,2,10)) (.leaf (2,4,6,2,10)))))))) (.node 22334 (.node 22079 (.node 21974 (.node 21914 (.node 21905 (.leaf (2,4,7,2,10)) (.leaf (2,1,8,2,10))) (.node 21920 (.leaf (2,4,8,2,10)) (.node 21944 (.leaf (2,1,9,2,10)) (.leaf (2,4,10,2,10))))) (.node 22019 (.node 21989 (.leaf (2,4,1,3,10)) (.node 22004 (.leaf (2,4,2,3,10)) (.leaf (2,4,3,3,10)))) (.node 22049 (.leaf (2,4,4,3,10)) (.node 22055 (.leaf (2,4,6,3,10)) (.leaf (2,1,7,3,10)))))) (.node 22184 (.node 22094 (.node 22093 (.leaf (2,4,8,3,10)) (.leaf (1,4,9,3,10))) (.node 22109 (.leaf (2,4,9,3,10)) (.node 22139 (.leaf (2,4,10,3,10)) (.leaf (2,4,1,4,10))))) (.node 22265 (.node 22229 (.leaf (2,4,4,4,10)) (.node 22234 (.leaf (2,4,7,4,10)) (.leaf (1,1,8,4,10)))) (.node 22304 (.leaf (2,1,10,4,10)) (.node 22319 (.leaf (2,4,1,5,10)) (.leaf (2,4,2,5,10))))))) (.node 22730 (.node 22415 (.node 22400 (.node 22370 (.leaf (2,4,3,5,10)) (.leaf (2,1,6,5,10))) (.node 22405 (.leaf (2,1,8,5,10)) (.node 22409 (.leaf (1,3,8,5,10)) (.leaf (2,4,8,5,10))))) (.node 22439 (.node 22424 (.leaf (2,1,9,5,10)) (.node 22438 (.leaf (2,4,9,5,10)) (.leaf (1,4,10,5,10)))) (.node 22664 (.leaf (2,4,10,5,10)) (.node 22706 (.leaf (2,4,3,7,10)) (.leaf (2,3,6,7,10)))))) (.node 22874 (.node 22769 (.node 22739 (.leaf (2,1,8,7,10)) (.leaf (2,4,8,7,10))) (.node 22814 (.leaf (2,4,10,7,10)) (.node 22844 (.leaf (2,4,2,8,10)) (.leaf (2,4,4,8,10))))) (.node 22909 (.node 22895 (.leaf (2,4,6,8,10)) (.node 22904 (.leaf (2,1,8,8,10)) (.leaf (2,4,8,8,10)))) (.node 22919 (.leaf (1,1,9,8,10)) (.node 22963 (.leaf (2,4,9,8,10)) (.leaf (1,4,1,9,10)))))))))))) (.node 32564 (.node 28109 (.node 26069 (.node 24470 (.node 23795 (.node 23294 (.node 23174 (.node 23009 (.node 22994 (.leaf (2,4,2,9,10)) (.leaf (2,4,3,9,10))) (.node 23099 (.leaf (2,4,4,9,10)) (.node 23129 (.leaf (2,4,10,9,10)) (.leaf (2,4,1,10,10))))) (.node 23249 (.node 23234 (.leaf (2,4,4,10,10)) (.leaf (2,4,8,10,10))) (.node 23264 (.leaf (2,4,9,10,10)) (.node 23291 (.leaf (2,4,10,10,10)) (.leaf (2,3,1,11,10)))))) (.node 23489 (.node 23384 (.node 23339 (.leaf (2,4,1,11,10)) (.leaf (2,4,4,11,10))) (.node 23414 (.leaf (2,4,7,11,10)) (.node 23488 (.leaf (2,4,9,11,10)) (.leaf (1,4,3,12,10))))) (.node 23525 (.node 23503 (.leaf (2,4,3,12,10)) (.node 23504 (.leaf (1,4,4,12,10)) (.leaf (2,4,4,12,10)))) (.node 23560 (.leaf (2,1,6,12,10)) (.node 23578 (.leaf (1,3,8,12,10)) (.leaf (1,4,9,12,10))))))) (.node 24200 (.node 23999 (.node 23819 (.node 23804 (.leaf (2,1,2,1,11)) (.leaf (2,4,2,1,11))) (.node 23825 (.leaf (2,4,3,1,11)) (.node 23855 (.leaf (2,1,4,1,11)) (.leaf (2,1,6,1,11))))) (.node 24050 (.node 24020 (.leaf (2,4,4,2,11)) (.node 24029 (.leaf (2,1,6,2,11)) (.leaf (2,4,6,2,11)))) (.node 24164 (.leaf (2,1,8,2,11)) (.node 24194 (.leaf (2,4,4,3,11)) (.leaf (2,4,6,3,11)))))) (.node 24299 (.node 24251 (.node 24224 (.leaf (2,1,7,3,11)) (.leaf (2,4,8,3,11))) (.node 24254 (.leaf (2,3,10,3,11)) (.node 24284 (.leaf (2,4,10,3,11)) (.leaf (2,4,1,4,11))))) (.node 24359 (.node 24314 (.leaf (2,4,2,4,11)) (.node 24329 (.leaf (2,4,3,4,11)) (.leaf (2,4,4,4,11)))) (.node 24374 (.leaf (2,4,6,4,11)) (.node 24464 (.leaf (2,4,7,4,11)) (.leaf (2,4,2,5,11)))))))) (.node 25315 (.node 24884 (.node 24569 (.node 24485 (.node 24479 (.leaf (2,1,3,5,11)) (.leaf (2,4,3,5,11))) (.node 24515 (.leaf (2,1,4,5,11)) (.node 24539 (.leaf (2,1,6,5,11)) (.leaf (2,4,7,5,11))))) (.node 24584 (.node 24575 (.leaf (2,4,9,5,11)) (.leaf (2,1,10,5,11))) (.node 24854 (.leaf (2,4,10,5,11)) (.node 24869 (.leaf (2,4,6,7,11)) (.leaf (2,4,7,7,11)))))) (.node 25154 (.node 25079 (.node 24965 (.leaf (2,4,8,7,11)) (.leaf (2,1,3,8,11))) (.node 25114 (.leaf (2,4,10,8,11)) (.node 25124 (.leaf (1,1,2,9,11)) (.leaf (2,4,2,9,11))))) (.node 25244 (.node 25196 (.leaf (2,4,4,9,11)) (.node 25235 (.leaf (2,3,7,9,11)) (.leaf (2,1,10,9,11)))) (.node 25265 (.leaf (2,4,10,9,11)) (.node 25274 (.leaf (2,1,1,10,11)) (.leaf (2,4,1,10,11))))))) (.node 25634 (.node 25460 (.node 25355 (.node 25319 (.leaf (1,3,4,10,11)) (.leaf (2,4,4,10,11))) (.node 25379 (.leaf (2,1,7,10,11)) (.node 25409 (.leaf (2,4,8,10,11)) (.leaf (2,4,10,10,11))))) (.node 25550 (.node 25529 (.leaf (2,1,3,11,11)) (.node 25535 (.leaf (2,4,7,11,11)) (.leaf (2,1,8,11,11)))) (.node 25559 (.leaf (2,1,9,11,11)) (.node 25574 (.leaf (2,4,9,11,11)) (.leaf (2,4,10,11,11)))))) (.node 25930 (.node 25679 (.node 25646 (.leaf (2,4,3,12,11)) (.leaf (2,3,4,12,11))) (.node 25691 (.leaf (2,4,6,12,11)) (.node 25724 (.leaf (2,3,7,12,11)) (.leaf (2,4,9,12,11))))) (.node 25979 (.node 25934 (.leaf (1,3,1,1,12)) (.node 25970 (.leaf (2,4,1,1,12)) (.leaf (2,1,4,1,12)))) (.node 26024 (.leaf (2,4,4,1,12)) (.node 26054 (.leaf (2,4,7,1,12)) (.leaf (2,4,9,1,12))))))))) (.node 27163 (.node 26459 (.node 26294 (.node 26195 (.node 26129 (.node 26099 (.leaf (2,4,10,1,12)) (.leaf (2,4,1,2,12))) (.node 26144 (.leaf (2,4,3,2,12)) (.node 26174 (.leaf (2,4,4,2,12)) (.leaf (2,4,6,2,12))))) (.node 26210 (.node 26204 (.leaf (2,1,8,2,12)) (.leaf (2,4,8,2,12))) (.node 26234 (.leaf (2,1,9,2,12)) (.node 26270 (.leaf (2,4,10,2,12)) (.leaf (2,1,2,3,12)))))) (.node 26369 (.node 26345 (.node 26339 (.leaf (2,4,3,3,12)) (.leaf (2,4,6,3,12))) (.node 26354 (.leaf (2,1,7,3,12)) (.node 26360 (.leaf (2,4,7,3,12)) (.leaf (2,1,8,3,12))))) (.node 26429 (.node 26384 (.leaf (2,4,8,3,12)) (.node 26399 (.leaf (2,4,9,3,12)) (.leaf (2,4,10,3,12)))) (.node 26435 (.leaf (2,4,1,4,12)) (.node 26450 (.leaf (2,1,2,4,12)) (.leaf (2,1,3,4,12))))))) (.node 26696 (.node 26594 (.node 26525 (.node 26474 (.leaf (2,4,3,4,12)) (.leaf (2,4,4,4,12))) (.node 26534 (.leaf (2,1,8,4,12)) (.node 26564 (.leaf (2,4,8,4,12)) (.leaf (2,4,10,4,12))))) (.node 26660 (.node 26609 (.leaf (2,4,1,5,12)) (.node 26624 (.leaf (2,4,2,5,12)) (.leaf (2,4,3,5,12)))) (.node 26669 (.leaf (2,1,6,5,12)) (.node 26684 (.leaf (2,4,6,5,12)) (.leaf (2,4,7,5,12)))))) (.node 26939 (.node 26714 (.node 26699 (.leaf (2,3,8,5,12)) (.leaf (2,4,8,5,12))) (.node 26729 (.leaf (2,4,9,5,12)) (.node 26924 (.leaf (2,4,10,5,12)) (.leaf (2,4,1,7,12))))) (.node 27029 (.node 26954 (.leaf (2,4,2,7,12)) (.node 27014 (.leaf (2,4,3,7,12)) (.leaf (2,4,7,7,12)))) (.node 27058 (.leaf (2,4,8,7,12)) (.node 27059 (.leaf (1,4,10,7,12)) (.leaf (2,4,10,7,12)))))))) (.node 27539 (.node 27374 (.node 27283 (.node 27193 (.node 27164 (.leaf (1,4,6,8,12)) (.leaf (2,4,6,8,12))) (.node 27206 (.leaf (1,4,8,8,12)) (.node 27269 (.leaf (2,3,9,8,12)) (.leaf (2,4,2,9,12))))) (.node 27335 (.node 27284 (.leaf (1,4,3,9,12)) (.node 27320 (.leaf (2,4,3,9,12)) (.leaf (2,1,6,9,12)))) (.node 27350 (.leaf (2,1,7,9,12)) (.node 27359 (.leaf (2,1,8,9,12)) (.leaf (2,4,8,9,12)))))) (.node 27440 (.node 27389 (.node 27380 (.leaf (2,4,9,9,12)) (.leaf (2,1,10,9,12))) (.node 27419 (.leaf (2,4,10,9,12)) (.node 27431 (.leaf (2,4,1,10,12)) (.leaf (2,3,2,10,12))))) (.node 27506 (.node 27454 (.leaf (2,1,3,10,12)) (.node 27494 (.leaf (1,1,4,10,12)) (.leaf (2,4,6,10,12)))) (.node 27509 (.leaf (2,3,7,10,12)) (.node 27524 (.leaf (2,4,7,10,12)) (.leaf (2,4,8,10,12))))))) (.node 27704 (.node 27614 (.node 27590 (.node 27554 (.leaf (2,4,9,10,12)) (.leaf (2,4,10,10,12))) (.node 27599 (.leaf (2,1,2,11,12)) (.node 27605 (.leaf (2,4,2,11,12)) (.leaf (2,1,3,11,12))))) (.node 27659 (.node 27620 (.leaf (2,4,3,11,12)) (.node 27629 (.leaf (2,1,4,11,12)) (.leaf (2,4,4,11,12)))) (.node 27674 (.leaf (2,4,6,11,12)) (.node 27689 (.leaf (2,4,7,11,12)) (.leaf (2,4,8,11,12)))))) (.node 27779 (.node 27719 (.node 27718 (.leaf (2,4,9,11,12)) (.leaf (1,4,10,11,12))) (.node 27740 (.leaf (2,4,10,11,12)) (.node 27761 (.leaf (2,1,1,12,12)) (.leaf (2,3,2,12,12))))) (.node 27884 (.node 27830 (.leaf (2,4,3,12,12)) (.node 27839 (.leaf (2,1,7,12,12)) (.leaf (2,4,7,12,12)))) (.node 28070 (.leaf (2,4,10,12,12)) (.node 28079 (.leaf (2,1,1,1,13)) (.leaf (2,4,1,1,13)))))))))) (.node 30329 (.node 29159 (.node 28649 (.node 28379 (.node 28274 (.node 28124 (.node 28115 (.leaf (2,4,3,1,13)) (.leaf (2,1,4,1,13))) (.node 28199 (.leaf (2,4,4,1,13)) (.node 28265 (.leaf (2,4,9,1,13)) (.leaf (2,1,3,2,13))))) (.node 28310 (.node 28289 (.leaf (2,4,3,2,13)) (.leaf (2,4,4,2,13))) (.node 28319 (.leaf (2,1,6,2,13)) (.node 28348 (.leaf (2,4,6,2,13)) (.leaf (1,4,8,2,13)))))) (.node 28499 (.node 28415 (.node 28409 (.leaf (2,4,10,2,13)) (.leaf (2,4,1,3,13))) (.node 28439 (.leaf (2,1,2,3,13)) (.node 28475 (.leaf (2,4,3,3,13)) (.leaf (2,1,6,3,13))))) (.node 28544 (.node 28514 (.leaf (2,4,7,3,13)) (.node 28529 (.leaf (2,4,8,3,13)) (.leaf (2,4,9,3,13)))) (.node 28589 (.leaf (2,4,10,3,13)) (.node 28604 (.leaf (2,4,2,4,13)) (.leaf (2,4,3,4,13))))))) (.node 28829 (.node 28706 (.node 28664 (.node 28663 (.leaf (2,4,6,4,13)) (.leaf (1,4,7,4,13))) (.node 28685 (.leaf (2,4,7,4,13)) (.node 28694 (.leaf (2,1,9,4,13)) (.leaf (2,4,9,4,13))))) (.node 28784 (.node 28709 (.leaf (2,3,10,4,13)) (.node 28754 (.leaf (2,4,10,4,13)) (.leaf (2,4,2,5,13)))) (.node 28811 (.leaf (2,4,4,5,13)) (.node 28820 (.leaf (2,3,6,5,13)) (.leaf (2,1,7,5,13)))))) (.node 29069 (.node 28856 (.node 28850 (.leaf (2,4,7,5,13)) (.leaf (2,1,9,5,13))) (.node 28859 (.leaf (2,3,9,5,13)) (.node 28874 (.leaf (2,4,9,5,13)) (.leaf (2,4,10,5,13))))) (.node 29105 (.node 29075 (.leaf (2,4,1,7,13)) (.node 29099 (.leaf (2,1,2,7,13)) (.leaf (2,4,3,7,13)))) (.node 29135 (.leaf (2,1,4,7,13)) (.node 29144 (.leaf (2,1,6,7,13)) (.leaf (2,4,6,7,13)))))))) (.node 29645 (.node 29405 (.node 29234 (.node 29189 (.node 29174 (.leaf (2,4,7,7,13)) (.leaf (2,4,8,7,13))) (.node 29195 (.leaf (2,4,9,7,13)) (.node 29204 (.leaf (2,1,10,7,13)) (.leaf (2,4,10,7,13))))) (.node 29264 (.node 29249 (.leaf (2,4,1,8,13)) (.leaf (2,4,2,8,13))) (.node 29279 (.leaf (2,4,3,8,13)) (.node 29354 (.leaf (2,4,4,8,13)) (.leaf (2,4,9,8,13)))))) (.node 29564 (.node 29488 (.node 29479 (.leaf (2,1,2,9,13)) (.leaf (1,1,7,9,13))) (.node 29509 (.leaf (1,4,7,9,13)) (.node 29518 (.leaf (1,1,9,9,13)) (.leaf (1,4,9,9,13))))) (.node 29593 (.node 29579 (.leaf (2,4,1,10,13)) (.node 29584 (.leaf (2,4,2,10,13)) (.leaf (1,1,3,10,13)))) (.node 29600 (.leaf (1,4,3,10,13)) (.node 29609 (.leaf (2,1,4,10,13)) (.leaf (2,4,4,10,13))))))) (.node 29846 (.node 29729 (.node 29654 (.node 29651 (.leaf (2,1,7,10,13)) (.leaf (2,3,7,10,13))) (.node 29684 (.leaf (2,4,7,10,13)) (.node 29699 (.leaf (2,4,9,10,13)) (.leaf (2,4,10,10,13))))) (.node 29819 (.node 29744 (.leaf (2,4,1,11,13)) (.node 29774 (.leaf (2,4,2,11,13)) (.leaf (2,4,4,11,13)))) (.node 29825 (.leaf (2,4,7,11,13)) (.node 29834 (.leaf (2,1,8,11,13)) (.leaf (2,4,8,11,13)))))) (.node 30014 (.node 29894 (.node 29864 (.leaf (2,3,9,11,13)) (.leaf (2,4,10,11,13))) (.node 29900 (.leaf (2,4,1,12,13)) (.node 29939 (.leaf (2,1,2,12,13)) (.leaf (2,4,4,12,13))))) (.node 30269 (.node 30224 (.leaf (2,4,9,12,13)) (.node 30253 (.leaf (2,4,1,1,14)) (.leaf (1,4,3,1,14)))) (.node 30299 (.leaf (2,4,4,1,14)) (.node 30314 (.leaf (2,4,6,1,14)) (.leaf (2,4,7,1,14))))))))) (.node 31295 (.node 30734 (.node 30500 (.node 30395 (.node 30344 (.node 30335 (.leaf (2,4,8,1,14)) (.leaf (2,1,9,1,14))) (.node 30359 (.leaf (2,4,9,1,14)) (.node 30389 (.leaf (2,4,10,1,14)) (.leaf (2,4,1,2,14))))) (.node 30455 (.node 30434 (.leaf (2,1,2,2,14)) (.leaf (2,4,4,2,14))) (.node 30464 (.leaf (2,1,6,2,14)) (.node 30470 (.leaf (2,4,6,2,14)) (.leaf (2,1,7,2,14)))))) (.node 30599 (.node 30524 (.node 30509 (.leaf (2,1,9,2,14)) (.leaf (2,4,9,2,14))) (.node 30554 (.leaf (2,4,10,2,14)) (.node 30583 (.leaf (2,4,1,3,14)) (.leaf (1,4,3,3,14))))) (.node 30689 (.node 30650 (.leaf (2,4,4,3,14)) (.node 30674 (.leaf (2,1,8,3,14)) (.leaf (2,4,9,3,14)))) (.node 30719 (.leaf (2,4,10,3,14)) (.node 30725 (.leaf (2,4,1,4,14)) (.leaf (2,1,2,4,14))))))) (.node 30929 (.node 30794 (.node 30754 (.node 30749 (.leaf (2,4,2,4,14)) (.leaf (2,4,3,4,14))) (.node 30763 (.leaf (1,1,4,4,14)) (.node 30785 (.leaf (1,4,4,4,14)) (.leaf (2,1,6,4,14))))) (.node 30835 (.node 30809 (.leaf (2,4,6,4,14)) (.node 30829 (.leaf (2,4,7,4,14)) (.leaf (1,1,9,4,14)))) (.node 30854 (.leaf (1,3,9,4,14)) (.node 30914 (.leaf (2,4,10,4,14)) (.leaf (2,4,3,5,14)))))) (.node 31001 (.node 30971 (.node 30965 (.leaf (2,4,4,5,14)) (.leaf (2,1,7,5,14))) (.node 30973 (.leaf (2,3,7,5,14)) (.node 30974 (.leaf (1,4,7,5,14)) (.leaf (2,4,7,5,14))))) (.node 31244 (.node 31018 (.leaf (2,3,9,5,14)) (.node 31214 (.leaf (1,4,10,5,14)) (.leaf (2,4,1,7,14)))) (.node 31259 (.leaf (2,4,3,7,14)) (.node 31289 (.leaf (2,4,4,7,14)) (.leaf (2,4,6,7,14)))))))) (.node 31814 (.node 31466 (.node 31349 (.node 31319 (.node 31310 (.leaf (2,1,7,7,14)) (.leaf (2,1,8,7,14))) (.node 31334 (.leaf (2,4,8,7,14)) (.node 31340 (.leaf (2,4,9,7,14)) (.leaf (2,1,10,7,14))))) (.node 31405 (.node 31379 (.leaf (2,4,10,7,14)) (.node 31385 (.leaf (2,4,1,8,14)) (.leaf (2,1,2,8,14)))) (.node 31409 (.leaf (1,3,3,8,14)) (.node 31445 (.leaf (2,4,3,8,14)) (.leaf (2,1,6,8,14)))))) (.node 31586 (.node 31498 (.node 31469 (.leaf (2,3,7,8,14)) (.leaf (2,4,7,8,14))) (.node 31544 (.leaf (1,4,9,8,14)) (.node 31570 (.leaf (2,4,1,9,14)) (.leaf (1,3,3,9,14))))) (.node 31754 (.node 31610 (.leaf (2,3,4,9,14)) (.node 31619 (.leaf (2,1,6,9,14)) (.leaf (2,4,6,9,14)))) (.node 31784 (.leaf (2,4,4,10,14)) (.node 31799 (.leaf (2,4,6,10,14)) (.leaf (2,4,7,10,14))))))) (.node 32129 (.node 31964 (.node 31829 (.node 31819 (.leaf (2,4,8,10,14)) (.leaf (1,1,9,10,14))) (.node 31880 (.leaf (2,4,9,10,14)) (.node 31919 (.leaf (2,1,2,11,14)) (.leaf (2,4,4,11,14))))) (.node 32009 (.node 31991 (.leaf (2,4,7,11,14)) (.node 31994 (.leaf (2,3,9,11,14)) (.leaf (2,4,9,11,14)))) (.node 32039 (.leaf (2,4,10,11,14)) (.node 32074 (.leaf (2,4,1,12,14)) (.leaf (1,1,4,12,14)))))) (.node 32444 (.node 32369 (.node 32165 (.leaf (2,4,7,12,14)) (.leaf (2,1,10,12,14))) (.node 32399 (.leaf (2,4,1,1,15)) (.node 32414 (.leaf (2,4,3,1,15)) (.leaf (2,4,4,1,15))))) (.node 32489 (.node 32450 (.leaf (2,4,6,1,15)) (.node 32474 (.leaf (2,1,7,1,15)) (.leaf (2,4,8,1,15)))) (.node 32504 (.leaf (2,4,9,1,15)) (.node 32534 (.leaf (2,4,10,1,15)) (.leaf (2,4,1,2,15))))))))))) (.node 36779 (.node 34550 (.node 33449 (.node 32939 (.node 32729 (.node 32639 (.node 32609 (.node 32579 (.leaf (2,4,3,2,15)) (.leaf (2,4,4,2,15))) (.node 32615 (.leaf (2,4,6,2,15)) (.node 32620 (.leaf (2,1,7,2,15)) (.leaf (1,3,7,2,15))))) (.node 32654 (.node 32645 (.leaf (2,4,8,2,15)) (.leaf (2,1,9,2,15))) (.node 32669 (.leaf (2,4,9,2,15)) (.node 32699 (.leaf (2,4,10,2,15)) (.leaf (2,4,1,3,15)))))) (.node 32819 (.node 32744 (.node 32735 (.leaf (2,4,3,3,15)) (.leaf (2,1,4,3,15))) (.node 32774 (.leaf (2,4,4,3,15)) (.node 32810 (.leaf (2,4,6,3,15)) (.leaf (2,1,9,3,15))))) (.node 32899 (.node 32834 (.leaf (2,4,9,3,15)) (.node 32864 (.leaf (2,4,10,3,15)) (.leaf (2,4,1,4,15)))) (.node 32909 (.leaf (1,1,4,4,15)) (.node 32929 (.leaf (2,4,4,4,15)) (.leaf (1,1,6,4,15))))))) (.node 33133 (.node 33044 (.node 32984 (.node 32968 (.leaf (2,4,6,4,15)) (.leaf (1,4,8,4,15))) (.node 32999 (.leaf (2,4,9,4,15)) (.node 33029 (.leaf (2,4,10,4,15)) (.leaf (2,4,1,5,15))))) (.node 33104 (.node 33059 (.leaf (2,4,2,5,15)) (.node 33074 (.leaf (2,4,3,5,15)) (.leaf (2,4,4,5,15)))) (.node 33119 (.leaf (2,4,6,5,15)) (.node 33130 (.leaf (2,4,7,5,15)) (.leaf (1,3,8,5,15)))))) (.node 33164 (.node 33148 (.node 33134 (.leaf (1,4,8,5,15)) (.leaf (2,4,8,5,15))) (.node 33149 (.leaf (1,4,9,5,15)) (.node 33155 (.leaf (2,4,9,5,15)) (.leaf (2,1,10,5,15))))) (.node 33380 (.node 33359 (.leaf (2,4,10,5,15)) (.node 33374 (.leaf (2,4,1,7,15)) (.leaf (2,4,2,7,15)))) (.node 33389 (.leaf (2,1,3,7,15)) (.node 33401 (.leaf (2,4,3,7,15)) (.leaf (2,3,4,7,15)))))))) (.node 33824 (.node 33614 (.node 33494 (.node 33464 (.node 33461 (.leaf (2,4,7,7,15)) (.leaf (2,3,8,7,15))) (.node 33479 (.leaf (2,4,8,7,15)) (.node 33491 (.leaf (2,4,9,7,15)) (.leaf (2,3,10,7,15))))) (.node 33554 (.node 33524 (.leaf (2,4,10,7,15)) (.leaf (2,4,1,8,15))) (.node 33560 (.leaf (2,4,3,8,15)) (.node 33596 (.leaf (2,1,4,8,15)) (.leaf (2,3,6,8,15)))))) (.node 33734 (.node 33644 (.node 33643 (.leaf (2,4,7,8,15)) (.leaf (1,4,9,8,15))) (.node 33659 (.leaf (2,4,9,8,15)) (.node 33710 (.leaf (2,4,10,8,15)) (.leaf (2,1,3,9,15))))) (.node 33784 (.node 33764 (.leaf (2,4,4,9,15)) (.node 33775 (.leaf (2,4,6,9,15)) (.leaf (1,3,7,9,15)))) (.node 33794 (.leaf (1,1,8,9,15)) (.node 33815 (.leaf (2,4,8,9,15)) (.leaf (2,1,10,9,15))))))) (.node 34115 (.node 33959 (.node 33884 (.node 33883 (.leaf (2,4,10,9,15)) (.leaf (1,4,3,10,15))) (.node 33890 (.leaf (2,4,3,10,15)) (.node 33941 (.leaf (2,1,4,10,15)) (.leaf (2,3,7,10,15))))) (.node 34064 (.node 34040 (.leaf (2,4,8,10,15)) (.node 34049 (.leaf (2,1,3,11,15)) (.leaf (2,4,3,11,15)))) (.node 34085 (.leaf (2,4,4,11,15)) (.node 34109 (.leaf (2,1,6,11,15)) (.leaf (2,4,7,11,15)))))) (.node 34214 (.node 34139 (.node 34124 (.leaf (2,1,8,11,15)) (.leaf (2,4,8,11,15))) (.node 34154 (.leaf (2,4,9,11,15)) (.node 34184 (.leaf (2,4,10,11,15)) (.leaf (2,4,1,12,15))))) (.node 34316 (.node 34250 (.leaf (2,4,3,12,15)) (.node 34271 (.leaf (2,1,6,12,15)) (.leaf (2,3,7,12,15)))) (.node 34319 (.leaf (2,3,10,12,15)) (.node 34520 (.leaf (2,4,10,12,15)) (.leaf (2,1,2,1,16))))))))) (.node 35594 (.node 34978 (.node 34699 (.node 34619 (.node 34580 (.node 34559 (.leaf (2,1,4,1,16)) (.leaf (2,4,4,1,16))) (.node 34595 (.leaf (2,1,6,1,16)) (.node 34604 (.leaf (2,1,7,1,16)) (.leaf (2,4,7,1,16))))) (.node 34640 (.node 34624 (.leaf (2,4,8,1,16)) (.leaf (1,1,9,1,16))) (.node 34649 (.leaf (2,1,10,1,16)) (.node 34679 (.leaf (2,4,10,1,16)) (.leaf (2,4,1,2,16)))))) (.node 34769 (.node 34709 (.node 34700 (.leaf (1,1,3,2,16)) (.leaf (2,1,3,2,16))) (.node 34715 (.leaf (2,4,3,2,16)) (.node 34754 (.leaf (2,1,4,2,16)) (.leaf (2,4,6,2,16))))) (.node 34934 (.node 34844 (.leaf (2,4,7,2,16)) (.node 34889 (.leaf (2,4,1,3,16)) (.leaf (2,4,4,3,16)))) (.node 34949 (.leaf (2,4,7,3,16)) (.node 34964 (.leaf (2,4,8,3,16)) (.leaf (2,4,9,3,16))))))) (.node 35204 (.node 35105 (.node 35036 (.node 34979 (.leaf (1,4,10,3,16)) (.leaf (2,4,10,3,16))) (.node 35045 (.leaf (2,3,3,4,16)) (.node 35090 (.leaf (2,1,4,4,16)) (.leaf (2,1,7,4,16))))) (.node 35189 (.node 35114 (.leaf (2,1,8,4,16)) (.node 35119 (.leaf (2,4,8,4,16)) (.leaf (1,1,9,4,16)))) (.node 35195 (.leaf (2,4,2,5,16)) (.node 35203 (.leaf (2,1,3,5,16)) (.leaf (1,4,3,5,16)))))) (.node 35308 (.node 35219 (.node 35210 (.leaf (2,4,3,5,16)) (.leaf (2,1,4,5,16))) (.node 35264 (.leaf (2,4,4,5,16)) (.node 35269 (.leaf (2,4,7,5,16)) (.leaf (1,1,8,5,16))))) (.node 35549 (.node 35309 (.leaf (1,4,10,5,16)) (.node 35525 (.leaf (2,4,10,5,16)) (.leaf (2,1,3,7,16)))) (.node 35570 (.leaf (2,4,4,7,16)) (.node 35579 (.leaf (2,1,6,7,16)) (.leaf (2,4,6,7,16)))))))) (.node 35999 (.node 35804 (.node 35669 (.node 35609 (.node 35606 (.leaf (2,4,7,7,16)) (.leaf (2,3,8,7,16))) (.node 35624 (.leaf (2,4,8,7,16)) (.node 35639 (.leaf (2,4,9,7,16)) (.leaf (2,4,10,7,16))))) (.node 35744 (.node 35699 (.leaf (2,4,1,8,16)) (.node 35741 (.leaf (2,4,3,8,16)) (.leaf (2,3,6,8,16)))) (.node 35759 (.leaf (2,4,6,8,16)) (.node 35774 (.leaf (2,4,7,8,16)) (.leaf (2,4,8,8,16)))))) (.node 35906 (.node 35849 (.node 35834 (.leaf (2,4,10,8,16)) (.leaf (2,4,1,9,16))) (.node 35869 (.leaf (2,4,2,9,16)) (.node 35879 (.leaf (1,1,4,9,16)) (.leaf (2,4,4,9,16))))) (.node 35930 (.node 35909 (.leaf (2,3,6,9,16)) (.node 35915 (.leaf (2,4,6,9,16)) (.leaf (2,1,7,9,16)))) (.node 35935 (.leaf (2,1,8,9,16)) (.node 35969 (.leaf (1,3,8,9,16)) (.leaf (2,4,10,9,16))))))) (.node 36359 (.node 36209 (.node 36029 (.node 36020 (.leaf (2,4,1,10,16)) (.leaf (2,1,3,10,16))) (.node 36194 (.leaf (2,4,3,10,16)) (.node 36200 (.leaf (2,4,3,11,16)) (.leaf (2,1,4,11,16))))) (.node 36284 (.node 36254 (.leaf (2,4,4,11,16)) (.node 36269 (.leaf (2,4,7,11,16)) (.leaf (2,4,8,11,16)))) (.node 36343 (.leaf (2,4,9,11,16)) (.node 36349 (.leaf (1,4,2,12,16)) (.leaf (1,1,3,12,16)))))) (.node 36689 (.node 36404 (.node 36374 (.leaf (2,4,3,12,16)) (.leaf (2,4,4,12,16))) (.node 36410 (.leaf (2,4,6,12,16)) (.node 36665 (.leaf (2,1,7,12,16)) (.leaf (2,1,2,1,17))))) (.node 36749 (.node 36704 (.leaf (2,4,3,1,17)) (.node 36731 (.leaf (2,4,4,1,17)) (.leaf (2,3,6,1,17)))) (.node 36764 (.leaf (2,4,7,1,17)) (.node 36770 (.leaf (2,4,8,1,17)) (.leaf (2,1,9,1,17)))))))))) (.node 38879 (.node 37724 (.node 37229 (.node 36959 (.node 36869 (.node 36824 (.node 36794 (.leaf (2,4,9,1,17)) (.leaf (2,4,10,1,17))) (.node 36854 (.leaf (2,4,1,2,17)) (.node 36865 (.leaf (2,4,3,2,17)) (.leaf (1,3,4,2,17))))) (.node 36914 (.node 36899 (.leaf (2,4,4,2,17)) (.leaf (2,4,6,2,17))) (.node 36934 (.leaf (2,4,7,2,17)) (.node 36950 (.leaf (1,1,9,2,17)) (.leaf (2,1,10,2,17)))))) (.node 37094 (.node 37034 (.node 37019 (.leaf (2,4,10,2,17)) (.leaf (2,4,3,3,17))) (.node 37064 (.leaf (2,4,4,3,17)) (.node 37079 (.leaf (2,4,6,3,17)) (.leaf (2,4,7,3,17))))) (.node 37124 (.node 37100 (.leaf (2,4,8,3,17)) (.node 37109 (.leaf (2,1,9,3,17)) (.leaf (2,4,9,3,17)))) (.node 37184 (.leaf (2,4,10,3,17)) (.node 37190 (.leaf (2,4,3,4,17)) (.leaf (2,1,4,4,17))))))) (.node 37394 (.node 37319 (.node 37250 (.node 37244 (.leaf (2,4,6,4,17)) (.leaf (2,4,7,4,17))) (.node 37259 (.leaf (2,1,8,4,17)) (.node 37289 (.leaf (2,4,8,4,17)) (.leaf (2,4,10,4,17))))) (.node 37339 (.node 37333 (.leaf (2,4,1,5,17)) (.node 37334 (.leaf (1,4,2,5,17)) (.leaf (2,4,2,5,17)))) (.node 37349 (.leaf (1,1,3,5,17)) (.node 37364 (.leaf (2,4,3,5,17)) (.leaf (2,4,4,5,17)))))) (.node 37439 (.node 37409 (.node 37400 (.leaf (2,4,6,5,17)) (.leaf (2,1,7,5,17))) (.node 37430 (.leaf (2,4,7,5,17)) (.node 37438 (.leaf (2,1,9,5,17)) (.leaf (1,4,9,5,17))))) (.node 37679 (.node 37649 (.leaf (2,4,9,5,17)) (.node 37655 (.leaf (2,4,1,7,17)) (.leaf (2,1,2,7,17)))) (.node 37694 (.leaf (2,4,3,7,17)) (.node 37720 (.leaf (2,4,4,7,17)) (.leaf (1,3,6,7,17)))))))) (.node 38240 (.node 37985 (.node 37909 (.node 37754 (.node 37730 (.leaf (2,4,6,7,17)) (.leaf (2,1,7,7,17))) (.node 37805 (.leaf (2,4,8,7,17)) (.node 37880 (.leaf (2,1,1,8,17)) (.leaf (2,1,6,8,17))))) (.node 37934 (.node 37916 (.leaf (1,1,8,8,17)) (.leaf (2,3,8,8,17))) (.node 37940 (.leaf (2,4,9,8,17)) (.node 37949 (.leaf (2,1,10,8,17)) (.leaf (2,4,10,8,17)))))) (.node 38054 (.node 38006 (.node 37991 (.leaf (2,1,2,9,17)) (.leaf (2,3,2,9,17))) (.node 38044 (.leaf (2,3,3,9,17)) (.node 38053 (.leaf (1,1,6,9,17)) (.leaf (1,4,6,9,17))))) (.node 38144 (.node 38098 (.leaf (2,4,6,9,17)) (.node 38110 (.leaf (1,4,9,9,17)) (.leaf (1,3,10,9,17)))) (.node 38174 (.leaf (2,4,1,10,17)) (.node 38185 (.leaf (2,4,3,10,17)) (.leaf (1,3,4,10,17))))))) (.node 38549 (.node 38354 (.node 38264 (.node 38249 (.leaf (2,1,8,10,17)) (.leaf (2,4,8,10,17))) (.node 38279 (.leaf (2,4,9,10,17)) (.node 38309 (.leaf (2,4,10,10,17)) (.leaf (2,4,1,11,17))))) (.node 38494 (.node 38435 (.leaf (2,4,4,11,17)) (.node 38474 (.leaf (2,1,10,11,17)) (.leaf (2,4,1,12,17)))) (.node 38504 (.leaf (1,1,3,12,17)) (.node 38540 (.leaf (2,4,3,12,17)) (.leaf (2,1,6,12,17)))))) (.node 38591 (.node 38564 (.node 38555 (.leaf (2,4,6,12,17)) (.leaf (2,1,7,12,17))) (.node 38569 (.leaf (2,4,7,12,17)) (.node 38579 (.leaf (1,1,8,12,17)) (.leaf (2,4,8,12,17))))) (.node 38834 (.node 38795 (.leaf (2,3,9,12,17)) (.node 38804 (.leaf (2,1,1,1,18)) (.leaf (2,4,1,1,18)))) (.node 38849 (.leaf (2,4,3,1,18)) (.node 38878 (.leaf (2,4,4,1,18)) (.leaf (1,4,6,1,18))))))))) (.node 39884 (.node 39334 (.node 39059 (.node 38939 (.node 38894 (.node 38885 (.leaf (2,4,6,1,18)) (.leaf (2,1,7,1,18))) (.node 38909 (.leaf (2,4,7,1,18)) (.node 38924 (.leaf (2,4,8,1,18)) (.leaf (2,4,9,1,18))))) (.node 38999 (.node 38969 (.leaf (2,4,10,1,18)) (.leaf (2,4,1,2,18))) (.node 39014 (.leaf (2,4,3,2,18)) (.node 39044 (.leaf (2,4,4,2,18)) (.leaf (2,4,6,2,18)))))) (.node 39149 (.node 39074 (.node 39065 (.leaf (2,4,7,2,18)) (.leaf (2,1,8,2,18))) (.node 39104 (.leaf (2,4,8,2,18)) (.node 39134 (.leaf (2,4,10,2,18)) (.leaf (2,4,1,3,18))))) (.node 39239 (.node 39164 (.leaf (2,4,2,3,18)) (.node 39179 (.leaf (2,4,3,3,18)) (.leaf (2,4,4,3,18)))) (.node 39254 (.leaf (2,4,8,3,18)) (.node 39269 (.leaf (2,4,9,3,18)) (.leaf (2,4,10,3,18))))))) (.node 39509 (.node 39404 (.node 39386 (.node 39374 (.leaf (1,1,4,4,18)) (.leaf (2,4,6,4,18))) (.node 39389 (.leaf (2,3,7,4,18)) (.node 39395 (.leaf (2,4,7,4,18)) (.leaf (2,1,8,4,18))))) (.node 39479 (.node 39416 (.leaf (2,4,8,4,18)) (.node 39434 (.leaf (2,3,9,4,18)) (.leaf (2,4,10,4,18)))) (.node 39494 (.leaf (2,4,2,5,18)) (.node 39508 (.leaf (2,4,3,5,18)) (.leaf (1,4,4,5,18)))))) (.node 39599 (.node 39539 (.node 39530 (.leaf (2,4,4,5,18)) (.leaf (2,1,6,5,18))) (.node 39554 (.leaf (2,4,6,5,18)) (.node 39584 (.leaf (2,4,7,5,18)) (.leaf (2,4,9,5,18))))) (.node 39824 (.node 39794 (.leaf (2,4,10,5,18)) (.node 39823 (.leaf (2,4,1,7,18)) (.leaf (1,4,3,7,18)))) (.node 39838 (.leaf (2,4,3,7,18)) (.node 39869 (.leaf (1,4,4,7,18)) (.leaf (2,4,6,7,18)))))))) (.node 40289 (.node 40079 (.node 39989 (.node 39914 (.node 39899 (.leaf (2,4,7,7,18)) (.leaf (2,4,8,7,18))) (.node 39929 (.leaf (2,4,9,7,18)) (.node 39980 (.leaf (2,4,10,7,18)) (.leaf (2,1,3,8,18))))) (.node 40034 (.node 39995 (.leaf (2,4,3,8,18)) (.node 40025 (.leaf (2,1,4,8,18)) (.leaf (2,1,6,8,18)))) (.node 40064 (.leaf (2,4,6,8,18)) (.node 40069 (.leaf (2,4,8,8,18)) (.leaf (1,1,9,8,18)))))) (.node 40196 (.node 40139 (.node 40094 (.leaf (2,4,9,8,18)) (.leaf (2,4,10,8,18))) (.node 40160 (.leaf (2,4,2,9,18)) (.node 40169 (.leaf (2,1,4,9,18)) (.leaf (2,4,4,9,18))))) (.node 40228 (.node 40199 (.leaf (2,3,6,9,18)) (.node 40213 (.leaf (2,4,6,9,18)) (.leaf (1,4,7,9,18)))) (.node 40249 (.leaf (1,4,8,9,18)) (.node 40288 (.leaf (1,1,10,9,18)) (.leaf (1,4,1,10,18))))))) (.node 40574 (.node 40469 (.node 40394 (.node 40334 (.leaf (2,4,1,10,18)) (.leaf (2,4,4,10,18))) (.node 40409 (.leaf (2,4,8,10,18)) (.node 40424 (.leaf (2,4,9,10,18)) (.leaf (2,4,10,10,18))))) (.node 40544 (.node 40499 (.leaf (2,4,2,11,18)) (.node 40520 (.leaf (2,4,4,11,18)) (.leaf (2,1,6,11,18)))) (.node 40559 (.leaf (2,4,7,11,18)) (.node 40565 (.leaf (2,4,8,11,18)) (.leaf (2,1,9,11,18)))))) (.node 40661 (.node 40619 (.node 40589 (.leaf (2,4,9,11,18)) (.leaf (2,4,10,11,18))) (.node 40625 (.leaf (2,4,1,12,18)) (.node 40649 (.leaf (2,1,2,12,18)) (.leaf (2,4,3,12,18))))) (.node 40709 (.node 40664 (.leaf (2,3,4,12,18)) (.node 40700 (.leaf (2,4,4,12,18)) (.leaf (2,1,7,12,18)))) (.node 40724 (.leaf (2,4,7,12,18)) (.node 40739 (.leaf (2,4,8,12,18)) (.leaf (2,4,9,12,18)))))))))))))

set_option maxRecDepth 100000 in
private def t1 : Tree :=
  (.node 22970 (.node 10436 (.node 6163 (.node 3943 (.node 3365 (.node 2704 (.node 2593 (.node 2374 (.leaf (2,4,3,1,1)) (.node 2534 (.leaf (1,1,4,1,1)) (.leaf (2,4,3,2,1)))) (.node 2669 (.leaf (1,4,7,2,1)) (.node 2698 (.leaf (2,4,1,3,1)) (.leaf (1,4,3,3,1))))) (.node 2923 (.node 2735 (.leaf (1,1,4,3,1)) (.node 2804 (.leaf (2,1,6,3,1)) (.leaf (2,4,10,3,1)))) (.node 3043 (.node 2929 (.leaf (1,4,7,4,1)) (.leaf (1,1,8,4,1))) (.node 3134 (.leaf (1,4,4,5,1)) (.leaf (2,4,10,5,1)))))) (.node 3629 (.node 3605 (.node 3404 (.leaf (2,1,4,7,1)) (.node 3454 (.leaf (2,4,6,7,1)) (.leaf (1,1,10,7,1)))) (.node 3613 (.leaf (2,1,9,8,1)) (.node 3619 (.leaf (1,4,9,8,1)) (.leaf (1,1,10,8,1))))) (.node 3769 (.node 3655 (.leaf (2,4,10,8,1)) (.node 3724 (.leaf (1,3,1,9,1)) (.leaf (1,1,6,9,1)))) (.node 3890 (.node 3824 (.leaf (1,1,9,9,1)) (.leaf (2,4,1,10,1))) (.node 3898 (.leaf (2,1,6,10,1)) (.leaf (1,4,6,10,1))))))) (.node 4834 (.node 4511 (.node 4244 (.node 4003 (.leaf (1,4,9,10,1)) (.node 4100 (.leaf (1,4,2,11,1)) (.leaf (2,1,9,11,1)))) (.node 4249 (.leaf (2,4,7,12,1)) (.node 4505 (.leaf (1,1,8,12,1)) (.leaf (2,1,3,1,2))))) (.node 4604 (.node 4514 (.leaf (2,3,3,1,2)) (.node 4529 (.leaf (2,4,3,1,2)) (.leaf (2,4,4,1,2)))) (.node 4679 (.node 4610 (.leaf (2,4,9,1,2)) (.leaf (2,1,10,1,2))) (.node 4828 (.leaf (2,4,3,2,2)) (.leaf (1,4,2,3,2)))))) (.node 5249 (.node 5053 (.node 4919 (.leaf (1,1,3,3,2)) (.node 4978 (.leaf (2,4,8,3,2)) (.leaf (1,4,1,4,2)))) (.node 5149 (.node 5144 (.leaf (1,4,6,4,2)) (.leaf (2,4,1,5,2))) (.node 5234 (.leaf (1,1,2,5,2)) (.leaf (2,4,7,5,2))))) (.node 5839 (.node 5609 (.leaf (2,4,8,5,2)) (.node 5765 (.leaf (2,4,10,7,2)) (.leaf (2,1,10,8,2)))) (.node 6014 (.node 5999 (.leaf (1,1,4,9,2)) (.leaf (2,4,3,10,2))) (.node 6100 (.leaf (2,4,4,10,2)) (.leaf (1,3,10,10,2)))))))) (.node 7723 (.node 6764 (.node 6370 (.node 6310 (.node 6179 (.leaf (1,4,3,11,2)) (.node 6289 (.leaf (2,4,4,11,2)) (.leaf (1,1,1,12,2)))) (.node 6328 (.leaf (1,3,2,12,2)) (.node 6329 (.leaf (1,4,3,12,2)) (.leaf (2,4,3,12,2))))) (.node 6629 (.node 6400 (.leaf (1,3,6,12,2)) (.node 6625 (.leaf (1,3,8,12,2)) (.leaf (1,3,1,1,3)))) (.node 6733 (.node 6658 (.leaf (2,4,1,1,3)) (.leaf (1,4,3,1,3))) (.node 6740 (.leaf (1,4,8,1,3)) (.leaf (2,1,9,1,3)))))) (.node 7379 (.node 6911 (.node 6794 (.leaf (2,4,10,1,3)) (.node 6809 (.leaf (2,4,1,2,3)) (.leaf (2,4,2,2,3)))) (.node 7145 (.node 6959 (.leaf (2,3,9,2,3)) (.leaf (2,4,1,3,3))) (.node 7289 (.leaf (2,1,3,4,3)) (.leaf (2,4,1,5,3))))) (.node 7619 (.node 7609 (.leaf (2,4,7,5,3)) (.node 7615 (.leaf (1,1,1,7,3)) (.leaf (1,3,1,7,3)))) (.node 7649 (.node 7639 (.leaf (2,4,1,7,3)) (.leaf (1,1,3,7,3))) (.node 7660 (.leaf (2,4,3,7,3)) (.leaf (1,3,4,7,3))))))) (.node 8489 (.node 7985 (.node 7783 (.node 7744 (.leaf (1,4,8,7,3)) (.node 7774 (.leaf (1,1,10,7,3)) (.leaf (1,1,1,8,3)))) (.node 7814 (.leaf (1,4,1,8,3)) (.node 7888 (.leaf (2,4,3,8,3)) (.leaf (1,4,8,8,3))))) (.node 8195 (.node 8044 (.leaf (2,1,4,9,3)) (.node 8180 (.leaf (1,1,8,9,3)) (.leaf (2,1,6,10,3)))) (.node 8398 (.node 8210 (.leaf (2,1,7,10,3)) (.leaf (2,1,8,10,3))) (.node 8414 (.leaf (1,4,9,11,3)) (.leaf (2,4,10,11,3)))))) (.node 9883 (.node 9341 (.node 9014 (.leaf (2,4,4,12,3)) (.node 9124 (.leaf (2,4,6,2,4)) (.leaf (1,1,3,3,4)))) (.node 9793 (.node 9403 (.leaf (2,3,6,4,4)) (.leaf (1,4,10,4,4))) (.node 9805 (.leaf (1,4,3,7,4)) (.leaf (1,3,4,7,4))))) (.node 10159 (.node 10063 (.leaf (1,4,9,7,4)) (.node 10115 (.leaf (1,4,10,8,4)) (.leaf (2,1,3,9,4)))) (.node 10348 (.node 10279 (.leaf (1,1,6,9,4)) (.leaf (1,1,3,10,4))) (.node 10424 (.leaf (1,4,7,10,4)) (.leaf (2,4,1,11,4))))))))) (.node 16376 (.node 14054 (.node 12614 (.node 11668 (.node 11369 (.node 10631 (.leaf (2,3,2,11,4)) (.node 11330 (.leaf (2,3,4,12,4)) (.leaf (2,1,7,3,5)))) (.node 11449 (.leaf (2,4,9,3,5)) (.node 11546 (.leaf (1,1,4,4,5)) (.leaf (2,3,10,4,5))))) (.node 12373 (.node 12100 (.leaf (1,4,7,5,5)) (.node 12343 (.leaf (1,3,3,8,5)) (.leaf (1,4,8,9,5)))) (.node 12538 (.node 12524 (.leaf (1,4,10,9,5)) (.leaf (2,4,9,10,5))) (.node 12599 (.leaf (1,4,10,10,5)) (.leaf (2,4,3,11,5)))))) (.node 13519 (.node 13085 (.node 12644 (.leaf (2,4,4,11,5)) (.node 13063 (.leaf (2,4,6,11,5)) (.leaf (1,4,1,1,6)))) (.node 13325 (.node 13199 (.leaf (2,1,3,1,6)) (.leaf (2,4,10,1,6))) (.node 13424 (.leaf (2,1,8,2,6)) (.leaf (2,4,3,3,6))))) (.node 13649 (.node 13550 (.leaf (1,1,10,3,6)) (.node 13639 (.leaf (2,1,1,4,6)) (.leaf (1,1,7,4,6)))) (.node 13841 (.node 13835 (.leaf (2,4,7,4,6)) (.leaf (2,1,9,5,6))) (.node 13859 (.leaf (2,3,9,5,6)) (.leaf (2,4,10,5,6))))))) (.node 15404 (.node 14759 (.node 14323 (.node 14188 (.leaf (2,4,1,7,6)) (.node 14263 (.leaf (1,4,10,7,6)) (.leaf (1,4,4,8,6)))) (.node 14404 (.leaf (1,4,8,8,6)) (.node 14591 (.leaf (1,1,3,9,6)) (.leaf (2,3,4,10,6))))) (.node 14894 (.node 14818 (.leaf (2,4,4,11,6)) (.node 14879 (.leaf (1,4,8,11,6)) (.leaf (2,4,1,12,6)))) (.node 14953 (.node 14923 (.leaf (2,4,2,12,6)) (.leaf (1,4,4,12,6))) (.node 15334 (.leaf (1,4,6,12,6)) (.leaf (1,1,10,1,7)))))) (.node 15740 (.node 15569 (.node 15464 (.leaf (2,4,3,2,7)) (.node 15530 (.leaf (2,4,7,2,7)) (.leaf (2,1,1,3,7)))) (.node 15664 (.node 15658 (.leaf (2,4,3,3,7)) (.leaf (1,4,9,3,7))) (.node 15674 (.leaf (1,1,10,3,7)) (.leaf (2,4,10,3,7))))) (.node 16189 (.node 15800 (.leaf (2,1,4,4,7)) (.node 15980 (.leaf (2,1,8,4,7)) (.leaf (2,1,9,5,7)))) (.node 16229 (.node 16199 (.leaf (1,1,1,7,7)) (.leaf (2,4,1,7,7))) (.node 16310 (.leaf (2,4,3,7,7)) (.leaf (2,1,9,7,7)))))))) (.node 18479 (.node 17689 (.node 17144 (.node 16616 (.node 16406 (.leaf (2,3,2,8,7)) (.node 16528 (.leaf (2,3,4,8,7)) (.leaf (1,4,1,9,7)))) (.node 16889 (.leaf (2,3,7,9,7)) (.node 16904 (.leaf (2,4,3,11,7)) (.leaf (2,4,4,11,7))))) (.node 17444 (.node 17354 (.leaf (2,4,9,12,7)) (.node 17429 (.leaf (2,4,1,1,8)) (.leaf (2,4,6,1,8)))) (.node 17485 (.node 17459 (.leaf (2,4,7,1,8)) (.leaf (2,4,8,1,8))) (.node 17564 (.leaf (1,3,10,1,8)) (.leaf (2,4,4,2,8)))))) (.node 17890 (.node 17774 (.node 17725 (.leaf (1,1,2,3,8)) (.node 17728 (.leaf (1,3,4,3,8)) (.leaf (1,4,4,3,8)))) (.node 17789 (.node 17788 (.leaf (2,4,7,3,8)) (.leaf (1,4,8,3,8))) (.node 17815 (.leaf (2,4,8,3,8)) (.leaf (1,3,10,3,8))))) (.node 18104 (.node 18025 (.leaf (1,3,4,4,8)) (.node 18058 (.leaf (1,3,2,5,8)) (.leaf (1,4,4,5,8)))) (.node 18433 (.node 18424 (.leaf (2,4,7,5,8)) (.leaf (1,1,7,7,8))) (.node 18470 (.leaf (1,4,7,7,8)) (.leaf (2,1,10,7,8))))))) (.node 21994 (.node 19091 (.node 18740 (.node 18574 (.leaf (2,4,10,7,8)) (.node 18614 (.leaf (1,1,6,8,8)) (.leaf (2,4,8,8,8)))) (.node 18860 (.leaf (2,1,6,9,8)) (.node 18950 (.leaf (2,1,3,10,8)) (.leaf (2,1,9,10,8))))) (.node 21764 (.node 19183 (.leaf (2,3,7,11,8)) (.node 19271 (.leaf (1,4,2,12,8)) (.leaf (2,3,8,12,8)))) (.node 21854 (.node 21839 (.leaf (2,4,9,1,10)) (.leaf (2,4,3,2,10))) (.node 21929 (.leaf (2,4,4,2,10)) (.leaf (2,4,9,2,10)))))) (.node 22349 (.node 22109 (.node 22079 (.leaf (1,1,3,3,10)) (.node 22105 (.leaf (2,4,8,3,10)) (.leaf (1,3,10,3,10)))) (.node 22264 (.node 22214 (.leaf (2,4,10,3,10)) (.leaf (2,4,6,4,10))) (.node 22346 (.leaf (1,1,10,4,10)) (.leaf (2,3,4,5,10))))) (.node 22634 (.node 22379 (.leaf (2,4,4,5,10)) (.node 22394 (.leaf (2,4,6,5,10)) (.leaf (2,4,7,5,10)))) (.node 22903 (.node 22663 (.leaf (2,4,1,7,10)) (.leaf (1,4,3,7,10))) (.node 22960 (.leaf (1,4,8,8,10)) (.leaf (1,3,1,9,10)))))))))) (.node 33770 (.node 28199 (.node 25309 (.node 24319 (.node 23384 (.node 23285 (.node 23066 (.leaf (2,1,2,9,10)) (.node 23068 (.leaf (2,3,8,9,10)) (.leaf (1,4,8,9,10)))) (.node 23293 (.leaf (2,1,1,11,10)) (.node 23294 (.leaf (1,4,1,11,10)) (.leaf (2,4,1,11,10))))) (.node 23459 (.node 23404 (.leaf (2,4,7,11,10)) (.node 23420 (.leaf (1,1,9,11,10)) (.leaf (2,1,10,11,10)))) (.node 24190 (.node 24119 (.leaf (2,4,1,12,10)) (.leaf (2,4,1,3,11))) (.node 24244 (.leaf (1,3,6,3,11)) (.leaf (1,1,10,3,11)))))) (.node 25040 (.node 24538 (.node 24515 (.leaf (1,1,4,4,11)) (.node 24523 (.leaf (2,1,6,5,11)) (.leaf (1,4,6,5,11)))) (.node 24884 (.node 24800 (.leaf (1,4,7,5,11)) (.leaf (2,1,3,7,11))) (.node 25039 (.leaf (2,4,8,7,11)) (.leaf (1,1,8,8,11))))) (.node 25183 (.node 25048 (.leaf (2,1,8,8,11)) (.node 25049 (.leaf (1,4,8,8,11)) (.leaf (2,4,8,8,11)))) (.node 25289 (.node 25264 (.leaf (1,4,6,9,11)) (.leaf (1,1,1,10,11))) (.node 25294 (.leaf (2,4,2,10,11)) (.leaf (1,1,3,10,11))))))) (.node 26231 (.node 26009 (.node 25633 (.node 25364 (.leaf (1,1,4,10,11)) (.node 25564 (.leaf (2,4,7,10,11)) (.leaf (1,1,10,11,11)))) (.node 25685 (.leaf (1,4,3,12,11)) (.node 25934 (.leaf (2,1,7,12,11)) (.leaf (2,4,1,1,12))))) (.node 26038 (.node 26015 (.leaf (2,4,6,1,12)) (.node 26036 (.leaf (2,1,7,1,12)) (.leaf (2,3,8,1,12)))) (.node 26135 (.node 26069 (.leaf (1,4,8,1,12)) (.leaf (2,4,10,1,12))) (.node 26186 (.leaf (2,1,4,2,12)) (.leaf (2,3,7,2,12)))))) (.node 27194 (.node 26684 (.node 26234 (.leaf (2,3,10,2,12)) (.node 26459 (.leaf (2,4,10,2,12)) (.leaf (2,4,3,4,12)))) (.node 27058 (.node 26695 (.leaf (2,4,7,5,12)) (.leaf (1,3,8,5,12))) (.node 27119 (.leaf (1,4,10,7,12)) (.leaf (2,4,3,8,12))))) (.node 27665 (.node 27553 (.leaf (2,4,8,8,12)) (.node 27650 (.leaf (1,4,10,10,12)) (.leaf (2,1,6,11,12)))) (.node 28109 (.node 27824 (.leaf (2,1,7,11,12)) (.leaf (2,4,6,12,12))) (.node 28169 (.leaf (2,4,3,1,13)) (.leaf (2,4,7,1,13)))))))) (.node 30914 (.node 30005 (.node 28811 (.node 28544 (.node 28274 (.leaf (2,4,9,1,13)) (.node 28496 (.leaf (2,4,3,2,13)) (.leaf (2,3,7,3,13)))) (.node 28573 (.leaf (2,4,10,3,13)) (.node 28760 (.leaf (1,4,1,4,13)) (.leaf (2,1,3,5,13))))) (.node 29503 (.node 29159 (.leaf (2,3,6,5,13)) (.node 29426 (.leaf (2,4,7,7,13)) (.leaf (2,3,3,9,13)))) (.node 29684 (.node 29510 (.leaf (1,4,8,9,13)) (.leaf (2,1,9,9,13))) (.node 29795 (.leaf (2,4,9,10,13)) (.leaf (2,1,6,11,13)))))) (.node 30479 (.node 30359 (.node 30268 (.leaf (2,1,9,12,13)) (.node 30344 (.leaf (1,4,4,1,14)) (.leaf (2,4,9,1,14)))) (.node 30419 (.node 30415 (.leaf (2,4,10,1,14)) (.leaf (1,3,3,2,14))) (.node 30470 (.leaf (2,4,3,2,14)) (.leaf (2,1,7,2,14))))) (.node 30553 (.node 30490 (.leaf (2,4,7,2,14)) (.node 30494 (.leaf (1,3,8,2,14)) (.leaf (2,4,8,2,14)))) (.node 30626 (.node 30574 (.leaf (1,4,1,3,14)) (.leaf (1,1,3,3,14))) (.node 30830 (.leaf (2,3,6,3,14)) (.leaf (2,1,9,4,14))))))) (.node 32435 (.node 31318 (.node 31225 (.node 30989 (.leaf (2,4,3,5,14)) (.node 31214 (.leaf (2,4,8,5,14)) (.leaf (2,4,1,7,14)))) (.node 31259 (.leaf (1,3,2,7,14)) (.node 31304 (.leaf (2,4,4,7,14)) (.leaf (2,4,7,7,14))))) (.node 31484 (.node 31384 (.leaf (1,4,8,7,14)) (.node 31474 (.leaf (1,1,2,8,14)) (.leaf (1,1,8,8,14)))) (.node 32051 (.node 31784 (.leaf (2,4,8,8,14)) (.leaf (2,4,6,10,14))) (.node 32384 (.leaf (2,3,2,12,14)) (.leaf (2,4,2,1,15)))))) (.node 33074 (.node 32564 (.node 32504 (.leaf (2,1,6,1,15)) (.node 32525 (.leaf (2,4,10,1,15)) (.leaf (2,1,1,2,15)))) (.node 32803 (.node 32638 (.leaf (2,4,3,2,15)) (.leaf (1,4,8,2,15))) (.node 33058 (.leaf (1,4,8,3,15)) (.leaf (1,4,3,5,15))))) (.node 33494 (.node 33380 (.leaf (2,4,4,5,15)) (.node 33485 (.leaf (2,1,3,7,15)) (.leaf (2,1,10,7,15)))) (.node 33598 (.node 33524 (.leaf (2,4,10,7,15)) (.leaf (2,4,1,8,15))) (.node 33761 (.leaf (1,4,6,8,15)) (.leaf (2,3,6,9,15))))))))) (.node 38354 (.node 35734 (.node 34679 (.node 34189 (.node 33974 (.node 33854 (.leaf (2,1,7,9,15)) (.node 33874 (.leaf (2,4,1,10,15)) (.leaf (1,1,3,10,15)))) (.node 34108 (.leaf (2,4,9,10,15)) (.node 34121 (.leaf (1,4,7,11,15)) (.leaf (2,3,8,11,15))))) (.node 34544 (.node 34289 (.leaf (1,1,2,12,15)) (.node 34526 (.leaf (2,4,8,12,15)) (.leaf (2,3,2,1,16)))) (.node 34610 (.node 34588 (.leaf (2,4,3,1,16)) (.leaf (1,4,6,1,16))) (.node 34631 (.leaf (2,1,8,1,16)) (.leaf (2,3,9,1,16)))))) (.node 35504 (.node 34888 (.node 34799 (.leaf (2,4,1,2,16)) (.node 34874 (.leaf (2,4,9,2,16)) (.leaf (2,4,3,3,16)))) (.node 35020 (.node 34934 (.leaf (1,4,4,3,16)) (.leaf (2,4,7,3,16))) (.node 35195 (.leaf (1,3,2,4,16)) (.leaf (2,1,3,5,16))))) (.node 35578 (.node 35524 (.leaf (2,4,1,7,16)) (.node 35534 (.leaf (1,1,3,7,16)) (.leaf (2,4,3,7,16)))) (.node 35624 (.node 35606 (.leaf (1,4,6,7,16)) (.leaf (2,3,8,7,16))) (.node 35690 (.leaf (2,4,9,7,16)) (.leaf (2,1,3,8,16))))))) (.node 37034 (.node 36364 (.node 36119 (.node 35849 (.leaf (1,1,6,8,16)) (.node 35921 (.leaf (2,4,2,9,16)) (.leaf (2,3,7,9,16)))) (.node 36259 (.leaf (2,4,9,10,16)) (.node 36269 (.leaf (1,1,8,11,16)) (.leaf (2,4,8,11,16))))) (.node 36689 (.node 36395 (.leaf (1,1,4,12,16)) (.node 36659 (.leaf (2,1,6,12,16)) (.leaf (2,4,1,1,17)))) (.node 36989 (.node 36775 (.leaf (2,4,3,1,17)) (.leaf (1,3,9,1,17))) (.node 37004 (.leaf (2,4,1,3,17)) (.leaf (2,4,2,3,17)))))) (.node 37439 (.node 37175 (.node 37064 (.leaf (2,4,4,3,17)) (.node 37100 (.leaf (2,4,6,3,17)) (.leaf (2,1,9,3,17)))) (.node 37229 (.node 37183 (.leaf (2,1,3,4,17)) (.leaf (1,4,3,4,17))) (.node 37324 (.leaf (2,4,6,4,17)) (.leaf (1,1,2,5,17))))) (.node 37901 (.node 37639 (.leaf (2,4,9,5,17)) (.node 37694 (.leaf (1,1,1,7,17)) (.leaf (2,4,4,7,17)))) (.node 38104 (.node 37939 (.leaf (2,3,7,8,17)) (.leaf (1,1,10,8,17))) (.node 38269 (.leaf (1,1,10,9,17)) (.leaf (1,1,10,10,17)))))))) (.node 39584 (.node 39164 (.node 38938 (.node 38804 (.node 38434 (.leaf (2,4,4,11,17)) (.node 38800 (.leaf (1,1,10,11,17)) (.leaf (1,3,1,1,18)))) (.node 38894 (.leaf (2,4,1,1,18)) (.node 38924 (.leaf (2,4,7,1,18)) (.leaf (2,4,9,1,18))))) (.node 39059 (.node 38999 (.leaf (1,4,10,1,18)) (.node 39014 (.leaf (2,4,3,2,18)) (.leaf (2,4,4,2,18)))) (.node 39125 (.node 39074 (.leaf (2,4,7,2,18)) (.leaf (2,4,8,2,18))) (.node 39134 (.leaf (2,1,1,3,18)) (.leaf (2,4,1,3,18)))))) (.node 39464 (.node 39314 (.node 39179 (.leaf (2,4,3,3,18)) (.node 39239 (.leaf (2,4,4,3,18)) (.leaf (2,4,8,3,18)))) (.node 39370 (.node 39344 (.leaf (2,4,2,4,18)) (.leaf (2,4,4,4,18))) (.node 39374 (.leaf (1,3,6,4,18)) (.leaf (2,4,6,4,18))))) (.node 39509 (.node 39493 (.leaf (2,4,1,5,18)) (.node 39499 (.leaf (1,4,3,5,18)) (.leaf (1,1,4,5,18)))) (.node 39539 (.node 39530 (.leaf (2,4,4,5,18)) (.leaf (2,1,6,5,18))) (.node 39554 (.leaf (2,4,6,5,18)) (.leaf (2,4,7,5,18))))))) (.node 40379 (.node 40004 (.node 39824 (.node 39794 (.leaf (2,4,9,5,18)) (.node 39821 (.leaf (2,4,1,7,18)) (.leaf (2,3,3,7,18)))) (.node 39884 (.leaf (2,4,3,7,18)) (.node 39914 (.leaf (2,4,7,7,18)) (.leaf (2,4,9,7,18))))) (.node 40064 (.node 40034 (.leaf (2,4,4,8,18)) (.node 40049 (.leaf (2,4,6,8,18)) (.leaf (2,4,7,8,18)))) (.node 40294 (.node 40090 (.leaf (2,4,8,8,18)) (.leaf (1,3,10,8,18))) (.node 40319 (.leaf (1,1,2,10,18)) (.leaf (2,4,3,10,18)))))) (.node 40468 (.node 40409 (.node 40391 (.leaf (2,4,7,10,18)) (.node 40394 (.leaf (2,3,8,10,18)) (.leaf (2,4,8,10,18)))) (.node 40454 (.node 40420 (.leaf (2,4,9,10,18)) (.leaf (1,3,10,10,18))) (.node 40466 (.leaf (2,4,1,11,18)) (.leaf (2,3,2,11,18))))) (.node 40499 (.node 40469 (.leaf (1,4,2,11,18)) (.node 40484 (.leaf (2,4,2,11,18)) (.leaf (2,4,3,11,18)))) (.node 40574 (.node 40565 (.leaf (2,4,4,11,18)) (.leaf (2,1,9,11,18))) (.node 40690 (.leaf (2,4,9,11,18)) (.leaf (1,3,6,12,18)))))))))))

set_option maxRecDepth 100000 in
private def t2 : Tree :=
  (.node 25610 (.node 14260 (.node 8345 (.node 4496 (.node 2675 (.node 2600 (.node 2504 (.leaf (2,1,3,1,1)) (.leaf (2,4,1,2,1))) (.node 2630 (.leaf (2,1,8,2,1)) (.leaf (2,1,10,2,1)))) (.node 3905 (.node 3520 (.leaf (2,1,2,3,1)) (.leaf (1,3,3,8,1))) (.node 4010 (.leaf (2,1,7,10,1)) (.leaf (2,1,3,11,1))))) (.node 7319 (.node 5921 (.node 5230 (.leaf (2,3,2,1,2)) (.leaf (1,3,7,5,2))) (.node 6890 (.leaf (2,3,9,9,2)) (.leaf (2,1,8,2,3)))) (.node 7685 (.node 7421 (.leaf (2,4,3,5,3)) (.leaf (2,3,10,5,3))) (.node 7826 (.leaf (2,1,6,7,3)) (.node 8155 (.leaf (2,3,4,8,3)) (.leaf (1,3,4,10,3))))))) (.node 11080 (.node 10210 (.node 10001 (.node 9830 (.leaf (2,1,6,11,3)) (.leaf (2,1,6,7,4))) (.node 10181 (.leaf (2,3,6,8,4)) (.leaf (2,3,7,9,4)))) (.node 10964 (.node 10360 (.leaf (1,3,9,9,4)) (.leaf (1,3,8,10,4))) (.node 11000 (.leaf (2,4,4,1,5)) (.leaf (2,1,7,1,5))))) (.node 13430 (.node 12650 (.node 11570 (.leaf (1,3,1,2,5)) (.leaf (2,1,1,5,5))) (.node 13064 (.leaf (2,1,7,11,5)) (.leaf (2,4,1,1,6)))) (.node 13664 (.node 13498 (.leaf (2,1,4,3,6)) (.leaf (1,4,8,3,6))) (.node 14165 (.leaf (2,4,8,4,6)) (.node 14240 (.leaf (2,1,9,7,6)) (.leaf (2,1,3,8,6)))))))) (.node 18434 (.node 16925 (.node 15374 (.node 14594 (.node 14291 (.leaf (1,3,4,8,6)) (.leaf (2,3,6,8,6))) (.node 14639 (.leaf (2,4,4,10,6)) (.leaf (2,4,7,10,6)))) (.node 15620 (.node 15386 (.leaf (2,4,1,2,7)) (.leaf (2,3,2,2,7))) (.node 15941 (.leaf (2,1,7,3,7)) (.leaf (2,3,6,5,7))))) (.node 17540 (.node 17020 (.node 16949 (.leaf (2,1,6,11,7)) (.leaf (2,4,7,11,7))) (.node 17150 (.leaf (1,3,1,12,7)) (.leaf (2,1,10,12,7)))) (.node 17840 (.node 17786 (.leaf (2,1,3,2,8)) (.leaf (2,3,8,3,8))) (.node 17954 (.leaf (2,1,1,4,8)) (.node 17969 (.leaf (2,4,8,4,8)) (.leaf (2,4,9,4,8))))))) (.node 23204 (.node 21896 (.node 19070 (.node 18620 (.leaf (2,4,7,7,8)) (.leaf (2,1,9,8,8))) (.node 21821 (.leaf (2,1,6,11,8)) (.leaf (2,3,2,2,10)))) (.node 22175 (.node 21995 (.leaf (2,3,7,2,10)) (.leaf (2,1,3,3,10))) (.node 22675 (.leaf (2,1,4,4,10)) (.node 22721 (.leaf (1,3,4,7,10)) (.leaf (2,3,7,7,10)))))) (.node 24550 (.node 24305 (.node 24161 (.leaf (2,4,6,10,10)) (.leaf (2,3,4,3,11))) (.node 24515 (.leaf (2,1,3,4,11)) (.leaf (2,1,6,5,11)))) (.node 25316 (.node 25175 (.leaf (1,3,8,5,11)) (.leaf (2,1,6,9,11))) (.node 25370 (.leaf (2,3,4,10,11)) (.node 25466 (.leaf (2,1,8,10,11)) (.leaf (2,3,3,11,11))))))))) (.node 33020 (.node 29308 (.node 27614 (.node 27209 (.node 26545 (.node 26294 (.leaf (2,1,2,12,11)) (.leaf (2,4,3,3,12))) (.node 27116 (.leaf (1,3,9,4,12)) (.leaf (2,3,3,8,12)))) (.node 27596 (.node 27515 (.leaf (2,4,9,8,12)) (.leaf (2,1,8,10,12))) (.node 27611 (.leaf (2,3,2,11,12)) (.leaf (2,3,3,11,12))))) (.node 28439 (.node 27785 (.node 27674 (.leaf (2,4,3,11,12)) (.leaf (2,4,7,11,12))) (.node 28190 (.leaf (2,1,4,12,12)) (.leaf (2,1,9,1,13)))) (.node 28775 (.node 28661 (.leaf (2,4,3,3,13)) (.leaf (2,3,7,4,13))) (.node 29186 (.leaf (2,1,4,5,13)) (.node 29279 (.leaf (2,3,9,7,13)) (.leaf (2,4,4,8,13))))))) (.node 31481 (.node 30575 (.node 29989 (.node 29354 (.leaf (1,4,6,8,13)) (.leaf (2,4,9,8,13))) (.node 30490 (.leaf (1,1,8,12,13)) (.leaf (1,3,8,2,14)))) (.node 31235 (.node 30790 (.leaf (2,1,3,3,14)) (.leaf (1,3,6,4,14))) (.node 31280 (.leaf (2,1,3,7,14)) (.leaf (2,1,6,7,14))))) (.node 32120 (.node 31721 (.node 31715 (.leaf (2,3,8,8,14)) (.leaf (2,1,2,10,14))) (.node 31979 (.leaf (2,3,2,10,14)) (.leaf (2,4,8,11,14)))) (.node 32381 (.node 32369 (.leaf (2,1,7,12,14)) (.leaf (2,4,1,1,15))) (.node 32440 (.leaf (2,3,2,1,15)) (.node 32540 (.leaf (1,3,6,1,15)) (.leaf (2,1,2,2,15)))))))) (.node 36230 (.node 33866 (.node 33095 (.node 33040 (.node 33029 (.leaf (2,1,1,5,15)) (.leaf (2,4,1,5,15))) (.node 33059 (.leaf (1,3,2,5,15)) (.leaf (2,4,3,5,15)))) (.node 33845 (.node 33110 (.leaf (2,1,6,5,15)) (.leaf (2,1,7,5,15))) (.node 33850 (.leaf (2,1,1,10,15)) (.leaf (1,3,1,10,15))))) (.node 34556 (.node 34316 (.node 33899 (.leaf (2,3,2,10,15)) (.leaf (2,4,4,10,15))) (.node 34540 (.leaf (2,3,10,12,15)) (.leaf (1,3,3,1,16)))) (.node 36005 (.node 35294 (.leaf (2,3,4,1,16)) (.leaf (2,4,9,5,16))) (.node 36041 (.leaf (2,1,2,10,16)) (.node 36110 (.leaf (2,3,4,10,16)) (.leaf (2,1,9,10,16))))))) (.node 38390 (.node 37256 (.node 36890 (.node 36869 (.leaf (2,1,6,11,16)) (.leaf (2,4,4,2,17))) (.node 37180 (.leaf (2,1,6,2,17)) (.leaf (1,3,3,4,17)))) (.node 38054 (.node 37406 (.leaf (2,3,8,4,17)) (.leaf (2,3,7,5,17))) (.node 38084 (.leaf (2,4,6,9,17)) (.node 38170 (.leaf (2,4,8,9,17)) (.leaf (1,3,3,10,17)))))) (.node 39875 (.node 39011 (.node 38485 (.leaf (2,1,7,11,17)) (.leaf (1,3,2,12,17))) (.node 39049 (.leaf (2,3,4,2,18)) (.leaf (1,1,7,2,18)))) (.node 40370 (.node 40001 (.leaf (2,1,7,7,18)) (.leaf (2,3,4,8,18))) (.node 40661 (.leaf (2,1,7,10,18)) (.node 40700 (.leaf (2,3,4,12,18)) (.leaf (2,1,7,12,18))))))))))

set_option maxRecDepth 100000 in
private def t3 : Tree :=
  (.node 22009 (.node 11315 (.node 6704 (.node 4154 (.node 3104 (.node 2669 (.node 2594 (.node 2474 (.node 2464 (.leaf (2,4,7,1,1)) (.leaf (1,1,10,1,1))) (.node 2534 (.leaf (2,4,10,1,1)) (.node 2576 (.leaf (2,4,3,2,1)) (.leaf (2,3,6,2,1))))) (.node 2615 (.node 2609 (.leaf (2,4,7,2,1)) (.leaf (2,4,8,2,1))) (.node 2624 (.leaf (2,1,9,2,1)) (.node 2638 (.leaf (2,4,9,2,1)) (.leaf (1,4,10,2,1)))))) (.node 2921 (.node 2704 (.node 2698 (.leaf (2,4,1,3,1)) (.leaf (1,4,3,3,1))) (.node 2705 (.leaf (1,1,4,3,1)) (.node 2773 (.leaf (2,1,4,3,1)) (.leaf (1,4,8,3,1))))) (.node 2951 (.node 2929 (.leaf (2,3,7,4,1)) (.leaf (1,1,8,4,1))) (.node 3074 (.leaf (2,3,9,4,1)) (.node 3089 (.leaf (2,4,6,5,1)) (.leaf (2,4,7,5,1))))))) (.node 3614 (.node 3431 (.node 3329 (.node 3134 (.leaf (2,4,8,5,1)) (.leaf (2,4,10,5,1))) (.node 3334 (.leaf (2,4,1,7,1)) (.node 3343 (.leaf (1,1,2,7,1)) (.leaf (1,4,2,7,1))))) (.node 3494 (.node 3434 (.leaf (2,3,8,7,1)) (.leaf (2,4,8,7,1))) (.node 3500 (.leaf (2,4,1,8,1)) (.node 3568 (.leaf (2,1,2,8,1)) (.leaf (1,4,6,8,1)))))) (.node 3824 (.node 3673 (.node 3656 (.leaf (2,4,9,8,1)) (.leaf (2,3,1,9,1))) (.node 3703 (.leaf (1,4,2,9,1)) (.node 3820 (.leaf (1,4,4,9,1)) (.leaf (1,3,1,10,1))))) (.node 3895 (.node 3844 (.leaf (2,4,1,10,1)) (.leaf (1,1,3,10,1))) (.node 4019 (.leaf (1,3,6,10,1)) (.node 4034 (.leaf (2,4,3,11,1)) (.leaf (2,4,4,11,1)))))))) (.node 5278 (.node 4828 (.node 4649 (.node 4514 (.node 4289 (.leaf (2,4,1,12,1)) (.leaf (2,4,10,12,1))) (.node 4519 (.leaf (2,4,3,1,2)) (.node 4618 (.leaf (1,1,4,1,2)) (.leaf (1,4,10,1,2))))) (.node 4694 (.node 4670 (.leaf (2,4,1,2,2)) (.leaf (2,1,3,2,2))) (.node 4739 (.leaf (2,4,4,2,2)) (.node 4814 (.leaf (2,4,7,2,2)) (.leaf (2,4,1,3,2)))))) (.node 4934 (.node 4889 (.node 4835 (.leaf (1,4,2,3,2)) (.leaf (2,1,3,3,2))) (.node 4915 (.leaf (2,4,6,3,2)) (.node 4919 (.leaf (1,3,8,3,2)) (.leaf (2,4,8,3,2))))) (.node 5069 (.node 4990 (.leaf (2,4,9,3,2)) (.leaf (1,3,2,4,2))) (.node 5149 (.leaf (2,4,7,4,2)) (.node 5225 (.leaf (1,1,2,5,2)) (.leaf (2,1,7,5,2))))))) (.node 6073 (.node 5711 (.node 5594 (.node 5548 (.leaf (1,4,10,5,2)) (.leaf (1,4,6,7,2))) (.node 5609 (.leaf (2,4,9,7,2)) (.node 5654 (.leaf (2,4,10,7,2)) (.leaf (2,4,2,8,2))))) (.node 5764 (.node 5744 (.leaf (2,3,6,8,2)) (.leaf (2,4,8,8,2))) (.node 5774 (.leaf (1,1,10,8,2)) (.node 6004 (.leaf (2,4,10,8,2)) (.leaf (1,1,4,10,2)))))) (.node 6370 (.node 6131 (.node 6079 (.leaf (1,4,8,10,2)) (.leaf (1,1,9,10,2))) (.node 6239 (.leaf (2,3,1,11,2)) (.node 6344 (.leaf (2,4,8,11,2)) (.leaf (2,4,4,12,2))))) (.node 6620 (.node 6409 (.leaf (1,3,6,12,2)) (.node 6418 (.leaf (1,1,9,12,2)) (.leaf (1,4,9,12,2)))) (.node 6643 (.leaf (2,1,1,1,3)) (.node 6650 (.leaf (1,4,2,1,3)) (.leaf (2,1,3,1,3))))))))) (.node 8474 (.node 7379 (.node 7063 (.node 6830 (.node 6730 (.node 6719 (.leaf (2,4,6,1,3)) (.leaf (2,4,7,1,3))) (.node 6734 (.leaf (1,3,8,1,3)) (.node 6824 (.leaf (2,4,8,1,3)) (.leaf (2,4,3,2,3))))) (.node 6920 (.node 6869 (.leaf (2,1,4,2,3)) (.leaf (2,4,6,2,3))) (.node 6956 (.leaf (2,1,10,2,3)) (.node 7024 (.leaf (2,3,1,3,3)) (.leaf (1,1,6,3,3)))))) (.node 7229 (.node 7094 (.node 7078 (.leaf (1,4,8,3,3)) (.leaf (1,4,9,3,3))) (.node 7124 (.leaf (2,4,10,3,3)) (.node 7154 (.leaf (2,4,1,4,3)) (.leaf (2,4,3,4,3))))) (.node 7289 (.node 7243 (.leaf (2,4,8,4,3)) (.leaf (1,4,9,4,3))) (.node 7330 (.leaf (2,4,1,5,3)) (.node 7334 (.leaf (1,3,4,5,3)) (.leaf (2,4,4,5,3))))))) (.node 8134 (.node 7660 (.node 7394 (.node 7391 (.leaf (2,4,7,5,3)) (.leaf (2,3,8,5,3))) (.node 7619 (.leaf (2,4,8,5,3)) (.node 7649 (.leaf (2,4,1,7,3)) (.leaf (2,4,3,7,3))))) (.node 7918 (.node 7814 (.leaf (1,3,4,7,3)) (.leaf (2,4,3,8,3))) (.node 8053 (.leaf (1,4,10,8,3)) (.node 8119 (.leaf (1,4,8,9,3)) (.leaf (1,1,2,10,3)))))) (.node 8234 (.node 8204 (.node 8179 (.leaf (1,1,3,10,3)) (.leaf (1,1,6,10,3))) (.node 8209 (.leaf (2,4,7,10,3)) (.node 8233 (.leaf (1,1,8,10,3)) (.leaf (1,4,9,10,3))))) (.node 8354 (.node 8294 (.leaf (2,4,9,10,3)) (.node 8324 (.leaf (2,4,2,11,3)) (.leaf (2,4,4,11,3)))) (.node 8398 (.leaf (2,4,6,11,3)) (.node 8414 (.leaf (1,4,9,11,3)) (.leaf (2,4,10,11,3)))))))) (.node 10196 (.node 9769 (.node 9200 (.node 8869 (.node 8579 (.leaf (2,4,3,12,3)) (.leaf (2,4,10,12,3))) (.node 9109 (.leaf (1,1,8,1,4)) (.node 9178 (.leaf (1,1,2,3,4)) (.leaf (1,4,6,3,4))))) (.node 9259 (.node 9214 (.leaf (2,1,8,3,4)) (.leaf (1,1,9,3,4))) (.node 9365 (.leaf (1,1,1,4,4)) (.node 9424 (.leaf (2,1,8,4,4)) (.leaf (1,1,1,5,4)))))) (.node 10120 (.node 9793 (.node 9785 (.leaf (1,1,2,7,4)) (.leaf (2,1,3,7,4))) (.node 10016 (.leaf (1,4,3,7,4)) (.node 10063 (.leaf (2,3,7,8,4)) (.leaf (1,4,10,8,4))))) (.node 10130 (.node 10129 (.leaf (1,3,3,9,4)) (.leaf (1,1,4,9,4))) (.node 10135 (.leaf (2,1,4,9,4)) (.node 10190 (.leaf (1,3,4,9,4)) (.leaf (2,1,8,9,4))))))) (.node 10700 (.node 10438 (.node 10348 (.node 10198 (.leaf (2,3,8,9,4)) (.leaf (1,4,8,9,4))) (.node 10349 (.leaf (1,4,7,10,4)) (.node 10364 (.leaf (2,4,7,10,4)) (.leaf (2,4,8,10,4))))) (.node 10526 (.node 10439 (.leaf (1,4,2,11,4)) (.leaf (2,4,2,11,4))) (.node 10580 (.leaf (2,3,8,11,4)) (.node 10588 (.leaf (2,1,1,12,4)) (.leaf (1,4,1,12,4)))))) (.node 11023 (.node 10909 (.node 10714 (.leaf (2,1,9,12,4)) (.leaf (1,1,10,12,4))) (.node 10934 (.leaf (1,1,1,1,5)) (.node 11021 (.leaf (2,4,2,1,5)) (.leaf (2,3,8,1,5))))) (.node 11210 (.node 11054 (.leaf (1,4,8,1,5)) (.node 11189 (.leaf (2,4,10,1,5)) (.leaf (2,4,8,2,5)))) (.node 11219 (.leaf (2,1,10,2,5)) (.node 11239 (.leaf (2,4,10,2,5)) (.leaf (1,1,1,3,5)))))))))) (.node 15658 (.node 13624 (.node 12394 (.node 11699 (.node 11458 (.node 11345 (.node 11344 (.leaf (2,1,6,3,5)) (.leaf (1,1,8,3,5))) (.node 11374 (.leaf (2,1,8,3,5)) (.node 11383 (.leaf (1,1,10,3,5)) (.leaf (1,4,10,3,5))))) (.node 11579 (.node 11489 (.leaf (1,4,4,4,5)) (.leaf (2,4,6,4,5))) (.node 11609 (.leaf (2,4,1,5,5)) (.node 11624 (.leaf (2,4,3,5,5)) (.leaf (2,4,4,5,5)))))) (.node 11984 (.node 11924 (.node 11923 (.leaf (2,4,9,5,5)) (.leaf (1,4,2,7,5))) (.node 11939 (.leaf (2,4,2,7,5)) (.node 11950 (.leaf (2,4,3,7,5)) (.leaf (1,3,4,7,5))))) (.node 12014 (.node 11996 (.leaf (2,4,6,7,5)) (.leaf (2,3,7,7,5))) (.node 12154 (.leaf (2,4,8,7,5)) (.node 12238 (.leaf (1,1,7,8,5)) (.leaf (1,4,1,9,5))))))) (.node 13168 (.node 13063 (.node 12778 (.node 12479 (.leaf (1,1,1,10,5)) (.leaf (2,4,6,10,5))) (.node 12854 (.leaf (1,4,4,12,5)) (.node 13060 (.leaf (2,4,9,12,5)) (.leaf (1,3,1,1,6))))) (.node 13094 (.node 13064 (.leaf (1,4,1,1,6)) (.leaf (2,4,1,1,6))) (.node 13144 (.leaf (2,4,3,1,6)) (.node 13154 (.leaf (1,1,7,1,6)) (.leaf (2,4,7,1,6)))))) (.node 13385 (.node 13199 (.node 13184 (.leaf (1,4,8,1,6)) (.leaf (2,4,9,1,6))) (.node 13259 (.leaf (2,4,10,1,6)) (.node 13334 (.leaf (2,4,3,2,6)) (.leaf (2,4,8,2,6))))) (.node 13484 (.node 13394 (.leaf (2,1,1,3,6)) (.leaf (2,4,1,3,6))) (.node 13549 (.leaf (2,4,7,3,6)) (.node 13574 (.leaf (1,1,1,4,6)) (.leaf (2,4,2,4,6)))))))) (.node 14669 (.node 14159 (.node 13754 (.node 13693 (.node 13634 (.leaf (1,1,6,4,6)) (.leaf (2,4,6,4,6))) (.node 13730 (.leaf (1,4,10,4,6)) (.node 13744 (.leaf (2,1,2,5,6)) (.leaf (1,1,3,5,6))))) (.node 14054 (.node 14050 (.leaf (2,4,3,5,6)) (.leaf (1,3,1,7,6))) (.node 14119 (.leaf (2,4,1,7,6)) (.node 14144 (.leaf (1,1,6,7,6)) (.leaf (2,4,7,7,6)))))) (.node 14488 (.node 14249 (.node 14189 (.leaf (2,4,8,7,6)) (.leaf (2,4,10,7,6))) (.node 14305 (.leaf (2,4,3,8,6)) (.node 14353 (.leaf (1,3,7,8,6)) (.leaf (1,4,10,8,6))))) (.node 14518 (.node 14503 (.leaf (1,4,8,9,6)) (.leaf (1,4,9,9,6))) (.node 14549 (.leaf (1,4,10,9,6)) (.node 14654 (.leaf (2,4,1,10,6)) (.leaf (2,4,8,10,6))))))) (.node 14984 (.node 14831 (.node 14714 (.node 14674 (.leaf (2,4,9,10,6)) (.leaf (1,1,10,10,6))) (.node 14759 (.leaf (2,4,1,11,6)) (.node 14816 (.leaf (2,4,4,11,6)) (.leaf (2,3,8,11,6))))) (.node 14893 (.node 14849 (.leaf (2,3,9,11,6)) (.leaf (2,4,10,11,6))) (.node 14944 (.leaf (1,4,2,12,6)) (.node 14953 (.leaf (1,1,6,12,6)) (.leaf (1,4,6,12,6)))))) (.node 15440 (.node 15239 (.node 15238 (.leaf (2,4,8,12,6)) (.leaf (1,4,3,1,7))) (.node 15299 (.leaf (2,4,3,1,7)) (.node 15404 (.leaf (2,4,7,1,7)) (.leaf (2,4,3,2,7))))) (.node 15583 (.node 15464 (.leaf (2,1,6,2,7)) (.node 15554 (.leaf (2,4,7,2,7)) (.leaf (2,4,2,3,7)))) (.node 15614 (.leaf (1,4,4,3,7)) (.node 15626 (.leaf (2,4,6,3,7)) (.leaf (2,3,7,3,7))))))))) (.node 17774 (.node 16735 (.node 16234 (.node 15794 (.node 15733 (.node 15673 (.leaf (1,4,9,3,7)) (.leaf (1,4,10,3,7))) (.node 15769 (.leaf (1,4,3,4,7)) (.node 15785 (.leaf (1,1,6,4,7)) (.leaf (2,1,7,4,7))))) (.node 15979 (.node 15808 (.leaf (2,4,7,4,7)) (.leaf (1,4,8,4,7))) (.node 16001 (.leaf (1,1,9,5,7)) (.node 16199 (.leaf (2,3,10,5,7)) (.leaf (2,4,1,7,7)))))) (.node 16483 (.node 16378 (.node 16334 (.leaf (1,1,4,7,7)) (.leaf (2,4,10,7,7))) (.node 16409 (.leaf (1,4,2,8,7)) (.node 16469 (.leaf (2,4,4,8,7)) (.leaf (2,4,8,8,7))))) (.node 16654 (.node 16604 (.leaf (1,4,9,8,7)) (.leaf (2,4,6,9,7))) (.node 16709 (.leaf (1,1,10,9,7)) (.node 16730 (.leaf (2,4,2,10,7)) (.leaf (2,1,4,10,7))))))) (.node 17060 (.node 16904 (.node 16814 (.node 16789 (.leaf (1,3,4,10,7)) (.leaf (1,1,8,10,7))) (.node 16829 (.leaf (2,4,9,10,7)) (.node 16889 (.leaf (2,4,10,10,7)) (.leaf (2,4,3,11,7))))) (.node 16979 (.node 16970 (.leaf (2,4,4,11,7)) (.leaf (2,1,9,11,7))) (.node 16984 (.leaf (2,4,9,11,7)) (.node 17014 (.leaf (1,1,10,11,7)) (.leaf (1,1,1,12,7)))))) (.node 17489 (.node 17159 (.node 17114 (.leaf (2,1,4,12,7)) (.leaf (2,4,7,12,7))) (.node 17354 (.leaf (2,4,10,12,7)) (.node 17369 (.leaf (2,4,1,1,8)) (.leaf (2,4,2,1,8))))) (.node 17681 (.node 17585 (.leaf (2,4,10,1,8)) (.node 17609 (.leaf (2,1,6,2,8)) (.leaf (2,4,7,2,8)))) (.node 17684 (.leaf (2,3,1,3,8)) (.node 17699 (.leaf (2,4,1,3,8)) (.leaf (2,4,2,3,8)))))))) (.node 18529 (.node 18134 (.node 17935 (.node 17840 (.node 17815 (.leaf (2,4,7,3,8)) (.leaf (1,3,10,3,8))) (.node 17864 (.leaf (2,1,1,4,8)) (.node 17924 (.leaf (2,4,2,4,8)) (.leaf (2,4,6,4,8))))) (.node 18034 (.node 18029 (.leaf (1,3,7,4,8)) (.leaf (2,4,2,5,8))) (.node 18104 (.leaf (1,1,3,5,8)) (.node 18124 (.leaf (2,4,7,5,8)) (.leaf (1,1,9,5,8)))))) (.node 18419 (.node 18365 (.node 18344 (.leaf (2,4,9,5,8)) (.leaf (2,4,1,7,8))) (.node 18374 (.leaf (2,1,3,7,8)) (.node 18389 (.leaf (2,4,3,7,8)) (.leaf (2,4,4,7,8))))) (.node 18464 (.node 18434 (.leaf (2,4,6,7,8)) (.leaf (2,4,7,7,8))) (.node 18479 (.leaf (2,4,9,7,8)) (.node 18520 (.leaf (2,4,10,7,8)) (.leaf (1,3,2,8,8))))))) (.node 18778 (.node 18611 (.node 18544 (.node 18538 (.leaf (1,1,3,8,8)) (.leaf (1,4,3,8,8))) (.node 18590 (.leaf (1,1,4,8,8)) (.node 18599 (.leaf (2,1,7,8,8)) (.leaf (2,4,7,8,8))))) (.node 18703 (.node 18644 (.leaf (2,3,8,8,8)) (.leaf (2,4,10,8,8))) (.node 18748 (.leaf (1,4,3,9,8)) (.node 18763 (.leaf (1,4,6,9,8)) (.leaf (1,4,7,9,8)))))) (.node 19184 (.node 19004 (.node 18799 (.leaf (1,4,8,9,8)) (.leaf (1,1,10,9,8))) (.node 19019 (.leaf (2,4,1,11,8)) (.node 19049 (.leaf (2,4,2,11,8)) (.leaf (2,4,4,11,8))))) (.node 21689 (.node 19241 (.leaf (2,4,2,12,8)) (.node 19264 (.leaf (2,3,6,12,8)) (.leaf (1,1,8,12,8)))) (.node 21749 (.leaf (2,4,4,1,10)) (.node 21764 (.leaf (2,4,8,1,10)) (.leaf (2,4,9,1,10))))))))))) (.node 31738 (.node 26473 (.node 24029 (.node 22960 (.node 22664 (.node 22109 (.node 22048 (.node 22019 (.leaf (1,1,4,3,10)) (.leaf (2,4,4,3,10))) (.node 22084 (.leaf (1,4,6,3,10)) (.node 22099 (.leaf (1,1,9,3,10)) (.leaf (1,1,10,3,10))))) (.node 22249 (.node 22228 (.leaf (2,4,10,3,10)) (.leaf (1,4,7,4,10))) (.node 22424 (.leaf (1,1,9,4,10)) (.node 22654 (.leaf (2,4,9,5,10)) (.leaf (1,1,3,7,10)))))) (.node 22795 (.node 22744 (.node 22724 (.leaf (2,4,3,7,10)) (.leaf (2,4,7,7,10))) (.node 22765 (.leaf (1,1,9,7,10)) (.node 22768 (.leaf (1,3,10,7,10)) (.leaf (1,4,10,7,10))))) (.node 22873 (.node 22829 (.leaf (1,3,1,8,10)) (.leaf (2,4,3,8,10))) (.node 22880 (.leaf (1,4,6,8,10)) (.node 22918 (.leaf (2,1,7,8,10)) (.leaf (1,4,9,8,10))))))) (.node 23225 (.node 23149 (.node 23009 (.node 22979 (.leaf (1,3,1,9,10)) (.leaf (2,4,2,9,10))) (.node 23084 (.leaf (2,4,4,9,10)) (.node 23144 (.leaf (2,4,9,9,10)) (.leaf (2,4,2,10,10))))) (.node 23173 (.node 23165 (.leaf (1,1,3,10,10)) (.leaf (2,1,4,10,10))) (.node 23203 (.leaf (1,4,4,10,10)) (.node 23204 (.leaf (1,4,6,10,10)) (.leaf (2,4,6,10,10)))))) (.node 23503 (.node 23264 (.node 23249 (.leaf (2,1,8,10,10)) (.leaf (2,4,9,10,10))) (.node 23404 (.leaf (2,4,10,10,10)) (.node 23449 (.leaf (1,1,9,11,10)) (.leaf (1,1,1,12,10))))) (.node 23549 (.node 23540 (.leaf (1,4,4,12,10)) (.leaf (2,1,7,12,10))) (.node 23779 (.leaf (2,4,7,12,10)) (.node 23914 (.leaf (1,1,1,1,11)) (.leaf (1,1,10,1,11)))))))) (.node 25295 (.node 24560 (.node 24350 (.node 24254 (.node 24250 (.leaf (2,4,6,2,11)) (.leaf (1,3,10,3,11))) (.node 24281 (.leaf (2,4,10,3,11)) (.node 24298 (.leaf (2,3,1,4,11)) (.leaf (1,4,2,4,11))))) (.node 24448 (.node 24395 (.leaf (2,1,6,4,11)) (.leaf (2,1,9,4,11))) (.node 24449 (.leaf (1,4,1,5,11)) (.node 24524 (.leaf (2,4,1,5,11)) (.leaf (2,4,6,5,11)))))) (.node 24959 (.node 24808 (.node 24791 (.leaf (2,1,9,5,11)) (.leaf (2,3,2,7,11))) (.node 24814 (.leaf (1,4,3,7,11)) (.node 24851 (.leaf (1,1,4,7,11)) (.leaf (2,3,6,7,11))))) (.node 25105 (.node 25078 (.leaf (2,4,2,8,11)) (.leaf (1,4,10,8,11))) (.node 25124 (.leaf (1,3,1,9,11)) (.node 25288 (.leaf (2,4,2,9,11)) (.leaf (1,4,2,10,11))))))) (.node 25969 (.node 25559 (.node 25469 (.node 25405 (.leaf (2,1,3,10,11)) (.leaf (1,3,10,10,11))) (.node 25529 (.leaf (2,4,3,11,11)) (.node 25544 (.leaf (2,4,7,11,11)) (.leaf (2,4,8,11,11))))) (.node 25933 (.node 25693 (.leaf (2,4,9,11,11)) (.leaf (1,4,7,12,11))) (.node 25954 (.leaf (1,4,1,1,12)) (.node 25964 (.leaf (1,1,3,1,12)) (.leaf (2,4,3,1,12)))))) (.node 26279 (.node 26099 (.node 25999 (.leaf (1,1,4,1,12)) (.leaf (1,1,6,1,12))) (.node 26254 (.leaf (2,4,1,2,12)) (.node 26278 (.leaf (1,1,1,3,12)) (.leaf (1,4,2,3,12))))) (.node 26395 (.node 26294 (.leaf (2,4,2,3,12)) (.node 26384 (.leaf (2,4,3,3,12)) (.leaf (2,4,9,3,12)))) (.node 26399 (.leaf (1,3,10,3,12)) (.node 26425 (.leaf (2,4,10,3,12)) (.leaf (1,3,1,4,12))))))))) (.node 28514 (.node 27529 (.node 27044 (.node 26729 (.node 26630 (.node 26593 (.leaf (1,4,4,4,12)) (.leaf (1,4,1,5,12))) (.node 26684 (.leaf (2,1,4,5,12)) (.node 26705 (.leaf (2,4,7,5,12)) (.leaf (2,1,9,5,12))))) (.node 26924 (.node 26914 (.leaf (2,4,10,5,12)) (.leaf (1,1,1,7,12))) (.node 26959 (.leaf (2,4,1,7,12)) (.node 27034 (.leaf (1,1,4,7,12)) (.leaf (1,1,9,7,12)))))) (.node 27178 (.node 27088 (.node 27079 (.leaf (2,4,9,7,12)) (.leaf (1,1,1,8,12))) (.node 27133 (.leaf (1,4,1,8,12)) (.node 27164 (.leaf (1,4,4,8,12)) (.leaf (2,4,6,8,12))))) (.node 27206 (.node 27194 (.leaf (1,4,7,8,12)) (.leaf (2,4,8,8,12))) (.node 27298 (.leaf (2,3,9,8,12)) (.node 27419 (.leaf (1,4,4,9,12)) (.leaf (2,4,1,10,12))))))) (.node 28154 (.node 27763 (.node 27629 (.node 27628 (.leaf (1,1,9,10,12)) (.leaf (1,4,4,11,12))) (.node 27704 (.leaf (2,4,4,11,12)) (.node 27716 (.leaf (2,4,9,11,12)) (.leaf (2,3,10,11,12))))) (.node 28069 (.node 27869 (.leaf (1,4,2,12,12)) (.leaf (2,4,9,12,12))) (.node 28094 (.leaf (1,1,1,1,13)) (.node 28109 (.leaf (2,4,2,1,13)) (.leaf (2,4,3,1,13)))))) (.node 28319 (.node 28274 (.node 28204 (.leaf (2,4,6,1,13)) (.leaf (1,1,10,1,13))) (.node 28289 (.leaf (2,4,3,2,13)) (.node 28310 (.leaf (2,4,4,2,13)) (.leaf (2,1,6,2,13))))) (.node 28439 (.node 28378 (.leaf (2,4,6,2,13)) (.node 28409 (.leaf (1,4,10,2,13)) (.leaf (2,4,1,3,13)))) (.node 28454 (.leaf (2,4,3,3,13)) (.node 28499 (.leaf (2,4,4,3,13)) (.leaf (2,4,7,3,13)))))))) (.node 30359 (.node 29231 (.node 28814 (.node 28670 (.node 28544 (.leaf (2,4,8,3,13)) (.leaf (2,4,10,3,13))) (.node 28700 (.leaf (2,1,8,4,13)) (.node 28738 (.leaf (2,1,10,4,13)) (.leaf (1,4,1,5,13))))) (.node 28850 (.node 28829 (.leaf (2,4,6,5,13)) (.leaf (2,4,7,5,13))) (.node 29096 (.leaf (2,1,9,5,13)) (.node 29099 (.leaf (2,3,3,7,13)) (.leaf (2,4,3,7,13)))))) (.node 29675 (.node 29339 (.node 29309 (.leaf (2,3,1,8,13)) (.leaf (2,4,6,8,13))) (.node 29414 (.leaf (2,4,8,8,13)) (.node 29594 (.leaf (2,4,2,9,13)) (.leaf (2,4,3,10,13))))) (.node 29969 (.node 29699 (.leaf (2,1,9,10,13)) (.leaf (2,4,10,10,13))) (.node 29990 (.leaf (2,4,6,12,13)) (.node 30314 (.leaf (2,1,8,12,13)) (.leaf (2,4,7,1,14))))))) (.node 30809 (.node 30583 (.node 30461 (.node 30434 (.leaf (2,4,10,1,14)) (.leaf (2,4,4,2,14))) (.node 30499 (.leaf (2,3,6,2,14)) (.node 30554 (.leaf (1,1,9,2,14)) (.leaf (2,4,1,3,14))))) (.node 30760 (.node 30584 (.leaf (1,4,3,3,14)) (.leaf (2,4,3,3,14))) (.node 30764 (.leaf (1,3,4,4,14)) (.node 30794 (.leaf (2,4,4,4,14)) (.leaf (2,4,6,4,14)))))) (.node 31481 (.node 31229 (.node 30979 (.leaf (2,4,7,4,14)) (.leaf (1,1,8,5,14))) (.node 31255 (.leaf (2,4,2,7,14)) (.node 31259 (.leaf (1,3,4,7,14)) (.leaf (2,4,4,7,14))))) (.node 31709 (.node 31609 (.leaf (2,3,8,8,14)) (.node 31708 (.leaf (1,1,6,9,14)) (.leaf (1,4,1,10,14)))) (.node 31723 (.leaf (2,4,1,10,14)) (.node 31730 (.leaf (1,4,2,10,14)) (.leaf (2,1,3,10,14)))))))))) (.node 35639 (.node 33643 (.node 32444 (.node 32059 (.node 31964 (.node 31798 (.node 31753 (.leaf (1,4,3,10,14)) (.leaf (1,4,4,10,14))) (.node 31919 (.leaf (1,4,7,10,14)) (.node 31949 (.leaf (2,4,4,11,14)) (.leaf (2,4,6,11,14))))) (.node 31994 (.node 31979 (.leaf (2,4,7,11,14)) (.leaf (2,4,8,11,14))) (.node 32009 (.leaf (2,4,9,11,14)) (.node 32038 (.leaf (2,4,10,11,14)) (.leaf (1,4,1,12,14)))))) (.node 32158 (.node 32143 (.node 32069 (.leaf (1,1,3,12,14)) (.leaf (2,4,3,12,14))) (.node 32149 (.leaf (1,4,8,12,14)) (.node 32156 (.leaf (1,1,9,12,14)) (.leaf (2,3,9,12,14))))) (.node 32369 (.node 32171 (.leaf (1,4,9,12,14)) (.leaf (2,3,10,12,14))) (.node 32405 (.leaf (2,4,1,1,15)) (.node 32414 (.leaf (2,1,4,1,15)) (.leaf (2,4,4,1,15))))))) (.node 32939 (.node 32564 (.node 32503 (.node 32458 (.leaf (2,4,6,1,15)) (.leaf (1,4,7,1,15))) (.node 32504 (.leaf (1,4,10,1,15)) (.node 32548 (.leaf (2,4,10,1,15)) (.leaf (1,4,2,2,15))))) (.node 32744 (.node 32669 (.leaf (2,4,3,2,15)) (.leaf (2,4,10,2,15))) (.node 32789 (.leaf (2,4,4,3,15)) (.node 32864 (.leaf (2,4,7,3,15)) (.leaf (2,4,1,4,15)))))) (.node 33155 (.node 33026 (.node 32984 (.leaf (2,4,6,4,15)) (.leaf (2,4,9,4,15))) (.node 33074 (.leaf (2,3,1,5,15)) (.node 33119 (.leaf (2,4,4,5,15)) (.leaf (2,4,7,5,15))))) (.node 33374 (.node 33163 (.leaf (2,1,10,5,15)) (.leaf (1,4,10,5,15))) (.node 33493 (.leaf (2,4,2,7,15)) (.node 33641 (.leaf (1,4,10,7,15)) (.leaf (2,3,9,8,15)))))))) (.node 34586 (.node 33974 (.node 33853 (.node 33731 (.node 33659 (.leaf (1,4,9,8,15)) (.leaf (2,4,10,8,15))) (.node 33734 (.leaf (2,3,4,9,15)) (.node 33814 (.leaf (2,4,4,9,15)) (.leaf (1,1,10,9,15))))) (.node 33898 (.node 33890 (.leaf (1,4,1,10,15)) (.leaf (2,1,4,10,15))) (.node 33956 (.leaf (1,4,4,10,15)) (.node 33959 (.leaf (2,3,8,10,15)) (.leaf (2,4,8,10,15)))))) (.node 34258 (.node 34205 (.node 34100 (.leaf (2,4,9,10,15)) (.leaf (2,1,7,11,15))) (.node 34213 (.leaf (2,1,3,12,15)) (.node 34229 (.leaf (1,4,3,12,15)) (.leaf (2,4,4,12,15))))) (.node 34301 (.node 34279 (.leaf (1,4,6,12,15)) (.leaf (1,1,8,12,15))) (.node 34319 (.leaf (2,3,9,12,15)) (.node 34514 (.leaf (2,4,10,12,15)) (.leaf (2,4,1,1,16))))))) (.node 35204 (.node 34954 (.node 34859 (.node 34676 (.leaf (2,3,6,1,16)) (.leaf (2,3,1,2,16))) (.node 34919 (.leaf (2,4,2,3,16)) (.node 34934 (.leaf (2,4,6,3,16)) (.leaf (2,4,7,3,16))))) (.node 34978 (.node 34976 (.leaf (1,1,9,3,16)) (.leaf (2,3,10,3,16))) (.node 35179 (.leaf (1,4,10,3,16)) (.node 35188 (.leaf (1,1,2,5,16)) (.leaf (1,4,2,5,16)))))) (.node 35285 (.node 35239 (.node 35219 (.leaf (2,4,3,5,16)) (.leaf (2,4,4,5,16))) (.node 35264 (.leaf (1,1,6,5,16)) (.node 35279 (.leaf (2,4,7,5,16)) (.leaf (2,4,8,5,16))))) (.node 35594 (.node 35294 (.leaf (2,1,9,5,16)) (.node 35309 (.leaf (2,4,9,5,16)) (.leaf (2,4,10,5,16)))) (.node 35600 (.leaf (2,4,7,7,16)) (.node 35629 (.leaf (2,1,8,7,16)) (.leaf (1,1,10,7,16))))))))) (.node 37694 (.node 36734 (.node 35969 (.node 35759 (.node 35690 (.node 35675 (.leaf (2,4,10,7,16)) (.leaf (2,1,2,8,16))) (.node 35699 (.leaf (2,1,3,8,16)) (.node 35704 (.leaf (2,4,3,8,16)) (.leaf (1,1,4,8,16))))) (.node 35794 (.node 35774 (.leaf (2,4,7,8,16)) (.leaf (2,4,8,8,16))) (.node 35923 (.leaf (1,1,10,8,16)) (.node 35965 (.leaf (1,4,7,9,16)) (.leaf (1,3,10,9,16)))))) (.node 36365 (.node 36110 (.node 36028 (.leaf (2,4,10,9,16)) (.leaf (1,4,3,10,16))) (.node 36260 (.leaf (2,1,9,10,16)) (.node 36329 (.leaf (2,1,8,11,16)) (.leaf (2,4,1,12,16))))) (.node 36455 (.node 36448 (.leaf (2,1,4,12,16)) (.leaf (1,4,9,12,16))) (.node 36664 (.leaf (2,1,10,12,16)) (.node 36689 (.leaf (1,1,2,1,17)) (.leaf (2,4,3,1,17))))))) (.node 37019 (.node 36869 (.node 36785 (.node 36764 (.leaf (2,4,6,1,17)) (.leaf (2,4,8,1,17))) (.node 36824 (.leaf (2,1,10,1,17)) (.node 36854 (.leaf (2,4,1,2,17)) (.leaf (2,4,3,2,17))))) (.node 36914 (.node 36913 (.leaf (2,4,4,2,17)) (.leaf (1,4,7,2,17))) (.node 36944 (.leaf (2,4,7,2,17)) (.node 36959 (.leaf (2,4,9,2,17)) (.leaf (2,4,10,2,17)))))) (.node 37199 (.node 37145 (.node 37124 (.leaf (2,4,3,3,17)) (.leaf (2,4,10,3,17))) (.node 37160 (.leaf (2,1,1,4,17)) (.node 37196 (.leaf (2,1,2,4,17)) (.leaf (2,3,4,4,17))))) (.node 37331 (.node 37289 (.leaf (2,4,4,4,17)) (.node 37318 (.leaf (2,4,10,4,17)) (.leaf (1,4,1,5,17)))) (.node 37364 (.leaf (2,3,2,5,17)) (.node 37679 (.leaf (2,4,4,5,17)) (.leaf (2,4,3,7,17)))))))) (.node 39484 (.node 38353 (.node 38023 (.node 37813 (.node 37774 (.leaf (2,4,4,7,17)) (.leaf (1,1,10,7,17))) (.node 37994 (.leaf (1,4,1,8,17)) (.node 38015 (.leaf (2,4,2,9,17)) (.leaf (2,1,4,9,17))))) (.node 38174 (.node 38144 (.leaf (1,4,4,9,17)) (.leaf (2,4,1,10,17))) (.node 38264 (.leaf (2,4,3,10,17)) (.node 38305 (.leaf (2,4,9,10,17)) (.leaf (1,3,1,11,17)))))) (.node 38909 (.node 38414 (.node 38354 (.leaf (1,4,4,11,17)) (.leaf (2,4,4,11,17))) (.node 38488 (.leaf (2,4,8,11,17)) (.node 38899 (.leaf (1,4,2,12,17)) (.leaf (1,1,8,1,18))))) (.node 39050 (.node 39011 (.leaf (2,4,8,1,18)) (.leaf (2,3,4,2,18))) (.node 39209 (.leaf (2,1,7,2,18)) (.node 39389 (.leaf (2,4,6,3,18)) (.leaf (2,4,7,4,18))))))) (.node 40169 (.node 39814 (.node 39568 (.node 39535 (.leaf (1,1,3,5,18)) (.leaf (1,3,6,5,18))) (.node 39598 (.leaf (1,4,8,5,18)) (.node 39809 (.leaf (1,4,10,5,18)) (.leaf (2,4,2,7,18))))) (.node 39919 (.node 39875 (.leaf (1,1,3,7,18)) (.leaf (2,1,7,7,18))) (.node 39949 (.leaf (1,1,10,7,18)) (.node 39989 (.leaf (1,1,1,8,18)) (.leaf (2,4,3,8,18)))))) (.node 40423 (.node 40250 (.node 40249 (.leaf (2,4,4,9,18)) (.leaf (1,1,10,9,18))) (.node 40289 (.leaf (2,1,10,9,18)) (.node 40361 (.leaf (2,4,1,10,18)) (.leaf (2,3,6,10,18))))) (.node 40550 (.node 40453 (.leaf (1,4,10,10,18)) (.node 40490 (.leaf (1,4,1,11,18)) (.leaf (2,1,4,11,18)))) (.node 40723 (.leaf (2,1,8,11,18)) (.node 40738 (.leaf (1,4,8,12,18)) (.leaf (1,4,9,12,18))))))))))))

set_option maxRecDepth 100000 in
private def t4 : Tree :=
  (.node 22165 (.node 11404 (.node 6251 (.node 4060 (.node 3370 (.node 2675 (.node 2530 (.leaf (2,1,7,1,1)) (.node 2620 (.leaf (1,3,3,2,1)) (.leaf (1,3,9,2,1)))) (.node 3110 (.leaf (2,1,2,3,1)) (.node 3329 (.leaf (2,1,9,5,1)) (.leaf (2,4,1,7,1))))) (.node 3740 (.node 3394 (.leaf (1,3,4,7,1)) (.node 3434 (.leaf (1,1,6,7,1)) (.leaf (2,4,8,7,1)))) (.node 3926 (.leaf (2,1,7,9,1)) (.node 4010 (.leaf (2,3,8,10,1)) (.leaf (2,1,3,11,1)))))) (.node 5135 (.node 4580 (.node 4190 (.leaf (1,3,6,11,1)) (.node 4550 (.leaf (2,1,4,12,1)) (.leaf (2,1,6,1,2)))) (.node 4814 (.leaf (2,1,8,1,2)) (.node 5020 (.leaf (2,4,1,3,2)) (.leaf (1,3,4,4,2))))) (.node 5965 (.node 5165 (.leaf (2,1,1,5,2)) (.node 5270 (.leaf (2,1,3,5,2)) (.leaf (2,1,10,5,2)))) (.node 6011 (.node 5966 (.leaf (1,3,1,10,2)) (.leaf (2,3,1,10,2))) (.node 6170 (.leaf (2,3,4,10,2)) (.leaf (2,1,4,11,2))))))) (.node 8485 (.node 7400 (.node 6815 (.node 6325 (.leaf (2,3,9,11,2)) (.node 6635 (.leaf (1,3,3,12,2)) (.leaf (2,1,2,1,3)))) (.node 6824 (.leaf (2,1,3,2,3)) (.node 6950 (.leaf (2,4,3,2,3)) (.leaf (2,1,1,3,3))))) (.node 8381 (.node 7775 (.leaf (2,1,9,5,3)) (.node 8201 (.leaf (2,1,1,8,3)) (.leaf (2,3,7,10,3)))) (.node 8390 (.leaf (2,3,8,11,3)) (.node 8405 (.leaf (2,1,9,11,3)) (.leaf (2,1,10,11,3)))))) (.node 9971 (.node 9020 (.node 8561 (.leaf (1,3,4,12,3)) (.node 8860 (.leaf (2,3,9,12,3)) (.leaf (1,3,7,1,4)))) (.node 9341 (.leaf (2,1,7,2,4)) (.node 9760 (.leaf (2,3,6,4,4)) (.leaf (1,3,1,7,4))))) (.node 10991 (.node 10115 (.leaf (2,3,4,8,4)) (.node 10391 (.leaf (2,1,3,9,4)) (.leaf (2,3,10,10,4)))) (.node 11261 (.node 11165 (.leaf (2,3,6,1,5)) (.leaf (2,1,7,2,5))) (.node 11345 (.leaf (2,3,2,3,5)) (.leaf (2,1,8,3,5)))))))) (.node 15955 (.node 13804 (.node 12535 (.node 11939 (.node 11600 (.leaf (1,1,1,4,5)) (.node 11915 (.leaf (2,1,3,5,5)) (.leaf (2,1,2,7,5)))) (.node 12200 (.leaf (2,4,3,7,5)) (.node 12440 (.leaf (2,1,10,8,5)) (.leaf (2,1,4,10,5))))) (.node 13265 (.node 12701 (.leaf (1,3,10,10,5)) (.node 12815 (.leaf (2,3,10,11,5)) (.leaf (2,1,7,12,5)))) (.node 13310 (.leaf (2,1,4,2,6)) (.node 13790 (.leaf (2,1,7,2,6)) (.leaf (2,1,6,5,6)))))) (.node 14540 (.node 14285 (.node 14140 (.leaf (1,1,7,5,6)) (.node 14255 (.leaf (1,3,7,7,6)) (.leaf (2,1,4,8,6)))) (.node 14324 (.leaf (2,1,6,8,6)) (.node 14380 (.leaf (2,4,8,8,6)) (.leaf (1,3,1,9,6))))) (.node 15374 (.node 14594 (.leaf (2,1,1,10,6)) (.node 14876 (.leaf (2,4,4,10,6)) (.leaf (2,3,1,12,6)))) (.node 15695 (.node 15665 (.leaf (2,4,1,2,7)) (.leaf (2,1,10,3,7))) (.node 15935 (.leaf (2,1,1,4,7)) (.leaf (2,1,6,5,7))))))) (.node 17375 (.node 16525 (.node 16226 (.node 15959 (.leaf (1,3,7,5,7)) (.node 15995 (.leaf (2,4,7,5,7)) (.leaf (2,1,10,5,7)))) (.node 16265 (.leaf (2,3,3,7,7)) (.node 16300 (.leaf (2,1,6,7,7)) (.leaf (1,3,8,7,7))))) (.node 16880 (.node 16570 (.leaf (1,3,1,9,7)) (.node 16693 (.leaf (1,3,4,9,7)) (.leaf (1,4,1,10,7)))) (.node 16961 (.node 16940 (.leaf (2,1,3,11,7)) (.leaf (2,1,7,11,7))) (.node 17150 (.leaf (2,3,8,11,7)) (.leaf (2,1,10,12,7)))))) (.node 18545 (.node 17954 (.node 17440 (.leaf (2,1,3,1,8)) (.node 17441 (.leaf (1,3,7,1,8)) (.leaf (2,3,7,1,8)))) (.node 18365 (.leaf (2,4,8,4,8)) (.node 18470 (.leaf (2,1,3,7,8)) (.leaf (2,1,10,7,8))))) (.node 18920 (.node 18596 (.leaf (2,1,4,8,8)) (.node 18620 (.leaf (2,3,7,8,8)) (.leaf (2,1,9,8,8)))) (.node 19120 (.node 19018 (.leaf (2,1,7,10,8)) (.leaf (1,4,2,11,8))) (.node 21635 (.leaf (1,3,9,11,8)) (.leaf (2,1,1,1,10))))))))) (.node 31556 (.node 27325 (.node 25040 (.node 23300 (.node 22420 (.node 22334 (.leaf (1,3,3,4,10)) (.node 22340 (.leaf (2,4,3,5,10)) (.leaf (2,1,4,5,10)))) (.node 22625 (.leaf (1,3,9,5,10)) (.node 23285 (.leaf (2,1,1,7,10)) (.leaf (2,1,1,11,10))))) (.node 24044 (.node 23375 (.leaf (2,1,2,11,10)) (.node 23381 (.leaf (2,1,7,11,10)) (.leaf (2,3,7,11,10)))) (.node 24530 (.leaf (2,4,7,2,11)) (.node 24851 (.leaf (2,1,7,5,11)) (.leaf (2,3,6,7,11)))))) (.node 25526 (.node 25145 (.node 25055 (.leaf (2,1,8,8,11)) (.node 25061 (.leaf (2,1,9,8,11)) (.leaf (2,3,9,8,11)))) (.node 25295 (.leaf (2,1,4,9,11)) (.node 25355 (.leaf (2,1,3,10,11)) (.leaf (2,1,7,10,11))))) (.node 26171 (.node 25565 (.leaf (2,3,7,11,11)) (.node 25646 (.leaf (2,1,10,11,11)) (.leaf (2,3,4,12,11)))) (.node 27155 (.node 26435 (.leaf (2,3,6,2,12)) (.leaf (2,1,2,4,12))) (.node 27215 (.leaf (2,1,6,8,12)) (.leaf (2,1,10,8,12))))))) (.node 28856 (.node 28124 (.node 27491 (.node 27440 (.leaf (1,3,6,9,12)) (.node 27485 (.leaf (2,1,3,10,12)) (.leaf (2,1,6,10,12)))) (.node 27539 (.leaf (2,3,6,10,12)) (.node 27674 (.leaf (2,4,9,10,12)) (.leaf (2,4,7,11,12))))) (.node 28490 (.node 28355 (.leaf (2,4,4,1,13)) (.node 28475 (.leaf (2,1,9,2,13)) (.leaf (2,1,6,3,13)))) (.node 28691 (.leaf (2,1,7,3,13)) (.node 28781 (.leaf (2,3,9,4,13)) (.leaf (2,3,4,5,13)))))) (.node 30215 (.node 29360 (.node 29261 (.leaf (2,3,9,5,13)) (.node 29354 (.leaf (2,3,3,8,13)) (.leaf (2,4,9,8,13)))) (.node 29585 (.leaf (2,1,10,8,13)) (.node 29741 (.leaf (2,1,3,10,13)) (.leaf (2,3,2,11,13))))) (.node 30905 (.node 30305 (.leaf (2,1,1,1,14)) (.node 30389 (.leaf (2,1,7,1,14)) (.leaf (2,4,1,2,14)))) (.node 31331 (.node 30956 (.leaf (2,1,3,5,14)) (.leaf (2,3,6,5,14))) (.node 31375 (.leaf (2,3,9,7,14)) (.leaf (1,3,1,8,14)))))))) (.node 35621 (.node 34115 (.node 33365 (.node 32384 (.node 31676 (.leaf (2,3,2,9,14)) (.node 31795 (.leaf (2,3,10,9,14)) (.leaf (1,3,7,10,14)))) (.node 32486 (.leaf (2,4,2,1,15)) (.node 33059 (.leaf (2,3,9,1,15)) (.leaf (2,4,3,5,15))))) (.node 33470 (.node 33424 (.leaf (2,1,2,7,15)) (.node 33455 (.leaf (1,1,6,7,15)) (.leaf (2,1,8,7,15)))) (.node 33491 (.leaf (2,1,9,7,15)) (.node 34064 (.leaf (2,3,10,7,15)) (.leaf (2,4,4,11,15)))))) (.node 34880 (.node 34550 (.node 34151 (.leaf (2,1,8,11,15)) (.node 34316 (.leaf (2,3,10,11,15)) (.leaf (2,3,10,12,15)))) (.node 34775 (.leaf (2,1,4,1,16)) (.node 34874 (.leaf (2,1,8,2,16)) (.leaf (2,4,3,3,16))))) (.node 35135 (.node 35005 (.leaf (2,1,4,3,16)) (.node 35075 (.leaf (1,3,1,4,16)) (.leaf (2,1,6,4,16)))) (.node 35203 (.node 35140 (.leaf (2,1,10,4,16)) (.leaf (1,3,10,4,16))) (.node 35576 (.leaf (1,4,3,5,16)) (.leaf (2,3,6,7,16))))))) (.node 37250 (.node 36659 (.node 35965 (.node 35675 (.leaf (2,3,9,7,16)) (.node 35906 (.leaf (2,1,2,8,16)) (.leaf (2,3,6,9,16)))) (.node 36236 (.leaf (1,3,10,9,16)) (.node 36655 (.leaf (2,3,6,11,16)) (.leaf (1,3,1,1,17))))) (.node 36980 (.node 36671 (.leaf (2,4,1,1,17)) (.node 36911 (.leaf (2,3,2,1,17)) (.leaf (2,3,7,2,17)))) (.node 37076 (.node 37025 (.leaf (2,1,1,3,17)) (.leaf (2,1,4,3,17))) (.node 37085 (.leaf (2,3,7,3,17)) (.leaf (2,1,8,3,17)))))) (.node 38995 (.node 37856 (.node 37271 (.leaf (2,1,8,4,17)) (.node 37415 (.leaf (2,3,9,4,17)) (.leaf (2,1,8,5,17)))) (.node 37880 (.leaf (2,3,4,8,17)) (.node 38230 (.leaf (2,1,6,8,17)) (.leaf (1,3,7,10,17))))) (.node 39995 (.node 39545 (.leaf (1,3,3,2,18)) (.node 39955 (.leaf (2,1,7,5,18)) (.leaf (1,3,1,8,18)))) (.node 40495 (.node 40130 (.leaf (2,1,4,8,18)) (.leaf (2,1,2,9,18))) (.node 40496 (.leaf (1,3,4,11,18)) (.leaf (2,3,4,11,18))))))))))

set_option maxRecDepth 100000 in
private def t5 : Tree :=
  (.node 23299 (.node 12775 (.node 7615 (.node 4661 (.node 3958 (.node 3689 (.leaf (1,3,1,1,1)) (.leaf (2,4,3,9,1))) (.node 4270 (.leaf (1,4,10,10,1)) (.node 4660 (.leaf (1,3,9,12,1)) (.leaf (1,3,2,2,2))))) (.node 6310 (.node 5189 (.leaf (2,3,2,2,2)) (.node 5464 (.leaf (2,4,4,5,2)) (.leaf (1,1,1,7,2)))) (.node 6629 (.leaf (1,3,2,12,2)) (.node 6730 (.leaf (2,4,1,1,3)) (.leaf (1,3,8,1,3)))))) (.node 10004 (.node 7780 (.node 7750 (.leaf (1,3,1,7,3)) (.leaf (1,3,10,7,3))) (.node 7984 (.leaf (1,3,1,8,3)) (.node 8353 (.leaf (1,1,4,9,3)) (.leaf (1,4,6,11,3))))) (.node 12515 (.node 11195 (.leaf (2,4,6,8,4)) (.node 12365 (.leaf (2,1,9,2,5)) (.leaf (2,1,10,9,5)))) (.node 12680 (.leaf (2,1,9,10,5)) (.node 12689 (.leaf (2,1,9,11,5)) (.leaf (2,4,9,11,5))))))) (.node 17725 (.node 14150 (.node 13555 (.node 13364 (.leaf (1,3,4,12,5)) (.leaf (2,4,10,2,6))) (.node 13640 (.leaf (1,3,1,4,6)) (.node 13844 (.leaf (2,1,7,4,6)) (.leaf (2,4,9,5,6))))) (.node 15775 (.node 15344 (.leaf (2,1,8,7,6)) (.node 15569 (.leaf (2,4,10,1,7)) (.leaf (2,4,3,3,7)))) (.node 15935 (.leaf (1,3,6,4,7)) (.node 16280 (.leaf (2,1,6,5,7)) (.leaf (2,1,7,7,7)))))) (.node 19139 (.node 18055 (.node 18010 (.leaf (1,3,4,3,8)) (.leaf (1,3,1,5,8))) (.node 18839 (.leaf (1,3,4,5,8)) (.node 18914 (.leaf (2,4,1,10,8)) (.leaf (2,4,6,10,8))))) (.node 21925 (.node 19241 (.leaf (2,4,10,11,8)) (.node 21899 (.leaf (2,3,6,12,8)) (.leaf (2,4,7,2,10)))) (.node 22700 (.leaf (1,3,9,2,10)) (.node 22739 (.leaf (2,1,6,7,10)) (.leaf (2,4,8,7,10)))))))) (.node 30674 (.node 26144 (.node 25240 (.node 24445 (.node 23891 (.leaf (1,1,2,11,10)) (.leaf (2,3,8,1,11))) (.node 24551 (.leaf (1,3,1,5,11)) (.node 25046 (.leaf (2,3,8,5,11)) (.leaf (2,3,8,8,11))))) (.node 25379 (.node 25280 (.leaf (1,3,10,9,11)) (.node 25376 (.leaf (2,1,2,10,11)) (.leaf (2,3,8,10,11)))) (.node 25639 (.leaf (2,4,8,10,11)) (.node 25945 (.leaf (1,1,4,12,11)) (.leaf (1,3,2,1,12)))))) (.node 28316 (.node 26218 (.node 26186 (.leaf (2,4,4,2,12)) (.leaf (2,3,7,2,12))) (.node 26270 (.leaf (1,4,9,2,12)) (.node 27059 (.leaf (2,1,2,3,12)) (.leaf (2,4,10,7,12))))) (.node 29834 (.node 28409 (.leaf (2,3,6,2,13)) (.node 28874 (.leaf (2,4,1,3,13)) (.leaf (2,4,10,5,13)))) (.node 29990 (.leaf (2,4,8,11,13)) (.node 30670 (.leaf (2,1,8,12,13)) (.leaf (1,3,9,3,14))))))) (.node 34559 (.node 32834 (.node 31544 (.node 31244 (.leaf (2,4,9,3,14)) (.leaf (2,4,3,7,14))) (.node 31750 (.leaf (2,4,1,9,14)) (.node 32576 (.leaf (1,3,4,10,14)) (.leaf (2,3,4,2,15))))) (.node 33790 (.node 33380 (.leaf (2,4,10,3,15)) (.node 33449 (.leaf (2,1,3,7,15)) (.leaf (2,4,7,7,15)))) (.node 33935 (.leaf (1,3,8,9,15)) (.node 34031 (.leaf (2,1,7,10,15)) (.leaf (2,3,2,11,15)))))) (.node 37844 (.node 35665 (.node 34844 (.leaf (2,4,4,1,16)) (.node 35099 (.leaf (2,4,1,3,16)) (.leaf (2,4,7,4,16)))) (.node 35929 (.leaf (1,3,1,8,16)) (.node 36025 (.leaf (1,1,8,9,16)) (.leaf (1,3,3,10,16))))) (.node 40190 (.node 38165 (.leaf (2,4,3,8,17)) (.node 40090 (.leaf (2,1,3,10,17)) (.leaf (1,3,10,8,18)))) (.node 40660 (.leaf (2,1,6,9,18)) (.node 40750 (.leaf (1,3,4,12,18)) (.leaf (1,3,10,12,18)))))))))

set_option maxRecDepth 100000 in
private def t6 : Tree :=
  (.node 27089 (.node 14639 (.node 8084 (.node 4604 (.leaf (2,4,10,4,1)) (.node 5894 (.leaf (2,4,9,1,2)) (.leaf (2,4,7,9,2)))) (.node 11354 (.leaf (2,4,10,9,3)) (.node 13649 (.leaf (2,4,8,3,5)) (.leaf (2,4,7,4,6))))) (.node 22169 (.node 17135 (.leaf (2,4,7,10,6)) (.node 17969 (.leaf (2,1,9,12,7)) (.leaf (2,4,9,4,8)))) (.node 23089 (.leaf (2,4,3,4,10)) (.node 24854 (.leaf (1,1,10,9,10)) (.leaf (2,4,6,7,11)))))) (.node 31379 (.node 29279 (.node 27119 (.leaf (2,4,1,8,12)) (.node 27614 (.leaf (2,4,3,8,12)) (.leaf (2,4,3,11,12)))) (.node 29444 (.leaf (2,4,4,8,13)) (.node 30739 (.leaf (2,4,4,9,13)) (.leaf (1,1,3,4,14))))) (.node 33854 (.node 33029 (.leaf (2,4,1,8,14)) (.node 33118 (.leaf (2,4,1,5,15)) (.leaf (1,4,7,5,15)))) (.node 35534 (.leaf (2,4,1,10,15)) (.node 36989 (.leaf (2,4,3,7,16)) (.leaf (2,4,1,3,17)))))))

set_option maxRecDepth 100000 in
private def t7 : Tree :=
  (.node 22369 (.node 12274 (.node 6911 (.node 4525 (.node 3125 (.node 2740 (.node 2608 (.node 2470 (.node 2465 (.leaf (1,1,10,1,1)) (.leaf (2,1,10,1,1))) (.node 2500 (.leaf (1,3,10,1,1)) (.node 2549 (.leaf (1,3,1,2,1)) (.leaf (2,4,4,2,1))))) (.node 2623 (.node 2609 (.leaf (1,4,8,2,1)) (.leaf (2,4,8,2,1))) (.node 2665 (.leaf (1,4,9,2,1)) (.node 2705 (.leaf (1,3,1,3,1)) (.leaf (2,1,4,3,1)))))) (.node 2950 (.node 2803 (.node 2750 (.leaf (1,3,6,3,1)) (.leaf (2,1,7,3,1))) (.node 2804 (.leaf (1,4,10,3,1)) (.node 2938 (.leaf (2,4,10,3,1)) (.leaf (1,4,8,4,1))))) (.node 3028 (.node 2965 (.leaf (1,3,9,4,1)) (.node 2995 (.leaf (1,3,10,4,1)) (.leaf (1,3,1,5,1)))) (.node 3089 (.leaf (1,4,3,5,1)) (.node 3109 (.leaf (2,4,7,5,1)) (.leaf (1,1,9,5,1))))))) (.node 3959 (.node 3445 (.node 3340 (.node 3325 (.leaf (2,1,10,5,1)) (.leaf (1,3,1,7,1))) (.node 3365 (.leaf (1,3,2,7,1)) (.node 3419 (.leaf (2,1,4,7,1)) (.leaf (2,4,7,7,1))))) (.node 3671 (.node 3500 (.leaf (1,3,9,7,1)) (.node 3605 (.leaf (2,1,2,8,1)) (.leaf (2,1,9,8,1)))) (.node 3763 (.leaf (2,3,2,9,1)) (.node 3914 (.leaf (1,4,8,9,1)) (.leaf (2,4,7,10,1)))))) (.node 4120 (.node 4090 (.node 4019 (.leaf (2,4,10,10,1)) (.leaf (2,4,3,11,1))) (.node 4094 (.leaf (1,3,8,11,1)) (.node 4105 (.leaf (2,4,8,11,1)) (.leaf (1,3,9,11,1))))) (.node 4250 (.node 4180 (.leaf (1,3,10,11,1)) (.node 4249 (.leaf (1,3,3,12,1)) (.leaf (1,1,8,12,1)))) (.node 4475 (.leaf (2,1,8,12,1)) (.node 4480 (.leaf (2,1,1,1,2)) (.leaf (1,3,1,1,2)))))))) (.node 5576 (.node 5090 (.node 4930 (.node 4649 (.node 4556 (.leaf (1,3,4,1,2)) (.leaf (2,3,6,1,2))) (.node 4751 (.leaf (2,4,1,2,2)) (.node 4768 (.leaf (2,3,8,2,2)) (.leaf (1,4,9,2,2))))) (.node 5044 (.node 4975 (.leaf (1,3,9,3,2)) (.node 4990 (.leaf (1,3,1,4,2)) (.leaf (1,3,2,4,2)))) (.node 5045 (.leaf (1,1,6,4,2)) (.node 5059 (.leaf (2,1,6,4,2)) (.leaf (1,1,7,4,2)))))) (.node 5471 (.node 5144 (.node 5095 (.leaf (2,1,9,4,2)) (.leaf (1,3,9,4,2))) (.node 5185 (.leaf (2,4,1,5,2)) (.node 5249 (.leaf (1,3,4,5,2)) (.leaf (2,4,8,5,2))))) (.node 5489 (.node 5474 (.leaf (2,3,1,7,2)) (.node 5485 (.leaf (2,4,1,7,2)) (.leaf (1,3,2,7,2)))) (.node 5519 (.leaf (2,4,2,7,2)) (.node 5555 (.leaf (2,4,4,7,2)) (.leaf (2,1,7,7,2))))))) (.node 6250 (.node 5809 (.node 5669 (.node 5594 (.leaf (2,3,8,7,2)) (.leaf (2,4,9,7,2))) (.node 5743 (.leaf (2,4,3,8,2)) (.node 5750 (.leaf (1,4,8,8,2)) (.leaf (2,1,9,8,2))))) (.node 5968 (.node 5875 (.leaf (1,1,2,9,2)) (.node 5905 (.leaf (1,3,6,9,2)) (.leaf (1,3,8,9,2)))) (.node 6085 (.leaf (1,4,1,10,2)) (.node 6199 (.leaf (1,3,9,10,2)) (.leaf (1,1,6,11,2)))))) (.node 6625 (.node 6269 (.node 6259 (.leaf (1,3,9,11,2)) (.leaf (1,1,10,11,2))) (.node 6389 (.leaf (2,4,10,11,2)) (.node 6395 (.leaf (2,4,7,12,2)) (.leaf (2,1,8,12,2))))) (.node 6800 (.node 6659 (.leaf (1,3,1,1,3)) (.node 6764 (.leaf (2,4,3,1,3)) (.leaf (2,4,10,1,3)))) (.node 6839 (.leaf (2,1,2,2,3)) (.node 6905 (.leaf (2,4,4,2,3)) (.leaf (2,1,9,2,3))))))))) (.node 9970 (.node 8125 (.node 7690 (.node 7255 (.node 7226 (.node 6985 (.leaf (2,3,9,2,3)) (.leaf (1,3,3,3,3))) (.node 7240 (.leaf (2,3,8,4,3)) (.node 7243 (.leaf (1,3,9,4,3)) (.leaf (1,4,9,4,3))))) (.node 7390 (.node 7324 (.leaf (1,3,10,4,3)) (.node 7364 (.leaf (1,1,4,5,3)) (.leaf (2,4,6,5,3)))) (.node 7400 (.leaf (1,3,8,5,3)) (.node 7409 (.leaf (2,1,9,5,3)) (.leaf (2,4,9,5,3)))))) (.node 7829 (.node 7730 (.node 7708 (.leaf (1,3,6,7,3)) (.leaf (1,4,7,7,3))) (.node 7754 (.leaf (2,1,9,7,3)) (.node 7820 (.leaf (2,4,10,7,3)) (.leaf (2,1,4,8,3))))) (.node 7954 (.node 7850 (.leaf (2,4,4,8,3)) (.node 7919 (.leaf (2,1,6,8,3)) (.leaf (2,4,10,8,3)))) (.node 7993 (.leaf (1,1,2,9,3)) (.node 8111 (.leaf (1,4,4,9,3)) (.leaf (2,3,1,10,3))))))) (.node 8840 (.node 8395 (.node 8204 (.node 8185 (.leaf (1,3,2,10,3)) (.leaf (1,3,6,10,3))) (.node 8324 (.leaf (2,4,7,10,3)) (.node 8375 (.leaf (2,4,4,11,3)) (.leaf (2,1,8,11,3))))) (.node 8764 (.node 8449 (.leaf (1,3,9,11,3)) (.node 8473 (.leaf (1,1,2,12,3)) (.leaf (1,4,3,12,3)))) (.node 8785 (.leaf (1,1,1,1,4)) (.node 8815 (.leaf (1,3,2,1,4)) (.leaf (1,3,4,1,4)))))) (.node 9191 (.node 9050 (.node 8905 (.leaf (2,1,6,1,4)) (.leaf (1,3,10,1,4))) (.node 9145 (.leaf (2,1,9,2,4)) (.node 9175 (.leaf (1,3,4,3,4)) (.leaf (1,3,6,3,4))))) (.node 9430 (.node 9235 (.leaf (2,3,7,3,4)) (.node 9394 (.leaf (1,3,10,3,4)) (.leaf (1,1,10,4,4)))) (.node 9446 (.leaf (1,3,1,5,4)) (.node 9836 (.leaf (2,3,2,5,4)) (.leaf (2,3,6,7,4)))))))) (.node 11150 (.node 10444 (.node 10136 (.node 10031 (.node 9995 (.leaf (1,3,4,8,4)) (.leaf (2,1,6,8,4))) (.node 10040 (.leaf (2,3,8,8,4)) (.node 10105 (.leaf (2,1,9,8,4)) (.leaf (1,3,2,9,4))))) (.node 10255 (.node 10196 (.leaf (2,3,4,9,4)) (.node 10226 (.leaf (2,3,8,9,4)) (.leaf (2,3,10,9,4)))) (.node 10270 (.leaf (1,3,1,10,4)) (.node 10375 (.leaf (1,3,2,10,4)) (.leaf (1,3,9,10,4)))))) (.node 11030 (.node 10540 (.node 10514 (.leaf (1,1,3,11,4)) (.leaf (2,4,7,11,4))) (.node 10603 (.leaf (1,3,9,11,4)) (.node 10630 (.leaf (1,4,2,12,4)) (.leaf (1,3,4,12,4))))) (.node 11054 (.node 11035 (.leaf (2,1,9,1,5)) (.node 11045 (.leaf (1,3,9,1,5)) (.leaf (2,1,10,1,5)))) (.node 11084 (.leaf (2,4,10,1,5)) (.node 11114 (.leaf (2,4,1,2,5)) (.leaf (2,4,3,2,5))))))) (.node 11516 (.node 11440 (.node 11204 (.node 11189 (.leaf (2,1,6,2,5)) (.leaf (2,4,8,2,5))) (.node 11218 (.leaf (2,4,9,2,5)) (.node 11260 (.leaf (1,4,10,2,5)) (.leaf (1,3,2,3,5))))) (.node 11485 (.node 11450 (.leaf (1,3,3,4,5)) (.node 11455 (.leaf (2,1,4,4,5)) (.leaf (1,3,4,4,5)))) (.node 11504 (.leaf (1,3,6,4,5)) (.node 11515 (.leaf (2,4,7,4,5)) (.leaf (1,3,8,4,5)))))) (.node 11660 (.node 11530 (.node 11524 (.leaf (2,3,8,4,5)) (.leaf (1,1,9,4,5))) (.node 11540 (.leaf (1,3,9,4,5)) (.node 11545 (.leaf (2,1,10,4,5)) (.leaf (1,3,10,4,5))))) (.node 12073 (.node 11920 (.leaf (2,1,7,5,5)) (.node 11980 (.leaf (1,3,2,7,5)) (.leaf (1,3,6,7,5)))) (.node 12110 (.leaf (1,4,1,8,5)) (.node 12170 (.leaf (2,1,4,8,5)) (.leaf (2,1,8,8,5)))))))))) (.node 15980 (.node 14126 (.node 13189 (.node 12644 (.node 12470 (.node 12400 (.node 12395 (.leaf (1,1,4,9,5)) (.leaf (2,1,1,10,5))) (.node 12425 (.leaf (1,3,1,10,5)) (.node 12469 (.leaf (2,1,3,10,5)) (.leaf (1,1,6,10,5))))) (.node 12568 (.node 12499 (.leaf (2,1,6,10,5)) (.leaf (1,1,8,10,5))) (.node 12589 (.leaf (1,4,1,11,5)) (.node 12599 (.leaf (1,1,3,11,5)) (.leaf (2,4,3,11,5)))))) (.node 12806 (.node 12700 (.node 12685 (.leaf (2,4,6,11,5)) (.leaf (1,3,9,11,5))) (.node 12725 (.leaf (1,3,10,11,5)) (.node 12730 (.leaf (2,1,1,12,5)) (.leaf (1,3,1,12,5))))) (.node 13075 (.node 12808 (.leaf (2,3,6,12,5)) (.node 13063 (.leaf (1,4,6,12,5)) (.leaf (1,4,1,1,6)))) (.node 13094 (.leaf (1,3,2,1,6)) (.node 13109 (.leaf (2,4,3,1,6)) (.leaf (2,4,4,1,6))))))) (.node 13600 (.node 13465 (.node 13360 (.node 13274 (.leaf (1,1,10,1,6)) (.leaf (2,4,4,2,6))) (.node 13394 (.leaf (1,3,10,2,6)) (.node 13415 (.leaf (2,4,1,3,6)) (.leaf (2,1,3,3,6))))) (.node 13556 (.node 13505 (.leaf (1,3,6,3,6)) (.node 13529 (.leaf (2,1,9,3,6)) (.leaf (2,4,10,3,6)))) (.node 13564 (.leaf (2,3,1,4,6)) (.node 13570 (.leaf (1,1,2,4,6)) (.leaf (1,3,2,4,6)))))) (.node 13730 (.node 13690 (.node 13640 (.leaf (1,3,4,4,6)) (.leaf (2,1,7,4,6))) (.node 13691 (.leaf (1,3,10,4,6)) (.node 13714 (.leaf (2,3,10,4,6)) (.leaf (1,1,1,5,6))))) (.node 14080 (.node 13829 (.leaf (2,1,2,5,6)) (.node 13859 (.leaf (2,4,8,5,6)) (.leaf (2,4,10,5,6)))) (.node 14084 (.leaf (1,3,3,7,6)) (.node 14089 (.leaf (2,4,3,7,6)) (.leaf (1,1,4,7,6)))))))) (.node 15299 (.node 14584 (.node 14335 (.node 14156 (.node 14140 (.leaf (2,3,6,7,6)) (.leaf (1,3,7,7,6))) (.node 14234 (.leaf (2,3,8,7,6)) (.node 14240 (.leaf (2,4,2,8,6)) (.leaf (2,1,3,8,6))))) (.node 14480 (.node 14390 (.leaf (1,3,9,8,6)) (.node 14455 (.leaf (2,1,2,9,6)) (.leaf (1,3,6,9,6)))) (.node 14500 (.leaf (2,1,8,9,6)) (.node 14554 (.leaf (1,3,9,9,6)) (.leaf (1,1,2,10,6)))))) (.node 14830 (.node 14615 (.node 14590 (.leaf (1,1,4,10,6)) (.leaf (1,3,4,10,6))) (.node 14725 (.leaf (2,1,6,10,6)) (.node 14825 (.leaf (1,3,2,11,6)) (.leaf (2,1,9,11,6))))) (.node 15205 (.node 14921 (.leaf (1,3,9,11,6)) (.node 14989 (.leaf (2,3,4,12,6)) (.leaf (1,1,9,12,6)))) (.node 15209 (.leaf (1,3,1,1,7)) (.node 15214 (.leaf (2,4,1,1,7)) (.leaf (1,1,2,1,7))))))) (.node 15703 (.node 15509 (.node 15485 (.node 15305 (.leaf (2,4,7,1,7)) (.leaf (2,1,8,1,7))) (.node 15490 (.leaf (2,1,9,2,7)) (.node 15505 (.leaf (1,3,9,2,7)) (.leaf (1,3,10,2,7))))) (.node 15629 (.node 15530 (.leaf (2,4,10,2,7)) (.node 15538 (.leaf (2,1,1,3,7)) (.leaf (1,4,1,3,7)))) (.node 15664 (.leaf (2,4,7,3,7)) (.node 15674 (.leaf (1,1,10,3,7)) (.leaf (2,4,10,3,7)))))) (.node 15821 (.node 15730 (.node 15716 (.leaf (1,4,1,4,7)) (.leaf (2,3,2,4,7))) (.node 15770 (.leaf (1,3,3,4,7)) (.node 15785 (.leaf (2,1,6,4,7)) (.leaf (2,1,7,4,7))))) (.node 15860 (.node 15838 (.leaf (2,3,9,4,7)) (.node 15839 (.leaf (1,4,10,4,7)) (.leaf (2,4,10,4,7)))) (.node 15889 (.leaf (2,1,1,5,7)) (.node 15971 (.leaf (1,1,3,5,7)) (.leaf (2,3,8,5,7))))))))) (.node 18020 (.node 17135 (.node 16810 (.node 16535 (.node 16003 (.node 15989 (.leaf (2,1,9,5,7)) (.leaf (2,4,9,5,7))) (.node 16310 (.leaf (1,4,10,5,7)) (.node 16330 (.leaf (2,1,9,7,7)) (.leaf (1,3,10,7,7))))) (.node 16735 (.node 16540 (.leaf (2,1,2,9,7)) (.node 16720 (.leaf (1,3,2,9,7)) (.leaf (1,3,3,10,7)))) (.node 16738 (.leaf (1,3,4,10,7)) (.node 16765 (.leaf (1,4,4,10,7)) (.leaf (1,3,6,10,7)))))) (.node 16903 (.node 16850 (.node 16814 (.leaf (1,3,9,10,7)) (.leaf (2,4,9,10,7))) (.node 16870 (.leaf (2,1,1,11,7)) (.node 16874 (.leaf (1,3,2,11,7)) (.leaf (2,4,2,11,7))))) (.node 16964 (.node 16925 (.leaf (1,4,4,11,7)) (.node 16961 (.leaf (2,1,6,11,7)) (.leaf (2,3,8,11,7)))) (.node 16975 (.leaf (2,4,8,11,7)) (.node 17014 (.leaf (1,3,9,11,7)) (.leaf (1,1,1,12,7))))))) (.node 17654 (.node 17485 (.node 17350 (.node 17345 (.leaf (2,1,9,12,7)) (.leaf (2,1,1,1,8))) (.node 17365 (.leaf (1,3,1,1,8)) (.node 17380 (.leaf (1,3,2,1,8)) (.leaf (1,3,3,1,8))))) (.node 17540 (.node 17488 (.leaf (1,3,10,1,8)) (.node 17489 (.leaf (1,4,10,1,8)) (.leaf (2,4,10,1,8)))) (.node 17630 (.leaf (2,1,3,2,8)) (.node 17653 (.leaf (2,1,9,2,8)) (.leaf (1,4,10,2,8)))))) (.node 17869 (.node 17710 (.node 17698 (.leaf (2,4,10,2,8)) (.leaf (1,4,2,3,8))) (.node 17786 (.leaf (1,3,3,3,8)) (.node 17819 (.leaf (2,3,8,3,8)) (.leaf (2,4,10,3,8))))) (.node 17920 (.node 17890 (.leaf (1,1,3,4,8)) (.node 17915 (.leaf (1,3,4,4,8)) (.leaf (2,1,6,4,8)))) (.node 17966 (.leaf (1,3,6,4,8)) (.node 18010 (.leaf (2,3,9,4,8)) (.leaf (1,3,1,5,8)))))))) (.node 19046 (.node 18670 (.node 18418 (.node 18110 (.node 18059 (.leaf (2,1,2,5,8)) (.leaf (2,4,4,5,8))) (.node 18386 (.leaf (2,1,8,5,8)) (.node 18389 (.leaf (2,3,4,7,8)) (.leaf (2,4,4,7,8))))) (.node 18610 (.node 18449 (.leaf (1,4,6,7,8)) (.node 18590 (.leaf (2,4,8,7,8)) (.leaf (2,1,7,8,8)))) (.node 18619 (.leaf (1,3,8,8,8)) (.node 18620 (.leaf (1,1,9,8,8)) (.leaf (2,1,9,8,8)))))) (.node 18806 (.node 18685 (.node 18671 (.leaf (1,3,1,9,8)) (.leaf (2,3,1,9,8))) (.node 18745 (.leaf (1,3,2,9,8)) (.node 18776 (.leaf (1,3,6,9,8)) (.leaf (2,3,8,9,8))))) (.node 18955 (.node 18869 (.leaf (2,3,10,9,8)) (.node 18874 (.leaf (2,4,3,10,8)) (.leaf (1,1,4,10,8)))) (.node 18974 (.leaf (1,3,9,10,8)) (.node 19000 (.leaf (2,4,10,10,8)) (.leaf (1,3,1,11,8))))))) (.node 21760 (.node 19165 (.node 19085 (.node 19076 (.leaf (2,3,4,11,8)) (.leaf (2,3,6,11,8))) (.node 19109 (.leaf (2,1,7,11,8)) (.node 19120 (.leaf (2,4,8,11,8)) (.leaf (1,3,9,11,8))))) (.node 19280 (.node 19205 (.leaf (1,3,1,12,8)) (.node 19271 (.leaf (2,1,4,12,8)) (.leaf (2,3,8,12,8)))) (.node 21685 (.leaf (2,1,9,12,8)) (.node 21754 (.leaf (1,3,4,1,10)) (.leaf (1,1,9,1,10)))))) (.node 22064 (.node 21929 (.node 21836 (.leaf (1,3,9,1,10)) (.leaf (2,3,3,2,10))) (.node 22019 (.leaf (2,4,9,2,10)) (.node 22049 (.leaf (2,4,4,3,10)) (.leaf (2,4,6,3,10))))) (.node 22150 (.node 22085 (.leaf (2,4,7,3,10)) (.node 22138 (.leaf (2,1,9,3,10)) (.leaf (1,4,1,4,10)))) (.node 22270 (.leaf (1,3,2,4,10)) (.node 22348 (.leaf (1,3,10,4,10)) (.leaf (1,4,4,5,10))))))))))) (.node 31205 (.node 26335 (.node 24304 (.node 23305 (.node 22865 (.node 22705 (.node 22435 (.node 22391 (.leaf (1,1,6,5,10)) (.leaf (2,3,7,5,10))) (.node 22439 (.leaf (1,3,10,5,10)) (.node 22630 (.leaf (2,4,10,5,10)) (.leaf (1,3,1,7,10))))) (.node 22745 (.node 22721 (.leaf (1,3,6,7,10)) (.leaf (2,3,7,7,10))) (.node 22751 (.leaf (2,1,9,7,10)) (.node 22825 (.leaf (2,3,9,7,10)) (.leaf (1,3,3,8,10)))))) (.node 23035 (.node 22975 (.node 22930 (.leaf (2,1,6,8,10)) (.leaf (1,3,10,8,10))) (.node 22976 (.leaf (1,3,2,9,10)) (.node 23005 (.leaf (2,3,2,9,10)) (.leaf (1,3,4,9,10))))) (.node 23129 (.node 23059 (.leaf (1,3,6,9,10)) (.node 23119 (.leaf (1,1,8,9,10)) (.leaf (1,1,1,10,10)))) (.node 23231 (.leaf (2,4,1,10,10)) (.node 23254 (.leaf (2,3,8,10,10)) (.leaf (1,1,10,10,10))))))) (.node 23876 (.node 23500 (.node 23410 (.node 23398 (.leaf (1,3,2,11,10)) (.leaf (1,4,8,11,10))) (.node 23429 (.leaf (1,3,9,11,10)) (.node 23489 (.leaf (2,4,10,11,10)) (.leaf (2,4,3,12,10))))) (.node 23815 (.node 23800 (.leaf (1,3,4,12,10)) (.node 23810 (.leaf (1,3,2,1,11)) (.leaf (2,1,3,1,11)))) (.node 23830 (.leaf (1,3,3,1,11)) (.node 23861 (.leaf (1,3,4,1,11)) (.leaf (2,3,6,1,11)))))) (.node 24125 (.node 23905 (.node 23891 (.leaf (2,3,7,1,11)) (.leaf (2,3,8,1,11))) (.node 24020 (.leaf (1,3,9,1,11)) (.node 24115 (.leaf (2,1,6,2,11)) (.leaf (1,3,1,3,11))))) (.node 24235 (.node 24130 (.leaf (2,1,2,3,11)) (.node 24215 (.leaf (1,3,2,3,11)) (.leaf (2,1,8,3,11)))) (.node 24251 (.leaf (1,3,9,3,11)) (.node 24281 (.leaf (2,3,10,3,11)) (.leaf (2,3,1,4,11)))))))) (.node 25370 (.node 24524 (.node 24410 (.node 24365 (.node 24328 (.leaf (1,1,3,4,11)) (.leaf (1,4,4,4,11))) (.node 24395 (.leaf (2,1,7,4,11)) (.node 24401 (.leaf (2,1,9,4,11)) (.leaf (2,3,9,4,11))))) (.node 24454 (.node 24418 (.leaf (2,1,10,4,11)) (.node 24439 (.leaf (1,4,10,4,11)) (.leaf (1,1,1,5,11)))) (.node 24461 (.leaf (1,1,2,5,11)) (.node 24479 (.leaf (2,3,2,5,11)) (.leaf (2,4,3,5,11)))))) (.node 25055 (.node 24554 (.node 24539 (.leaf (2,4,6,5,11)) (.leaf (2,4,7,5,11))) (.node 24956 (.leaf (2,4,8,5,11)) (.node 25031 (.leaf (2,3,2,8,11)) (.leaf (2,3,7,8,11))))) (.node 25241 (.node 25120 (.leaf (2,1,9,8,11)) (.node 25226 (.leaf (1,3,2,9,11)) (.leaf (2,3,9,9,11)))) (.node 25289 (.leaf (2,3,10,9,11)) (.node 25310 (.leaf (2,4,2,10,11)) (.leaf (2,1,4,10,11))))))) (.node 26014 (.node 25555 (.node 25465 (.node 25385 (.leaf (2,1,8,10,11)) (.leaf (2,1,9,10,11))) (.node 25481 (.leaf (1,3,3,11,11)) (.node 25513 (.leaf (2,3,4,11,11)) (.leaf (1,4,6,11,11))))) (.node 25933 (.node 25631 (.leaf (1,3,9,11,11)) (.node 25648 (.leaf (2,3,3,12,11)) (.leaf (1,4,4,12,11)))) (.node 25969 (.leaf (1,4,1,1,12)) (.node 26005 (.leaf (1,1,4,1,12)) (.leaf (1,3,6,1,12)))))) (.node 26219 (.node 26069 (.node 26065 (.leaf (1,1,7,1,12)) (.leaf (1,3,10,1,12))) (.node 26104 (.leaf (2,4,10,1,12)) (.node 26120 (.leaf (1,1,2,2,12)) (.leaf (2,1,3,2,12))))) (.node 26264 (.node 26234 (.leaf (2,4,9,2,12)) (.node 26255 (.leaf (2,4,10,2,12)) (.leaf (2,1,1,3,12)))) (.node 26276 (.leaf (2,4,1,3,12)) (.node 26290 (.leaf (2,3,2,3,12)) (.leaf (1,3,3,3,12))))))))) (.node 28490 (.node 27283 (.node 26590 (.node 26429 (.node 26375 (.node 26360 (.leaf (1,3,6,3,12)) (.leaf (2,1,8,3,12))) (.node 26419 (.leaf (2,1,9,3,12)) (.node 26425 (.leaf (1,1,1,4,12)) (.leaf (1,3,1,4,12))))) (.node 26504 (.node 26440 (.leaf (2,4,1,4,12)) (.node 26500 (.leaf (1,3,2,4,12)) (.leaf (1,3,6,4,12)))) (.node 26531 (.leaf (2,4,6,4,12)) (.node 26545 (.leaf (2,3,8,4,12)) (.leaf (1,3,9,4,12)))))) (.node 27014 (.node 26674 (.node 26624 (.leaf (1,3,1,5,12)) (.leaf (2,4,3,5,12))) (.node 26920 (.leaf (1,1,7,5,12)) (.node 26996 (.leaf (1,3,1,7,12)) (.leaf (2,3,6,7,12))))) (.node 27080 (.node 27019 (.leaf (2,4,7,7,12)) (.node 27034 (.leaf (1,1,8,7,12)) (.leaf (1,1,9,7,12)))) (.node 27124 (.leaf (2,1,1,8,12)) (.node 27215 (.leaf (1,1,4,8,12)) (.leaf (2,1,10,8,12))))))) (.node 27686 (.node 27505 (.node 27425 (.node 27295 (.leaf (1,4,3,9,12)) (.leaf (1,3,4,9,12))) (.node 27494 (.leaf (2,1,2,10,12)) (.node 27499 (.leaf (2,4,6,10,12)) (.leaf (1,1,7,10,12))))) (.node 27550 (.node 27514 (.leaf (1,3,7,10,12)) (.node 27538 (.leaf (1,1,8,10,12)) (.leaf (1,4,9,10,12)))) (.node 27574 (.leaf (1,3,10,10,12)) (.node 27656 (.leaf (1,1,1,11,12)) (.leaf (2,3,6,11,12)))))) (.node 28120 (.node 27700 (.node 27688 (.leaf (2,3,8,11,12)) (.leaf (1,4,8,11,12))) (.node 27814 (.leaf (1,3,9,11,12)) (.node 27830 (.leaf (1,1,6,12,12)) (.leaf (2,1,7,12,12))))) (.node 28205 (.node 28160 (.leaf (1,3,4,1,13)) (.node 28190 (.leaf (2,1,7,1,13)) (.leaf (2,1,9,1,13)))) (.node 28214 (.leaf (2,1,10,1,13)) (.node 28334 (.leaf (2,4,10,1,13)) (.leaf (2,4,7,2,13)))))))) (.node 29864 (.node 28835 (.node 28661 (.node 28525 (.node 28499 (.leaf (2,1,7,3,13)) (.leaf (2,4,7,3,13))) (.node 28529 (.leaf (1,3,9,3,13)) (.node 28580 (.leaf (2,4,9,3,13)) (.leaf (2,1,2,4,13))))) (.node 28700 (.node 28678 (.leaf (2,3,7,4,13)) (.node 28685 (.leaf (1,4,8,4,13)) (.leaf (2,1,9,4,13)))) (.node 28744 (.leaf (2,1,10,4,13)) (.node 28820 (.leaf (1,1,2,5,13)) (.leaf (2,1,7,5,13)))))) (.node 29246 (.node 29171 (.node 28859 (.leaf (2,1,8,5,13)) (.leaf (2,4,9,5,13))) (.node 29200 (.leaf (2,3,8,7,13)) (.node 29204 (.leaf (1,3,10,7,13)) (.leaf (2,4,10,7,13))))) (.node 29666 (.node 29270 (.leaf (2,3,2,8,13)) (.node 29390 (.leaf (2,1,4,8,13)) (.leaf (2,1,1,9,13)))) (.node 29729 (.leaf (2,3,8,10,13)) (.node 29804 (.leaf (2,4,1,11,13)) (.leaf (2,4,6,11,13))))))) (.node 30524 (.node 30254 (.node 29980 (.node 29929 (.leaf (2,4,10,11,13)) (.leaf (1,1,4,12,13))) (.node 30005 (.leaf (1,3,7,12,13)) (.node 30214 (.leaf (2,1,9,12,13)) (.leaf (1,1,1,1,14))))) (.node 30329 (.node 30259 (.leaf (2,4,3,1,14)) (.node 30314 (.leaf (1,1,4,1,14)) (.leaf (2,4,7,1,14)))) (.node 30410 (.leaf (2,4,8,1,14)) (.node 30493 (.leaf (2,1,3,2,14)) (.leaf (1,4,8,2,14)))))) (.node 30715 (.node 30590 (.node 30575 (.leaf (2,4,10,2,14)) (.leaf (2,1,3,3,14))) (.node 30655 (.leaf (2,1,4,3,14)) (.node 30670 (.leaf (1,3,8,3,14)) (.leaf (1,3,9,3,14))))) (.node 30979 (.node 30785 (.leaf (1,3,1,4,14)) (.node 30874 (.leaf (2,1,6,4,14)) (.leaf (1,1,1,5,14)))) (.node 31000 (.leaf (1,1,8,5,14)) (.node 31019 (.leaf (1,3,9,5,14)) (.leaf (2,4,10,5,14)))))))))) (.node 35950 (.node 33460 (.node 32126 (.node 31781 (.node 31586 (.node 31259 (.node 31241 (.leaf (2,1,1,7,14)) (.leaf (2,3,3,7,14))) (.node 31330 (.leaf (2,4,4,7,14)) (.node 31405 (.leaf (1,3,9,7,14)) (.leaf (1,3,3,8,14))))) (.node 31675 (.node 31618 (.leaf (2,3,4,9,14)) (.leaf (1,4,6,9,14))) (.node 31678 (.leaf (1,3,10,9,14)) (.node 31780 (.leaf (1,4,10,9,14)) (.leaf (1,3,6,10,14)))))) (.node 31945 (.node 31811 (.node 31783 (.leaf (2,3,6,10,14)) (.leaf (1,4,6,10,14))) (.node 31840 (.leaf (2,3,8,10,14)) (.node 31879 (.leaf (1,3,10,10,14)) (.leaf (1,1,2,11,14))))) (.node 31990 (.node 31976 (.leaf (1,3,6,11,14)) (.node 31985 (.leaf (2,3,8,11,14)) (.leaf (2,1,9,11,14)))) (.node 32000 (.leaf (1,3,9,11,14)) (.node 32039 (.leaf (2,1,10,11,14)) (.leaf (2,4,1,12,14))))))) (.node 32725 (.node 32456 (.node 32389 (.node 32381 (.leaf (2,3,7,12,14)) (.leaf (2,3,2,1,15))) (.node 32390 (.leaf (1,1,3,1,15)) (.node 32435 (.leaf (2,1,3,1,15)) (.leaf (2,1,6,1,15))))) (.node 32578 (.node 32489 (.leaf (2,3,7,1,15)) (.node 32534 (.leaf (2,4,9,1,15)) (.leaf (2,4,1,2,15)))) (.node 32695 (.leaf (1,4,4,2,15)) (.node 32705 (.leaf (1,3,1,3,15)) (.leaf (2,1,2,3,15)))))) (.node 33125 (.node 32771 (.node 32729 (.leaf (1,3,3,3,15)) (.leaf (2,4,3,3,15))) (.node 32795 (.leaf (2,3,6,3,15)) (.node 33034 (.leaf (2,1,8,3,15)) (.leaf (1,1,2,5,15))))) (.node 33164 (.node 33131 (.leaf (2,1,8,5,15)) (.node 33140 (.leaf (2,3,8,5,15)) (.leaf (2,1,9,5,15)))) (.node 33386 (.leaf (2,4,10,5,15)) (.node 33404 (.leaf (2,3,3,7,15)) (.leaf (2,4,4,7,15)))))))) (.node 34309 (.node 33793 (.node 33620 (.node 33484 (.node 33475 (.leaf (1,3,8,7,15)) (.leaf (1,3,9,7,15))) (.node 33494 (.leaf (1,1,10,7,15)) (.node 33514 (.leaf (2,4,10,7,15)) (.leaf (1,1,1,8,15))))) (.node 33701 (.node 33629 (.leaf (2,1,8,8,15)) (.node 33635 (.leaf (2,4,8,8,15)) (.leaf (2,1,9,8,15)))) (.node 33730 (.leaf (2,3,2,9,15)) (.node 33731 (.leaf (1,3,4,9,15)) (.leaf (2,3,4,9,15)))))) (.node 34019 (.node 33866 (.node 33845 (.leaf (1,4,8,9,15)) (.leaf (2,1,1,10,15))) (.node 33881 (.leaf (2,3,2,10,15)) (.node 33920 (.leaf (2,3,3,10,15)) (.leaf (2,1,6,10,15))))) (.node 34124 (.node 34121 (.leaf (2,4,1,11,15)) (.node 34123 (.leaf (2,3,8,11,15)) (.leaf (1,4,8,11,15)))) (.node 34279 (.leaf (2,4,8,11,15)) (.node 34286 (.leaf (1,1,8,12,15)) (.leaf (2,3,8,12,15))))))) (.node 35081 (.node 34760 (.node 34616 (.node 34529 (.leaf (1,1,10,12,15)) (.leaf (2,4,2,1,16))) (.node 34639 (.leaf (2,3,8,1,16)) (.node 34648 (.leaf (1,1,10,1,16)) (.leaf (1,4,10,1,16))))) (.node 34835 (.node 34781 (.leaf (2,1,7,2,16)) (.node 34814 (.leaf (2,3,8,2,16)) (.leaf (2,4,10,2,16)))) (.node 34841 (.leaf (2,1,1,3,16)) (.node 34934 (.leaf (2,3,1,3,16)) (.leaf (2,4,7,3,16)))))) (.node 35534 (.node 35090 (.node 35083 (.leaf (2,3,6,4,16)) (.leaf (1,4,6,4,16))) (.node 35119 (.leaf (2,1,7,4,16)) (.node 35285 (.leaf (1,1,9,4,16)) (.leaf (2,1,9,5,16))))) (.node 35659 (.node 35575 (.leaf (2,4,3,7,16)) (.node 35639 (.leaf (1,3,6,7,16)) (.leaf (2,4,10,7,16)))) (.node 35756 (.leaf (1,1,1,8,16)) (.node 35860 (.leaf (2,3,7,8,16)) (.leaf (1,3,3,9,16))))))))) (.node 38015 (.node 37003 (.node 36326 (.node 36020 (.node 35995 (.node 35965 (.leaf (1,3,9,9,16)) (.leaf (1,3,10,9,16))) (.node 36004 (.leaf (1,3,1,10,16)) (.node 36019 (.leaf (1,1,2,10,16)) (.leaf (1,1,3,10,16))))) (.node 36260 (.node 36100 (.leaf (2,1,3,10,16)) (.node 36184 (.leaf (1,3,8,10,16)) (.leaf (1,1,3,11,16)))) (.node 36275 (.leaf (2,1,8,11,16)) (.node 36280 (.leaf (2,1,9,11,16)) (.leaf (1,3,9,11,16)))))) (.node 36823 (.node 36416 (.node 36350 (.leaf (2,3,1,12,16)) (.leaf (2,1,3,12,16))) (.node 36431 (.leaf (2,3,7,12,16)) (.node 36689 (.leaf (2,3,8,12,16)) (.leaf (2,4,3,1,17))))) (.node 36944 (.node 36838 (.leaf (1,4,1,2,17)) (.node 36899 (.leaf (1,4,2,2,17)) (.leaf (2,4,6,2,17)))) (.node 36989 (.leaf (2,4,9,2,17)) (.node 37000 (.leaf (2,4,1,3,17)) (.leaf (1,3,2,3,17))))))) (.node 37760 (.node 37220 (.node 37124 (.node 37075 (.leaf (1,4,2,3,17)) (.leaf (1,3,7,3,17))) (.node 37150 (.leaf (2,4,10,3,17)) (.node 37165 (.leaf (1,3,1,4,17)) (.leaf (1,3,2,4,17))))) (.node 37406 (.node 37385 (.leaf (2,1,6,4,17)) (.node 37390 (.leaf (2,1,6,5,17)) (.leaf (1,3,6,5,17)))) (.node 37421 (.leaf (2,3,7,5,17)) (.node 37454 (.leaf (2,3,8,5,17)) (.leaf (2,4,10,5,17)))))) (.node 37835 (.node 37784 (.node 37780 (.leaf (2,1,9,7,17)) (.leaf (1,3,10,7,17))) (.node 37819 (.leaf (2,4,10,7,17)) (.node 37825 (.leaf (1,1,2,8,17)) (.leaf (1,3,2,8,17))))) (.node 37949 (.node 37879 (.leaf (2,1,3,8,17)) (.node 37910 (.leaf (1,1,6,8,17)) (.leaf (2,1,8,8,17)))) (.node 37991 (.leaf (2,4,10,8,17)) (.node 38005 (.leaf (2,3,2,9,17)) (.leaf (1,3,3,9,17)))))))) (.node 39298 (.node 38495 (.node 38185 (.node 38110 (.node 38020 (.leaf (2,1,4,9,17)) (.leaf (1,3,4,9,17))) (.node 38140 (.leaf (1,3,10,9,17)) (.node 38165 (.leaf (1,3,1,10,17)) (.leaf (2,1,3,10,17))))) (.node 38305 (.node 38215 (.leaf (1,3,4,10,17)) (.node 38219 (.leaf (1,3,6,10,17)) (.leaf (2,4,6,10,17)))) (.node 38381 (.leaf (1,3,1,11,17)) (.node 38429 (.leaf (2,3,6,11,17)) (.leaf (2,4,9,11,17)))))) (.node 38906 (.node 38585 (.node 38576 (.leaf (2,1,3,12,17)) (.leaf (2,3,8,12,17))) (.node 38591 (.leaf (2,1,9,12,17)) (.node 38809 (.leaf (2,3,9,12,17)) (.leaf (1,1,2,1,18))))) (.node 38929 (.node 38920 (.leaf (2,3,8,1,18)) (.node 38923 (.leaf (1,3,9,1,18)) (.leaf (1,4,9,1,18)))) (.node 39043 (.leaf (1,1,10,1,18)) (.node 39235 (.leaf (1,4,6,2,18)) (.leaf (1,3,8,3,18))))))) (.node 40060 (.node 39583 (.node 39370 (.node 39340 (.leaf (1,4,1,4,18)) (.leaf (1,3,4,4,18))) (.node 39478 (.leaf (1,3,6,4,18)) (.node 39499 (.leaf (1,4,2,5,18)) (.leaf (1,1,4,5,18))))) (.node 39820 (.node 39589 (.leaf (1,4,9,5,18)) (.node 39790 (.leaf (1,1,10,5,18)) (.leaf (1,3,1,7,18)))) (.node 39835 (.leaf (1,3,3,7,18)) (.node 39865 (.leaf (1,3,4,7,18)) (.leaf (1,3,6,7,18)))))) (.node 40415 (.node 40135 (.node 40091 (.leaf (1,3,8,8,18)) (.leaf (2,3,10,8,18))) (.node 40240 (.leaf (1,3,2,9,18)) (.node 40393 (.leaf (1,3,9,9,18)) (.leaf (1,4,8,10,18))))) (.node 40570 (.node 40420 (.leaf (2,1,10,10,18)) (.node 40495 (.leaf (1,3,10,10,18)) (.leaf (1,3,4,11,18)))) (.node 40745 (.leaf (1,3,9,11,18)) (.node 40751 (.leaf (2,1,10,12,18)) (.leaf (2,3,10,12,18))))))))))))

set_option maxRecDepth 100000 in
private def t8 : Tree :=
  (.node 22003 (.node 11324 (.node 6343 (.node 4574 (.node 3374 (.node 2804 (.node 2714 (.leaf (1,1,7,1,1)) (.node 2759 (.leaf (2,4,4,3,1)) (.leaf (2,4,7,3,1)))) (.node 2999 (.node 2870 (.leaf (2,4,10,3,1)) (.leaf (2,1,4,4,1))) (.node 3119 (.leaf (2,4,1,5,1)) (.leaf (2,4,9,5,1))))) (.node 4244 (.node 3494 (.leaf (2,4,4,7,1)) (.node 3989 (.leaf (2,4,1,8,1)) (.leaf (2,4,1,11,1)))) (.node 4289 (.node 4288 (.leaf (2,4,7,12,1)) (.leaf (1,4,10,12,1))) (.node 4504 (.leaf (2,4,10,12,1)) (.leaf (1,1,3,1,2)))))) (.node 4934 (.node 4721 (.node 4589 (.leaf (2,4,7,1,2)) (.node 4679 (.leaf (2,4,8,1,2)) (.leaf (2,4,3,2,2)))) (.node 4814 (.node 4804 (.leaf (2,3,6,2,2)) (.leaf (1,1,1,3,2))) (.node 4918 (.leaf (2,4,1,3,2)) (.leaf (1,4,8,3,2))))) (.node 5834 (.node 4949 (.leaf (2,4,9,3,2)) (.node 5519 (.leaf (2,4,10,3,2)) (.leaf (2,4,4,7,2)))) (.node 5990 (.node 5938 (.leaf (2,4,3,9,2)) (.leaf (1,4,10,9,2))) (.node 6290 (.leaf (2,1,3,10,2)) (.leaf (2,1,1,12,2))))))) (.node 8144 (.node 7154 (.node 6674 (.node 6434 (.leaf (1,4,4,12,2)) (.node 6659 (.leaf (2,4,10,12,2)) (.leaf (2,4,3,1,3)))) (.node 6914 (.node 6719 (.leaf (2,4,4,1,3)) (.leaf (2,4,7,1,3))) (.node 7040 (.leaf (2,4,9,2,3)) (.leaf (2,1,7,3,3))))) (.node 7664 (.node 7240 (.leaf (2,4,3,4,3)) (.node 7619 (.leaf (1,3,9,4,3)) (.leaf (2,4,1,7,3)))) (.node 7784 (.node 7739 (.leaf (2,4,4,7,3)) (.leaf (2,4,9,7,3))) (.node 8066 (.leaf (2,4,1,8,3)) (.leaf (2,3,9,9,3)))))) (.node 8951 (.node 8489 (.node 8309 (.leaf (2,4,3,10,3)) (.node 8384 (.leaf (2,4,3,11,3)) (.leaf (2,4,8,11,3)))) (.node 8579 (.node 8510 (.leaf (2,4,4,12,3)) (.leaf (2,1,6,12,3))) (.node 8840 (.leaf (2,4,10,12,3)) (.leaf (2,1,6,1,4))))) (.node 9569 (.node 9275 (.node 8969 (.leaf (2,3,2,2,4)) (.leaf (2,4,3,2,4))) (.node 9515 (.leaf (2,1,2,4,4)) (.leaf (2,1,7,5,4)))) (.node 11029 (.node 10601 (.leaf (2,4,10,5,4)) (.leaf (2,3,2,12,4))) (.node 11204 (.leaf (1,1,9,1,5)) (.leaf (2,4,9,2,5)))))))) (.node 15584 (.node 13724 (.node 13175 (.node 12044 (.node 11939 (.leaf (2,4,6,3,5)) (.node 12014 (.leaf (2,4,3,7,5)) (.leaf (2,4,8,7,5)))) (.node 13100 (.node 12869 (.leaf (2,4,10,7,5)) (.leaf (2,4,10,12,5))) (.node 13145 (.leaf (2,1,4,1,6)) (.leaf (2,1,7,1,6))))) (.node 13364 (.node 13199 (.leaf (2,1,9,1,6)) (.node 13349 (.leaf (2,4,10,1,6)) (.leaf (2,4,9,2,6)))) (.node 13439 (.node 13424 (.leaf (2,4,10,2,6)) (.leaf (2,4,3,3,6))) (.node 13499 (.leaf (2,4,4,3,6)) (.leaf (2,4,8,3,6)))))) (.node 14480 (.node 14143 (.node 13799 (.leaf (2,4,1,5,6)) (.node 14066 (.leaf (2,4,6,5,6)) (.leaf (2,3,2,7,6)))) (.node 14239 (.node 14144 (.leaf (1,4,7,7,6)) (.leaf (2,4,7,7,6))) (.node 14336 (.leaf (1,1,3,8,6)) (.leaf (2,3,9,8,6))))) (.node 15334 (.node 15014 (.node 14495 (.leaf (2,1,8,9,6)) (.leaf (2,1,9,9,6))) (.node 15239 (.leaf (2,4,10,12,6)) (.leaf (2,4,3,1,7)))) (.node 15380 (.node 15344 (.leaf (1,1,10,1,7)) (.leaf (2,4,10,1,7))) (.node 15494 (.leaf (2,1,2,2,7)) (.leaf (2,4,9,2,7))))))) (.node 17534 (.node 16460 (.node 15734 (.node 15629 (.leaf (2,4,4,3,7)) (.node 15659 (.leaf (2,4,7,3,7)) (.leaf (2,4,9,3,7)))) (.node 16190 (.node 15974 (.leaf (2,4,3,4,7)) (.leaf (2,4,8,5,7))) (.node 16390 (.leaf (2,1,1,7,7)) (.leaf (1,3,3,8,7))))) (.node 17159 (.node 16619 (.leaf (2,1,8,8,7)) (.node 16769 (.leaf (2,4,7,9,7)) (.leaf (2,4,6,10,7)))) (.node 17384 (.node 17354 (.leaf (2,4,10,12,7)) (.leaf (2,4,1,1,8))) (.node 17399 (.leaf (2,4,3,1,8)) (.leaf (2,4,4,1,8)))))) (.node 18880 (.node 18134 (.node 17624 (.leaf (2,4,2,2,8)) (.node 17684 (.leaf (2,4,8,2,8)) (.leaf (2,4,1,3,8)))) (.node 18704 (.node 18479 (.leaf (2,4,9,5,8)) (.leaf (2,4,10,7,8))) (.node 18755 (.leaf (2,4,3,9,8)) (.leaf (2,1,7,9,8))))) (.node 19304 (.node 19213 (.node 19139 (.leaf (1,3,4,10,8)) (.leaf (2,4,10,11,8))) (.node 19250 (.leaf (1,4,4,12,8)) (.leaf (2,1,7,12,8)))) (.node 21779 (.node 21689 (.leaf (2,4,10,12,8)) (.leaf (2,4,4,1,10))) (.node 21989 (.leaf (2,4,10,1,10)) (.leaf (2,4,2,3,10))))))))) (.node 30359 (.node 26330 (.node 24044 (.node 22730 (.node 22139 (.node 22064 (.leaf (1,4,3,3,10)) (.node 22100 (.leaf (2,4,7,3,10)) (.leaf (2,1,10,3,10)))) (.node 22424 (.node 22409 (.leaf (2,4,1,4,10)) (.leaf (2,4,8,5,10))) (.node 22634 (.leaf (2,4,9,5,10)) (.leaf (2,4,1,7,10))))) (.node 23548 (.node 23455 (.leaf (2,1,8,7,10)) (.node 23525 (.leaf (1,3,1,12,10)) (.leaf (2,1,6,12,10)))) (.node 23876 (.node 23594 (.leaf (1,4,7,12,10)) (.leaf (2,4,10,12,10))) (.node 24029 (.leaf (2,3,7,1,11)) (.leaf (2,4,6,2,11)))))) (.node 25934 (.node 24779 (.node 24089 (.leaf (2,4,7,2,11)) (.node 24554 (.leaf (2,4,10,2,11)) (.leaf (2,4,8,5,11)))) (.node 25100 (.node 24845 (.leaf (2,4,1,7,11)) (.leaf (2,1,6,7,11))) (.node 25670 (.leaf (2,1,1,9,11)) (.leaf (2,1,6,12,11))))) (.node 26099 (.node 26024 (.leaf (2,4,1,1,12)) (.node 26054 (.leaf (2,4,7,1,12)) (.leaf (2,4,9,1,12)))) (.node 26219 (.node 26204 (.leaf (2,4,1,2,12)) (.leaf (2,4,8,2,12))) (.node 26294 (.leaf (2,4,9,2,12)) (.leaf (2,4,3,3,12))))))) (.node 28324 (.node 27659 (.node 27059 (.node 26429 (.leaf (2,1,6,3,12)) (.node 26969 (.leaf (2,4,1,4,12)) (.leaf (2,4,4,7,12)))) (.node 27455 (.node 27365 (.leaf (2,4,10,7,12)) (.leaf (2,1,9,9,12))) (.node 27545 (.leaf (2,1,4,10,12)) (.leaf (2,1,10,10,12))))) (.node 28123 (.node 27748 (.leaf (2,4,6,11,12)) (.node 27884 (.leaf (1,4,1,12,12)) (.leaf (2,4,10,12,12)))) (.node 28288 (.node 28214 (.leaf (1,4,4,1,13)) (.leaf (2,4,10,1,13))) (.node 28289 (.leaf (1,4,4,2,13)) (.leaf (2,4,4,2,13)))))) (.node 29480 (.node 28874 (.node 28544 (.leaf (1,1,7,2,13)) (.node 28574 (.leaf (2,4,10,3,13)) (.leaf (2,4,1,4,13)))) (.node 29189 (.node 29144 (.leaf (2,4,10,5,13)) (.leaf (2,4,6,7,13))) (.node 29479 (.leaf (2,4,9,7,13)) (.leaf (1,1,7,9,13))))) (.node 30029 (.node 29564 (.node 29525 (.leaf (2,1,7,9,13)) (.leaf (2,1,10,9,13))) (.node 29795 (.leaf (2,4,1,10,13)) (.leaf (2,1,6,11,13)))) (.node 30299 (.node 30254 (.leaf (2,4,10,12,13)) (.leaf (2,4,3,1,14))) (.node 30344 (.leaf (2,4,6,1,14)) (.leaf (2,4,9,1,14)))))))) (.node 36464 (.node 33404 (.node 32369 (.node 30929 (.node 30434 (.leaf (2,4,10,1,14)) (.node 30509 (.leaf (2,4,4,2,14)) (.leaf (2,4,9,2,14)))) (.node 31565 (.node 31489 (.leaf (2,4,4,5,14)) (.leaf (1,1,9,8,14))) (.node 32174 (.leaf (2,1,3,9,14)) (.leaf (2,4,10,12,14))))) (.node 32834 (.node 32645 (.leaf (2,4,1,1,15)) (.node 32789 (.leaf (2,1,9,2,15)) (.leaf (2,4,7,3,15)))) (.node 33065 (.node 32936 (.leaf (2,4,10,3,15)) (.leaf (2,3,6,4,15))) (.node 33134 (.leaf (2,1,4,5,15)) (.leaf (2,4,8,5,15)))))) (.node 34766 (.node 34094 (.node 33479 (.leaf (2,4,4,7,15)) (.node 33710 (.leaf (2,4,9,7,15)) (.leaf (2,1,3,9,15)))) (.node 34504 (.node 34319 (.leaf (2,4,6,11,15)) (.leaf (2,4,10,12,15))) (.node 34535 (.leaf (1,1,1,1,16)) (.leaf (2,1,3,1,16))))) (.node 35594 (.node 35309 (.node 34769 (.leaf (2,3,7,2,16)) (.leaf (2,4,7,2,16))) (.node 35549 (.leaf (2,4,10,5,16)) (.leaf (2,4,4,7,16)))) (.node 36433 (.node 35659 (.leaf (2,4,7,7,16)) (.leaf (1,1,1,8,16))) (.node 36439 (.leaf (1,4,8,12,16)) (.leaf (1,1,9,12,16))))))) (.node 38609 (.node 37394 (.node 37019 (.node 36739 (.leaf (2,4,10,12,16)) (.node 36959 (.leaf (1,1,7,1,17)) (.leaf (2,4,10,2,17)))) (.node 37099 (.node 37079 (.leaf (2,4,3,3,17)) (.leaf (2,4,7,3,17))) (.node 37109 (.leaf (1,1,9,3,17)) (.leaf (2,4,9,3,17))))) (.node 37760 (.node 37670 (.leaf (2,4,6,5,17)) (.node 37679 (.leaf (2,1,3,7,17)) (.leaf (2,4,3,7,17)))) (.node 38279 (.node 38045 (.leaf (2,1,9,7,17)) (.leaf (2,1,6,9,17))) (.node 38414 (.leaf (2,4,10,10,17)) (.leaf (2,4,8,11,17)))))) (.node 39509 (.node 39059 (.node 38849 (.leaf (2,4,10,12,17)) (.node 38999 (.leaf (2,4,4,1,18)) (.leaf (2,4,3,2,18)))) (.node 39254 (.node 39134 (.leaf (2,4,7,2,18)) (.leaf (2,4,1,3,18))) (.node 39500 (.leaf (2,4,9,3,18)) (.leaf (2,1,4,5,18))))) (.node 39899 (.node 39794 (.node 39554 (.leaf (2,4,4,5,18)) (.leaf (2,4,7,5,18))) (.node 39824 (.leaf (2,4,1,7,18)) (.leaf (2,4,3,7,18)))) (.node 40409 (.node 40160 (.leaf (2,4,8,7,18)) (.leaf (2,1,4,9,18))) (.node 40499 (.leaf (2,4,9,10,18)) (.leaf (2,4,4,11,18))))))))))

set_option maxRecDepth 100000 in
private def t9 : Tree :=
  (.node 22274 (.node 11653 (.node 6629 (.node 4154 (.node 3134 (.node 2458 (.node 2369 (.node 2354 (.leaf (2,4,1,1,1)) (.node 2368 (.leaf (2,4,2,1,1)) (.leaf (1,4,3,1,1)))) (.node 2434 (.node 2384 (.leaf (2,4,3,1,1)) (.leaf (2,4,4,1,1))) (.node 2449 (.leaf (1,1,8,1,1)) (.leaf (1,1,9,1,1))))) (.node 2689 (.node 2623 (.node 2474 (.leaf (1,4,9,1,1)) (.leaf (2,4,10,1,1))) (.node 2624 (.leaf (1,4,9,2,1)) (.leaf (2,4,9,2,1)))) (.node 2759 (.node 2714 (.leaf (1,1,3,3,1)) (.leaf (2,4,4,3,1))) (.node 2954 (.leaf (2,4,7,3,1)) (.leaf (2,4,9,4,1)))))) (.node 3599 (.node 3439 (.node 3329 (.leaf (2,4,10,5,1)) (.node 3419 (.leaf (2,4,1,7,1)) (.leaf (2,4,7,7,1)))) (.node 3524 (.node 3463 (.leaf (1,1,9,7,1)) (.leaf (1,4,10,7,1))) (.node 3598 (.leaf (2,4,3,8,1)) (.leaf (1,4,8,8,1))))) (.node 3824 (.node 3670 (.node 3625 (.leaf (2,4,8,8,1)) (.leaf (1,3,10,8,1))) (.node 3703 (.leaf (1,3,2,9,1)) (.leaf (1,4,4,9,1)))) (.node 3958 (.node 3914 (.leaf (2,4,1,10,1)) (.leaf (2,4,7,10,1))) (.node 4123 (.leaf (1,4,10,10,1)) (.leaf (1,4,10,11,1))))))) (.node 5519 (.node 4819 (.node 4528 (.node 4480 (.leaf (2,4,1,12,1)) (.node 4484 (.leaf (1,3,1,1,2)) (.leaf (2,4,1,1,2)))) (.node 4618 (.node 4604 (.leaf (1,4,4,1,2)) (.leaf (2,4,9,1,2))) (.node 4753 (.leaf (1,4,10,1,2)) (.leaf (1,4,8,2,2))))) (.node 5179 (.node 4918 (.node 4843 (.leaf (1,1,2,3,2)) (.leaf (1,4,3,3,2))) (.node 4949 (.leaf (1,4,8,3,2)) (.leaf (2,4,10,3,2)))) (.node 5249 (.node 5189 (.leaf (1,1,4,5,2)) (.leaf (2,4,4,5,2))) (.node 5264 (.leaf (2,4,8,5,2)) (.leaf (2,4,9,5,2)))))) (.node 5890 (.node 5594 (.node 5549 (.node 5548 (.leaf (2,4,4,7,2)) (.leaf (1,4,6,7,2))) (.node 5576 (.leaf (2,4,6,7,2)) (.leaf (2,3,8,7,2)))) (.node 5714 (.node 5639 (.leaf (2,4,9,7,2)) (.leaf (2,4,1,8,2))) (.node 5744 (.leaf (2,4,6,8,2)) (.leaf (2,4,8,8,2))))) (.node 6179 (.node 6140 (.node 5984 (.leaf (1,3,7,9,2)) (.leaf (2,4,2,10,2))) (.node 6164 (.leaf (2,1,2,11,2)) (.leaf (2,4,3,11,2)))) (.node 6403 (.node 6253 (.leaf (2,4,4,11,2)) (.leaf (1,4,9,11,2))) (.node 6418 (.leaf (1,4,8,12,2)) (.leaf (1,4,9,12,2)))))))) (.node 8209 (.node 7363 (.node 6839 (.node 6731 (.node 6643 (.leaf (2,4,1,1,3)) (.node 6719 (.leaf (1,4,2,1,3)) (.leaf (2,4,7,1,3)))) (.node 6824 (.node 6734 (.leaf (2,3,8,1,3)) (.leaf (2,4,8,1,3))) (.node 6830 (.leaf (2,4,3,2,3)) (.leaf (2,1,4,2,3))))) (.node 7094 (.node 7049 (.node 6989 (.leaf (2,4,4,2,3)) (.leaf (2,4,3,3,3))) (.node 7079 (.leaf (2,4,7,3,3)) (.leaf (2,4,9,3,3)))) (.node 7159 (.node 7144 (.leaf (2,4,10,3,3)) (.leaf (1,1,3,4,3))) (.node 7289 (.leaf (1,1,4,4,3)) (.leaf (2,4,1,5,3)))))) (.node 7739 (.node 7423 (.node 7394 (.node 7378 (.leaf (1,4,6,5,3)) (.leaf (1,4,7,5,3))) (.node 7400 (.leaf (2,4,8,5,3)) (.leaf (2,1,9,5,3)))) (.node 7693 (.node 7618 (.leaf (1,4,10,5,3)) (.leaf (1,4,1,7,3))) (.node 7723 (.leaf (1,4,6,7,3)) (.leaf (1,4,8,7,3))))) (.node 7910 (.node 7774 (.node 7744 (.leaf (2,4,9,7,3)) (.leaf (1,1,10,7,3))) (.node 7829 (.leaf (1,1,1,8,3)) (.leaf (2,4,4,8,3)))) (.node 8054 (.node 7993 (.leaf (2,1,10,8,3)) (.leaf (1,4,4,9,3))) (.node 8080 (.leaf (2,4,8,9,3)) (.leaf (1,3,10,9,3))))))) (.node 9553 (.node 9056 (.node 8434 (.node 8323 (.leaf (1,1,8,10,3)) (.node 8414 (.leaf (1,4,4,11,3)) (.leaf (2,4,10,11,3)))) (.node 8954 (.node 8474 (.leaf (1,1,1,12,3)) (.leaf (2,4,3,12,3))) (.node 8960 (.leaf (2,4,2,2,4)) (.leaf (2,1,3,2,4))))) (.node 9265 (.node 9139 (.node 9073 (.leaf (2,3,9,2,4)) (.leaf (1,4,10,2,4))) (.node 9223 (.leaf (1,1,4,3,4)) (.leaf (1,4,9,3,4)))) (.node 9358 (.node 9344 (.leaf (1,3,1,4,4)) (.leaf (2,4,6,4,4))) (.node 9388 (.leaf (1,4,7,4,4)) (.leaf (1,4,9,4,4)))))) (.node 11099 (.node 10084 (.node 9835 (.node 9784 (.leaf (1,4,9,5,4)) (.leaf (1,1,3,7,4))) (.node 10033 (.leaf (1,3,6,7,4)) (.leaf (1,4,8,8,4)))) (.node 10609 (.node 10384 (.leaf (1,1,1,9,4)) (.leaf (1,1,10,10,4))) (.node 10691 (.leaf (1,1,3,12,4)) (.leaf (2,3,8,12,4))))) (.node 11419 (.node 11354 (.node 11189 (.leaf (2,4,2,2,5)) (.leaf (2,4,8,2,5))) (.node 11368 (.leaf (2,4,8,3,5)) (.leaf (1,4,9,3,5)))) (.node 11443 (.node 11429 (.leaf (1,1,2,4,5)) (.leaf (2,4,2,4,5))) (.node 11489 (.leaf (1,4,3,4,5)) (.leaf (2,4,6,4,5))))))))) (.node 15989 (.node 14189 (.node 13168 (.node 12409 (.node 12043 (.node 11938 (.leaf (1,4,6,5,5)) (.node 11998 (.leaf (1,4,3,7,5)) (.leaf (1,4,7,7,5)))) (.node 12208 (.node 12070 (.leaf (1,4,10,7,5)) (.leaf (1,3,1,8,5))) (.node 12238 (.leaf (1,4,10,8,5)) (.leaf (1,4,1,9,5))))) (.node 12680 (.node 12644 (.node 12524 (.leaf (1,1,2,10,5)) (.leaf (2,4,9,10,5))) (.node 12674 (.leaf (2,4,6,11,5)) (.leaf (2,4,8,11,5)))) (.node 13064 (.node 12689 (.leaf (2,1,9,11,5)) (.leaf (2,4,9,11,5))) (.node 13108 (.leaf (2,4,1,1,6)) (.leaf (1,4,4,1,6)))))) (.node 13670 (.node 13349 (.node 13273 (.leaf (1,4,8,1,6)) (.node 13304 (.leaf (1,4,4,2,6)) (.leaf (2,4,6,2,6)))) (.node 13469 (.node 13439 (.leaf (2,4,9,2,6)) (.leaf (2,4,4,3,6))) (.node 13475 (.leaf (2,4,6,3,6)) (.leaf (2,1,7,3,6))))) (.node 13858 (.node 13826 (.node 13799 (.leaf (2,1,9,4,6)) (.leaf (2,4,6,5,6))) (.node 13844 (.leaf (2,3,8,5,6)) (.leaf (2,4,9,5,6)))) (.node 14084 (.node 14068 (.leaf (1,4,10,5,6)) (.leaf (1,4,2,7,6))) (.node 14129 (.leaf (2,4,3,7,6)) (.leaf (2,4,6,7,6))))))) (.node 15239 (.node 14705 (.node 14249 (.node 14218 (.leaf (2,4,10,7,6)) (.node 14234 (.leaf (1,4,1,8,6)) (.leaf (2,4,2,8,6)))) (.node 14315 (.node 14293 (.leaf (2,4,3,8,6)) (.leaf (1,4,6,8,6))) (.node 14579 (.leaf (2,1,8,8,6)) (.leaf (2,4,3,10,6))))) (.node 14849 (.node 14779 (.node 14759 (.leaf (2,1,1,11,6)) (.leaf (2,4,4,11,6))) (.node 14789 (.leaf (1,1,6,11,6)) (.leaf (2,4,6,11,6)))) (.node 14924 (.node 14909 (.leaf (2,4,10,11,6)) (.leaf (2,4,3,12,6))) (.node 14984 (.leaf (2,4,4,12,6)) (.leaf (2,4,8,12,6)))))) (.node 15664 (.node 15538 (.node 15418 (.node 15254 (.leaf (2,4,3,1,7)) (.leaf (2,4,4,1,7))) (.node 15479 (.leaf (1,4,4,2,7)) (.leaf (2,4,8,2,7)))) (.node 15584 (.node 15569 (.leaf (1,4,1,3,7)) (.leaf (2,4,3,3,7))) (.node 15614 (.leaf (2,4,4,3,7)) (.leaf (2,4,6,3,7))))) (.node 15859 (.node 15829 (.node 15824 (.leaf (1,1,10,3,7)) (.leaf (2,4,9,4,7))) (.node 15836 (.leaf (1,1,10,4,7)) (.leaf (2,3,10,4,7)))) (.node 15904 (.node 15869 (.leaf (1,1,1,5,7)) (.leaf (2,4,1,5,7))) (.node 15935 (.leaf (1,1,4,5,7)) (.leaf (2,1,6,5,7)))))))) (.node 18059 (.node 17024 (.node 16663 (.node 16289 (.node 16199 (.leaf (2,4,9,5,7)) (.node 16244 (.leaf (2,4,1,7,7)) (.leaf (2,4,4,7,7)))) (.node 16334 (.node 16303 (.leaf (2,4,7,7,7)) (.leaf (1,4,8,7,7))) (.node 16633 (.leaf (2,4,10,7,7)) (.leaf (1,4,8,9,7))))) (.node 16858 (.node 16828 (.node 16699 (.leaf (1,4,10,9,7)) (.leaf (1,1,2,10,7))) (.node 16829 (.leaf (1,4,10,10,7)) (.leaf (2,4,10,10,7)))) (.node 16934 (.node 16889 (.leaf (1,4,1,11,7)) (.leaf (2,4,3,11,7))) (.node 16961 (.leaf (2,4,6,11,7)) (.leaf (2,3,8,11,7)))))) (.node 17729 (.node 17155 (.node 17090 (.node 17029 (.leaf (2,4,1,12,7)) (.leaf (1,1,2,12,7))) (.node 17114 (.leaf (2,1,6,12,7)) (.leaf (2,4,7,12,7)))) (.node 17489 (.node 17399 (.leaf (1,3,10,12,7)) (.leaf (2,4,4,1,8))) (.node 17684 (.leaf (2,4,10,1,8)) (.leaf (2,4,1,3,8))))) (.node 17894 (.node 17774 (.node 17749 (.leaf (2,4,4,3,8)) (.leaf (1,1,6,3,8))) (.node 17839 (.leaf (2,4,7,3,8)) (.leaf (1,1,1,4,8)))) (.node 18028 (.node 17959 (.leaf (2,4,4,4,8)) (.leaf (1,1,9,4,8))) (.node 18058 (.leaf (1,4,2,5,8)) (.leaf (1,4,4,5,8))))))) (.node 19199 (.node 18670 (.node 18374 (.node 18149 (.leaf (2,4,4,5,8)) (.node 18344 (.leaf (2,4,10,5,8)) (.leaf (2,4,1,7,8)))) (.node 18614 (.node 18544 (.leaf (2,4,3,7,8)) (.leaf (1,1,4,8,8))) (.node 18644 (.leaf (2,4,8,8,8)) (.leaf (2,4,10,8,8))))) (.node 18943 (.node 18739 (.node 18719 (.leaf (1,3,1,9,8)) (.leaf (2,4,4,9,8))) (.node 18763 (.leaf (1,1,6,9,8)) (.leaf (1,4,7,9,8)))) (.node 18973 (.node 18949 (.leaf (1,4,8,10,8)) (.leaf (1,1,9,10,8))) (.node 19184 (.leaf (1,4,10,10,8)) (.leaf (2,4,2,12,8)))))) (.node 21929 (.node 21854 (.node 21688 (.node 19214 (.leaf (2,4,3,12,8)) (.leaf (2,4,4,12,8))) (.node 21779 (.leaf (1,4,4,1,10)) (.leaf (2,4,10,1,10)))) (.node 21899 (.node 21883 (.leaf (2,4,4,2,10)) (.leaf (1,4,6,2,10))) (.node 21920 (.leaf (2,4,7,2,10)) (.leaf (2,1,9,2,10))))) (.node 22064 (.node 22000 (.node 21989 (.leaf (2,4,9,2,10)) (.leaf (2,4,2,3,10))) (.node 22019 (.leaf (1,3,3,3,10)) (.leaf (2,4,4,3,10)))) (.node 22079 (.node 22078 (.leaf (2,4,7,3,10)) (.leaf (1,4,8,3,10))) (.node 22085 (.leaf (2,4,8,3,10)) (.leaf (2,1,9,3,10)))))))))) (.node 31919 (.node 26699 (.node 24815 (.node 23249 (.node 22933 (.node 22678 (.node 22304 (.leaf (2,4,10,4,10)) (.node 22394 (.leaf (2,4,1,5,10)) (.leaf (2,4,7,5,10)))) (.node 22834 (.node 22804 (.leaf (1,4,4,7,10)) (.leaf (1,1,2,8,10))) (.node 22894 (.leaf (1,1,4,8,10)) (.leaf (1,1,8,8,10))))) (.node 23083 (.node 22984 (.node 22969 (.leaf (1,4,10,8,10)) (.leaf (1,1,2,9,10))) (.node 23051 (.leaf (1,1,3,9,10)) (.leaf (2,3,7,9,10)))) (.node 23170 (.node 23119 (.leaf (1,4,9,9,10)) (.leaf (1,1,1,10,10))) (.node 23234 (.leaf (1,3,4,10,10)) (.leaf (2,4,8,10,10)))))) (.node 23854 (.node 23564 (.node 23369 (.leaf (2,4,9,10,10)) (.node 23489 (.leaf (2,4,6,11,10)) (.leaf (2,4,3,12,10)))) (.node 23788 (.node 23584 (.leaf (2,4,8,12,10)) (.leaf (1,1,10,12,10))) (.node 23789 (.leaf (1,4,1,1,11)) (.leaf (2,4,1,1,11))))) (.node 24154 (.node 23983 (.node 23909 (.leaf (1,1,6,1,11)) (.leaf (2,4,9,1,11))) (.node 24058 (.leaf (1,4,3,2,11)) (.leaf (1,4,8,2,11)))) (.node 24449 (.node 24410 (.leaf (1,1,4,3,11)) (.leaf (2,1,10,4,11))) (.node 24559 (.leaf (2,4,1,5,11)) (.leaf (1,1,9,5,11))))))) (.node 25573 (.node 25153 (.node 24949 (.node 24854 (.leaf (2,1,4,7,11)) (.node 24889 (.leaf (2,4,6,7,11)) (.leaf (1,1,9,7,11)))) (.node 25123 (.node 25049 (.leaf (1,1,2,8,11)) (.leaf (2,4,8,8,11))) (.node 25124 (.leaf (1,4,2,9,11)) (.leaf (2,4,2,9,11))))) (.node 25348 (.node 25204 (.node 25174 (.leaf (1,4,4,9,11)) (.leaf (1,1,6,9,11))) (.node 25340 (.leaf (1,1,8,9,11)) (.leaf (2,1,6,10,11)))) (.node 25376 (.node 25349 (.leaf (1,4,6,10,11)) (.leaf (2,4,6,10,11))) (.node 25379 (.leaf (2,3,8,10,11)) (.leaf (2,4,8,10,11)))))) (.node 26210 (.node 26039 (.node 25961 (.node 25715 (.leaf (1,4,10,11,11)) (.leaf (2,1,9,12,11))) (.node 26024 (.leaf (2,3,3,1,12)) (.leaf (2,4,7,1,12)))) (.node 26144 (.node 26068 (.leaf (2,4,8,1,12)) (.leaf (1,4,10,1,12))) (.node 26204 (.leaf (2,4,4,2,12)) (.leaf (2,4,8,2,12))))) (.node 26399 (.node 26278 (.node 26264 (.leaf (2,1,9,2,12)) (.leaf (2,4,1,3,12))) (.node 26369 (.leaf (1,4,2,3,12)) (.leaf (2,4,8,3,12)))) (.node 26635 (.node 26464 (.leaf (2,4,10,3,12)) (.leaf (1,1,4,4,12))) (.node 26684 (.leaf (1,3,4,5,12)) (.leaf (2,4,7,5,12)))))))) (.node 29143 (.node 27749 (.node 27419 (.node 27029 (.node 26729 (.leaf (2,4,8,5,12)) (.node 26969 (.leaf (2,4,10,5,12)) (.leaf (2,4,4,7,12)))) (.node 27274 (.node 27134 (.leaf (2,4,8,7,12)) (.leaf (2,4,4,8,12))) (.node 27328 (.leaf (1,1,3,9,12)) (.leaf (1,4,6,9,12))))) (.node 27509 (.node 27493 (.node 27439 (.leaf (2,4,1,10,12)) (.leaf (1,1,3,10,12))) (.node 27494 (.leaf (1,4,6,10,12)) (.leaf (2,4,6,10,12)))) (.node 27584 (.node 27583 (.leaf (2,4,7,10,12)) (.leaf (1,4,1,11,12))) (.node 27599 (.leaf (2,4,1,11,12)) (.leaf (2,4,2,11,12)))))) (.node 28334 (.node 28100 (.node 27839 (.node 27793 (.leaf (2,4,1,12,12)) (.leaf (1,4,4,12,12))) (.node 27869 (.leaf (2,4,7,12,12)) (.leaf (2,4,9,12,12)))) (.node 28169 (.node 28109 (.leaf (2,1,3,1,13)) (.leaf (2,4,3,1,13))) (.node 28259 (.leaf (2,4,7,1,13)) (.leaf (2,4,2,2,13))))) (.node 28678 (.node 28409 (.node 28379 (.leaf (2,4,7,2,13)) (.leaf (2,4,10,2,13))) (.node 28664 (.leaf (2,4,1,3,13)) (.leaf (2,4,7,4,13)))) (.node 28864 (.node 28754 (.leaf (1,4,8,4,13)) (.leaf (2,4,2,5,13))) (.node 29084 (.leaf (1,1,10,5,13)) (.leaf (2,4,2,7,13))))))) (.node 30299 (.node 29674 (.node 29324 (.node 29189 (.leaf (1,4,6,7,13)) (.node 29231 (.leaf (2,4,9,7,13)) (.leaf (2,3,1,8,13)))) (.node 29501 (.node 29338 (.leaf (2,4,7,8,13)) (.leaf (1,4,8,8,13))) (.node 29579 (.leaf (2,3,8,9,13)) (.leaf (2,4,2,10,13))))) (.node 29894 (.node 29699 (.node 29684 (.leaf (1,1,9,10,13)) (.leaf (2,4,9,10,13))) (.node 29744 (.leaf (2,4,10,10,13)) (.leaf (2,4,2,11,13)))) (.node 29984 (.node 29969 (.leaf (2,4,1,12,13)) (.leaf (2,4,6,12,13))) (.node 30254 (.leaf (2,4,7,12,13)) (.leaf (2,4,3,1,14)))))) (.node 31244 (.node 30724 (.node 30344 (.node 30314 (.leaf (2,4,6,1,14)) (.leaf (2,4,7,1,14))) (.node 30419 (.leaf (2,4,9,1,14)) (.leaf (2,4,3,2,14)))) (.node 30928 (.node 30740 (.leaf (1,1,2,4,14)) (.leaf (2,1,3,4,14))) (.node 30989 (.leaf (1,4,4,5,14)) (.leaf (2,4,8,5,14))))) (.node 31625 (.node 31304 (.node 31259 (.leaf (2,4,3,7,14)) (.leaf (2,4,4,7,14))) (.node 31514 (.leaf (2,4,7,7,14)) (.leaf (2,4,10,8,14)))) (.node 31903 (.node 31699 (.leaf (2,1,7,9,14)) (.leaf (1,1,1,10,14))) (.node 31909 (.leaf (1,4,3,11,14)) (.leaf (1,1,4,11,14))))))))) (.node 38104 (.node 34124 (.node 32819 (.node 32525 (.node 32159 (.node 31994 (.leaf (2,4,4,11,14)) (.node 32039 (.leaf (2,4,9,11,14)) (.leaf (2,4,1,12,14)))) (.node 32489 (.node 32389 (.leaf (2,4,9,12,14)) (.leaf (1,1,3,1,15))) (.node 32504 (.leaf (2,4,9,1,15)) (.leaf (2,4,10,1,15))))) (.node 32654 (.node 32564 (.node 32533 (.leaf (2,1,1,2,15)) (.leaf (1,4,1,2,15))) (.node 32653 (.leaf (2,4,3,2,15)) (.leaf (1,4,9,2,15)))) (.node 32719 (.node 32669 (.leaf (2,4,9,2,15)) (.leaf (2,4,10,2,15))) (.node 32789 (.leaf (1,1,3,3,15)) (.leaf (2,4,7,3,15)))))) (.node 33628 (.node 33374 (.node 33104 (.node 32900 (.leaf (2,4,9,3,15)) (.leaf (2,1,4,4,15))) (.node 33373 (.leaf (2,4,6,5,15)) (.leaf (1,4,2,7,15)))) (.node 33449 (.node 33403 (.leaf (2,4,2,7,15)) (.leaf (1,4,4,7,15))) (.node 33479 (.leaf (2,4,7,7,15)) (.leaf (2,4,9,7,15))))) (.node 33883 (.node 33694 (.node 33649 (.leaf (1,4,8,8,15)) (.leaf (1,1,10,8,15))) (.node 33869 (.leaf (1,1,2,9,15)) (.leaf (2,4,2,10,15)))) (.node 34031 (.node 33944 (.leaf (1,4,3,10,15)) (.leaf (2,4,7,10,15))) (.node 34049 (.leaf (2,3,2,11,15)) (.leaf (2,4,3,11,15))))))) (.node 36374 (.node 34874 (.node 34513 (.node 34214 (.leaf (2,4,8,11,15)) (.node 34229 (.leaf (2,4,3,12,15)) (.leaf (2,4,4,12,15)))) (.node 34844 (.node 34799 (.leaf (1,4,1,1,16)) (.leaf (2,4,9,2,16))) (.node 34864 (.leaf (2,4,1,3,16)) (.leaf (1,1,3,3,16))))) (.node 35264 (.node 35074 (.node 34934 (.leaf (2,4,3,3,16)) (.leaf (2,4,7,3,16))) (.node 35219 (.leaf (1,1,6,4,16)) (.leaf (2,4,4,5,16)))) (.node 35824 (.node 35504 (.leaf (2,4,7,5,16)) (.leaf (2,4,1,7,16))) (.node 36134 (.leaf (1,1,1,9,16)) (.leaf (2,4,10,10,16)))))) (.node 37099 (.node 36748 (.node 36659 (.node 36463 (.leaf (2,4,4,12,16)) (.leaf (1,4,10,12,16))) (.node 36689 (.leaf (2,4,1,1,17)) (.leaf (2,4,3,1,17)))) (.node 36914 (.node 36854 (.leaf (1,4,7,1,17)) (.leaf (2,4,3,2,17))) (.node 36958 (.leaf (2,4,7,2,17)) (.leaf (1,4,10,2,17))))) (.node 37694 (.node 37289 (.node 37229 (.leaf (1,1,9,3,17)) (.leaf (2,4,6,4,17))) (.node 37693 (.leaf (2,4,10,4,17)) (.leaf (1,4,4,7,17)))) (.node 37895 (.node 37769 (.leaf (2,4,4,7,17)) (.leaf (2,4,9,7,17))) (.node 37969 (.leaf (2,1,7,8,17)) (.leaf (1,1,1,9,17)))))))) (.node 39824 (.node 39134 (.node 38834 (.node 38434 (.node 38158 (.leaf (1,1,10,9,17)) (.node 38210 (.leaf (1,4,2,10,17)) (.leaf (2,1,6,10,17)))) (.node 38564 (.node 38444 (.leaf (1,1,10,11,17)) (.leaf (2,4,10,11,17))) (.node 38594 (.leaf (2,4,7,12,17)) (.leaf (2,4,9,12,17))))) (.node 39059 (.node 38969 (.node 38939 (.leaf (2,4,3,1,18)) (.leaf (2,4,10,1,18))) (.node 38999 (.leaf (2,4,1,2,18)) (.leaf (2,4,3,2,18)))) (.node 39089 (.node 39088 (.leaf (2,4,7,2,18)) (.leaf (1,4,9,2,18))) (.node 39104 (.leaf (2,4,9,2,18)) (.leaf (2,4,10,2,18)))))) (.node 39509 (.node 39314 (.node 39224 (.node 39145 (.leaf (2,4,1,3,18)) (.leaf (1,3,2,3,18))) (.node 39269 (.leaf (2,4,7,3,18)) (.leaf (2,4,10,3,18)))) (.node 39464 (.node 39434 (.leaf (2,4,2,4,18)) (.leaf (2,4,10,4,18))) (.node 39494 (.leaf (2,4,1,5,18)) (.leaf (2,4,3,5,18))))) (.node 39598 (.node 39554 (.node 39538 (.leaf (2,4,4,5,18)) (.leaf (1,4,6,5,18))) (.node 39569 (.leaf (2,4,7,5,18)) (.leaf (2,4,8,5,18)))) (.node 39794 (.node 39599 (.leaf (1,4,10,5,18)) (.leaf (2,4,10,5,18))) (.node 39823 (.leaf (2,4,1,7,18)) (.leaf (1,4,3,7,18))))))) (.node 40379 (.node 40084 (.node 39929 (.node 39835 (.leaf (2,4,3,7,18)) (.node 39839 (.leaf (1,3,4,7,18)) (.leaf (2,4,4,7,18)))) (.node 40024 (.node 39988 (.leaf (2,4,10,7,18)) (.leaf (1,4,3,8,18))) (.node 40034 (.leaf (1,1,6,8,18)) (.leaf (2,4,6,8,18))))) (.node 40243 (.node 40114 (.node 40094 (.leaf (1,1,10,8,18)) (.leaf (2,4,10,8,18))) (.node 40159 (.leaf (1,1,1,9,18)) (.leaf (1,1,4,9,18)))) (.node 40331 (.node 40259 (.leaf (1,4,9,9,18)) (.leaf (2,4,10,9,18))) (.node 40333 (.leaf (2,3,4,10,18)) (.leaf (1,4,4,10,18)))))) (.node 40589 (.node 40484 (.node 40408 (.node 40394 (.leaf (2,4,7,10,18)) (.leaf (2,4,8,10,18))) (.node 40424 (.leaf (1,4,9,10,18)) (.leaf (2,4,10,10,18)))) (.node 40535 (.node 40529 (.leaf (2,4,3,11,18)) (.leaf (2,4,6,11,18))) (.node 40574 (.leaf (2,1,7,11,18)) (.leaf (2,4,9,11,18))))) (.node 40664 (.node 40649 (.node 40619 (.leaf (2,4,10,11,18)) (.leaf (2,4,1,12,18))) (.node 40654 (.leaf (2,4,3,12,18)) (.leaf (1,1,4,12,18)))) (.node 40724 (.node 40709 (.leaf (2,4,4,12,18)) (.leaf (2,4,7,12,18))) (.node 40739 (.leaf (2,4,8,12,18)) (.leaf (2,4,9,12,18)))))))))))

set_option maxRecDepth 100000 in
private def t10 : Tree :=
  (.node 22300 (.node 11044 (.node 7405 (.node 4258 (.node 3559 (.node 2785 (.node 2674 (.node 2365 (.leaf (1,3,2,1,1)) (.node 2593 (.leaf (1,3,3,1,1)) (.leaf (1,4,7,2,1)))) (.node 2758 (.node 2755 (.leaf (1,1,2,3,1)) (.leaf (1,3,7,3,1))) (.node 2773 (.leaf (1,4,7,3,1)) (.leaf (1,4,8,3,1))))) (.node 3064 (.node 2860 (.node 2845 (.leaf (1,3,9,3,1)) (.leaf (1,3,2,4,1))) (.node 2959 (.leaf (1,3,3,4,1)) (.leaf (1,1,10,4,1)))) (.node 3115 (.node 3085 (.leaf (1,1,6,5,1)) (.leaf (1,3,7,5,1))) (.node 3334 (.leaf (1,3,9,5,1)) (.leaf (1,1,2,7,1)))))) (.node 3814 (.node 3670 (.node 3580 (.leaf (1,1,6,8,1)) (.node 3610 (.leaf (1,3,7,8,1)) (.leaf (1,3,9,8,1)))) (.node 3724 (.node 3694 (.leaf (1,3,2,9,1)) (.leaf (1,1,4,9,1))) (.node 3760 (.leaf (1,1,6,9,1)) (.leaf (1,3,8,9,1))))) (.node 4024 (.node 3934 (.node 3838 (.leaf (1,1,1,10,1)) (.leaf (1,4,2,10,1))) (.node 3985 (.leaf (1,1,9,10,1)) (.leaf (1,3,1,11,1)))) (.node 4060 (.node 4030 (.leaf (1,1,4,11,1)) (.leaf (1,3,4,11,1))) (.node 4174 (.leaf (1,3,6,11,1)) (.leaf (1,1,3,12,1))))))) (.node 5959 (.node 5050 (.node 4489 (.node 4264 (.leaf (1,4,8,12,1)) (.node 4480 (.leaf (1,1,9,12,1)) (.leaf (1,3,1,1,2)))) (.node 4525 (.node 4510 (.leaf (1,1,2,1,2)) (.leaf (1,3,3,1,2))) (.node 4840 (.leaf (1,3,4,1,2)) (.leaf (1,3,3,3,2))))) (.node 5608 (.node 5569 (.node 5539 (.leaf (1,3,6,4,2)) (.leaf (1,1,6,7,2))) (.node 5578 (.leaf (1,1,8,7,2)) (.leaf (1,4,8,7,2)))) (.node 5710 (.node 5638 (.leaf (1,4,10,7,2)) (.leaf (1,4,1,8,2))) (.node 5839 (.leaf (1,3,6,8,2)) (.leaf (1,1,4,9,2)))))) (.node 6745 (.node 6235 (.node 5989 (.node 5965 (.leaf (1,1,1,10,2)) (.leaf (1,3,1,10,2))) (.node 6055 (.leaf (1,1,3,10,2)) (.leaf (1,3,7,10,2)))) (.node 6364 (.node 6310 (.leaf (1,3,8,11,2)) (.leaf (1,3,2,12,2))) (.node 6724 (.leaf (1,1,6,12,2)) (.leaf (1,1,8,1,3))))) (.node 7168 (.node 7120 (.node 7060 (.leaf (1,3,9,1,3)) (.leaf (1,3,8,3,3))) (.node 7135 (.leaf (1,3,1,4,3)) (.leaf (1,3,2,4,3)))) (.node 7354 (.node 7285 (.leaf (1,4,4,4,3)) (.leaf (1,3,1,5,3))) (.node 7384 (.leaf (1,1,6,5,3)) (.leaf (1,1,8,5,3)))))))) (.node 9220 (.node 8215 (.node 8065 (.node 7654 (.node 7420 (.leaf (1,3,9,5,3)) (.node 7630 (.leaf (1,3,10,5,3)) (.leaf (1,3,2,7,3)))) (.node 7960 (.node 7750 (.leaf (1,1,4,7,3)) (.leaf (1,3,10,7,3))) (.node 8053 (.leaf (1,3,2,9,3)) (.leaf (1,4,8,9,3))))) (.node 8155 (.node 8125 (.node 8080 (.leaf (1,3,9,9,3)) (.leaf (1,3,10,9,3))) (.node 8149 (.leaf (1,3,2,10,3)) (.leaf (1,1,4,10,3)))) (.node 8200 (.node 8185 (.leaf (1,3,4,10,3)) (.leaf (1,3,6,10,3))) (.node 8209 (.leaf (1,3,7,10,3)) (.leaf (1,1,8,10,3)))))) (.node 8560 (.node 8323 (.node 8269 (.leaf (1,3,8,10,3)) (.node 8305 (.leaf (1,1,1,11,3)) (.leaf (1,3,3,11,3)))) (.node 8434 (.node 8398 (.leaf (1,4,4,11,3)) (.leaf (1,4,9,11,3))) (.node 8470 (.leaf (1,1,1,12,3)) (.leaf (1,3,3,12,3))))) (.node 8968 (.node 8959 (.node 8905 (.leaf (1,3,9,12,3)) (.leaf (1,3,10,1,4))) (.node 8965 (.leaf (1,1,3,2,4)) (.leaf (1,3,3,2,4)))) (.node 9145 (.node 9118 (.leaf (1,4,3,2,4)) (.leaf (1,4,2,3,4))) (.node 9178 (.leaf (1,3,4,3,4)) (.leaf (1,4,6,3,4))))))) (.node 10210 (.node 9835 (.node 9340 (.node 9229 (.leaf (1,3,9,3,4)) (.node 9259 (.leaf (1,1,10,3,4)) (.leaf (1,1,1,4,4)))) (.node 9505 (.node 9463 (.leaf (1,3,6,4,4)) (.leaf (1,4,3,5,4))) (.node 9793 (.leaf (1,3,6,5,4)) (.leaf (1,4,3,7,4))))) (.node 9973 (.node 9880 (.node 9844 (.leaf (1,3,6,7,4)) (.leaf (1,1,7,7,4))) (.node 9955 (.leaf (1,3,9,7,4)) (.leaf (1,3,3,8,4)))) (.node 10003 (.node 10000 (.leaf (1,4,4,8,4)) (.leaf (1,3,6,8,4))) (.node 10138 (.leaf (1,4,6,8,4)) (.leaf (1,4,4,9,4)))))) (.node 10414 (.node 10294 (.node 10249 (.node 10213 (.leaf (1,3,9,9,4)) (.leaf (1,4,9,9,4))) (.node 10279 (.leaf (1,1,1,10,4)) (.leaf (1,1,3,10,4)))) (.node 10360 (.node 10330 (.leaf (1,1,4,10,4)) (.leaf (1,3,6,10,4))) (.node 10378 (.leaf (1,3,8,10,4)) (.leaf (1,4,9,10,4))))) (.node 10624 (.node 10555 (.node 10540 (.leaf (1,1,1,11,4)) (.leaf (1,3,9,11,4))) (.node 10615 (.leaf (1,3,10,11,4)) (.leaf (1,3,3,12,4)))) (.node 10915 (.node 10675 (.leaf (1,1,4,12,4)) (.leaf (1,3,7,12,4))) (.node 11035 (.leaf (1,3,1,1,5)) (.leaf (1,3,9,1,5))))))))) (.node 15784 (.node 13360 (.node 12358 (.node 11593 (.node 11449 (.node 11269 (.leaf (1,1,10,1,5)) (.node 11323 (.leaf (1,1,3,3,5)) (.leaf (1,4,6,3,5)))) (.node 11533 (.node 11509 (.leaf (1,1,4,4,5)) (.leaf (1,1,8,4,5))) (.node 11578 (.leaf (1,4,9,4,5)) (.leaf (1,4,1,5,5))))) (.node 12139 (.node 11689 (.node 11668 (.leaf (1,4,2,5,5)) (.leaf (1,4,7,5,5))) (.node 11710 (.leaf (1,1,9,5,5)) (.leaf (1,3,10,5,5)))) (.node 12235 (.node 12163 (.leaf (1,1,6,8,5)) (.leaf (1,4,7,8,5))) (.node 12265 (.leaf (1,3,1,9,5)) (.leaf (1,3,3,9,5)))))) (.node 12769 (.node 12529 (.node 12400 (.leaf (1,4,9,9,5)) (.node 12430 (.leaf (1,3,1,10,5)) (.leaf (1,3,3,10,5)))) (.node 12580 (.node 12568 (.leaf (1,1,10,10,5)) (.leaf (1,4,1,11,5))) (.node 12610 (.leaf (1,3,2,11,5)) (.leaf (1,3,4,11,5))))) (.node 13084 (.node 12850 (.node 12820 (.leaf (1,1,4,12,5)) (.leaf (1,3,7,12,5))) (.node 12853 (.leaf (1,3,9,12,5)) (.leaf (1,4,9,12,5)))) (.node 13150 (.node 13090 (.leaf (1,1,3,1,6)) (.leaf (1,3,3,1,6))) (.node 13180 (.leaf (1,3,7,1,6)) (.leaf (1,3,9,1,6))))))) (.node 14620 (.node 13834 (.node 13555 (.node 13465 (.leaf (1,3,10,2,6)) (.node 13483 (.leaf (1,3,6,3,6)) (.leaf (1,4,7,3,6)))) (.node 13690 (.node 13633 (.leaf (1,3,1,4,6)) (.leaf (1,4,6,4,6))) (.node 13750 (.leaf (1,3,10,4,6)) (.leaf (1,3,3,5,6))))) (.node 14239 (.node 14149 (.node 13840 (.leaf (1,1,9,5,6)) (.leaf (1,3,9,5,6))) (.node 14209 (.leaf (1,1,8,7,6)) (.leaf (1,1,1,8,6)))) (.node 14488 (.node 14428 (.leaf (1,1,3,8,6)) (.leaf (1,4,4,9,6))) (.node 14575 (.leaf (1,4,8,9,6)) (.leaf (1,3,3,10,6)))))) (.node 15214 (.node 14800 (.node 14704 (.node 14644 (.leaf (1,3,6,10,6)) (.leaf (1,1,8,10,6))) (.node 14794 (.leaf (1,1,1,11,6)) (.leaf (1,1,7,11,6)))) (.node 14914 (.node 14890 (.leaf (1,3,7,11,6)) (.leaf (1,3,2,12,6))) (.node 14920 (.leaf (1,1,4,12,6)) (.leaf (1,3,4,12,6))))) (.node 15568 (.node 15289 (.node 15280 (.leaf (1,1,2,1,7)) (.leaf (1,3,6,1,7))) (.node 15364 (.leaf (1,1,7,1,7)) (.leaf (1,1,1,2,7)))) (.node 15670 (.node 15628 (.leaf (1,4,3,3,7)) (.leaf (1,4,7,3,7))) (.node 15745 (.leaf (1,3,10,3,7)) (.leaf (1,3,4,4,7)))))))) (.node 17848 (.node 16774 (.node 16354 (.node 15895 (.node 15838 (.leaf (1,1,7,4,7)) (.node 15868 (.leaf (1,4,10,4,7)) (.leaf (1,4,1,5,7)))) (.node 15985 (.node 15955 (.leaf (1,3,3,5,7)) (.leaf (1,3,7,5,7))) (.node 16195 (.leaf (1,3,9,5,7)) (.leaf (1,3,1,7,7))))) (.node 16630 (.node 16450 (.node 16399 (.leaf (1,1,1,8,7)) (.leaf (1,1,4,8,7))) (.node 16453 (.leaf (1,3,7,8,7)) (.leaf (1,4,7,8,7)))) (.node 16723 (.node 16645 (.leaf (1,3,8,9,7)) (.leaf (1,3,9,9,7))) (.node 16768 (.leaf (1,4,3,10,7)) (.leaf (1,4,6,10,7)))))) (.node 17140 (.node 16954 (.node 16894 (.node 16819 (.leaf (1,1,7,10,7)) (.leaf (1,1,10,10,7))) (.node 16930 (.leaf (1,1,4,11,7)) (.leaf (1,3,6,11,7)))) (.node 16990 (.node 16960 (.leaf (1,1,8,11,7)) (.leaf (1,3,8,11,7))) (.node 17134 (.leaf (1,3,10,11,7)) (.leaf (1,1,9,12,7))))) (.node 17554 (.node 17419 (.node 17389 (.leaf (1,3,9,12,7)) (.leaf (1,1,4,1,8))) (.node 17425 (.leaf (1,1,6,1,8)) (.leaf (1,3,6,1,8)))) (.node 17800 (.node 17755 (.leaf (1,1,4,2,8)) (.leaf (1,3,6,3,8))) (.node 17839 (.leaf (1,3,9,3,8)) (.leaf (1,1,1,4,8))))))) (.node 18925 (.node 18379 (.node 17983 (.node 17950 (.leaf (1,4,1,4,8)) (.node 17965 (.leaf (1,3,8,4,8)) (.leaf (1,3,9,4,8)))) (.node 18124 (.node 18109 (.leaf (1,4,10,4,8)) (.leaf (1,1,8,5,8))) (.node 18340 (.leaf (1,1,9,5,8)) (.leaf (1,3,1,7,8))))) (.node 18508 (.node 18424 (.node 18415 (.leaf (1,1,4,7,8)) (.leaf (1,3,6,7,8))) (.node 18460 (.leaf (1,1,7,7,8)) (.leaf (1,3,9,7,8)))) (.node 18805 (.node 18700 (.leaf (1,4,1,8,8)) (.leaf (1,3,3,9,8))) (.node 18910 (.leaf (1,3,10,9,8)) (.leaf (1,3,6,10,8)))))) (.node 21634 (.node 19180 (.node 19135 (.node 18955 (.leaf (1,3,7,10,8)) (.leaf (1,3,9,10,8))) (.node 19165 (.leaf (1,3,10,11,8)) (.leaf (1,3,1,12,8)))) (.node 19258 (.node 19189 (.leaf (1,3,2,12,8)) (.leaf (1,1,3,12,8))) (.node 19279 (.leaf (1,4,7,12,8)) (.leaf (1,1,9,12,8))))) (.node 21973 (.node 21754 (.node 21730 (.leaf (1,1,1,1,10)) (.leaf (1,3,7,1,10))) (.node 21970 (.leaf (1,1,9,1,10)) (.leaf (1,3,1,3,10)))) (.node 22090 (.node 22015 (.leaf (1,4,1,3,10)) (.leaf (1,3,4,3,10))) (.node 22240 (.leaf (1,3,9,3,10)) (.leaf (1,3,8,4,10)))))))))) (.node 30550 (.node 25969 (.node 23875 (.node 23173 (.node 22984 (.node 22660 (.node 22315 (.leaf (1,3,1,5,10)) (.node 22330 (.leaf (1,3,2,5,10)) (.leaf (1,3,3,5,10)))) (.node 22915 (.node 22750 (.leaf (1,3,3,7,10)) (.leaf (1,3,9,7,10))) (.node 22930 (.leaf (1,3,9,8,10)) (.leaf (1,3,10,8,10))))) (.node 23098 (.node 23005 (.node 22990 (.leaf (1,1,3,9,10)) (.leaf (1,3,3,9,10))) (.node 23050 (.leaf (1,3,4,9,10)) (.leaf (1,3,7,9,10)))) (.node 23164 (.node 23149 (.leaf (1,4,10,9,10)) (.leaf (1,1,3,10,10))) (.node 23170 (.leaf (1,1,4,10,10)) (.leaf (1,3,4,10,10)))))) (.node 23404 (.node 23290 (.node 23209 (.leaf (1,4,4,10,10)) (.node 23284 (.leaf (1,1,7,10,10)) (.leaf (1,1,1,11,10)))) (.node 23308 (.node 23293 (.leaf (1,3,1,11,10)) (.leaf (1,4,1,11,10))) (.node 23365 (.leaf (1,4,2,11,10)) (.leaf (1,3,6,11,10))))) (.node 23560 (.node 23413 (.node 23410 (.leaf (1,1,9,11,10)) (.leaf (1,3,9,11,10))) (.node 23485 (.leaf (1,4,9,11,10)) (.leaf (1,3,3,12,10)))) (.node 23800 (.node 23785 (.leaf (1,3,8,12,10)) (.leaf (1,3,1,1,11))) (.node 23863 (.leaf (1,3,2,1,11)) (.leaf (1,4,6,1,11))))))) (.node 24820 (.node 24214 (.node 23965 (.node 23878 (.leaf (1,3,7,1,11)) (.node 23899 (.leaf (1,4,7,1,11)) (.leaf (1,1,9,1,11)))) (.node 24058 (.node 24034 (.leaf (1,3,2,2,11)) (.leaf (1,1,7,2,11))) (.node 24088 (.leaf (1,4,8,2,11)) (.leaf (1,4,10,2,11))))) (.node 24559 (.node 24310 (.node 24235 (.leaf (1,1,8,3,11)) (.leaf (1,3,9,3,11))) (.node 24355 (.leaf (1,3,3,4,11)) (.leaf (1,3,6,4,11)))) (.node 24784 (.node 24580 (.leaf (1,1,9,5,11)) (.leaf (1,3,10,5,11))) (.node 24808 (.leaf (1,1,2,7,11)) (.leaf (1,4,3,7,11)))))) (.node 25384 (.node 25183 (.node 24985 (.node 24973 (.leaf (1,3,4,7,11)) (.leaf (1,4,3,8,11))) (.node 25039 (.leaf (1,3,4,8,11)) (.leaf (1,1,8,8,11)))) (.node 25309 (.node 25294 (.leaf (1,4,6,9,11)) (.leaf (1,1,3,10,11))) (.node 25345 (.leaf (1,1,4,10,11)) (.leaf (1,3,6,10,11))))) (.node 25564 (.node 25450 (.node 25405 (.leaf (1,1,9,10,11)) (.leaf (1,3,10,10,11))) (.node 25513 (.leaf (1,3,2,11,11)) (.leaf (1,4,6,11,11)))) (.node 25924 (.node 25618 (.leaf (1,1,10,11,11)) (.leaf (1,4,2,12,11))) (.node 25960 (.leaf (1,1,1,1,12)) (.leaf (1,3,3,1,12)))))))) (.node 27868 (.node 27154 (.node 26545 (.node 26233 (.node 26098 (.leaf (1,1,4,1,12)) (.node 26230 (.leaf (1,4,1,2,12)) (.leaf (1,3,10,2,12)))) (.node 26395 (.node 26278 (.leaf (1,4,10,2,12)) (.leaf (1,4,2,3,12))) (.node 26449 (.leaf (1,3,10,3,12)) (.leaf (1,1,3,4,12))))) (.node 26965 (.node 26623 (.node 26590 (.leaf (1,3,9,4,12)) (.leaf (1,3,1,5,12))) (.node 26710 (.leaf (1,4,3,5,12)) (.leaf (1,3,9,5,12)))) (.node 27019 (.node 26989 (.leaf (1,3,4,7,12)) (.leaf (1,1,6,7,12))) (.node 27103 (.leaf (1,1,8,7,12)) (.leaf (1,4,2,8,12)))))) (.node 27595 (.node 27415 (.node 27250 (.node 27193 (.leaf (1,1,6,8,12)) (.leaf (1,4,8,8,12))) (.node 27355 (.leaf (1,3,1,9,12)) (.leaf (1,3,8,9,12)))) (.node 27553 (.node 27445 (.leaf (1,3,1,10,12)) (.leaf (1,3,3,10,12))) (.node 27583 (.leaf (1,4,10,10,12)) (.leaf (1,4,1,11,12))))) (.node 27628 (.node 27619 (.node 27610 (.leaf (1,3,2,11,12)) (.leaf (1,3,3,11,12))) (.node 27625 (.leaf (1,1,4,11,12)) (.leaf (1,3,4,11,12)))) (.node 27763 (.node 27715 (.leaf (1,4,4,11,12)) (.leaf (1,3,10,11,12))) (.node 27829 (.leaf (1,4,2,12,12)) (.leaf (1,1,7,12,12))))))) (.node 28843 (.node 28489 (.node 28270 (.node 28099 (.leaf (1,4,9,12,12)) (.node 28210 (.leaf (1,1,3,1,13)) (.leaf (1,3,10,1,13)))) (.node 28363 (.node 28330 (.leaf (1,3,3,2,13)) (.leaf (1,3,7,2,13))) (.node 28453 (.leaf (1,4,9,2,13)) (.leaf (1,4,4,3,13))))) (.node 28660 (.node 28540 (.node 28513 (.leaf (1,1,7,3,13)) (.leaf (1,4,8,3,13))) (.node 28645 (.leaf (1,3,10,3,13)) (.leaf (1,3,6,4,13)))) (.node 28684 (.node 28663 (.leaf (1,3,7,4,13)) (.leaf (1,4,7,4,13))) (.node 28744 (.leaf (1,1,9,4,13)) (.leaf (1,1,2,5,13)))))) (.node 29800 (.node 29395 (.node 29155 (.node 29089 (.leaf (1,4,8,5,13)) (.leaf (1,1,3,7,13))) (.node 29305 (.leaf (1,3,7,7,13)) (.leaf (1,3,6,8,13)))) (.node 29575 (.node 29560 (.leaf (1,3,1,9,13)) (.leaf (1,3,1,10,13))) (.node 29683 (.leaf (1,3,2,10,13)) (.leaf (1,4,9,10,13))))) (.node 30019 (.node 29863 (.node 29845 (.leaf (1,3,6,11,13)) (.leaf (1,3,9,11,13))) (.node 30010 (.leaf (1,4,10,11,13)) (.leaf (1,3,9,12,13)))) (.node 30304 (.node 30295 (.leaf (1,1,10,12,13)) (.leaf (1,3,6,1,14))) (.node 30544 (.leaf (1,1,7,1,14)) (.leaf (1,1,1,3,14))))))))) (.node 35824 (.node 32785 (.node 31828 (.node 30898 (.node 30754 (.node 30715 (.leaf (1,3,1,3,14)) (.node 30718 (.leaf (1,3,1,4,14)) (.leaf (1,4,1,4,14)))) (.node 30820 (.node 30760 (.leaf (1,1,4,4,14)) (.leaf (1,3,4,4,14))) (.node 30823 (.leaf (1,3,8,4,14)) (.leaf (1,4,8,4,14))))) (.node 31504 (.node 31210 (.node 30904 (.leaf (1,4,2,5,14)) (.leaf (1,1,3,5,14))) (.node 31300 (.leaf (1,3,1,7,14)) (.leaf (1,3,7,7,14)))) (.node 31723 (.node 31714 (.leaf (1,1,10,8,14)) (.leaf (1,1,2,10,14))) (.node 31750 (.leaf (1,4,2,10,14)) (.leaf (1,3,4,10,14)))))) (.node 32413 (.node 32038 (.node 31879 (.leaf (1,4,9,10,14)) (.node 31954 (.leaf (1,1,2,11,14)) (.leaf (1,1,7,11,14)))) (.node 32155 (.node 32110 (.leaf (1,4,1,12,14)) (.leaf (1,3,6,12,14))) (.node 32158 (.leaf (1,3,9,12,14)) (.leaf (1,4,9,12,14))))) (.node 32620 (.node 32539 (.node 32464 (.leaf (1,4,4,1,15)) (.leaf (1,1,8,1,15))) (.node 32554 (.leaf (1,1,2,2,15)) (.leaf (1,1,3,2,15)))) (.node 32650 (.node 32635 (.leaf (1,3,7,2,15)) (.leaf (1,3,8,2,15))) (.node 32710 (.leaf (1,3,9,2,15)) (.leaf (1,3,2,3,15))))))) (.node 33970 (.node 33460 (.node 32974 (.node 32833 (.leaf (1,3,7,3,15)) (.node 32875 (.leaf (1,4,10,3,15)) (.leaf (1,3,2,4,15)))) (.node 33379 (.node 33349 (.leaf (1,1,9,4,15)) (.leaf (1,1,1,7,15))) (.node 33439 (.leaf (1,1,3,7,15)) (.leaf (1,1,7,7,15))))) (.node 33793 (.node 33544 (.node 33523 (.leaf (1,3,8,7,15)) (.leaf (1,4,1,8,15))) (.node 33625 (.leaf (1,1,3,8,15)) (.leaf (1,3,8,8,15)))) (.node 33850 (.node 33823 (.leaf (1,4,8,9,15)) (.leaf (1,4,10,9,15))) (.node 33868 (.leaf (1,3,1,10,15)) (.leaf (1,4,2,10,15)))))) (.node 34870 (.node 34123 (.node 34054 (.node 34030 (.leaf (1,3,9,10,15)) (.leaf (1,3,2,11,15))) (.node 34090 (.leaf (1,1,4,11,15)) (.leaf (1,3,6,11,15)))) (.node 34270 (.node 34135 (.leaf (1,4,8,11,15)) (.leaf (1,3,9,11,15))) (.node 34294 (.leaf (1,3,7,12,15)) (.leaf (1,1,9,12,15))))) (.node 35539 (.node 35083 (.node 34930 (.leaf (1,3,3,3,16)) (.leaf (1,3,7,3,16))) (.node 35530 (.leaf (1,4,6,4,16)) (.leaf (1,3,3,7,16)))) (.node 35683 (.node 35545 (.leaf (1,1,4,7,16)) (.leaf (1,3,4,7,16))) (.node 35794 (.leaf (1,4,2,8,16)) (.leaf (1,1,10,8,16)))))))) (.node 38275 (.node 36913 (.node 36175 (.node 35959 (.node 35848 (.leaf (1,1,1,9,16)) (.node 35929 (.leaf (1,4,2,9,16)) (.leaf (1,1,8,9,16)))) (.node 36025 (.node 36019 (.leaf (1,1,10,9,16)) (.leaf (1,1,3,10,16))) (.node 36130 (.leaf (1,3,3,10,16)) (.leaf (1,3,10,10,16))))) (.node 36343 (.node 36208 (.node 36190 (.leaf (1,3,2,11,16)) (.leaf (1,3,3,11,16))) (.node 36298 (.leaf (1,4,4,11,16)) (.leaf (1,4,10,11,16)))) (.node 36445 (.node 36409 (.leaf (1,4,2,12,16)) (.leaf (1,1,7,12,16))) (.node 36820 (.leaf (1,3,9,12,16)) (.leaf (1,3,1,2,17)))))) (.node 37639 (.node 37195 (.node 37108 (.node 37063 (.leaf (1,4,7,2,17)) (.leaf (1,4,6,3,17))) (.node 37150 (.leaf (1,4,9,3,17)) (.leaf (1,3,1,4,17)))) (.node 37330 (.node 37219 (.leaf (1,3,4,4,17)) (.leaf (1,1,6,4,17))) (.node 37423 (.leaf (1,3,2,5,17)) (.leaf (1,4,8,5,17))))) (.node 38005 (.node 37759 (.node 37654 (.leaf (1,1,1,7,17)) (.leaf (1,1,2,7,17))) (.node 37828 (.leaf (1,1,9,7,17)) (.leaf (1,4,2,8,17)))) (.node 38155 (.node 38089 (.leaf (1,3,3,9,17)) (.leaf (1,1,9,9,17))) (.node 38179 (.leaf (1,3,2,10,17)) (.leaf (1,1,4,10,17))))))) (.node 39460 (.node 39073 (.node 38818 (.node 38473 (.leaf (1,3,10,10,17)) (.node 38485 (.leaf (1,4,1,12,17)) (.leaf (1,3,2,12,17)))) (.node 38869 (.node 38830 (.leaf (1,4,2,1,18)) (.leaf (1,3,3,1,18))) (.node 38875 (.leaf (1,1,6,1,18)) (.leaf (1,3,6,1,18))))) (.node 39265 (.node 39175 (.node 39124 (.leaf (1,4,8,2,18)) (.leaf (1,1,1,3,18))) (.node 39250 (.leaf (1,3,4,3,18)) (.leaf (1,3,9,3,18)))) (.node 39298 (.node 39268 (.leaf (1,3,10,3,18)) (.leaf (1,4,10,3,18))) (.node 39328 (.leaf (1,4,1,4,18)) (.leaf (1,4,3,4,18)))))) (.node 40324 (.node 39970 (.node 39568 (.node 39499 (.leaf (1,3,1,5,18)) (.leaf (1,1,4,5,18))) (.node 39784 (.leaf (1,4,8,5,18)) (.leaf (1,1,1,7,18)))) (.node 40210 (.node 40123 (.leaf (1,3,2,8,18)) (.leaf (1,4,1,9,18))) (.node 40288 (.leaf (1,3,7,9,18)) (.leaf (1,4,1,10,18))))) (.node 40585 (.node 40480 (.node 40405 (.leaf (1,1,4,10,18)) (.leaf (1,3,9,10,18))) (.node 40564 (.leaf (1,3,3,11,18)) (.leaf (1,1,9,11,18)))) (.node 40708 (.node 40639 (.leaf (1,3,10,11,18)) (.leaf (1,1,3,12,18))) (.node 40723 (.leaf (1,4,7,12,18)) (.leaf (1,4,8,12,18)))))))))))

set_option maxRecDepth 100000 in
private def t11 : Tree :=
  (.node 22390 (.node 11996 (.node 7091 (.node 3836 (.node 2546 (.node 2465 (.node 2411 (.leaf (2,1,2,1,1)) (.leaf (2,3,6,1,1))) (.node 2470 (.leaf (2,1,10,1,1)) (.node 2530 (.leaf (1,3,10,1,1)) (.leaf (1,3,3,2,1))))) (.node 3125 (.node 2624 (.leaf (2,3,4,2,1)) (.leaf (2,4,9,2,1))) (.node 3416 (.leaf (2,1,10,5,1)) (.node 3701 (.leaf (2,3,7,7,1)) (.leaf (2,3,4,9,1)))))) (.node 5005 (.node 4240 (.node 4055 (.leaf (2,3,2,10,1)) (.leaf (2,1,6,11,1))) (.node 4715 (.leaf (1,3,7,12,1)) (.node 4835 (.leaf (2,1,6,2,2)) (.leaf (2,1,3,3,2))))) (.node 6251 (.node 5540 (.leaf (1,3,3,4,2)) (.node 5669 (.leaf (2,1,6,7,2)) (.leaf (2,4,3,8,2)))) (.node 6785 (.leaf (2,3,9,11,2)) (.node 6959 (.leaf (2,1,1,2,3)) (.leaf (2,4,1,3,3))))))) (.node 8485 (.node 7915 (.node 7355 (.node 7190 (.leaf (2,3,10,3,3)) (.leaf (2,1,6,4,3))) (.node 7394 (.leaf (2,1,6,5,3)) (.node 7700 (.leaf (2,4,8,5,3)) (.leaf (2,1,7,7,3))))) (.node 8126 (.node 8060 (.leaf (1,3,10,8,3)) (.leaf (2,1,9,9,3))) (.node 8300 (.leaf (2,3,2,10,3)) (.node 8411 (.leaf (2,1,3,11,3)) (.leaf (2,3,10,11,3)))))) (.node 10271 (.node 9050 (.node 8839 (.leaf (1,3,4,12,3)) (.leaf (1,1,6,1,4))) (.node 9551 (.leaf (2,1,9,2,4)) (.node 10175 (.leaf (2,3,9,5,4)) (.leaf (2,1,7,9,4))))) (.node 11170 (.node 10340 (.leaf (2,3,2,10,4)) (.node 10490 (.leaf (2,1,7,10,4)) (.leaf (2,1,6,11,4)))) (.node 11330 (.leaf (1,3,7,2,5)) (.node 11450 (.leaf (2,1,7,3,5)) (.leaf (2,1,4,4,5)))))))) (.node 16190 (.node 14186 (.node 13250 (.node 12650 (.node 12095 (.leaf (2,3,7,7,5)) (.leaf (2,1,3,8,5))) (.node 12730 (.leaf (2,1,7,11,5)) (.node 13220 (.leaf (1,3,1,12,5)) (.leaf (2,1,1,2,6))))) (.node 13580 (.node 13361 (.leaf (2,1,3,2,6)) (.leaf (2,3,10,2,6))) (.node 13754 (.leaf (2,1,3,4,6)) (.node 13796 (.leaf (2,4,3,5,6)) (.leaf (2,3,6,5,6)))))) (.node 15235 (.node 14621 (.node 14320 (.leaf (2,3,10,7,6)) (.leaf (1,3,8,8,6))) (.node 14645 (.leaf (2,3,6,10,6)) (.node 14750 (.leaf (2,1,8,10,6)) (.leaf (2,1,4,11,6))))) (.node 15505 (.node 15440 (.leaf (1,3,3,1,7)) (.node 15485 (.leaf (2,1,6,2,7)) (.leaf (2,1,9,2,7)))) (.node 15785 (.leaf (1,3,10,2,7)) (.node 15896 (.leaf (2,1,7,4,7)) (.leaf (2,3,3,5,7))))))) (.node 17861 (.node 16715 (.node 16525 (.node 16229 (.leaf (2,1,1,7,7)) (.leaf (2,4,3,7,7))) (.node 16541 (.leaf (1,3,1,9,7)) (.node 16700 (.leaf (2,3,2,9,7)) (.leaf (2,1,2,10,7))))) (.node 16871 (.node 16805 (.leaf (2,1,3,10,7)) (.leaf (2,1,9,10,7))) (.node 17440 (.leaf (2,3,2,11,7)) (.node 17555 (.leaf (1,3,7,1,8)) (.leaf (2,1,4,2,8)))))) (.node 19115 (.node 18550 (.node 17981 (.leaf (2,3,2,4,8)) (.leaf (2,3,10,4,8))) (.node 18665 (.leaf (1,3,4,8,8)) (.node 19076 (.leaf (2,1,1,9,8)) (.leaf (2,3,6,11,8))))) (.node 22046 (.node 19300 (.leaf (2,1,9,11,8)) (.node 21805 (.leaf (1,3,10,12,8)) (.leaf (1,3,1,2,10)))) (.node 22085 (.leaf (2,3,6,3,10)) (.node 22340 (.leaf (2,1,9,3,10)) (.leaf (2,1,4,5,10))))))))) (.node 30320 (.node 27050 (.node 24371 (.node 23216 (.node 22901 (.node 22745 (.leaf (1,3,7,5,10)) (.leaf (2,1,9,7,10))) (.node 23095 (.leaf (2,3,8,8,10)) (.node 23129 (.leaf (1,3,10,9,10)) (.leaf (2,4,1,10,10))))) (.node 23945 (.node 23426 (.leaf (2,3,7,10,10)) (.leaf (2,3,10,11,10))) (.node 23990 (.leaf (2,1,1,2,11)) (.node 24215 (.leaf (2,1,4,2,11)) (.leaf (2,1,8,3,11)))))) (.node 26099 (.node 25235 (.node 24821 (.leaf (2,3,7,4,11)) (.leaf (2,3,4,7,11))) (.node 25316 (.leaf (2,1,10,9,11)) (.node 25505 (.leaf (2,3,4,10,11)) (.leaf (2,1,6,11,11))))) (.node 26390 (.node 26195 (.leaf (2,4,1,2,12)) (.node 26255 (.leaf (2,1,8,2,12)) (.leaf (2,1,1,3,12)))) (.node 26639 (.leaf (2,1,10,3,12)) (.node 26936 (.leaf (2,4,4,5,12)) (.leaf (2,3,2,7,12))))))) (.node 28826 (.node 27626 (.node 27281 (.node 27205 (.leaf (2,1,10,7,12)) (.leaf (1,3,9,8,12))) (.node 27380 (.leaf (2,3,3,9,12)) (.node 27440 (.leaf (2,1,10,9,12)) (.leaf (2,1,3,10,12))))) (.node 28325 (.node 27680 (.leaf (2,3,4,11,12)) (.leaf (2,1,8,11,12))) (.node 28355 (.leaf (2,1,7,2,13)) (.node 28804 (.leaf (2,1,9,2,13)) (.leaf (1,1,6,5,13)))))) (.node 29306 (.node 29083 (.node 28835 (.leaf (2,3,7,5,13)) (.leaf (2,1,8,5,13))) (.node 29230 (.leaf (1,4,2,7,13)) (.node 29300 (.leaf (1,3,1,8,13)) (.leaf (2,1,6,8,13))))) (.node 29486 (.node 29360 (.leaf (2,3,6,8,13)) (.node 29465 (.leaf (2,1,10,8,13)) (.leaf (2,1,6,9,13)))) (.node 29681 (.leaf (2,3,7,9,13)) (.node 30220 (.leaf (2,3,9,10,13)) (.leaf (1,3,1,1,14)))))))) (.node 34210 (.node 32720 (.node 31316 (.node 30485 (.node 30395 (.leaf (2,1,8,1,14)) (.leaf (2,1,2,2,14))) (.node 30506 (.leaf (2,1,8,2,14)) (.node 31010 (.leaf (2,3,9,2,14)) (.leaf (2,1,10,5,14))))) (.node 31895 (.node 31820 (.leaf (2,3,8,7,14)) (.leaf (2,1,9,10,14))) (.node 32126 (.leaf (2,1,3,11,14)) (.node 32624 (.leaf (2,3,7,12,14)) (.leaf (2,4,7,2,15)))))) (.node 33131 (.node 32855 (.node 32765 (.leaf (2,1,3,3,15)) (.leaf (2,1,6,3,15))) (.node 33041 (.leaf (2,1,1,4,15)) (.node 33110 (.leaf (2,3,2,5,15)) (.leaf (2,1,7,5,15))))) (.node 33626 (.node 33365 (.leaf (2,3,8,5,15)) (.node 33611 (.leaf (2,1,2,7,15)) (.leaf (2,3,7,8,15)))) (.node 33731 (.leaf (2,3,8,8,15)) (.node 33845 (.leaf (2,3,4,9,15)) (.leaf (2,1,1,10,15))))))) (.node 37900 (.node 35695 (.node 34955 (.node 34555 (.leaf (1,3,3,12,15)) (.leaf (1,3,4,1,16))) (.node 35494 (.leaf (2,1,9,3,16)) (.node 35540 (.leaf (1,1,1,7,16)) (.leaf (2,1,4,7,16))))) (.node 36350 (.node 35900 (.leaf (1,3,3,8,16)) (.leaf (2,1,6,9,16))) (.node 36401 (.leaf (2,1,3,12,16)) (.node 36686 (.leaf (2,3,6,12,16)) (.leaf (2,3,3,1,17)))))) (.node 39050 (.node 38246 (.node 38140 (.leaf (1,3,7,8,17)) (.leaf (1,3,1,10,17))) (.node 38570 (.leaf (2,3,8,10,17)) (.node 38960 (.leaf (2,1,8,12,17)) (.leaf (2,1,1,2,18))))) (.node 40145 (.node 39170 (.leaf (2,1,7,2,18)) (.node 39911 (.leaf (2,1,4,3,18)) (.leaf (2,3,9,7,18)))) (.node 40661 (.leaf (2,1,3,9,18)) (.node 40700 (.leaf (2,3,4,12,18)) (.leaf (2,1,7,12,18))))))))))

set_option maxRecDepth 100000 in
private def t12 : Tree :=
  (.node 18334 (.node 10255 (.node 6949 (.node 4099 (.node 3109 (.node 2623 (.node 2599 (.leaf (1,4,9,1,1)) (.leaf (1,1,8,2,1))) (.node 2743 (.leaf (1,4,9,2,1)) (.node 3034 (.leaf (1,4,6,3,1)) (.leaf (1,1,4,5,1))))) (.node 3754 (.node 3319 (.leaf (1,1,9,5,1)) (.node 3454 (.leaf (1,1,1,7,1)) (.leaf (1,1,10,7,1)))) (.node 3763 (.leaf (1,1,8,9,1)) (.node 3919 (.leaf (1,4,8,9,1)) (.leaf (1,1,8,10,1)))))) (.node 5239 (.node 4504 (.node 4183 (.leaf (1,1,9,11,1)) (.leaf (1,4,3,12,1))) (.node 5149 (.leaf (1,1,3,1,2)) (.node 5173 (.leaf (1,1,2,5,2)) (.leaf (1,4,3,5,2))))) (.node 6325 (.node 5548 (.leaf (1,1,8,5,2)) (.node 5773 (.leaf (1,4,6,7,2)) (.leaf (1,4,10,8,2)))) (.node 6328 (.leaf (1,3,3,12,2)) (.node 6373 (.leaf (1,4,3,12,2)) (.leaf (1,4,6,12,2))))))) (.node 8413 (.node 7723 (.node 7423 (.node 7144 (.leaf (1,1,1,3,3)) (.leaf (1,1,3,4,3))) (.node 7633 (.leaf (1,4,10,5,3)) (.node 7639 (.leaf (1,4,2,7,3)) (.leaf (1,1,3,7,3))))) (.node 8038 (.node 7750 (.leaf (1,4,8,7,3)) (.node 7888 (.leaf (1,3,10,7,3)) (.leaf (1,4,8,8,3)))) (.node 8218 (.leaf (1,4,7,9,3)) (.node 8308 (.leaf (1,4,8,10,3)) (.leaf (1,4,3,11,3)))))) (.node 9229 (.node 8779 (.node 8479 (.leaf (1,4,10,11,3)) (.node 8578 (.leaf (1,1,4,12,3)) (.leaf (1,4,10,12,3)))) (.node 8800 (.leaf (1,1,2,1,4)) (.node 9148 (.leaf (1,3,3,1,4)) (.leaf (1,4,4,3,4))))) (.node 9499 (.node 9394 (.leaf (1,1,10,3,4)) (.node 9424 (.leaf (1,1,10,4,4)) (.leaf (1,1,1,5,4)))) (.node 10183 (.leaf (1,1,6,5,4)) (.node 10219 (.leaf (1,4,7,9,4)) (.leaf (1,1,10,9,4)))))))) (.node 13714 (.node 12070 (.node 10723 (.node 10543 (.node 10324 (.leaf (1,3,1,10,4)) (.leaf (1,1,6,10,4))) (.node 10609 (.leaf (1,4,9,11,4)) (.node 10708 (.leaf (1,1,3,12,4)) (.leaf (1,4,9,12,4))))) (.node 11539 (.node 11029 (.leaf (1,4,10,12,4)) (.node 11278 (.leaf (1,1,9,1,5)) (.leaf (1,4,3,3,5)))) (.node 11944 (.leaf (1,1,10,4,5)) (.node 12010 (.leaf (1,1,4,7,5)) (.leaf (1,3,8,7,5)))))) (.node 13138 (.node 12208 (.node 12109 (.leaf (1,3,1,8,5)) (.leaf (1,1,4,8,5))) (.node 12754 (.leaf (1,4,10,8,5)) (.node 12838 (.leaf (1,1,3,12,5)) (.leaf (1,4,8,12,5))))) (.node 13180 (.node 13159 (.leaf (1,4,6,1,6)) (.node 13168 (.leaf (1,1,8,1,6)) (.leaf (1,4,8,1,6)))) (.node 13570 (.leaf (1,3,9,1,6)) (.node 13624 (.leaf (1,3,2,4,6)) (.leaf (1,1,6,4,6))))))) (.node 15943 (.node 14953 (.node 14230 (.node 14074 (.leaf (1,1,1,5,6)) (.leaf (1,1,3,7,6))) (.node 14404 (.leaf (1,3,2,8,6)) (.node 14509 (.leaf (1,1,3,9,6)) (.leaf (1,1,10,9,6))))) (.node 15199 (.node 14968 (.leaf (1,4,6,12,6)) (.node 15004 (.leaf (1,4,7,12,6)) (.leaf (1,1,10,12,6)))) (.node 15553 (.leaf (1,1,1,1,7)) (.node 15718 (.leaf (1,4,2,3,7)) (.leaf (1,4,2,4,7)))))) (.node 17149 (.node 16570 (.node 16228 (.leaf (1,4,6,5,7)) (.node 16264 (.leaf (1,4,3,7,7)) (.leaf (1,1,6,7,7)))) (.node 17014 (.leaf (1,3,4,9,7)) (.node 17128 (.leaf (1,1,1,12,7)) (.leaf (1,4,8,12,7))))) (.node 17464 (.node 17155 (.leaf (1,1,10,12,7)) (.node 17383 (.leaf (1,3,10,12,7)) (.leaf (1,4,3,1,8)))) (.node 17788 (.leaf (1,1,9,1,8)) (.node 18019 (.leaf (1,4,8,3,8)) (.leaf (1,1,2,5,8))))))))) (.node 30349 (.node 24469 (.node 22924 (.node 19183 (.node 18553 (.node 18409 (.leaf (1,1,1,7,8)) (.leaf (1,1,6,7,8))) (.node 18835 (.leaf (1,4,4,8,8)) (.node 18943 (.leaf (1,3,1,10,8)) (.leaf (1,4,8,10,8))))) (.node 22159 (.node 21778 (.leaf (1,4,2,12,8)) (.node 21994 (.leaf (1,4,10,1,10)) (.leaf (1,1,3,3,10)))) (.node 22339 (.leaf (1,1,3,4,10)) (.node 22834 (.leaf (1,1,4,5,10)) (.leaf (1,1,4,8,10)))))) (.node 23329 (.node 22993 (.node 22984 (.leaf (1,1,10,8,10)) (.leaf (1,1,3,9,10))) (.node 23005 (.leaf (1,4,3,9,10)) (.node 23224 (.leaf (1,3,4,9,10)) (.leaf (1,1,8,10,10))))) (.node 23503 (.node 23359 (.leaf (1,1,4,11,10)) (.node 23488 (.leaf (1,1,6,11,10)) (.leaf (1,4,3,12,10)))) (.node 23833 (.leaf (1,4,4,12,10)) (.node 24154 (.leaf (1,4,4,1,11)) (.leaf (1,1,4,3,11))))))) (.node 26350 (.node 25243 (.node 25123 (.node 24844 (.leaf (1,1,3,5,11)) (.leaf (1,1,6,7,11))) (.node 25135 (.leaf (1,4,2,9,11)) (.node 25183 (.leaf (1,3,3,9,11)) (.leaf (1,4,6,9,11))))) (.node 25630 (.node 25390 (.leaf (1,4,10,9,11)) (.node 25513 (.leaf (1,3,9,10,11)) (.leaf (1,4,6,11,11)))) (.node 25723 (.leaf (1,3,3,12,11)) (.node 26029 (.leaf (1,4,9,12,11)) (.leaf (1,1,8,1,12)))))) (.node 26728 (.node 26554 (.node 26398 (.leaf (1,3,7,3,12)) (.node 26548 (.leaf (1,4,10,3,12)) (.leaf (1,4,9,4,12)))) (.node 26614 (.leaf (1,1,10,4,12)) (.node 26635 (.leaf (1,1,3,5,12)) (.leaf (1,3,4,5,12))))) (.node 27415 (.node 27094 (.leaf (1,4,10,5,12)) (.node 27319 (.leaf (1,1,2,8,12)) (.leaf (1,1,6,9,12)))) (.node 28159 (.leaf (1,3,1,10,12)) (.node 29245 (.leaf (1,1,7,1,13)) (.leaf (1,3,2,8,13)))))))) (.node 35005 (.node 31780 (.node 31318 (.node 30835 (.node 30658 (.leaf (1,1,10,1,14)) (.leaf (1,4,8,3,14))) (.node 30955 (.leaf (1,3,9,4,14)) (.node 30994 (.leaf (1,3,6,5,14)) (.leaf (1,1,9,5,14))))) (.node 31714 (.node 31339 (.leaf (1,4,8,7,14)) (.node 31504 (.leaf (1,1,10,7,14)) (.leaf (1,1,10,8,14)))) (.node 31738 (.leaf (1,1,2,10,14)) (.node 31744 (.leaf (1,4,3,10,14)) (.leaf (1,1,4,10,14)))))) (.node 33388 (.node 32503 (.node 31879 (.leaf (1,3,6,10,14)) (.node 32083 (.leaf (1,1,2,11,14)) (.leaf (1,4,4,12,14)))) (.node 32653 (.leaf (1,4,10,1,15)) (.node 32818 (.leaf (1,4,9,2,15)) (.leaf (1,4,9,3,15))))) (.node 33895 (.node 33463 (.leaf (1,4,3,7,15)) (.node 33529 (.leaf (1,4,8,7,15)) (.leaf (1,1,2,8,15)))) (.node 34618 (.leaf (1,3,4,10,15)) (.node 34873 (.leaf (1,4,8,1,16)) (.leaf (1,4,3,3,16))))))) (.node 37939 (.node 35899 (.node 35614 (.node 35053 (.leaf (1,3,1,4,16)) (.leaf (1,4,4,4,16))) (.node 35635 (.leaf (1,1,9,7,16)) (.node 35854 (.leaf (1,3,10,7,16)) (.leaf (1,1,3,9,16))))) (.node 36733 (.node 36439 (.leaf (1,1,6,9,16)) (.node 36724 (.leaf (1,1,9,12,16)) (.leaf (1,1,6,1,17)))) (.node 37024 (.leaf (1,4,6,1,17)) (.node 37183 (.leaf (1,1,4,3,17)) (.leaf (1,4,3,4,17)))))) (.node 39574 (.node 39178 (.node 37948 (.leaf (1,1,10,8,17)) (.node 39163 (.leaf (1,4,10,8,17)) (.leaf (1,4,3,3,18)))) (.node 39334 (.leaf (1,4,4,3,18)) (.node 39418 (.leaf (1,1,4,4,18)) (.leaf (1,4,9,4,18))))) (.node 40129 (.node 39589 (.leaf (1,1,9,5,18)) (.node 39970 (.leaf (1,1,10,5,18)) (.leaf (1,3,2,8,18)))) (.node 40165 (.leaf (1,1,2,9,18)) (.node 40489 (.leaf (1,3,4,9,18)) (.leaf (1,1,4,11,18))))))))))

set_option maxRecDepth 100000 in
private def t13 : Tree :=
  (.node 23801 (.node 13259 (.node 7040 (.node 4745 (.node 3515 (.node 2990 (.node 2906 (.leaf (2,3,2,2,1)) (.leaf (2,3,6,4,1))) (.node 3080 (.leaf (2,1,1,5,1)) (.node 3335 (.leaf (2,1,7,5,1)) (.leaf (2,1,2,7,1))))) (.node 4091 (.node 3620 (.leaf (2,1,3,8,1)) (.node 3731 (.leaf (2,1,10,8,1)) (.leaf (2,3,6,9,1)))) (.node 4280 (.leaf (2,3,8,11,1)) (.node 4520 (.leaf (2,1,10,12,1)) (.leaf (2,1,4,1,2)))))) (.node 5705 (.node 5180 (.node 4895 (.leaf (2,1,8,2,2)) (.node 4946 (.leaf (2,1,7,3,2)) (.leaf (2,3,10,3,2)))) (.node 5474 (.leaf (2,1,4,5,2)) (.node 5669 (.leaf (2,4,1,7,2)) (.leaf (2,4,3,8,2))))) (.node 6080 (.node 5726 (.leaf (2,1,6,8,2)) (.node 5816 (.leaf (2,3,7,8,2)) (.leaf (2,3,2,9,2)))) (.node 6221 (.leaf (2,1,9,10,2)) (.node 6875 (.leaf (2,3,7,11,2)) (.leaf (2,1,7,2,3))))))) (.node 10226 (.node 7775 (.node 7211 (.node 7190 (.leaf (2,1,7,3,3)) (.leaf (2,1,6,4,3))) (.node 7619 (.leaf (2,3,7,4,3)) (.node 7715 (.leaf (2,4,1,7,3)) (.leaf (2,1,8,7,3))))) (.node 8576 (.node 7880 (.leaf (2,1,1,8,3)) (.node 8321 (.leaf (2,1,8,8,3)) (.leaf (2,3,4,11,3)))) (.node 8861 (.leaf (2,3,10,12,3)) (.node 9506 (.leaf (2,3,7,1,4)) (.leaf (2,3,6,5,4)))))) (.node 11405 (.node 10910 (.node 10469 (.leaf (2,3,10,9,4)) (.node 10556 (.leaf (2,4,4,11,4)) (.leaf (2,3,10,11,4)))) (.node 10961 (.leaf (2,1,1,1,5)) (.node 11114 (.leaf (2,3,4,1,5)) (.leaf (2,4,3,2,5))))) (.node 11675 (.node 11495 (.leaf (2,1,1,4,5)) (.node 11651 (.leaf (2,1,7,4,5)) (.leaf (2,3,6,5,5)))) (.node 11951 (.leaf (2,1,8,5,5)) (.node 12176 (.leaf (2,3,4,7,5)) (.leaf (2,3,8,8,5)))))))) (.node 16775 (.node 15296 (.node 14345 (.node 13415 (.node 13340 (.leaf (2,4,3,2,6)) (.leaf (2,1,9,2,6))) (.node 13526 (.leaf (2,1,3,3,6)) (.node 14300 (.leaf (2,3,10,3,6)) (.leaf (2,1,7,8,6))))) (.node 14741 (.node 14585 (.leaf (2,1,10,8,6)) (.node 14669 (.leaf (2,1,4,10,6)) (.leaf (2,4,9,10,6)))) (.node 14786 (.leaf (2,3,3,11,6)) (.node 14900 (.leaf (2,3,6,11,6)) (.leaf (2,1,3,12,6)))))) (.node 15731 (.node 15440 (.node 15404 (.leaf (2,3,7,1,7)) (.node 15410 (.leaf (2,4,3,2,7)) (.leaf (2,1,4,2,7)))) (.node 15446 (.leaf (2,1,6,2,7)) (.node 15605 (.leaf (2,3,6,2,7)) (.leaf (2,1,6,3,7))))) (.node 16205 (.node 15740 (.leaf (2,3,3,4,7)) (.node 15911 (.leaf (2,1,4,4,7)) (.leaf (2,3,4,5,7)))) (.node 16385 (.leaf (2,1,2,7,7)) (.node 16715 (.leaf (2,1,3,8,7)) (.leaf (2,1,3,10,7))))))) (.node 18926 (.node 17924 (.node 17120 (.node 16925 (.leaf (2,1,7,10,7)) (.node 17045 (.leaf (2,1,6,11,7)) (.leaf (2,1,3,12,7)))) (.node 17399 (.leaf (2,1,8,12,7)) (.node 17921 (.leaf (2,4,4,1,8)) (.leaf (2,3,6,4,8))))) (.node 18515 (.node 17951 (.leaf (2,4,6,4,8)) (.node 18116 (.leaf (2,3,8,4,8)) (.leaf (2,3,8,5,8)))) (.node 18581 (.leaf (2,1,2,8,8)) (.node 18620 (.leaf (2,3,6,8,8)) (.leaf (2,1,9,8,8)))))) (.node 22319 (.node 22055 (.node 19049 (.leaf (2,3,7,10,8)) (.node 21770 (.leaf (2,4,4,11,8)) (.leaf (2,1,10,1,10)))) (.node 22151 (.leaf (2,1,7,3,10)) (.node 22205 (.leaf (2,3,2,4,10)) (.leaf (2,1,6,4,10))))) (.node 23150 (.node 22325 (.leaf (2,4,2,5,10)) (.node 23129 (.leaf (2,1,3,5,10)) (.leaf (2,4,1,10,10)))) (.node 23216 (.leaf (2,1,3,10,10)) (.node 23366 (.leaf (2,3,7,10,10)) (.leaf (2,3,6,11,10))))))))) (.node 32900 (.node 28616 (.node 25976 (.node 24410 (.node 24050 (.node 24020 (.leaf (2,3,2,1,11)) (.leaf (2,1,6,2,11))) (.node 24119 (.leaf (2,1,8,2,11)) (.node 24146 (.leaf (2,4,1,3,11)) (.leaf (2,3,3,3,11))))) (.node 25151 (.node 24539 (.leaf (2,1,10,4,11)) (.node 24575 (.leaf (2,4,7,5,11)) (.leaf (2,1,10,5,11)))) (.node 25235 (.leaf (2,3,4,9,11)) (.node 25511 (.leaf (2,1,10,9,11)) (.leaf (2,3,6,11,11)))))) (.node 26936 (.node 26585 (.node 26006 (.leaf (2,3,4,1,12)) (.node 26060 (.leaf (2,3,6,1,12)) (.leaf (2,1,10,1,12)))) (.node 26690 (.leaf (2,1,1,5,12)) (.node 26924 (.leaf (2,1,8,5,12)) (.leaf (2,4,1,7,12))))) (.node 27629 (.node 27341 (.leaf (2,3,2,7,12)) (.node 27596 (.leaf (2,3,7,9,12)) (.leaf (2,3,2,11,12)))) (.node 28169 (.leaf (2,4,4,11,12)) (.node 28355 (.leaf (2,4,7,1,13)) (.leaf (2,1,9,2,13))))))) (.node 30464 (.node 29345 (.node 29156 (.node 28829 (.leaf (2,3,4,4,13)) (.node 28841 (.leaf (2,4,7,5,13)) (.leaf (2,3,8,5,13)))) (.node 29330 (.leaf (2,3,7,7,13)) (.node 29339 (.leaf (2,1,8,8,13)) (.leaf (2,4,8,8,13))))) (.node 29750 (.node 29351 (.leaf (2,1,9,8,13)) (.node 29660 (.leaf (2,3,9,8,13)) (.leaf (2,1,8,10,13)))) (.node 29981 (.leaf (2,1,3,11,13)) (.node 30251 (.leaf (2,3,7,12,13)) (.leaf (2,3,3,1,14)))))) (.node 31445 (.node 30506 (.node 30476 (.leaf (2,4,6,2,14)) (.node 30491 (.leaf (2,3,7,2,14)) (.leaf (2,3,8,2,14)))) (.node 30794 (.leaf (2,3,9,2,14)) (.node 30980 (.leaf (2,4,6,4,14)) (.leaf (2,1,8,5,14))))) (.node 32141 (.node 31895 (.leaf (2,1,6,8,14)) (.node 31916 (.leaf (2,1,3,11,14)) (.leaf (2,3,4,11,14)))) (.node 32765 (.leaf (2,3,8,12,14)) (.node 32885 (.leaf (2,1,6,3,15)) (.leaf (2,1,3,4,15)))))))) (.node 35795 (.node 34010 (.node 33371 (.node 33095 (.node 33041 (.leaf (2,1,4,4,15)) (.leaf (2,3,2,5,15))) (.node 33119 (.leaf (2,1,6,5,15)) (.node 33146 (.leaf (2,4,7,5,15)) (.leaf (2,3,9,5,15))))) (.node 33611 (.node 33560 (.leaf (2,3,2,7,15)) (.node 33566 (.leaf (2,1,4,8,15)) (.leaf (2,3,4,8,15)))) (.node 33806 (.leaf (2,3,7,8,15)) (.node 33866 (.leaf (2,3,9,9,15)) (.leaf (2,3,2,10,15)))))) (.node 35525 (.node 34979 (.node 34256 (.leaf (2,1,1,11,15)) (.node 34271 (.leaf (2,3,6,12,15)) (.leaf (2,3,7,12,15)))) (.node 35186 (.leaf (2,4,10,3,16)) (.node 35255 (.leaf (2,3,2,5,16)) (.leaf (2,1,7,5,16))))) (.node 35609 (.node 35540 (.leaf (2,1,3,7,16)) (.node 35576 (.leaf (2,1,4,7,16)) (.leaf (2,3,6,7,16)))) (.node 35615 (.leaf (2,4,8,7,16)) (.node 35774 (.leaf (2,1,9,7,16)) (.leaf (2,4,8,8,16))))))) (.node 37256 (.node 36794 (.node 36440 (.node 35876 (.leaf (2,1,10,8,16)) (.node 36176 (.leaf (2,3,4,9,16)) (.leaf (2,3,2,11,16)))) (.node 36671 (.leaf (2,1,9,12,16)) (.node 36761 (.leaf (2,3,2,1,17)) (.leaf (2,3,8,1,17))))) (.node 37085 (.node 36890 (.leaf (2,4,10,1,17)) (.node 36905 (.leaf (2,1,6,2,17)) (.leaf (2,1,7,2,17)))) (.node 37109 (.leaf (2,1,8,3,17)) (.node 37235 (.leaf (2,4,9,3,17)) (.leaf (2,1,7,4,17)))))) (.node 38906 (.node 38264 (.node 37385 (.leaf (2,3,8,4,17)) (.node 37805 (.leaf (2,1,6,5,17)) (.leaf (2,1,1,8,17)))) (.node 38846 (.leaf (2,4,9,10,17)) (.node 38900 (.leaf (2,3,4,1,18)) (.leaf (2,1,8,1,18))))) (.node 40370 (.node 39206 (.leaf (2,3,8,1,18)) (.node 40001 (.leaf (2,3,6,3,18)) (.leaf (2,3,4,8,18)))) (.node 40376 (.leaf (2,1,7,10,18)) (.node 40475 (.leaf (2,3,7,10,18)) (.leaf (2,1,3,11,18))))))))))

set_option maxRecDepth 100000 in
private def t14 : Tree :=
  (.node 17615 (.node 9265 (.node 5275 (.node 4079 (.node 2998 (.leaf (2,1,6,1,1)) (.node 3824 (.leaf (1,4,1,5,1)) (.leaf (2,4,1,10,1)))) (.node 4279 (.node 4124 (.leaf (2,4,7,11,1)) (.leaf (2,4,10,11,1))) (.node 4601 (.leaf (1,1,10,12,1)) (.leaf (2,3,9,1,2))))) (.node 8074 (.node 6913 (.node 5969 (.leaf (1,3,10,5,2)) (.leaf (2,4,1,10,2))) (.node 7220 (.leaf (1,4,9,2,3)) (.leaf (2,1,8,4,3)))) (.node 8180 (.node 8159 (.leaf (1,1,10,9,3)) (.leaf (2,4,4,10,3))) (.node 8249 (.leaf (2,1,6,10,3)) (.leaf (2,4,10,10,3)))))) (.node 13504 (.node 11165 (.node 10489 (.leaf (1,3,1,4,4)) (.node 10511 (.leaf (1,1,6,11,4)) (.leaf (2,3,7,11,4)))) (.node 11974 (.node 11240 (.leaf (2,1,7,2,5)) (.leaf (2,1,1,3,5))) (.node 13310 (.leaf (1,1,6,7,5)) (.leaf (2,1,7,2,6))))) (.node 16499 (.node 16459 (.node 14054 (.leaf (1,1,9,3,6)) (.leaf (2,4,1,7,6))) (.node 16484 (.leaf (1,1,8,8,7)) (.leaf (2,4,9,8,7)))) (.node 16894 (.node 16601 (.leaf (2,4,10,8,7)) (.leaf (2,3,6,9,7))) (.node 17143 (.leaf (1,1,4,11,7)) (.leaf (1,4,9,12,7))))))) (.node 30809 (.node 25453 (.node 23323 (.node 18104 (.leaf (2,1,8,2,8)) (.node 23170 (.leaf (2,4,7,5,8)) (.leaf (1,3,4,10,10)))) (.node 24470 (.node 23419 (.leaf (1,4,3,11,10)) (.leaf (1,1,10,11,10))) (.node 24806 (.leaf (2,1,3,5,11)) (.leaf (2,3,3,7,11))))) (.node 27389 (.node 26293 (.node 25535 (.leaf (1,4,2,11,11)) (.leaf (2,1,8,11,11))) (.node 26704 (.leaf (1,4,3,3,12)) (.leaf (1,1,9,5,12)))) (.node 28274 (.node 27761 (.leaf (2,4,10,9,12)) (.leaf (2,3,2,12,12))) (.node 28781 (.leaf (2,4,3,2,13)) (.leaf (2,3,4,5,13)))))) (.node 36830 (.node 33860 (.node 32969 (.node 31498 (.leaf (2,4,7,4,14)) (.leaf (1,4,9,8,14))) (.node 32999 (.leaf (2,4,8,4,15)) (.leaf (2,4,10,4,15)))) (.node 35699 (.node 34250 (.leaf (2,1,2,10,15)) (.leaf (2,1,6,12,15))) (.node 36298 (.leaf (2,4,3,8,16)) (.leaf (1,4,10,11,16))))) (.node 38354 (.node 37663 (.node 36958 (.leaf (2,1,2,2,17)) (.leaf (1,4,10,2,17))) (.node 38144 (.leaf (1,4,2,7,17)) (.leaf (2,4,1,10,17)))) (.node 39130 (.node 38893 (.leaf (2,4,4,11,17)) (.leaf (1,4,7,1,18))) (.node 39955 (.leaf (1,3,1,3,18)) (.leaf (1,3,1,8,18))))))))

set_option maxRecDepth 100000 in
private def t15 : Tree :=
  (.node 17105 (.node 8540 (.node 6206 (.node 3490 (.leaf (2,1,7,4,1)) (.node 5765 (.leaf (1,3,1,8,1)) (.leaf (2,1,10,8,2)))) (.node 6959 (.leaf (2,3,6,11,2)) (.node 7991 (.leaf (2,4,1,3,3)) (.leaf (2,3,4,9,3))))) (.node 14714 (.node 12755 (.leaf (2,1,8,12,3)) (.node 14405 (.leaf (2,1,3,12,5)) (.leaf (2,1,3,9,6)))) (.node 16655 (.leaf (2,4,1,11,6)) (.node 17096 (.leaf (2,1,10,9,7)) (.leaf (2,3,6,12,7)))))) (.node 34226 (.node 25691 (.node 18599 (.leaf (2,1,7,12,7)) (.node 22400 (.leaf (2,4,7,8,8)) (.leaf (2,1,8,5,10)))) (.node 29594 (.leaf (2,3,7,12,11)) (.node 32615 (.leaf (2,4,3,10,13)) (.leaf (2,1,7,2,15))))) (.node 39005 (.node 36131 (.leaf (2,3,4,12,15)) (.node 38435 (.leaf (2,3,10,10,16)) (.leaf (2,1,10,11,17)))) (.node 39581 (.leaf (2,1,4,2,18)) (.node 40145 (.leaf (2,3,9,5,18)) (.leaf (2,1,3,9,18)))))))

set_option maxRecDepth 100000 in
private def t16 : Tree :=
  (.node 14150 (.node 4885 (.node 3865 (.node 3101 (.leaf (1,3,10,4,1)) (.node 3761 (.leaf (2,3,8,5,1)) (.leaf (2,3,8,9,1)))) (.node 4091 (.node 3926 (.leaf (1,3,4,10,1)) (.leaf (2,3,8,10,1))) (.node 4256 (.leaf (2,3,8,11,1)) (.leaf (2,3,8,12,1))))) (.node 7165 (.node 6040 (.node 5825 (.leaf (1,3,6,3,2)) (.leaf (2,1,3,9,2))) (.node 6755 (.leaf (1,3,6,10,2)) (.leaf (2,1,10,1,3)))) (.node 8855 (.node 8578 (.leaf (1,3,4,4,3)) (.leaf (1,4,10,12,3))) (.node 9776 (.leaf (2,1,7,1,4)) (.leaf (2,3,2,7,4)))))) (.node 24185 (.node 16894 (.node 14389 (.node 14245 (.leaf (2,1,8,7,6)) (.leaf (1,3,3,8,6))) (.node 15296 (.leaf (1,1,2,9,6)) (.leaf (2,3,7,1,7)))) (.node 21640 (.node 18970 (.leaf (1,1,4,11,7)) (.leaf (1,3,10,10,8))) (.node 22339 (.leaf (1,3,1,1,10)) (.leaf (1,1,4,5,10))))) (.node 31288 (.node 30715 (.node 28316 (.leaf (2,1,6,3,11)) (.leaf (2,3,6,2,13))) (.node 30985 (.leaf (1,3,1,4,14)) (.leaf (1,3,8,5,14)))) (.node 37165 (.node 31940 (.leaf (1,4,6,7,14)) (.leaf (2,1,6,11,14))) (.node 37309 (.leaf (1,3,2,4,17)) (.leaf (1,1,1,5,17)))))))

set_option maxRecDepth 100000 in
private def t17 : Tree :=
  (.node 27163 (.node 16858 (.node 10363 (.node 7648 (.leaf (1,4,3,4,2)) (.node 9145 (.leaf (1,4,3,7,3)) (.leaf (1,3,4,3,4)))) (.node 11269 (.leaf (1,4,8,10,4)) (.node 14620 (.leaf (1,1,3,3,5)) (.leaf (1,3,6,10,6))))) (.node 21748 (.node 17608 (.leaf (1,4,1,11,7)) (.node 18958 (.leaf (1,4,7,2,8)) (.leaf (1,4,9,10,8)))) (.node 24808 (.node 22930 (.leaf (1,4,8,1,10)) (.leaf (1,3,10,8,10))) (.node 26188 (.leaf (1,4,3,7,11)) (.leaf (1,4,7,2,12)))))) (.node 33643 (.node 29269 (.node 27193 (.leaf (1,4,6,8,12)) (.node 27718 (.leaf (1,4,8,8,12)) (.leaf (1,4,10,11,12)))) (.node 30988 (.node 30523 (.leaf (1,1,4,8,13)) (.leaf (1,4,10,2,14))) (.node 31570 (.leaf (1,4,8,5,14)) (.leaf (1,3,3,9,14))))) (.node 36688 (.node 34210 (.leaf (1,4,9,8,15)) (.node 35668 (.leaf (1,3,3,12,15)) (.leaf (1,4,1,8,16)))) (.node 39583 (.node 37363 (.leaf (1,4,3,1,17)) (.leaf (1,4,4,5,17))) (.node 39913 (.leaf (1,4,9,5,18)) (.leaf (1,4,9,7,18)))))))

set_option maxRecDepth 100000 in
private def t18 : Tree :=
  (.node 27014 (.node 15209 (.node 13109 (.leaf (2,4,7,3,1)) (.node 13274 (.leaf (2,4,4,1,6)) (.leaf (2,4,4,2,6)))) (.node 16385 (.leaf (2,4,1,1,7)) (.node 19109 (.leaf (2,1,3,8,7)) (.leaf (2,4,8,11,8))))) (.node 32729 (.node 28529 (.leaf (2,4,7,7,12)) (.node 28859 (.leaf (2,4,9,3,13)) (.leaf (2,4,9,5,13)))) (.node 38219 (.node 36935 (.leaf (2,4,3,3,15)) (.leaf (2,1,9,2,17))) (.node 38849 (.leaf (2,4,6,10,17)) (.leaf (2,4,4,1,18))))))

set_option maxRecDepth 100000 in
private def t19 : Tree :=
  (.node 14470 (.node 7630 (.node 5680 (.node 4855 (.leaf (1,3,4,4,1)) (.leaf (1,3,4,3,2))) (.node 6070 (.leaf (1,3,4,8,2)) (.node 6385 (.leaf (1,3,8,10,2)) (.leaf (1,3,7,12,2))))) (.node 12280 (.node 8308 (.leaf (1,3,2,7,3)) (.node 10390 (.leaf (1,4,3,11,3)) (.leaf (1,3,10,10,4)))) (.node 13855 (.leaf (1,3,4,9,5)) (.node 14350 (.leaf (1,3,10,5,6)) (.leaf (1,3,10,8,6)))))) (.node 33100 (.node 25270 (.node 17755 (.leaf (1,3,7,9,6)) (.node 23359 (.leaf (1,3,6,3,8)) (.leaf (1,1,6,11,10)))) (.node 27055 (.leaf (1,3,1,10,11)) (.node 29920 (.leaf (1,3,10,7,12)) (.leaf (1,3,3,12,13))))) (.node 37999 (.node 35680 (.leaf (1,3,6,5,15)) (.node 37753 (.leaf (1,3,2,8,16)) (.leaf (1,4,8,7,17)))) (.node 38875 (.leaf (1,1,3,9,17)) (.node 39985 (.leaf (1,3,6,1,18)) (.leaf (1,3,3,8,18)))))))

set_option maxRecDepth 100000 in
private def t20 : Tree :=
  (.node 21839 (.node 14624 (.node 10034 (.node 5234 (.leaf (2,4,3,3,1)) (.node 7709 (.leaf (2,4,7,5,2)) (.leaf (2,4,7,7,3)))) (.node 12614 (.leaf (2,4,8,8,4)) (.node 13169 (.leaf (2,4,4,11,5)) (.leaf (2,4,8,1,6))))) (.node 18359 (.node 15419 (.leaf (2,4,6,10,6)) (.node 17120 (.leaf (2,4,4,2,7)) (.leaf (2,1,8,12,7)))) (.node 18869 (.leaf (2,4,2,7,8)) (.node 19034 (.leaf (2,4,3,10,8)) (.leaf (2,4,3,11,8)))))) (.node 29729 (.node 28484 (.node 25394 (.leaf (2,4,3,2,10)) (.node 27689 (.leaf (2,4,9,10,11)) (.leaf (2,4,8,11,12)))) (.node 28739 (.leaf (2,4,6,3,13)) (.node 29249 (.leaf (2,4,1,5,13)) (.leaf (2,4,2,8,13))))) (.node 35054 (.node 31214 (.leaf (2,4,1,11,13)) (.node 33149 (.leaf (2,4,1,7,14)) (.leaf (2,4,9,5,15)))) (.node 37904 (.leaf (2,4,4,4,16)) (.node 39035 (.leaf (2,4,7,8,17)) (.leaf (2,1,6,2,18)))))))

set_option maxRecDepth 100000 in
private def t21 : Tree :=
  (.node 18644 (.node 10136 (.node 6269 (.node 3793 (.node 2734 (.node 2534 (.leaf (2,4,10,1,1)) (.node 2689 (.leaf (2,4,3,2,1)) (.leaf (1,1,3,3,1)))) (.node 2953 (.node 2759 (.leaf (1,1,6,3,1)) (.leaf (2,4,7,3,1))) (.node 3433 (.leaf (1,4,9,4,1)) (.leaf (1,4,8,7,1))))) (.node 5465 (.node 3949 (.leaf (1,4,10,9,1)) (.node 4529 (.leaf (1,1,10,10,1)) (.leaf (2,4,4,1,2)))) (.node 5704 (.node 5600 (.leaf (2,1,1,7,2)) (.leaf (2,1,10,7,2))) (.node 5818 (.leaf (1,1,6,8,2)) (.leaf (1,4,2,9,2)))))) (.node 7813 (.node 7094 (.node 6659 (.leaf (2,4,10,11,2)) (.node 6905 (.leaf (2,4,3,1,3)) (.leaf (2,1,9,2,3)))) (.node 7379 (.node 7258 (.leaf (2,4,10,3,3)) (.leaf (1,4,10,4,3))) (.node 7664 (.leaf (2,4,7,5,3)) (.leaf (2,4,4,7,3))))) (.node 9920 (.node 8179 (.leaf (1,4,3,8,3)) (.node 9274 (.leaf (1,1,6,10,3)) (.leaf (1,1,2,4,4)))) (.node 10033 (.node 9958 (.leaf (2,1,1,8,4)) (.leaf (1,4,3,8,4))) (.node 10048 (.leaf (1,4,8,8,4)) (.leaf (1,4,9,8,4))))))) (.node 14983 (.node 13753 (.node 12439 (.node 10490 (.leaf (2,3,4,9,4)) (.node 11615 (.leaf (2,1,6,11,4)) (.leaf (2,1,4,5,5)))) (.node 12539 (.node 12499 (.leaf (1,1,4,10,5)) (.leaf (1,1,8,10,5))) (.node 13634 (.leaf (2,4,10,10,5)) (.leaf (2,4,6,4,6))))) (.node 14518 (.node 14149 (.leaf (1,4,3,5,6)) (.node 14224 (.leaf (1,1,8,7,6)) (.leaf (1,1,2,8,6)))) (.node 14809 (.node 14569 (.leaf (1,4,10,9,6)) (.leaf (1,1,3,10,6))) (.node 14849 (.leaf (1,1,8,11,6)) (.leaf (2,4,10,11,6)))))) (.node 16405 (.node 15629 (.node 15344 (.leaf (1,4,8,12,6)) (.node 15494 (.leaf (2,4,10,1,7)) (.leaf (2,4,9,2,7)))) (.node 16003 (.node 15971 (.leaf (2,4,7,3,7)) (.leaf (2,3,8,5,7))) (.node 16334 (.leaf (1,4,10,5,7)) (.leaf (2,4,10,7,7))))) (.node 17489 (.node 16904 (.node 16648 (.leaf (1,3,4,8,7)) (.leaf (1,4,9,9,7))) (.node 17384 (.leaf (2,4,4,11,7)) (.leaf (2,4,3,1,8)))) (.node 18455 (.node 18358 (.leaf (2,4,10,1,8)) (.leaf (1,4,2,7,8))) (.node 18530 (.leaf (2,1,9,7,8)) (.leaf (2,1,3,8,8)))))))) (.node 31579 (.node 27124 (.node 24913 (.node 21679 (.node 18703 (.leaf (2,4,10,8,8)) (.node 19009 (.leaf (1,4,3,9,8)) (.leaf (1,1,2,11,8)))) (.node 23203 (.node 22439 (.leaf (1,1,4,1,10)) (.leaf (2,4,10,5,10))) (.node 24365 (.leaf (1,4,6,10,10)) (.leaf (2,1,7,4,11))))) (.node 26129 (.node 25079 (.leaf (1,4,10,7,11)) (.node 25556 (.leaf (2,4,10,8,11)) (.leaf (2,3,9,11,11)))) (.node 26729 (.node 26260 (.leaf (2,4,3,2,12)) (.leaf (1,3,1,3,12))) (.node 26924 (.leaf (2,4,10,5,12)) (.leaf (2,4,1,7,12)))))) (.node 27749 (.node 27343 (.node 27161 (.leaf (1,1,4,8,12)) (.node 27194 (.leaf (2,3,6,8,12)) (.leaf (2,4,8,8,12)))) (.node 27529 (.node 27388 (.leaf (1,4,7,9,12)) (.leaf (1,4,10,9,12))) (.node 27659 (.leaf (1,1,9,10,12)) (.leaf (2,4,6,11,12))))) (.node 29699 (.node 28183 (.leaf (2,4,1,12,12)) (.node 29414 (.leaf (1,4,8,1,13)) (.leaf (2,4,2,9,13)))) (.node 30524 (.node 30220 (.leaf (2,4,10,10,13)) (.leaf (1,3,1,1,14))) (.node 30958 (.leaf (2,4,10,2,14)) (.leaf (1,4,6,5,14))))))) (.node 35305 (.node 33134 (.node 32669 (.node 31648 (.leaf (1,1,4,9,14)) (.node 31963 (.leaf (1,4,8,9,14)) (.leaf (1,4,7,11,14)))) (.node 33029 (.node 32728 (.leaf (2,4,10,2,15)) (.leaf (1,4,3,3,15))) (.node 33043 (.leaf (2,4,1,5,15)) (.leaf (1,4,2,5,15))))) (.node 33950 (.node 33359 (.leaf (2,4,8,5,15)) (.node 33433 (.leaf (2,4,1,7,15)) (.leaf (1,4,6,7,15)))) (.node 34210 (.node 33974 (.leaf (2,1,8,10,15)) (.leaf (2,4,9,10,15))) (.node 35245 (.leaf (1,3,3,12,15)) (.leaf (1,3,6,5,16)))))) (.node 37124 (.node 35639 (.node 35549 (.leaf (1,3,10,5,16)) (.node 35569 (.leaf (2,4,4,7,16)) (.leaf (1,1,6,7,16)))) (.node 35839 (.node 35735 (.leaf (2,4,10,7,16)) (.leaf (2,1,6,8,16))) (.node 37079 (.leaf (1,1,2,9,16)) (.leaf (2,4,7,3,17))))) (.node 39266 (.node 38930 (.node 37241 (.leaf (2,4,10,3,17)) (.leaf (2,3,7,4,17))) (.node 38938 (.leaf (2,1,10,1,18)) (.leaf (1,4,10,1,18)))) (.node 40414 (.node 39904 (.leaf (2,3,10,3,18)) (.leaf (1,1,9,7,18))) (.node 40528 (.leaf (1,1,10,10,18)) (.leaf (1,4,6,11,18)))))))))

set_option maxRecDepth 100000 in
private def t22 : Tree :=
  (.node 24065 (.node 8816 (.node 5600 (.node 4085 (.node 3410 (.leaf (2,3,2,5,1)) (.node 4055 (.leaf (2,1,7,7,1)) (.leaf (2,1,6,11,1)))) (.node 4525 (.leaf (2,1,8,11,1)) (.node 4736 (.leaf (1,3,4,1,2)) (.leaf (2,3,7,2,2))))) (.node 6836 (.node 5990 (.leaf (2,1,10,7,2)) (.node 6134 (.leaf (2,1,3,10,2)) (.leaf (2,4,1,11,2)))) (.node 7070 (.leaf (2,3,4,2,3)) (.node 8126 (.leaf (2,1,9,3,3)) (.leaf (2,3,2,10,3)))))) (.node 13850 (.node 11216 (.node 10045 (.leaf (2,3,4,1,4)) (.node 10496 (.leaf (1,3,9,8,4)) (.leaf (2,3,6,11,4)))) (.node 12434 (.leaf (2,3,10,2,5)) (.node 13150 (.leaf (2,4,3,10,5)) (.leaf (1,3,7,1,6))))) (.node 17636 (.node 14135 (.leaf (2,1,10,5,6)) (.node 15230 (.leaf (2,1,7,7,6)) (.leaf (2,1,3,1,7)))) (.node 22640 (.node 18935 (.leaf (2,3,9,2,8)) (.leaf (2,1,8,10,8))) (.node 22655 (.leaf (2,1,2,7,10)) (.leaf (2,1,3,7,10))))))) (.node 33715 (.node 29105 (.node 26171 (.node 24545 (.leaf (2,1,9,2,11)) (.node 25048 (.leaf (2,1,8,5,11)) (.leaf (1,4,8,8,11)))) (.node 27859 (.leaf (2,3,6,2,12)) (.node 28286 (.leaf (1,1,9,12,12)) (.leaf (2,3,4,2,13))))) (.node 32570 (.node 29861 (.leaf (2,1,4,7,13)) (.node 30971 (.leaf (2,3,10,11,13)) (.leaf (2,3,7,5,14)))) (.node 32786 (.leaf (2,1,4,2,15)) (.node 33455 (.leaf (2,3,7,3,15)) (.leaf (2,1,8,7,15)))))) (.node 36910 (.node 34700 (.node 33925 (.leaf (1,3,3,9,15)) (.node 34691 (.leaf (1,3,6,10,15)) (.leaf (2,3,2,2,16)))) (.node 35771 (.leaf (2,1,3,2,16)) (.node 35830 (.leaf (2,3,8,8,16)) (.leaf (1,3,1,9,16))))) (.node 37886 (.node 37165 (.leaf (1,3,7,2,17)) (.node 37715 (.leaf (1,3,2,4,17)) (.leaf (2,1,6,7,17)))) (.node 38480 (.node 38255 (.leaf (2,3,6,8,17)) (.leaf (2,1,9,10,17))) (.node 40660 (.leaf (2,1,2,12,17)) (.leaf (1,3,4,12,18))))))))

set_option maxRecDepth 100000 in
private def t23 : Tree :=
  (.node 23225 (.node 12445 (.node 8815 (.node 4784 (.node 3445 (.node 3080 (.leaf (2,3,6,1,1)) (.leaf (2,1,7,5,1))) (.node 3565 (.leaf (1,3,9,7,1)) (.node 4615 (.leaf (1,3,6,8,1)) (.leaf (1,3,10,1,2))))) (.node 6094 (.node 4990 (.leaf (2,4,10,2,2)) (.leaf (1,3,2,4,2))) (.node 7945 (.leaf (1,1,10,10,2)) (.node 8110 (.leaf (1,3,1,9,3)) (.leaf (1,3,1,10,3)))))) (.node 11420 (.node 9460 (.node 9220 (.leaf (1,3,4,1,4)) (.leaf (1,3,9,3,4))) (.node 11030 (.leaf (1,3,3,5,4)) (.node 11248 (.leaf (2,1,9,1,5)) (.leaf (1,4,1,3,5))))) (.node 11714 (.node 11660 (.leaf (2,1,2,4,5)) (.leaf (2,1,7,5,5))) (.node 11935 (.leaf (2,4,10,5,5)) (.node 12280 (.leaf (1,3,3,7,5)) (.leaf (1,3,4,9,5))))))) (.node 18385 (.node 14165 (.node 13319 (.node 12583 (.leaf (1,3,4,10,5)) (.leaf (1,4,2,11,5))) (.node 13390 (.leaf (2,4,7,2,6)) (.node 13460 (.leaf (1,3,1,3,6)) (.leaf (2,1,6,3,6))))) (.node 14644 (.node 14620 (.leaf (2,1,9,7,6)) (.leaf (1,3,6,10,6))) (.node 17359 (.leaf (1,1,8,10,6)) (.node 17650 (.leaf (1,1,2,1,8)) (.leaf (1,3,10,2,8)))))) (.node 21971 (.node 18715 (.node 18685 (.leaf (1,3,4,7,8)) (.leaf (1,3,2,9,8))) (.node 19124 (.leaf (1,3,4,9,8)) (.node 21806 (.leaf (2,4,9,11,8)) (.leaf (2,3,1,2,10))))) (.node 22435 (.node 22270 (.leaf (2,3,1,3,10)) (.node 22301 (.leaf (1,3,10,4,10)) (.leaf (2,3,1,5,10)))) (.node 22769 (.leaf (1,3,10,5,10)) (.node 22796 (.leaf (2,4,10,7,10)) (.leaf (2,3,1,8,10)))))))) (.node 31504 (.node 26954 (.node 25180 (.node 23455 (.node 23291 (.leaf (2,1,8,10,10)) (.leaf (2,3,1,11,10))) (.node 23560 (.leaf (1,3,1,12,10)) (.node 24280 (.leaf (1,3,8,12,10)) (.leaf (1,3,1,4,11))))) (.node 25574 (.node 25270 (.leaf (1,3,6,9,11)) (.leaf (1,3,1,10,11))) (.node 26066 (.leaf (2,4,10,11,11)) (.node 26365 (.leaf (2,3,10,1,12)) (.leaf (1,3,8,3,12)))))) (.node 28450 (.node 27155 (.node 27055 (.leaf (2,4,3,7,12)) (.leaf (1,3,10,7,12))) (.node 27371 (.leaf (2,1,6,8,12)) (.node 27385 (.leaf (2,3,9,9,12)) (.leaf (1,3,10,9,12))))) (.node 30734 (.node 28784 (.leaf (1,3,4,3,13)) (.node 30689 (.leaf (2,4,4,5,13)) (.leaf (2,4,10,3,14)))) (.node 30791 (.leaf (2,4,2,4,14)) (.node 31210 (.leaf (2,3,6,4,14)) (.leaf (1,3,1,7,14))))))) (.node 34855 (.node 32699 (.node 31720 (.node 31570 (.leaf (1,1,10,8,14)) (.leaf (1,3,3,9,14))) (.node 32380 (.leaf (1,3,2,10,14)) (.node 32486 (.leaf (1,3,2,1,15)) (.leaf (2,3,9,1,15))))) (.node 33355 (.node 32900 (.leaf (2,4,1,3,15)) (.leaf (2,1,4,4,15))) (.node 34045 (.leaf (1,3,1,7,15)) (.node 34649 (.leaf (1,3,3,11,15)) (.leaf (2,4,10,1,16)))))) (.node 37645 (.node 35765 (.node 35744 (.leaf (1,3,2,3,16)) (.leaf (2,4,6,8,16))) (.node 36235 (.leaf (2,1,8,8,16)) (.node 37030 (.leaf (1,3,6,11,16)) (.leaf (1,3,4,3,17))))) (.node 39265 (.node 37945 (.leaf (1,3,1,7,17)) (.node 38249 (.leaf (1,3,10,8,17)) (.leaf (2,4,8,10,17)))) (.node 39373 (.leaf (1,3,10,3,18)) (.node 39865 (.leaf (1,4,6,4,18)) (.leaf (1,3,6,7,18)))))))))

set_option maxRecDepth 100000 in
private def t24 : Tree :=
  (.node 24853 (.node 13270 (.node 6418 (.node 3013 (.node 2998 (.leaf (1,4,4,1,1)) (.leaf (1,4,1,5,1))) (.node 5908 (.leaf (1,4,2,5,1)) (.node 6133 (.leaf (1,4,8,9,2)) (.leaf (1,4,1,11,2))))) (.node 9118 (.node 6703 (.leaf (1,4,9,12,2)) (.node 8053 (.leaf (1,4,6,1,3)) (.leaf (1,4,8,9,3)))) (.node 12583 (.leaf (1,4,2,3,4)) (.node 12688 (.leaf (1,4,2,11,5)) (.leaf (1,4,9,11,5)))))) (.node 18748 (.node 15238 (.node 14473 (.leaf (1,3,4,2,6)) (.leaf (1,4,7,9,6))) (.node 15313 (.leaf (1,4,3,1,7)) (.node 16693 (.leaf (1,4,8,1,7)) (.leaf (1,4,1,10,7))))) (.node 22993 (.node 19198 (.leaf (1,4,6,9,8)) (.node 19288 (.leaf (1,4,3,12,8)) (.leaf (1,4,9,12,8)))) (.node 23095 (.leaf (1,4,3,9,10)) (.node 23293 (.leaf (1,3,10,9,10)) (.leaf (1,4,1,11,10))))))) (.node 33394 (.node 29845 (.node 26548 (.node 24883 (.leaf (1,4,6,7,11)) (.leaf (1,4,8,7,11))) (.node 27748 (.leaf (1,4,9,4,12)) (.node 28828 (.leaf (1,4,1,12,12)) (.leaf (1,4,7,5,13))))) (.node 31618 (.node 31378 (.leaf (1,3,9,11,13)) (.node 31408 (.leaf (1,4,1,8,14)) (.leaf (1,4,3,8,14)))) (.node 32383 (.leaf (1,4,6,9,14)) (.node 33373 (.leaf (1,4,2,1,15)) (.leaf (1,4,2,7,15)))))) (.node 36193 (.node 34999 (.node 33898 (.leaf (1,1,4,7,15)) (.node 34135 (.leaf (1,4,4,10,15)) (.leaf (1,3,9,11,15)))) (.node 35503 (.leaf (1,1,1,4,16)) (.node 35623 (.leaf (1,4,1,7,16)) (.leaf (1,4,9,7,16))))) (.node 38833 (.node 36340 (.leaf (1,4,3,11,16)) (.node 37273 (.leaf (1,3,2,12,16)) (.leaf (1,4,9,4,17)))) (.node 38935 (.leaf (1,4,3,1,18)) (.node 39298 (.leaf (1,3,10,1,18)) (.leaf (1,4,1,4,18))))))))

set_option maxRecDepth 100000 in
private def t25 : Tree :=
  (.node 26044 (.node 15629 (.node 6659 (.node 4739 (.node 3929 (.leaf (2,4,10,5,1)) (.leaf (2,4,8,10,1))) (.node 5234 (.leaf (2,4,7,2,2)) (.leaf (2,4,7,5,2)))) (.node 9434 (.node 7859 (.leaf (2,4,3,1,3)) (.leaf (2,4,6,8,3))) (.node 11624 (.leaf (2,4,1,5,4)) (.node 13829 (.leaf (2,4,4,5,5)) (.leaf (2,4,8,5,6)))))) (.node 18425 (.node 17444 (.node 15704 (.leaf (2,4,7,3,7)) (.leaf (2,4,1,4,7))) (.node 17804 (.leaf (2,4,7,1,8)) (.leaf (2,4,9,3,8)))) (.node 22379 (.node 21839 (.leaf (2,1,7,7,8)) (.leaf (2,4,3,2,10))) (.node 22664 (.leaf (2,4,6,5,10)) (.node 25708 (.leaf (2,4,3,7,10)) (.leaf (1,4,8,12,11))))))) (.node 33358 (.node 30494 (.node 26624 (.node 26219 (.leaf (1,1,9,1,12)) (.leaf (2,4,9,2,12))) (.node 28124 (.leaf (2,4,3,5,12)) (.leaf (2,4,4,1,13)))) (.node 31214 (.node 30554 (.leaf (2,4,8,2,14)) (.leaf (2,4,1,3,14))) (.node 32075 (.leaf (2,4,1,7,14)) (.node 32534 (.leaf (2,1,4,12,14)) (.leaf (2,4,1,2,15)))))) (.node 37034 (.node 33719 (.node 33404 (.leaf (1,4,1,7,15)) (.leaf (2,4,4,7,15))) (.node 35624 (.leaf (2,4,3,9,15)) (.leaf (2,4,9,7,16)))) (.node 39464 (.node 37754 (.leaf (2,4,4,3,17)) (.leaf (2,4,8,7,17))) (.node 40379 (.leaf (2,4,1,5,18)) (.node 40484 (.leaf (2,4,7,10,18)) (.leaf (2,4,3,11,18))))))))

set_option maxRecDepth 100000 in
private def t26 : Tree :=
  (.node 17980 (.node 9550 (.node 4975 (.node 3610 (.node 3490 (.leaf (1,1,4,5,1)) (.leaf (1,3,1,8,1))) (.node 4945 (.leaf (1,3,9,8,1)) (.leaf (1,3,10,3,2)))) (.node 7945 (.node 6670 (.leaf (1,3,1,4,2)) (.leaf (1,3,4,1,3))) (.node 8890 (.leaf (1,3,1,9,3)) (.node 9475 (.leaf (1,3,9,1,4)) (.leaf (1,3,4,5,4)))))) (.node 13390 (.node 10930 (.node 10723 (.leaf (1,3,9,5,4)) (.leaf (1,4,10,12,4))) (.node 10960 (.leaf (1,3,2,1,5)) (.node 12118 (.leaf (1,3,4,1,5)) (.leaf (1,4,4,8,5))))) (.node 15445 (.node 14590 (.leaf (1,3,1,3,6)) (.leaf (1,3,4,10,6))) (.node 15463 (.leaf (1,3,6,2,7)) (.node 17530 (.leaf (1,4,7,2,7)) (.leaf (1,3,2,2,8))))))) (.node 26500 (.node 23590 (.node 18673 (.node 18385 (.leaf (1,3,10,4,8)) (.leaf (1,3,4,7,8))) (.node 19165 (.leaf (1,4,1,9,8)) (.node 23575 (.leaf (1,3,1,12,8)) (.leaf (1,3,9,12,10))))) (.node 24580 (.node 24109 (.leaf (1,3,10,12,10)) (.leaf (1,1,1,3,11))) (.node 25675 (.leaf (1,3,10,5,11)) (.node 26200 (.leaf (1,3,6,12,11)) (.leaf (1,3,8,2,12)))))) (.node 32470 (.node 30895 (.node 26560 (.leaf (1,3,6,4,12)) (.leaf (1,3,10,4,12))) (.node 31420 (.leaf (1,3,2,5,14)) (.node 31675 (.leaf (1,3,4,8,14)) (.leaf (1,3,10,9,14))))) (.node 35995 (.node 35845 (.leaf (1,3,8,1,15)) (.leaf (1,3,2,9,16))) (.node 39265 (.leaf (1,3,1,10,16)) (.node 40120 (.leaf (1,3,10,3,18)) (.leaf (1,3,1,9,18))))))))

set_option maxRecDepth 100000 in
private def t27 : Tree :=
  (.node 22184 (.node 11954 (.node 5810 (.node 3959 (.node 3824 (.leaf (2,1,3,8,1)) (.leaf (2,4,1,10,1))) (.node 4904 (.leaf (2,4,10,10,1)) (.leaf (2,4,7,3,2)))) (.node 7814 (.node 5924 (.leaf (2,1,2,9,2)) (.leaf (2,4,9,9,2))) (.node 7919 (.leaf (2,4,3,8,3)) (.leaf (2,4,10,8,3))))) (.node 17684 (.node 14804 (.node 13229 (.leaf (2,4,4,7,5)) (.leaf (2,4,1,2,6))) (.node 15794 (.leaf (2,4,7,11,6)) (.leaf (2,4,7,4,7)))) (.node 21674 (.node 19094 (.leaf (2,4,1,3,8)) (.leaf (2,4,7,11,8))) (.node 21764 (.leaf (2,4,3,1,10)) (.leaf (2,4,9,1,10)))))) (.node 31865 (.node 26624 (.node 26354 (.node 23039 (.leaf (2,4,4,4,10)) (.leaf (2,4,6,9,10))) (.node 26429 (.leaf (2,4,7,3,12)) (.leaf (2,4,1,4,12)))) (.node 30824 (.node 28769 (.leaf (2,4,3,5,12)) (.leaf (2,4,3,5,13))) (.node 31469 (.leaf (2,4,8,4,14)) (.leaf (2,4,7,8,14))))) (.node 35789 (.node 32534 (.node 32399 (.leaf (2,1,1,11,14)) (.leaf (2,4,3,1,15))) (.node 33734 (.leaf (2,4,1,2,15)) (.leaf (2,4,4,9,15)))) (.node 37679 (.node 36029 (.leaf (2,4,9,8,16)) (.leaf (2,4,3,10,16))) (.node 38189 (.leaf (2,4,3,7,17)) (.node 38309 (.leaf (2,4,4,10,17)) (.leaf (2,4,1,11,17))))))))

set_option maxRecDepth 100000 in
private def t28 : Tree :=
  (.node 17860 (.node 12674 (.node 5575 (.node 5264 (.leaf (2,1,1,8,1)) (.leaf (2,4,9,5,2))) (.node 7151 (.leaf (1,3,8,7,2)) (.node 10435 (.leaf (2,3,3,4,3)) (.leaf (1,3,2,11,4))))) (.node 15250 (.node 13573 (.leaf (2,4,8,11,5)) (.leaf (1,4,2,4,6))) (.node 15565 (.leaf (1,3,4,1,7)) (.node 16490 (.leaf (1,3,3,3,7)) (.leaf (2,1,10,8,7)))))) (.node 34874 (.node 23365 (.node 21854 (.leaf (1,3,2,4,8)) (.leaf (2,4,4,2,10))) (.node 31304 (.leaf (1,3,6,11,10)) (.node 32623 (.leaf (2,4,7,7,14)) (.leaf (1,4,7,2,15))))) (.node 36659 (.node 35140 (.leaf (2,4,3,3,16)) (.leaf (1,3,10,4,16))) (.node 40360 (.leaf (2,4,1,1,17)) (.node 40639 (.leaf (1,3,6,10,18)) (.leaf (1,1,3,12,18)))))))

set_option maxRecDepth 100000 in
private def t29 : Tree :=
  (.node 24209 (.node 14159 (.node 10949 (.leaf (1,4,9,12,3)) (.leaf (2,4,3,1,5))) (.node 17389 (.leaf (2,4,8,7,6)) (.leaf (1,1,4,1,8)))) (.node 26384 (.node 25115 (.leaf (2,4,7,3,11)) (.leaf (2,1,2,9,11))) (.node 28319 (.leaf (2,4,9,3,12)) (.node 32414 (.leaf (2,4,6,2,13)) (.leaf (2,4,4,1,15))))))

set_option maxRecDepth 100000 in
private def t30 : Tree :=
  (.node 36164 (.node 19199 (.node 3463 (.leaf (1,1,3,5,1)) (.node 11113 (.leaf (1,4,10,7,1)) (.leaf (1,4,3,2,5)))) (.node 29894 (.leaf (2,4,3,12,8)) (.node 31739 (.leaf (2,4,1,12,13)) (.leaf (2,4,3,10,14))))) (.node 39058 (.node 38564 (.leaf (2,4,1,11,16)) (.node 38939 (.leaf (2,4,7,12,17)) (.leaf (2,4,10,1,18)))) (.node 39269 (.node 39104 (.leaf (1,4,7,2,18)) (.leaf (2,4,10,2,18))) (.node 39929 (.leaf (2,4,10,3,18)) (.leaf (2,4,10,7,18))))))

set_option maxRecDepth 100000 in
private def t31 : Tree :=
  (.node 18829 (.node 9805 (.node 7060 (.leaf (1,4,9,3,1)) (.leaf (1,3,8,3,3))) (.node 11410 (.leaf (1,3,4,7,4)) (.node 16855 (.leaf (1,3,1,4,5)) (.leaf (1,3,1,11,7))))) (.node 32938 (.node 23464 (.leaf (1,1,1,10,8)) (.node 27460 (.leaf (1,1,2,12,10)) (.leaf (1,3,4,10,12)))) (.node 34519 (.leaf (1,4,6,4,15)) (.node 36025 (.leaf (1,1,2,1,16)) (.leaf (1,3,3,10,16))))))

set_option maxRecDepth 100000 in
private def t32 : Tree :=
  (.leaf (2,1,8,9,14))

set_option maxRecDepth 100000 in
private def t33 : Tree :=
  (.node 23899 (.leaf (1,4,1,3,10)) (.leaf (1,1,9,1,11)))

set_option maxRecDepth 100000 in
private def t34 : Tree :=
  (.node 29315 (.leaf (2,3,1,11,7)) (.leaf (2,1,7,8,13)))

set_option maxRecDepth 100000 in
private def t35 : Tree :=
  (.node 30763 (.node 19139 (.node 14084 (.node 8399 (.node 4948 (.leaf (2,4,4,5,1)) (.node 7228 (.leaf (1,4,10,3,2)) (.leaf (1,4,8,4,3)))) (.node 13153 (.node 12769 (.leaf (2,4,9,11,3)) (.leaf (1,1,4,12,5))) (.node 13364 (.leaf (1,4,7,1,6)) (.leaf (2,4,10,2,6))))) (.node 17029 (.node 15703 (.node 15344 (.leaf (2,4,3,7,6)) (.leaf (2,4,10,1,7))) (.node 16799 (.leaf (1,4,1,4,7)) (.leaf (2,4,8,10,7)))) (.node 18674 (.node 18059 (.leaf (1,1,2,12,7)) (.leaf (2,4,4,5,8))) (.node 19000 (.leaf (2,4,1,9,8)) (.leaf (1,3,1,11,8)))))) (.node 25699 (.node 24313 (.node 23099 (.node 22700 (.leaf (2,4,10,11,8)) (.leaf (2,1,6,7,10))) (.node 23524 (.leaf (2,4,10,9,10)) (.leaf (1,1,6,12,10)))) (.node 25234 (.node 25069 (.leaf (1,4,3,4,11)) (.leaf (1,1,10,8,11))) (.node 25543 (.leaf (1,1,10,9,11)) (.leaf (1,4,8,11,11))))) (.node 27284 (.node 26444 (.node 26264 (.leaf (1,1,8,12,11)) (.leaf (2,4,1,3,12))) (.node 27059 (.leaf (2,4,2,4,12)) (.leaf (2,4,10,7,12)))) (.node 28334 (.node 27695 (.leaf (2,4,3,9,12)) (.leaf (2,1,9,11,12))) (.node 28874 (.leaf (2,4,7,2,13)) (.leaf (2,4,10,5,13))))))) (.node 38279 (.node 33599 (.node 31894 (.node 30974 (.node 30854 (.leaf (1,4,4,4,14)) (.leaf (2,4,10,4,14))) (.node 31454 (.leaf (2,4,7,5,14)) (.leaf (2,4,6,8,14)))) (.node 32864 (.node 32834 (.leaf (1,1,3,11,14)) (.leaf (2,4,10,3,15))) (.node 32938 (.leaf (2,4,1,4,15)) (.leaf (1,4,6,4,15))))) (.node 36104 (.node 34709 (.node 34679 (.leaf (2,4,6,8,15)) (.leaf (2,4,1,2,16))) (.node 35804 (.leaf (2,4,3,2,16)) (.leaf (2,4,10,8,16)))) (.node 37168 (.node 36349 (.leaf (2,4,8,10,16)) (.leaf (1,1,3,12,16))) (.node 37649 (.leaf (1,4,2,4,17)) (.leaf (2,4,1,7,17)))))) (.node 39554 (.node 39059 (.node 38930 (.node 38429 (.leaf (2,4,10,10,17)) (.leaf (2,4,9,11,17))) (.node 38999 (.leaf (2,1,10,1,18)) (.leaf (2,4,3,2,18)))) (.node 39374 (.node 39134 (.leaf (2,4,7,2,18)) (.leaf (2,4,1,3,18))) (.node 39509 (.leaf (2,4,6,4,18)) (.leaf (2,4,4,5,18))))) (.node 40139 (.node 39824 (.node 39794 (.leaf (2,4,7,5,18)) (.leaf (2,4,1,7,18))) (.node 40064 (.leaf (2,4,3,7,18)) (.leaf (2,4,8,8,18)))) (.node 40495 (.node 40409 (.leaf (2,4,2,9,18)) (.leaf (2,4,9,10,18))) (.node 40499 (.leaf (1,3,4,11,18)) (.leaf (2,4,4,11,18))))))))

set_option maxRecDepth 100000 in
private def t36 : Tree :=
  (.node 23149 (.node 12205 (.node 9010 (.node 5914 (.node 3514 (.node 3100 (.leaf (1,1,2,1,1)) (.leaf (1,3,8,5,1))) (.node 3763 (.leaf (1,1,3,8,1)) (.node 5509 (.leaf (1,4,8,9,1)) (.leaf (1,1,4,7,2))))) (.node 7240 (.node 6880 (.leaf (1,1,9,9,2)) (.leaf (1,3,7,2,3))) (.node 7795 (.leaf (1,3,9,4,3)) (.node 8014 (.leaf (1,3,2,8,3)) (.leaf (1,1,6,9,3)))))) (.node 10369 (.node 9538 (.node 9214 (.leaf (1,3,6,2,4)) (.leaf (1,1,9,3,4))) (.node 9799 (.leaf (1,4,8,5,4)) (.node 9955 (.leaf (1,1,4,7,4)) (.leaf (1,3,3,8,4))))) (.node 11530 (.node 11170 (.leaf (1,1,9,10,4)) (.node 11485 (.leaf (1,3,7,2,5)) (.leaf (1,3,6,4,5)))) (.node 11698 (.leaf (1,3,9,4,5)) (.node 12088 (.leaf (1,4,9,5,5)) (.leaf (1,4,2,8,5))))))) (.node 16369 (.node 13270 (.node 12445 (.node 12274 (.leaf (1,3,10,8,5)) (.leaf (1,1,4,9,5))) (.node 12679 (.leaf (1,3,4,10,5)) (.node 12859 (.leaf (1,1,9,11,5)) (.leaf (1,1,10,12,5))))) (.node 14320 (.node 14134 (.leaf (1,3,4,2,6)) (.leaf (1,1,7,7,6))) (.node 14545 (.leaf (1,3,8,8,6)) (.node 14980 (.leaf (1,3,1,10,6)) (.leaf (1,3,8,12,6)))))) (.node 19243 (.node 16825 (.node 16813 (.leaf (1,1,2,8,7)) (.leaf (1,4,9,10,7))) (.node 17065 (.leaf (1,3,10,10,7)) (.node 17530 (.leaf (1,3,4,12,7)) (.leaf (1,3,2,2,8))))) (.node 22915 (.node 21640 (.leaf (1,4,6,12,8)) (.node 22408 (.leaf (1,3,1,1,10)) (.leaf (1,4,8,5,10)))) (.node 22954 (.leaf (1,3,9,8,10)) (.node 23083 (.leaf (1,1,1,9,10)) (.leaf (1,4,9,9,10)))))))) (.node 30718 (.node 26470 (.node 24895 (.node 23800 (.node 23305 (.leaf (1,1,3,10,10)) (.leaf (1,3,2,11,10))) (.node 24160 (.leaf (1,3,2,1,11)) (.node 24493 (.leaf (1,3,4,3,11)) (.leaf (1,4,4,5,11))))) (.node 25054 (.node 24943 (.leaf (1,3,9,7,11)) (.leaf (1,4,1,8,11))) (.node 25720 (.leaf (1,1,9,8,11)) (.node 26215 (.leaf (1,3,9,12,11)) (.leaf (1,3,9,2,12)))))) (.node 28348 (.node 27385 (.node 27274 (.leaf (1,3,4,4,12)) (.leaf (1,1,3,9,12))) (.node 27535 (.leaf (1,3,10,9,12)) (.node 27703 (.leaf (1,3,9,10,12)) (.leaf (1,4,9,11,12))))) (.node 29413 (.node 28375 (.leaf (1,4,8,2,13)) (.node 28753 (.leaf (1,3,10,2,13)) (.leaf (1,4,2,5,13)))) (.node 29800 (.leaf (1,4,2,9,13)) (.node 30484 (.leaf (1,3,6,11,13)) (.leaf (1,1,8,2,14))))))) (.node 35248 (.node 32530 (.node 30979 (.node 30970 (.leaf (1,4,1,4,14)) (.leaf (1,3,7,5,14))) (.node 31243 (.leaf (1,1,8,5,14)) (.node 31369 (.leaf (1,4,3,7,14)) (.leaf (1,1,1,8,14))))) (.node 33784 (.node 33544 (.leaf (1,3,1,2,15)) (.node 33640 (.leaf (1,1,3,8,15)) (.leaf (1,3,9,8,15)))) (.node 34225 (.leaf (1,1,8,9,15)) (.node 34960 (.leaf (1,3,4,12,15)) (.leaf (1,3,9,3,16)))))) (.node 38554 (.node 35770 (.node 35659 (.leaf (1,4,6,5,16)) (.leaf (1,1,1,8,16))) (.node 35914 (.leaf (1,3,8,8,16)) (.node 37984 (.leaf (1,1,7,9,16)) (.leaf (1,1,2,9,17))))) (.node 39463 (.node 39040 (.leaf (1,1,7,12,17)) (.node 39154 (.leaf (1,3,6,2,18)) (.leaf (1,1,3,3,18)))) (.node 40030 (.leaf (1,4,1,5,18)) (.node 40324 (.leaf (1,3,6,8,18)) (.leaf (1,1,4,10,18)))))))))

set_option maxRecDepth 100000 in
private def t37 : Tree :=
  (.node 28760 (.node 15800 (.node 11525 (.node 11245 (.leaf (1,3,8,3,4)) (.leaf (1,3,1,3,5))) (.node 13435 (.leaf (2,1,9,4,5)) (.node 14909 (.leaf (1,3,4,3,6)) (.leaf (2,4,3,12,6))))) (.node 22346 (.node 19091 (.leaf (2,1,8,4,7)) (.node 22160 (.leaf (2,3,7,11,8)) (.leaf (2,1,3,4,10)))) (.node 24350 (.leaf (2,3,4,5,10)) (.node 27749 (.leaf (2,1,6,4,11)) (.leaf (2,4,1,12,12)))))) (.node 32051 (.node 30625 (.node 30470 (.leaf (2,1,3,5,13)) (.leaf (2,1,7,2,14))) (.node 30725 (.leaf (1,3,6,3,14)) (.node 31789 (.leaf (2,1,2,4,14)) (.leaf (1,1,7,10,14))))) (.node 34870 (.node 32710 (.leaf (2,3,2,12,14)) (.node 33761 (.leaf (1,3,2,3,15)) (.leaf (2,3,6,9,15)))) (.node 36395 (.leaf (1,3,3,3,16)) (.node 39250 (.leaf (2,1,6,12,16)) (.leaf (1,3,9,3,18)))))))

set_option maxRecDepth 100000 in
private def t38 : Tree :=
  (.node 23098 (.node 12040 (.node 9799 (.node 4843 (.leaf (1,1,6,10,1)) (.node 7744 (.leaf (1,4,3,3,2)) (.leaf (1,1,10,7,3)))) (.node 10159 (.node 10123 (.leaf (1,1,4,7,4)) (.leaf (1,4,3,9,4))) (.node 10294 (.leaf (1,1,6,9,4)) (.leaf (1,1,4,10,4))))) (.node 16543 (.node 14779 (.node 12514 (.leaf (1,3,10,7,5)) (.leaf (1,1,9,10,5))) (.node 16375 (.leaf (1,1,6,11,6)) (.leaf (1,3,2,8,7)))) (.node 22108 (.node 18673 (.leaf (1,4,2,9,7)) (.leaf (1,4,1,9,8))) (.node 22663 (.leaf (1,4,10,3,10)) (.leaf (1,4,3,7,10)))))) (.node 31834 (.node 27373 (.node 25150 (.node 23584 (.leaf (1,4,10,9,10)) (.leaf (1,1,10,12,10))) (.node 25573 (.leaf (1,3,4,9,11)) (.leaf (1,4,10,11,11)))) (.node 31558 (.node 30343 (.leaf (1,4,9,9,12)) (.leaf (1,4,9,1,14))) (.node 31705 (.leaf (1,4,2,9,14)) (.leaf (1,3,1,10,14))))) (.node 35245 (.node 31909 (.node 31903 (.leaf (1,1,10,10,14)) (.leaf (1,4,3,11,14))) (.node 33733 (.leaf (1,1,4,11,14)) (.leaf (1,4,4,9,15)))) (.node 37168 (.node 35989 (.leaf (1,3,6,5,16)) (.leaf (1,1,1,10,16))) (.node 38158 (.leaf (1,4,2,4,17)) (.leaf (1,4,2,10,17)))))))

set_option maxRecDepth 100000 in
private def t39 : Tree :=
  (.node 24898 (.node 16483 (.node 10303 (.node 7138 (.leaf (1,4,6,4,2)) (.node 8143 (.leaf (1,4,2,4,3)) (.leaf (1,4,3,10,3)))) (.node 13678 (.node 12355 (.leaf (1,4,4,10,4)) (.leaf (1,3,9,9,5))) (.node 14779 (.leaf (1,4,9,4,6)) (.leaf (1,1,6,11,6))))) (.node 19288 (.node 17923 (.node 17038 (.leaf (1,4,9,8,7)) (.leaf (1,4,2,12,7))) (.node 18523 (.leaf (1,4,6,4,8)) (.leaf (1,4,2,8,8)))) (.node 23788 (.node 23233 (.leaf (1,4,9,12,8)) (.leaf (1,4,8,10,10))) (.node 24388 (.leaf (1,4,1,1,11)) (.leaf (1,4,8,4,11)))))) (.node 33628 (.node 28093 (.node 26428 (.leaf (1,4,9,7,11)) (.node 27040 (.leaf (1,4,1,4,12)) (.leaf (1,3,9,7,12)))) (.node 31723 (.node 30748 (.leaf (1,4,2,1,13)) (.leaf (1,4,3,4,14))) (.node 31903 (.leaf (1,4,2,10,14)) (.leaf (1,4,3,11,14))))) (.node 37348 (.node 34528 (.node 33973 (.leaf (1,4,8,8,15)) (.leaf (1,4,9,10,15))) (.node 37153 (.leaf (1,4,2,1,16)) (.leaf (1,4,1,4,17)))) (.node 38143 (.node 37879 (.leaf (1,4,3,5,17)) (.leaf (1,1,6,8,17))) (.node 38473 (.leaf (1,4,1,10,17)) (.leaf (1,4,1,12,17)))))))

set_option maxRecDepth 100000 in
private def t40 : Tree :=
  (.node 27626 (.node 12524 (.node 6866 (.node 5510 (.node 4781 (.leaf (2,1,8,7,1)) (.leaf (2,3,10,2,2))) (.node 6179 (.leaf (2,1,4,7,2)) (.leaf (2,4,4,11,2)))) (.node 7310 (.node 6890 (.leaf (2,3,6,2,3)) (.leaf (2,1,8,2,3))) (.node 7640 (.leaf (2,1,3,5,3)) (.node 8966 (.leaf (2,1,3,7,3)) (.leaf (2,3,3,2,4)))))) (.node 19076 (.node 15785 (.node 15461 (.leaf (2,4,9,10,5)) (.leaf (2,3,7,2,7))) (.node 15941 (.leaf (2,1,7,4,7)) (.leaf (2,3,6,5,7)))) (.node 22760 (.node 22394 (.leaf (2,3,6,11,8)) (.leaf (2,4,7,5,10))) (.node 24770 (.leaf (2,1,10,7,10)) (.node 26096 (.leaf (2,1,1,7,11)) (.leaf (2,3,1,2,12))))))) (.node 35504 (.node 32126 (.node 30419 (.node 28835 (.leaf (2,3,4,11,12)) (.leaf (2,1,8,5,13))) (.node 30431 (.leaf (2,4,3,2,14)) (.leaf (2,3,4,2,14)))) (.node 33731 (.node 33110 (.leaf (2,3,7,12,14)) (.leaf (2,1,7,5,15))) (.node 34646 (.leaf (2,3,4,9,15)) (.node 34796 (.leaf (2,3,10,1,16)) (.leaf (2,3,9,2,16)))))) (.node 38570 (.node 36350 (.node 35585 (.leaf (2,4,1,7,16)) (.leaf (2,1,7,7,16))) (.node 36401 (.leaf (2,1,3,12,16)) (.node 37685 (.leaf (2,3,6,12,16)) (.leaf (2,1,4,7,17))))) (.node 39170 (.node 38840 (.leaf (2,1,8,12,17)) (.leaf (2,1,4,1,18))) (.node 39251 (.leaf (2,1,4,3,18)) (.node 39911 (.leaf (2,3,9,3,18)) (.leaf (2,3,9,7,18))))))))

set_option maxRecDepth 100000 in
private def t41 : Tree :=
  (.node 26560 (.node 12535 (.node 9895 (.node 5935 (.node 4810 (.leaf (1,3,4,9,1)) (.leaf (1,3,1,3,2))) (.node 7645 (.leaf (1,3,10,9,2)) (.leaf (1,3,3,7,3)))) (.node 10960 (.node 10270 (.leaf (1,3,10,7,4)) (.leaf (1,3,2,10,4))) (.node 11530 (.leaf (1,3,4,1,5)) (.leaf (1,3,9,4,5))))) (.node 17785 (.node 16210 (.node 14260 (.leaf (1,3,10,10,5)) (.leaf (1,3,4,8,6))) (.node 16645 (.leaf (1,3,2,7,7)) (.leaf (1,3,9,9,7)))) (.node 23035 (.node 21943 (.leaf (1,3,8,3,8)) (.leaf (1,4,10,2,10))) (.node 23905 (.leaf (1,3,6,9,10)) (.node 24325 (.leaf (1,3,9,1,11)) (.leaf (1,3,4,4,11))))))) (.node 35845 (.node 31015 (.node 30220 (.node 27535 (.leaf (1,3,10,4,12)) (.leaf (1,3,9,10,12))) (.node 30565 (.leaf (1,3,1,1,14)) (.leaf (1,3,2,3,14)))) (.node 33430 (.node 32815 (.leaf (1,3,10,5,14)) (.leaf (1,3,9,3,15))) (.node 34915 (.leaf (1,3,6,7,15)) (.node 35620 (.leaf (1,3,6,3,16)) (.leaf (1,3,9,7,16)))))) (.node 38569 (.node 37690 (.node 37120 (.leaf (1,3,2,9,16)) (.leaf (1,3,10,3,17))) (.node 37975 (.leaf (1,3,4,7,17)) (.leaf (1,3,1,9,17)))) (.node 39295 (.node 39130 (.leaf (1,1,8,12,17)) (.leaf (1,3,1,3,18))) (.node 39790 (.leaf (1,3,1,4,18)) (.node 40384 (.leaf (1,3,1,7,18)) (.leaf (1,1,8,10,18))))))))

set_option maxRecDepth 100000 in
private def t42 : Tree :=
  (.node 21674 (.node 11219 (.node 5609 (.node 4694 (.node 2714 (.leaf (2,4,3,2,1)) (.leaf (2,4,4,3,1))) (.node 4904 (.leaf (2,4,4,2,2)) (.leaf (2,4,7,3,2)))) (.node 7739 (.node 7379 (.leaf (2,4,10,7,2)) (.leaf (2,4,7,5,3))) (.node 7970 (.leaf (2,4,9,7,3)) (.leaf (2,1,3,9,3))))) (.node 13724 (.node 11954 (.node 11699 (.leaf (2,4,10,2,5)) (.leaf (2,4,9,5,5))) (.node 13394 (.leaf (2,4,4,7,5)) (.leaf (2,4,1,3,6)))) (.node 17609 (.node 15479 (.leaf (2,4,1,5,6)) (.leaf (2,4,8,2,7))) (.node 19004 (.leaf (2,4,7,2,8)) (.leaf (2,4,1,11,8)))))) (.node 33104 (.node 24584 (.node 22724 (.node 22109 (.leaf (2,4,3,1,10)) (.leaf (2,4,10,3,10))) (.node 24074 (.leaf (2,4,7,7,10)) (.leaf (2,4,9,2,11)))) (.node 30359 (.node 29099 (.leaf (2,4,10,5,11)) (.leaf (2,4,3,7,13))) (.node 30584 (.leaf (2,4,10,1,14)) (.leaf (2,4,3,3,14))))) (.node 38174 (.node 35759 (.node 34514 (.leaf (2,4,6,5,15)) (.leaf (2,4,1,1,16))) (.node 37364 (.leaf (2,4,7,8,16)) (.leaf (2,4,4,5,17)))) (.node 39305 (.node 38969 (.leaf (2,4,3,10,17)) (.leaf (2,4,1,2,18))) (.node 39494 (.leaf (2,1,2,4,18)) (.leaf (2,4,3,5,18)))))))

set_option maxRecDepth 100000 in
private def t43 : Tree :=
  (.node 23974 (.node 4249 (.leaf (1,3,10,5,1)) (.node 9020 (.leaf (1,1,8,12,1)) (.leaf (2,1,7,2,4)))) (.node 34505 (.node 30581 (.leaf (1,1,3,2,11)) (.leaf (2,3,3,3,14))) (.node 37840 (.leaf (2,1,1,1,16)) (.leaf (1,3,3,8,17)))))

set_option maxRecDepth 100000 in
private def t44 : Tree :=
  (.node 18385 (.node 11929 (.leaf (1,3,1,9,3)) (.node 13678 (.leaf (1,1,3,7,5)) (.leaf (1,4,9,4,6)))) (.node 22258 (.leaf (1,3,4,7,8)) (.node 26368 (.leaf (1,4,9,4,10)) (.leaf (1,4,8,3,12)))))

set_option maxRecDepth 100000 in
private def t45 : Tree :=
  (.node 3584 (.leaf (2,1,2,4,1)) (.leaf (2,4,7,8,1)))

set_option maxRecDepth 100000 in
private def t46 : Tree :=
  (.node 22369 (.node 15670 (.leaf (1,3,1,9,5)) (.leaf (1,3,10,3,7))) (.node 26965 (.leaf (1,1,6,5,10)) (.node 32533 (.leaf (1,3,4,7,12)) (.leaf (1,4,1,2,15)))))

set_option maxRecDepth 100000 in
private def t47 : Tree :=
  (.node 31480 (.leaf (1,1,2,2,5)) (.node 39955 (.leaf (1,3,8,8,14)) (.leaf (1,3,1,8,18))))

set_option maxRecDepth 100000 in
private def t48 : Tree :=
  (.node 21809 (.leaf (2,4,3,5,2)) (.leaf (2,4,1,2,10)))

set_option maxRecDepth 100000 in
private def t49 : Tree :=
  (.leaf (1,4,1,10,6))

set_option maxRecDepth 100000 in
private def t50 : Tree :=
  (.leaf (2,3,1,7,17))

set_option maxRecDepth 100000 in
private def t51 : Tree :=
  (.node 19271 (.node 9799 (.node 8245 (.node 6790 (.leaf (1,3,10,11,2)) (.leaf (1,3,1,2,3))) (.node 8770 (.leaf (1,3,10,10,3)) (.leaf (1,3,1,1,4)))) (.node 14135 (.node 12595 (.leaf (1,1,4,7,4)) (.leaf (1,3,3,11,5))) (.node 14591 (.leaf (2,1,7,7,6)) (.node 19210 (.leaf (2,3,4,10,6)) (.leaf (1,3,4,12,8)))))) (.node 27685 (.node 25510 (.node 22180 (.leaf (2,3,8,12,8)) (.leaf (1,3,4,4,10))) (.node 26008 (.leaf (1,3,6,11,11)) (.node 27665 (.leaf (1,4,6,1,12)) (.leaf (2,1,7,11,12))))) (.node 30005 (.node 29570 (.leaf (1,3,8,11,12)) (.leaf (2,1,2,10,13))) (.node 31885 (.leaf (2,1,9,12,13)) (.node 40450 (.leaf (1,3,2,11,14)) (.leaf (1,3,1,11,18)))))))

set_option maxRecDepth 100000 in
private def t52 : Tree :=
  (.node 25273 (.node 17623 (.node 12853 (.leaf (1,3,10,9,2)) (.leaf (1,4,9,12,5))) (.node 25048 (.leaf (1,4,8,2,8)) (.leaf (1,4,8,8,11)))) (.node 26668 (.node 26053 (.leaf (1,4,1,10,11)) (.leaf (1,4,9,1,12))) (.node 38173 (.leaf (1,4,6,5,12)) (.node 39928 (.leaf (1,4,3,10,17)) (.leaf (1,4,10,7,18))))))

set_option maxRecDepth 100000 in
private def t53 : Tree :=
  (.node 29924 (.node 15569 (.node 14879 (.leaf (2,4,1,1,3)) (.leaf (2,4,1,12,6))) (.node 19259 (.leaf (2,4,3,3,7)) (.node 23534 (.leaf (2,4,7,12,8)) (.leaf (2,4,6,12,10))))) (.node 33449 (.node 32144 (.leaf (2,4,3,12,13)) (.leaf (2,4,8,12,14))) (.node 36449 (.leaf (2,4,7,7,15)) (.node 38519 (.leaf (2,4,9,12,16)) (.leaf (2,4,4,12,17))))))

set_option maxRecDepth 100000 in
private def t54 : Tree :=
  (.node 22270 (.node 8815 (.node 5740 (.leaf (1,3,10,1,2)) (.leaf (1,3,8,8,2))) (.node 13810 (.leaf (1,3,4,1,4)) (.node 18685 (.leaf (1,3,7,5,6)) (.leaf (1,3,2,9,8))))) (.node 31720 (.node 29098 (.leaf (1,3,10,4,10)) (.leaf (1,4,3,7,13))) (.node 33754 (.leaf (1,3,2,10,14)) (.node 39865 (.leaf (1,1,6,9,15)) (.leaf (1,3,6,7,18))))))

set_option maxRecDepth 100000 in
private def t55 : Tree :=
  (.node 14875 (.node 7804 (.node 4780 (.leaf (1,4,4,11,1)) (.leaf (1,3,10,2,2))) (.node 8320 (.leaf (1,1,3,8,3)) (.leaf (1,3,4,11,3)))) (.node 18118 (.node 15220 (.leaf (1,3,1,12,6)) (.leaf (1,3,2,1,7))) (.node 25135 (.leaf (1,4,8,5,8)) (.leaf (1,3,3,9,11)))))

set_option maxRecDepth 100000 in
private def t56 : Tree :=
  (.node 18854 (.node 13829 (.node 9035 (.leaf (2,4,3,1,3)) (.leaf (2,1,8,2,4))) (.node 15629 (.leaf (2,4,8,5,6)) (.node 17444 (.leaf (2,4,7,3,7)) (.leaf (2,4,7,1,8))))) (.node 29804 (.node 26219 (.leaf (2,4,2,10,8)) (.leaf (2,4,9,2,12))) (.node 33404 (.leaf (2,4,6,11,13)) (.node 37034 (.leaf (2,4,4,7,15)) (.leaf (2,4,4,3,17))))))

set_option maxRecDepth 100000 in
private def t57 : Tree :=
  (.node 33919 (.leaf (1,4,3,9,13)) (.leaf (1,1,6,10,15)))

set_option maxRecDepth 100000 in
private def t58 : Tree :=
  (.node 18701 (.leaf (2,1,8,7,4)) (.node 28565 (.leaf (2,3,3,9,8)) (.leaf (2,1,1,4,13))))

set_option maxRecDepth 100000 in
private def t59 : Tree :=
  (.node 38464 (.leaf (2,4,9,9,1)) (.leaf (1,1,1,12,17)))

set_option maxRecDepth 100000 in
private def t60 : Tree :=
  (.node 18799 (.node 7378 (.leaf (1,3,1,8,2)) (.leaf (1,4,7,5,3))) (.node 22894 (.leaf (1,1,10,9,8)) (.node 24055 (.leaf (1,1,8,8,10)) (.leaf (1,3,8,2,11)))))

set_option maxRecDepth 100000 in
private def t61 : Tree :=
  (.node 39290 (.leaf (1,3,10,3,13)) (.leaf (2,1,1,4,18)))

set_option maxRecDepth 100000 in
private def t62 : Tree :=
  (.node 35908 (.leaf (1,1,2,10,7)) (.leaf (1,4,6,9,16)))

set_option maxRecDepth 100000 in
private def t63 : Tree :=
  (.leaf (1,4,10,4,1))

set_option maxRecDepth 100000 in
private def t64 : Tree :=
  (.node 24056 (.leaf (2,1,9,7,5)) (.leaf (2,3,8,2,11)))

set_option maxRecDepth 100000 in
private def t65 : Tree :=
  (.leaf (1,3,7,3,1))

set_option maxRecDepth 100000 in
private def t66 : Tree :=
  (.node 26398 (.node 4843 (.leaf (1,4,1,12,1)) (.node 9208 (.leaf (1,4,3,3,2)) (.leaf (1,4,8,3,4)))) (.node 32818 (.leaf (1,4,10,3,12)) (.node 37033 (.leaf (1,4,9,3,15)) (.leaf (1,4,4,3,17)))))

set_option maxRecDepth 100000 in
private def t67 : Tree :=
  (.node 10555 (.node 6220 (.leaf (1,3,4,11,1)) (.node 8290 (.leaf (1,3,7,11,2)) (.leaf (1,3,2,11,3)))) (.node 19075 (.leaf (1,3,10,11,4)) (.node 40480 (.leaf (1,3,6,11,8)) (.leaf (1,3,3,11,18)))))

set_option maxRecDepth 100000 in
private def t68 : Tree :=
  (.node 17069 (.node 8534 (.leaf (2,4,3,12,1)) (.node 14954 (.leaf (2,4,7,12,3)) (.leaf (2,4,6,12,6)))) (.node 29909 (.node 27854 (.leaf (2,4,4,12,7)) (.leaf (2,4,8,12,12))) (.node 34304 (.leaf (2,4,2,12,13)) (.leaf (2,4,9,12,15)))))

set_option maxRecDepth 100000 in
private def t69 : Tree :=
  (.node 40120 (.leaf (1,1,10,4,13)) (.leaf (1,3,1,9,18)))

set_option maxRecDepth 100000 in
private def t70 : Tree :=
  (.node 32560 (.leaf (1,3,1,1,7)) (.node 35050 (.leaf (1,3,3,2,15)) (.leaf (1,3,4,4,16))))

set_option maxRecDepth 100000 in
private def t71 : Tree :=
  (.leaf (1,4,1,1,5))

set_option maxRecDepth 100000 in
private def t72 : Tree :=
  (.leaf (2,3,1,1,10))

set_option maxRecDepth 100000 in
private def t73 : Tree :=
  (.leaf (1,4,2,3,6))

set_option maxRecDepth 100000 in
private def t74 : Tree :=
  (.leaf (1,3,9,11,17))

set_option maxRecDepth 100000 in
private def t75 : Tree :=
  (.leaf (2,4,10,12,18))

set_option maxRecDepth 100000 in
private def tree (r : ℕ) : Tree :=
  if r < 3927623493942989921473 then
    if r < 46912496118443 then
      if r < 35273039401 then
        if r < 1681003 then
          if r < 283 then
            if r < 3 then
              .nil
            else
              if r < 9 then
                t0
              else
                .nil
          else
            if r < 849 then
              t1
            else
              if r < 2547 then
                t2
              else
                .nil
        else
          if r < 475723849 then
            if r < 5043009 then
              t3
            else
              if r < 15129027 then
                t4
              else
                .nil
          else
            if r < 1427171547 then
              t5
            else
              if r < 4281514641 then
                t6
              else
                .nil
      else
        if r < 497305612563 then
          if r < 165768537521 then
            if r < 105819118203 then
              t7
            else
              if r < 111349165273 then
                t8
              else
                t9
          else
            if r < 317457354609 then
              t10
            else
              if r < 334047495819 then
                .nil
              else
                t11
        else
          if r < 9982270150483 then
            if r < 1002142487457 then
              t12
            else
              if r < 1491916837689 then
                .nil
              else
                t13
          else
            if r < 29946810451449 then
              t14
            else
              if r < 31511813772259 then
                t15
              else
                t16
    else
      if r < 835972226635240689 then
        if r < 59294085052199203 then
          if r < 140737488355329 then
            if r < 89840431354347 then
              t17
            else
              if r < 94535441316777 then
                .nil
              else
                t18
          else
            if r < 283606323950331 then
              t19
            else
              if r < 422212465065987 then
                .nil
              else
                t20
        else
          if r < 278657408878413563 then
            if r < 177882255156597609 then
              t21
            else
              if r < 187178280871408819 then
                t22
              else
                t23
          else
            if r < 533646765469792827 then
              t24
            else
              if r < 561534842614226457 then
                .nil
              else
                t25
      else
        if r < 78860046712591038329 then
          if r < 16780226069772374449 then
            if r < 1684604527842679371 then
              t26
            else
              if r < 2507916679905722067 then
                .nil
              else
                t27
          else
            if r < 50340678209317123347 then
              t28
            else
              if r < 52971453486608695777 then
                t29
              else
                t30
        else
          if r < 236580140137773114987 then
            if r < 151022034627951370041 then
              t31
            else
              if r < 158914360459826087331 then
                .nil
              else
                t32
          else
            if r < 476743081379478261993 then
              t33
            else
              if r < 709740420413319344961 then
                .nil
              else
                t34
  else
    if r < 88461843864739639434646161867 then
      if r < 4964238971955298505317929 then
        if r < 52624441398819418784289 then
          if r < 17541480466273139594763 then
            if r < 5847160155424379864921 then
              t35
            else
              if r < 11782870481828969764419 then
                t36
              else
                t37
          else
            if r < 18458188281489330708233 then
              t38
            else
              if r < 35348611445486909293257 then
                t39
              else
                .nil
        else
          if r < 1111517448785866147776859 then
            if r < 55374564844467992124699 then
              t40
            else
              if r < 166123694533403976374097 then
                t41
              else
                t42
          else
            if r < 1654746323985099501772643 then
              t43
            else
              if r < 3334552346357598443330577 then
                t44
              else
                t45
      else
        if r < 6602346876188647886965877419 then
          if r < 14892716915865895515953787 then
            if r < 5223667283661480590429939 then
              t46
            else
              if r < 10003657039072795329991731 then
                t47
              else
                .nil
          else
            if r < 15671001850984441771289817 then
              t48
            else
              if r < 47013005552953325313869451 then
                t49
              else
                t50
        else
          if r < 29487281288246546478215387289 then
            if r < 9829093762748848826071795763 then
              t51
            else
              if r < 19807040628565943660897632257 then
                t52
              else
                t53
          else
            if r < 31028269875748409388531797699 then
              t54
            else
              if r < 59421121885697830982692896771 then
                t55
              else
                .nil
    else
      if r < 651076402524049641032621844088433 then
        if r < 8344900604573772653334954602787 then
          if r < 1868464165961387352011343309577 then
            if r < 93084809627245228165595393097 then
              t56
            else
              if r < 279254428881735684496786179291 then
                t57
              else
                t58
          else
            if r < 2781633534857924217778318200929 then
              t59
            else
              if r < 5605392497884162056034029928731 then
                t60
              else
                t61
        else
          if r < 25034701813721317960004863808361 then
            if r < 8781000374836799856954498748817 then
              t62
            else
              if r < 16816177493652486168102089786193 then
                t63
              else
                .nil
          else
            if r < 26343001124510399570863496246451 then
              t64
            else
              if r < 79029003373531198712590488739353 then
                t65
              else
                .nil
      else
        if r < 1094461385872135018724760417778188138299 then
          if r < 184254621914306048412231981877026539 then
            if r < 1953229207572148923097865532265299 then
              t66
            else
              if r < 5859687622716446769293596596795897 then
                t67
              else
                t68
          else
            if r < 552763865742918145236695945631079617 then
              t69
            else
              if r < 1658291597228754435710087836893238851 then
                .nil
              else
                .nil
        else
          if r < 309732572201814210299107198231227243138617 then
            if r < 3283384157616405056174281253334564414897 then
              t70
            else
              if r < 9850152472849215168522843760003693244691 then
                t71
              else
                t72
          else
            if r < 929197716605442630897321594693681729415851 then
              t73
            else
              if r < 2787593149816327892691964784081045188247553 then
                t74
              else
                t75

private theorem mem_divisors {ι : Type*} [DecidableEq ι] (pos : Fin primes.length → ι) (i : ι) :
    tokenMultiplier primes pos i ∈ divisors := by
  let flags : Fin 7 → Bool := fun j => decide (pos j = i)
  have enumerated : ∀ b : Fin 7 → Bool,
      (∏ j : Fin 7, if b j then primes[j] else 1) ∈ divisors := by decide +kernel
  simpa [tokenMultiplier, flags] using enumerated flags

set_option maxRecDepth 8192 in
private theorem divisors_quot : ∀ r ∈ divisors, ∀ d ∈ divisors, d ∣ r → r / d ∈ divisors := by
  decide +kernel

/-- A reachable pair: the unused product and the residues.  Once the product is one,
every state other than `base` is allowed. -/
private def allowed (r : ℕ) (s : State) : Prop :=
  r ∈ divisors ∧ (if r = 1 then s ≠ base else s ∈ (tree r).toList)

private def closedRow (r : ℕ) (s : State) : Bool :=
  divisors.all fun d =>
    !(decide (d ∣ r) && live (advance d s)) ||
      (if r / d = 1 then decide (advance d s ≠ base) else (tree (r / d)).mem (advance d s))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s1 : ((tree 3).toList).all (closedRow 3) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s3 : ((tree 283).toList).all (closedRow 283) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s4 : ((tree 849).toList).all (closedRow 849) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s6 : ((tree 1681003).toList).all (closedRow 1681003) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s7 : ((tree 5043009).toList).all (closedRow 5043009) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s9 : ((tree 475723849).toList).all (closedRow 475723849) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s10 : ((tree 1427171547).toList).all (closedRow 1427171547) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s12 : ((tree 35273039401).toList).all (closedRow 35273039401) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s13 : ((tree 105819118203).toList).all (closedRow 105819118203) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s14 : ((tree 111349165273).toList).all (closedRow 111349165273) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s15 : ((tree 165768537521).toList).all (closedRow 165768537521) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s17 : ((tree 334047495819).toList).all (closedRow 334047495819) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s18 : ((tree 497305612563).toList).all (closedRow 497305612563) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s20 : ((tree 1491916837689).toList).all (closedRow 1491916837689) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s21 : ((tree 9982270150483).toList).all (closedRow 9982270150483) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s22 : ((tree 29946810451449).toList).all (closedRow 29946810451449) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s23 : ((tree 31511813772259).toList).all (closedRow 31511813772259) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s24 : ((tree 46912496118443).toList).all (closedRow 46912496118443) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s26 : ((tree 94535441316777).toList).all (closedRow 94535441316777) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s27 : ((tree 140737488355329).toList).all (closedRow 140737488355329) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s29 : ((tree 422212465065987).toList).all (closedRow 422212465065987) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s30 : ((tree 59294085052199203).toList).all (closedRow 59294085052199203) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s31 : ((tree 177882255156597609).toList).all (closedRow 177882255156597609) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s32 : ((tree 187178280871408819).toList).all (closedRow 187178280871408819) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s33 : ((tree 278657408878413563).toList).all (closedRow 278657408878413563) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s35 : ((tree 561534842614226457).toList).all (closedRow 561534842614226457) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s36 : ((tree 835972226635240689).toList).all (closedRow 835972226635240689) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s38 : ((tree 2507916679905722067).toList).all (closedRow 2507916679905722067) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s39 : ((tree 16780226069772374449).toList).all (closedRow 16780226069772374449) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s40 : ((tree 50340678209317123347).toList).all (closedRow 50340678209317123347) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s41 : ((tree 52971453486608695777).toList).all (closedRow 52971453486608695777) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s42 : ((tree 78860046712591038329).toList).all (closedRow 78860046712591038329) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s44 : ((tree 158914360459826087331).toList).all (closedRow 158914360459826087331) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s45 : ((tree 236580140137773114987).toList).all (closedRow 236580140137773114987) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s47 : ((tree 709740420413319344961).toList).all (closedRow 709740420413319344961) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s48 : ((tree 3927623493942989921473).toList).all (closedRow 3927623493942989921473) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s49 : ((tree 5847160155424379864921).toList).all (closedRow 5847160155424379864921) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s50 : ((tree 11782870481828969764419).toList).all (closedRow 11782870481828969764419) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s51 : ((tree 17541480466273139594763).toList).all (closedRow 17541480466273139594763) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s52 : ((tree 18458188281489330708233).toList).all (closedRow 18458188281489330708233) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s54 : ((tree 52624441398819418784289).toList).all (closedRow 52624441398819418784289) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s55 : ((tree 55374564844467992124699).toList).all (closedRow 55374564844467992124699) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s56 : ((tree 166123694533403976374097).toList).all (closedRow 166123694533403976374097) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s57 : ((tree 1111517448785866147776859).toList).all (closedRow 1111517448785866147776859) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s58 : ((tree 1654746323985099501772643).toList).all (closedRow 1654746323985099501772643) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s59 : ((tree 3334552346357598443330577).toList).all (closedRow 3334552346357598443330577) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s60 : ((tree 4964238971955298505317929).toList).all (closedRow 4964238971955298505317929) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s61 : ((tree 5223667283661480590429939).toList).all (closedRow 5223667283661480590429939) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s63 : ((tree 14892716915865895515953787).toList).all (closedRow 14892716915865895515953787) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s64 : ((tree 15671001850984441771289817).toList).all (closedRow 15671001850984441771289817) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s65 : ((tree 47013005552953325313869451).toList).all (closedRow 47013005552953325313869451) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s66 : ((tree 6602346876188647886965877419).toList).all (closedRow 6602346876188647886965877419) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s67 : ((tree 9829093762748848826071795763).toList).all (closedRow 9829093762748848826071795763) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s68 : ((tree 19807040628565943660897632257).toList).all (closedRow 19807040628565943660897632257) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s69 : ((tree 29487281288246546478215387289).toList).all (closedRow 29487281288246546478215387289) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s70 : ((tree 31028269875748409388531797699).toList).all (closedRow 31028269875748409388531797699) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s72 : ((tree 88461843864739639434646161867).toList).all (closedRow 88461843864739639434646161867) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s73 : ((tree 93084809627245228165595393097).toList).all (closedRow 93084809627245228165595393097) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s74 : ((tree 279254428881735684496786179291).toList).all (closedRow 279254428881735684496786179291) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s75 : ((tree 1868464165961387352011343309577).toList).all (closedRow 1868464165961387352011343309577) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s76 : ((tree 2781633534857924217778318200929).toList).all (closedRow 2781633534857924217778318200929) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s77 : ((tree 5605392497884162056034029928731).toList).all (closedRow 5605392497884162056034029928731) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s78 : ((tree 8344900604573772653334954602787).toList).all (closedRow 8344900604573772653334954602787) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s79 : ((tree 8781000374836799856954498748817).toList).all (closedRow 8781000374836799856954498748817) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s81 : ((tree 25034701813721317960004863808361).toList).all (closedRow 25034701813721317960004863808361) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s82 : ((tree 26343001124510399570863496246451).toList).all (closedRow 26343001124510399570863496246451) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s84 : ((tree 651076402524049641032621844088433).toList).all (closedRow 651076402524049641032621844088433) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s85 : ((tree 1953229207572148923097865532265299).toList).all (closedRow 1953229207572148923097865532265299) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s86 : ((tree 5859687622716446769293596596795897).toList).all (closedRow 5859687622716446769293596596795897) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s87 : ((tree 184254621914306048412231981877026539).toList).all (closedRow 184254621914306048412231981877026539) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s90 : ((tree 1094461385872135018724760417778188138299).toList).all (closedRow 1094461385872135018724760417778188138299) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s91 : ((tree 3283384157616405056174281253334564414897).toList).all (closedRow 3283384157616405056174281253334564414897) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s92 : ((tree 9850152472849215168522843760003693244691).toList).all (closedRow 9850152472849215168522843760003693244691) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s93 : ((tree 309732572201814210299107198231227243138617).toList).all (closedRow 309732572201814210299107198231227243138617) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s94 : ((tree 929197716605442630897321594693681729415851).toList).all (closedRow 929197716605442630897321594693681729415851) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s95 : ((tree 2787593149816327892691964784081045188247553).toList).all (closedRow 2787593149816327892691964784081045188247553) = true := by decide +kernel

private theorem closed {r : ℕ} (hr : r ∈ divisors) (h1 : r ≠ 1) :
    ((tree r).toList).all (closedRow r) = true := by
  simp only [divisors, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h1
  · exact s1
  · rfl
  · exact s3
  · exact s4
  · rfl
  · exact s6
  · exact s7
  · rfl
  · exact s9
  · exact s10
  · rfl
  · exact s12
  · exact s13
  · exact s14
  · exact s15
  · rfl
  · exact s17
  · exact s18
  · rfl
  · exact s20
  · exact s21
  · exact s22
  · exact s23
  · exact s24
  · rfl
  · exact s26
  · exact s27
  · rfl
  · exact s29
  · exact s30
  · exact s31
  · exact s32
  · exact s33
  · rfl
  · exact s35
  · exact s36
  · rfl
  · exact s38
  · exact s39
  · exact s40
  · exact s41
  · exact s42
  · rfl
  · exact s44
  · exact s45
  · rfl
  · exact s47
  · exact s48
  · exact s49
  · exact s50
  · exact s51
  · exact s52
  · rfl
  · exact s54
  · exact s55
  · exact s56
  · exact s57
  · exact s58
  · exact s59
  · exact s60
  · exact s61
  · rfl
  · exact s63
  · exact s64
  · exact s65
  · exact s66
  · exact s67
  · exact s68
  · exact s69
  · exact s70
  · rfl
  · exact s72
  · exact s73
  · exact s74
  · exact s75
  · exact s76
  · exact s77
  · exact s78
  · exact s79
  · rfl
  · exact s81
  · exact s82
  · rfl
  · exact s84
  · exact s85
  · exact s86
  · exact s87
  · rfl
  · rfl
  · exact s90
  · exact s91
  · exact s92
  · exact s93
  · exact s94
  · exact s95

private theorem unit_ne (s : State) (hs : s ≠ base) : advance 1 s ≠ base := by
  intro h
  apply hs
  obtain ⟨a, b, c, e, f⟩ := s
  simp only [advance, Nat.cast_one, one_mul, Prod.mk.injEq] at h
  obtain ⟨ha, hb, hc, he, hf⟩ := h
  have ka : ∀ x : ZMod 3, (x - 1) * 2 = 2 → x = 2 := by decide
  have kb : ∀ x : ZMod 5, (x - 1) * 3 = 4 → x = 4 := by decide
  have kc : ∀ x : ZMod 11, (x - 1) * 6 = 10 → x = 10 := by decide
  have ke : ∀ x : ZMod 13, (x - 1) * 7 = 12 → x = 12 := by decide
  have kf : ∀ x : ZMod 19, (x - 1) * 10 = 18 → x = 18 := by decide
  rw [ka a ha, kb b hb, kc c hc, ke e he, kf f hf]

private theorem next_mem {r d : ℕ} {s : State} (h : allowed r s)
    (hd : d ∈ divisors) (hdiv : d ∣ r) (hl : live (advance d s) = true) :
    allowed (r / d) (advance d s) := by
  obtain ⟨hr, hs⟩ := h
  refine ⟨divisors_quot r hr d hd hdiv, ?_⟩
  by_cases h1 : r = 1
  · subst h1
    have hd1 : d = 1 := Nat.dvd_one.mp hdiv
    subst hd1
    simp only [if_true] at hs
    simpa using unit_ne s hs
  · simp only [h1, if_false] at hs
    have H := List.all_eq_true.mp (List.all_eq_true.mp (closed hr h1) s hs) d hd
    simp only [hdiv, hl, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at H
    by_cases hq : r / d = 1
    · simp only [hq, if_true, decide_eq_true_eq] at H ⊢
      exact H
    · simp only [hq, if_false] at H ⊢
      exact Tree.mem_toList _ _ H

set_option maxRecDepth 8192 in
private theorem initial : allowed total base := by
  unfold allowed
  decide +kernel

private theorem final_bad : ¬ allowed 1 base := by
  simp [allowed]

private def unitRun (k : ℕ) (s : State) : Bool :=
  match k with
  | 0 => live s
  | k+1 => live s && unitRun k (advance 1 s)

private theorem unitRun_sound (f : ℕ → State) (k : ℕ)
    (hl : ∀ i, live (f i) = true) (h : ∀ j < k, f (j+1) = advance 1 (f j)) :
    unitRun k (f 0) = true := by
  induction k generalizing f with
  | zero => exact hl 0
  | succ k ih =>
    simp only [unitRun, hl, Bool.true_and]
    rw [← h 0 (by omega)]
    exact ih (fun i => f (i+1)) (fun i => hl _) (fun j hj => h (j+1) (by omega))

/-- The unit walk in one coordinate. -/
private def run {q : ℕ} (m : ZMod q) : ℕ → ZMod q → Bool
  | 0, x => x != 0
  | k+1, x => x != 0 && run m k ((x - 1) * m)

private theorem unitRun_split : ∀ (k : ℕ) (s : State), unitRun k s = true →
    run 2 k s.1 = true ∧ run 3 k s.2.1 = true ∧ run 6 k s.2.2.1 = true ∧
      run 7 k s.2.2.2.1 = true ∧ run 10 k s.2.2.2.2 = true
  | 0, s, h => by
      simp only [unitRun, live, Bool.and_eq_true] at h
      simp only [run]
      tauto
  | k+1, s, h => by
      simp only [unitRun, live, Bool.and_eq_true] at h
      obtain ⟨hl, hr⟩ := h
      have ih := unitRun_split k _ hr
      simp only [advance, Nat.cast_one, one_mul] at ih
      simp only [run, Bool.and_eq_true]
      tauto

/-- Eighteen nonzero values of a unit walk force minus one in every coordinate,
since two generates the units modulo 3, 5, 11, 13 and 19. -/
private theorem unitRun_base : ∀ s : State, unitRun 17 s = true → s = base := by
  intro s h
  obtain ⟨h3, h5, h11, h13, h19⟩ := unitRun_split 17 s h
  have k3 : ∀ x : ZMod 3, run 2 17 x = true → x = 2 := by decide
  have k5 : ∀ x : ZMod 5, run 3 17 x = true → x = 4 := by decide
  have k11 : ∀ x : ZMod 11, run 6 17 x = true → x = 10 := by decide
  have k13 : ∀ x : ZMod 13, run 7 17 x = true → x = 12 := by decide
  have k19 : ∀ x : ZMod 19, run 10 17 x = true → x = 18 := by decide
  obtain ⟨a, b, c, e, f⟩ := s
  simp only at h3 h5 h11 h13 h19
  rw [k3 a h3, k5 b h5, k11 c h11, k13 e h13, k19 f h19]

private theorem quietBlock (pos : Fin primes.length → Fin 141) :
    ∃ t : ℕ, t < 8 ∧ ∀ j : Fin primes.length, (pos j).val / 17 ≠ t := by
  let used := Finset.univ.image (fun i : Fin primes.length => (pos i).val / 17)
  have size : used.card ≤ 7 := (Finset.card_image_le.trans (by decide))
  by_contra! h
  have sub : Finset.range 8 ⊆ used := by
    intro t ht
    obtain ⟨j,hj⟩ := h t (Finset.mem_range.mp ht)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  have := Finset.card_le_card sub
  simp at this
  omega

theorem obstruction (primes_prime : ∀ p ∈ primes, Nat.Prime p) (d : Fin 141 → ℕ) (hprod : (∏ i, d i) = total)
    (xs : ∀ q ∈ ({3,5,11,13,19} : Finset ℕ), ∃ x : Fin 141 → ZMod q,
      (∀ i, x i ≠ 0) ∧ (∀ i, 2 * x (i+1) + 1 = (d i : ZMod q) * x i)) : False := by
  obtain ⟨pos, alloc⟩ := allocate_prime_tokens primes primes_prime d (hprod.trans (by decide +kernel))
  obtain ⟨t, ht, hquiet⟩ := quietBlock pos
  let s : Fin 141 := ⟨17*t, by omega⟩
  let idx (j : ℕ) : Fin 141 := ⟨(17*t+j)%141, Nat.mod_lt _ (by decide)⟩
  have quiet (j : ℕ) (hj : j < 17) : d (idx j) = 1 := by
    rw [alloc]
    apply Finset.prod_eq_one
    intro l _
    have ne : pos l ≠ idx j := by
      intro he
      have hh := hquiet l
      rw [he] at hh
      have v : (idx j).val = 17*t+j := by
        change ((17*t+j)%141) = _
        omega
      rw [v] at hh
      omega
    simp [ne]
  rcases xs 3 (by decide) with ⟨a, ha, ea⟩
  rcases xs 5 (by decide) with ⟨b, hb, eb⟩
  rcases xs 11 (by decide) with ⟨c, hc, ec⟩
  rcases xs 13 (by decide) with ⟨g, hg, eg⟩
  rcases xs 19 (by decide) with ⟨e, he, ee⟩
  let X (i : ℕ) : State := (a (idx i), b (idx i), c (idx i), g (idx i), e (idx i))
  have hl (i : ℕ) : live (X i) = true := by simp [live,X,ha,hb,hc,hg,he]
  have step (i : ℕ) : X (i+1) = advance (d (idx i)) (X i) := by
    have succ_idx : idx (i+1) = idx i + 1 := by
      apply Fin.ext
      change (17*t+(i+1))%141 = ((17*t+i)%141+1)%141
      omega
    simp only [X, advance, succ_idx, Prod.mk.injEq]
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [← ea]; ring_nf; rw [show (4 : ZMod 3) = 1 by decide, mul_one]
    · rw [← eb]; ring_nf; rw [show (6 : ZMod 5) = 1 by decide, mul_one]
    · rw [← ec]; ring_nf; rw [show (12 : ZMod 11) = 1 by decide, mul_one]
    · rw [← eg]; ring_nf; rw [show (14 : ZMod 13) = 1 by decide, mul_one]
    · rw [← ee]; ring_nf; rw [show (20 : ZMod 19) = 1 by decide, mul_one]
  have seed : X 0 = base := unitRun_base _ (unitRun_sound X 17 hl (by
    intro j hj
    rw [step j,quiet j hj]))
  let rem (k : ℕ) := ∏ j ∈ Finset.Ico k 141, d (idx j)
  have rzero : rem 0 = total := by
    change (∏ j ∈ Finset.Ico 0 141, d (idx j)) = _
    rw [Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range]
    calc
      _ = ∏ j : Fin 141, d (s+j) := by rfl
      _ = _ := (Fintype.prod_equiv (Equiv.addLeft s) _ d (fun _ => rfl)).trans hprod
  have trace (k : ℕ) (hk : k ≤ 141) : allowed (rem k) (X k) := by
    induction k with
    | zero => simpa [rzero,seed] using initial
    | succ k ih =>
      have hk' : k < 141 := by omega
      have eq : rem k = d (idx k) * rem (k+1) := Finset.prod_eq_prod_Ico_succ_bot hk' _
      have dpos : 0 < d (idx k) := by
        by_contra! hz
        have hzero := Finset.prod_eq_zero (Finset.mem_univ (idx k)) (Nat.eq_zero_of_le_zero hz)
        rw [hprod] at hzero
        exact (by decide : total ≠ 0) hzero
      have hm : d (idx k) ∈ divisors := by rw [alloc]; exact mem_divisors pos (idx k)
      have hd : d (idx k) ∣ rem k := ⟨_,eq⟩
      have hl' : live (advance (d (idx k)) (X k)) = true := by rw [← step k]; exact hl _
      have h := next_mem (ih (by omega)) hm hd hl'
      rwa [eq, Nat.mul_div_cancel_left _ dpos, ← step k] at h
  have last := trace 141 (by omega)
  have endx : X 141 = X 0 := by simp [X,idx]
  have endr : rem 141 = 1 := by simp [rem]
  rw [endx,seed,endr] at last
  exact final_bad last

end Case141

end Count141


theorem OMA.solution : OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3.H2 :=
  Count141.join (Count141.Case141.obstruction (Count141.certified (by decide)))
