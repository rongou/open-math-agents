import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Squarefree fixed points with 145, 159 or 215 prime factors

For these counts `2^r + 1` has six, six and five prime factors counted with
multiplicity:

* 145: 3, 11, 59, 3033169, 7553921, 999802854724715300883845411
* 159: 3, 3, 107, 6043, 28059810762433, 4475130366518102084427698737
* 215: 3, 11, 9084611, 2932031007403,
  59904608378705661377430182608711698924130721

The tokens meet at most `k` of `k + 1` disjoint blocks of 17 positions, so one
block has every multiplier equal to one. Eighteen nonzero values of a unit walk
modulo 3, 5, 11, 13 and 19 force that block to start at minus one in each
modulus. From there the unused multiplier product and the five residues are
tracked; the reachable residues for each nonunit product are stored in binary
search trees, and once the product is one only unit steps remain, which never
return to minus one from any other state. The kernel checks that each table is
closed under every feasible transition and that the required return to minus
one with unused product one does not occur.

The cycle extraction, prime allocation, Lucas certificate verifier and the
block argument are adapted from the merged proofs `.H4.R2.H1` (119 factors) and
`.H4.R1.H1` (209 and 221 factors) in this reduction tree, and from the
141-factor proof `.H4.R3.H2`.
-/

namespace Counts145159215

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

theorem join (h145 : MultiplierTest 145) (h159 : MultiplierTest 159)
    (h215 : MultiplierTest 215) : OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro n hs hcard
  rcases hcard with hcard | hcard | hcard
  · exact fixed_point_impossible (by decide) h145 hs hcard
  · exact fixed_point_impossible (by decide) h159 hs hcard
  · exact fixed_point_impossible (by decide) h215 hs hcard

end Counts145159215
namespace Counts145159215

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
  ⟨7, 3, [2, 3]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨59, 2, [2, 29]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨107, 2, [2, 53]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨6043, 5, [2, 3, 19, 53]⟩,
  ⟨2179, 7, [2, 3, 3, 11, 11]⟩,
  ⟨3033169, 7, [2, 2, 2, 2, 3, 29, 2179]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨7553921, 3, [2, 2, 2, 2, 2, 2, 2, 5, 11, 29, 37]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨571, 3, [2, 3, 5, 19]⟩,
  ⟨9084611, 6, [2, 5, 37, 43, 571]⟩,
  ⟨127, 3, [2, 3, 3, 7]⟩,
  ⟨337, 10, [2, 2, 2, 2, 3, 7]⟩,
  ⟨5419, 3, [2, 3, 3, 7, 43]⟩,
  ⟨2932031007403, 3, [2, 3, 7, 7, 43, 127, 337, 5419]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨131, 2, [2, 5, 13]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨137, 3, [2, 2, 2, 17]⟩,
  ⟨1097, 3, [2, 2, 2, 137]⟩,
  ⟨67254877, 2, [2, 2, 3, 3, 13, 131, 1097]⟩,
  ⟨28059810762433, 5, [2, 2, 2, 2, 2, 2, 3, 41, 53, 67254877]⟩,
  ⟨35521, 7, [2, 2, 2, 2, 2, 2, 3, 5, 37]⟩,
  ⟨271, 6, [2, 3, 3, 3, 5]⟩,
  ⟨180689251, 2, [2, 3, 5, 5, 5, 7, 127, 271]⟩,
  ⟨17681, 3, [2, 2, 2, 2, 5, 13, 17]⟩,
  ⟨35363, 2, [2, 17681]⟩,
  ⟨113515231, 7, [2, 3, 5, 107, 35363]⟩,
  ⟨76736296157, 2, [2, 2, 13, 13, 113515231]⟩,
  ⟨999802854724715300883845411, 6, [2, 5, 7, 29, 35521, 180689251, 76736296157]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨251, 6, [2, 5, 5, 5]⟩,
  ⟨331, 3, [2, 3, 5, 11]⟩,
  ⟨509, 2, [2, 2, 127]⟩,
  ⟨1019, 2, [2, 509]⟩,
  ⟨2039, 7, [2, 1019]⟩,
  ⟨4079, 11, [2, 2039]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨79, 3, [2, 3, 13]⟩,
  ⟨80279, 11, [2, 11, 41, 89]⟩,
  ⟨12684083, 2, [2, 79, 80279]⟩,
  ⟨152208997, 6, [2, 2, 3, 12684083]⟩,
  ⟨490112970341, 2, [2, 2, 5, 7, 23, 152208997]⟩,
  ⟨4475130366518102084427698737, 22, [2, 2, 2, 2, 3, 7, 17, 53, 89, 251, 331, 4079, 490112970341]⟩,
  ⟨193, 5, [2, 2, 2, 2, 2, 2, 3]⟩,
  ⟨601, 7, [2, 2, 2, 3, 5, 5]⟩,
  ⟨307, 5, [2, 3, 3, 17]⟩,
  ⟨1229, 2, [2, 2, 307]⟩,
  ⟨157, 5, [2, 2, 3, 13]⟩,
  ⟨641, 3, [2, 2, 2, 2, 2, 2, 2, 5]⟩,
  ⟨2012741, 7, [2, 2, 5, 157, 641]⟩,
  ⟨4424004719, 7, [2, 7, 157, 2012741]⟩,
  ⟨1043923545532993, 5, [2, 2, 2, 2, 2, 2, 3, 1229, 4424004719]⟩,
  ⟨257, 3, [2, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨1543, 5, [2, 3, 257]⟩,
  ⟨757, 2, [2, 2, 3, 3, 3, 7]⟩,
  ⟨18169, 11, [2, 2, 2, 3, 757]⟩,
  ⟨661, 2, [2, 2, 3, 5, 11]⟩,
  ⟨89897, 3, [2, 2, 2, 17, 661]⟩,
  ⟨217900075680453541, 13, [2, 2, 3, 5, 11, 131, 1543, 18169, 89897]⟩,
  ⟨71907024974549668531, 2, [2, 3, 5, 11, 217900075680453541]⟩,
  ⟨59904608378705661377430182608711698924130721, 3, [2, 2, 2, 2, 2, 5, 43, 193, 601, 1043923545532993, 71907024974549668531]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem certificates_valid : checkAll certificates [] = true := by decide +kernel
theorem certified {factors : List ℕ}
    (h : factors.all (fun p => (certificates.map Certificate.prime).contains p) = true) :
    ∀ p ∈ factors, Nat.Prime p := by
  intro p hp
  apply checkAll_sound certificates [] (by simp) certificates_valid
  simpa only [List.contains_eq_mem, decide_eq_true_eq] using (List.all_eq_true.mp h p hp)


end Counts145159215

namespace Counts145159215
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

namespace Common

abbrev State := ZMod 3 × ZMod 5 × ZMod 11 × ZMod 13 × ZMod 19
def advance (d : ℕ) (s : State) : State :=
  ((d*s.1-1)*2, (d*s.2.1-1)*3, (d*s.2.2.1-1)*6, (d*s.2.2.2.1-1)*7, (d*s.2.2.2.2-1)*10)
def live (s : State) : Bool :=
  s.1 != 0 && s.2.1 != 0 && s.2.2.1 != 0 && s.2.2.2.1 != 0 && s.2.2.2.2 != 0
abbrev base : State := (2,4,10,12,18)

/-- The position of a state in the lexicographic order used by the search trees. -/
def key (s : State) : ℕ :=
  s.1.val + 3 * (s.2.1.val + 5 * (s.2.2.1.val + 11 * (s.2.2.2.1.val + 13 * s.2.2.2.2.val)))

/-- Binary search trees of states ordered by `key`. -/
inductive Tree where
  | nil
  | leaf (s : State)
  | node (pivot : ℕ) (l r : Tree)

def Tree.mem : Tree → State → Bool
  | .nil, _ => false
  | .leaf c, s => decide (s = c)
  | .node p l r, s => if key s < p then l.mem s else r.mem s

def Tree.toList : Tree → List State
  | .nil => []
  | .leaf c => [c]
  | .node _ l r => l.toList ++ r.toList

theorem Tree.mem_toList : ∀ (t : Tree) (s : State), t.mem s = true → s ∈ t.toList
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

theorem unit_ne (s : State) (hs : s ≠ base) : advance 1 s ≠ base := by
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

def unitRun (k : ℕ) (s : State) : Bool :=
  match k with
  | 0 => live s
  | k+1 => live s && unitRun k (advance 1 s)

theorem unitRun_sound (f : ℕ → State) (k : ℕ)
    (hl : ∀ i, live (f i) = true) (h : ∀ j < k, f (j+1) = advance 1 (f j)) :
    unitRun k (f 0) = true := by
  induction k generalizing f with
  | zero => exact hl 0
  | succ k ih =>
    simp only [unitRun, hl, Bool.true_and]
    rw [← h 0 (by omega)]
    exact ih (fun i => f (i+1)) (fun i => hl _) (fun j hj => h (j+1) (by omega))

/-- The unit walk in one coordinate. -/
def run {q : ℕ} (m : ZMod q) : ℕ → ZMod q → Bool
  | 0, x => x != 0
  | k+1, x => x != 0 && run m k ((x - 1) * m)

theorem unitRun_split : ∀ (k : ℕ) (s : State), unitRun k s = true →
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
theorem unitRun_base : ∀ s : State, unitRun 17 s = true → s = base := by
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

end Common

open Common

namespace Case145

private abbrev primes : List ℕ := [3, 11, 59, 3033169, 7553921, 999802854724715300883845411]
private abbrev total : ℕ := 2^145+1

private def divisors : List ℕ := [1, 3, 11, 33, 59, 177, 649, 1947, 3033169, 7553921, 9099507, 22661763, 33364859, 83093131, 100094577, 178956971, 249279393, 445681339, 536870913, 1337044017, 1968526681, 4902494729, 5905580043, 14707484187, 22912319005649, 68736957016947, 252035509062139, 756106527186417, 1351826821333291, 4055480463999873, 14870095034666201, 44610285103998603, 999802854724715300883845411, 2999408564174145902651536233, 10997831401971868309722299521, 32993494205915604929166898563, 58988368428758202752146879249, 176965105286274608256440637747, 648872052716340230273615671739, 1946616158149020690820847015217, 3032571025062509984466552501437459, 7552431780164976130367798410906531, 9097713075187529953399657504312377, 22657295340494928391103395232719593, 33358281275687609829132077515812049, 83076749581814737434045782519971841, 100074843827062829487396232547436147, 178921690478688089083526597584810081, 249230248745444212302137347559915523, 445593475029733591691700106243485329, 536765071436064267250579792754430243, 1336780425089200775075100318730455987, 1968138595265568979918792573432910891, 4901528225327069508608701168678338619, 5904415785796706939756377720298732673, 14704584675981208525826103506035015857, 22907801950211220484371564738210951726739, 68723405850633661453114694214632855180217, 251985821452323425328087212120320468994129, 755957464356970275984261636360961406982387, 1351560315062462008577922319554446151877601, 4054680945187386025733766958663338455632803, 14867163465687082094357145515098907670653611, 44601490397061246283071436545296723011960833]

set_option maxRecDepth 100000 in
private def t0 : Tree :=
  (.node 25934 (.node 14594 (.node 6164 (.node 3869 (.node 3104 (.leaf (2,4,6,1,1)) (.node 3119 (.leaf (2,4,8,5,1)) (.leaf (2,4,9,5,1)))) (.node 5579 (.node 5039 (.leaf (2,4,4,10,1)) (.leaf (2,4,5,4,2))) (.node 5699 (.leaf (2,4,8,7,2)) (.leaf (2,4,5,8,2))))) (.node 8354 (.node 7619 (.node 6974 (.leaf (2,4,3,11,2)) (.leaf (2,4,2,3,3))) (.node 7904 (.leaf (2,4,1,7,3)) (.leaf (2,4,9,8,3)))) (.node 13094 (.node 12494 (.leaf (2,4,6,11,3)) (.leaf (2,4,7,10,5))) (.node 13424 (.leaf (2,4,3,1,6)) (.leaf (2,4,3,3,6)))))) (.node 18389 (.node 16859 (.node 16259 (.node 15374 (.leaf (2,4,4,10,6)) (.leaf (2,4,1,2,7))) (.node 16709 (.leaf (2,4,5,7,7)) (.leaf (2,4,2,10,7)))) (.node 17564 (.node 17399 (.leaf (2,4,1,11,7)) (.leaf (2,4,4,1,8))) (.node 17954 (.leaf (2,4,4,2,8)) (.leaf (2,4,8,4,8))))) (.node 22319 (.node 22184 (.node 22094 (.leaf (2,4,4,7,8)) (.leaf (2,4,9,3,10))) (.node 22304 (.leaf (2,4,4,4,10)) (.leaf (2,4,1,5,10)))) (.node 23144 (.node 22814 (.leaf (2,4,2,5,10)) (.leaf (2,4,2,8,10))) (.node 24989 (.leaf (2,4,2,10,10)) (.leaf (2,4,4,8,11))))))) (.node 36029 (.node 31469 (.node 29159 (.node 27674 (.node 26459 (.leaf (2,4,1,1,12)) (.leaf (2,4,3,4,12))) (.node 28499 (.leaf (2,4,7,11,12)) (.leaf (2,4,7,3,13)))) (.node 30269 (.node 29354 (.leaf (2,4,7,7,13)) (.leaf (2,4,9,8,13))) (.node 30464 (.leaf (2,4,4,1,14)) (.leaf (2,4,6,2,14))))) (.node 33524 (.node 31949 (.node 31784 (.leaf (2,4,7,8,14)) (.leaf (2,4,6,10,14))) (.node 33059 (.leaf (2,4,6,11,14)) (.leaf (2,4,3,5,15)))) (.node 35279 (.node 33584 (.leaf (2,4,1,8,15)) (.leaf (2,4,5,8,15))) (.node 35609 (.leaf (2,4,8,5,16)) (.leaf (2,4,8,7,16)))))) (.node 40634 (.node 37439 (.node 36944 (.node 36269 (.leaf (2,4,3,10,16)) (.leaf (2,4,8,11,16))) (.node 37109 (.leaf (2,4,9,2,17)) (.leaf (2,4,9,3,17)))) (.node 38309 (.node 38054 (.leaf (2,4,9,5,17)) (.leaf (2,4,6,9,17))) (.node 40619 (.leaf (2,4,1,11,17)) (.leaf (2,4,1,12,18))))) (.node 40694 (.node 40664 (.node 40649 (.leaf (2,4,2,12,18)) (.leaf (2,4,3,12,18))) (.node 40679 (.leaf (2,4,4,12,18)) (.leaf (2,4,5,12,18)))) (.node 40724 (.node 40709 (.leaf (2,4,6,12,18)) (.leaf (2,4,7,12,18))) (.node 40739 (.leaf (2,4,8,12,18)) (.leaf (2,4,9,12,18))))))))

set_option maxRecDepth 100000 in
private def t1 : Tree :=
  (.node 18629 (.node 12700 (.node 7700 (.node 4945 (.leaf (2,4,3,4,1)) (.leaf (1,3,10,3,2))) (.node 8930 (.leaf (2,1,7,7,3)) (.node 11945 (.leaf (2,1,1,2,4)) (.leaf (2,1,4,7,5))))) (.node 15416 (.node 13255 (.leaf (1,3,10,11,5)) (.node 14804 (.leaf (1,3,3,2,6)) (.leaf (2,4,7,11,6)))) (.node 17774 (.leaf (2,3,4,2,7)) (.node 17951 (.leaf (2,4,7,3,8)) (.leaf (2,3,8,4,8)))))) (.node 30670 (.node 28310 (.node 26624 (.leaf (2,4,9,8,8)) (.node 28109 (.leaf (2,4,3,5,12)) (.leaf (2,4,3,1,13)))) (.node 29345 (.leaf (2,1,6,2,13)) (.node 29609 (.leaf (2,1,9,8,13)) (.leaf (2,4,4,10,13))))) (.node 35300 (.node 31645 (.leaf (1,3,9,3,14)) (.node 32534 (.leaf (1,3,8,9,14)) (.leaf (2,4,1,2,15)))) (.node 37259 (.leaf (2,1,10,5,16)) (.node 38495 (.leaf (2,4,8,4,17)) (.leaf (2,1,3,12,17)))))))

set_option maxRecDepth 100000 in
private def t2 : Tree :=
  (.node 18389 (.node 8150 (.node 3740 (.node 3359 (.node 2744 (.node 2639 (.leaf (2,4,7,1,1)) (.leaf (2,4,10,2,1))) (.node 3029 (.leaf (2,4,6,3,1)) (.leaf (2,4,3,5,1)))) (.node 3599 (.node 3409 (.leaf (2,4,3,7,1)) (.leaf (1,1,7,7,1))) (.node 3731 (.leaf (2,4,8,8,1)) (.leaf (2,3,6,9,1))))) (.node 6674 (.node 5504 (.node 5225 (.leaf (2,1,7,9,1)) (.leaf (2,1,7,5,2))) (.node 5699 (.leaf (2,4,3,7,2)) (.leaf (2,4,5,8,2)))) (.node 7004 (.node 6884 (.leaf (2,4,4,1,3)) (.leaf (2,4,7,2,3))) (.node 7424 (.leaf (2,4,4,3,3)) (.node 7634 (.leaf (2,4,10,5,3)) (.leaf (2,4,2,7,3))))))) (.node 15434 (.node 12611 (.node 10271 (.node 8369 (.leaf (2,1,4,10,3)) (.leaf (2,4,7,11,3))) (.node 11174 (.leaf (2,3,2,10,4)) (.leaf (2,4,7,2,5)))) (.node 13694 (.node 13094 (.leaf (2,3,4,11,5)) (.leaf (2,4,3,1,6))) (.node 14294 (.leaf (2,4,10,4,6)) (.node 14459 (.leaf (2,4,6,8,6)) (.leaf (2,4,6,9,6)))))) (.node 16319 (.node 15725 (.node 15659 (.leaf (2,4,5,2,7)) (.leaf (2,4,9,3,7))) (.node 15914 (.leaf (2,1,3,4,7)) (.leaf (2,4,4,5,7)))) (.node 16739 (.node 16481 (.leaf (2,4,9,7,7)) (.leaf (2,3,9,8,7))) (.node 16994 (.leaf (2,4,4,10,7)) (.node 18064 (.leaf (2,4,10,11,7)) (.leaf (1,1,5,5,8)))))))) (.node 31949 (.node 26534 (.node 23021 (.node 19010 (.node 18734 (.leaf (2,4,4,7,8)) (.leaf (2,4,5,9,8))) (.node 21974 (.leaf (2,1,2,11,8)) (.leaf (2,4,1,3,10)))) (.node 25474 (.node 23144 (.leaf (2,3,5,9,10)) (.leaf (2,4,2,10,10))) (.node 25505 (.leaf (1,1,4,11,11)) (.node 26174 (.leaf (2,1,6,11,11)) (.leaf (2,4,6,2,12)))))) (.node 28459 (.node 27431 (.node 27224 (.leaf (2,4,8,4,12)) (.leaf (2,4,10,8,12))) (.node 27524 (.leaf (2,3,2,10,12)) (.leaf (2,4,8,10,12)))) (.node 28589 (.node 28499 (.leaf (1,1,5,3,13)) (.leaf (2,4,7,3,13))) (.node 29534 (.leaf (2,4,2,4,13)) (.node 30725 (.leaf (2,4,10,9,13)) (.leaf (2,1,2,4,14))))))) (.node 35006 (.node 33644 (.node 32915 (.node 32639 (.leaf (2,4,6,11,14)) (.leaf (2,4,8,2,15))) (.node 33464 (.leaf (2,1,5,4,15)) (.leaf (2,4,8,7,15)))) (.node 33989 (.node 33776 (.leaf (2,4,9,8,15)) (.leaf (2,3,7,9,15))) (.node 34085 (.leaf (2,4,10,10,15)) (.node 34139 (.leaf (2,1,6,11,15)) (.leaf (2,4,9,11,15)))))) (.node 37999 (.node 36824 (.node 35279 (.leaf (2,3,1,4,16)) (.leaf (2,4,8,5,16))) (.node 36944 (.leaf (2,4,1,2,17)) (.leaf (2,4,9,2,17)))) (.node 38201 (.node 38030 (.leaf (1,1,3,9,17)) (.leaf (2,1,5,9,17))) (.node 39356 (.leaf (2,3,5,10,17)) (.node 39965 (.leaf (2,3,5,4,18)) (.leaf (2,1,2,8,18)))))))))

set_option maxRecDepth 100000 in
private def t3 : Tree :=
  (.node 26195 (.node 14630 (.leaf (2,3,6,5,6)) (.leaf (2,1,7,10,6))) (.node 29276 (.leaf (2,1,8,2,12)) (.node 38794 (.leaf (2,3,4,8,13)) (.leaf (1,1,1,1,18)))))

set_option maxRecDepth 100000 in
private def t4 : Tree :=
  (.node 22004 (.node 11129 (.node 6649 (.node 3866 (.node 3394 (.leaf (2,4,2,5,1)) (.leaf (1,1,6,7,1))) (.node 5564 (.leaf (2,3,4,10,1)) (.leaf (2,4,7,7,2)))) (.node 9206 (.node 8339 (.leaf (1,1,3,1,3)) (.leaf (2,4,5,11,3))) (.node 10529 (.leaf (2,3,8,3,4)) (.leaf (2,4,8,11,4))))) (.node 17570 (.node 15469 (.node 15365 (.leaf (2,4,4,2,5)) (.leaf (2,1,1,2,7))) (.node 16864 (.leaf (1,1,8,2,7)) (.leaf (1,1,2,11,7)))) (.node 19115 (.node 18731 (.leaf (2,1,5,2,8)) (.leaf (2,3,5,9,8))) (.node 21851 (.leaf (2,1,9,11,8)) (.leaf (2,3,4,2,10)))))) (.node 31295 (.node 27139 (.node 24569 (.node 23900 (.leaf (2,4,3,3,10)) (.leaf (2,1,9,1,11))) (.node 26645 (.leaf (2,4,9,5,11)) (.leaf (2,1,5,5,12)))) (.node 29779 (.node 28580 (.leaf (1,1,5,8,12)) (.leaf (2,1,2,4,13))) (.node 30224 (.leaf (1,1,5,11,13)) (.leaf (2,4,1,1,14))))) (.node 33056 (.node 31556 (.node 31511 (.leaf (2,1,7,7,14)) (.leaf (2,3,10,8,14))) (.node 32944 (.leaf (2,3,2,9,14)) (.leaf (1,1,7,4,15)))) (.node 36125 (.node 35075 (.leaf (2,3,3,5,15)) (.leaf (2,1,6,4,16))) (.node 38246 (.leaf (2,1,10,10,16)) (.leaf (2,3,8,10,17)))))))

set_option maxRecDepth 100000 in
private def t5 : Tree :=
  (.node 17444 (.node 7885 (.node 5165 (.node 3380 (.node 3040 (.leaf (2,4,8,1,1)) (.leaf (1,3,4,5,1))) (.node 3815 (.leaf (2,1,5,7,1)) (.leaf (2,1,1,10,1)))) (.node 5935 (.node 5180 (.leaf (2,1,3,5,2)) (.leaf (2,1,4,5,2))) (.node 6059 (.leaf (1,3,10,9,2)) (.node 7034 (.leaf (2,4,7,10,2)) (.leaf (2,4,6,3,3)))))) (.node 12119 (.node 9485 (.node 9175 (.leaf (1,3,8,8,3)) (.leaf (1,3,6,3,4))) (.node 9536 (.leaf (2,1,5,5,4)) (.leaf (2,3,8,5,4)))) (.node 14165 (.node 14120 (.leaf (2,4,4,8,5)) (.leaf (2,1,6,7,6))) (.node 16460 (.leaf (2,1,9,7,6)) (.node 16750 (.leaf (2,1,8,8,7)) (.leaf (1,3,5,10,7))))))) (.node 28256 (.node 24065 (.node 22079 (.node 17645 (.leaf (2,4,7,1,8)) (.leaf (2,1,10,2,8))) (.node 23324 (.leaf (2,4,8,3,10)) (.leaf (2,4,3,11,10)))) (.node 25640 (.node 24404 (.leaf (2,1,9,2,11)) (.leaf (2,4,9,4,11))) (.node 25720 (.leaf (2,1,4,12,11)) (.node 28165 (.leaf (1,3,9,12,11)) (.leaf (1,3,7,1,13)))))) (.node 30884 (.node 30344 (.node 28355 (.leaf (2,3,2,2,13)) (.leaf (2,1,9,2,13))) (.node 30610 (.leaf (2,4,9,1,14)) (.node 30791 (.leaf (1,3,5,3,14)) (.leaf (2,3,6,4,14))))) (.node 37000 (.node 35765 (.leaf (2,4,1,5,14)) (.leaf (2,1,8,8,16))) (.node 37034 (.leaf (1,3,2,3,17)) (.node 39295 (.leaf (2,4,4,3,17)) (.leaf (1,3,1,4,18))))))))

set_option maxRecDepth 100000 in
private def t6 : Tree :=
  (.node 28526 (.node 18764 (.node 13100 (.leaf (2,3,4,1,4)) (.node 14219 (.leaf (2,1,4,1,6)) (.leaf (2,4,1,8,6)))) (.node 24559 (.leaf (2,4,7,9,8)) (.node 28070 (.leaf (1,1,9,5,11)) (.leaf (2,1,1,1,13))))) (.node 39179 (.node 28604 (.leaf (2,3,9,3,13)) (.node 38894 (.leaf (2,4,3,4,13)) (.leaf (2,4,7,1,18)))) (.node 39914 (.leaf (2,4,4,3,18)) (.node 40324 (.leaf (2,4,9,7,18)) (.leaf (1,1,4,10,18))))))

set_option maxRecDepth 100000 in
private def t7 : Tree :=
  (.node 17015 (.node 13195 (.leaf (2,3,4,10,1)) (.leaf (1,3,10,1,6))) (.node 37115 (.leaf (2,1,1,12,7)) (.leaf (2,1,10,3,17))))

set_option maxRecDepth 100000 in
private def t8 : Tree :=
  (.node 19030 (.node 13235 (.node 7310 (.leaf (1,3,5,10,1)) (.node 12175 (.leaf (2,1,3,5,3)) (.leaf (1,3,8,8,5)))) (.node 15425 (.node 14515 (.leaf (2,1,2,2,6)) (.leaf (1,3,10,9,6))) (.node 17770 (.leaf (2,1,5,2,7)) (.leaf (1,3,7,3,8))))) (.node 29930 (.node 24175 (.leaf (1,3,3,11,8)) (.node 26645 (.leaf (1,3,5,3,11)) (.leaf (2,1,5,5,12)))) (.node 34805 (.node 30310 (.leaf (2,1,4,12,13)) (.leaf (1,3,7,1,14))) (.node 37910 (.leaf (2,1,10,2,16)) (.leaf (2,1,8,8,17))))))

set_option maxRecDepth 100000 in
private def t9 : Tree :=
  (.leaf (2,4,7,1,17))

set_option maxRecDepth 100000 in
private def t10 : Tree :=
  (.node 17404 (.node 6884 (.node 3359 (.leaf (2,3,8,5,1)) (.leaf (2,4,3,7,1))) (.node 14294 (.leaf (2,4,7,2,3)) (.node 15914 (.leaf (2,4,6,8,6)) (.leaf (2,4,4,5,7))))) (.node 27524 (.node 18845 (.leaf (1,1,5,1,8)) (.leaf (2,1,2,10,8))) (.node 34139 (.leaf (2,4,8,10,12)) (.node 37871 (.leaf (2,4,9,11,15)) (.leaf (2,3,5,8,17))))))

set_option maxRecDepth 100000 in
private def t11 : Tree :=
  (.node 22210 (.node 8785 (.leaf (2,1,8,12,1)) (.leaf (1,3,2,1,4))) (.node 32705 (.leaf (1,3,6,4,10)) (.leaf (2,1,2,3,15))))

set_option maxRecDepth 100000 in
private def t12 : Tree :=
  (.node 19265 (.node 14549 (.leaf (1,1,1,2,2)) (.leaf (2,4,1,10,6))) (.node 38546 (.leaf (2,1,8,12,8)) (.leaf (2,3,6,12,17))))

set_option maxRecDepth 100000 in
private def t13 : Tree :=
  (.leaf (2,4,9,1,3))

set_option maxRecDepth 100000 in
private def t14 : Tree :=
  (.node 18404 (.node 9206 (.node 3944 (.leaf (2,3,4,7,1)) (.node 7889 (.leaf (2,4,9,10,1)) (.leaf (2,4,8,8,3)))) (.node 13139 (.leaf (2,3,8,3,4)) (.node 15779 (.leaf (2,4,6,1,6)) (.leaf (2,4,6,4,7))))) (.node 28789 (.node 23900 (.leaf (2,4,5,7,8)) (.node 28424 (.leaf (2,1,9,1,11)) (.leaf (2,4,2,3,13)))) (.node 36710 (.node 33704 (.leaf (1,1,5,5,13)) (.leaf (2,4,2,9,15))) (.node 38861 (.leaf (2,1,5,1,17)) (.leaf (2,3,5,1,18))))))

set_option maxRecDepth 100000 in
private def t15 : Tree :=
  (.node 29801 (.leaf (2,1,8,5,6)) (.leaf (2,3,6,11,13)))

set_option maxRecDepth 100000 in
private def t16 : Tree :=
  (.node 27800 (.node 24340 (.leaf (2,1,7,3,6)) (.leaf (1,3,5,4,11))) (.node 30310 (.leaf (2,1,5,12,12)) (.leaf (1,3,7,1,14))))

set_option maxRecDepth 100000 in
private def t17 : Tree :=
  (.leaf (2,4,5,1,16))

set_option maxRecDepth 100000 in
private def t18 : Tree :=
  (.node 27590 (.leaf (1,3,6,7,4)) (.leaf (2,1,2,11,12)))

set_option maxRecDepth 100000 in
private def t19 : Tree :=
  (.node 22064 (.node 11654 (.node 5969 (.node 3944 (.node 2759 (.node 2594 (.leaf (2,4,7,1,1)) (.leaf (2,4,7,2,1))) (.node 3385 (.leaf (2,4,7,3,1)) (.node 3914 (.leaf (1,3,5,7,1)) (.leaf (2,4,7,10,1))))) (.node 4664 (.node 4196 (.leaf (2,4,9,10,1)) (.node 4225 (.leaf (2,3,4,12,1)) (.leaf (1,3,6,12,1)))) (.node 4694 (.leaf (2,4,2,2,2)) (.node 4754 (.leaf (2,4,4,2,2)) (.leaf (2,4,8,2,2)))))) (.node 8885 (.node 7334 (.node 6680 (.leaf (2,4,1,10,2)) (.node 7004 (.leaf (2,1,5,1,3)) (.leaf (2,4,4,3,3)))) (.node 7664 (.leaf (2,4,4,5,3)) (.node 7829 (.leaf (2,4,4,7,3)) (.leaf (2,4,4,8,3))))) (.node 10334 (.node 9809 (.leaf (2,1,9,1,4)) (.node 10319 (.leaf (2,4,4,7,4)) (.leaf (2,4,5,10,4)))) (.node 10445 (.leaf (2,4,6,10,4)) (.node 10949 (.leaf (2,1,3,11,4)) (.leaf (2,4,3,1,5))))))) (.node 15494 (.node 12620 (.node 11945 (.node 11699 (.leaf (2,4,6,5,5)) (.leaf (2,4,9,5,5))) (.node 12104 (.leaf (2,1,4,7,5)) (.node 12365 (.leaf (2,4,3,8,5)) (.leaf (2,1,10,9,5))))) (.node 14729 (.node 13255 (.leaf (2,1,5,11,5)) (.node 13490 (.leaf (1,3,3,2,6)) (.leaf (2,1,8,3,6)))) (.node 14801 (.leaf (2,4,2,11,6)) (.node 14969 (.leaf (2,3,7,11,6)) (.leaf (2,4,7,12,6)))))) (.node 16979 (.node 16250 (.node 15530 (.leaf (2,4,9,2,7)) (.node 15824 (.leaf (2,1,1,3,7)) (.leaf (2,4,9,4,7)))) (.node 16319 (.leaf (2,1,5,7,7)) (.node 16735 (.leaf (2,4,9,7,7)) (.leaf (1,3,4,10,7))))) (.node 18386 (.node 17560 (.leaf (2,4,9,11,7)) (.node 17860 (.leaf (1,3,4,2,8)) (.leaf (1,3,2,4,8)))) (.node 19289 (.leaf (2,3,4,7,8)) (.node 21701 (.leaf (2,4,9,12,8)) (.leaf (2,3,5,1,10)))))))) (.node 30584 (.node 25454 (.node 22754 (.node 22705 (.node 22691 (.leaf (2,4,7,3,10)) (.leaf (2,3,5,7,10))) (.node 22709 (.leaf (1,3,6,7,10)) (.node 22724 (.leaf (2,4,6,7,10)) (.leaf (2,4,7,7,10))))) (.node 24374 (.node 24115 (.leaf (2,4,9,7,10)) (.node 24209 (.leaf (1,3,1,3,11)) (.leaf (2,4,7,3,11)))) (.node 25000 (.leaf (2,4,7,4,11)) (.node 25160 (.leaf (1,3,5,8,11)) (.leaf (2,1,5,9,11)))))) (.node 27779 (.node 26615 (.node 25544 (.leaf (2,4,2,11,11)) (.node 25985 (.leaf (2,4,8,11,11)) (.leaf (2,1,5,1,12)))) (.node 26669 (.leaf (2,1,3,5,12)) (.node 27659 (.leaf (2,4,6,5,12)) (.leaf (2,4,6,11,12))))) (.node 29939 (.node 28490 (.leaf (2,4,3,12,12)) (.node 29624 (.leaf (2,1,7,3,13)) (.leaf (2,4,5,10,13)))) (.node 30254 (.leaf (2,4,4,12,13)) (.node 30560 (.leaf (2,4,3,1,14)) (.leaf (2,1,2,3,14))))))) (.node 34735 (.node 33520 (.node 31235 (.node 30599 (.leaf (2,4,3,3,14)) (.node 30659 (.leaf (2,4,4,3,14)) (.leaf (2,4,8,3,14)))) (.node 32639 (.leaf (2,1,3,7,14)) (.node 33134 (.leaf (2,4,8,2,15)) (.leaf (2,4,8,5,15))))) (.node 34514 (.node 33794 (.leaf (1,3,1,8,15)) (.node 34184 (.leaf (2,4,8,9,15)) (.leaf (2,4,1,12,15)))) (.node 34604 (.leaf (2,4,1,1,16)) (.node 34634 (.leaf (2,4,7,1,16)) (.leaf (2,4,9,1,16)))))) (.node 37735 (.node 36116 (.node 34844 (.leaf (1,3,5,2,16)) (.node 35770 (.leaf (2,4,1,3,16)) (.leaf (1,3,8,8,16)))) (.node 36740 (.leaf (2,3,9,10,16)) (.node 37270 (.leaf (2,1,7,1,17)) (.leaf (1,3,9,4,17))))) (.node 40445 (.node 38345 (.leaf (1,3,7,7,17)) (.node 39560 (.leaf (2,1,4,11,17)) (.leaf (2,1,8,5,18)))) (.node 40526 (.leaf (2,1,1,11,18)) (.node 40585 (.leaf (2,3,6,11,18)) (.leaf (1,3,10,11,18)))))))))

set_option maxRecDepth 100000 in
private def t20 : Tree :=
  (.node 16715 (.node 7976 (.node 3565 (.leaf (2,1,1,4,1)) (.leaf (1,3,6,8,1))) (.node 9460 (.leaf (2,3,3,9,3)) (.leaf (1,3,3,5,4)))) (.node 25400 (.node 23560 (.leaf (2,1,3,10,7)) (.leaf (1,3,8,12,10))) (.node 32459 (.leaf (2,1,10,10,11)) (.leaf (2,4,7,1,15)))))

set_option maxRecDepth 100000 in
private def t21 : Tree :=
  (.node 7859 (.leaf (2,4,8,10,1)) (.node 15719 (.leaf (2,4,6,8,3)) (.leaf (2,4,2,4,7))))

set_option maxRecDepth 100000 in
private def t22 : Tree :=
  (.node 27454 (.node 14924 (.node 8444 (.node 5134 (.leaf (2,3,5,3,1)) (.leaf (1,1,1,5,2))) (.node 11015 (.leaf (2,4,1,12,3)) (.leaf (2,1,8,1,5)))) (.node 19274 (.node 17024 (.leaf (2,4,4,12,6)) (.leaf (2,4,1,12,7))) (.node 24191 (.leaf (2,4,8,12,8)) (.leaf (2,3,6,3,11))))) (.node 30769 (.node 28309 (.node 27839 (.leaf (1,1,4,10,12)) (.leaf (2,4,7,12,12))) (.node 30014 (.leaf (1,1,6,2,13)) (.leaf (2,4,9,12,13)))) (.node 38549 (.node 34214 (.leaf (1,1,5,4,14)) (.leaf (2,4,3,12,15))) (.node 40459 (.leaf (2,4,6,12,17)) (.leaf (1,1,2,11,18))))))

set_option maxRecDepth 100000 in
private def t23 : Tree :=
  (.node 7325 (.leaf (2,4,8,3,1)) (.node 16976 (.leaf (2,1,4,5,3)) (.leaf (2,3,9,11,7))))

set_option maxRecDepth 100000 in
private def t24 : Tree :=
  (.node 24874 (.node 17734 (.node 14810 (.node 13064 (.leaf (2,3,5,4,2)) (.leaf (2,4,1,1,6))) (.node 15755 (.leaf (2,1,8,11,6)) (.node 16534 (.leaf (2,1,5,4,7)) (.leaf (1,1,2,9,7))))) (.node 18434 (.node 17960 (.leaf (1,1,5,3,8)) (.leaf (2,1,9,4,8))) (.node 22805 (.leaf (2,4,7,7,8)) (.node 23411 (.leaf (2,1,2,8,10)) (.leaf (2,3,9,11,10)))))) (.node 33650 (.node 28439 (.node 26561 (.leaf (1,1,8,7,11)) (.leaf (2,3,10,4,12))) (.node 29636 (.leaf (2,4,3,3,13)) (.node 30920 (.leaf (2,3,6,10,13)) (.leaf (2,1,4,5,14))))) (.node 36869 (.node 36394 (.leaf (2,1,10,8,15)) (.leaf (1,1,6,12,16))) (.node 38081 (.leaf (2,4,4,2,17)) (.node 40564 (.leaf (2,3,8,9,17)) (.leaf (1,1,9,11,18)))))))

set_option maxRecDepth 100000 in
private def t25 : Tree :=
  (.node 17110 (.node 7619 (.node 6100 (.node 4544 (.leaf (2,4,6,7,1)) (.leaf (2,4,5,1,2))) (.node 6809 (.leaf (1,3,10,10,2)) (.leaf (2,4,2,2,3)))) (.node 12100 (.node 11525 (.leaf (2,4,1,7,3)) (.leaf (2,1,9,4,5))) (.node 12455 (.leaf (1,3,3,8,5)) (.node 15404 (.leaf (2,1,5,10,5)) (.leaf (2,4,3,2,7)))))) (.node 26695 (.node 24190 (.node 18950 (.leaf (1,3,7,12,7)) (.leaf (2,1,9,10,8))) (.node 25211 (.leaf (1,3,6,3,11)) (.leaf (2,3,8,9,11)))) (.node 31225 (.node 27629 (.leaf (1,3,8,5,12)) (.leaf (2,4,4,11,12))) (.node 33119 (.leaf (1,3,2,7,14)) (.node 38800 (.leaf (2,4,7,5,15)) (.leaf (1,3,1,1,18)))))))

set_option maxRecDepth 100000 in
private def t26 : Tree :=
  (.node 23204 (.node 13064 (.node 11474 (.leaf (2,4,2,8,2)) (.leaf (2,4,5,4,5))) (.node 18434 (.leaf (2,4,1,1,6)) (.leaf (2,4,7,7,8)))) (.node 31979 (.node 28439 (.leaf (2,4,6,10,10)) (.leaf (2,4,3,3,13))) (.node 35294 (.leaf (2,4,8,11,14)) (.node 36869 (.leaf (2,4,9,5,16)) (.leaf (2,4,4,2,17))))))

set_option maxRecDepth 100000 in
private def t27 : Tree :=
  (.node 11576 (.leaf (1,1,10,1,2)) (.leaf (2,3,1,5,5)))

set_option maxRecDepth 100000 in
private def t28 : Tree :=
  (.node 27116 (.node 22925 (.leaf (1,3,7,9,1)) (.leaf (2,1,10,8,10))) (.node 33845 (.leaf (2,3,3,8,12)) (.leaf (2,1,1,10,15))))

set_option maxRecDepth 100000 in
private def t29 : Tree :=
  (.node 12410 (.node 7390 (.leaf (1,3,2,7,1)) (.node 9175 (.leaf (1,3,8,5,3)) (.leaf (1,3,6,3,4)))) (.node 19255 (.node 14600 (.leaf (2,1,2,10,5)) (.leaf (2,1,5,10,6))) (.node 22825 (.leaf (1,3,7,12,8)) (.leaf (1,3,3,8,10)))))

set_option maxRecDepth 100000 in
private def t30 : Tree :=
  (.node 7669 (.leaf (2,1,2,5,2)) (.node 12626 (.leaf (1,1,5,7,3)) (.leaf (2,3,5,11,5))))

set_option maxRecDepth 100000 in
private def t31 : Tree :=
  (.node 16769 (.node 8384 (.leaf (2,4,9,5,1)) (.leaf (2,4,8,11,3))) (.node 26489 (.leaf (2,4,6,10,7)) (.node 33539 (.leaf (2,4,5,4,12)) (.leaf (2,4,2,8,15)))))

set_option maxRecDepth 100000 in
private def t32 : Tree :=
  (.node 33805 (.leaf (2,1,4,8,13)) (.leaf (1,3,9,9,15)))

set_option maxRecDepth 100000 in
private def t33 : Tree :=
  (.node 24491 (.leaf (2,1,7,2,5)) (.node 30274 (.leaf (2,3,4,5,11)) (.leaf (1,1,5,1,14))))

set_option maxRecDepth 100000 in
private def t34 : Tree :=
  (.node 17021 (.leaf (1,1,10,2,6)) (.leaf (2,3,1,12,7)))

set_option maxRecDepth 100000 in
private def t35 : Tree :=
  (.node 37865 (.leaf (1,3,5,9,2)) (.leaf (2,1,5,8,17)))

set_option maxRecDepth 100000 in
private def t36 : Tree :=
  (.leaf (1,3,9,11,17))

set_option maxRecDepth 100000 in
private def t37 : Tree :=
  (.leaf (2,4,10,12,18))

set_option maxRecDepth 100000 in
private def tree (r : ℕ) : Tree :=
  if r < 999802854724715300883845411 then
    if r < 249279393 then
      if r < 3033169 then
        if r < 59 then
          if r < 11 then
            if r < 3 then
              .nil
            else
              t0
          else
            if r < 33 then
              t1
            else
              .nil
        else
          if r < 649 then
            if r < 177 then
              t2
            else
              .nil
          else
            if r < 1947 then
              t3
            else
              .nil
      else
        if r < 33364859 then
          if r < 9099507 then
            if r < 7553921 then
              t4
            else
              t5
          else
            if r < 22661763 then
              .nil
            else
              .nil
        else
          if r < 100094577 then
            if r < 83093131 then
              t6
            else
              t7
          else
            if r < 178956971 then
              .nil
            else
              t8
    else
      if r < 22912319005649 then
        if r < 1968526681 then
          if r < 536870913 then
            if r < 445681339 then
              t9
            else
              t10
          else
            if r < 1337044017 then
              .nil
            else
              .nil
        else
          if r < 5905580043 then
            if r < 4902494729 then
              t11
            else
              t12
          else
            if r < 14707484187 then
              t13
            else
              .nil
      else
        if r < 1351826821333291 then
          if r < 252035509062139 then
            if r < 68736957016947 then
              t14
            else
              .nil
          else
            if r < 756106527186417 then
              t15
            else
              .nil
        else
          if r < 14870095034666201 then
            if r < 4055480463999873 then
              t16
            else
              t17
          else
            if r < 44610285103998603 then
              t18
            else
              .nil
  else
    if r < 249230248745444212302137347559915523 then
      if r < 3032571025062509984466552501437459 then
        if r < 58988368428758202752146879249 then
          if r < 10997831401971868309722299521 then
            if r < 2999408564174145902651536233 then
              t19
            else
              .nil
          else
            if r < 32993494205915604929166898563 then
              t20
            else
              t21
        else
          if r < 648872052716340230273615671739 then
            if r < 176965105286274608256440637747 then
              t22
            else
              .nil
          else
            if r < 1946616158149020690820847015217 then
              t23
            else
              .nil
      else
        if r < 33358281275687609829132077515812049 then
          if r < 9097713075187529953399657504312377 then
            if r < 7552431780164976130367798410906531 then
              t24
            else
              t25
          else
            if r < 22657295340494928391103395232719593 then
              .nil
            else
              t26
        else
          if r < 100074843827062829487396232547436147 then
            if r < 83076749581814737434045782519971841 then
              t27
            else
              t28
          else
            if r < 178921690478688089083526597584810081 then
              .nil
            else
              t29
    else
      if r < 22907801950211220484371564738210951726739 then
        if r < 1968138595265568979918792573432910891 then
          if r < 536765071436064267250579792754430243 then
            if r < 445593475029733591691700106243485329 then
              .nil
            else
              t30
          else
            if r < 1336780425089200775075100318730455987 then
              t31
            else
              .nil
        else
          if r < 5904415785796706939756377720298732673 then
            if r < 4901528225327069508608701168678338619 then
              t32
            else
              .nil
          else
            if r < 14704584675981208525826103506035015857 then
              .nil
            else
              .nil
      else
        if r < 1351560315062462008577922319554446151877601 then
          if r < 251985821452323425328087212120320468994129 then
            if r < 68723405850633661453114694214632855180217 then
              t33
            else
              .nil
          else
            if r < 755957464356970275984261636360961406982387 then
              t34
            else
              .nil
        else
          if r < 14867163465687082094357145515098907670653611 then
            if r < 4054680945187386025733766958663338455632803 then
              t35
            else
              .nil
          else
            if r < 44601490397061246283071436545296723011960833 then
              t36
            else
              t37

private theorem mem_divisors {ι : Type*} [DecidableEq ι] (pos : Fin primes.length → ι) (i : ι) :
    tokenMultiplier primes pos i ∈ divisors := by
  let flags : Fin 6 → Bool := fun j => decide (pos j = i)
  have enumerated : ∀ b : Fin 6 → Bool,
      (∏ j : Fin 6, if b j then primes[j] else 1) ∈ divisors := by decide +kernel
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
private theorem s2 : ((tree 11).toList).all (closedRow 11) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s4 : ((tree 59).toList).all (closedRow 59) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s6 : ((tree 649).toList).all (closedRow 649) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s8 : ((tree 3033169).toList).all (closedRow 3033169) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s9 : ((tree 7553921).toList).all (closedRow 7553921) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s12 : ((tree 33364859).toList).all (closedRow 33364859) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s13 : ((tree 83093131).toList).all (closedRow 83093131) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s15 : ((tree 178956971).toList).all (closedRow 178956971) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s16 : ((tree 249279393).toList).all (closedRow 249279393) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s17 : ((tree 445681339).toList).all (closedRow 445681339) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s20 : ((tree 1968526681).toList).all (closedRow 1968526681) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s21 : ((tree 4902494729).toList).all (closedRow 4902494729) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s22 : ((tree 5905580043).toList).all (closedRow 5905580043) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s24 : ((tree 22912319005649).toList).all (closedRow 22912319005649) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s26 : ((tree 252035509062139).toList).all (closedRow 252035509062139) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s28 : ((tree 1351826821333291).toList).all (closedRow 1351826821333291) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s29 : ((tree 4055480463999873).toList).all (closedRow 4055480463999873) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s30 : ((tree 14870095034666201).toList).all (closedRow 14870095034666201) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s32 : ((tree 999802854724715300883845411).toList).all (closedRow 999802854724715300883845411) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s34 : ((tree 10997831401971868309722299521).toList).all (closedRow 10997831401971868309722299521) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s35 : ((tree 32993494205915604929166898563).toList).all (closedRow 32993494205915604929166898563) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s36 : ((tree 58988368428758202752146879249).toList).all (closedRow 58988368428758202752146879249) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s38 : ((tree 648872052716340230273615671739).toList).all (closedRow 648872052716340230273615671739) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s40 : ((tree 3032571025062509984466552501437459).toList).all (closedRow 3032571025062509984466552501437459) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s41 : ((tree 7552431780164976130367798410906531).toList).all (closedRow 7552431780164976130367798410906531) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s43 : ((tree 22657295340494928391103395232719593).toList).all (closedRow 22657295340494928391103395232719593) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s44 : ((tree 33358281275687609829132077515812049).toList).all (closedRow 33358281275687609829132077515812049) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s45 : ((tree 83076749581814737434045782519971841).toList).all (closedRow 83076749581814737434045782519971841) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s47 : ((tree 178921690478688089083526597584810081).toList).all (closedRow 178921690478688089083526597584810081) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s49 : ((tree 445593475029733591691700106243485329).toList).all (closedRow 445593475029733591691700106243485329) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s50 : ((tree 536765071436064267250579792754430243).toList).all (closedRow 536765071436064267250579792754430243) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s52 : ((tree 1968138595265568979918792573432910891).toList).all (closedRow 1968138595265568979918792573432910891) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s56 : ((tree 22907801950211220484371564738210951726739).toList).all (closedRow 22907801950211220484371564738210951726739) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s58 : ((tree 251985821452323425328087212120320468994129).toList).all (closedRow 251985821452323425328087212120320468994129) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s60 : ((tree 1351560315062462008577922319554446151877601).toList).all (closedRow 1351560315062462008577922319554446151877601) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s62 : ((tree 14867163465687082094357145515098907670653611).toList).all (closedRow 14867163465687082094357145515098907670653611) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s63 : ((tree 44601490397061246283071436545296723011960833).toList).all (closedRow 44601490397061246283071436545296723011960833) = true := by decide +kernel

private theorem closed {r : ℕ} (hr : r ∈ divisors) (h1 : r ≠ 1) :
    ((tree r).toList).all (closedRow r) = true := by
  simp only [divisors, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h1
  · exact s1
  · exact s2
  · rfl
  · exact s4
  · rfl
  · exact s6
  · rfl
  · exact s8
  · exact s9
  · rfl
  · rfl
  · exact s12
  · exact s13
  · rfl
  · exact s15
  · exact s16
  · exact s17
  · rfl
  · rfl
  · exact s20
  · exact s21
  · exact s22
  · rfl
  · exact s24
  · rfl
  · exact s26
  · rfl
  · exact s28
  · exact s29
  · exact s30
  · rfl
  · exact s32
  · rfl
  · exact s34
  · exact s35
  · exact s36
  · rfl
  · exact s38
  · rfl
  · exact s40
  · exact s41
  · rfl
  · exact s43
  · exact s44
  · exact s45
  · rfl
  · exact s47
  · rfl
  · exact s49
  · exact s50
  · rfl
  · exact s52
  · rfl
  · rfl
  · rfl
  · exact s56
  · rfl
  · exact s58
  · rfl
  · exact s60
  · rfl
  · exact s62
  · exact s63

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

private theorem quietBlock (pos : Fin primes.length → Fin 145) :
    ∃ t : ℕ, t < 7 ∧ ∀ j : Fin primes.length, (pos j).val / 17 ≠ t := by
  let used := Finset.univ.image (fun i : Fin primes.length => (pos i).val / 17)
  have size : used.card ≤ 6 := (Finset.card_image_le.trans (by decide))
  by_contra! h
  have sub : Finset.range 7 ⊆ used := by
    intro t ht
    obtain ⟨j,hj⟩ := h t (Finset.mem_range.mp ht)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  have := Finset.card_le_card sub
  simp at this
  omega

theorem obstruction (primes_prime : ∀ p ∈ primes, Nat.Prime p) (d : Fin 145 → ℕ) (hprod : (∏ i, d i) = total)
    (xs : ∀ q ∈ ({3,5,11,13,19} : Finset ℕ), ∃ x : Fin 145 → ZMod q,
      (∀ i, x i ≠ 0) ∧ (∀ i, 2 * x (i+1) + 1 = (d i : ZMod q) * x i)) : False := by
  obtain ⟨pos, alloc⟩ := allocate_prime_tokens primes primes_prime d (hprod.trans (by decide +kernel))
  obtain ⟨t, ht, hquiet⟩ := quietBlock pos
  let s : Fin 145 := ⟨17*t, by omega⟩
  let idx (j : ℕ) : Fin 145 := ⟨(17*t+j)%145, Nat.mod_lt _ (by decide)⟩
  have quiet (j : ℕ) (hj : j < 17) : d (idx j) = 1 := by
    rw [alloc]
    apply Finset.prod_eq_one
    intro l _
    have ne : pos l ≠ idx j := by
      intro he
      have hh := hquiet l
      rw [he] at hh
      have v : (idx j).val = 17*t+j := by
        change ((17*t+j)%145) = _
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
      change (17*t+(i+1))%145 = ((17*t+i)%145+1)%145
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
  let rem (k : ℕ) := ∏ j ∈ Finset.Ico k 145, d (idx j)
  have rzero : rem 0 = total := by
    change (∏ j ∈ Finset.Ico 0 145, d (idx j)) = _
    rw [Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range]
    calc
      _ = ∏ j : Fin 145, d (s+j) := by rfl
      _ = _ := (Fintype.prod_equiv (Equiv.addLeft s) _ d (fun _ => rfl)).trans hprod
  have trace (k : ℕ) (hk : k ≤ 145) : allowed (rem k) (X k) := by
    induction k with
    | zero => simpa [rzero,seed] using initial
    | succ k ih =>
      have hk' : k < 145 := by omega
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
  have last := trace 145 (by omega)
  have endx : X 145 = X 0 := by simp [X,idx]
  have endr : rem 145 = 1 := by simp [rem]
  rw [endx,seed,endr] at last
  exact final_bad last

end Case145

namespace Case159

private abbrev primes : List ℕ := [3, 3, 107, 6043, 28059810762433, 4475130366518102084427698737]
private abbrev total : ℕ := 2^159+1

private def divisors : List ℕ := [1, 3, 9, 107, 321, 963, 6043, 18129, 54387, 646601, 1939803, 5819409, 28059810762433, 84179432287299, 252538296861897, 3002399751580331, 9007199254740993, 27021597764222979, 169565436437382619, 508696309312147857, 1526088927936443571, 18143501698799940233, 54430505096399820699, 163291515289199462097, 4475130366518102084427698737, 13425391099554306253283096211, 40276173298662918759849288633, 478838949217436923033763764859, 1436516847652310769101291294577, 4309550542956932307303873883731, 27043212804868890896196583467691, 81129638414606672688589750403073, 243388915243820018065769251209219, 2893623770120971325893034431042937, 8680871310362913977679103293128811, 26042613931088741933037309879386433, 125571311221715376785141311833923601147121, 376713933665146130355423935501770803441363, 1130141800995438391066271806505312410324089, 13436130300723545316010120366229825322741947, 40308390902170635948030361098689475968225841, 120925172706511907844091083296068427904677523, 758827433712826021912608947412400321732052203, 2276482301138478065737826842237200965196156609, 6829446903415434197213480526711602895588469827, 81194535407272384344649157373126834425329585721, 243583606221817153033947472119380503275988757163, 730750818665451459101842416358141509827966271489]

set_option maxRecDepth 100000 in
private def t0 : Tree :=
  (.node 24119 (.node 14308 (.node 7034 (.node 5773 (.node 4151 (.node 2474 (.leaf (2,4,8,1,1)) (.node 3620 (.leaf (2,4,10,1,1)) (.leaf (2,1,10,8,1)))) (.node 4610 (.node 4256 (.leaf (2,3,1,12,1)) (.leaf (2,3,8,12,1))) (.node 4655 (.leaf (2,1,10,1,2)) (.leaf (2,1,2,2,2))))) (.node 6650 (.node 6010 (.leaf (1,4,10,8,2)) (.node 6011 (.leaf (1,3,4,10,2)) (.leaf (2,3,4,10,2)))) (.node 6785 (.node 6674 (.leaf (2,1,3,1,3)) (.leaf (2,4,4,1,3))) (.node 6815 (.leaf (2,1,1,2,3)) (.leaf (2,1,3,2,3)))))) (.node 9386 (.node 7256 (.node 7094 (.leaf (2,4,6,3,3)) (.node 7130 (.leaf (2,4,10,3,3)) (.leaf (2,1,2,4,3)))) (.node 8240 (.node 8105 (.leaf (2,3,10,4,3)) (.leaf (2,1,1,10,3))) (.node 8315 (.leaf (2,1,10,10,3)) (.leaf (2,1,4,11,3))))) (.node 11381 (.node 9794 (.leaf (2,3,9,4,4)) (.node 9859 (.leaf (2,4,3,7,4)) (.leaf (1,1,8,7,4)))) (.node 13274 (.node 12080 (.leaf (2,3,10,3,5)) (.leaf (2,1,2,8,5))) (.node 14119 (.leaf (2,4,4,2,6)) (.leaf (1,1,6,7,6))))))) (.node 16850 (.node 15626 (.node 14585 (.node 14419 (.leaf (1,4,7,8,6)) (.node 14563 (.leaf (1,1,4,9,6)) (.leaf (1,4,2,10,6)))) (.node 15209 (.node 14969 (.leaf (2,1,4,10,6)) (.leaf (2,4,7,12,6))) (.node 15281 (.leaf (2,4,1,1,7)) (.leaf (2,3,6,1,7))))) (.node 16391 (.node 15956 (.leaf (2,3,7,3,7)) (.node 16214 (.leaf (2,3,7,5,7)) (.leaf (2,4,2,7,7)))) (.node 16496 (.node 16430 (.leaf (2,3,3,8,7)) (.leaf (2,1,6,8,7))) (.node 16811 (.leaf (2,3,10,8,7)) (.leaf (2,3,9,10,7)))))) (.node 22264 (.node 19289 (.node 18703 (.leaf (2,1,1,11,7)) (.node 19109 (.leaf (1,4,3,9,8)) (.leaf (2,4,8,11,8)))) (.node 21685 (.node 21650 (.leaf (2,4,9,12,8)) (.leaf (2,1,2,1,10))) (.node 21994 (.leaf (1,3,4,1,10)) (.leaf (1,1,3,3,10))))) (.node 22969 (.node 22864 (.node 22435 (.leaf (1,1,10,4,10)) (.leaf (1,3,10,5,10))) (.node 22900 (.leaf (1,1,6,8,10)) (.leaf (1,3,8,8,10)))) (.node 23329 (.node 23305 (.leaf (1,1,2,9,10)) (.leaf (1,3,2,11,10))) (.node 23375 (.leaf (1,1,4,11,10)) (.leaf (2,1,7,11,10)))))))) (.node 34715 (.node 29939 (.node 27445 (.node 26089 (.node 24980 (.leaf (2,4,1,3,11)) (.node 25219 (.leaf (2,1,4,8,11)) (.leaf (1,1,9,9,11)))) (.node 27014 (.node 26366 (.leaf (1,1,1,2,12)) (.leaf (2,3,8,3,12))) (.node 27119 (.leaf (2,4,7,7,12)) (.leaf (2,4,3,8,12))))) (.node 28084 (.node 27596 (.leaf (1,3,3,10,12)) (.node 27779 (.leaf (2,3,2,11,12)) (.leaf (2,4,3,12,12)))) (.node 29351 (.node 28859 (.leaf (1,1,2,1,13)) (.leaf (2,4,9,5,13))) (.node 29525 (.leaf (2,3,9,8,13)) (.leaf (2,1,10,9,13)))))) (.node 34100 (.node 32480 (.node 31655 (.leaf (2,4,4,12,13)) (.node 31805 (.leaf (2,1,9,9,14)) (.leaf (2,1,8,10,14)))) (.node 33095 (.node 32729 (.leaf (2,1,9,1,15)) (.leaf (2,4,3,3,15))) (.node 33854 (.leaf (2,1,6,5,15)) (.leaf (2,4,1,10,15))))) (.node 34544 (.node 34184 (.leaf (2,1,7,11,15)) (.node 34265 (.leaf (2,4,1,12,15)) (.leaf (2,1,7,12,15)))) (.node 34586 (.node 34580 (.leaf (2,4,3,1,16)) (.leaf (2,1,6,1,16))) (.node 34670 (.leaf (2,3,6,1,16)) (.leaf (2,1,1,2,16))))))) (.node 36260 (.node 35765 (.node 35195 (.node 34955 (.leaf (2,1,4,2,16)) (.node 35180 (.leaf (2,1,9,3,16)) (.leaf (2,1,2,5,16)))) (.node 35510 (.node 35276 (.leaf (2,1,3,5,16)) (.leaf (2,3,8,5,16))) (.node 35606 (.leaf (2,1,2,7,16)) (.leaf (2,3,8,7,16))))) (.node 35990 (.node 35846 (.leaf (2,1,8,8,16)) (.node 35861 (.leaf (2,3,2,9,16)) (.leaf (2,3,3,9,16)))) (.node 36080 (.node 36065 (.leaf (2,1,1,10,16)) (.leaf (2,1,6,10,16))) (.node 36230 (.leaf (2,1,7,10,16)) (.leaf (2,1,6,11,16)))))) (.node 37174 (.node 36919 (.node 36275 (.leaf (2,1,8,11,16)) (.node 36365 (.leaf (2,1,9,11,16)) (.leaf (2,1,4,12,16)))) (.node 37100 (.node 36935 (.leaf (1,1,8,2,17)) (.leaf (2,1,9,2,17))) (.node 37145 (.leaf (2,1,9,3,17)) (.leaf (2,1,1,4,17))))) (.node 38219 (.node 37220 (.node 37175 (.leaf (1,1,3,4,17)) (.leaf (2,1,3,4,17))) (.node 37400 (.leaf (2,1,6,4,17)) (.leaf (2,1,7,5,17)))) (.node 39290 (.node 38579 (.leaf (2,4,6,10,17)) (.leaf (2,4,8,12,17))) (.node 40151 (.leaf (2,1,1,4,18)) (.leaf (2,3,3,9,18)))))))))

set_option maxRecDepth 100000 in
private def t1 : Tree :=
  (.node 17068 (.node 13390 (.node 11383 (.node 7630 (.node 7114 (.node 3928 (.leaf (1,4,4,3,1)) (.leaf (1,4,8,10,1))) (.node 7333 (.leaf (1,1,1,4,3)) (.leaf (1,4,4,5,3)))) (.node 9013 (.node 8578 (.leaf (1,3,2,7,3)) (.leaf (1,4,10,12,3))) (.node 11200 (.leaf (1,4,6,2,4)) (.leaf (1,3,9,2,5))))) (.node 13099 (.node 12484 (.node 11623 (.leaf (1,4,10,3,5)) (.leaf (1,4,4,5,5))) (.node 12664 (.leaf (1,1,7,10,5)) (.leaf (1,1,8,11,5)))) (.node 13195 (.node 13105 (.leaf (1,1,4,1,6)) (.leaf (1,3,4,1,6))) (.node 13300 (.leaf (1,3,10,1,6)) (.leaf (1,3,6,2,6)))))) (.node 14575 (.node 13825 (.node 13729 (.node 13525 (.leaf (1,3,1,3,6)) (.leaf (1,3,10,3,6))) (.node 13810 (.leaf (1,1,2,5,6)) (.leaf (1,3,7,5,6)))) (.node 14155 (.node 14059 (.leaf (1,3,8,5,6)) (.leaf (1,1,2,7,6))) (.node 14479 (.leaf (1,3,8,7,6)) (.leaf (1,1,8,9,6))))) (.node 14725 (.node 14665 (.node 14590 (.leaf (1,3,3,10,6)) (.leaf (1,3,4,10,6))) (.node 14710 (.leaf (1,3,9,10,6)) (.leaf (1,3,1,11,6)))) (.node 15493 (.node 14950 (.leaf (1,3,2,11,6)) (.leaf (1,3,6,12,6))) (.node 16948 (.leaf (1,4,9,2,7)) (.node 17029 (.leaf (1,4,7,11,7)) (.leaf (1,1,2,12,7)))))))) (.node 31384 (.node 29470 (.node 24370 (.node 22789 (.node 21745 (.leaf (1,4,4,12,7)) (.leaf (1,3,8,1,10))) (.node 23965 (.leaf (1,1,1,8,10)) (.leaf (1,3,2,2,11)))) (.node 27673 (.node 27484 (.leaf (1,3,7,4,11)) (.leaf (1,1,6,10,12))) (.node 29110 (.leaf (1,4,7,11,12)) (.leaf (1,3,4,7,13))))) (.node 30628 (.node 30325 (.node 30289 (.leaf (1,3,6,9,13)) (.leaf (1,1,6,1,14))) (.node 30478 (.leaf (1,3,8,1,14)) (.leaf (1,4,7,2,14)))) (.node 30850 (.node 30640 (.leaf (1,4,6,3,14)) (.leaf (1,3,7,3,14))) (.node 30853 (.leaf (1,3,10,4,14)) (.node 31303 (.leaf (1,4,10,4,14)) (.leaf (1,4,7,7,14))))))) (.node 32893 (.node 31945 (.node 31645 (.node 31420 (.leaf (1,1,2,8,14)) (.leaf (1,3,4,8,14))) (.node 31834 (.leaf (1,3,8,9,14)) (.leaf (1,1,10,10,14)))) (.node 32038 (.node 31969 (.leaf (1,3,6,11,14)) (.leaf (1,1,8,11,14))) (.node 32773 (.leaf (1,4,1,12,14)) (.leaf (1,4,6,3,15))))) (.node 36940 (.node 33685 (.node 33613 (.leaf (1,4,3,4,15)) (.leaf (1,4,7,8,15))) (.node 33865 (.leaf (1,3,1,9,15)) (.leaf (1,3,2,10,15)))) (.node 38848 (.node 38839 (.leaf (1,3,9,2,17)) (.leaf (1,1,4,1,18))) (.node 40255 (.leaf (1,4,4,1,18)) (.node 40693 (.leaf (1,3,10,9,18)) (.leaf (1,4,6,12,18)))))))))

set_option maxRecDepth 100000 in
private def t2 : Tree :=
  (.node 31678 (.node 10525 (.node 5929 (.node 3769 (.leaf (1,3,2,7,1)) (.node 4015 (.leaf (1,1,9,9,1)) (.leaf (1,3,3,11,1)))) (.node 9175 (.node 8938 (.leaf (1,1,10,9,2)) (.leaf (1,4,1,2,4))) (.node 9883 (.leaf (1,3,6,3,4)) (.leaf (1,4,9,7,4))))) (.node 16684 (.node 14584 (.leaf (1,3,8,11,4)) (.node 15418 (.leaf (1,1,4,10,6)) (.leaf (1,4,4,2,7)))) (.node 23380 (.node 22825 (.leaf (1,1,1,10,7)) (.leaf (1,3,3,8,10))) (.node 23464 (.leaf (1,3,7,11,10)) (.leaf (1,1,2,12,10)))))) (.node 37258 (.node 36679 (.node 34528 (.leaf (1,4,10,9,14)) (.node 35878 (.leaf (1,4,2,1,16)) (.leaf (1,4,4,9,16)))) (.node 36748 (.node 36688 (.leaf (1,1,3,1,17)) (.leaf (1,4,3,1,17))) (.node 36829 (.leaf (1,4,7,1,17)) (.leaf (1,1,2,2,17))))) (.node 37723 (.node 37333 (.leaf (1,4,8,4,17)) (.node 37429 (.leaf (1,4,2,5,17)) (.leaf (1,1,9,5,17)))) (.node 38308 (.node 37984 (.leaf (1,4,6,7,17)) (.leaf (1,1,2,9,17))) (.node 38593 (.leaf (1,4,1,11,17)) (.leaf (1,4,9,12,17)))))))

set_option maxRecDepth 100000 in
private def t3 : Tree :=
  (.node 37670 (.node 8384 (.node 4229 (.node 3119 (.leaf (2,1,10,2,1)) (.leaf (2,4,9,5,1))) (.node 5795 (.leaf (2,4,6,12,1)) (.node 7421 (.leaf (2,1,1,9,2)) (.leaf (2,3,10,5,3))))) (.node 15815 (.node 8459 (.leaf (2,4,8,11,3)) (.node 11900 (.leaf (2,4,2,12,3)) (.leaf (2,1,1,7,5)))) (.node 17600 (.leaf (2,1,9,4,7)) (.node 37361 (.leaf (2,1,7,2,8)) (.leaf (2,3,4,5,17)))))) (.node 39431 (.node 38876 (.node 38870 (.leaf (2,1,3,7,17)) (.leaf (2,1,6,1,18))) (.node 39080 (.leaf (2,3,6,1,18)) (.node 39146 (.leaf (2,1,9,2,18)) (.leaf (2,3,2,3,18))))) (.node 40085 (.node 39566 (.leaf (2,3,10,4,18)) (.node 40076 (.leaf (2,3,8,5,18)) (.leaf (2,3,9,8,18)))) (.node 40325 (.leaf (2,1,10,8,18)) (.node 40616 (.leaf (2,1,4,10,18)) (.leaf (2,3,1,12,18)))))))

set_option maxRecDepth 100000 in
private def t4 : Tree :=
  (.node 23899 (.node 12614 (.node 10270 (.node 6124 (.node 5645 (.leaf (2,4,7,5,2)) (.leaf (2,1,2,8,2))) (.node 7633 (.leaf (1,1,1,11,2)) (.node 7645 (.leaf (1,4,2,7,3)) (.leaf (1,3,3,7,3))))) (.node 11950 (.node 11455 (.leaf (1,3,2,10,4)) (.leaf (1,3,4,4,5))) (.node 12205 (.leaf (1,3,4,7,5)) (.node 12340 (.leaf (1,3,10,8,5)) (.leaf (1,3,8,9,5)))))) (.node 16490 (.node 13594 (.node 12730 (.leaf (2,4,4,11,5)) (.leaf (1,3,1,12,5))) (.node 15305 (.leaf (1,1,4,4,6)) (.node 15905 (.leaf (2,1,8,1,7)) (.leaf (2,1,4,5,7))))) (.node 18829 (.node 16738 (.leaf (2,1,10,8,7)) (.node 17105 (.leaf (1,4,4,10,7)) (.leaf (2,1,7,12,7)))) (.node 21839 (.leaf (1,1,1,10,8)) (.node 23035 (.leaf (2,4,3,2,10)) (.leaf (1,3,6,9,10))))))) (.node 26419 (.node 25445 (.node 24319 (.node 24020 (.leaf (1,1,9,1,11)) (.leaf (2,1,6,2,11))) (.node 24544 (.leaf (1,1,4,4,11)) (.node 24898 (.leaf (1,1,8,5,11)) (.leaf (1,4,9,7,11))))) (.node 26095 (.node 25684 (.leaf (2,1,2,11,11)) (.node 26005 (.leaf (1,1,7,12,11)) (.leaf (1,3,6,1,12)))) (.node 26395 (.leaf (1,3,1,2,12)) (.node 26399 (.leaf (1,3,10,3,12)) (.leaf (2,4,10,3,12)))))) (.node 31654 (.node 29135 (.node 27010 (.leaf (1,1,1,4,12)) (.leaf (1,3,7,7,12))) (.node 31214 (.leaf (2,1,6,7,13)) (.node 31571 (.leaf (2,4,1,7,14)) (.leaf (2,3,3,9,14))))) (.node 32534 (.node 31843 (.leaf (1,1,9,9,14)) (.node 32504 (.leaf (1,4,10,10,14)) (.leaf (2,4,10,1,15)))) (.node 35000 (.leaf (2,4,1,2,15)) (.node 40168 (.leaf (2,1,1,4,16)) (.leaf (1,4,4,9,18))))))))

set_option maxRecDepth 100000 in
private def t5 : Tree :=
  (.node 22333 (.node 15410 (.node 4804 (.leaf (2,4,4,3,1)) (.node 7739 (.leaf (1,1,1,3,2)) (.leaf (2,4,9,7,3)))) (.node 21823 (.node 15479 (.leaf (2,1,4,2,7)) (.leaf (2,4,8,2,7))) (.node 22138 (.leaf (1,4,2,2,10)) (.leaf (1,4,1,4,10))))) (.node 31016 (.node 23218 (.leaf (1,4,3,5,10)) (.node 26915 (.leaf (1,4,7,10,10)) (.leaf (2,1,1,7,12)))) (.node 35591 (.node 34805 (.leaf (2,3,10,5,14)) (.leaf (2,1,10,2,16))) (.node 37010 (.leaf (2,3,7,7,16)) (.leaf (2,1,3,3,17))))))

set_option maxRecDepth 100000 in
private def t6 : Tree :=
  (.node 14323 (.node 13183 (.leaf (1,3,9,7,5)) (.node 13633 (.leaf (1,4,9,1,6)) (.leaf (1,4,6,4,6)))) (.node 26380 (.node 14593 (.leaf (1,4,8,8,6)) (.leaf (1,4,4,10,6))) (.node 29908 (.leaf (1,3,9,3,12)) (.leaf (1,4,2,12,13)))))

set_option maxRecDepth 100000 in
private def t7 : Tree :=
  (.node 37090 (.node 22438 (.leaf (1,1,4,8,4)) (.node 36790 (.leaf (1,4,10,5,10)) (.leaf (1,3,10,1,17)))) (.node 38050 (.node 37675 (.leaf (1,3,8,3,17)) (.leaf (1,3,3,7,17))) (.node 38155 (.leaf (1,3,6,9,17)) (.leaf (1,3,2,10,17)))))

set_option maxRecDepth 100000 in
private def t8 : Tree :=
  (.node 39179 (.node 38894 (.leaf (2,1,3,10,3)) (.node 39074 (.leaf (2,4,7,1,18)) (.leaf (2,4,8,2,18)))) (.node 39539 (.leaf (2,4,4,3,18)) (.node 39914 (.leaf (2,4,6,5,18)) (.leaf (2,4,9,7,18)))))

set_option maxRecDepth 100000 in
private def t9 : Tree :=
  (.node 24850 (.node 12494 (.node 7691 (.node 5240 (.node 3464 (.leaf (2,1,8,3,1)) (.node 3845 (.leaf (2,4,10,7,1)) (.leaf (2,1,3,10,1)))) (.node 6620 (.node 6164 (.leaf (2,1,8,5,2)) (.leaf (2,4,3,11,2))) (.node 6830 (.leaf (2,1,1,1,3)) (.leaf (2,1,4,2,3))))) (.node 10129 (.node 9176 (.node 7871 (.leaf (2,3,6,7,3)) (.leaf (2,3,7,8,3))) (.node 9229 (.leaf (2,3,6,3,4)) (.leaf (1,1,10,3,4)))) (.node 11074 (.node 11045 (.leaf (1,1,4,9,4)) (.leaf (2,1,10,1,5))) (.node 11275 (.leaf (1,1,1,2,5)) (.leaf (1,3,3,3,5)))))) (.node 22304 (.node 15986 (.node 15566 (.node 14569 (.leaf (2,4,7,10,5)) (.leaf (1,1,3,10,6))) (.node 15829 (.leaf (2,3,3,3,7)) (.leaf (1,1,10,4,7)))) (.node 18619 (.node 16520 (.leaf (2,3,9,5,7)) (.leaf (2,1,1,9,7))) (.node 18934 (.leaf (1,1,9,8,8)) (.leaf (1,1,8,10,8))))) (.node 23855 (.node 22931 (.node 22768 (.leaf (2,4,1,5,10)) (.leaf (1,4,10,7,10))) (.node 22955 (.leaf (2,3,10,8,10)) (.leaf (2,1,1,9,10)))) (.node 24251 (.node 23885 (.leaf (2,1,6,1,11)) (.leaf (2,1,8,1,11))) (.node 24253 (.leaf (2,3,10,3,11)) (.leaf (1,4,10,3,11))))))) (.node 38584 (.node 36700 (.node 31939 (.node 31648 (.leaf (1,3,6,7,11)) (.node 31835 (.leaf (1,4,8,9,14)) (.leaf (2,1,10,10,14)))) (.node 32989 (.node 32383 (.leaf (1,1,6,11,14)) (.leaf (1,4,2,1,15))) (.node 34099 (.leaf (1,1,10,4,15)) (.leaf (1,1,7,11,15))))) (.node 37843 (.node 37265 (.node 37054 (.leaf (1,3,4,1,17)) (.leaf (1,1,6,3,17))) (.node 37285 (.leaf (2,1,9,4,17)) (.leaf (1,3,10,4,17)))) (.node 38053 (.node 37990 (.leaf (1,4,3,8,17)) (.leaf (1,3,2,9,17))) (.node 38149 (.leaf (1,4,6,9,17)) (.leaf (1,1,2,10,17)))))) (.node 39815 (.node 39314 (.node 39059 (.node 38905 (.leaf (1,1,9,12,17)) (.leaf (1,3,8,1,18))) (.node 39134 (.leaf (2,4,7,2,18)) (.leaf (2,4,1,3,18)))) (.node 39509 (.node 39341 (.leaf (2,4,2,4,18)) (.leaf (2,3,4,4,18))) (.node 39583 (.leaf (2,4,4,5,18)) (.leaf (1,4,9,5,18))))) (.node 40288 (.node 40034 (.node 39824 (.leaf (2,1,3,7,18)) (.leaf (2,4,3,7,18))) (.node 40040 (.leaf (2,4,6,8,18)) (.leaf (2,1,7,8,18)))) (.node 40565 (.node 40394 (.leaf (1,4,1,10,18)) (.leaf (2,4,8,10,18))) (.node 40574 (.leaf (2,1,9,11,18)) (.leaf (2,4,9,11,18))))))))

set_option maxRecDepth 100000 in
private def t10 : Tree :=
  (.node 30988 (.node 13079 (.node 8891 (.node 8360 (.leaf (2,1,3,2,3)) (.leaf (2,1,7,11,3))) (.node 11330 (.leaf (2,3,9,1,4)) (.leaf (2,1,7,3,5)))) (.node 16736 (.node 15956 (.leaf (2,4,2,1,6)) (.leaf (2,3,7,5,7))) (.node 24821 (.leaf (2,3,4,10,7)) (.node 27544 (.leaf (2,3,4,7,11)) (.leaf (1,1,10,10,12)))))) (.node 39224 (.node 37715 (.node 31960 (.leaf (1,4,8,5,14)) (.leaf (1,3,7,11,14))) (.node 38834 (.leaf (2,1,6,7,17)) (.leaf (2,4,3,1,18)))) (.node 39905 (.node 39839 (.leaf (2,4,7,3,18)) (.leaf (2,4,4,7,18))) (.node 40361 (.leaf (2,1,9,7,18)) (.node 40550 (.leaf (2,3,6,10,18)) (.leaf (2,1,8,11,18)))))))

set_option maxRecDepth 100000 in
private def t11 : Tree :=
  (.node 33823 (.node 24820 (.node 24415 (.leaf (1,3,10,3,5)) (.leaf (1,3,10,4,11))) (.node 25603 (.leaf (1,3,4,7,11)) (.node 28108 (.leaf (1,4,1,12,11)) (.leaf (1,4,3,1,13))))) (.node 36034 (.node 34039 (.leaf (1,4,10,9,15)) (.leaf (1,1,3,11,15))) (.node 39484 (.leaf (1,1,4,10,16)) (.node 40354 (.leaf (1,1,3,5,18)) (.leaf (1,1,6,10,18))))))

set_option maxRecDepth 100000 in
private def t12 : Tree :=
  (.node 25315 (.node 14284 (.leaf (1,1,8,7,6)) (.node 24799 (.leaf (1,1,6,8,6)) (.leaf (1,1,3,7,11)))) (.node 30715 (.node 30643 (.leaf (1,3,4,10,11)) (.leaf (1,4,7,3,14))) (.node 30913 (.leaf (1,3,1,4,14)) (.leaf (1,4,3,5,14)))))

set_option maxRecDepth 100000 in
private def t13 : Tree :=
  (.node 37325 (.node 35741 (.leaf (2,4,1,3,16)) (.leaf (2,3,6,8,16))) (.node 38240 (.leaf (2,1,2,5,17)) (.leaf (2,1,8,10,17))))

set_option maxRecDepth 100000 in
private def t14 : Tree :=
  (.node 25106 (.node 11053 (.leaf (2,1,9,12,1)) (.node 18748 (.leaf (1,4,10,1,5)) (.leaf (1,4,6,9,8)))) (.node 38398 (.leaf (2,3,1,9,11)) (.node 38404 (.leaf (1,4,7,11,17)) (.leaf (1,1,8,11,17)))))

set_option maxRecDepth 100000 in
private def t15 : Tree :=
  (.leaf (2,1,2,12,18))

set_option maxRecDepth 100000 in
private def t16 : Tree :=
  (.node 28369 (.leaf (1,4,1,4,5)) (.node 36430 (.leaf (1,1,10,2,13)) (.leaf (1,3,8,12,16))))

set_option maxRecDepth 100000 in
private def t17 : Tree :=
  (.leaf (1,4,2,4,11))

set_option maxRecDepth 100000 in
private def t18 : Tree :=
  (.leaf (2,1,4,1,16))

set_option maxRecDepth 100000 in
private def t19 : Tree :=
  (.node 22735 (.node 10120 (.node 5519 (.node 4226 (.node 3860 (.leaf (2,3,2,8,1)) (.node 3895 (.leaf (2,1,4,10,1)) (.leaf (1,3,6,10,1)))) (.node 4549 (.leaf (2,3,6,12,1)) (.node 5158 (.leaf (1,1,6,1,2)) (.leaf (1,4,2,5,2))))) (.node 6364 (.node 5635 (.leaf (2,4,4,7,2)) (.node 5725 (.leaf (1,3,1,8,2)) (.leaf (1,3,7,8,2)))) (.node 6964 (.node 6725 (.leaf (1,1,6,12,2)) (.leaf (2,1,8,1,3))) (.node 9791 (.leaf (1,1,2,3,3)) (.leaf (2,3,3,7,4)))))) (.node 15379 (.node 11204 (.node 10189 (.leaf (1,3,3,9,4)) (.node 10499 (.leaf (1,1,8,9,4)) (.leaf (2,4,6,11,4)))) (.node 13765 (.node 11249 (.leaf (2,4,9,2,5)) (.leaf (2,4,1,3,5))) (.node 14450 (.leaf (1,3,4,5,6)) (.leaf (2,1,6,9,6))))) (.node 16825 (.node 15890 (.leaf (1,1,2,2,7)) (.node 16564 (.leaf (2,1,3,5,7)) (.leaf (1,1,4,9,7)))) (.node 22064 (.node 18583 (.leaf (1,3,10,10,7)) (.leaf (1,4,6,8,8))) (.node 22723 (.leaf (2,4,7,3,10)) (.leaf (1,4,7,7,10))))))) (.node 32435 (.node 25280 (.node 23293 (.node 22790 (.leaf (1,3,8,7,10)) (.node 23060 (.leaf (2,1,1,8,10)) (.leaf (2,1,8,9,10)))) (.node 24110 (.leaf (1,4,1,11,10)) (.node 24554 (.leaf (2,1,1,3,11)) (.leaf (2,4,8,5,11))))) (.node 26545 (.node 25978 (.leaf (2,1,2,10,11)) (.node 26470 (.leaf (1,4,4,1,12)) (.leaf (1,3,4,4,12)))) (.node 30254 (.node 27274 (.leaf (1,3,9,4,12)) (.leaf (1,1,3,9,12))) (.node 30620 (.leaf (2,4,3,1,14)) (.leaf (2,1,6,3,14)))))) (.node 37195 (.node 35638 (.node 34106 (.leaf (2,1,6,1,15)) (.node 34280 (.leaf (2,3,7,11,15)) (.leaf (2,1,8,12,15)))) (.node 36820 (.node 36655 (.leaf (1,4,10,7,16)) (.leaf (1,3,1,1,17))) (.node 36994 (.leaf (1,3,1,2,17)) (.leaf (1,1,2,3,17))))) (.node 37888 (.node 37660 (.leaf (1,3,4,4,17)) (.node 37684 (.leaf (1,3,2,7,17)) (.leaf (1,1,4,7,17)))) (.node 40204 (.node 38275 (.leaf (1,4,6,8,17)) (.leaf (1,3,10,10,17))) (.node 40465 (.leaf (1,1,7,9,18)) (.leaf (1,3,2,11,18))))))))

set_option maxRecDepth 100000 in
private def t20 : Tree :=
  (.node 27521 (.node 11105 (.node 6800 (.node 4843 (.leaf (2,4,8,7,1)) (.leaf (1,4,3,3,2))) (.node 6869 (.leaf (2,1,2,2,3)) (.leaf (2,4,6,2,3)))) (.node 17945 (.node 14998 (.leaf (2,1,3,2,5)) (.leaf (1,4,9,12,6))) (.node 18838 (.leaf (2,1,8,4,8)) (.leaf (1,4,1,10,8))))) (.node 38804 (.node 29743 (.node 29599 (.leaf (2,3,8,10,12)) (.leaf (1,1,4,10,13))) (.node 34130 (.leaf (1,4,2,11,13)) (.leaf (2,1,9,11,15)))) (.node 39164 (.node 39014 (.leaf (2,4,1,1,18)) (.leaf (2,4,4,2,18))) (.node 39884 (.leaf (2,4,3,3,18)) (.node 40565 (.leaf (2,4,7,7,18)) (.leaf (2,1,9,11,18)))))))

set_option maxRecDepth 100000 in
private def t21 : Tree :=
  (.node 12409 (.node 10453 (.node 9280 (.leaf (1,4,9,4,1)) (.leaf (1,3,2,4,4))) (.node 12013 (.leaf (1,4,3,11,4)) (.leaf (1,4,8,7,5)))) (.node 27328 (.node 23200 (.leaf (1,1,2,10,5)) (.leaf (1,3,6,10,10))) (.node 34798 (.leaf (1,4,6,9,12)) (.leaf (1,4,9,2,16)))))

set_option maxRecDepth 100000 in
private def t22 : Tree :=
  (.node 8515 (.node 7078 (.leaf (1,3,10,3,1)) (.leaf (1,4,9,3,3))) (.node 22315 (.leaf (1,3,6,12,3)) (.node 22744 (.leaf (1,3,2,5,10)) (.leaf (1,1,9,7,10)))))

set_option maxRecDepth 100000 in
private def t23 : Tree :=
  (.node 15995 (.node 8159 (.leaf (2,4,7,11,1)) (.leaf (2,4,4,10,3))) (.node 16484 (.leaf (2,1,10,5,7)) (.leaf (2,4,9,8,7))))

set_option maxRecDepth 100000 in
private def t24 : Tree :=
  (.node 37414 (.node 10130 (.leaf (2,4,8,3,1)) (.leaf (2,1,4,9,4))) (.node 38563 (.leaf (1,1,8,5,17)) (.leaf (1,4,7,12,17))))

set_option maxRecDepth 100000 in
private def t25 : Tree :=
  (.node 39965 (.leaf (1,3,6,9,13)) (.leaf (2,1,2,8,18)))

set_option maxRecDepth 100000 in
private def t26 : Tree :=
  (.node 35770 (.leaf (1,1,4,9,10)) (.leaf (1,3,8,8,16)))

set_option maxRecDepth 100000 in
private def t27 : Tree :=
  (.node 17960 (.node 11974 (.node 7325 (.node 6905 (.leaf (2,4,3,5,1)) (.leaf (2,1,9,2,3))) (.node 8369 (.leaf (2,1,4,5,3)) (.leaf (2,4,7,11,3)))) (.node 16739 (.node 12238 (.leaf (1,1,6,7,5)) (.leaf (1,4,1,9,5))) (.node 16976 (.leaf (2,4,4,10,7)) (.leaf (2,3,9,11,7))))) (.node 26293 (.node 25723 (.node 25543 (.leaf (2,1,9,4,8)) (.leaf (1,4,8,11,11))) (.node 26029 (.leaf (1,4,9,12,11)) (.leaf (1,1,8,1,12)))) (.node 31888 (.node 30994 (.leaf (1,4,3,3,12)) (.leaf (1,1,9,5,14))) (.node 31894 (.leaf (1,4,2,11,14)) (.node 38081 (.leaf (1,1,3,11,14)) (.leaf (2,3,8,9,17)))))))

set_option maxRecDepth 100000 in
private def t28 : Tree :=
  (.node 36395 (.node 22399 (.leaf (1,3,1,2,10)) (.node 35795 (.leaf (1,1,8,5,10)) (.leaf (2,1,10,8,16)))) (.node 36446 (.leaf (2,1,6,12,16)) (.node 38510 (.leaf (2,3,9,12,16)) (.leaf (2,1,4,12,17)))))

set_option maxRecDepth 100000 in
private def t29 : Tree :=
  (.node 30499 (.node 14920 (.leaf (1,1,1,12,6)) (.leaf (1,3,4,12,6))) (.node 30895 (.leaf (1,1,9,2,14)) (.leaf (1,3,2,5,14))))

set_option maxRecDepth 100000 in
private def t30 : Tree :=
  (.node 38188 (.leaf (1,1,1,4,17)) (.leaf (1,4,4,10,17)))

set_option maxRecDepth 100000 in
private def t31 : Tree :=
  (.node 39821 (.leaf (2,1,1,3,18)) (.leaf (2,3,3,7,18)))

set_option maxRecDepth 100000 in
private def t32 : Tree :=
  (.node 25294 (.leaf (2,1,2,4,7)) (.node 27760 (.leaf (1,1,3,10,11)) (.leaf (1,3,2,12,12))))

set_option maxRecDepth 100000 in
private def t33 : Tree :=
  (.leaf (1,4,4,8,10))

set_option maxRecDepth 100000 in
private def t34 : Tree :=
  (.leaf (1,4,2,3,6))

set_option maxRecDepth 100000 in
private def t35 : Tree :=
  (.leaf (1,3,9,11,17))

set_option maxRecDepth 100000 in
private def t36 : Tree :=
  (.leaf (2,4,10,12,18))

set_option maxRecDepth 100000 in
private def tree (r : ℕ) : Tree :=
  if r < 4475130366518102084427698737 then
    if r < 28059810762433 then
      if r < 6043 then
        if r < 107 then
          if r < 3 then
            .nil
          else
            if r < 9 then
              t0
            else
              .nil
        else
          if r < 321 then
            t1
          else
            if r < 963 then
              t2
            else
              t3
      else
        if r < 646601 then
          if r < 18129 then
            t4
          else
            if r < 54387 then
              t5
            else
              .nil
        else
          if r < 1939803 then
            t6
          else
            if r < 5819409 then
              t7
            else
              t8
    else
      if r < 169565436437382619 then
        if r < 3002399751580331 then
          if r < 84179432287299 then
            t9
          else
            if r < 252538296861897 then
              t10
            else
              .nil
        else
          if r < 9007199254740993 then
            t11
          else
            if r < 27021597764222979 then
              t12
            else
              t13
      else
        if r < 18143501698799940233 then
          if r < 508696309312147857 then
            t14
          else
            if r < 1526088927936443571 then
              t15
            else
              .nil
        else
          if r < 54430505096399820699 then
            t16
          else
            if r < 163291515289199462097 then
              t17
            else
              t18
  else
    if r < 125571311221715376785141311833923601147121 then
      if r < 27043212804868890896196583467691 then
        if r < 478838949217436923033763764859 then
          if r < 13425391099554306253283096211 then
            t19
          else
            if r < 40276173298662918759849288633 then
              t20
            else
              .nil
        else
          if r < 1436516847652310769101291294577 then
            t21
          else
            if r < 4309550542956932307303873883731 then
              t22
            else
              t23
      else
        if r < 2893623770120971325893034431042937 then
          if r < 81129638414606672688589750403073 then
            t24
          else
            if r < 243388915243820018065769251209219 then
              t25
            else
              .nil
        else
          if r < 8680871310362913977679103293128811 then
            t26
          else
            if r < 26042613931088741933037309879386433 then
              .nil
            else
              .nil
    else
      if r < 758827433712826021912608947412400321732052203 then
        if r < 13436130300723545316010120366229825322741947 then
          if r < 376713933665146130355423935501770803441363 then
            t27
          else
            if r < 1130141800995438391066271806505312410324089 then
              t28
            else
              .nil
        else
          if r < 40308390902170635948030361098689475968225841 then
            t29
          else
            if r < 120925172706511907844091083296068427904677523 then
              t30
            else
              t31
      else
        if r < 81194535407272384344649157373126834425329585721 then
          if r < 2276482301138478065737826842237200965196156609 then
            t32
          else
            if r < 6829446903415434197213480526711602895588469827 then
              t33
            else
              .nil
        else
          if r < 243583606221817153033947472119380503275988757163 then
            t34
          else
            if r < 730750818665451459101842416358141509827966271489 then
              t35
            else
              t36

private theorem mem_divisors {ι : Type*} [DecidableEq ι] (pos : Fin primes.length → ι) (i : ι) :
    tokenMultiplier primes pos i ∈ divisors := by
  let flags : Fin 6 → Bool := fun j => decide (pos j = i)
  have enumerated : ∀ b : Fin 6 → Bool,
      (∏ j : Fin 6, if b j then primes[j] else 1) ∈ divisors := by decide +kernel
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
private theorem s3 : ((tree 107).toList).all (closedRow 107) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s4 : ((tree 321).toList).all (closedRow 321) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s5 : ((tree 963).toList).all (closedRow 963) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s6 : ((tree 6043).toList).all (closedRow 6043) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s7 : ((tree 18129).toList).all (closedRow 18129) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s9 : ((tree 646601).toList).all (closedRow 646601) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s10 : ((tree 1939803).toList).all (closedRow 1939803) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s11 : ((tree 5819409).toList).all (closedRow 5819409) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s12 : ((tree 28059810762433).toList).all (closedRow 28059810762433) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s13 : ((tree 84179432287299).toList).all (closedRow 84179432287299) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s15 : ((tree 3002399751580331).toList).all (closedRow 3002399751580331) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s16 : ((tree 9007199254740993).toList).all (closedRow 9007199254740993) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s17 : ((tree 27021597764222979).toList).all (closedRow 27021597764222979) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s18 : ((tree 169565436437382619).toList).all (closedRow 169565436437382619) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s19 : ((tree 508696309312147857).toList).all (closedRow 508696309312147857) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s21 : ((tree 18143501698799940233).toList).all (closedRow 18143501698799940233) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s22 : ((tree 54430505096399820699).toList).all (closedRow 54430505096399820699) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s23 : ((tree 163291515289199462097).toList).all (closedRow 163291515289199462097) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s24 : ((tree 4475130366518102084427698737).toList).all (closedRow 4475130366518102084427698737) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s25 : ((tree 13425391099554306253283096211).toList).all (closedRow 13425391099554306253283096211) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s27 : ((tree 478838949217436923033763764859).toList).all (closedRow 478838949217436923033763764859) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s28 : ((tree 1436516847652310769101291294577).toList).all (closedRow 1436516847652310769101291294577) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s29 : ((tree 4309550542956932307303873883731).toList).all (closedRow 4309550542956932307303873883731) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s30 : ((tree 27043212804868890896196583467691).toList).all (closedRow 27043212804868890896196583467691) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s31 : ((tree 81129638414606672688589750403073).toList).all (closedRow 81129638414606672688589750403073) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s33 : ((tree 2893623770120971325893034431042937).toList).all (closedRow 2893623770120971325893034431042937) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s36 : ((tree 125571311221715376785141311833923601147121).toList).all (closedRow 125571311221715376785141311833923601147121) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s37 : ((tree 376713933665146130355423935501770803441363).toList).all (closedRow 376713933665146130355423935501770803441363) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s39 : ((tree 13436130300723545316010120366229825322741947).toList).all (closedRow 13436130300723545316010120366229825322741947) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s40 : ((tree 40308390902170635948030361098689475968225841).toList).all (closedRow 40308390902170635948030361098689475968225841) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s41 : ((tree 120925172706511907844091083296068427904677523).toList).all (closedRow 120925172706511907844091083296068427904677523) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s42 : ((tree 758827433712826021912608947412400321732052203).toList).all (closedRow 758827433712826021912608947412400321732052203) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s43 : ((tree 2276482301138478065737826842237200965196156609).toList).all (closedRow 2276482301138478065737826842237200965196156609) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s45 : ((tree 81194535407272384344649157373126834425329585721).toList).all (closedRow 81194535407272384344649157373126834425329585721) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s46 : ((tree 243583606221817153033947472119380503275988757163).toList).all (closedRow 243583606221817153033947472119380503275988757163) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s47 : ((tree 730750818665451459101842416358141509827966271489).toList).all (closedRow 730750818665451459101842416358141509827966271489) = true := by decide +kernel

private theorem closed {r : ℕ} (hr : r ∈ divisors) (h1 : r ≠ 1) :
    ((tree r).toList).all (closedRow r) = true := by
  simp only [divisors, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h1
  · exact s1
  · rfl
  · exact s3
  · exact s4
  · exact s5
  · exact s6
  · exact s7
  · rfl
  · exact s9
  · exact s10
  · exact s11
  · exact s12
  · exact s13
  · rfl
  · exact s15
  · exact s16
  · exact s17
  · exact s18
  · exact s19
  · rfl
  · exact s21
  · exact s22
  · exact s23
  · exact s24
  · exact s25
  · rfl
  · exact s27
  · exact s28
  · exact s29
  · exact s30
  · exact s31
  · rfl
  · exact s33
  · rfl
  · rfl
  · exact s36
  · exact s37
  · rfl
  · exact s39
  · exact s40
  · exact s41
  · exact s42
  · exact s43
  · rfl
  · exact s45
  · exact s46
  · exact s47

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

private theorem quietBlock (pos : Fin primes.length → Fin 159) :
    ∃ t : ℕ, t < 7 ∧ ∀ j : Fin primes.length, (pos j).val / 17 ≠ t := by
  let used := Finset.univ.image (fun i : Fin primes.length => (pos i).val / 17)
  have size : used.card ≤ 6 := (Finset.card_image_le.trans (by decide))
  by_contra! h
  have sub : Finset.range 7 ⊆ used := by
    intro t ht
    obtain ⟨j,hj⟩ := h t (Finset.mem_range.mp ht)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  have := Finset.card_le_card sub
  simp at this
  omega

theorem obstruction (primes_prime : ∀ p ∈ primes, Nat.Prime p) (d : Fin 159 → ℕ) (hprod : (∏ i, d i) = total)
    (xs : ∀ q ∈ ({3,5,11,13,19} : Finset ℕ), ∃ x : Fin 159 → ZMod q,
      (∀ i, x i ≠ 0) ∧ (∀ i, 2 * x (i+1) + 1 = (d i : ZMod q) * x i)) : False := by
  obtain ⟨pos, alloc⟩ := allocate_prime_tokens primes primes_prime d (hprod.trans (by decide +kernel))
  obtain ⟨t, ht, hquiet⟩ := quietBlock pos
  let s : Fin 159 := ⟨17*t, by omega⟩
  let idx (j : ℕ) : Fin 159 := ⟨(17*t+j)%159, Nat.mod_lt _ (by decide)⟩
  have quiet (j : ℕ) (hj : j < 17) : d (idx j) = 1 := by
    rw [alloc]
    apply Finset.prod_eq_one
    intro l _
    have ne : pos l ≠ idx j := by
      intro he
      have hh := hquiet l
      rw [he] at hh
      have v : (idx j).val = 17*t+j := by
        change ((17*t+j)%159) = _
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
      change (17*t+(i+1))%159 = ((17*t+i)%159+1)%159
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
  let rem (k : ℕ) := ∏ j ∈ Finset.Ico k 159, d (idx j)
  have rzero : rem 0 = total := by
    change (∏ j ∈ Finset.Ico 0 159, d (idx j)) = _
    rw [Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range]
    calc
      _ = ∏ j : Fin 159, d (s+j) := by rfl
      _ = _ := (Fintype.prod_equiv (Equiv.addLeft s) _ d (fun _ => rfl)).trans hprod
  have trace (k : ℕ) (hk : k ≤ 159) : allowed (rem k) (X k) := by
    induction k with
    | zero => simpa [rzero,seed] using initial
    | succ k ih =>
      have hk' : k < 159 := by omega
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
  have last := trace 159 (by omega)
  have endx : X 159 = X 0 := by simp [X,idx]
  have endr : rem 159 = 1 := by simp [rem]
  rw [endx,seed,endr] at last
  exact final_bad last

end Case159

namespace Case215

private abbrev primes : List ℕ := [3, 11, 9084611, 2932031007403, 59904608378705661377430182608711698924130721]
private abbrev total : ℕ := 2^215+1

private def divisors : List ℕ := [1, 3, 11, 33, 9084611, 27253833, 99930721, 299792163, 2932031007403, 8796093022209, 32252341081433, 96757023244299, 26636361142194375233, 79909083426583125699, 292999972564138127563, 878999917692414382689, 59904608378705661377430182608711698924130721, 179713825136116984132290547826135096772392163, 658950692165762275151732008695828688165437931, 1976852076497286825455196026087486064496313793, 544210064227881617111677388659110995874846113434531, 1632630192683644851335032165977332987624538340303593, 5986310706506697788228451275250220954623307247779841, 17958932119520093364685353825750662863869921743339523, 175642169252698554861686006921519213160510629159690727563, 526926507758095664585058020764557639481531887479072182689, 1932063861779684103478546076136711344765616920756598003193, 5796191585339052310435638228410134034296850762269794009579, 1595640782856927071180576177025309580589319627281047140216832993, 4786922348570781213541728531075928741767958881843141420650498979, 17552048611426197782986337947278405386482515900091518542385162923, 52656145834278593348959013841835216159447547700274555627155488769]

set_option maxRecDepth 100000 in
private def t0 : Tree :=
  (.node 15899 (.node 8129 (.node 6794 (.node 5894 (.leaf (2,4,6,11,1)) (.leaf (2,4,7,9,2))) (.node 7198 (.leaf (2,4,1,2,3)) (.leaf (1,4,6,4,3)))) (.node 11104 (.node 8894 (.leaf (2,4,2,10,3)) (.leaf (2,4,9,1,4))) (.node 11435 (.leaf (1,1,3,2,5)) (.node 14339 (.leaf (2,1,3,4,5)) (.leaf (2,4,9,8,6)))))) (.node 23908 (.node 22169 (.node 21649 (.leaf (2,4,3,5,7)) (.leaf (1,1,2,1,10))) (.node 23584 (.leaf (2,4,3,4,10)) (.leaf (1,1,10,12,10)))) (.node 28679 (.node 27464 (.leaf (1,4,9,1,11)) (.leaf (2,4,4,10,12))) (.node 31379 (.leaf (2,4,8,4,13)) (.node 34109 (.leaf (2,4,1,8,14)) (.leaf (2,4,7,11,15)))))))

set_option maxRecDepth 100000 in
private def t1 : Tree :=
  (.node 30356 (.node 15785 (.leaf (2,1,9,1,7)) (.leaf (2,1,7,4,7))) (.node 33731 (.leaf (2,3,10,1,14)) (.leaf (2,3,4,9,15))))

set_option maxRecDepth 100000 in
private def t2 : Tree :=
  (.node 28619 (.node 16894 (.node 11309 (.node 4499 (.leaf (2,1,7,10,1)) (.leaf (2,4,2,1,2))) (.node 11405 (.leaf (2,4,5,3,5)) (.node 14309 (.leaf (2,1,1,4,5)) (.leaf (2,4,7,8,6))))) (.node 17944 (.node 17519 (.leaf (1,1,4,11,7)) (.node 17789 (.leaf (2,4,1,2,8)) (.leaf (2,4,8,3,8)))) (.node 27449 (.leaf (1,1,8,4,8)) (.node 28199 (.leaf (2,4,3,10,12)) (.leaf (2,4,9,1,13)))))) (.node 34694 (.node 32758 (.node 30944 (.leaf (2,4,4,4,13)) (.leaf (2,4,5,5,14))) (.node 33103 (.leaf (1,4,5,3,15)) (.node 34019 (.leaf (1,4,6,5,15)) (.leaf (2,4,1,11,15))))) (.node 36298 (.node 35584 (.leaf (2,4,2,2,16)) (.node 35674 (.leaf (1,1,7,7,16)) (.leaf (1,1,2,8,16)))) (.node 37724 (.leaf (1,4,10,11,16)) (.node 40378 (.leaf (2,4,6,7,17)) (.leaf (1,4,7,10,18)))))))

set_option maxRecDepth 100000 in
private def t3 : Tree :=
  (.node 24500 (.node 12755 (.leaf (2,3,8,8,4)) (.node 14111 (.leaf (2,1,3,12,5)) (.leaf (2,3,5,7,6)))) (.node 25691 (.node 25385 (.leaf (2,1,5,5,11)) (.leaf (2,1,9,10,11))) (.node 26270 (.leaf (2,3,7,12,11)) (.leaf (2,1,2,3,12)))))

set_option maxRecDepth 100000 in
private def t4 : Tree :=
  (.node 28078 (.node 15344 (.leaf (2,4,1,5,5)) (.leaf (2,4,10,1,7))) (.node 40129 (.leaf (1,4,1,1,13)) (.leaf (1,1,2,9,18))))

set_option maxRecDepth 100000 in
private def t5 : Tree :=
  (.node 17405 (.node 9820 (.node 8330 (.leaf (1,3,5,8,3)) (.node 9355 (.leaf (2,1,5,11,3)) (.leaf (1,3,7,4,4)))) (.node 13780 (.node 12610 (.leaf (1,3,5,7,4)) (.leaf (1,3,4,11,5))) (.node 15260 (.leaf (1,3,5,5,6)) (.leaf (2,1,5,1,7))))) (.node 30340 (.node 28400 (.node 26155 (.leaf (2,1,5,1,8)) (.leaf (1,3,5,2,12))) (.node 30260 (.leaf (2,1,1,3,13)) (.leaf (2,1,4,1,14)))) (.node 36680 (.node 33545 (.leaf (1,3,9,1,14)) (.leaf (2,1,3,8,15))) (.node 39845 (.leaf (2,1,3,1,17)) (.leaf (2,1,5,7,18))))))

set_option maxRecDepth 100000 in
private def t6 : Tree :=
  (.node 14945 (.node 11620 (.leaf (2,1,4,7,4)) (.leaf (1,3,4,5,5))) (.node 24940 (.leaf (2,1,6,12,6)) (.node 27880 (.leaf (1,3,1,8,11)) (.leaf (1,3,10,12,12)))))

set_option maxRecDepth 100000 in
private def t7 : Tree :=
  (.node 22829 (.leaf (2,4,7,4,2)) (.node 31709 (.leaf (2,4,3,8,10)) (.leaf (2,4,1,10,14))))

set_option maxRecDepth 100000 in
private def t8 : Tree :=
  (.node 25330 (.node 14870 (.leaf (1,3,8,1,6)) (.leaf (2,1,1,12,6))) (.node 26150 (.leaf (1,3,5,10,11)) (.node 30805 (.leaf (2,1,5,2,12)) (.leaf (1,3,7,4,14)))))

set_option maxRecDepth 100000 in
private def t9 : Tree :=
  (.node 36674 (.leaf (2,4,5,3,16)) (.leaf (2,4,2,1,17)))

set_option maxRecDepth 100000 in
private def t10 : Tree :=
  (.leaf (1,3,3,4,4))

set_option maxRecDepth 100000 in
private def t11 : Tree :=
  (.node 22439 (.node 12484 (.node 6269 (.node 5899 (.leaf (2,4,2,10,1)) (.leaf (1,1,8,9,2))) (.node 7844 (.leaf (2,4,10,11,2)) (.node 9799 (.leaf (2,4,5,8,3)) (.leaf (1,1,4,7,4))))) (.node 14143 (.node 12539 (.leaf (1,1,7,10,5)) (.leaf (2,4,10,10,5))) (.node 17489 (.leaf (1,4,7,7,6)) (.node 22108 (.leaf (2,4,10,1,8)) (.leaf (1,4,10,3,10)))))) (.node 30470 (.node 25654 (.node 25079 (.leaf (2,4,10,5,10)) (.leaf (2,4,10,8,11))) (.node 26008 (.leaf (1,1,5,12,11)) (.node 27313 (.leaf (1,4,6,1,12)) (.leaf (1,4,5,9,12))))) (.node 37124 (.node 30524 (.leaf (2,1,7,2,14)) (.node 35639 (.leaf (2,4,10,2,14)) (.leaf (2,4,10,7,16)))) (.node 40319 (.leaf (2,4,10,3,17)) (.node 40454 (.leaf (2,4,3,10,18)) (.leaf (2,4,1,11,18)))))))

set_option maxRecDepth 100000 in
private def t12 : Tree :=
  (.node 17525 (.node 7310 (.leaf (2,3,8,1,2)) (.node 16946 (.leaf (2,1,3,5,3)) (.leaf (2,3,7,11,7)))) (.node 22685 (.leaf (2,1,2,2,8)) (.node 37376 (.leaf (2,1,5,7,10)) (.leaf (2,3,5,5,17)))))

set_option maxRecDepth 100000 in
private def t13 : Tree :=
  (.node 16229 (.node 9214 (.node 6959 (.leaf (2,1,6,12,2)) (.leaf (2,4,1,3,3))) (.node 13334 (.leaf (1,1,9,3,4)) (.node 15299 (.leaf (2,4,8,2,6)) (.leaf (2,4,7,1,7))))) (.node 27044 (.node 19019 (.leaf (2,4,3,7,7)) (.node 25468 (.leaf (2,4,2,11,8)) (.leaf (1,4,3,11,11)))) (.node 28814 (.leaf (2,4,9,7,12)) (.node 32744 (.leaf (2,4,6,5,13)) (.leaf (2,4,4,3,15))))))

set_option maxRecDepth 100000 in
private def t14 : Tree :=
  (.node 23849 (.node 16258 (.leaf (2,1,7,9,4)) (.node 22694 (.leaf (1,4,5,7,7)) (.leaf (2,4,5,7,10)))) (.node 31429 (.node 30569 (.leaf (2,4,5,1,11)) (.leaf (2,4,2,3,14))) (.node 34589 (.leaf (1,1,5,8,14)) (.leaf (2,4,6,1,16)))))

set_option maxRecDepth 100000 in
private def t15 : Tree :=
  (.leaf (1,4,2,12,14))

set_option maxRecDepth 100000 in
private def t16 : Tree :=
  (.node 37850 (.leaf (2,3,9,4,16)) (.leaf (2,1,4,8,17)))

set_option maxRecDepth 100000 in
private def t17 : Tree :=
  (.node 6185 (.leaf (1,3,8,12,1)) (.node 21865 (.leaf (2,1,5,11,2)) (.leaf (1,3,5,2,10))))

set_option maxRecDepth 100000 in
private def t18 : Tree :=
  (.node 8009 (.leaf (2,4,2,4,1)) (.leaf (2,4,5,9,3)))

set_option maxRecDepth 100000 in
private def t19 : Tree :=
  (.node 35710 (.leaf (2,1,8,3,1)) (.leaf (1,3,4,8,16)))

set_option maxRecDepth 100000 in
private def t20 : Tree :=
  (.node 37865 (.leaf (1,3,5,9,2)) (.leaf (2,1,5,8,17)))

set_option maxRecDepth 100000 in
private def t21 : Tree :=
  (.leaf (1,3,9,11,17))

set_option maxRecDepth 100000 in
private def t22 : Tree :=
  (.leaf (2,4,10,12,18))

set_option maxRecDepth 100000 in
private def tree (r : ℕ) : Tree :=
  if r < 59904608378705661377430182608711698924130721 then
    if r < 2932031007403 then
      if r < 9084611 then
        if r < 11 then
          if r < 3 then
            .nil
          else
            .nil
        else
          if r < 33 then
            t0
          else
            t1
      else
        if r < 99930721 then
          if r < 27253833 then
            t2
          else
            t3
        else
          if r < 299792163 then
            t4
          else
            .nil
    else
      if r < 26636361142194375233 then
        if r < 32252341081433 then
          if r < 8796093022209 then
            t5
          else
            .nil
        else
          if r < 96757023244299 then
            t6
          else
            t7
      else
        if r < 292999972564138127563 then
          if r < 79909083426583125699 then
            t8
          else
            t9
        else
          if r < 878999917692414382689 then
            t10
          else
            .nil
  else
    if r < 175642169252698554861686006921519213160510629159690727563 then
      if r < 544210064227881617111677388659110995874846113434531 then
        if r < 658950692165762275151732008695828688165437931 then
          if r < 179713825136116984132290547826135096772392163 then
            t11
          else
            t12
        else
          if r < 1976852076497286825455196026087486064496313793 then
            t13
          else
            .nil
      else
        if r < 5986310706506697788228451275250220954623307247779841 then
          if r < 1632630192683644851335032165977332987624538340303593 then
            t14
          else
            .nil
        else
          if r < 17958932119520093364685353825750662863869921743339523 then
            t15
          else
            t16
    else
      if r < 1595640782856927071180576177025309580589319627281047140216832993 then
        if r < 1932063861779684103478546076136711344765616920756598003193 then
          if r < 526926507758095664585058020764557639481531887479072182689 then
            t17
          else
            t18
        else
          if r < 5796191585339052310435638228410134034296850762269794009579 then
            t19
          else
            .nil
      else
        if r < 17552048611426197782986337947278405386482515900091518542385162923 then
          if r < 4786922348570781213541728531075928741767958881843141420650498979 then
            t20
          else
            .nil
        else
          if r < 52656145834278593348959013841835216159447547700274555627155488769 then
            t21
          else
            t22

private theorem mem_divisors {ι : Type*} [DecidableEq ι] (pos : Fin primes.length → ι) (i : ι) :
    tokenMultiplier primes pos i ∈ divisors := by
  let flags : Fin 5 → Bool := fun j => decide (pos j = i)
  have enumerated : ∀ b : Fin 5 → Bool,
      (∏ j : Fin 5, if b j then primes[j] else 1) ∈ divisors := by decide +kernel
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
private theorem s2 : ((tree 11).toList).all (closedRow 11) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s3 : ((tree 33).toList).all (closedRow 33) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s4 : ((tree 9084611).toList).all (closedRow 9084611) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s5 : ((tree 27253833).toList).all (closedRow 27253833) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s6 : ((tree 99930721).toList).all (closedRow 99930721) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s8 : ((tree 2932031007403).toList).all (closedRow 2932031007403) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s10 : ((tree 32252341081433).toList).all (closedRow 32252341081433) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s11 : ((tree 96757023244299).toList).all (closedRow 96757023244299) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s12 : ((tree 26636361142194375233).toList).all (closedRow 26636361142194375233) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s13 : ((tree 79909083426583125699).toList).all (closedRow 79909083426583125699) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s14 : ((tree 292999972564138127563).toList).all (closedRow 292999972564138127563) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s16 : ((tree 59904608378705661377430182608711698924130721).toList).all (closedRow 59904608378705661377430182608711698924130721) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s17 : ((tree 179713825136116984132290547826135096772392163).toList).all (closedRow 179713825136116984132290547826135096772392163) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s18 : ((tree 658950692165762275151732008695828688165437931).toList).all (closedRow 658950692165762275151732008695828688165437931) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s20 : ((tree 544210064227881617111677388659110995874846113434531).toList).all (closedRow 544210064227881617111677388659110995874846113434531) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s22 : ((tree 5986310706506697788228451275250220954623307247779841).toList).all (closedRow 5986310706506697788228451275250220954623307247779841) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s23 : ((tree 17958932119520093364685353825750662863869921743339523).toList).all (closedRow 17958932119520093364685353825750662863869921743339523) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s24 : ((tree 175642169252698554861686006921519213160510629159690727563).toList).all (closedRow 175642169252698554861686006921519213160510629159690727563) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s25 : ((tree 526926507758095664585058020764557639481531887479072182689).toList).all (closedRow 526926507758095664585058020764557639481531887479072182689) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s26 : ((tree 1932063861779684103478546076136711344765616920756598003193).toList).all (closedRow 1932063861779684103478546076136711344765616920756598003193) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s28 : ((tree 1595640782856927071180576177025309580589319627281047140216832993).toList).all (closedRow 1595640782856927071180576177025309580589319627281047140216832993) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s30 : ((tree 17552048611426197782986337947278405386482515900091518542385162923).toList).all (closedRow 17552048611426197782986337947278405386482515900091518542385162923) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s31 : ((tree 52656145834278593348959013841835216159447547700274555627155488769).toList).all (closedRow 52656145834278593348959013841835216159447547700274555627155488769) = true := by decide +kernel

private theorem closed {r : ℕ} (hr : r ∈ divisors) (h1 : r ≠ 1) :
    ((tree r).toList).all (closedRow r) = true := by
  simp only [divisors, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h1
  · rfl
  · exact s2
  · exact s3
  · exact s4
  · exact s5
  · exact s6
  · rfl
  · exact s8
  · rfl
  · exact s10
  · exact s11
  · exact s12
  · exact s13
  · exact s14
  · rfl
  · exact s16
  · exact s17
  · exact s18
  · rfl
  · exact s20
  · rfl
  · exact s22
  · exact s23
  · exact s24
  · exact s25
  · exact s26
  · rfl
  · exact s28
  · rfl
  · exact s30
  · exact s31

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

private theorem quietBlock (pos : Fin primes.length → Fin 215) :
    ∃ t : ℕ, t < 6 ∧ ∀ j : Fin primes.length, (pos j).val / 17 ≠ t := by
  let used := Finset.univ.image (fun i : Fin primes.length => (pos i).val / 17)
  have size : used.card ≤ 5 := (Finset.card_image_le.trans (by decide))
  by_contra! h
  have sub : Finset.range 6 ⊆ used := by
    intro t ht
    obtain ⟨j,hj⟩ := h t (Finset.mem_range.mp ht)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  have := Finset.card_le_card sub
  simp at this
  omega

theorem obstruction (primes_prime : ∀ p ∈ primes, Nat.Prime p) (d : Fin 215 → ℕ) (hprod : (∏ i, d i) = total)
    (xs : ∀ q ∈ ({3,5,11,13,19} : Finset ℕ), ∃ x : Fin 215 → ZMod q,
      (∀ i, x i ≠ 0) ∧ (∀ i, 2 * x (i+1) + 1 = (d i : ZMod q) * x i)) : False := by
  obtain ⟨pos, alloc⟩ := allocate_prime_tokens primes primes_prime d (hprod.trans (by decide +kernel))
  obtain ⟨t, ht, hquiet⟩ := quietBlock pos
  let s : Fin 215 := ⟨17*t, by omega⟩
  let idx (j : ℕ) : Fin 215 := ⟨(17*t+j)%215, Nat.mod_lt _ (by decide)⟩
  have quiet (j : ℕ) (hj : j < 17) : d (idx j) = 1 := by
    rw [alloc]
    apply Finset.prod_eq_one
    intro l _
    have ne : pos l ≠ idx j := by
      intro he
      have hh := hquiet l
      rw [he] at hh
      have v : (idx j).val = 17*t+j := by
        change ((17*t+j)%215) = _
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
      change (17*t+(i+1))%215 = ((17*t+i)%215+1)%215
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
  let rem (k : ℕ) := ∏ j ∈ Finset.Ico k 215, d (idx j)
  have rzero : rem 0 = total := by
    change (∏ j ∈ Finset.Ico 0 215, d (idx j)) = _
    rw [Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range]
    calc
      _ = ∏ j : Fin 215, d (s+j) := by rfl
      _ = _ := (Fintype.prod_equiv (Equiv.addLeft s) _ d (fun _ => rfl)).trans hprod
  have trace (k : ℕ) (hk : k ≤ 215) : allowed (rem k) (X k) := by
    induction k with
    | zero => simpa [rzero,seed] using initial
    | succ k ih =>
      have hk' : k < 215 := by omega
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
  have last := trace 215 (by omega)
  have endx : X 215 = X 0 := by simp [X,idx]
  have endr : rem 215 = 1 := by simp [rem]
  rw [endx,seed,endr] at last
  exact final_bad last

end Case215

end Counts145159215


theorem OMA.solution : OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 :=
  Counts145159215.join (Counts145159215.Case145.obstruction (Counts145159215.certified (by decide))) (Counts145159215.Case159.obstruction (Counts145159215.certified (by decide))) (Counts145159215.Case215.obstruction (Counts145159215.certified (by decide)))
