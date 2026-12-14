import OMAReductions.R_Erdos388_erdos_388_R1_H1_R2
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

-- Credit: @FransDevelopment
/-!
The degree restriction and exceptional factorization in Hajdu and Tijdeman,
Theorem 9.1, DOI 10.1112/jlms.12746, reduce the non-divisible fixed-length
branch to an odd-inner-degree obstruction. The obstruction is proved here
by reducing the integral root fibers modulo two.
-/

namespace LeftToSolve.Erdos388

open Finset Polynomial

private noncomputable def block (base : ℤ) (n : ℕ) : ℚ[X] :=
  ∏ i ∈ range n, (X - C (base + (i : ℚ)))

end LeftToSolve.Erdos388

namespace LeftToSolve.Erdos388

open Polynomial Finset

private lemma zero_multiplicity (m n : ℕ) :
    rootMultiplicity (0 : ZMod 2) (X ^ m * (X - C 1) ^ n) = m := by
  have hm : (X ^ m : (ZMod 2)[X]) = (X - C 0) ^ m := by simp
  rw [mul_comm, hm,
    rootMultiplicity_mul_X_sub_C_pow ((monic_X_sub_C (1 : ZMod 2)).pow n).ne_zero]
  have hz : rootMultiplicity (0 : ZMod 2) ((X - C 1) ^ n) = 0 := by
    apply rootMultiplicity_eq_zero
    simp [IsRoot]
  exact (congrArg (· + m) hz).trans (zero_add m)

/-- Two split polynomials of the same odd degree over the two-element field which
differ only in the constant coefficient have the same zero-root count. -/
theorem zero_count_eq_of_constant_shift (a b c e : ℕ) (hd : a + b = c + e)
    (ho : Odd (a + b)) (hdeg : 2 ≤ a + b) (t : ZMod 2)
    (he : (X ^ a * (X - C 1) ^ b : (ZMod 2)[X]) -
      X ^ c * (X - C 1) ^ e = C t) : a = c := by
  have eval_shift (x : ZMod 2) :
      (x ^ a * (x - 1) ^ b) - (x ^ c * (x - 1) ^ e) = t := by
    simpa using congrArg (eval x) he
  have hcast : ((a + b : ℕ) : ZMod 2) = 1 := by
    obtain ⟨j, hj⟩ := ho
    rw [hj]
    push_cast
    rw [show (2 : ZMod 2) = 0 from ZMod.natCast_self 2, zero_mul, zero_add]
  have no_extremes (u v : ℕ) (hu : 2 ≤ u) (hv : 2 ≤ v)
      (hunit : (v : ZMod 2) = 1) (z : ZMod 2)
      (h : (X ^ u - (X - C 1) ^ v : (ZMod 2)[X]) = C z) (huv : u = v) : False := by
    have hq : (((X - C 1) ^ v : (ZMod 2)[X])).natDegree = v := by
      rw [(monic_X_sub_C (1 : ZMod 2)).natDegree_pow, natDegree_X_sub_C, mul_one]
    have ht : (X ^ u : (ZMod 2)[X]) = (X - C 1) ^ v + C z := by
      calc
        _ = (X ^ u - (X - C 1) ^ v) + (X - C 1) ^ v := (sub_add_cancel _ _).symm
        _ = _ := (congrArg (· + (X - C 1) ^ v) h).trans (add_comm _ _)
    have hc := congrArg (fun p : (ZMod 2)[X] => p.coeff (v-1)) ht
    have hcoeff : ((X - C 1) ^ v : (ZMod 2)[X]).coeff (v-1) = -(v : ZMod 2) := by
      have hh := Monic.nextCoeff_pow (monic_X_sub_C (1 : ZMod 2)) v
      rw [nextCoeff, hq, nextCoeff_X_sub_C, nsmul_eq_mul] at hh
      simpa [show v ≠ 0 by omega] using hh
    rw [coeff_add, hcoeff, coeff_C, if_neg (by omega), add_zero, coeff_X_pow,
      if_neg (by omega), hunit] at hc
    exact (show (0 : ZMod 2) ≠ -1 by decide) hc
  by_cases ha : a = 0
  · by_cases hc : c = 0
    · omega
    · have hb : b ≠ 0 := by omega
      have ht : t = 1 := by simpa [ha, hc] using (eval_shift 0).symm
      have he0 : e = 0 := by
        by_contra he0
        have hbad := eval_shift 1
        simp [hb, he0, ht] at hbad
      have hv : (b : ZMod 2) = 1 := by simpa [ha] using hcast
      have hpoly : (X ^ c - (X - C 1) ^ b : (ZMod 2)[X]) = C (-t) := by
        have hneg := congrArg (fun p : (ZMod 2)[X] => -p) he
        rw [neg_sub, ← C_neg] at hneg
        simpa only [ha, he0, pow_zero, one_mul, mul_one] using hneg
      exact (no_extremes c b (by omega) (by omega) hv (-t) hpoly (by omega)).elim
  · by_cases hc : c = 0
    · have he' : e ≠ 0 := by omega
      have ht : t = -1 := by simpa [ha, hc] using (eval_shift 0).symm
      have hb0 : b = 0 := by
        by_contra hb0
        have hbad := eval_shift 1
        simp [hb0, he', ht] at hbad
      have hv : (e : ZMod 2) = 1 := by
        rwa [hd, hc, zero_add] at hcast
      have hpoly : (X ^ a - (X - C 1) ^ e : (ZMod 2)[X]) = C t := by
        simpa [hc, hb0] using he
      exact (no_extremes a e (by omega) (by omega) hv t hpoly (by omega)).elim
    · have ht : t = 0 := by simpa [ha, hc] using (eval_shift 0).symm
      have hp : (X ^ a * (X - C 1) ^ b : (ZMod 2)[X]) = X ^ c * (X - C 1) ^ e :=
        sub_eq_zero.mp (he.trans (by rw [ht, map_zero]))
      simpa only [zero_multiplicity] using congrArg (rootMultiplicity (0 : ZMod 2)) hp

private lemma one_multiplicity (m n : ℕ) :
    rootMultiplicity (1 : ZMod 2) (X ^ m * (X - C 1) ^ n) = n := by
  rw [rootMultiplicity_mul_X_sub_C_pow (monic_X.pow m).ne_zero]
  have h : rootMultiplicity (1 : ZMod 2) (X ^ m) = 0 := by
    apply rootMultiplicity_eq_zero
    simp [IsRoot]
  simp [h]

/-- A product of at least two constant shifts of one split odd-degree
polynomial cannot have almost equal multiplicities at zero and one. -/
theorem no_balanced_binary_fibers (s d r t : ℕ) (hs : 2 ≤ s) (hd : 2 ≤ d)
    (ho : Odd d) (hrt : r ≤ t + 1) (htr : t ≤ r + 1)
    (a b : ℕ → ℕ) (hdeg : ∀ i ∈ range s, a i + b i = d)
    (hshift : ∀ i ∈ range s, ∃ c : ZMod 2,
      (X ^ a i * (X - C 1) ^ b i : (ZMod 2)[X]) -
        X ^ a 0 * (X - C 1) ^ b 0 = C c) :
    (∏ i ∈ range s, (X ^ a i * (X - C 1) ^ b i : (ZMod 2)[X])) ≠
      X ^ r * (X - C 1) ^ t := by
  intro hp
  have h0 := hdeg 0 (mem_range.mpr (by omega))
  have hprod : (∏ i ∈ range s, (X ^ a i * (X - C 1) ^ b i : (ZMod 2)[X])) =
      (X ^ a 0 * (X - C 1) ^ b 0) ^ s := by
    calc
      _ = ∏ _ ∈ range s, (X ^ a 0 * (X - C 1) ^ b 0 : (ZMod 2)[X]) := by
        refine prod_congr rfl fun i hi => ?_
        obtain ⟨c, hz⟩ := hshift i hi
        have hdi := hdeg i hi
        have ha := zero_count_eq_of_constant_shift (a i) (b i) (a 0) (b 0)
          (hdi.trans h0.symm) (hdi.symm ▸ ho) (hdi.symm ▸ hd) c hz
        have hb : b i = b 0 := by omega
        rw [ha, hb]
      _ = _ := by simp
  rw [hprod, mul_pow, ← pow_mul, ← pow_mul] at hp
  have hr := congrArg (rootMultiplicity (0 : ZMod 2)) hp
  have ht := congrArg (rootMultiplicity (1 : ZMod 2)) hp
  simp only [zero_multiplicity] at hr
  simp only [one_multiplicity] at ht
  have hab : a 0 = b 0 := by
    rcases lt_trichotomy (a 0) (b 0) with h | h | h
    · have hm := Nat.mul_le_mul_right s (show a 0 + 1 ≤ b 0 by omega)
      rw [Nat.add_mul, one_mul, hr, ht] at hm
      omega
    · exact h
    · have hm := Nat.mul_le_mul_right s (show b 0 + 1 ≤ a 0 by omega)
      rw [Nat.add_mul, one_mul, hr, ht] at hm
      omega
  obtain ⟨q, hq⟩ := ho
  omega


end LeftToSolve.Erdos388

namespace LeftToSolve.Erdos388

open Polynomial Finset

private noncomputable def rootProduct {R : Type*} [CommRing R] (r : Multiset R) : R[X] :=
  (r.map fun x => X - C x).prod

private theorem map_rootProduct {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (r : Multiset R) :
    (rootProduct r).map f = rootProduct (r.map f) := by
  simp [rootProduct, Polynomial.map_multiset_prod, Multiset.map_map]

private theorem binary_product (r : Multiset (ZMod 2)) :
    rootProduct r = X ^ r.count 0 * (X - C 1) ^ r.count 1 := by
  induction r using Multiset.induction_on with
  | empty => simp [rootProduct]
  | cons x r ih =>
    have h : x = 0 ∨ x = 1 := (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) x
    have hcons : rootProduct (x ::ₘ r) = (X - C x) * rootProduct r := by
      simp only [rootProduct, Multiset.map_cons, Multiset.prod_cons]
    rw [hcons, ih]
    rcases h with rfl | rfl
    · simp [pow_succ', mul_assoc]
    · simp [pow_succ', mul_left_comm]

private def consecutive (base : ℤ) (n : ℕ) : Multiset ℤ :=
  (range n).val.map fun i : ℕ => base + (i : ℤ)

private theorem rootProduct_consecutive (base : ℤ) (n : ℕ) :
    rootProduct (consecutive base n) = ∏ i ∈ range n, (X - C (base + (i : ℤ))) := by
  rw [rootProduct, consecutive, Multiset.map_map, Finset.prod_eq_multiset_prod]
  rfl

private theorem consecutive_succ (base : ℤ) (n : ℕ) :
    consecutive base (n+1) = (base + (n : ℤ)) ::ₘ consecutive base n := by
  simp [consecutive, range_add_one]

private theorem balanced (base : ℤ) (n : ℕ) :
    let r := (consecutive base n).map (Int.cast : ℤ → ZMod 2)
    r.count 0 ≤ r.count 1 + 1 ∧ r.count 1 ≤ r.count 0 + 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [consecutive]
  | one =>
    rw [consecutive_succ]
    have h : (base : ZMod 2) = 0 ∨ (base : ZMod 2) = 1 :=
      (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) _
    rcases h with h | h <;> simp [consecutive, h]
  | more n ih _ =>
    change _ ∧ _ at ih
    rw [consecutive_succ, consecutive_succ]
    simp only [Multiset.map_cons]
    let x : ZMod 2 := (base + (n : ℤ) : ℤ)
    have hn : ((base + ((n+1 : ℕ) : ℤ) : ℤ) : ZMod 2) = x + 1 := by
      simp only [x, Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_one, add_assoc]
    rw [hn]
    change Multiset.count 0 ((x+1) ::ₘ x ::ₘ _) ≤
      Multiset.count 1 ((x+1) ::ₘ x ::ₘ _) + 1 ∧
      Multiset.count 1 ((x+1) ::ₘ x ::ₘ _) ≤ Multiset.count 0 ((x+1) ::ₘ x ::ₘ _) + 1
    rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) x with h | h
    · simp only [h, zero_add, Multiset.count_cons,
        if_neg (by decide : (0 : ZMod 2) ≠ 1),
        if_neg (by decide : (1 : ZMod 2) ≠ 0)]
      omega
    · simp only [h, show (1 : ZMod 2) + 1 = 0 by decide, Multiset.count_cons,
        if_neg (by decide : (0 : ZMod 2) ≠ 1),
        if_neg (by decide : (1 : ZMod 2) ≠ 0)]
      omega

private theorem next_fibers_diff_constant (P Q : ℤ[X]) (q : ℚ)
    (h : (P.map (Int.castRingHom ℚ)) - Q.map (Int.castRingHom ℚ) = C q) :
    P - Q = C ((P - Q).coeff 0) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    have hn := congrArg (fun p : ℚ[X] => p.coeff (n+1)) h
    simp only [coeff_sub, coeff_map, Int.coe_castRingHom, coeff_C,
      Nat.succ_ne_zero, if_false] at hn ⊢
    exact_mod_cast hn

/-- A block with consecutive integral roots cannot be a product of two or
more constant shifts of a monic polynomial of odd degree greater than one. -/
theorem no_odd_inner (base : ℤ) (s d : ℕ) (hs : 2 ≤ s) (hd : 2 ≤ d) (ho : Odd d)
    (B : ℚ[X]) (hB : B.Monic) (hdeg : B.natDegree = d) (u : ℕ → ℚ) :
    (∏ i ∈ range s, (B - C (u i))) ≠ block base (s*d) := by
  intro h
  let Q i := B - C (u i)
  let P i := rootProduct ((Q i).roots.map Rat.num)
  have hm i : (Q i).Monic := hB.sub_of_left ((degree_C_le : (C (u i) : ℚ[X]).degree ≤ 0).trans_lt
    (natDegree_pos_iff_degree_pos.mp (by omega)))
  have hblock : (block base (s*d)).Monic :=
    monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hsplit : (block base (s*d)).Splits :=
    Splits.prod (fun _ _ => Splits.X_sub_C _)
  have hdiv i (hi : i ∈ range s) : Q i ∣ block base (s*d) :=
    h ▸ dvd_prod_of_mem Q hi
  have splitQ i (hi : i ∈ range s) : (Q i).Splits :=
    hsplit.of_dvd hblock.ne_zero (hdiv i hi)
  have hcast i (hi : i ∈ range s) : (P i).map (Int.castRingHom ℚ) = Q i := by
    rw [show P i = rootProduct ((Q i).roots.map Rat.num) by rfl, map_rootProduct]
    have hr : (((Q i).roots.map Rat.num).map (Int.castRingHom ℚ)) = (Q i).roots := by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id' (Q i).roots]
      apply Multiset.map_congr rfl
      intro x hx
      have hxb := Multiset.mem_of_le (roots.le_of_dvd hblock.ne_zero (hdiv i hi)) hx
      rw [block, roots_prod _ _ hblock.ne_zero] at hxb
      obtain ⟨j, _, hj⟩ := Multiset.mem_bind.mp hxb
      rw [roots_X_sub_C, Multiset.mem_singleton] at hj
      have hxi : x = ((base + (j : ℤ) : ℤ) : ℚ) := by
        push_cast
        exact hj
      change (x.num : ℚ) = x
      rw [hxi, Rat.num_intCast]
    rw [hr, rootProduct, ← (splitQ i hi).eq_prod_roots_of_monic (hm i)]
  have hint : (∏ i ∈ range s, P i) = rootProduct (consecutive base (s*d)) := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Rat.intCast_injective
    rw [Polynomial.map_prod, rootProduct_consecutive, Polynomial.map_prod]
    rw [show (∏ i ∈ range s, (P i).map (Int.castRingHom ℚ)) = ∏ i ∈ range s, Q i from
      prod_congr rfl hcast, h, block]
    refine prod_congr rfl fun _ _ => ?_
    simp
  let mod2 := Int.castRingHom (ZMod 2)
  let r i := ((Q i).roots.map Rat.num).map mod2
  let blockRoots := (consecutive base (s*d)).map mod2
  let a i := (r i).count 0
  let b i := (r i).count 1
  apply no_balanced_binary_fibers s d (blockRoots.count 0) (blockRoots.count 1) hs hd ho
    (balanced base (s*d)).1 (balanced base (s*d)).2 a b
  · intro i hi
    have hab : ∀ r : Multiset (ZMod 2), r.count 0 + r.count 1 = r.card := by
      intro r
      induction r using Multiset.induction_on with
      | empty => simp
      | cons x r ih =>
        rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) x with rfl | rfl <;>
          simp [show (0 : ZMod 2) ≠ 1 by decide,
            show (1 : ZMod 2) ≠ 0 by decide] <;> omega
    change (r i).count 0 + (r i).count 1 = d
    rw [hab, show (r i).card = (Q i).roots.card by simp [r],
      ← (splitQ i hi).natDegree_eq_card_roots, show (Q i).natDegree = d by
        simp [Q, natDegree_sub_C, hdeg]]
  · intro i hi
    have hi0 : 0 ∈ range s := mem_range.mpr (by omega)
    have hdiff : (P i - P 0).map (Int.castRingHom ℚ) = C (u 0 - u i) := by
      rw [Polynomial.map_sub, hcast i hi, hcast 0 hi0]
      simp [Q, map_sub]
    have hg := congrArg (Polynomial.map mod2)
      (next_fibers_diff_constant (P i) (P 0) (u 0 - u i)
        (by rwa [Polynomial.map_sub] at hdiff))
    refine ⟨mod2 ((P i - P 0).coeff 0), ?_⟩
    rw [Polynomial.map_sub, map_C, show (P i).map mod2 = rootProduct (r i) from
      map_rootProduct _ _, show (P 0).map mod2 = rootProduct (r 0) from map_rootProduct _ _,
      binary_product, binary_product] at hg
    exact hg
  · have hm2 := congrArg (Polynomial.map mod2) hint
    rw [Polynomial.map_prod, map_rootProduct, binary_product] at hm2
    have hleft : ∀ i, (P i).map mod2 = X ^ a i * (X - C 1) ^ b i := by
      intro i
      rw [show (P i).map mod2 = rootProduct (r i) from map_rootProduct _ _, binary_product]
    simp_rw [hleft] at hm2
    exact hm2


end LeftToSolve.Erdos388

namespace OMA.R_Erdos388_erdos_388_R1_H1_R2_H2_R1

open Finset Polynomial
open LeftToSolve.Erdos388

/-- Infinite separated solutions force the shorter length to divide twice the longer length. -/
def H1 : Prop :=
  ∀ k l : ℕ, 3 < l → l < k → ¬ l ∣ k →
    {p : ℕ × ℕ | p.1 + k ≤ p.2 ∧
      ∏ i ∈ Icc 1 k, (p.1 + i) = ∏ j ∈ Icc 1 l, (p.2 + j)}.Infinite →
    l ∣ 2 * k

/-- The exceptional half-integral length ratio forces a monic constant-shift
factorization of the longer block polynomial. -/
def H2 : Prop :=
  ∀ s d : ℕ, 2 ≤ s → 3 ≤ d → Odd d →
    {p : ℕ × ℕ | p.1 + s * d ≤ p.2 ∧
      ∏ i ∈ Icc 1 (s * d), (p.1 + i) =
        ∏ j ∈ Icc 1 (2 * s), (p.2 + j)}.Infinite →
    ∃ (B : ℚ[X]) (u : ℕ → ℚ), B.Monic ∧ B.natDegree = d ∧
      (∏ i ∈ range s, (B - C (u i))) =
        ∏ i ∈ range (s * d), (X - C (((-(s * d : ℕ) : ℤ) : ℚ) + (i : ℚ)))

-- The comparison lemma is from the R1.H2.R2 reduction by @betaww.
private theorem lower_longer {m k x l : ℕ} (hk : 0 < k) (sep : m+k ≤ x)
    (eqn : (∏ i ∈ Finset.Icc 1 k, (m+i)) = ∏ j ∈ Finset.Icc 1 l, (x+j)) : l < k := by
  by_contra! h
  have lt : (∏ i ∈ Finset.Icc 1 k, (m+i)) < ∏ i ∈ Finset.Icc 1 k, (x+i) := by
    apply Finset.prod_lt_prod_of_nonempty
    · intro i hi; have := (Finset.mem_Icc.mp hi).1; omega
    · intro i _; omega
    · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
  have le : (∏ i ∈ Finset.Icc 1 k, (x+i)) ≤ ∏ i ∈ Finset.Icc 1 l, (x+i) := by
    apply Finset.prod_le_prod_of_subset_of_one_le' (Finset.Icc_subset_Icc le_rfl h)
    intro i hi _; have := (Finset.mem_Icc.mp hi).1; omega
  omega

theorem main : H1 → H2 → OMA.R_Erdos388_erdos_388_R1_H1_R2.H2 := by
  intro hdegree hfactor k l hk hl hnd
  by_contra hinfinite
  have hi : {p : ℕ × ℕ | p.1 + k ≤ p.2 ∧
      ∏ i ∈ Icc 1 k, (p.1 + i) = ∏ j ∈ Icc 1 l, (p.2 + j)}.Infinite := hinfinite
  obtain ⟨p, hp⟩ := hi.nonempty
  have hlk : l < k := lower_longer (by omega) hp.1 hp.2
  have hdiv := hdegree k l hl hlk hnd hi
  have hEven : Even l := by
    by_contra he
    have hn : ¬ 2 ∣ l := fun h => he (even_iff_two_dvd.mpr h)
    have hc : l.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hn).symm
    exact hnd (hc.dvd_of_dvd_mul_left hdiv)
  obtain ⟨s, hs⟩ := hEven
  have hls : l = 2 * s := by omega
  obtain ⟨d, hd⟩ := hdiv
  have hks : k = s * d := by
    rw [hls, Nat.mul_assoc] at hd
    omega
  have hOdd : Odd d := by
    by_contra he
    obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp he
    apply hnd
    refine ⟨t, ?_⟩
    rw [hks, hls, ht, ← two_mul]
    ac_rfl
  have hs2 : 2 ≤ s := by omega
  have hd3 : 3 ≤ d := by
    by_contra! hn
    obtain ⟨t, ht⟩ := hOdd
    have hd1 : d = 1 := by omega
    rw [hks, hd1, mul_one] at hlk
    omega
  rw [hks, hls] at hi
  obtain ⟨B, u, hm, hB, hf⟩ := hfactor s d hs2 hd3 hOdd hi
  exact no_odd_inner (-(s * d : ℕ) : ℤ) s d hs2 (by omega) hOdd B hm hB u hf

end OMA.R_Erdos388_erdos_388_R1_H1_R2_H2_R1
