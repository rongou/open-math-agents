import OMAStatements.S_mo_364660
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.LinearCombination

/-!
# Sparse words of nonzero coordinate sum in cyclic codes of prime length

For primes p and q, the word is represented by its polynomial of degree less
than p. The proof first constructs a word in characteristic three if the
multiplicative order of three is smaller than p - 1. In the remaining case,
a product of Gaussian periods selects a suitable prime characteristic from
the prime divisors of an integer. The order-four boundary uses a reciprocal
quartic multiplied by X + 1. The last section proves the sharp cutoff of seven.

Problem and author's clarification: https://mathoverflow.net/questions/364660/
-/

section

namespace SparseWords

def Witness (p q : ℕ) : Prop :=
  ∃ f c : Polynomial (ZMod q),
    Irreducible f ∧ f ∣ Polynomial.cyclotomic p (ZMod q) ∧
    f ∣ c ∧ c.natDegree < p ∧ c.eval 1 ≠ 0 ∧
    c.support.card ≤ orderOf (q : ZMod p)

end SparseWords

end

section

namespace SparseWords

open Polynomial

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable {K : Type*} [Field K] [Algebra (ZMod q) K] {z : K}

lemma primeCast_ne_zero (hpq : p ≠ q) : (p : ZMod q) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => hpq ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp h).symm

lemma aeval_cyclotomic (hpq : p ≠ q) (hz : IsPrimitiveRoot z p) :
    aeval z (cyclotomic p (ZMod q)) = 0 := by
  have : NeZero (p : ZMod q) := ⟨primeCast_ne_zero hpq⟩
  have : NeZero (p : K) := by
    simpa using! NeZero.of_injective (algebraMap (ZMod q) K).injective (a := (p : ZMod q))
  rw [← eval_map_algebraMap, map_cyclotomic, ← IsRoot.def, isRoot_cyclotomic_iff]
  exact hz

lemma exists_primitiveRoot_splittingField (hpq : p ≠ q) :
    ∃ z : (cyclotomic p (ZMod q)).SplittingField, IsPrimitiveRoot z p := by
  let K := (cyclotomic p (ZMod q)).SplittingField
  have : NeZero (p : ZMod q) := ⟨primeCast_ne_zero hpq⟩
  have : NeZero (p : K) := by
    simpa using! NeZero.of_injective (algebraMap (ZMod q) K).injective (a := (p : ZMod q))
  have hs : (cyclotomic p K).Splits := by
    rw [← map_cyclotomic p (algebraMap (ZMod q) K)]
    exact SplittingField.splits _
  obtain ⟨z, hz⟩ := hs.exists_eval_eq_zero (degree_cyclotomic_pos p K hp.out.pos).ne'
  exact ⟨z, isRoot_cyclotomic_iff.mp hz⟩

lemma integral_primitiveRoot (hpq : p ≠ q) (hz : IsPrimitiveRoot z p) : IsIntegral (ZMod q) z :=
  ⟨cyclotomic p (ZMod q), cyclotomic.monic p _, aeval_cyclotomic hpq hz⟩

lemma minpoly_dvd_cyclotomic (hpq : p ≠ q) (hz : IsPrimitiveRoot z p) :
    minpoly (ZMod q) z ∣ cyclotomic p (ZMod q) :=
  minpoly.dvd (ZMod q) z (aeval_cyclotomic hpq hz)

lemma natDegree_minpoly (hpq : p ≠ q) (hz : IsPrimitiveRoot z p) :
    (minpoly (ZMod q) z).natDegree = orderOf (q : ZMod p) := by
  have hc : q.Coprime p := (Nat.coprime_primes hq.out hp.out).mpr hpq.symm
  have H := natDegree_of_dvd_cyclotomic_of_irreducible (f := 1) (p := q)
    (by simp : Fintype.card (ZMod q) = q ^ 1) hc (minpoly_dvd_cyclotomic hpq hz)
    (minpoly.irreducible (integral_primitiveRoot hpq hz))
  simpa only [← orderOf_units, ZMod.coe_unitOfCoprime, pow_one] using H

lemma minpoly_eval_one_ne_zero (hpq : p ≠ q) (hz : IsPrimitiveRoot z p) :
    (minpoly (ZMod q) z).eval 1 ≠ 0 := by
  intro he
  obtain ⟨g,hg⟩ := minpoly_dvd_cyclotomic hpq hz
  have h := congrArg (eval 1) hg
  simp only [eval_one_cyclotomic_prime, eval_mul, he, zero_mul] at h
  exact primeCast_ne_zero hpq h

lemma witness_of_primitiveRoot (hpq : p ≠ q) (hz : IsPrimitiveRoot z p)
    (c : (ZMod q)[X]) (hcz : aeval z c = 0) (hdeg : c.natDegree < p)
    (hone : c.eval 1 ≠ 0) (hwt : c.support.card ≤ orderOf (q : ZMod p)) :
    Witness p q :=
  ⟨_, c, minpoly.irreducible (integral_primitiveRoot hpq hz), minpoly_dvd_cyclotomic hpq hz,
    minpoly.dvd (ZMod q) z hcz, hdeg, hone, hwt⟩

lemma cyclotomic_irreducible (hpq : p ≠ q) (hd : orderOf (q : ZMod p) = p - 1) :
    Irreducible (cyclotomic p (ZMod q)) := by
  have hn : ¬q ∣ p := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp h).symm
  apply ZMod.irreducible_of_dvd_cyclotomic_of_natDegree hn (dvd_refl _)
  simpa only [← orderOf_units, ZMod.coe_unitOfCoprime, natDegree_cyclotomic, Nat.totient_prime hp.out] using hd.symm

lemma cyclotomic_dvd_of_aeval_zero (hpq : p ≠ q) (hz : IsPrimitiveRoot z p)
    (hd : orderOf (q : ZMod p) = p - 1) {c : (ZMod q)[X]} (hc : aeval z c = 0) :
    cyclotomic p (ZMod q) ∣ c := by
  have : NeZero (p : ZMod q) := ⟨primeCast_ne_zero hpq⟩
  rw [hz.minpoly_eq_cyclotomic_of_irreducible (cyclotomic_irreducible hpq hd)]
  exact minpoly.dvd (ZMod q) z hc

lemma map_minpoly_eq_prod (hpq : p ≠ q) (hz : IsPrimitiveRoot z p) :
    (minpoly (ZMod q) z).map (algebraMap (ZMod q) K) =
      ∏ i ∈ Finset.range (orderOf (q : ZMod p)), (X - C (z ^ (q ^ i))) := by
  classical
  have hm := minpoly.monic (integral_primitiveRoot hpq hz)
  have hfinite := isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp.out.pos, hz.pow_eq_one⟩
  apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _) (hm.map _)
  · apply Finset.prod_dvd_of_coprime
    · intro i hi j hj hij
      apply pairwise_coprime_X_sub_C (Function.injective_id)
      intro he
      apply hij
      apply pow_injOn_Iio_orderOf (x := (q : ZMod p)) (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
      have H := hfinite.pow_eq_pow_iff_modEq.mp he
      rw [← hz.eq_orderOf, ← ZMod.natCast_eq_natCast_iff] at H
      simpa using H
    · intro i hi
      apply dvd_iff_isRoot.mpr
      rw [IsRoot.def, eval_map_algebraMap]
      induction i with
      | zero => simp
      | succ i IH =>
        have h := congrArg (FiniteField.frobeniusAlgHom (ZMod q) K) (IH (by
          apply Finset.mem_range.mpr
          exact Nat.lt_of_succ_lt (Finset.mem_range.mp hi)))
        rw [← aeval_algHom_apply, map_zero] at h
        simpa only [FiniteField.coe_frobeniusAlgHom, ZMod.card, pow_succ, pow_mul] using h
  · rw [natDegree_finsetProd_X_sub_C_eq_card _ (fun i => z ^ (q ^ i)),
        Finset.card_range, hm.natDegree_map, natDegree_minpoly hpq hz]

end SparseWords

end

section

open Polynomial
open scoped BigOperators Polynomial

namespace SparseWords

private noncomputable def linearFactors {K : Type*} [Field K] (a : ℕ → K) (n : ℕ) : K[X] :=
  ∏ i ∈ Finset.range n, (X - C (a i))

private theorem linearFactors_succ {K : Type*} [Field K] (a : ℕ → K) (n : ℕ) :
    linearFactors a (n+1) = linearFactors a n * X - linearFactors a n * C (a n) := by
  simp [linearFactors, Finset.prod_range_succ, mul_sub]

private theorem linearFactors_coeff_top {K : Type*} [Field K] (a : ℕ → K) (n : ℕ) :
    (linearFactors a n).coeff n = 1 := by
  have h := monic_prod_X_sub_C a (Finset.range n)
  have hd : (linearFactors a n).natDegree = n := by
    simp [linearFactors]
  nth_rw 2 [← hd]
  rw [coeff_natDegree]
  exact h

private theorem linearFactors_coeff_first {K : Type*} [Field K] (a : ℕ → K) (n : ℕ) :
    (linearFactors a (n+1)).coeff n = -(∑ i ∈ Finset.range (n+1), a i) := by
  induction n with
  | zero => simp [linearFactors]
  | succ n ih =>
    rw [linearFactors_succ a (n+1), coeff_sub, coeff_mul_X, coeff_mul_C,
      linearFactors_coeff_top, ih, Finset.sum_range_succ _ (n+1)]
    ring

private theorem linearFactors_coeff_second {K : Type*} [Field K] (a : ℕ → K) (n : ℕ) :
    2 * (linearFactors a (n+2)).coeff n =
      (∑ i ∈ Finset.range (n+2), a i)^2 - ∑ i ∈ Finset.range (n+2), (a i)^2 := by
  induction n with
  | zero =>
    simp [linearFactors, Finset.prod_range_succ, Finset.sum_range_succ]
    ring
  | succ n ih =>
    rw [show n+1+2 = (n+2)+1 by omega, linearFactors_succ, coeff_sub,
      coeff_mul_X, coeff_mul_C, linearFactors_coeff_first a (n+1),
      Finset.sum_range_succ _ (n+2), Finset.sum_range_succ _ (n+2)]
    linear_combination ih

private theorem not_all_trace_neg_one {K : Type*} [Field K] {p d : ℕ}
    [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hd : d < p-1)
    {z₀ : K} (h₀ : IsPrimitiveRoot z₀ p) :
    ¬ ∀ z : K, IsPrimitiveRoot z p → (∑ i ∈ Finset.range d, z ^ (3^i)) = -1 := by
  classical
  intro hall
  let e (i : ℕ) := 3^i % p
  let A : K[X] := 1 + ∑ i ∈ Finset.range d, X ^ (e i)
  have hepos (i : ℕ) : e i ≠ 0 := by
    intro h
    have hdvd := hp.out.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h)
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega : 3 < p)) hdvd
  have hA0 : A.coeff 0 = 1 := by
    simp [A, finsetSum_coeff, coeff_X_pow, fun i ↦ Ne.symm (hepos i)]
  have hA : A ≠ 0 := fun hh ↦ by simp [hh] at hA0
  have hdiv : cyclotomic p K ∣ A := by
    rw [cyclotomic_eq_prod_X_sub_primitiveRoots h₀]
    apply (Multiset.prod_X_sub_C_dvd_iff_le_roots hA (primitiveRoots p K).val).2
    apply Finset.val_le_iff_val_subset.2
    intro z hz
    have hz' := (mem_primitiveRoots hp.out.pos).mp hz
    apply (mem_roots hA).2
    have hexp (i : ℕ) : z ^ e i = z ^ (3^i) := by
      simpa [e, ← hz'.eq_orderOf] using pow_mod_orderOf z (3^i)
    simp [IsRoot, A, eval_finsetSum, hexp, hall z hz']
  have hdeg : A.natDegree ≤ p-1 := by
    apply (natDegree_add_le _ _).trans
    apply max_le (by simp)
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have := Nat.mod_lt (3^i) hp.out.pos
    simpa [e] using (show 3^i % p ≤ p-1 by omega)
  have heq := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
    (cyclotomic.monic p K) hdiv (by simpa [natDegree_cyclotomic, Nat.totient_prime hp.out] using hdeg)
  have hcard : (insert 0 ((Finset.range d).image e)).card < (Finset.range p).card := by
    have h₁ := Finset.card_insert_le 0 ((Finset.range d).image e)
    have h₂ := Finset.card_image_le (s := Finset.range d) (f := e)
    simp only [Finset.card_range] at *
    omega
  obtain ⟨j, hj, hmiss⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hj₀ : j ≠ 0 := by intro hh; exact hmiss (by simp [hh])
  have hje (i : ℕ) (hi : i ∈ Finset.range d) : j ≠ e i := by
    intro hh
    exact hmiss (Finset.mem_insert_of_mem <| Finset.mem_image.mpr ⟨i, hi, hh.symm⟩)
  have hAj : A.coeff j = 0 := by
    simp only [A, coeff_add, coeff_one, if_neg hj₀, zero_add, finsetSum_coeff, coeff_X_pow]
    exact Finset.sum_eq_zero fun i hi ↦ if_neg (hje i hi)
  have hcoeff := congrArg (fun f : K[X] ↦ f.coeff j) heq
  simp [cyclotomic_prime, coeff_C_mul, finsetSum_coeff, coeff_X_pow, hj, hAj] at hcoeff
  exact hA (leadingCoeff_eq_zero.mp hcoeff.symm)

private theorem support_card_le_of_missing {K : Type*} [Field K] (f : K[X]) {j : ℕ}
    (hj : j ≤ f.natDegree) (hz : f.coeff j = 0) : f.support.card ≤ f.natDegree := by
  classical
  have hsub : f.support ⊆ (Finset.range (f.natDegree+1)).erase j := by
    intro i hi
    exact Finset.mem_erase.mpr ⟨fun he ↦ (mem_support_iff.mp hi) (he ▸ hz),
      Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_mem_supp _ hi))⟩
  have hh := Finset.card_le_card hsub
  simpa [Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))] using hh

private theorem ternaryWitness_from_root {p : ℕ} [hp : Fact p.Prime]
    (hp7 : 7 ≤ p) (ho : orderOf (3 : ZMod p) < p-1)
    {K : Type*} [Field K] [Algebra (ZMod 3) K] {z₀ : K} (h₀ : IsPrimitiveRoot z₀ p) :
    Witness p 3 := by
  classical
  let d := orderOf (3 : ZMod p)
  have hp3 : p ≠ 3 := by omega
  have hdpos : 0 < d := by
    change 0 < orderOf ((3 : ℕ) : ZMod p)
    rw [← natDegree_minpoly (q := 3) hp3 h₀]
    exact minpoly.natDegree_pos (integral_primitiveRoot hp3 h₀)
  have hdne : d ≠ 1 := by
    intro hh
    obtain hh := congrArg ZMod.val (orderOf_eq_one_iff.mp hh)
    have hv := ZMod.val_natCast_of_lt (n := p) (a := 3) (by omega)
    norm_num [ZMod.val_one] at hh hv
    omega
  obtain ⟨n, hn⟩ : ∃ n : ℕ, d = n+2 := ⟨d-2, by omega⟩
  let T (z : K) := ∑ i ∈ Finset.range d, z ^ (3^i)
  by_contra hfail
  have coeffNZ (z : K) (hz : IsPrimitiveRoot z p) (j : ℕ) (hj : j ≤ d) :
      (minpoly (ZMod 3) z).coeff j ≠ 0 := by
    intro hh
    have he : (minpoly (ZMod 3) z).natDegree = d := natDegree_minpoly hp3 hz
    apply hfail
    exact witness_of_primitiveRoot hp3 hz _ (minpoly.aeval _ _)
      (he.trans_lt (by dsimp [d]; omega)) (minpoly_eval_one_ne_zero hp3 hz)
      ((support_card_le_of_missing _ (he.symm ▸ hj) hh).trans he.le)
  have first (z : K) (hz : IsPrimitiveRoot z p) :
      algebraMap (ZMod 3) K ((minpoly (ZMod 3) z).coeff (n+1)) = -T z := by
    rw [← coeff_map, map_minpoly_eq_prod hp3 hz]
    change (linearFactors (fun i ↦ z ^ (3^i)) d).coeff (n+1) = -(∑ i ∈ Finset.range d, z ^ (3^i))
    rw [hn]
    exact linearFactors_coeff_first _ (n+1)
  have second (z : K) (hz : IsPrimitiveRoot z p) :
      2 * algebraMap (ZMod 3) K ((minpoly (ZMod 3) z).coeff n) = (T z)^2 - T (z^2) := by
    rw [← coeff_map, map_minpoly_eq_prod hp3 hz]
    change 2 * (linearFactors (fun i ↦ z ^ (3^i)) d).coeff n =
      (∑ i ∈ Finset.range d, z ^ (3^i))^2 - ∑ i ∈ Finset.range d, (z^2)^(3^i)
    rw [hn]
    have hpow (i : ℕ) : (z^2)^(3^i) = (z^(3^i))^2 := by rw [← pow_mul, Nat.mul_comm 2, pow_mul]
    simp only [hpow]
    exact linearFactors_coeff_second (fun i ↦ z^(3^i)) n
  have either (z : K) (hz : IsPrimitiveRoot z p) : T z = 1 ∨ T z = -1 := by
    have hcoeff := coeffNZ z hz (n+1) (by omega)
    have hfirst := first z hz
    generalize (minpoly (ZMod 3) z).coeff (n+1) = a at hcoeff hfirst
    have hcases := (show ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = -1 by decide) a
    rcases hcases with h | h | h
    · exact (hcoeff h).elim
    · right; simpa [h] using (congrArg Neg.neg hfirst).symm
    · left; simpa [h] using hfirst.symm
  have htwo : (2 : K) ≠ 0 := by
    have h : algebraMap (ZMod 3) K (2 : ZMod 3) ≠ 0 := (_root_.map_ne_zero _).mpr (by decide)
    simpa only [map_ofNat] using h
  have hodd := hp.out.eq_two_or_odd.resolve_left (by omega)
  have hforall : ∀ z : K, IsPrimitiveRoot z p → T z = -1 := by
    intro z hz
    let m := (p+1)/2
    have hmul : m*2 = p+1 := by dsimp [m]; omega
    have hcop : m.Coprime p := (hp.out.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by dsimp [m]; omega) (by dsimp [m]; omega))).symm
    let y := z^m
    have hy : IsPrimitiveRoot y p := hz.pow_of_coprime _ hcop
    have hy2 : y^2 = z := by rw [show y = z^m by rfl, ← pow_mul, hmul, pow_succ, hz.pow_eq_one, one_mul]
    have hyT : (T y)^2 = 1 := by rcases either y hy with h | h <;> simp [h]
    have hnon := mul_ne_zero htwo ((_root_.map_ne_zero (algebraMap (ZMod 3) K)).mpr (coeffNZ y hy n (by omega)))
    have hsecond := second y hy
    rcases either z hz with ht | ht
    · rw [hyT, hy2, ht, sub_self] at hsecond
      exact (hnon (by simpa using hsecond)).elim
    · exact ht
  exact not_all_trace_neg_one hp7 ho h₀ hforall

theorem ternaryWitness {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p)
    (ho : orderOf (3 : ZMod p) < p - 1) : Witness p 3 := by
  obtain ⟨z, hz⟩ := exists_primitiveRoot_splittingField (q := 3) (by omega : p ≠ 3)
  exact ternaryWitness_from_root hp7 ho hz

end SparseWords

end

section

namespace SparseWords

theorem three_ne_zero {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) : (3 : ZMod p) ≠ 0 := by
  have h := (ZMod.natCast_eq_zero_iff 3 p)
  intro hzero
  have hdiv : p ∣ 3 := h.mp hzero
  have := Nat.le_of_dvd (by decide : 0 < 3) hdiv
  omega

theorem period_subgroup {p h : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (hh : 0 < h)
    (hd : h ∣ p - 1) (ho : orderOf (3 : ZMod p) = p - 1) :
    ∃ H : Subgroup (ZMod p)ˣ, Nat.card H = h ∧
      orderOf ((3 : ZMod p) ^ Nat.card ((ZMod p)ˣ ⧸ H)) = h := by
  classical
  let a : (ZMod p)ˣ := Units.mk0 3 (three_ne_zero hp)
  have ha : orderOf a = p - 1 := by
    rw [← orderOf_units]
    exact ho
  let n := (p - 1) / h
  let H := Subgroup.zpowers (a ^ n)
  have ha0 : orderOf a ≠ 0 := by omega
  have hcard : Nat.card H = h := by
    rw [Nat.card_eq_fintype_card, Fintype.card_zpowers]
    simpa only [n, ← ha] using orderOf_pow_orderOf_div ha0 (ha.symm ▸ hd)
  refine ⟨H, hcard, ?_⟩
  have hidx : Nat.card ((ZMod p)ˣ ⧸ H) = n := by
    have eq := Subgroup.card_eq_card_quotient_mul_card_subgroup H
    rw [hcard] at eq
    rw [Nat.card_eq_fintype_card, ZMod.card_units] at eq
    calc
      _ = (Nat.card ((ZMod p)ˣ ⧸ H) * h) / h := (Nat.mul_div_cancel _ hh).symm
      _ = _ := by rw [← eq]
  rw [hidx]
  have h3 : orderOf (3 : ZMod p) ≠ 0 := by omega
  simpa only [n, ← ho] using orderOf_pow_orderOf_div h3 (ho.symm ▸ hd)

end SparseWords

end

section

namespace SparseWords

theorem three_or_four_dvd {p : ℕ} [hp' : Fact p.Prime] (hp : 7 ≤ p)
    (ho : orderOf (3 : ZMod p) = p - 1) : 3 ∣ p-1 ∨ 4 ∣ p-1 := by
  by_cases h3 : 3 ∣ p - 1
  · exact Or.inl h3
  right
  by_contra h4
  have hp2 := hp'.out.odd_of_ne_two (by omega)
  have hn3 : ¬ 3 ∣ p := fun hd => (by omega : 3 ≠ p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp'.out).mp hd)
  have hmod3 : p % 3 = 2 := by omega
  have hmod4 : p % 4 = 3 := by obtain ⟨k,h⟩ := hp2; omega
  have hcast : (p : ZMod 3) = 2 := by
    have hl : (p : ZMod 3).val = 2 := by simpa [ZMod.val_natCast] using hmod3
    apply ZMod.val_injective
    exact hl
  have nonsq : ¬ IsSquare (p : ZMod 3) := by
    rw [hcast]
    rintro ⟨a, ha⟩
    fin_cases a <;> contradiction
  have sq3 := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := p) (q := 3)
    hmod4 (by decide) (by omega)).mpr nonsq
  obtain ⟨y, hy⟩ := sq3
  norm_num only [Nat.cast_ofNat] at hy
  have hy0 : y ≠ 0 := by
    intro h; rw [h, zero_mul] at hy; exact three_ne_zero hp hy
  have heven : 2 * ((p-1)/2) = p-1 := by obtain ⟨k,h⟩ := hp2; omega
  have hpow : (3 : ZMod p) ^ ((p-1)/2) = 1 := by
    rw [hy, ← pow_two, ← pow_mul, heven, ZMod.pow_card_sub_one_eq_one hy0]
  have hd := orderOf_dvd_of_pow_eq_one hpow
  rw [ho] at hd
  have := Nat.le_of_dvd (show 0 < (p-1)/2 by omega) hd
  omega

end SparseWords

end

section

namespace SparseWords
namespace Period

open scoped BigOperators
noncomputable section
local instance subFintype (H : Subgroup (ZMod p)ˣ) [Fact p.Prime] : Fintype H := Fintype.ofFinite _
local instance quotFintype (H : Subgroup (ZMod p)ˣ) [Fact p.Prime] : Fintype ((ZMod p)ˣ ⧸ H) := Fintype.ofFinite _
variable {p : ℕ} [Fact p.Prime]

private abbrev Basis (p : ℕ) := AddMonoidAlgebra ℤ (ZMod p)
private noncomputable def block (H : Subgroup (ZMod p)ˣ) (b : ℤ) (a : (ZMod p)ˣ) :
    Basis p := (∑ h : H, AddMonoidAlgebra.single (↑(a * h.1) : ZMod p) (1 : ℤ)) - (b : Basis p)

private noncomputable def mulAdd (a : (ZMod p)ˣ) : ZMod p ≃+ ZMod p where
  toFun x := (a : ZMod p) * x
  invFun x := (↑(a⁻¹) : ZMod p) * x
  left_inv x := by dsimp only; rw [← mul_assoc, ← Units.val_mul]; simp only [inv_mul_cancel, Units.val_one, one_mul]
  right_inv x := by dsimp only; rw [← mul_assoc, ← Units.val_mul]; simp only [mul_inv_cancel, Units.val_one, one_mul]
  map_add' x y := mul_add _ _ _

private theorem move_block (H : Subgroup (ZMod p)ˣ) (b : ℤ) (a r : (ZMod p)ˣ) :
    AddMonoidAlgebra.domCongr ℤ ℤ (mulAdd a) (block H b r) = block H b (a*r) := by
  classical
  simp only [block, map_sub, map_sum, map_intCast, AddMonoidAlgebra.domCongr_single]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change AddMonoidAlgebra.single ((a : ZMod p) * ↑(r * ↑j)) 1 = _
  rw [← Units.val_mul, ← mul_assoc]

private theorem block_eq_of_coset (H : Subgroup (ZMod p)ˣ) (b : ℤ) {a r : (ZMod p)ˣ}
    (eq : (a : (ZMod p)ˣ ⧸ H) = r) : block H b a = block H b r := by
  classical
  let j : H := ⟨a⁻¹ * r, QuotientGroup.eq.mp eq⟩
  unfold block
  congr 1
  symm
  exact Fintype.sum_equiv (Equiv.mulLeft j) _ _ (fun i => by
    simp [Equiv.mulLeft, j, ← mul_assoc])

private noncomputable def prodBlocks (H : Subgroup (ZMod p)ˣ) (b : ℤ) : Basis p :=
  ∏ x : (ZMod p)ˣ ⧸ H, block H b x.out

private theorem invariant (H : Subgroup (ZMod p)ˣ) (b : ℤ) (a : (ZMod p)ˣ) :
    AddMonoidAlgebra.domCongr ℤ ℤ (mulAdd a) (prodBlocks H b) = prodBlocks H b := by
  classical
  simp only [prodBlocks, map_prod, move_block]
  apply Fintype.prod_equiv (Equiv.mulLeft (a : (ZMod p)ˣ ⧸ H)) _ _
  intro x
  apply block_eq_of_coset
  change ((a * x.out : (ZMod p)ˣ) : (ZMod p)ˣ ⧸ H) = ((Quotient.out ((a : (ZMod p)ˣ ⧸ H) * x) : (ZMod p)ˣ) : (ZMod p)ˣ ⧸ H)
  rw [QuotientGroup.mk_mul]
  exact (congrArg (fun y => (a : (ZMod p)ˣ ⧸ H) * y) (Quotient.out_eq x)).trans (Quotient.out_eq _).symm

private theorem coeff_nonzero (H : Subgroup (ZMod p)ˣ) (b : ℤ) {x : ZMod p} (hx : x ≠ 0) :
    (prodBlocks H b).coeff x = (prodBlocks H b).coeff 1 := by
  let a : (ZMod p)ˣ := Units.mk0 x hx
  have ha := congrArg (fun g : Basis p => g.coeff x) (invariant H b a)
  change ((AddMonoidAlgebra.domCongr ℤ ℤ (mulAdd a)) (prodBlocks H b)).coeff x = _ at ha
  rw [AddMonoidAlgebra.coeff_domCongr] at ha
  have hax : (mulAdd a).symm x = 1 := by
    apply (mulAdd a).injective
    rw [AddEquiv.apply_symm_apply]
    change x = (x : ZMod p) * 1
    rw [mul_one]
  rwa [hax, eq_comm] at ha

private theorem prodBlocks_eq (H : Subgroup (ZMod p)ˣ) (b : ℤ) :
    let G := prodBlocks H b
    G = AddMonoidAlgebra.single 0 (G.coeff 0 - G.coeff 1) +
      ∑ x : ZMod p, AddMonoidAlgebra.single x (G.coeff 1) := by
  classical
  dsimp only
  apply AddMonoidAlgebra.ext
  ext x
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  by_cases hx : x = 0
  · subst x
    simp
  · rw [if_neg (Ne.symm hx), zero_add]
    exact coeff_nonzero H b hx

private def rootChar {F : Type*} [Field F] (ζ : F) (hz : ζ ^ p = 1) :
    Multiplicative (ZMod p) →* F where
  toFun a := ζ ^ (Multiplicative.toAdd a).val
  map_one' := by change ζ ^ (0 : ZMod p).val = 1; simp
  map_mul' a b := by
    change ζ ^ (a.toAdd+b.toAdd).val = ζ ^ a.toAdd.val * ζ ^ b.toAdd.val
    rw [ZMod.val_add, ← pow_add]
    exact (pow_eq_pow_mod _ hz).symm

private theorem sum_powers {F : Type*} [Field F] {ζ : F} (hz : IsPrimitiveRoot ζ p) :
    ∑ a : ZMod p, ζ ^ a.val = 0 := by
  rw [← hz.geom_sum_eq_zero (Fact.out : p.Prime).one_lt, Finset.sum_range]
  apply Fintype.sum_equiv (ZMod.finEquiv p).symm.toEquiv
  intro a
  cases p with
  | zero => exact False.elim (Nat.not_prime_zero Fact.out)
  | succ n => rfl

private theorem eval_eq (H : Subgroup (ZMod p)ˣ) (b : ℤ) {F : Type*} [Field F]
    (ζ : F) (hz : ζ ^ p = 1) :
    let φ := (AddMonoidAlgebra.lift ℤ F (ZMod p)) (rootChar ζ hz)
    φ (prodBlocks H b) =
      (((prodBlocks H b).coeff 0 - (prodBlocks H b).coeff 1 : ℤ) : F) +
      ((prodBlocks H b).coeff 1 : F) * ∑ x : ZMod p, ζ ^ x.val := by
  dsimp only
  conv_lhs => rw [prodBlocks_eq H b]
  simp only [map_add, map_sum, AddMonoidAlgebra.lift_single, zsmul_eq_mul]
  change _ * ζ ^ (0 : ZMod p).val + (∑ x : ZMod p, _ * ζ ^ x.val) = _
  rw [← Finset.mul_sum]
  simp

private theorem eval_block (H : Subgroup (ZMod p)ˣ) (b : ℤ) (a : (ZMod p)ˣ)
    {F : Type*} [Field F] (ζ : F) (hz : ζ ^ p = 1) :
    ((AddMonoidAlgebra.lift ℤ F (ZMod p)) (rootChar ζ hz)) (block H b a) =
        (∑ j : H, (ζ ^ (a : ZMod p).val) ^ ((j.1 : ZMod p).val)) - (b:F) := by
  simp only [block, map_sub, map_sum, map_intCast, AddMonoidAlgebra.lift_single,
    one_zsmul, Units.val_mul, rootChar, MonoidHom.coe_mk, OneHom.coe_mk,
    ← pow_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change ζ ^ ((a : ZMod p) * (j.1 : ZMod p)).val = _
  rw [ZMod.val_mul]
  exact (pow_eq_pow_mod _ hz).symm

theorem period_integer (H : Subgroup (ZMod p)ˣ) (b : ℤ) :
    ∃ N : ℤ, (N : ZMod p) = ((Nat.card H : ZMod p) - b) ^ H.index ∧
      ∀ (F : Type) [Field F] (ζ : F), IsPrimitiveRoot ζ p → (N : F) = 0 →
        ∃ z : F, IsPrimitiveRoot z p ∧ (∑ j : H, z ^ ((j.1 : ZMod p).val)) = b := by
  classical
  let G := prodBlocks H b
  let N := G.coeff 0 - G.coeff 1
  refine ⟨N, ?_, ?_⟩
  · let φ := (AddMonoidAlgebra.lift ℤ (ZMod p) (ZMod p)) (rootChar (1 : ZMod p) (one_pow p))
    have heval : φ G = (N : ZMod p) := by
      change ((AddMonoidAlgebra.lift ℤ (ZMod p) _) (rootChar 1 (one_pow p))) _ = _
      rw [eval_eq H b]
      simp [G, N, ZMod.card]
    have hv : φ G = ((Nat.card H : ZMod p) - b) ^ H.index := by
      change φ (∏ x : (ZMod p)ˣ ⧸ H, block H b x.out) = _
      simp only [map_prod, φ, eval_block, one_pow, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, Finset.prod_const]
      rw [H.index_eq_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact heval.symm.trans hv
  · intro F _ ζ hζ hN
    let φ := (AddMonoidAlgebra.lift ℤ F (ZMod p)) (rootChar ζ hζ.pow_eq_one)
    have ev : φ G = 0 := by
      change ((AddMonoidAlgebra.lift ℤ F _) (rootChar ζ hζ.pow_eq_one)) _ = _
      rw [eval_eq H b, sum_powers hζ, mul_zero, add_zero]
      exact hN
    change φ (∏ x : (ZMod p)ˣ ⧸ H, block H b x.out) = 0 at ev
    rw [map_prod, Finset.prod_eq_zero_iff] at ev
    obtain ⟨x, _, hx⟩ := ev
    let a : (ZMod p)ˣ := x.out
    refine ⟨ζ ^ (a : ZMod p).val, hζ.pow_of_coprime _ ?_, ?_⟩
    · apply (ZMod.isUnit_iff_coprime _ _).mp
      rw [ZMod.natCast_zmod_val]
      exact a.isUnit
    · change ((AddMonoidAlgebra.lift ℤ F _) (rootChar ζ hζ.pow_eq_one)) (block H b a) = 0 at hx
      rw [eval_block] at hx
      exact sub_eq_zero.mp hx

end
end Period
end SparseWords

end

section

namespace OrderFactor

private theorem primePow_dvd_lcm {r k a b : ℕ} (hr : r.Prime)
    (h : r ^ k ∣ a.lcm b) : r ^ k ∣ a ∨ r ^ k ∣ b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  rw [hr.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha hb),
    Nat.factorization_lcm ha hb, Finsupp.sup_apply] at h
  rw [hr.pow_dvd_iff_le_factorization ha, hr.pow_dvd_iff_le_factorization hb]
  exact le_max_iff.mp h

private theorem divides_lcm {h a b : ℕ} (hh : h = 3 ∨ h = 4)
    (hd : h ∣ a.lcm b) : h ∣ a ∨ h ∣ b := by
  rcases hh with rfl | rfl
  · exact primePow_dvd_lcm (r := 3) (k := 1) Nat.prime_three hd
  · exact primePow_dvd_lcm (r := 2) (k := 2) Nat.prime_two hd

private theorem prime_below_nat {p h : ℕ} [Fact p.Prime] (hh : h = 3 ∨ h = 4)
    (n : ℕ) (hn : n ≠ 0) (hd : h ∣ orderOf (n : ZMod p)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ h ∣ orderOf (q : ZMod p) := by
  induction n using Nat.recOnMul with
  | zero => exact (hn rfl).elim
  | one =>
    rcases hh with rfl | rfl <;> simp at hd
  | prime q hq => exact ⟨q, hq, dvd_rfl, hd⟩
  | mul a b ia ib =>
    rw [Nat.cast_mul] at hd
    have hprod := hd.trans (Commute.all (a : ZMod p) (b : ZMod p)).orderOf_mul_dvd_lcm
    rcases divides_lcm hh hprod with ha | hb
    · obtain ⟨q, hq, hqa, hqo⟩ := ia (left_ne_zero_of_mul hn) ha
      exact ⟨q, hq, dvd_mul_of_dvd_left hqa _, hqo⟩
    · obtain ⟨q, hq, hqb, hqo⟩ := ib (right_ne_zero_of_mul hn) hb
      exact ⟨q, hq, dvd_mul_of_dvd_right hqb _, hqo⟩

theorem exists_prime_order_dvd {p h : ℕ} [Fact p.Prime] {N : ℤ}
    (hh : h = 3 ∨ h = 4) (hN : orderOf (N : ZMod p) = h) :
    ∃ q : ℕ, q.Prime ∧ (q : ℤ) ∣ N ∧ h ∣ orderOf (q : ZMod p) := by
  have hn : N.natAbs ≠ 0 := by
    intro hzero
    obtain rfl := Int.natAbs_eq_zero.mp hzero
    rcases hh with rfl | rfl <;> simp at hN
  have hdiv : h ∣ orderOf (N.natAbs : ZMod p) := by
    obtain he | he := Int.natAbs_eq N
    · have hc : (N : ZMod p) = (N.natAbs : ZMod p) := by simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ZMod p)) he
      rw [← hc, hN]
    · have hd : h ∣ orderOf ((-1 : ZMod p) * (N.natAbs : ZMod p)) := by
        rw [neg_one_mul, ← Int.cast_natCast, ← Int.cast_neg, ← he, hN]
      obtain hbad | hgood := divides_lcm hh
        (hd.trans (Commute.all (-1 : ZMod p) (N.natAbs : ZMod p)).orderOf_mul_dvd_lcm)
      · have ht : orderOf (-1 : ZMod p) ∣ 2 := orderOf_dvd_of_pow_eq_one (by simp)
        have hc := hbad.trans ht
        rcases hh with rfl | rfl <;> omega
      · exact hgood
  obtain ⟨q, hq, hqN, hqo⟩ := prime_below_nat hh N.natAbs hn hdiv
  exact ⟨q, hq, Int.natCast_dvd.mpr hqN, hqo⟩

end OrderFactor

end

section

open Polynomial

namespace SparseWords

theorem select_period_prime {p h : ℕ} [Fact p.Prime]
    (H : Subgroup (ZMod p)ˣ) [Fintype H] (b : ℤ)
    (hh : h = 3 ∨ h = 4) (hH : Nat.card H = h)
    (hbase : (h : ℤ) - b = 3)
    (horder : orderOf ((3 : ZMod p) ^ Nat.card ((ZMod p)ˣ ⧸ H)) = h) :
    ∃ (q : ℕ) (_ : Fact q.Prime), p ≠ q ∧ h ∣ orderOf (q : ZMod p) ∧
      ∃ z : (cyclotomic p (ZMod q)).SplittingField,
        IsPrimitiveRoot z p ∧ (∑ j : H, z ^ ((j.val : ZMod p).val)) = (b : _) := by
  obtain ⟨N, hN, hall⟩ := Period.period_integer H b
  have hb : (h : ZMod p) - (b : ZMod p) = 3 := by
    exact_mod_cast congrArg (fun i : ℤ => (i : ZMod p)) hbase
  have hNo : orderOf (N : ZMod p) = h := by
    rw [hN, hH, hb, H.index_eq_card]
    exact horder
  obtain ⟨q, hq, hqN, hqo⟩ := OrderFactor.exists_prime_order_dvd hh hNo
  let : Fact q.Prime := ⟨hq⟩
  have hpq : p ≠ q := by
    rintro rfl
    have hn := (ZMod.intCast_zmod_eq_zero_iff_dvd N p).mpr hqN
    rw [hn, orderOf_zero] at hNo
    omega
  let K := (cyclotomic p (ZMod q)).SplittingField
  have hn : (N : K) = 0 := by
    have e := congrArg (algebraMap (ZMod q) K) ((ZMod.intCast_zmod_eq_zero_iff_dvd N q).mpr hqN)
    simpa using e
  obtain ⟨z, hz⟩ := exists_primitiveRoot_splittingField hpq
  obtain ⟨w, hw, hsum⟩ := hall K z hz hn
  refine ⟨q, ‹Fact q.Prime›, hpq, hqo, w, hw, ?_⟩
  convert hsum using 2
  ext j
  simp


theorem two_ne_zero_of_order_four {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp7 : 7 ≤ p) (hd : orderOf (q : ZMod p) = 4) : (2 : ZMod q) ≠ 0 := by
  intro hzero
  have hdiv : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp hzero
  have hq2 := (Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_two).mp hdiv
  subst q
  have hpow : (2 : ZMod p) ^ 4 = 1 := hd ▸ pow_orderOf_eq_one _
  have hc : (15 : ZMod p) = 0 := by
    calc
      (15 : ZMod p) = 2^4 - 1 := by norm_num
      _ = 0 := sub_eq_zero.mpr hpow
  have h15 := (ZMod.natCast_eq_zero_iff 15 p).mp hc
  rcases hp.out.dvd_mul.mp (show p ∣ 3 * 5 from h15) with hh | hh
  · have := Nat.le_of_dvd (by decide : 0 < 3) hh
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 5) hh
    omega

end SparseWords

end

section

namespace SparseWords

theorem quartic_exponent_sq {p q : ℕ} [Fact p.Prime] (ho : orderOf (q : ZMod p) = 4) :
    (q : ZMod p) ^ 2 = -1 := by
  have h4 := pow_orderOf_eq_one (q : ZMod p)
  rw [ho, show 4 = 2 * 2 by decide, pow_mul] at h4
  rcases sq_eq_one_iff.mp h4 with hp | hn
  · have hd := orderOf_dvd_of_pow_eq_one hp
    rw [ho] at hd
    omega
  · exact hn

theorem quartic_power_pairs {p q : ℕ} [Fact p.Prime] {K : Type*} [CommMonoid K]
    {z : K} (hz : IsPrimitiveRoot z p) (hord : orderOf (q : ZMod p) = 4) :
    z * z ^ (q ^ 2) = 1 ∧ z ^ q * z ^ (q ^ 3) = 1 := by
  have hq := quartic_exponent_sq hord
  have hd : p ∣ 1 + q ^ 2 := (ZMod.natCast_eq_zero_iff _ _).mp (by simp [hq])
  have hz1 : z * z ^ (q ^ 2) = 1 := by
    simpa only [pow_add, pow_one] using (hz.pow_eq_one_iff_dvd _).mpr hd
  refine ⟨hz1, ?_⟩
  convert congrArg (fun x : K => x ^ q) hz1 using 1 <;>
    simp [mul_pow, ← pow_mul, pow_succ]
end SparseWords

end

section

open Polynomial

namespace SparseWords

private theorem reciprocal_pair {K : Type*} [Field K] (z u : K) (h : z * u = 1) :
    (X - C z) * (X - C u) = (X ^ 2 - C (z + u) * X + 1 : K[X]) := by
  have hh : C z * C u = (1 : K[X]) := by rw [← map_mul, h, map_one]
  rw [map_add, ← hh]
  ring

private theorem four_conjugates_expansion {K : Type*} [Field K] (z w u v : K)
    (hzu : z * u = 1) (hwv : w * v = 1) (hs : z + w + u + v = 1) :
    ((X - C z) * (X - C w) * (X - C u) * (X - C v)) * (1 + X) =
      (X ^ 5 + C ((z + u) * (w + v) + 1) * X ^ 3 +
        C ((z + u) * (w + v) + 1) * X ^ 2 + 1 : K[X]) := by
  have hab : w + v = 1 - (z + u) := by
    apply eq_sub_iff_add_eq.mpr
    calc
      w + v + (z + u) = z + w + u + v := by ring
      _ = 1 := hs
  rw [show (X - C z) * (X - C w) * (X - C u) * (X - C v) =
      ((X - C z) * (X - C u)) * ((X - C w) * (X - C v)) by ring,
      reciprocal_pair z u hzu, reciprocal_pair w v hwv, hab]
  simp only [map_sub, map_one, map_mul, map_add]
  ring

private theorem sparse5_support {K : Type*} [Field K] (b : K) :
    (X ^ 5 + C b * X ^ 3 + C b * X ^ 2 + 1 : K[X]).support ⊆
      ({0, 2, 3, 5} : Finset ℕ) := by
  intro n hn
  by_contra h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  simp only [not_or] at h
  rw [mem_support_iff] at hn
  simp [coeff_add, coeff_X_pow, coeff_one,
    h.1, h.2.1, h.2.2.1, h.2.2.2] at hn

theorem quartic_witness_of_conjugates {p q : ℕ} [Fact q.Prime]
    {K : Type*} [Field K] [Algebra (ZMod q) K] {f : (ZMod q)[X]}
    (hdeg : 5 < p) (hord : orderOf (q : ZMod p) = 4)
    (htwo : (2 : ZMod q) ≠ 0) (hir : Irreducible f)
    (hdiv : f ∣ cyclotomic p (ZMod q)) (hev : f.eval 1 ≠ 0)
    (z w u v : K)
    (hzu : z * u = 1) (hwv : w * v = 1) (hs : z + w + u + v = 1)
    (hf : f.map (algebraMap (ZMod q) K) =
      (X - C z) * (X - C w) * (X - C u) * (X - C v)) :
    Witness p q := by
  let c := f * (1 + X)
  let b := (z + u) * (w + v) + 1
  have hc : c.map (algebraMap (ZMod q) K) =
      X ^ 5 + C b * X ^ 3 + C b * X ^ 2 + 1 := by
    simp only [c, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_one,
      Polynomial.map_X, hf]
    exact four_conjugates_expansion z w u v hzu hwv hs
  have hsupport : c.support ⊆ ({0, 2, 3, 5} : Finset ℕ) := by
    intro i hi
    apply sparse5_support b
    rw [← hc, mem_support_iff, coeff_map, map_ne_zero_iff _ (algebraMap (ZMod q) K).injective]
    exact mem_support_iff.mp hi
  refine ⟨f, c, hir, hdiv, dvd_mul_right f _, ?_, ?_, ?_⟩
  · apply lt_of_le_of_lt _ hdeg
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    by_contra h
    have hsmall := hsupport (mem_support_iff.mpr h)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hsmall
    omega
  · simpa [c, two_mul, ← two_mul] using mul_ne_zero hev htwo
  · rw [hord]
    exact (Finset.card_le_card hsupport).trans (by decide)

theorem period_eq_frobenius_sum {p q d : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] {z : K} (hz : IsPrimitiveRoot z p)
    (hpq : p ≠ q) (hd : 0 < d) (hord : orderOf (q : ZMod p) = d)
    (H : Subgroup (ZMod p)ˣ) [Fintype H] (hH : Nat.card H = d) :
    (∑ j : H, z ^ ((j.val : ZMod p).val)) =
      ∑ i ∈ Finset.range d, z ^ (q ^ i) := by
  classical
  have : NeZero d := ⟨hd.ne'⟩
  let a : (ZMod p)ˣ := ZMod.unitOfCoprime q ((Nat.coprime_primes hq.out hp.out).mpr hpq.symm)
  have ha : orderOf a = d := by
    rw [← orderOf_units]
    simpa only [a, ZMod.coe_unitOfCoprime] using hord
  have hyp : IsPrimitiveRoot a d := IsPrimitiveRoot.iff_orderOf.mpr ha
  have heq : H = Subgroup.zpowers a := by
    apply Subgroup.eq_of_le_of_card_ge
    · intro x hx
      rw [hyp.zpowers_eq]
      have he : (⟨x,hx⟩ : H) ^ Nat.card H = 1 := pow_card_eq_one'
      rw [hH] at he
      exact congrArg Subtype.val he
    · rw [Nat.card_zpowers, ha, hH]
  subst d
  let e : Fin (orderOf a) ≃ H :=
    (finEquivZPowers (isOfFinOrder_of_finite a)).trans
      (Equiv.setCongr (congrArg SetLike.coe heq.symm))
  rw [← ha, ← Fin.sum_univ_eq_sum_range]
  symm
  apply Fintype.sum_equiv e
  intro i
  change z ^ q ^ i.val = z ^ ((↑(a ^ i.val) : ZMod p).val)
  apply pow_eq_pow_of_modEq _ hz.pow_eq_one
  apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
  simp [a]


theorem quartic_witness_of_period {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {K : Type*} [Field K] [Algebra (ZMod q) K] {z : K}
    (hpq : p ≠ q) (hp : 5 < p) (hord : orderOf (q : ZMod p) = 4)
    (htwo : (2 : ZMod q) ≠ 0) (hz : IsPrimitiveRoot z p)
    (H : Subgroup (ZMod p)ˣ) [Fintype H] (hH : Nat.card H = 4)
    (hs : (∑ j : H, z ^ ((j.val : ZMod p).val)) = 1) : Witness p q := by
  have hsum := (period_eq_frobenius_sum hz hpq (by decide : 0 < 4) hord H hH).symm.trans hs
  have pair := quartic_power_pairs hz hord
  apply quartic_witness_of_conjugates hp hord htwo
    (minpoly.irreducible (integral_primitiveRoot hpq hz))
    (minpoly_dvd_cyclotomic hpq hz) (minpoly_eval_one_ne_zero hpq hz)
    z (z ^ q) (z ^ (q ^ 2)) (z ^ (q ^ 3)) pair.1 pair.2
  · simpa [Finset.sum_range_succ] using hsum
  · rw [map_minpoly_eq_prod hpq hz, hord]
    simp [Finset.prod_range_succ]

end SparseWords

end

section

namespace SparseWords
open Polynomial

noncomputable local instance wordsFintype {p : ℕ} [Fact p.Prime] (H : Subgroup (ZMod p)ˣ) : Fintype H := Fintype.ofFinite _

variable {p : ℕ} [Fact p.Prime] (H : Subgroup (ZMod p)ˣ)

def expon (i : H) : ℕ := ((i.1 : ZMod p)).val

lemma expon_inj : Function.Injective (expon H) := by
  intro i j e
  exact Subtype.ext (Units.ext (ZMod.val_injective p e))

lemma expon_ne_zero (i : H) : expon H i ≠ 0 :=
  fun h => i.1.ne_zero ((ZMod.val_eq_zero _).mp h)

lemma expon_one : expon H 1 = 1 := by
  simpa [expon] using ZMod.val_one'' (Fact.out : Nat.Prime p).ne_one

noncomputable def exponents : Finset ℕ := Finset.univ.image (expon H)

lemma exponents_card : (exponents H).card = Fintype.card H := by
  simp [exponents, Finset.card_image_of_injective _ (expon_inj H)]

lemma zero_notMem_exponents : 0 ∉ exponents H := by
  classical
  simpa [exponents] using fun (i : H) => expon_ne_zero H i

lemma one_mem_exponents : 1 ∈ exponents H :=
  Finset.mem_image.mpr ⟨1, Finset.mem_univ _, expon_one H⟩

noncomputable def periodWord (R : Type*) [CommRing R] (b : ℤ) : R[X] :=
  (∑ n ∈ exponents H, X ^ n) - C (b : R)

variable {R : Type*} [CommRing R]

lemma coeff_periodWord (b : ℤ) (n : ℕ) :
    (periodWord H R b).coeff n =
    (if n ∈ exponents H then 1 else 0) - (if n = 0 then (b : R) else 0) := by
  classical
  simp only [periodWord, coeff_sub, finsetSum_coeff, coeff_X_pow, coeff_C]
  simp

lemma periodWord_natDegree (b : ℤ) : (periodWord H R b).natDegree < p := by
  classical
  have hp := (Fact.out : Nat.Prime p).pos
  suffices h : (periodWord H R b).natDegree ≤ p - 1 by omega
  refine (natDegree_sub_le ..).trans (max_le ?_ ?_)
  · refine natDegree_sum_le_of_forall_le _ _ ?_
    intro i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi
    have h := (j.1 : ZMod p).val_lt
    exact (natDegree_X_pow_le _).trans (by unfold expon; omega)
  · simp

lemma periodWord_card (b : ℤ) : (periodWord H R b).support.card ≤
    Fintype.card H + (if b = 0 then 0 else 1) := by
  classical
  by_cases hb : b = 0
  · subst b
    simp only [if_true, add_zero]
    rw [← exponents_card H]
    apply Finset.card_le_card
    intro n hn
    by_contra he
    exact (mem_support_iff.mp hn) (by simp [coeff_periodWord, he])
  · simp only [if_neg hb]
    refine (Finset.card_le_card (t := insert 0 (exponents H)) ?_).trans ?_
    · intro n hn
      by_contra he
      simp only [Finset.mem_insert, not_or] at he
      exact (mem_support_iff.mp hn) (by simp [coeff_periodWord, he.1, he.2])
    · simp [Finset.card_insert_of_notMem (zero_notMem_exponents H), exponents_card]

lemma eval_one_periodWord (b : ℤ) :
    (periodWord H R b).eval 1 = (Fintype.card H : R) - b := by
  classical
  simp [periodWord, eval_finsetSum, exponents_card]

lemma aeval_periodWord {K : Type*} [CommRing K] [Algebra R K] (z : K) (b : ℤ) :
    aeval z (periodWord H R b) = (∑ i : H, z ^ expon H i) - b := by
  classical
  simp [periodWord, exponents, Finset.sum_image (expon_inj H).injOn]

end SparseWords

end

section

namespace SparseWords

open Polynomial

theorem not_three_period {p : ℕ} [hp : Fact p.Prime] (hpl : 7 ≤ p)
    (ho : orderOf (3 : ZMod p) = p - 1) (H : Subgroup (ZMod p)ˣ)
    [inst : Fintype H] {K : Type*} [Field K] [Algebra (ZMod 3) K]
    {z : K} (hz : IsPrimitiveRoot z p) {b : ℤ} (hb : b = 0 ∨ b = 1) :
    (∑ i : H, z ^ expon H i) ≠ (b : K) := by
  classical
  intro hs
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hzero : aeval z (periodWord H (ZMod 3) b) = 0 := by
    rw [aeval_periodWord]
    rw [← Subsingleton.elim inst (wordsFintype H)]
    exact sub_eq_zero.mpr hs
  have hdiv := cyclotomic_dvd_of_aeval_zero (p := p) (q := 3) (by omega) hz ho hzero
  have hlt := periodWord_natDegree (R := ZMod 3) H b
  have heq := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
    (cyclotomic.monic p (ZMod 3)) hdiv (by
      rw [natDegree_cyclotomic, Nat.totient_prime hp.out]
      omega)
  have hconst := congrArg (fun f : (ZMod 3)[X] => f.coeff 0) heq
  have hlin := congrArg (fun f : (ZMod 3)[X] => f.coeff 1) heq
  have h₀ : 0 < p := by omega
  have h₁ : 1 < p := by omega
  simp [coeff_periodWord, zero_notMem_exponents, cyclotomic_prime,
    finsetSum_coeff, coeff_X_pow, h₀] at hconst
  simp [coeff_periodWord, one_mem_exponents, cyclotomic_prime, coeff_C_mul,
    finsetSum_coeff, coeff_X_pow, h₁] at hlin
  have hn : -(b : ZMod 3) = 1 := hconst.trans hlin.symm
  rcases hb with rfl | rfl
  · simp at hn
  · exact (by decide : -(1 : ZMod 3) ≠ 1) (by simpa using hn)

end SparseWords

end

section

namespace SparseWords
open Polynomial

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

private lemma primeRootOfFactor {f c : (ZMod q)[X]} (hpq : p ≠ q)
    (hirr : Irreducible f) (hΦ : f ∣ cyclotomic p (ZMod q)) (hc : f ∣ c) :
    ∃ z : (cyclotomic p (ZMod q)).SplittingField,
      IsPrimitiveRoot z p ∧ aeval z c = 0 := by
  let K := (cyclotomic p (ZMod q)).SplittingField
  let i := algebraMap (ZMod q) K
  have : NeZero (p : ZMod q) := ⟨primeCast_ne_zero hpq⟩
  have : NeZero (p : K) := by
    simpa using! NeZero.of_injective i.injective (a := (p : ZMod q))
  have hdf : 0 < (f.map i).degree := by
    rw [degree_map]
    exact degree_pos_of_irreducible hirr
  obtain ⟨z, hz⟩ := ((SplittingField.splits _).of_dvd
    (map_ne_zero (cyclotomic_ne_zero p (ZMod q))) (map_dvd i hΦ)).exists_eval_eq_zero hdf.ne'
  have H : aeval z f = 0 := by rw [← eval_map_algebraMap]; exact hz
  refine ⟨z, ?_, aeval_eq_zero_of_dvd_aeval_eq_zero hc H⟩
  have h := aeval_eq_zero_of_dvd_aeval_eq_zero hΦ H
  rwa [← eval_map_algebraMap, map_cyclotomic, ← IsRoot.def, isRoot_cyclotomic_iff] at h

private lemma card_gt_two (hpq : p ≠ q) (h : Witness p q) :
    2 < orderOf (q : ZMod p) := by
  classical
  obtain ⟨f, c, hf, hΦ, hc, hdeg, h1, hwt⟩ := h
  obtain ⟨z, hz, hcz⟩ := primeRootOfFactor hpq hf hΦ hc
  let K := (cyclotomic p (ZMod q)).SplittingField
  let m := algebraMap (ZMod q) K
  have hz0 := hz.ne_zero hp.out.ne_zero
  have cn : c ≠ 0 := fun h0 => h1 (by simp [h0])
  have pos := Finset.card_pos.mpr ⟨c.natDegree, natDegree_mem_support_of_nonzero cn⟩
  by_contra! hd
  have hcz' (u : K) : aeval u c = ∑ i ∈ c.support, m (c.coeff i) * u ^ i := by
    simp [aeval_def, eval₂_eq_sum, sum_def, m]
  by_cases hwt1 : c.support.card = 1
  · obtain ⟨j,s⟩ := Finset.card_eq_one.mp hwt1
    have hj := mem_support_iff.mp (show j ∈ c.support by simp [s])
    rw [hcz', s, Finset.sum_singleton] at hcz
    exact (mul_ne_zero (show m (c.coeff j) ≠ 0 by simpa only [map_zero] using m.injective.ne hj) (pow_ne_zero _ hz0)) hcz
  · obtain ⟨i,j, hij, s⟩ := Finset.card_eq_two.mp (show c.support.card = 2 by omega)
    have hi := show i ∈ c.support by simp [s]
    have hj := show j ∈ c.support by simp [s]
    have hi0 : m (c.coeff i) ≠ 0 := by simpa only [map_zero] using m.injective.ne (mem_support_iff.mp hi)
    have fz : aeval (z ^ q) c = 0 := by
      have h := congrArg (FiniteField.frobeniusAlgHom (ZMod q) K) hcz
      rwa [← aeval_algHom_apply, map_zero, FiniteField.coe_frobeniusAlgHom, ZMod.card] at h
    have hn : i ∉ ({j} : Finset ℕ) := by simpa using hij
    simp only [hcz', s, Finset.sum_insert hn, Finset.sum_singleton] at hcz fz
    have hzpow : z ^ (i + q*j) = z ^ (q*i + j) := by
      apply mul_left_cancel₀ hi0
      simp only [pow_add, pow_mul]
      linear_combination (z ^ q) ^ j * hcz - z ^ j * fz
    have hfin := isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp.out.pos, hz.pow_eq_one⟩
    have he := hfin.pow_eq_pow_iff_modEq.mp hzpow
    rw [← hz.eq_orderOf, ← ZMod.natCast_eq_natCast_iff] at he
    push_cast at he
    have hh : ((i : ZMod p) - j) * (1 - q) = 0 := by linear_combination he
    have ho : orderOf (q : ZMod p) = 2 := by omega
    rcases mul_eq_zero.mp hh with hi' | hq'
    · apply hij
      have eqv := (ZMod.natCast_eq_natCast_iff _ _ _).mp (sub_eq_zero.mp hi')
      exact eqv.eq_of_lt_of_lt ((le_natDegree_of_mem_supp _ hi).trans_lt hdeg)
        ((le_natDegree_of_mem_supp _ hj).trans_lt hdeg)
    · rw [← sub_eq_zero.mp hq', orderOf_one] at ho
      contradiction

private lemma not_witness_full_order (hpq : p ≠ q) (ho : orderOf (q : ZMod p) = p - 1) :
    ¬ Witness p q := by
  classical
  rintro ⟨f,c,hf,hΦ,hc,hd,h1,hw⟩
  obtain ⟨z,hz,cz⟩ := primeRootOfFactor hpq hf hΦ hc
  have dv := cyclotomic_dvd_of_aeval_zero hpq hz ho cz
  have he := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (cyclotomic.monic p (ZMod q)) dv
    (show c.natDegree ≤ (cyclotomic p (ZMod q)).natDegree by
      rw [natDegree_cyclotomic, Nat.totient_prime hp.out]
      omega)
  have lc : c.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun e => h1 (by simp [e]))
  have all : Finset.range p ⊆ c.support := by
    intro i hi
    rw [mem_support_iff]
    have hcoeff := congrArg (fun t : (ZMod q)[X] => t.coeff i) he
    simp [coeff_C_mul, cyclotomic_prime, finsetSum_coeff, coeff_X_pow, hi] at hcoeff
    exact hcoeff ▸ lc
  have hb := Finset.card_le_card all
  simp only [Finset.card_range] at hb
  have := hp.out.pos
  omega

theorem prime_length_ge_seven_of_witness (hpq : p ≠ q) (h : Witness p q) : 7 ≤ p := by
  have hd := card_gt_two hpq h
  have hfull := not_witness_full_order hpq
  have Hq : (q : ZMod p) ≠ 0 := primeCast_ne_zero hpq.symm
  have hdvd : orderOf (q : ZMod p) ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one Hq)
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp only [mul_zero] at hk
    have := hp.out.one_lt
    omega
  have hk1 : k ≠ 1 := by
    rintro rfl
    rw [mul_one] at hk
    exact hfull hk.symm h
  have hk2 : 2 ≤ k := by omega
  have hmul := Nat.mul_le_mul_left (orderOf (q : ZMod p)) hk2
  omega

end SparseWords

end

section

namespace SparseWords
open Polynomial

theorem positive_range {p : ℕ} [hpp : Fact p.Prime] (hp : 7 ≤ p) :
    ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ Witness p q := by
  classical
  have hdiv := ZMod.orderOf_dvd_card_sub_one (three_ne_zero hp)
  have hle := Nat.le_of_dvd (show 0 < p - 1 by omega) hdiv
  rcases lt_or_eq_of_le hle with ht | ho
  · exact ⟨3, Nat.prime_three, by omega, ternaryWitness hp ht⟩
  obtain ⟨h, hh, hd⟩ : ∃ h : ℕ, (h = 3 ∨ h = 4) ∧ h ∣ p-1 := by
    rcases three_or_four_dvd hp ho with hc | hc
    · exact ⟨3, Or.inl rfl, hc⟩
    · exact ⟨4, Or.inr rfl, hc⟩
  obtain ⟨H,hH,hidx⟩ := period_subgroup hp (show 0 < h by omega) hd ho
  let : Fintype H := wordsFintype H
  let b : ℤ := (h : ℤ) - 3
  have hb : b = 0 ∨ b = 1 := by unfold b; omega
  have hbase : (h : ℤ) - b = 3 := by unfold b; omega
  obtain ⟨q, hq, hpq, hqo, z, hz, hs⟩ := select_period_prime H b hh hH hbase hidx
  let _ := hq
  have hq3 : q ≠ 3 := by
    rintro rfl
    exact not_three_period hp ho H hz hb hs
  have h03 : (3 : ZMod q) ≠ 0 := primeCast_ne_zero (p := 3) hq3.symm
  have hq0 : (q : ZMod p) ≠ 0 := primeCast_ne_zero hpq.symm
  have hdpos := Nat.pos_of_dvd_of_pos (ZMod.orderOf_dvd_card_sub_one hq0) (show 0 < p-1 by omega)
  have hge := Nat.le_of_dvd hdpos hqo
  refine ⟨q,hq.out,hpq.symm,?_⟩
  by_cases hboundary : h = 4 ∧ orderOf (q : ZMod p) = 4
  · have hb1 : b = 1 := by unfold b; omega
    apply quartic_witness_of_period hpq (by omega) hboundary.2
      (two_ne_zero_of_order_four hp hboundary.2) hz H (hH.trans hboundary.1)
    simpa [hb1] using hs
  · apply witness_of_primitiveRoot hpq hz (periodWord H (ZMod q) b)
    · rw [aeval_periodWord]; exact sub_eq_zero.mpr hs
    · exact periodWord_natDegree H b
    · rw [eval_one_periodWord, ← Nat.card_eq_fintype_card, hH]
      have he : (h : ZMod q) - (b : ZMod q) = 3 := by exact_mod_cast congrArg (fun i : ℤ => (i : ZMod q)) hbase
      rwa [he]
    · refine (periodWord_card H b).trans ?_
      rw [← Nat.card_eq_fintype_card, hH]
      split_ifs with h0 <;> unfold b at * <;> omega

/-- The prime lengths admitting a word with the required properties are exactly those at least seven. -/
theorem sharp_range (p : ℕ) [Fact p.Prime] :
    (∃ q : ℕ, q.Prime ∧ q ≠ p ∧ Witness p q) ↔ 7 ≤ p := by
  constructor
  · rintro ⟨q, hq, hqp, hw⟩
    let : Fact q.Prime := ⟨hq⟩
    exact prime_length_ge_seven_of_witness hqp.symm hw
  · exact positive_range

end SparseWords

theorem OMA.solution : type_of% @OMA.S_mo_364660.main := by
  refine ⟨7, ?_⟩
  intro p hp hprime
  let : Fact p.Prime := ⟨hprime⟩
  exact (SparseWords.sharp_range p).mpr hp

end
