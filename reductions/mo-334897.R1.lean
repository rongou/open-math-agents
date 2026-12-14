import OMAStatements.S_mo_334897
import Mathlib.Data.Finsupp.Encodable
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
Credit: @bigdegenenergy

The degree split separates quadratic pairs from pairs of maximum degree at
least three. It suffices to check the left member, since switching the members
negates the scalar commutator. For the universe change, all coefficients and
the scalar lie in a countable subfield, and an injective coefficient change
preserves both multiplication and support.
-/

namespace OMA.R_mo_334897_R1

open OMA.S_mo_334897 (Weyl weylMul totalDegree tx ty)
open scoped BigOperators IntermediateField.algebraAdjoinAdjoin

/-- The quadratic case, reduced to the axes of the left member. -/
def H1 : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] (A B : Weyl k) (c : k),
    c ≠ 0 → weylMul A B - weylMul B A = Finsupp.single (0, 0) c →
    totalDegree A = 2 → totalDegree B = 2 → 0 < tx A ∧ 0 < ty A

/-- The open remainder, of maximum total degree at least three. -/
def H2 : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] (A B : Weyl k) (c : k),
    c ≠ 0 → weylMul A B - weylMul B A = Finsupp.single (0, 0) c →
    1 < totalDegree A → 1 < totalDegree B →
    2 < max (totalDegree A) (totalDegree B) → 0 < tx A ∧ 0 < ty A

section Coefficients

private lemma map_mul_weyl {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (A B : Weyl K) :
    Finsupp.mapRange f (map_zero f) (weylMul A B) =
      weylMul (Finsupp.mapRange f (map_zero f) A) (Finsupp.mapRange f (map_zero f) B) := by
  simp only [weylMul, Finsupp.sum, Finsupp.support_mapRange_of_injective _ _ f.injective,
    Finsupp.mapRange_apply, Finsupp.mapRange_finsetSum f, Finsupp.mapRange_single,
    map_mul, map_natCast]

private lemma countable_adjoin_rat {K : Type*} [Field K] [CharZero K]
    (s : Set K) (hs : s.Countable) : Countable (IntermediateField.adjoin ℚ s) := by
  let : Countable s := hs
  have : Countable (MvPolynomial s ℚ) :=
    Function.Injective.countable (f := AddMonoidAlgebra.coeff) AddMonoidAlgebra.coeff_injective
  have : Countable (Algebra.adjoin ℚ s) := by
    rw [Algebra.adjoin_eq_range]
    exact Set.countable_range _
  apply Function.Surjective.countable (f := fun p : Algebra.adjoin ℚ s × Algebra.adjoin ℚ s =>
    algebraMap (Algebra.adjoin ℚ s) (IntermediateField.adjoin ℚ s) p.1 /
      algebraMap (Algebra.adjoin ℚ s) (IntermediateField.adjoin ℚ s) p.2)
  intro x
  obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (Algebra.adjoin ℚ s) x
  exact ⟨(a, b), hab⟩

private lemma lift_coefficients {K L : Type*} [Field K] [Field L] (f : L →+* K)
    (A : Weyl K) (h : ∀ p, A p ∈ Set.range f) :
    ∃ A' : Weyl L, Finsupp.mapRange f (map_zero f) A' = A := by
  classical
  choose a ha using h
  refine ⟨∑ p ∈ A.support, Finsupp.single p (a p), ?_⟩
  simpa only [Finsupp.mapRange_finsetSum f, Finsupp.mapRange_single, ha,
    Finsupp.sum] using (Finsupp.sum_single A)

private lemma descend_pair {K : Type*} [Field K] [CharZero K]
    (A B : Weyl K) (c : K) :
    ∃ (L : Type) (_ : Field L) (f : L →+* K) (A' B' : Weyl L) (c' : L),
      Finsupp.mapRange f (map_zero f) A' = A ∧
      Finsupp.mapRange f (map_zero f) B' = B ∧ f c' = c := by
  classical
  let s : Set K := Set.range A ∪ Set.range B ∪ {c}
  have hs : s.Countable := ((Set.countable_range _).union (Set.countable_range _)).union
    (Set.countable_singleton c)
  let E := IntermediateField.adjoin ℚ s
  have : Countable E := countable_adjoin_rat s hs
  let : Small.{0} E := Countable.toSmall E
  let L : Type := Shrink.{0} E
  let e : L ≃+* E := Shrink.ringEquiv.{0} E
  let f : L →+* K := E.subtype.comp e.toRingHom
  have lift : ∀ x ∈ s, x ∈ Set.range f := by
    intro x hx
    let y : E := ⟨x, IntermediateField.subset_adjoin ℚ s hx⟩
    exact ⟨e.symm y, by change (↑(e (e.symm y)) : K) = x; rw [e.apply_symm_apply]⟩
  obtain ⟨a, ha⟩ := lift_coefficients f A (fun p => lift _ (Or.inl (Or.inl ⟨p, rfl⟩)))
  obtain ⟨b, hb⟩ := lift_coefficients f B (fun p => lift _ (Or.inl (Or.inr ⟨p, rfl⟩)))
  obtain ⟨d, hd⟩ := lift c (Or.inr rfl)
  exact ⟨L, inferInstance, f, a, b, d, ha, hb, hd⟩

end Coefficients

section Pair

private lemma reverse_scalar {k : Type*} [Field k] (A B : Weyl k) (c : k)
    (h : weylMul A B - weylMul B A = Finsupp.single (0, 0) c) :
    weylMul B A - weylMul A B = Finsupp.single (0, 0) (-c) := by
  simpa only [neg_sub, Finsupp.single_neg] using congrArg Neg.neg h

private lemma axes_small (hquad : H1) (hlarge : H2) {k : Type} [Field k] [CharZero k]
    (A B : Weyl k) (c : k) (hc : c ≠ 0)
    (hcomm : weylMul A B - weylMul B A = Finsupp.single (0, 0) c)
    (hA : 1 < totalDegree A) (hB : 1 < totalDegree B) : 0 < tx A ∧ 0 < ty A := by
  by_cases hmax : 2 < max (totalDegree A) (totalDegree B)
  · exact hlarge A B c hc hcomm hA hB hmax
  · have huv := max_le_iff.mp (le_of_not_gt hmax)
    have ha : totalDegree A = 2 := le_antisymm huv.1 (by omega)
    have hb : totalDegree B = 2 := le_antisymm huv.2 (by omega)
    exact hquad A B c hc hcomm ha hb

private lemma axes_any (hquad : H1) (hlarge : H2) {K : Type*} [Field K] [CharZero K]
    (A B : Weyl K) (c : K) (hc : c ≠ 0)
    (hcomm : weylMul A B - weylMul B A = Finsupp.single (0, 0) c)
    (hA : 1 < totalDegree A) (hB : 1 < totalDegree B) : 0 < tx A ∧ 0 < ty A := by
  obtain ⟨L, fL, f, a, b, d, ha, hb, hd⟩ := descend_pair A B c
  let : CharZero L := ⟨fun m n h => Nat.cast_injective (R := K) (by simpa using congrArg f h)⟩
  have hsa : a.support = A.support :=
    (Finsupp.support_mapRange_of_injective (map_zero f) a f.injective).symm.trans
      (congrArg Finsupp.support ha)
  have hsb : b.support = B.support :=
    (Finsupp.support_mapRange_of_injective (map_zero f) b f.injective).symm.trans
      (congrArg Finsupp.support hb)
  have h' : weylMul a b - weylMul b a = Finsupp.single (0, 0) d := by
    apply Finsupp.mapRange_injective f (map_zero f) f.injective
    simpa only [Finsupp.mapRange_sub' (f := f), map_mul_weyl f, Finsupp.mapRange_single,
      ha, hb, hd] using hcomm
  have hd' : d ≠ 0 := fun h => hc (by simpa [h] using hd.symm)
  change 1 < A.support.sup (fun p => p.1 + p.2) at hA
  change 1 < B.support.sup (fun p => p.1 + p.2) at hB
  have hp := axes_small hquad hlarge a b d hd' h' (by simpa only [totalDegree, hsa] using hA)
    (by simpa only [totalDegree, hsb] using hB)
  simpa only [tx, ty, hsa] using hp

end Pair

theorem main : H1 → H2 → type_of% @OMA.S_mo_334897.main := by
  intro hquad hlarge K _ _ A B hsc hA hB
  obtain ⟨c, hc, hcomm⟩ := hsc
  have hleft := axes_any hquad hlarge A B c hc hcomm hA hB
  have hright := axes_any hquad hlarge B A (-c) (neg_ne_zero.mpr hc)
    (reverse_scalar A B c hcomm) hB hA
  exact ⟨hleft.1, hleft.2, hright.1, hright.2⟩

end OMA.R_mo_334897_R1
