import OMAReductions.R_mo_514611_R1_H2_R1
import Mathlib

/-!
Frobenius at a prime `q` of good reduction acts on the roots of `f_p` as a transposition
whenever `f_p mod q` is squarefree with exactly `p - 2` roots in `ZMod q`.
Witness primes: `p = 2, q = 2`; `p = 3, q = 5`; `p = 5, q = 79`.
-/

namespace OMAW_mo514611H3

open Polynomial OMA.S_mo_514611
open scoped Classical

/-- Integer model of `f p`. -/
noncomputable def FZ (p : ℕ) : ℤ[X] := (∏ i ∈ Finset.range p, (X - C (i : ℤ))) + 1

private lemma prod_X_sub_C_monic (p : ℕ) :
    (∏ i ∈ Finset.range p, (X - C (i : ℤ))).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

private lemma prod_X_sub_C_natDegree (p : ℕ) :
    (∏ i ∈ Finset.range p, (X - C (i : ℤ))).natDegree = p := by
  induction p with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, (prod_X_sub_C_monic k).natDegree_mul (monic_X_sub_C _),
      ih, natDegree_X_sub_C]

lemma FZ_monic {p : ℕ} (hp : 0 < p) : (FZ p).Monic := by
  have hm : (∏ i ∈ Finset.range p, (X - C (i : ℤ))).Monic := prod_X_sub_C_monic p
  unfold FZ
  apply hm.add_of_left
  rw [degree_one, degree_eq_natDegree hm.ne_zero, prod_X_sub_C_natDegree]
  exact_mod_cast hp

lemma FZ_natDegree {p : ℕ} (hp : 0 < p) : (FZ p).natDegree = p := by
  have h : (∏ i ∈ Finset.range p, (X - C (i : ℤ))).natDegree = p := prod_X_sub_C_natDegree p
  unfold FZ
  rw [natDegree_add_eq_left_of_natDegree_lt, h]
  simpa only [natDegree_one, h] using hp

lemma FZ_map (p : ℕ) (R : Type*) [CommRing R] :
    (FZ p).map (Int.castRingHom R) = (∏ i ∈ Finset.range p, (X - (i : R[X]))) + 1 := by
  unfold FZ
  rw [Polynomial.map_add, Polynomial.map_prod, Polynomial.map_one]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  first
    | (simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_natCast, map_natCast]; done)
    | simp

lemma FZ_map_rat (p : ℕ) : (FZ p).map (algebraMap ℤ ℚ) = f p := by
  rw [algebraMap_int_eq]
  unfold FZ f
  rw [Polynomial.map_add, Polynomial.map_prod, Polynomial.map_one]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Polynomial.map_sub, map_X, map_C, map_natCast]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a335379.lean (via LTS Wiki)
private lemma multiset_eq_of_nodup {α : Type*} [DecidableEq α] {s t : Multiset α}
    (hs : s.Nodup) (ht : t.Nodup) (h : ∀ a, a ∈ s ↔ a ∈ t) : s = t := by
  refine Multiset.ext.mpr fun a => ?_
  by_cases ha : a ∈ s
  · rw [Multiset.count_eq_one_of_mem hs ha, Multiset.count_eq_one_of_mem ht ((h a).mp ha)]
  · rw [Multiset.count_eq_zero.mpr ha, Multiset.count_eq_zero.mpr (mt (h a).mpr ha)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-514611.R1.lean (via LTS Wiki)
private lemma prod_univ_X_sub_C (q : ℕ) [Fact q.Prime] :
    (∏ x : ZMod q, (X - C x)) = (X ^ q - X : (ZMod q)[X]) := by
  have hq : q.Prime := Fact.out
  have roots_eq : (X ^ q - X : (ZMod q)[X]).roots = (Finset.univ : Finset (ZMod q)).val := by
    simpa only [ZMod.card] using FiniteField.roots_X_pow_card_sub_X (ZMod q)
  have hsplit : (X ^ q - X : (ZMod q)[X]).Splits := by
    rw [splits_iff_card_roots, roots_eq, FiniteField.X_pow_card_sub_X_natDegree_eq _ hq.one_lt,
      ← Finset.card_def, Finset.card_univ, ZMod.card]
  have hmonic : (X ^ q - X : (ZMod q)[X]).Monic := (monic_X.pow q).sub_of_left (by
    rw [degree_X, degree_X_pow]
    exact_mod_cast hq.one_lt)
  change ((Finset.univ : Finset (ZMod q)).val.map (fun x => X - C x)).prod = X ^ q - X
  simpa only [roots_eq] using (hsplit.eq_prod_roots_of_monic hmonic).symm

/-- Frobenius criterion: a squarefree reduction with exactly `p - 2` roots in `ZMod q`
gives a transposition in the root action. -/
theorem core (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (R : Finset (ZMod q))
    (hR : R.card + 2 = p)
    (hsep : ∀ (k : Type) [Field k] [CharP k q] (y : k) (H : k[X]),
      (FZ p).map (Int.castRingHom k) = (X - C y) ^ 2 * H → False)
    (hroots : ∀ a : ZMod q, ((FZ p).map (Int.castRingHom (ZMod q))).eval a = 0 → a ∈ R)
    (hroots' : ∀ a ∈ R, ((FZ p).map (Int.castRingHom (ZMod q))).eval a = 0) :
    letI : Fact (((f p).map (algebraMap ℚ (f p).SplittingField)).Splits) :=
      ⟨SplittingField.splits (f p)⟩
    ∃ σ : (f p).Gal, (Gal.galActionHom (f p) (f p).SplittingField σ).IsSwap := by
  have : Fact q.Prime := ⟨hq⟩
  let L := (f p).SplittingField
  have hFact : Fact (((f p).map (algebraMap ℚ L)).Splits) := ⟨SplittingField.splits (f p)⟩
  have hsepQ : (f p).Separable := (OMA.R_mo_514611_R1.f_irreducible p hp).separable
  have hFD_L : FiniteDimensional ℚ L := inferInstanceAs (FiniteDimensional ℚ (f p).SplittingField)
  have _ : IsSplittingField ℚ L (f p) := Polynomial.IsSplittingField.splittingField (f p)
  have _ : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := hFD_L }
  have _ : IsGalois ℚ L := IsGalois.of_separable_splitting_field hsepQ
  let := IsIntegralClosure.MulSemiringAction ℤ ℚ L (NumberField.RingOfIntegers L)
  have _ : Algebra.IsInvariant ℤ (NumberField.RingOfIntegers L) (L ≃ₐ[ℚ] L) :=
    Algebra.isInvariant_of_isGalois ℤ ℚ L (NumberField.RingOfIntegers L)
  let FL : L[X] := (FZ p).map (algebraMap ℤ L)
  have hFL_def : FL = (FZ p).map (algebraMap ℤ L) := rfl
  have hFL_eq : FL = (f p).map (algebraMap ℚ L) := by
    have h := congrArg (Polynomial.map (algebraMap ℚ L)) (FZ_map_rat p)
    rw [Polynomial.map_map,
      RingHom.ext_int ((algebraMap ℚ L).comp (algebraMap ℤ ℚ)) (algebraMap ℤ L)] at h
    exact h
  have hFL_ne : FL ≠ 0 := ((FZ_monic hp.pos).map (algebraMap ℤ L)).ne_zero
  have hFL_splits : FL.Splits := hFL_eq ▸ Polynomial.SplittingField.splits (f p)
  have hFL_sep : FL.Separable := hFL_eq ▸ hsepQ.map
  have hFL_deg : FL.natDegree = p := by
    rw [hFL_def, Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _),
      FZ_natDegree hp.pos]
  have hroots_card : FL.roots.toFinset.card = p := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hFL_sep),
      ← hFL_splits.natDegree_eq_card_roots, hFL_deg]
  let eFin : Fin p ≃ FL.roots.toFinset :=
    (FL.roots.toFinset.equivFin.trans (finCongr hroots_card)).symm
  let rL : Fin p → L := fun i => (eFin i).1
  have hrL_inj : Function.Injective rL := Subtype.val_injective.comp eFin.injective
  have hrL_mem : ∀ i, rL i ∈ FL.roots := fun i => Multiset.mem_toFinset.mp (eFin i).2
  have hr_int : ∀ i, IsIntegral ℤ (rL i) := by
    intro i
    refine ⟨FZ p, FZ_monic hp.pos, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map]
    exact Polynomial.isRoot_of_mem_roots (hrL_mem i)
  let r : Fin p → NumberField.RingOfIntegers L := fun i => ⟨rL i, hr_int i⟩
  have hr_inj : Function.Injective r := fun i j h =>
    hrL_inj (congrArg (fun x : NumberField.RingOfIntegers L => (x : L)) h)
  have hFL_prod : FL = ∏ i : Fin p, (X - C (algebraMap (NumberField.RingOfIntegers L) L (r i))) := by
    have hroots_eq : FL.roots = (Finset.univ : Finset (Fin p)).val.map rL := by
      refine multiset_eq_of_nodup (Polynomial.nodup_roots hFL_sep)
        (Finset.univ.nodup.map hrL_inj) fun a => ?_
      constructor
      · intro ha
        obtain ⟨i, hi⟩ := eFin.surjective ⟨a, Multiset.mem_toFinset.mpr ha⟩
        exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, congrArg Subtype.val hi⟩
      · rintro hmem
        rw [Multiset.mem_map] at hmem
        obtain ⟨i, _, rfl⟩ := hmem
        exact hrL_mem i
    rw [hFL_splits.eq_prod_roots, hroots_eq, ((FZ_monic hp.pos).map _).leadingCoeff,
      Polynomial.C_1, one_mul, Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  -- a prime of the ring of integers above q and its Frobenius element
  let P0 : Ideal ℤ := Ideal.span {(q : ℤ)}
  have _ : P0.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq).irreducible
  obtain ⟨Q, hQ_max, hQ_over⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := NumberField.RingOfIntegers L) P0
  have _ : Finite (ℤ ⧸ P0) :=
    Finite.of_equiv (ZMod q) (Int.quotientSpanNatEquivZMod q).symm.toEquiv
  have _ : Module.Finite (ℤ ⧸ P0) (NumberField.RingOfIntegers L ⧸ Q) :=
    Module.Finite.of_restrictScalars_finite ℤ (ℤ ⧸ P0) (NumberField.RingOfIntegers L ⧸ Q)
  have _ : Finite (NumberField.RingOfIntegers L ⧸ Q) := Module.finite_of_finite (ℤ ⧸ P0)
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (L ≃ₐ[ℚ] L) Q
  have hunder : Q.under ℤ = P0 := hQ_over.over.symm
  have hcard_P : Nat.card (ℤ ⧸ Q.under ℤ) = q := by
    have heq : Q.under ℤ = Ideal.span {((q : ℕ) : ℤ)} := hunder
    rw [heq]
    exact (Nat.card_congr (Int.quotientSpanNatEquivZMod q).toEquiv).trans
      (Nat.card_eq_fintype_card.trans (ZMod.card q))
  have hσ_frob : ∀ x : NumberField.RingOfIntegers L, σ • x - x ^ q ∈ Q := fun x => by
    simpa [hcard_P] using hσ x
  have hperm : ∀ g : L ≃ₐ[ℚ] L, ∃ π : Equiv.Perm (Fin p), ∀ i, g • r i = r (π i) := by
    intro g
    have hmap : ∀ i : Fin p, ∃ j : Fin p, g • r i = r j := by
      intro i
      have hroot : g (rL i) ∈ FL.roots := by
        rw [hFL_def, Polynomial.mem_roots ((FZ_monic hp.pos).map _).ne_zero,
          Polynomial.IsRoot.def, ← hFL_def, hFL_eq, Polynomial.eval_map_algebraMap,
          Polynomial.aeval_algHom_apply]
        have h0 : Polynomial.aeval (rL i) (f p) = 0 := by
          rw [← Polynomial.eval_map_algebraMap, ← hFL_eq]
          exact Polynomial.isRoot_of_mem_roots (hrL_mem i)
        rw [h0, map_zero]
      obtain ⟨j, hj⟩ := eFin.surjective ⟨g (rL i), Multiset.mem_toFinset.mpr hroot⟩
      refine ⟨j, NumberField.RingOfIntegers.coe_injective ?_⟩
      have hgal : (algebraMap (NumberField.RingOfIntegers L) L) (g • r i) = g (rL i) :=
        algebraMap_galRestrict_apply ℤ g (r i)
      rw [hgal]
      exact (congrArg Subtype.val hj).symm
    choose fn hfn using hmap
    have hinj : Function.Injective fn := by
      intro i1 i2 h
      have h1 := hfn i1
      have h2 := hfn i2
      rw [h, ← h2] at h1
      exact hr_inj (MulAction.injective g h1)
    exact ⟨Equiv.ofBijective fn ((Fintype.bijective_iff_injective_and_card fn).mpr ⟨hinj, rfl⟩),
      hfn⟩
  obtain ⟨τ, hτ⟩ := hperm σ
  -- reduction modulo Q
  let k := NumberField.RingOfIntegers L ⧸ Q
  let : Field k := Ideal.Quotient.field Q
  let qm : NumberField.RingOfIntegers L →+* k := Ideal.Quotient.mk Q
  let φ : ZMod q →+* k :=
    (algebraMap (ℤ ⧸ P0) k).comp (Int.quotientSpanNatEquivZMod q).symm.toRingHom
  have _ : CharP k q := charP_of_injective_ringHom φ.injective q
  have hF_int_prod : (FZ p).map (algebraMap ℤ (NumberField.RingOfIntegers L)) =
      ∏ i : Fin p, (X - C (r i)) := by
    apply Polynomial.map_injective (algebraMap (NumberField.RingOfIntegers L) L)
      NumberField.RingOfIntegers.coe_injective
    rw [Polynomial.map_map, Polynomial.map_prod]
    have hcm : (algebraMap (NumberField.RingOfIntegers L) L).comp
        (algebraMap ℤ (NumberField.RingOfIntegers L)) = algebraMap ℤ L := rfl
    have hFL_prod' : (FZ p).map (algebraMap ℤ L) =
        ∏ i : Fin p, (X - C (algebraMap (NumberField.RingOfIntegers L) L (r i))) := hFL_prod
    rw [hcm, hFL_prod']
    refine Finset.prod_congr rfl fun i _ => by simp
  have hk_prod : (FZ p).map (Int.castRingHom k) = ∏ i : Fin p, (X - C (qm (r i))) := by
    have hcomp : Int.castRingHom k = qm.comp (algebraMap ℤ (NumberField.RingOfIntegers L)) :=
      RingHom.ext_int _ _
    rw [hcomp, ← Polynomial.map_map, hF_int_prod, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => by simp
  have htau_q : ∀ i : Fin p, qm (r (τ i)) = (qm (r i)) ^ q := by
    intro i
    rw [← hτ i, ← sub_eq_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hσ_frob (r i))
  let y : Fin p → k := fun i => qm (r i)
  have hy_frob : ∀ i, y (τ i) = y i ^ q := htau_q
  have hk_prod' : (FZ p).map (Int.castRingHom k) = ∏ i : Fin p, (X - C (y i)) := hk_prod
  -- distinct reductions of the roots
  have hy_inj : Function.Injective y := by
    intro i j hij
    by_contra hne
    have hj : j ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨fun h => hne h.symm, Finset.mem_univ j⟩
    have h1 : (∏ l : Fin p, (X - C (y l))) =
        (X - C (y i)) * ∏ l ∈ Finset.univ.erase i, (X - C (y l)) :=
      (Finset.mul_prod_erase Finset.univ (fun l => X - C (y l)) (Finset.mem_univ i)).symm
    have h2 : (∏ l ∈ Finset.univ.erase i, (X - C (y l))) =
        (X - C (y j)) * ∏ l ∈ (Finset.univ.erase i).erase j, (X - C (y l)) :=
      (Finset.mul_prod_erase (Finset.univ.erase i) (fun l => X - C (y l)) hj).symm
    apply hsep k (y i) (∏ l ∈ (Finset.univ.erase i).erase j, (X - C (y l)))
    rw [hk_prod', h1, h2, ← hij]
    ring
  have hy_root : ∀ i, ((FZ p).map (Int.castRingHom k)).eval (y i) = 0 := by
    intro i
    rw [hk_prod', Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hFk : ((FZ p).map (Int.castRingHom (ZMod q))).map φ = (FZ p).map (Int.castRingHom k) := by
    rw [Polynomial.map_map,
      RingHom.ext_int (φ.comp (Int.castRingHom (ZMod q))) (Int.castRingHom k)]
  have heval_phi : ∀ a : ZMod q, ((FZ p).map (Int.castRingHom k)).eval (φ a) =
      φ (((FZ p).map (Int.castRingHom (ZMod q))).eval a) := by
    intro a
    rw [← hFk, Polynomial.eval_map, Polynomial.eval₂_hom]
  have hφ_pow : ∀ a : ZMod q, φ a ^ q = φ a := fun a => by rw [← map_pow, ZMod.pow_card]
  have hfix_val : ∀ z : k, z ^ q = z → ∃ a : ZMod q, φ a = z := by
    intro z hz
    have hpoly := congrArg (fun P : (ZMod q)[X] => (P.map φ).eval z) (prod_univ_X_sub_C q)
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C,
      Polynomial.eval_prod, eval_sub, eval_pow, eval_X, eval_C] at hpoly
    rw [hz, sub_self, Finset.prod_eq_zero_iff] at hpoly
    obtain ⟨a, _, ha⟩ := hpoly
    exact ⟨a, (sub_eq_zero.mp ha).symm⟩
  -- the roots fixed by Frobenius
  let T : Finset (Fin p) := Finset.univ.filter (fun i => y i ^ q = y i)
  have hT_fix : ∀ i ∈ T, τ i = i := by
    intro i hi
    have hi' : y i ^ q = y i := (Finset.mem_filter.mp hi).2
    apply hy_inj
    rw [hy_frob i, hi']
  have hdisj : Disjoint τ.support T := by
    rw [Finset.disjoint_left]
    intro i hS hT
    exact (Equiv.Perm.mem_support.mp hS) (hT_fix i hT)
  have hST : τ.support.card + T.card ≤ p := by
    rw [← Finset.card_union_of_disjoint hdisj]
    have hle := Finset.card_le_card (Finset.subset_univ (τ.support ∪ T))
    rw [Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  have hroot_k : ∀ a : ZMod q, ∃ i : Fin p, a ∈ R → y i = φ a := by
    intro a
    by_cases ha : a ∈ R
    · have h0 : ((FZ p).map (Int.castRingHom k)).eval (φ a) = 0 := by
        rw [heval_phi, hroots' a ha, map_zero]
      rw [hk_prod', Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h0
      obtain ⟨i, _, hi⟩ := h0
      refine ⟨i, fun _ => ?_⟩
      simp only [eval_sub, eval_X, eval_C] at hi
      exact (sub_eq_zero.mp hi).symm
    · exact ⟨⟨0, hp.pos⟩, fun h => absurd h ha⟩
  choose g hg using hroot_k
  have hRT : R.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro a ha
      have ha' : a ∈ R := Finset.mem_coe.mp ha
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      show y (g a) ^ q = y (g a)
      rw [hg a ha', hφ_pow]
    · intro a1 ha1 a2 ha2 h12
      apply φ.injective
      rw [← hg a1 (Finset.mem_coe.mp ha1), ← hg a2 (Finset.mem_coe.mp ha2), h12]
  have hτ_ne : τ ≠ 1 := by
    intro h1
    have hall : ∀ i, y i ^ q = y i := by
      intro i
      have hi := hy_frob i
      rw [h1, Equiv.Perm.one_apply] at hi
      exact hi.symm
    have hval : ∀ i, ∃ a : ZMod q, φ a = y i := fun i => hfix_val (y i) (hall i)
    choose h hh using hval
    have hle : (Finset.univ : Finset (Fin p)).card ≤ R.card := by
      refine Finset.card_le_card_of_injOn h ?_ ?_
      · intro i _
        apply Finset.mem_coe.mpr
        apply hroots
        apply φ.injective
        rw [map_zero, ← heval_phi, hh i]
        exact hy_root i
      · intro i1 _ i2 _ h12
        apply hy_inj
        rw [← hh i1, ← hh i2, h12]
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  have h2 : 2 ≤ τ.support.card := Equiv.Perm.two_le_card_support_of_ne_one hτ_ne
  have hcard2 : τ.support.card = 2 := by omega
  obtain ⟨a, b, hab, hτab⟩ := Equiv.Perm.card_support_eq_two.mp hcard2
  -- transport the transposition to the roots in the splitting field
  have hmem : ∀ i, rL i ∈ (f p).rootSet L := by
    intro i
    rw [Polynomial.mem_rootSet']
    refine ⟨?_, ?_⟩
    · rw [← hFL_eq]
      exact hFL_ne
    · rw [← Polynomial.eval_map_algebraMap, ← hFL_eq]
      exact Polynomial.isRoot_of_mem_roots (hrL_mem i)
  let e : Fin p → (f p).rootSet L := fun i => ⟨rL i, hmem i⟩
  have he_inj : Function.Injective e := by
    intro i j hij
    have h1 : (e i : L) = (e j : L) := congrArg (fun y : (f p).rootSet L => (y : L)) hij
    exact hrL_inj h1
  have he_surj : Function.Surjective e := by
    intro x
    have hx : Polynomial.aeval (x : L) (f p) = 0 := (Polynomial.mem_rootSet'.mp x.2).2
    have hroot : (x : L) ∈ FL.roots := by
      rw [Polynomial.mem_roots hFL_ne, Polynomial.IsRoot.def, hFL_eq,
        Polynomial.eval_map_algebraMap]
      exact hx
    obtain ⟨j, hj⟩ := eFin.surjective ⟨(x : L), Multiset.mem_toFinset.mpr hroot⟩
    have hv : rL j = (x : L) := congrArg Subtype.val hj
    exact ⟨j, Subtype.ext hv⟩
  refine ⟨Gal.restrict (f p) L σ, e a, e b, he_inj.ne hab, ?_⟩
  refine Equiv.ext fun x => ?_
  obtain ⟨i, rfl⟩ := he_surj x
  rw [he_inj.swap_apply a b i, ← hτab]
  apply Subtype.ext
  have hσi : (algebraMap (NumberField.RingOfIntegers L) L) (σ • r i) = σ (rL i) :=
    algebraMap_galRestrict_apply ℤ σ (r i)
  rw [hτ i] at hσi
  exact (Gal.galActionHom_restrict (p := f p) (E := L) σ (e i)).trans hσi.symm

/-! ### Concrete data -/

lemma FZ2_map (R : Type*) [CommRing R] :
    (FZ 2).map (Int.castRingHom R) = X * (X - 1) + 1 := by
  rw [FZ_map]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, Nat.cast_one,
    one_mul, sub_zero]

lemma FZ3_map (R : Type*) [CommRing R] :
    (FZ 3).map (Int.castRingHom R) = X * (X - 1) * (X - 2) + 1 := by
  rw [FZ_map]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, one_mul, sub_zero]

lemma FZ5_map (R : Type*) [CommRing R] :
    (FZ 5).map (Int.castRingHom R) = X * (X - 1) * (X - 2) * (X - 3) * (X - 4) + 1 := by
  rw [FZ_map]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, one_mul, sub_zero]

lemma eval2 (R : Type*) [CommRing R] (a : R) :
    ((FZ 2).map (Int.castRingHom R)).eval a = a * (a - 1) + 1 := by
  rw [FZ2_map]
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_one]

lemma eval3 (R : Type*) [CommRing R] (a : R) :
    ((FZ 3).map (Int.castRingHom R)).eval a = a * (a - 1) * (a - 2) + 1 := by
  rw [FZ3_map]
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_one, eval_ofNat]

lemma eval5 (R : Type*) [CommRing R] (a : R) :
    ((FZ 5).map (Int.castRingHom R)).eval a =
      a * (a - 1) * (a - 2) * (a - 3) * (a - 4) + 1 := by
  rw [FZ5_map]
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_one, eval_ofNat]

theorem sep2 : ∀ (k : Type) [Field k] [CharP k 2] (y : k) (H : k[X]),
    (FZ 2).map (Int.castRingHom k) = (X - C y) ^ 2 * H → False := by
  intro k _ _ y H heq
  have hE : y * (y - 1) + 1 = 0 := by
    have h := congrArg (Polynomial.eval y) heq
    rw [eval2] at h
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h
    linear_combination h
  rw [FZ2_map] at heq
  have hEC : C y * (C y - 1) + 1 = (0 : k[X]) := by
    have h := congrArg (fun z : k => (C z : k[X])) hE
    simp only [map_add, map_mul, map_sub, map_one, map_zero] at h
    linear_combination h
  have hpoly : (X - C y) * ((X - C y) * (H - 1) - (2 * C y - 1)) = 0 := by
    linear_combination (-1 : k[X]) * heq + hEC
  have hfac : (X - C y) * (H - 1) - (2 * C y - 1) = 0 :=
    (mul_eq_zero.mp hpoly).resolve_left (X_sub_C_ne_zero y)
  have hE' : 2 * y - 1 = 0 := by
    have h := congrArg (Polynomial.eval y) hfac
    simp only [eval_sub, eval_mul, eval_X, eval_C, eval_one, eval_ofNat, eval_zero] at h
    linear_combination -h
  have hD : ((3 : ℕ) : k) = 0 := by
    push_cast
    linear_combination (4 : k) * hE + (1 - 2 * y) * hE'
  rw [CharP.cast_eq_zero_iff k 2] at hD
  omega

theorem sep3 : ∀ (k : Type) [Field k] [CharP k 5] (y : k) (H : k[X]),
    (FZ 3).map (Int.castRingHom k) = (X - C y) ^ 2 * H → False := by
  intro k _ _ y H heq
  have hE : y * (y - 1) * (y - 2) + 1 = 0 := by
    have h := congrArg (Polynomial.eval y) heq
    rw [eval3] at h
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h
    linear_combination h
  rw [FZ3_map] at heq
  have hEC : C y * (C y - 1) * (C y - 2) + 1 = (0 : k[X]) := by
    have h := congrArg (fun z : k => (C z : k[X])) hE
    simp only [map_add, map_mul, map_sub, map_one, map_ofNat, map_zero] at h
    linear_combination h
  have hpoly : (X - C y) * ((X - C y) * (H - (X + 2 * C y - 3)) -
      (3 * C y ^ 2 - 6 * C y + 2)) = 0 := by
    linear_combination (-1 : k[X]) * heq + hEC
  have hfac : (X - C y) * (H - (X + 2 * C y - 3)) - (3 * C y ^ 2 - 6 * C y + 2) = 0 :=
    (mul_eq_zero.mp hpoly).resolve_left (X_sub_C_ne_zero y)
  have hE' : 3 * y ^ 2 - 6 * y + 2 = 0 := by
    have h := congrArg (Polynomial.eval y) hfac
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat,
      eval_zero] at h
    linear_combination -h
  have hD : ((23 : ℕ) : k) = 0 := by
    push_cast
    linear_combination (9 + 18 * y) * hE + (7 + 3 * y - 6 * y ^ 2) * hE'
  rw [CharP.cast_eq_zero_iff k 5] at hD
  omega

theorem sep5 : ∀ (k : Type) [Field k] [CharP k 79] (y : k) (H : k[X]),
    (FZ 5).map (Int.castRingHom k) = (X - C y) ^ 2 * H → False := by
  intro k _ _ y H heq
  have hE : y * (y - 1) * (y - 2) * (y - 3) * (y - 4) + 1 = 0 := by
    have h := congrArg (Polynomial.eval y) heq
    rw [eval5] at h
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h
    linear_combination h
  rw [FZ5_map] at heq
  have hEC : C y * (C y - 1) * (C y - 2) * (C y - 3) * (C y - 4) + 1 = (0 : k[X]) := by
    have h := congrArg (fun z : k => (C z : k[X])) hE
    simp only [map_add, map_mul, map_sub, map_one, map_ofNat, map_zero] at h
    linear_combination h
  have hpoly : (X - C y) * ((X - C y) * (H - ((X ^ 3 + 2 * X ^ 2 * C y + 3 * X * C y ^ 2 +
      4 * C y ^ 3) - 10 * (X ^ 2 + 2 * X * C y + 3 * C y ^ 2) + 35 * (X + 2 * C y) - 50)) -
      (5 * C y ^ 4 - 40 * C y ^ 3 + 105 * C y ^ 2 - 100 * C y + 24)) = 0 := by
    linear_combination (-1 : k[X]) * heq + hEC
  have hfac : (X - C y) * (H - ((X ^ 3 + 2 * X ^ 2 * C y + 3 * X * C y ^ 2 +
      4 * C y ^ 3) - 10 * (X ^ 2 + 2 * X * C y + 3 * C y ^ 2) + 35 * (X + 2 * C y) - 50)) -
      (5 * C y ^ 4 - 40 * C y ^ 3 + 105 * C y ^ 2 - 100 * C y + 24) = 0 :=
    (mul_eq_zero.mp hpoly).resolve_left (X_sub_C_ne_zero y)
  have hE' : 5 * y ^ 4 - 40 * y ^ 3 + 105 * y ^ 2 - 100 * y + 24 = 0 := by
    have h := congrArg (Polynomial.eval y) hfac
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat,
      eval_zero] at h
    linear_combination -h
  have hD : ((38569 : ℕ) : k) = 0 := by
    push_cast
    linear_combination (144025 - 475400 * y + 279400 * y ^ 2 - 44150 * y ^ 3) * hE +
      (-4394 - 142525 * y + 189180 * y ^ 2 - 73540 * y ^ 3 + 8830 * y ^ 4) * hE'
  rw [CharP.cast_eq_zero_iff k 79] at hD
  omega

theorem swap2 : letI : Fact (((f 2).map (algebraMap ℚ (f 2).SplittingField)).Splits) :=
      ⟨SplittingField.splits (f 2)⟩
    ∃ σ : (f 2).Gal, (Gal.galActionHom (f 2) (f 2).SplittingField σ).IsSwap := by
  refine core 2 2 Nat.prime_two Nat.prime_two ∅ (by simp) sep2 ?_ ?_
  · intro a ha
    rw [eval2] at ha
    exact absurd ha ((by decide : ∀ b : ZMod 2, b * (b - 1) + 1 ≠ 0) a)
  · intro a ha
    simp at ha

theorem swap3 : letI : Fact (((f 3).map (algebraMap ℚ (f 3).SplittingField)).Splits) :=
      ⟨SplittingField.splits (f 3)⟩
    ∃ σ : (f 3).Gal, (Gal.galActionHom (f 3) (f 3).SplittingField σ).IsSwap := by
  refine core 3 5 Nat.prime_three (by norm_num) {4} (by decide) sep3 ?_ ?_
  · intro a ha
    rw [eval3] at ha
    have h4 : a = 4 :=
      (by decide : ∀ b : ZMod 5, b * (b - 1) * (b - 2) + 1 = 0 → b = 4) a ha
    rw [h4]
    exact Finset.mem_singleton_self 4
  · intro a ha
    rw [Finset.mem_singleton] at ha
    rw [ha, eval3]
    decide

theorem swap5 : letI : Fact (((f 5).map (algebraMap ℚ (f 5).SplittingField)).Splits) :=
      ⟨SplittingField.splits (f 5)⟩
    ∃ σ : (f 5).Gal, (Gal.galActionHom (f 5) (f 5).SplittingField σ).IsSwap := by
  refine core 5 79 (by norm_num) (by norm_num) {26, 61, 69} (by decide +kernel) sep5 ?_ ?_
  · intro a ha
    rw [eval5] at ha
    have h3 : a = 26 ∨ a = 61 ∨ a = 69 :=
      (by decide +kernel : ∀ b : ZMod 79,
        b * (b - 1) * (b - 2) * (b - 3) * (b - 4) + 1 = 0 → b = 26 ∨ b = 61 ∨ b = 69) a ha
    rcases h3 with h3 | h3 | h3 <;> rw [h3] <;> decide +kernel
  · intro a ha
    rw [eval5]
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | ha | ha <;> rw [ha] <;> decide +kernel

end OMAW_mo514611H3

theorem OMA.solution : OMA.R_mo_514611_R1_H2_R1.H3 := by
  unfold OMA.R_mo_514611_R1_H2_R1.H3
  intro p hp hp7
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact OMAW_mo514611H3.swap2
  · exact OMAW_mo514611H3.swap3
  · exact absurd hp (by norm_num)
  · exact OMAW_mo514611H3.swap5
  · exact absurd hp (by norm_num)
