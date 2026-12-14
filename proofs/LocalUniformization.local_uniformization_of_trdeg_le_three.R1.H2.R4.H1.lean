import OMAReductions.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R1_H2_R4

-- Step LocalUniformization.local_uniformization_of_trdeg_le_three.R1.H2.R4.H1:
-- non-rational transcendence-degree-one function fields in positive characteristic.
-- Credit: @MBimrose
-- Mathematical source: V. Cossart and O. Piltant, Resolution of singularities of
-- arithmetical threefolds, J. Algebra 529 (2019), 268--535, Theorem 1.1
-- (the dimension-one case); the formal argument uses finite normalization.
-- Builds on reductions/LocalUniformization.local_uniformization_of_trdeg_le_three.R2.lean
-- (lefttosolve main). Its all-characteristics trdeg <= 1 theorem closes this leaf
-- regardless of the non-rationality hypothesis.


/-!
Reduce to nontrivial valuations with algebraic residue fields in relative
transcendence degrees two and three, over countable fields. Lifts of a residue
transcendence basis enlarge the base inside the valuation ring, and adjoining
the lifts to a smaller affine model preserves the local ring at the centre.
Finite normalization gives local uniformization for curves in every characteristic;
for inseparable extensions, finiteness follows from freeness under Frobenius.

The field transport, countable descent and separable base change arguments are adapted
from the reference reduction R1 and inlined for a standalone check.
-/

namespace LocalUniformizationHelpers

open IsLocalRing ValuationSubring
open scoped IntermediateField.algebraAdjoinAdjoin nonZeroDivisors

section

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- A valuation subring containing the base of an algebraic field extension is the whole field. -/
theorem valuation_is_top_of_algebraic [Algebra.IsAlgebraic k F] (O : ValuationSubring F)
    (hk : ∀ x : k, algebraMap k F x ∈ O) : O = ⊤ := by
  let : Algebra k O := ((algebraMap k F).codRestrict O hk).toAlgebra
  have : IsScalarTower k O F := IsScalarTower.of_algebraMap_eq' rfl
  rw [_root_.eq_top_iff]
  intro x _
  have hx : IsIntegral O x := (Algebra.IsAlgebraic.isAlgebraic (R := k) x).isIntegral.tower_top
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff F).mp (inferInstance : IsIntegrallyClosed O) hx
  exact hy ▸ y.property

/-- Algebraic function fields have local uniformization even over imperfect ground fields. -/
theorem uniformization_of_algebraic [Algebra.EssFiniteType k F] [Algebra.IsAlgebraic k F]
    (O : ValuationSubring F) (hk : ∀ x : k, algebraMap k F x ∈ O) :
    O.HasLocalUniformization k := by
  rw [valuation_is_top_of_algebraic O hk]
  let e : (⊤ : Subalgebra k F) ≃ₐ[k] F := Subalgebra.topEquiv
  have : Module.Finite k F := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : Module.Finite k (⊤ : Subalgebra k F) := Module.Finite.equiv e.symm.toLinearEquiv
  have : Algebra.FiniteType k (⊤ : Subalgebra k F) := Module.Finite.finiteType _
  have : IsFractionRing (⊤ : Subalgebra k F) F :=
    IsFractionRing.of_field _ _ fun x => ⟨e.symm x, 1, by
      change x = e (e.symm x) / 1
      rw [e.apply_symm_apply, div_one]⟩
  exact LocalUniformization.hasLocalUniformization_top (⊤ : Subalgebra k F)

/-- Uniformization over a finitely generated field of units descends to the original base.
The smaller affine model is obtained by taking its generators together with generators of
the field of units. The two local rings at the valuation centre are isomorphic. -/
theorem uniformization_of_finite_curve_normalization (O : ValuationSubring F)
    (hk : ∀ c : k, algebraMap k F c ∈ O)
    (t : F) (ht : Transcendental k t) (htO : t ∈ O)
    [FiniteDimensional (IntermediateField.adjoin k ({t} : Set F)) F]
    (hf : Module.Finite (Algebra.adjoin k ({t} : Set F))
      (integralClosure (Algebra.adjoin k ({t} : Set F)) F)) :
    O.HasLocalUniformization k := by
  let A := Algebra.adjoin k ({t} : Set F)
  let K := IntermediateField.adjoin k ({t} : Set F)
  let B := integralClosure A F
  have : Module.Finite A B := hf
  let ep : Polynomial k ≃ₐ[k] A := Polynomial.algEquivOfTranscendental k t ht
  have : IsPrincipalIdealRing A :=
    IsPrincipalIdealRing.of_surjective ep.toRingHom ep.surjective
  have hAO (a : A) : (a : F) ∈ O := by
    refine Algebra.adjoin_induction ?_ hk ?_ ?_ a.property
    · simpa only [Set.mem_singleton_iff, forall_eq] using htO
    · exact fun _ _ _ _ => add_mem
    · exact fun _ _ _ _ => mul_mem
  let : Algebra A O := ((A.val.toRingHom).codRestrict O hAO).toAlgebra
  have : IsScalarTower A O F := IsScalarTower.of_algebraMap_eq' rfl
  have hBO (b : B) : (b : F) ∈ O := by
    have hb : IsIntegral O (b : F) := b.property.tower_top
    obtain ⟨v, e⟩ := (isIntegrallyClosed_iff F).mp (inferInstance : IsIntegrallyClosed O) hb
    exact e ▸ v.property
  have hBF : IsFractionRing B F :=
    IsIntegralClosure.isFractionRing_of_finite_extension A K F B
  have hn : IsNoetherianRing B :=
    isNoetherianRing_iff.mpr (isNoetherian_of_tower A (inferInstance : IsNoetherian A B))
  have hdim : Ring.DimensionLEOne B := Ring.DimensionLEOne.of_isIntegral A B
  have hic : IsIntegrallyClosed B := integralClosure.isIntegrallyClosedOfFiniteExtension K
  have : IsDedekindRing B :=
    (isDedekindRing_iff B F).mpr ⟨hn, hdim, (isIntegrallyClosed_iff F).mp hic⟩
  let Bk := B.restrictScalars k
  have hBk : ∀ b : Bk, (b : F) ∈ O := hBO
  have hAkft : Algebra.FiniteType k A := Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton t)
  have hBft : Algebra.FiniteType k B :=
    Algebra.FiniteType.trans hAkft (Module.Finite.finiteType B)
  have : Algebra.FiniteType k Bk := hBft
  have : IsFractionRing Bk F := hBF
  have : IsRegularRing Bk := (inferInstance : IsRegularRing B)
  exact O.hasLocalUniformization_of_isRegularRing Bk hBk

/-- In transcendence degree one, a valuation subring contains a transcendental
element over which its function field is finite. -/
theorem exists_finite_over_transcendental_in_of_trdeg_one [Algebra.EssFiniteType k F]
    (O : ValuationSubring F) (hd : Algebra.trdeg k F = 1) :
    ∃ t : F, t ∈ O ∧ Transcendental k t ∧
      FiniteDimensional (IntermediateField.adjoin k ({t} : Set F)) F := by
  have : Algebra.Transcendental k F := trdeg_ne_zero_iff.mp (by rw [hd]; exact one_ne_zero)
  obtain ⟨y, hy⟩ := Algebra.Transcendental.transcendental (R := k) (A := F)
  obtain ⟨t, htO, ht⟩ : ∃ t : F, t ∈ O ∧ Transcendental k t := by
    rcases O.mem_or_inv_mem y with h | h
    · exact ⟨y, h, hy⟩
    · exact ⟨y⁻¹, h, fun hAlg => hy (IsAlgebraic.inv_iff.mp hAlg)⟩
  let f : PUnit.{u_2 + 1} → F := fun _ => t
  have hind : AlgebraicIndependent k f := algebraicIndependent_unique_type_iff.mpr ht
  have hbas : IsTranscendenceBasis k f := hind.isTranscendenceBasis_of_trdeg_le_of_finite (by
    rw [hd, Cardinal.mk_punit])
  have hrange : Set.range f = {t} := by ext z; simp [f]
  let K := IntermediateField.adjoin k ({t} : Set F)
  have : Algebra.IsAlgebraic K F := Eq.mp
    (congrArg (fun U : Set F => Algebra.IsAlgebraic (IntermediateField.adjoin k U) F) hrange)
    hbas.isAlgebraic_field
  have : Algebra.EssFiniteType K F := Algebra.EssFiniteType.of_comp k K F
  exact ⟨t, htO, ht, Algebra.finite_of_essFiniteType_of_isAlgebraic⟩

end
end LocalUniformizationHelpers

namespace LocalUniformizationHelpers

open Polynomial Module
open scoped Polynomial nonZeroDivisors

/-- A finite rank submodule of a free module over a Noetherian domain is finite.
Only finitely many coordinates of the free module can appear on a maximal independent set. -/
theorem finite_of_finite_rank_of_injective_free {R M N : Type*}
    [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Free R N]
    (j : M →ₗ[R] N) (hj : Function.Injective j) (hrk : Module.rank R M < Cardinal.aleph0) :
    Module.Finite R M := by
  classical
  let b := Module.Free.chooseBasis R N
  let f := b.repr.toLinearMap.comp j
  have hf : Function.Injective f := b.repr.injective.comp hj
  obtain ⟨s, hs, hmax⟩ := exists_maximal_linearIndepOn R (id : M → M)
  have hsf : s.Finite := Set.finite_coe_iff.mp
    (Cardinal.mk_lt_aleph0_iff.mp (hs.cardinal_le_rank.trans_lt hrk))
  let t : Set (Module.Free.ChooseBasisIndex R N) := ⋃ x ∈ s, ↑(f x).support
  have htf : t.Finite := hsf.biUnion fun x _ => (f x).support.finite_toSet
  have hst : Submodule.span R (id '' s) ≤
      (Finsupp.supported R R t).comap f := Submodule.span_le.mpr <| by
    rintro _ ⟨x, hx, rfl⟩
    change (↑(f x).support : Set (Module.Free.ChooseBasisIndex R N)) ⊆ t
    exact Set.subset_biUnion_of_mem
      (u := fun m => (↑(f m).support : Set (Module.Free.ChooseBasisIndex R N))) hx
  have hall (x : M) : f x ∈ Finsupp.supported R R t := by
    by_cases hx : x ∈ s
    · exact hst (Submodule.subset_span ⟨x, hx, rfl⟩)
    · obtain ⟨r, hr, h⟩ := hmax x hx
      have h' : r • f x ∈ Finsupp.supported R R t := by
        rw [← map_smul]
        exact hst h
      rw [Finsupp.mem_supported'] at h' ⊢
      intro i hi
      exact (mul_eq_zero.mp (h' i hi)).resolve_left hr
  have : Finite t := htf.to_subtype
  let T := Finsupp.supported R R t
  have : Module.Finite R T :=
    Module.Finite.equiv (Finsupp.supportedEquivFinsupp t).symm
  have : IsNoetherian R T := isNoetherian_of_isNoetherianRing_of_finite R T
  exact Module.Finite.of_injective (f.codRestrict T hall) fun x y h => hf (congrArg Subtype.val h)

/-- A polynomial ring over any field of exponential characteristic p is free when
scalars act by their p ^ e-th powers. The basis uses representatives of exponents
modulo p ^ e and a basis for the ground field with its twisted scalar action. -/
theorem polynomial_free_frobenius (k : Type*) [Field k] (p e : ℕ) [ExpChar k p] :
    @Module.Free k[X] k[X] _ _ (Module.compHom k[X] (iterateFrobenius k[X] p e)) := by
  classical
  let m₀ : Module k k := inferInstance
  let mk : Module k k := Module.compHom k (iterateFrobenius k p e)
  let mP : Module k[X] k[X] := Module.compHom k[X] (iterateFrobenius k[X] p e)
  let : SMul k k := mk.toSMul
  let : Module k k := mk
  let : SMul k[X] k[X] := mP.toSMul
  let : Module k[X] k[X] := mP
  let b := Module.Free.chooseBasis k k
  let ι := Module.Free.ChooseBasisIndex k k
  let q := p ^ e
  have hq : 0 < q := expChar_pow_pos k p e
  let v : Fin q × ι → k[X] := fun ij => monomial ij.1 (b ij.2)
  have hsmul (a c : k) : a • c = iterateFrobenius k p e a * c := rfl
  have hsmulP (a c : k[X]) : a • c = a ^ q * c := rfl
  have hpow (P : k[X]) (d : ℕ) :
      (P ^ q).coeff d =
        if q ∣ d then iterateFrobenius k p e (P.coeff (d / q)) else 0 := by
    rw [← map_iterateFrobenius_expand p P e, coeff_map, coeff_expand hq]
    split_ifs <;> simp
  have hspan : ⊤ ≤ Submodule.span k[X] (Set.range v) := by
    intro P _
    induction P using Polynomial.induction_on' with
    | add P Q hp hQ => exact add_mem (hp Submodule.mem_top) (hQ Submodule.mem_top)
    | monomial n a =>
      let j : Fin q := ⟨n % q, Nat.mod_lt n hq⟩
      have hsum : ∑ i ∈ (b.repr a).support, b.repr a i • b i = a := by
        simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr (x := a)
      have hn : n / q * q + (j : ℕ) = n := by
        simpa [j, Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div n q
      have hrepr :
          (∑ i ∈ (b.repr a).support, (monomial (n / q) (b.repr a i)) • v (j, i)) =
            monomial n a := by
        conv_rhs => rw [← hsum, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hsmulP, monomial_pow, show v (j, i) = monomial (j : ℕ) (b i) from rfl,
          monomial_mul_monomial, hn, hsmul]
        rfl
      rw [← hrepr]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self (j, i)))
  have hind : LinearIndependent k[X] v := by
    rw [linearIndependent_iff']
    intro s a H w hw
    ext m
    let d := m * q + (w.1 : ℕ)
    let proj : k[X] → k := fun P => b.coord w.2 (P.coeff d)
    have hproj (z : Fin q × ι) : proj (a z • v z) = if z = w then (a w).coeff m else 0 := by
      dsimp only [proj]
      rw [hsmulP, show v z = monomial (z.1 : ℕ) (b z.2) from rfl]
      by_cases hm : (z.1 : ℕ) ≤ d
      · rw [← Nat.sub_add_cancel hm, coeff_mul_monomial, hpow]
        by_cases hz : z.1 = w.1
        · have hd : d - (z.1 : ℕ) = m * q := by simp [d, hz]
          rw [hd, if_pos (dvd_mul_left q m), Nat.mul_div_cancel _ hq]
          have hl (c : k) : b.coord w.2 (c • b z.2) = c * b.coord w.2 (b z.2) :=
            @LinearMap.map_smul k k k _ _ _ mk m₀ (b.coord w.2) c (b z.2)
          rw [← hsmul, hl]
          by_cases hi : z.2 = w.2
          · have e : z = w := Prod.ext hz hi
            subst z
            simp
          · have hne : z ≠ w := fun h => hi (congrArg Prod.snd h)
            rw [if_neg hne, b.coord_apply]
            simp [hi]
        · have hne : z ≠ w := fun h => hz (congrArg Prod.fst h)
          have hnd : ¬ q ∣ d - (z.1 : ℕ) := by
            intro hd
            apply hz
            apply Fin.ext
            have EqD : d % q = (z.1 : ℕ) % q := by
              conv_lhs => rw [← Nat.sub_add_cancel hm]
              rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod]
            simpa [d, Nat.mod_eq_of_lt w.1.isLt, Nat.mod_eq_of_lt z.1.isLt] using EqD.symm
          rw [if_neg hnd, if_neg hne, zero_mul, map_zero]
      · have hne : z ≠ w := by rintro rfl; exact hm (Nat.le_add_left _ _)
        rw [if_neg hne, ← C_mul_X_pow_eq_monomial, ← mul_assoc, coeff_mul_X_pow']
        simp [hm]
    have hp := congrArg proj H
    have hp' : (∑ z ∈ s, proj (a z • v z)) = 0 := by
      simpa only [proj, finsetSum_coeff, map_sum, coeff_zero, map_zero] using hp
    simp only [hproj, Finset.sum_ite_eq', hw, if_true, coeff_zero] at hp' ⊢
    exact hp'
  exact Module.Free.of_basis (Basis.mk hind hspan)

/-- If a principal ideal domain is free under each iterate of Frobenius, its integral closure
in a finite extension of its fraction field is finite. Frobenius sends the closure into the
normalization in the maximal separable subfield. -/
theorem normalization_finite_of_frobenius_free (A K F : Type*) [CommRing A]
    [IsDomain A] [IsPrincipalIdealRing A] [Field K] [Field F] [Algebra A K] [IsFractionRing A K]
    [Algebra A F] [Algebra K F] [IsScalarTower A K F] [FiniteDimensional K F]
    (p : ℕ) [ExpChar A p]
    (h : ∀ e, @Module.Free A A _ _ (Module.compHom A (iterateFrobenius A p e))) :
    Module.Finite A (integralClosure A F) := by
  let L := separableClosure K F
  let B := integralClosure A F
  let : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq' rfl
  have hALF : IsScalarTower A L F := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A K F]
    rfl
  let C := integralClosure A L
  have hAinj : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr hAinj
  have : ExpChar L p := expChar_of_injective_ringHom hAinj p
  have : FiniteDimensional L F := Module.Finite.of_restrictScalars_finite K L F
  have hfreeC : Module.Free A C := IsIntegralClosure.module_free A K L C
  let e := IsPurelyInseparable.exponent L F
  let φ := IsPurelyInseparable.iterateFrobenius L F p (le_refl e)
  have hφ (x : F) : algebraMap L F (φ x) = x ^ p ^ e :=
    IsPurelyInseparable.algebraMap_iterateFrobenius L p (le_refl e) x
  let A' := ULift.{0} A
  let er : A ≃+* A' := ULift.ringEquiv.symm
  let r : A →+* A' := er.toRingHom.comp (iterateFrobenius A p e)
  let a1 : Algebra A A' := r.toAlgebra
  let : Algebra A A' := a1
  let : SMul A A' := a1.toSMul
  let : Module A A' := Algebra.toModule
  let s : A' →+* C := (algebraMap A C).comp er.symm.toRingHom
  let a2 : Algebra A' C := s.toAlgebra
  let : Algebra A' C := a2
  let : SMul A' C := a2.toSMul
  let : Module A' C := Algebra.toModule
  have hFreeA' : Module.Free A A' := by
    let : Module A A := Module.compHom A (iterateFrobenius A p e)
    have : Module.Free A A := h e
    let f : A ≃ₗ[A] A' :=
      { toAddEquiv := er.toAddEquiv
        map_smul' := fun a b => rfl }
    exact Module.Free.of_equiv f
  have hFreeC' : Module.Free A' C := by
    have : RingHomInvPair er.toRingHom er.symm.toRingHom := RingHomInvPair.of_ringEquiv er
    have : RingHomInvPair er.symm.toRingHom er.toRingHom := RingHomInvPair.of_ringEquiv er.symm
    let f : C ≃ₛₗ[er.toRingHom] C :=
      { toAddEquiv := AddEquiv.refl C
        map_smul' := fun a b => by
          change algebraMap A C a * b = algebraMap A C (er.symm (er a)) * b
          rw [er.symm_apply_apply] }
    exact Module.Free.of_equiv f
  let a3 : Algebra A C := (s.comp r).toAlgebra
  let : Algebra A C := a3
  let : SMul A C := a3.toSMul
  let : Module A C := Algebra.toModule
  have : IsScalarTower A A' C := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Free A C := Module.Free.trans (S := A')
  let f (x : B) : C :=
    ⟨φ (x : F), (isIntegral_algebraMap_iff (algebraMap L F).injective).mp (by
      rw [hφ]
      exact x.property.pow _)⟩
  have hsmulB (a : A) (x : B) : (↑(a • x) : F) = algebraMap A F a * (x : F) := by
    rw [Subalgebra.coe_smul, Algebra.smul_def]
  have hsmulC (a : A) (x : C) : (↑(a • x) : L) = algebraMap A L (a ^ p ^ e) * (x : L) := rfl
  let j : B →ₗ[A] C :=
    { toFun := f
      map_add' := fun x y => Subtype.ext (φ.map_add (x : F) (y : F))
      map_smul' := fun a x => by
        apply Subtype.ext
        apply (algebraMap L F).injective
        change algebraMap L F (φ (↑(a • x) : F)) = algebraMap L F (↑(a • f x) : L)
        rw [hsmulB, hsmulC, hφ, map_mul, ← IsScalarTower.algebraMap_apply A L F, map_pow]
        change _ = _ * algebraMap L F (φ (x : F))
        rw [hφ, mul_pow] }
  have hj : Function.Injective j := fun x y he =>
    Subtype.ext (φ.injective (congrArg (Subtype.val : C → L) he))
  have hle : Module.rank A B ≤ Module.rank A F :=
    LinearMap.rank_le_of_injective B.val.toLinearMap Subtype.val_injective
  have hF : Module.rank A F < Cardinal.aleph0 := by
    rw [← IsFractionRing.rank_right_eq (S := K) A F]
    exact Module.rank_lt_aleph0 K F
  exact finite_of_finite_rank_of_injective_free j hj (hle.trans_lt hF)

/-- Finiteness of normalization of a polynomial subalgebra in a finite field extension,
over any field and without a separability hypothesis. -/
theorem finite_curve_normalization {k F : Type*} [Field k] [Field F] [Algebra k F]
    (t : F) (ht : Transcendental k t)
    [FiniteDimensional (IntermediateField.adjoin k ({t} : Set F)) F] :
    Module.Finite (Algebra.adjoin k ({t} : Set F))
      (integralClosure (Algebra.adjoin k ({t} : Set F)) F) := by
  open scoped IntermediateField.algebraAdjoinAdjoin in
  let A := Algebra.adjoin k ({t} : Set F)
  let K := IntermediateField.adjoin k ({t} : Set F)
  let ep : k[X] ≃+* A := (Polynomial.algEquivOfTranscendental k t ht).toRingEquiv
  have : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective ep.toRingHom ep.surjective
  let p := ringExpChar k
  have : ExpChar k p := ringExpChar.expChar k
  have : ExpChar A p := expChar_of_injective_ringHom (algebraMap k A).injective p
  apply normalization_finite_of_frobenius_free A K F p
  intro e
  let : Module k[X] k[X] := Module.compHom k[X] (iterateFrobenius k[X] p e)
  let : Module A A := Module.compHom A (iterateFrobenius A p e)
  have : Module.Free k[X] k[X] := polynomial_free_frobenius k p e
  have : RingHomInvPair ep.toRingHom ep.symm.toRingHom := RingHomInvPair.of_ringEquiv ep
  have : RingHomInvPair ep.symm.toRingHom ep.toRingHom := RingHomInvPair.of_ringEquiv ep.symm
  let f : k[X] ≃ₛₗ[ep.toRingHom] A :=
    { toAddEquiv := ep.toAddEquiv
      map_smul' := fun a b => by
        change ep (a ^ p ^ e * b) = ep a ^ p ^ e * ep b
        rw [map_mul, map_pow] }
  exact Module.Free.of_equiv f

/-- All algebraic and one-variable function fields admit local uniformization. -/
theorem uniformization_of_trdeg_le_one {k F : Type*} [Field k] [Field F] [Algebra k F]
    [Algebra.EssFiniteType k F] (O : ValuationSubring F)
    (hk : ∀ a : k, algebraMap k F a ∈ O) (hd : Algebra.trdeg k F ≤ 1) :
    O.HasLocalUniformization k := by
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp (hd.trans_lt (by simp))
  have hn' : n ≤ 1 := by
    rw [hn] at hd
    exact_mod_cast hd
  interval_cases n
  · have : Algebra.IsAlgebraic k F := trdeg_eq_zero_iff.mp (by simpa using hn)
    exact uniformization_of_algebraic O hk
  · obtain ⟨t, htO, ht, _⟩ := exists_finite_over_transcendental_in_of_trdeg_one O
      (by simpa using hn : Algebra.trdeg k F = 1)
    exact uniformization_of_finite_curve_normalization O hk t ht htO (finite_curve_normalization t ht)


end LocalUniformizationHelpers

theorem OMA.solution :
    OMA.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R1_H2_R4.H1 := by
  intro k F _ _ _ _ p _ _ 𝒪 hk _ htr _
  exact LocalUniformizationHelpers.uniformization_of_trdeg_le_one 𝒪 hk htr.le
