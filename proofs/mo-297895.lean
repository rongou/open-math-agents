import OMAStatements.S_mo_297895

open OMA.S_mo_297895 AlgebraicGeometry CategoryTheory

namespace OMA.P_mo_297895

universe u

abbrev K : Type u := ULift.{u} (ZMod 2)

noncomputable def polyP : Polynomial K.{u} :=
  Polynomial.X ^ 2 + Polynomial.X + 1

lemma polyP_natDegree : (polyP.{u}).natDegree = 2 := by
  unfold polyP
  compute_degree!

lemma polyP_degree : (polyP.{u}).degree = 2 := by
  rw [Polynomial.degree_eq_natDegree (by
    intro h
    have := polyP_natDegree.{u}
    rw [h] at this
    simp at this), polyP_natDegree]
  rfl

lemma polyP_eval_ne_zero (x : K.{u}) : (polyP.{u}).eval x ≠ 0 := by
  rcases x with ⟨x⟩
  fin_cases x <;>
  · intro h
    have h' := congrArg ULift.down h
    simp [polyP] at h'
    exact absurd h' (by decide)

lemma polyP_irreducible : Irreducible (polyP.{u}) := by
  have hge : 2 ≤ (polyP.{u}).natDegree := by
    rw [polyP_natDegree]
  have hle : (polyP.{u}).natDegree ≤ 3 := by
    rw [polyP_natDegree]
    decide
  refine (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three hge hle).mpr ?_
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro x hx
  rw [Polynomial.mem_roots (by
    intro h
    have := polyP_natDegree.{u}
    rw [h] at this
    simp at this)] at hx
  exact polyP_eval_ne_zero x hx

instance instFactPolyPIrreducible : Fact (Irreducible (polyP.{u})) :=
  ⟨polyP_irreducible⟩

abbrev L : Type u := AdjoinRoot (polyP.{u})

noncomputable def alpha : L.{u} := AdjoinRoot.root (polyP.{u})

lemma alpha_eq : alpha.{u} ^ 2 + alpha.{u} + 1 = 0 := by
  have h : Polynomial.aeval (AdjoinRoot.root (polyP.{u})) (Polynomial.X ^ 2 + Polynomial.X + 1) = 0 :=
    (AdjoinRoot.aeval_eq (polyP.{u})).trans AdjoinRoot.mk_self
  simp only [map_add, map_pow, map_one, Polynomial.aeval_X] at h
  exact h

lemma polyP_monic : (polyP.{u}).Monic := by
  unfold polyP
  monicity!

noncomputable abbrev Xscheme : Scheme.{u} :=
  Spec (CommRingCat.of L.{u})

noncomputable def fMap : Xscheme.{u} ⟶ Spec (CommRingCat.of K.{u}) :=
  Spec.map (CommRingCat.ofHom (algebraMap K.{u} L.{u}))

lemma isIntegral_Xscheme : IsIntegral Xscheme.{u} :=
  inferInstance

lemma finitePresentation_L : Algebra.FinitePresentation K.{u} L.{u} := by
  have hsurj : Function.Surjective (Ideal.Quotient.mkₐ K.{u} (Ideal.span {polyP.{u}})) :=
    Ideal.Quotient.mk_surjective
  have hfg : (RingHom.ker (Ideal.Quotient.mkₐ K.{u} (Ideal.span {polyP.{u}})).toRingHom).FG := by
    have hker : RingHom.ker (Ideal.Quotient.mkₐ K.{u} (Ideal.span {polyP.{u}})).toRingHom =
        Ideal.span {polyP.{u}} := Ideal.mk_ker
    rw [hker]
    exact ⟨{polyP.{u}}, by simp⟩
  exact Algebra.FinitePresentation.of_surjective
    (f := Ideal.Quotient.mkₐ K.{u} (Ideal.span {polyP.{u}})) hsurj hfg

lemma smooth_fMap : Smooth fMap.{u} := by
  have : Algebra.FinitePresentation K.{u} L.{u} := finitePresentation_L.{u}
  have : Algebra.FormallySmooth K.{u} L.{u} := Algebra.FormallySmooth.of_perfectField
  have : Algebra.Smooth K.{u} L.{u} := ⟨inferInstance, inferInstance⟩
  have hsm : RingHom.Smooth (algebraMap K.{u} L.{u}) := by
    rw [RingHom.Smooth]
    convert (inferInstance : Algebra.Smooth K.{u} L.{u})
    exact Algebra.algebra_ext _ _ (fun r => rfl)
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr hsm

lemma krullDim_Xscheme :
    topologicalKrullDim (↑Xscheme.{u} : Type u) = ((0 : ℕ∞) : WithBot ℕ∞) := by
  change topologicalKrullDim (PrimeSpectrum L.{u}) = 0
  have : Unique (PrimeSpectrum L.{u}) := inferInstance
  have hle : topologicalKrullDim (PrimeSpectrum L.{u}) ≤ 0 :=
    topologicalKrullDim_zero_of_discreteTopology (PrimeSpectrum L.{u})
  have : Nonempty (TopologicalSpace.IrreducibleCloseds (PrimeSpectrum L.{u})) :=
    ⟨⟨Set.univ, ⟨⟨default, trivial⟩, fun u v _ _ hu hv => by
      obtain ⟨x, _, hxu⟩ := hu
      obtain ⟨y, _, hyv⟩ := hv
      rw [Subsingleton.elim y x] at hyv
      exact ⟨x, trivial, hxu, hyv⟩⟩, isClosed_univ⟩⟩
  have hge : 0 ≤ topologicalKrullDim (PrimeSpectrum L.{u}) :=
    Order.krullDim_nonneg
  exact le_antisymm hle hge

section Projective

abbrev grading : ℕ → Submodule K.{u} (MvPolynomial (Fin 2) K.{u}) :=
  MvPolynomial.homogeneousSubmodule (Fin 2) K.{u}

lemma hX0 : MvPolynomial.X (R := K.{u}) (0 : Fin 2) ∈ grading.{u} 1 :=
  MvPolynomial.isHomogeneous_X K.{u} 0

lemma hX1 : MvPolynomial.X (R := K.{u}) (1 : Fin 2) ∈ grading.{u} 1 :=
  MvPolynomial.isHomogeneous_X K.{u} 1

noncomputable def evHom : MvPolynomial (Fin 2) K.{u} →+* L.{u} :=
  MvPolynomial.eval₂Hom (algebraMap K.{u} L.{u}) ![1, alpha.{u}]

lemma evHom_X0 : evHom.{u} (MvPolynomial.X 0) = 1 := by
  simp [evHom]

lemma evHom_X1 : evHom.{u} (MvPolynomial.X 1) = alpha.{u} := by
  simp [evHom]

noncomputable def awayValHom :
    HomogeneousLocalization.Away grading.{u} (MvPolynomial.X 0) →+*
      Localization (Submonoid.powers (MvPolynomial.X (R := K.{u}) (0 : Fin 2))) :=
  { toFun := HomogeneousLocalization.val
    map_one' := HomogeneousLocalization.val_one
    map_mul' := HomogeneousLocalization.val_mul
    map_zero' := HomogeneousLocalization.val_zero
    map_add' := HomogeneousLocalization.val_add }

noncomputable def phiHom :
    HomogeneousLocalization.Away grading.{u} (MvPolynomial.X 0) →+* L.{u} :=
  (IsLocalization.Away.lift (MvPolynomial.X (R := K.{u}) (0 : Fin 2))
    (by rw [evHom_X0]; exact isUnit_one)).comp awayValHom.{u}

lemma phiHom_mk (n : ℕ) (a : MvPolynomial (Fin 2) K.{u}) (ha : a ∈ grading.{u} (n • 1)) :
    phiHom.{u} (HomogeneousLocalization.Away.mk grading.{u} hX0 n a ha) = evHom.{u} a := by
  have hval : awayValHom.{u} (HomogeneousLocalization.Away.mk grading.{u} hX0 n a ha) =
      Localization.mk a ⟨(MvPolynomial.X 0) ^ n, Submonoid.pow_mem _ (Submonoid.mem_powers _) n⟩ :=
    HomogeneousLocalization.Away.val_mk grading.{u} n hX0 a ha
  unfold phiHom
  rw [RingHom.comp_apply, hval, Localization.mk_eq_mk']
  exact (IsLocalization.lift_mk'_spec
    (S := Localization (Submonoid.powers (MvPolynomial.X (R := K.{u}) (0 : Fin 2))))
    (M := Submonoid.powers (MvPolynomial.X (R := K.{u}) (0 : Fin 2)))
    (g := evHom.{u}) _ _ _ _).mpr (by simp [evHom_X0])

noncomputable def tElem : HomogeneousLocalization.Away grading.{u} (MvPolynomial.X 0) :=
  HomogeneousLocalization.Away.mk grading.{u} hX0 1 (MvPolynomial.X 1) (by simpa using hX1.{u})

lemma phiHom_tElem : phiHom.{u} tElem.{u} = alpha.{u} := by
  rw [tElem, phiHom_mk, evHom_X1]

noncomputable def cMap : K.{u} →+* HomogeneousLocalization.Away grading.{u} (MvPolynomial.X 0) :=
  (algebraMap (grading.{u} 0) (HomogeneousLocalization.Away grading.{u} (MvPolynomial.X 0))).comp
    (MvPolynomial.C.codRestrict (SetLike.GradeZero.subring grading.{u})
      (MvPolynomial.isHomogeneous_C (Fin 2)))

lemma phiHom_cMap (c : K.{u}) : phiHom.{u} (cMap.{u} c) = algebraMap K.{u} L.{u} c := by
  have h1 : cMap.{u} c =
      HomogeneousLocalization.Away.mk grading.{u} hX0 0 (MvPolynomial.C c)
        (by simpa using MvPolynomial.isHomogeneous_C (Fin 2) c) := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.Away.val_mk]
    simp [cMap, HomogeneousLocalization.fromZeroRingHom, Localization.mk_one_eq_algebraMap]
    rfl
  rw [h1, phiHom_mk]
  simp [evHom]

noncomputable def psiHom :
    Polynomial K.{u} →+* HomogeneousLocalization.Away grading.{u} (MvPolynomial.X 0) :=
  Polynomial.eval₂RingHom cMap.{u} tElem.{u}

lemma phiHom_comp_psiHom :
    phiHom.{u}.comp psiHom.{u} = AdjoinRoot.mk (polyP.{u}) := by
  apply Polynomial.ringHom_ext
  · intro c
    simp [psiHom, phiHom_cMap, AdjoinRoot.mk_C]
  · simp [psiHom, phiHom_tElem, alpha]

lemma phiHom_surjective : Function.Surjective phiHom.{u} := by
  intro y
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨psiHom.{u} g, ?_⟩
  exact RingHom.congr_fun phiHom_comp_psiHom.{u} g

lemma psiHom_surjective : Function.Surjective psiHom.{u} := by
  intro z
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective grading.{u} hX0 z
  refine ⟨MvPolynomial.eval₂Hom Polynomial.C ![1, Polynomial.X] a, ?_⟩
  have h_eq : ∀ (m : ℕ) (p : MvPolynomial (Fin 2) K.{u}) (hp : p ∈ grading.{u} (m • 1)),
      psiHom.{u} (MvPolynomial.eval₂Hom Polynomial.C ![1, Polynomial.X] p) =
        HomogeneousLocalization.Away.mk grading.{u} hX0 m p hp := by
    intro m p hp
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.Away.val_mk]
    let valHom : HomogeneousLocalization.Away grading.{u} (MvPolynomial.X 0) →+*
        Localization (Submonoid.powers (MvPolynomial.X (R := K.{u}) (0 : Fin 2))) :=
      { toFun := HomogeneousLocalization.val
        map_one' := HomogeneousLocalization.val_one
        map_mul' := HomogeneousLocalization.val_mul
        map_zero' := HomogeneousLocalization.val_zero
        map_add' := HomogeneousLocalization.val_add }
    have hmul : algebraMap (MvPolynomial (Fin 2) K.{u})
        (Localization (Submonoid.powers (MvPolynomial.X (R := K.{u}) (0 : Fin 2)))) ((MvPolynomial.X 0) ^ m) *
        valHom (psiHom.{u} (MvPolynomial.eval₂Hom Polynomial.C ![1, Polynomial.X] p)) =
        algebraMap (MvPolynomial (Fin 2) K.{u})
          (Localization (Submonoid.powers (MvPolynomial.X (R := K.{u}) (0 : Fin 2)))) p := by
      conv_lhs => rw [p.as_sum]
      conv_rhs => rw [p.as_sum]
      simp only [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_deg : d 0 + d 1 = m := by
        have hhom := hp (MvPolynomial.mem_support_iff.mp hd)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hhom
      have hmon : MvPolynomial.monomial d (MvPolynomial.coeff d p) =
          MvPolynomial.C (MvPolynomial.coeff d p) *
            (MvPolynomial.X 0) ^ (d 0) * (MvPolynomial.X 1) ^ (d 1) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two, mul_assoc]
      rw [hmon]
      simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_pow, mul_one,
        psiHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
      have hc : valHom (cMap.{u} (MvPolynomial.coeff d p)) =
          algebraMap (MvPolynomial (Fin 2) K.{u})
            (Localization (Submonoid.powers (MvPolynomial.X (R := K.{u}) (0 : Fin 2))))
            (MvPolynomial.C (MvPolynomial.coeff d p)) := by
        change (cMap.{u} (MvPolynomial.coeff d p)).val = _
        simp [cMap, HomogeneousLocalization.fromZeroRingHom, Localization.mk_one_eq_algebraMap]
        rfl
      have ht : valHom tElem.{u} =
          IsLocalization.mk'
            (Localization (Submonoid.powers (MvPolynomial.X (R := K.{u}) (0 : Fin 2))))
            (MvPolynomial.X (R := K.{u}) (1 : Fin 2))
            ⟨MvPolynomial.X (R := K.{u}) (0 : Fin 2), Submonoid.mem_powers _⟩ := by
        change (tElem.{u}).val = _
        rw [tElem, HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk']
        simp
      have hspec := IsLocalization.mk'_spec'
        (Localization (Submonoid.powers (MvPolynomial.X (R := K.{u}) (0 : Fin 2))))
        (MvPolynomial.X (R := K.{u}) (1 : Fin 2))
        ⟨MvPolynomial.X (R := K.{u}) (0 : Fin 2), Submonoid.mem_powers _⟩
      rw [hc, ht, ← hd_deg, pow_add]
      set a0 := algebraMap (MvPolynomial (Fin 2) K.{u})
        (Localization (Submonoid.powers (MvPolynomial.X (R := K.{u}) (0 : Fin 2))))
        (MvPolynomial.X 0)
      set a1 := algebraMap (MvPolynomial (Fin 2) K.{u})
        (Localization (Submonoid.powers (MvPolynomial.X (R := K.{u}) (0 : Fin 2))))
        (MvPolynomial.X 1)
      set ac := algebraMap (MvPolynomial (Fin 2) K.{u})
        (Localization (Submonoid.powers (MvPolynomial.X (R := K.{u}) (0 : Fin 2))))
        (MvPolynomial.C (MvPolynomial.coeff d p))
      set m1 := IsLocalization.mk'
        (Localization (Submonoid.powers (MvPolynomial.X (R := K.{u}) (0 : Fin 2))))
        (MvPolynomial.X (R := K.{u}) (1 : Fin 2))
        ⟨MvPolynomial.X (R := K.{u}) (0 : Fin 2), Submonoid.mem_powers _⟩
      have hspec' : a0 * m1 = a1 := hspec
      calc (a0 ^ d 0 * a0 ^ d 1) * (ac * m1 ^ d 1)
          = ac * a0 ^ d 0 * (a0 * m1) ^ d 1 := by rw [mul_pow]; ring
        _ = ac * a0 ^ d 0 * a1 ^ d 1 := by rw [hspec']
    rw [Localization.mk_eq_mk']
    symm
    rw [IsLocalization.mk'_eq_iff_eq_mul, mul_comm]
    exact hmul.symm
  exact h_eq n a ha

noncomputable def Fpoly : MvPolynomial (Fin 2) K.{u} :=
  MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2

lemma hFpoly : Fpoly.{u} ∈ grading.{u} 2 := by
  unfold Fpoly
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · simpa using SetLike.pow_mem_graded 2 hX1.{u}
  · simpa using SetLike.mul_mem_graded hX0.{u} hX1.{u}
  · simpa using SetLike.pow_mem_graded 2 hX0.{u}

lemma psiHom_polyP :
    psiHom.{u} polyP.{u} =
      HomogeneousLocalization.Away.mk grading.{u} hX0 2 Fpoly.{u} hFpoly.{u} := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.Away.val_mk]
  have h1 : (psiHom.{u} polyP.{u}).val = (tElem.{u}).val ^ 2 + (tElem.{u}).val + 1 := by
    simp [polyP, psiHom]
  rw [h1]
  have ht : (tElem.{u}).val =
      Localization.mk (MvPolynomial.X (R := K.{u}) (1 : Fin 2))
        ⟨MvPolynomial.X 0, Submonoid.mem_powers _⟩ := by
    rw [tElem, HomogeneousLocalization.Away.val_mk]
    simp
  rw [ht]
  rw [Localization.mk_eq_mk', eq_comm, IsLocalization.mk'_eq_iff_eq_mul]
  simp only [add_mul, one_mul]
  have hspec := IsLocalization.mk'_spec'
    (Localization (Submonoid.powers (MvPolynomial.X (R := K.{u}) (0 : Fin 2))))
    (MvPolynomial.X (R := K.{u}) (1 : Fin 2))
    ⟨MvPolynomial.X (R := K.{u}) (0 : Fin 2), Submonoid.mem_powers _⟩
  simp only [Fpoly, map_add, map_mul, map_pow]
  linear_combination
    -(algebraMap (MvPolynomial (Fin 2) K.{u})
        (Localization (Submonoid.powers (MvPolynomial.X (R := K.{u}) (0 : Fin 2)))) (MvPolynomial.X 0) *
      IsLocalization.mk' (Localization (Submonoid.powers (MvPolynomial.X (R := K.{u}) (0 : Fin 2))))
        (MvPolynomial.X (R := K.{u}) (1 : Fin 2))
        ⟨MvPolynomial.X (R := K.{u}) (0 : Fin 2), Submonoid.mem_powers _⟩ +
      algebraMap (MvPolynomial (Fin 2) K.{u})
        (Localization (Submonoid.powers (MvPolynomial.X (R := K.{u}) (0 : Fin 2)))) (MvPolynomial.X 1)) * hspec -
    algebraMap (MvPolynomial (Fin 2) K.{u})
      (Localization (Submonoid.powers (MvPolynomial.X (R := K.{u}) (0 : Fin 2)))) (MvPolynomial.X 0) * hspec

noncomputable def iMap : Xscheme.{u} ⟶ Proj grading.{u} :=
  Spec.map (CommRingCat.ofHom phiHom.{u}) ≫ Proj.awayι grading.{u} (MvPolynomial.X 0) hX0 Nat.zero_lt_one

lemma iMap_comp_proj : iMap.{u} ≫ projectiveSpaceMap K.{u} 1 = fMap.{u} := by
  rw [iMap, projectiveSpaceMap, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
    ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom (phiHom.{u}.comp cMap.{u})) = fMap.{u}
  congr 1
  ext c
  exact phiHom_cMap c

lemma isClosedImmersion_iMap : IsClosedImmersion iMap.{u} := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom phiHom.{u})) :=
    IsClosedImmersion.spec_of_surjective _ phiHom_surjective.{u}
  have : IsPreimmersion iMap.{u} := by
    unfold iMap
    infer_instance
  refine IsClosedImmersion.of_isPreimmersion iMap.{u} ?_
  have hrange : Set.range iMap.{u} = ProjectiveSpectrum.zeroLocus grading.{u} {Fpoly.{u}} := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      have hmem : HomogeneousLocalization.Away.mk grading.{u} hX0 2 Fpoly.{u} hFpoly.{u} ∈
          (Spec.map (CommRingCat.ofHom phiHom.{u}) x).asIdeal := by
        rw [← psiHom_polyP]
        change phiHom.{u} (psiHom.{u} polyP.{u}) ∈ x.asIdeal
        have hzero : phiHom.{u} (psiHom.{u} polyP.{u}) = 0 := by
          change (phiHom.{u}.comp psiHom.{u}) polyP.{u} = 0
          rw [phiHom_comp_psiHom]
          exact AdjoinRoot.mk_self
        rw [hzero]
        exact x.asIdeal.zero_mem
      have hmk : Fpoly.{u} ∈ (Proj.awayι grading.{u} (MvPolynomial.X 0) hX0 Nat.zero_lt_one
          (Spec.map (CommRingCat.ofHom phiHom.{u}) x)).asHomogeneousIdeal := by
        have hpre := Proj.awayι_preimage_basicOpen grading.{u} hX0 Nat.zero_lt_one hFpoly.{u} (by decide : 0 < 2)
        have helem : HomogeneousLocalization.Away.isLocalizationElem hX0 hFpoly.{u} =
            HomogeneousLocalization.Away.mk grading.{u} hX0 2 Fpoly.{u} hFpoly.{u} := by
          apply HomogeneousLocalization.val_injective
          rw [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.Away.val_mk,
            HomogeneousLocalization.Away.val_mk]
          simp
        have hiff : Spec.map (CommRingCat.ofHom phiHom.{u}) x ∈
            Proj.awayι grading.{u} (MvPolynomial.X 0) hX0 Nat.zero_lt_one ⁻¹ᵁ
              Proj.basicOpen grading.{u} Fpoly.{u} ↔
            Spec.map (CommRingCat.ofHom phiHom.{u}) x ∈
              PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.mk grading.{u} hX0 2 Fpoly.{u} hFpoly.{u}) := by
          rw [hpre, helem]
          rfl
        exact (not_iff_not.mp hiff).mpr hmem
      exact (ProjectiveSpectrum.mem_zeroLocus grading.{u} (iMap.{u} x) {Fpoly.{u}}).mpr
        (Set.singleton_subset_iff.mpr hmk)
    · intro hp
      have hp : Fpoly.{u} ∈ p.asHomogeneousIdeal :=
        ((ProjectiveSpectrum.mem_zeroLocus grading.{u} p {Fpoly.{u}}).mp hp) rfl
      have hX0_notMem : MvPolynomial.X (R := K.{u}) (0 : Fin 2) ∉ p.asHomogeneousIdeal.toIdeal := by
        intro h0
        have h1sq : MvPolynomial.X (R := K.{u}) (1 : Fin 2) ^ 2 ∈ p.asHomogeneousIdeal.toIdeal := by
          have hsub : MvPolynomial.X (R := K.{u}) (1 : Fin 2) ^ 2 =
              Fpoly.{u} - MvPolynomial.X 0 * (MvPolynomial.X 1 + MvPolynomial.X 0) := by
            unfold Fpoly; ring
          rw [hsub]
          exact p.asHomogeneousIdeal.toIdeal.sub_mem hp (p.asHomogeneousIdeal.toIdeal.mul_mem_right _ h0)
        have h1 : MvPolynomial.X (R := K.{u}) (1 : Fin 2) ∈ p.asHomogeneousIdeal.toIdeal :=
          p.isPrime.mem_of_pow_mem 2 h1sq
        apply p.not_irrelevant_le
        intro g hg
        rw [HomogeneousIdeal.mem_irrelevant_iff] at hg
        rw [g.as_sum]
        refine Ideal.sum_mem _ fun d hd => ?_
        have hd_ne : d ≠ 0 := by
          intro hd0
          subst hd0
          have hc0 : MvPolynomial.coeff 0 g = 0 := by
            have hsum := DirectSum.sum_support_decompose grading.{u} g
            rw [← hsum, MvPolynomial.coeff_sum]
            refine Finset.sum_eq_zero fun i _ => ?_
            by_cases hi : i = 0
            · subst hi
              change (DirectSum.decompose grading.{u} g 0 : MvPolynomial (Fin 2) K.{u}) = 0 at hg
              rw [hg]
              simp
            · by_contra hne
              have hdeg0 := ((DirectSum.decompose grading.{u} g i).2) hne
              simp [Finsupp.weight_apply] at hdeg0
              exact hi hdeg0.symm
          exact (MvPolynomial.mem_support_iff.mp hd) hc0
        have hpos : 0 < d 0 ∨ 0 < d 1 := by
          by_contra h
          push Not at h
          apply hd_ne
          ext i
          fin_cases i <;> simp at h ⊢ <;> omega
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
        rcases hpos with h0p | h1p
        · exact p.asHomogeneousIdeal.toIdeal.mul_mem_left _
            (p.asHomogeneousIdeal.toIdeal.mul_mem_right _
              (p.asHomogeneousIdeal.toIdeal.pow_mem_of_mem h0 _ h0p))
        · exact p.asHomogeneousIdeal.toIdeal.mul_mem_left _
            (p.asHomogeneousIdeal.toIdeal.mul_mem_left _
              (p.asHomogeneousIdeal.toIdeal.pow_mem_of_mem h1 _ h1p))
      have hp_open : p ∈ Proj.basicOpen grading.{u} (MvPolynomial.X 0) := hX0_notMem
      rw [← Proj.opensRange_awayι grading.{u} (MvPolynomial.X 0) hX0 Nat.zero_lt_one] at hp_open
      obtain ⟨q, hq⟩ := hp_open
      have hker_le : RingHom.ker phiHom.{u} ≤ q.asIdeal := by
        intro z hz
        obtain ⟨g, rfl⟩ := psiHom_surjective.{u} z
        have hmk0 : AdjoinRoot.mk (polyP.{u}) g = 0 := by
          rw [← RingHom.congr_fun phiHom_comp_psiHom.{u} g]
          exact hz
        rw [AdjoinRoot.mk_eq_zero] at hmk0
        obtain ⟨h, rfl⟩ := hmk0
        rw [map_mul, psiHom_polyP]
        refine q.asIdeal.mul_mem_right _ ?_
        have hmem_F : Fpoly.{u} ∈
            (Proj.awayι grading.{u} (MvPolynomial.X 0) hX0 Nat.zero_lt_one q).asHomogeneousIdeal := by
          rw [hq]; exact hp
        have hpre := Proj.awayι_preimage_basicOpen grading.{u} hX0 Nat.zero_lt_one hFpoly.{u} (by decide : 0 < 2)
        have helem : HomogeneousLocalization.Away.isLocalizationElem hX0 hFpoly.{u} =
            HomogeneousLocalization.Away.mk grading.{u} hX0 2 Fpoly.{u} hFpoly.{u} := by
          apply HomogeneousLocalization.val_injective
          rw [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.Away.val_mk,
            HomogeneousLocalization.Away.val_mk]
          simp
        have hiff : q ∈ Proj.awayι grading.{u} (MvPolynomial.X 0) hX0 Nat.zero_lt_one ⁻¹ᵁ
              Proj.basicOpen grading.{u} Fpoly.{u} ↔
            q ∈ PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.mk grading.{u} hX0 2 Fpoly.{u} hFpoly.{u}) := by
          rw [hpre, helem]
          rfl
        exact (not_iff_not.mp hiff).mp hmem_F
      have hker_max : (RingHom.ker phiHom.{u}).IsMaximal :=
        RingHom.ker_isMaximal_of_surjective phiHom.{u} phiHom_surjective.{u}
      have hq_eq : q.asIdeal = RingHom.ker phiHom.{u} :=
        (hker_max.eq_of_le q.isPrime.ne_top hker_le).symm
      refine ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum L.{u}), ?_⟩
      change Proj.awayι grading.{u} (MvPolynomial.X 0) hX0 Nat.zero_lt_one
        (Spec.map (CommRingCat.ofHom phiHom.{u}) (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum L.{u})) = p
      rw [← hq]
      congr 1
      apply PrimeSpectrum.ext
      ext z
      change phiHom.{u} z ∈ (⊥ : Ideal L.{u}) ↔ z ∈ q.asIdeal
      rw [hq_eq, RingHom.mem_ker, Ideal.mem_bot]
  rw [hrange]
  exact ProjectiveSpectrum.isClosed_zeroLocus grading.{u} {Fpoly.{u}}

lemma isProjectiveOver_fMap : IsProjectiveOver fMap.{u} :=
  ⟨1, iMap.{u}, isClosedImmersion_iMap.{u}, iMap_comp_proj.{u}⟩

end Projective

section PointCounts

lemma card_K : Nat.card K.{u} = 2 := by
  simp [K, Nat.card_eq_fintype_card, ZMod.card]

lemma card_finiteExtension (r : ℕ) (hr : 0 < r) :
    Nat.card (FiniteExtension K.{u} r) = 2 ^ r := by
  have hq : Nat.card K.{u} = 2 := card_K.{u}
  let E := ULift.{u} (GaloisField 2 r)
  let : Fintype E := Fintype.ofFinite E
  have hcardE : Fintype.card E = 2 ^ r := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr Equiv.ulift, GaloisField.card 2 r hr.ne']
  let : Algebra K.{u} E :=
    RingHom.toAlgebra ((ULift.ringEquiv (R := GaloisField 2 r)).symm.toRingHom.comp
      ((algebraMap (ZMod 2) (GaloisField 2 r)).comp (ULift.ringEquiv (R := ZMod 2)).toRingHom))
  have : Polynomial.IsSplittingField K.{u} E
      (Polynomial.X ^ (Nat.card K.{u} ^ r) - Polynomial.X) := by
    rw [hq, ← hcardE]
    exact FiniteField.isSplittingField_sub E K.{u}
  let e : FiniteExtension K.{u} r ≃ₐ[K.{u}] E :=
    (Polynomial.IsSplittingField.algEquiv E
      (Polynomial.X ^ (Nat.card K.{u} ^ r) - Polynomial.X)).symm
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, hcardE]

lemma card_roots_polyP (E : Type u) [Field E] [Fintype E] [Algebra K.{u} E]
    (r : ℕ) (hr : 0 < r) (hcard : Fintype.card E = 2 ^ r) :
    Nat.card { a : E // a ^ 2 + a + 1 = 0 } = if Even r then 2 else 0 := by
  classical
  have h4mod : ∀ n : ℕ, 4 ^ n % 3 = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih]
  have hchar : (2 : E) = 0 := by
    have h2K : (2 : K.{u}) = 0 := by
      apply ULift.ext; decide
    have h2E := congrArg (algebraMap K.{u} E) h2K
    simpa only [map_ofNat, map_zero] using h2E
  have hcardU : Fintype.card Eˣ = 2 ^ r - 1 := by
    rw [Fintype.card_units, hcard]
  have h1 : ∀ a : E, a ^ 2 + a + 1 = 0 → a ≠ 0 ∧ a ≠ 1 ∧ a ^ 3 = 1 := by
    intro a ha
    refine ⟨?_, ?_, ?_⟩
    · intro h0; subst h0; simp at ha
    · intro h1; subst h1
      have : (1 : E) + 1 + 1 = 1 := by
        calc (1 : E) + 1 + 1 = (2 : E) + 1 := by ring
          _ = 1 := by rw [hchar, zero_add]
      rw [one_pow, this] at ha
      exact one_ne_zero ha
    · have : a ^ 3 - 1 = (a - 1) * (a ^ 2 + a + 1) := by ring
      rw [ha, mul_zero] at this
      exact sub_eq_zero.mp this
  by_cases heven : Even r
  · rw [if_pos heven]
    obtain ⟨m, rfl⟩ := heven
    have hdvd : 3 ∣ 2 ^ (m + m) - 1 := by
      have h4 : 2 ^ (m + m) = 4 ^ m := by
        rw [← two_mul, pow_mul]; norm_num
      rw [h4]
      have hmod : 4 ^ m % 3 = 1 := h4mod m
      omega
    obtain ⟨k, hk⟩ := hdvd
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
    have hordg : orderOf g = 2 ^ (m + m) - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcardU]
    let u : Eˣ := g ^ k
    have hord_u : orderOf u = 3 := by
      rw [orderOf_pow, hordg, hk]
      have hkpos : 0 < k := by
        have hpos : 0 < 2 ^ (m + m) - 1 := by
          have : 1 < 2 ^ (m + m) := Nat.one_lt_pow hr.ne' (by norm_num)
          omega
        omega
      have hgcd : Nat.gcd k (3 * k) = k := Nat.gcd_eq_left ⟨3, by ring⟩
      rw [Nat.gcd_comm, hgcd, Nat.mul_div_cancel _ hkpos]
    have hu3 : u ^ 3 = 1 := by
      rw [← hord_u, pow_orderOf_eq_one]
    have hu1 : u ≠ 1 := by
      intro h; rw [h, orderOf_one] at hord_u; omega
    have hu2_ne_1 : u ^ 2 ≠ 1 := by
      intro h
      have := orderOf_dvd_of_pow_eq_one h
      rw [hord_u] at this
      omega
    have hu2_ne_u : u ^ 2 ≠ u := by
      intro h
      have h' : u * u = 1 * u := by simpa [sq] using h
      exact hu1 (mul_right_cancel h')
    have hu_root : (u : E) ^ 2 + (u : E) + 1 = 0 := by
      have hfac : ((u : E) - 1) * ((u : E) ^ 2 + (u : E) + 1) = (u : E) ^ 3 - 1 := by ring
      have h3 : (u : E) ^ 3 = 1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hu3
      rw [h3, sub_self] at hfac
      rcases mul_eq_zero.mp hfac with hsub | hroot
      · exact absurd (Units.ext (sub_eq_zero.mp hsub)) hu1
      · exact hroot
    have hu2_root : ((u ^ 2 : Eˣ) : E) ^ 2 + ((u ^ 2 : Eˣ) : E) + 1 = 0 := by
      have hfac : (((u ^ 2 : Eˣ) : E) - 1) * (((u ^ 2 : Eˣ) : E) ^ 2 + ((u ^ 2 : Eˣ) : E) + 1) =
          ((u ^ 2 : Eˣ) : E) ^ 3 - 1 := by ring
      have h3 : ((u ^ 2 : Eˣ) : E) ^ 3 = 1 := by
        have h3u : (u ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hu3, one_pow]
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h3u
      rw [h3, sub_self] at hfac
      rcases mul_eq_zero.mp hfac with hsub | hroot
      · exact absurd (Units.ext (sub_eq_zero.mp hsub)) hu2_ne_1
      · exact hroot
    have hall : ∀ a : E, a ^ 2 + a + 1 = 0 → a = (u : E) ∨ a = ((u ^ 2 : Eˣ) : E) := by
      intro a ha
      have hsum : (u : E) + ((u ^ 2 : Eˣ) : E) = 1 := by
        have hadd : (u : E) + (u : E) ^ 2 + 1 = 0 := by
          linear_combination hu_root
        have hadd' : (u : E) + ((u ^ 2 : Eˣ) : E) + 1 = 0 := by
          simpa [Units.val_pow_eq_pow_val] using hadd
        have : (u : E) + ((u ^ 2 : Eˣ) : E) = (u : E) + ((u ^ 2 : Eˣ) : E) + 1 + 1 := by
          calc _ = (u : E) + ((u ^ 2 : Eˣ) : E) + (2 : E) := by rw [hchar, add_zero]
            _ = _ := by ring
        rw [this, hadd', zero_add]
      have hprod : (u : E) * ((u ^ 2 : Eˣ) : E) = 1 := by
        rw [← Units.val_mul, show u * u ^ 2 = u ^ 3 by group, hu3, Units.val_one]
      have hfac : (a - (u : E)) * (a - ((u ^ 2 : Eˣ) : E)) = 0 := by
        calc (a - (u : E)) * (a - ((u ^ 2 : Eˣ) : E))
            = a ^ 2 - ((u : E) + ((u ^ 2 : Eˣ) : E)) * a + (u : E) * ((u ^ 2 : Eˣ) : E) := by ring
          _ = a ^ 2 - a + 1 := by rw [hsum, hprod, one_mul]
          _ = (a ^ 2 + a + 1) - (2 : E) * a := by ring
          _ = 0 := by rw [ha, hchar, zero_mul, sub_zero]
      rcases mul_eq_zero.mp hfac with h1' | h2'
      · left; exact sub_eq_zero.mp h1'
      · right; exact sub_eq_zero.mp h2'
    have hne : (u : E) ^ 2 ≠ (u : E) := by
      intro h
      exact hu2_ne_u (Units.ext (by simpa [Units.val_pow_eq_pow_val] using h))
    let e : { a : E // a ^ 2 + a + 1 = 0 } ≃ Bool :=
      { toFun := fun a => decide (a.1 = (u : E))
        invFun := fun b => if b then ⟨(u : E), hu_root⟩ else ⟨((u ^ 2 : Eˣ) : E), hu2_root⟩
        left_inv := fun ⟨a, ha⟩ => by
          rcases hall a ha with rfl | rfl
          · simp
          · simp [Units.val_pow_eq_pow_val, hne]
        right_inv := fun b => by
          cases b
          · simp [Units.val_pow_eq_pow_val, hne]
          · simp }
    rw [Nat.card_congr e]
    simp
  · rw [if_neg heven]
    have hodd : Odd r := Nat.not_even_iff_odd.mp heven
    obtain ⟨m, rfl⟩ := hodd
    have hndvd : ¬ (3 ∣ 2 ^ (2 * m + 1) - 1) := by
      have hmod : 2 ^ (2 * m + 1) % 3 = 2 := by
        rw [pow_succ, pow_mul]
        have h4 : 4 ^ m % 3 = 1 := h4mod m
        rw [show (2 : ℕ) ^ 2 = 4 by norm_num, Nat.mul_mod, h4]
      have hpos : 1 ≤ 2 ^ (2 * m + 1) := Nat.one_le_pow _ _ (by norm_num)
      rintro ⟨c, hc⟩
      generalize 2 ^ (2 * m + 1) = N at hmod hpos hc
      omega
    have hemp : IsEmpty { a : E // a ^ 2 + a + 1 = 0 } := by
      refine ⟨fun ⟨a, ha⟩ => ?_⟩
      obtain ⟨ha0, ha1, ha3⟩ := h1 a ha
      let u : Eˣ := Units.mk0 a ha0
      have hu3 : u ^ 3 = 1 := Units.ext (by simpa [u] using ha3)
      have hord3 : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
      have hordE : orderOf u ∣ 2 ^ (2 * m + 1) - 1 := by
        rw [← hcardU]
        exact orderOf_dvd_card
      have hne1 : orderOf u ≠ 1 := by
        intro h
        exact ha1 (by simpa [u] using congrArg Units.val (orderOf_eq_one_iff.mp h))
      have hord_eq : orderOf u = 3 := by
        rcases (Nat.dvd_prime Nat.prime_three).mp hord3 with h1' | h3'
        · exact absurd h1' hne1
        · exact h3'
      rw [hord_eq] at hordE
      exact hndvd hordE
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_eq_zero

lemma pointCount_fMap (r : ℕ) (hr : 0 < r) :
    pointCount fMap.{u} r = if Even r then 2 else 0 := by
  unfold pointCount
  let E := FiniteExtension K.{u} r
  have : Finite E := by
    have hcard : Nat.card E = 2 ^ r := card_finiteExtension.{u} r hr
    exact Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  let : Fintype E := Fintype.ofFinite E
  have hcardE : Fintype.card E = 2 ^ r := by
    rw [← Nat.card_eq_fintype_card]
    exact card_finiteExtension.{u} r hr
  let e1 : { x : Spec (CommRingCat.of E) ⟶ Xscheme.{u} //
      x ≫ fMap.{u} = Spec.map (CommRingCat.ofHom (algebraMap K.{u} E)) } ≃ (L.{u} →ₐ[K.{u}] E) :=
    { toFun := fun ⟨x, hx⟩ =>
        { toRingHom := (Scheme.Spec.preimage x).unop.hom
          commutes' := fun c => by
            have hcomp : Spec.map (CommRingCat.ofHom (algebraMap K.{u} L.{u}) ≫
                (Scheme.Spec.preimage x).unop) =
                Spec.map (CommRingCat.ofHom (algebraMap K.{u} E)) := by
              rw [Spec.map_comp]
              change Scheme.Spec.map (Scheme.Spec.preimage x) ≫ fMap.{u} = _
              rw [Scheme.Spec.map_preimage]
              exact hx
            have hhom := Spec.map_injective hcomp
            exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom hhom) c }
      invFun := fun g =>
        ⟨Spec.map (CommRingCat.ofHom g.toRingHom), by
          rw [fMap, ← Spec.map_comp]
          congr 1
          ext c
          exact g.commutes c⟩
      left_inv := fun ⟨x, _⟩ => by
        ext1
        exact Scheme.Spec.map_preimage x
      right_inv := fun g => by
        apply AlgHom.ext
        intro a
        have h : Scheme.Spec.preimage (Spec.map (CommRingCat.ofHom g.toRingHom)) =
            (CommRingCat.ofHom g.toRingHom).op :=
          Scheme.Spec.preimage_map (CommRingCat.ofHom g.toRingHom).op
        have hu : (Scheme.Spec.preimage (Spec.map (CommRingCat.ofHom g.toRingHom))).unop =
            CommRingCat.ofHom g.toRingHom := congrArg Quiver.Hom.unop h
        exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom hu) a }
  let e2 : (L.{u} →ₐ[K.{u}] E) ≃ { a : E // a ^ 2 + a + 1 = 0 } :=
    { toFun := fun g => ⟨g alpha.{u}, by
        have h := congrArg g alpha_eq.{u}
        simpa [map_add, map_pow, map_one, map_zero] using h⟩
      invFun := fun ⟨a, ha⟩ =>
        AdjoinRoot.liftAlgHom (polyP.{u}) (Algebra.ofId K.{u} E) a (by
          simpa [polyP, Polynomial.aeval_def] using ha)
      left_inv := fun g => by
        apply AdjoinRoot.algHom_ext
        simp [alpha]
      right_inv := fun ⟨a, ha⟩ => by
        ext
        simp [alpha] }
  rw [Nat.card_congr (e1.trans e2)]
  exact card_roots_polyP E r hr hcardE

end PointCounts

section Zeta

noncomputable def Zfun : RatFunc ℝ :=
  (1 - RatFunc.X ^ 2)⁻¹

lemma Zfun_eq_div :
    Zfun = algebraMap (Polynomial ℝ) (RatFunc ℝ) (-1) /
      algebraMap (Polynomial ℝ) (RatFunc ℝ) (Polynomial.X ^ 2 - 1) := by
  have hden : (algebraMap (Polynomial ℝ) (RatFunc ℝ) (Polynomial.X ^ 2 - 1)) ≠ 0 := by
    intro h
    have h0 : (Polynomial.X ^ 2 - 1 : Polynomial ℝ) = 0 :=
      (RatFunc.algebraMap_injective ℝ) (by simpa using h)
    have h1 := congrArg (Polynomial.eval 0) h0
    simp at h1
  unfold Zfun
  rw [eq_div_iff hden]
  have h1 : algebraMap (Polynomial ℝ) (RatFunc ℝ) (Polynomial.X ^ 2 - 1) =
      -(1 - RatFunc.X ^ 2) := by
    simp [RatFunc.algebraMap_X]
  rw [h1, mul_neg, inv_mul_cancel₀ (by
    intro h
    rw [h, neg_zero] at h1
    exact hden h1)]
  simp

lemma Zfun_num_denom :
    Zfun.num = -1 ∧ Zfun.denom = Polynomial.X ^ 2 - 1 := by
  have hcop : IsCoprime (-1 : Polynomial ℝ) (Polynomial.X ^ 2 - 1) :=
    ⟨-1, 0, by ring⟩
  have hmon : (Polynomial.X ^ 2 - 1 : Polynomial ℝ).Monic := by
    monicity!
  have hdiv : algebraMap (Polynomial ℝ) (RatFunc ℝ) Zfun.num /
      algebraMap (Polynomial ℝ) (RatFunc ℝ) Zfun.denom =
      algebraMap (Polynomial ℝ) (RatFunc ℝ) (-1) /
      algebraMap (Polynomial ℝ) (RatFunc ℝ) (Polynomial.X ^ 2 - 1) := by
    rw [RatFunc.num_div_denom, Zfun_eq_div]
  have hden1 : Zfun.denom ≠ 0 := RatFunc.denom_ne_zero Zfun
  have hden2 : (Polynomial.X ^ 2 - 1 : Polynomial ℝ) ≠ 0 := hmon.ne_zero
  have hcross : Zfun.num * (Polynomial.X ^ 2 - 1) = (-1) * Zfun.denom := by
    apply RatFunc.algebraMap_injective ℝ
    have h1 : algebraMap (Polynomial ℝ) (RatFunc ℝ) Zfun.denom ≠ 0 := by
      intro h; exact hden1 (RatFunc.algebraMap_injective ℝ (by simpa using h))
    have h2 : algebraMap (Polynomial ℝ) (RatFunc ℝ) (Polynomial.X ^ 2 - 1) ≠ 0 := by
      intro h; exact hden2 (RatFunc.algebraMap_injective ℝ (by simpa using h))
    rw [map_mul, map_mul]
    exact (div_eq_div_iff h1 h2).mp hdiv
  have hdvd1 : Zfun.denom ∣ Polynomial.X ^ 2 - 1 := by
    have hcop' : IsCoprime Zfun.denom Zfun.num := (RatFunc.isCoprime_num_denom Zfun).symm
    exact hcop'.dvd_of_dvd_mul_left ⟨-1, by linear_combination hcross⟩
  have hdvd2 : Polynomial.X ^ 2 - 1 ∣ Zfun.denom := by
    exact hcop.symm.dvd_of_dvd_mul_left ⟨Zfun.num, by linear_combination -hcross⟩
  have hden_eq : Zfun.denom = Polynomial.X ^ 2 - 1 :=
    Polynomial.eq_of_monic_of_associated (RatFunc.monic_denom Zfun) hmon
      (associated_of_dvd_dvd hdvd1 hdvd2)
  have hnum_eq : Zfun.num = -1 := by
    rw [hden_eq] at hcross
    exact mul_right_cancel₀ hden2 (by linear_combination hcross)
  exact ⟨hnum_eq, hden_eq⟩

lemma isZetaFunction_Zfun : IsZetaFunction fMap.{u} Zfun := by
  unfold IsZetaFunction
  obtain ⟨hnum, hden⟩ := Zfun_num_denom
  rw [hnum, hden]
  have hP : (-1 : Polynomial ℝ).toPowerSeries = (-1 : PowerSeries ℝ) := by
    ext n; cases n <;> simp
  have hQ : (Polynomial.X ^ 2 - 1 : Polynomial ℝ).toPowerSeries =
      (PowerSeries.X ^ 2 - 1 : PowerSeries ℝ) := by
    ext n
    rcases n with _ | _ | n <;> simp [PowerSeries.coeff_X_pow]
  rw [hP, hQ]
  refine ⟨by simp, by simp, ?_⟩
  ext m
  have hderivP : PowerSeries.derivative ℝ (-1 : PowerSeries ℝ) = 0 := by
    simp
  have hderivQ : PowerSeries.derivative ℝ (PowerSeries.X ^ 2 - 1 : PowerSeries ℝ) =
      2 * PowerSeries.X := by
    simp [sq, map_sub, PowerSeries.derivative_X, two_mul]
  rw [hderivP, hderivQ]
  have hlhs : (0 * (PowerSeries.X ^ 2 - 1) - (-1 : PowerSeries ℝ) * (2 * PowerSeries.X)) =
      2 * PowerSeries.X := by ring
  rw [hlhs]
  have hrhs_eq : PowerSeries.mk (fun m => (pointCount fMap.{u} (m + 1) : ℝ)) *
      (-1 : PowerSeries ℝ) * (PowerSeries.X ^ 2 - 1) =
      PowerSeries.mk (fun m => (pointCount fMap.{u} (m + 1) : ℝ)) * (1 - PowerSeries.X ^ 2) := by
    ring
  rw [hrhs_eq, mul_sub, mul_one, map_sub]
  have h2eq : (2 : PowerSeries ℝ) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
  rcases m with _ | _ | m
  · simp [PowerSeries.coeff_mul_X_pow', pointCount_fMap.{u} 1 Nat.zero_lt_one]
  · simp [PowerSeries.coeff_mul_X_pow', h2eq, pointCount_fMap.{u} 2 (by omega)]
  · have h1 : pointCount fMap.{u} (m + 2 + 1) = pointCount fMap.{u} (m + 1) := by
      rw [pointCount_fMap.{u} (m + 2 + 1) (by omega), pointCount_fMap.{u} (m + 1) (by omega)]
      have hev : Even (m + 2 + 1) ↔ Even (m + 1) := by
        rw [show m + 2 + 1 = (m + 1) + 2 by omega, Nat.even_add]
        simp
      simp [hev]
    simp [PowerSeries.coeff_mul_X_pow', h2eq, h1]

lemma eulerCharacteristic_Zfun : eulerCharacteristic Zfun = 2 := by
  unfold eulerCharacteristic
  obtain ⟨hnum, hden⟩ := Zfun_num_denom
  rw [hnum, hden]
  have h1 : (Polynomial.X ^ 2 - 1 : Polynomial ℝ).natDegree = 2 := by compute_degree!
  have h2 : (-1 : Polynomial ℝ).natDegree = 0 := by simp
  rw [h1, h2]
  norm_num

end Zeta

end OMA.P_mo_297895

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297895.main) := by
  intro hmain
  have h := hmain OMA.P_mo_297895.K OMA.P_mo_297895.Xscheme OMA.P_mo_297895.fMap 0
    OMA.P_mo_297895.isIntegral_Xscheme
    OMA.P_mo_297895.smooth_fMap
    OMA.P_mo_297895.isProjectiveOver_fMap
    OMA.P_mo_297895.krullDim_Xscheme
    OMA.P_mo_297895.Zfun
    OMA.P_mo_297895.isZetaFunction_Zfun
  dsimp only at h
  rw [OMA.P_mo_297895.eulerCharacteristic_Zfun] at h
  simp only [pow_zero, Real.sqrt_one, map_one, one_mul, neg_mul] at h
  obtain ⟨hnum, hden⟩ := OMA.P_mo_297895.Zfun_num_denom
  have hXne : (RatFunc.X : RatFunc ℝ) ≠ 0 := RatFunc.X_ne_zero
  have hX2ne : (RatFunc.X : RatFunc ℝ) ^ 2 - 1 ≠ 0 := by
    intro h0
    have h1 : (algebraMap (Polynomial ℝ) (RatFunc ℝ) (Polynomial.X ^ 2 - 1)) = 0 := by
      simpa [RatFunc.algebraMap_X] using h0
    have h2 : (Polynomial.X ^ 2 - 1 : Polynomial ℝ) = 0 :=
      RatFunc.algebraMap_injective ℝ (by simpa using h1)
    have h3 := congrArg (Polynomial.eval 0) h2
    simp at h3
  have h1mX2 : (1 : RatFunc ℝ) - RatFunc.X ^ 2 ≠ 0 := by
    intro h0
    exact hX2ne (by linear_combination -h0)
  have hlhs : RatFunc.eval (RatFunc.C (K := ℝ)) (RatFunc.X⁻¹) OMA.P_mo_297895.Zfun =
      RatFunc.X ^ 2 / (RatFunc.X ^ 2 - 1) := by
    rw [RatFunc.eval, hnum, hden]
    simp only [Polynomial.eval₂_neg, Polynomial.eval₂_one, Polynomial.eval₂_sub,
      Polynomial.eval₂_X_pow]
    have hinv_ne : (RatFunc.X : RatFunc ℝ)⁻¹ ^ 2 - 1 ≠ 0 := by
      intro h0
      have hmul := congrArg (fun z => z * (RatFunc.X : RatFunc ℝ) ^ 2) h0
      simp only [zero_mul] at hmul
      have h1 : ((RatFunc.X : RatFunc ℝ)⁻¹ ^ 2 - 1) * RatFunc.X ^ 2 = 1 - RatFunc.X ^ 2 := by
        field_simp [hXne]
      rw [h1] at hmul
      exact h1mX2 hmul
    rw [div_eq_div_iff hinv_ne hX2ne]
    field_simp [hXne]
    ring
  have hrhs : (-RatFunc.X) ^ (2 : ℤ) * OMA.P_mo_297895.Zfun =
      -(RatFunc.X ^ 2 / (RatFunc.X ^ 2 - 1)) := by
    rw [OMA.P_mo_297895.Zfun_eq_div]
    simp only [map_neg, map_one, map_sub, map_pow, RatFunc.algebraMap_X, zpow_two]
    field_simp [hX2ne]
  rw [hlhs, hrhs] at h
  have h0 : (2 : RatFunc ℝ) * ((RatFunc.X : RatFunc ℝ) ^ 2 / (RatFunc.X ^ 2 - 1)) = 0 := by
    linear_combination h
  have h2ne : (2 : RatFunc ℝ) ≠ 0 := by norm_num
  have hfrac : (RatFunc.X : RatFunc ℝ) ^ 2 / (RatFunc.X ^ 2 - 1) = 0 :=
    (mul_eq_zero.mp h0).resolve_left h2ne
  have hXsq : (RatFunc.X : RatFunc ℝ) ^ 2 = 0 :=
    (div_eq_zero_iff.mp hfrac).resolve_right hX2ne
  exact hXne (eq_zero_of_pow_eq_zero hXsq)
